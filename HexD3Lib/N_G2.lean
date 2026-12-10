module

public import HexD3Lib.Defs
public import HexD3Lib.N_G1

@[expose] public section

namespace HexD3

theorem integerInterval_eq_Ico (lo hi : ℤ) : integerInterval lo hi = Finset.Ico lo hi := by
  ext x
  simp only [integerInterval, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨i, hi', rfl⟩
    have hi'' : (i : ℤ) < hi - lo := by omega
    omega
  · rintro ⟨hl, hh⟩
    refine ⟨(x - lo).toNat, ?_, ?_⟩ <;> omega

theorem mem_cellsInBounds_iff {B : GridBounds} {c : Cell} :
    c ∈ cellsInBounds B ↔ cellRegion c ⊆ B.toRegion := by
  have hm : c ∈ cellsInBounds B ↔
      (B.aLo ≤ c.a ∧ c.a < B.aHi) ∧ (B.bLo ≤ c.b ∧ c.b < B.bHi) ∧
      B.sumLo ≤ baseOfSum c ∧ baseOfSum c + 1 ≤ B.sumHi := by
    rcases c with ⟨a, b, l⟩
    cases l <;> simp [cellsInBounds, integerInterval_eq_Ico, Finset.mem_image, Cell.mk.injEq, and_assoc]
  rw [hm]
  rcases c with ⟨a, b, l⟩
  cases l <;> simp only [baseOfSum, Bool.false_eq_true, ↓reduceIte, add_zero,
    cellRegion, GridBounds.toRegion, Set.subset_def, Set.mem_ofPred_eq]
  all_goals
    constructor
    · rintro ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, hs, hs'⟩ p ⟨p1,p2,p3,p4,p5⟩
      have haR : (B.aLo : ℝ) ≤ a := by exact_mod_cast ha
      have haR' : (a : ℝ) + 1 ≤ B.aHi := by exact_mod_cast (show a + 1 ≤ B.aHi by omega)
      have hbR : (B.bLo : ℝ) ≤ b := by exact_mod_cast hb
      have hbR' : (b : ℝ) + 1 ≤ B.bHi := by exact_mod_cast (show b + 1 ≤ B.bHi by omega)
      have hsR := (Int.cast_le (R := ℝ)).mpr hs
      have hsR' := (Int.cast_le (R := ℝ)).mpr hs'
      push_cast at hsR hsR'
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · intro h
      have h1 := h ((a : ℝ), (b : ℝ) + 1) (by simp <;> linarith)
      have h2 := h ((a : ℝ) + 1, (b : ℝ)) (by simp <;> linarith)
      simp only [Prod.fst, Prod.snd] at h1 h2
      rcases h1 with ⟨h11,h12,h13,h14,h15,h16⟩
      rcases h2 with ⟨h21,h22,h23,h24,h25,h26⟩
      have j1 : B.aLo ≤ a := by exact_mod_cast h11
      have j2 : a + 1 ≤ B.aHi := by exact_mod_cast h22
      have j3 : B.bLo ≤ b := by exact_mod_cast h23
      have j4 : b + 1 ≤ B.bHi := by exact_mod_cast h14
      first
      | have h3 := h ((a : ℝ) + 1, (b : ℝ) + 1) (by simp <;> linarith)
        simp only [Prod.fst, Prod.snd] at h3
        have j5 : B.sumLo ≤ a + b + 1 := by exact_mod_cast (show (B.sumLo : ℝ) ≤ (a : ℝ) + (b : ℝ) + 1 by linarith [h15])
        have j6 : a + b + 2 ≤ B.sumHi := by exact_mod_cast (show (a : ℝ) + (b : ℝ) + 2 ≤ B.sumHi by linarith [h3.2.2.2.2.2])
        omega
      | have h3 := h ((a : ℝ), (b : ℝ)) (by simp <;> linarith)
        simp only [Prod.fst, Prod.snd] at h3
        have j5 : B.sumLo ≤ a + b := by exact_mod_cast h3.2.2.2.2.1
        have j6 : a + b + 1 ≤ B.sumHi := by exact_mod_cast (show (a : ℝ) + (b : ℝ) + 1 ≤ B.sumHi by linarith [h16])
        omega

lemma aux_G2_region_subset (B : GridBounds) : region (cellsInBounds B) ⊆ B.toRegion := by
  intro p hp
  simp only [region, Set.mem_iUnion] at hp
  obtain ⟨c, hc, hp⟩ := hp
  exact (mem_cellsInBounds_iff.mp hc) hp

lemma aux_G2_region_closed (B : GridBounds) : IsClosed (region (cellsInBounds B)) := by
  classical
  simp only [region]
  exact isClosed_biUnion_finset (fun c _ => (cell_closed_convex c).1)

lemma aux_G2_strict_upper (S : Set Point) (f : ℝ → Point) (hf : Continuous f)
    (t k : ℝ) (ht : f t ∈ interior S) (h : ∀ x, f x ∈ S → x ≤ k) : t < k := by
  have hmem : t ∈ interior (f ⁻¹' S) :=
    preimage_interior_subset_interior_preimage hf ht
  have hsub : f ⁻¹' S ⊆ Set.Iic k := by
    intro x hx
    exact h x hx
  have := interior_mono hsub hmem
  simpa only [interior_Iic, Set.mem_Iio] using this

lemma aux_G2_strict_lower (S : Set Point) (f : ℝ → Point) (hf : Continuous f)
    (t k : ℝ) (ht : f t ∈ interior S) (h : ∀ x, f x ∈ S → k ≤ x) : k < t := by
  have hmem : t ∈ interior (f ⁻¹' S) :=
    preimage_interior_subset_interior_preimage hf ht
  have hsub : f ⁻¹' S ⊆ Set.Ici k := by
    intro x hx
    exact h x hx
  have := interior_mono hsub hmem
  simpa only [interior_Ici, Set.mem_Ioi] using this

theorem gridBounds_interior (B : GridBounds) :
    interior B.toRegion =
      {p | (B.aLo : ℝ) < p.1 ∧ p.1 < (B.aHi : ℝ) ∧
           (B.bLo : ℝ) < p.2 ∧ p.2 < (B.bHi : ℝ) ∧
           (B.sumLo : ℝ) < p.1 + p.2 ∧ p.1 + p.2 < (B.sumHi : ℝ)} := by
  ext p
  constructor
  · intro hp
    have h1 := aux_G2_strict_lower B.toRegion (fun t => (t, p.2)) (by fun_prop)
      p.1 B.aLo (by simpa using hp) (by intro x hx; exact hx.1)
    have h2 := aux_G2_strict_upper B.toRegion (fun t => (t, p.2)) (by fun_prop)
      p.1 B.aHi (by simpa using hp) (by intro x hx; exact hx.2.1)
    have h3 := aux_G2_strict_lower B.toRegion (fun t => (p.1, t)) (by fun_prop)
      p.2 B.bLo (by simpa using hp) (by intro x hx; exact hx.2.2.1)
    have h4 := aux_G2_strict_upper B.toRegion (fun t => (p.1, t)) (by fun_prop)
      p.2 B.bHi (by simpa using hp) (by intro x hx; exact hx.2.2.2.1)
    have h5 := aux_G2_strict_lower B.toRegion (fun t => (t - p.2, p.2)) (by fun_prop)
      (p.1 + p.2) B.sumLo (by simpa using hp) (by intro x hx; simp only [GridBounds.toRegion, Set.mem_setOf_eq] at hx; linarith [hx.2.2.2.2.1])
    have h6 := aux_G2_strict_upper B.toRegion (fun t => (t - p.2, p.2)) (by fun_prop)
      (p.1 + p.2) B.sumHi (by simpa using hp) (by intro x hx; simp only [GridBounds.toRegion, Set.mem_setOf_eq] at hx; linarith [hx.2.2.2.2.2])
    exact ⟨h1,h2,h3,h4,h5,h6⟩
  · intro hp
    apply interior_maximal _ _ hp
    · intro q hq
      exact ⟨le_of_lt hq.1, le_of_lt hq.2.1, le_of_lt hq.2.2.1,
        le_of_lt hq.2.2.2.1, le_of_lt hq.2.2.2.2.1, le_of_lt hq.2.2.2.2.2⟩
    · have cf : Continuous (fun q : Point => q.1) := continuous_fst
      have cs : Continuous (fun q : Point => q.2) := continuous_snd
      have hOpen : IsOpen ({q : Point | (B.aLo : ℝ) < q.1} ∩
          {q : Point | q.1 < (B.aHi : ℝ)} ∩ {q : Point | (B.bLo : ℝ) < q.2} ∩
          {q : Point | q.2 < (B.bHi : ℝ)} ∩ {q : Point | (B.sumLo : ℝ) < q.1 + q.2} ∩
          {q : Point | q.1 + q.2 < (B.sumHi : ℝ)}) := by
        exact (((((isOpen_lt continuous_const cf).inter
          (isOpen_lt cf continuous_const)).inter
          (isOpen_lt continuous_const cs)).inter
          (isOpen_lt cs continuous_const)).inter
          (isOpen_lt continuous_const (cf.add cs))).inter
          (isOpen_lt (cf.add cs) continuous_const)
      convert hOpen using 1 <;> ext q <;> simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] <;> tauto


lemma aux_G2_interior_cell_bounds {B : GridBounds} {c : Cell} {p : Point}
    (hp : p ∈ B.toRegion) (hc : p ∈ interior (cellRegion c)) :
    c ∈ cellsInBounds B := by
  let C : GridBounds := ⟨c.a, c.a + 1, c.b, c.b + 1, baseOfSum c, baseOfSum c + 1⟩
  have heq : cellRegion c = C.toRegion := by
    rcases c with ⟨a,b,l⟩
    cases l <;> simp [cellRegion, GridBounds.toRegion, C, baseOfSum] <;> ext q <;> simp <;> intros <;> linarith
  rw [heq, gridBounds_interior] at hc
  change (B.aLo : ℝ) ≤ p.1 ∧ p.1 ≤ B.aHi ∧
    (B.bLo : ℝ) ≤ p.2 ∧ p.2 ≤ B.bHi ∧
    (B.sumLo : ℝ) ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ B.sumHi at hp
  change (c.a : ℝ) < p.1 ∧ p.1 < ((c.a + 1 : ℤ) : ℝ) ∧
    (c.b : ℝ) < p.2 ∧ p.2 < ((c.b + 1 : ℤ) : ℝ) ∧
    (baseOfSum c : ℝ) < p.1 + p.2 ∧ p.1 + p.2 < ((baseOfSum c + 1 : ℤ) : ℝ) at hc
  have a1 : B.aLo < c.a + 1 := by exact_mod_cast (show (B.aLo : ℝ) < ((c.a + 1 : ℤ) : ℝ) by linarith [hp.1, hc.2.1])
  have a2 : c.a < B.aHi := by exact_mod_cast (show (c.a : ℝ) < (B.aHi : ℝ) by linarith [hc.1, hp.2.1])
  have b1 : B.bLo < c.b + 1 := by exact_mod_cast (show (B.bLo : ℝ) < ((c.b + 1 : ℤ) : ℝ) by linarith [hp.2.2.1, hc.2.2.2.1])
  have b2 : c.b < B.bHi := by exact_mod_cast (show (c.b : ℝ) < (B.bHi : ℝ) by linarith [hc.2.2.1, hp.2.2.2.1])
  have s1 : B.sumLo < baseOfSum c + 1 := by exact_mod_cast (show (B.sumLo : ℝ) < ((baseOfSum c + 1 : ℤ) : ℝ) by linarith [hp.2.2.2.2.1, hc.2.2.2.2.2])
  have s2 : baseOfSum c < B.sumHi := by exact_mod_cast (show (baseOfSum c : ℝ) < (B.sumHi : ℝ) by linarith [hc.2.2.2.2.1, hp.2.2.2.2.2])
  have hm : c ∈ cellsInBounds B ↔
      (B.aLo ≤ c.a ∧ c.a < B.aHi) ∧ (B.bLo ≤ c.b ∧ c.b < B.bHi) ∧
      B.sumLo ≤ baseOfSum c ∧ baseOfSum c + 1 ≤ B.sumHi := by
    rcases c with ⟨a, b, l⟩
    cases l <;> simp [cellsInBounds, integerInterval_eq_Ico, Finset.mem_image, Cell.mk.injEq, and_assoc]
  apply hm.mpr
  omega

lemma aux_G2_gridline_closed (d : Fin 3) (k : ℤ) : IsClosed (gridLine d k) := by
  fin_cases d <;> simp [gridLine, axisCoord]
  · exact isClosed_eq continuous_fst continuous_const
  · exact isClosed_eq continuous_snd continuous_const
  · exact isClosed_eq (continuous_fst.add continuous_snd) continuous_const

lemma aux_G2_gridline_empty_interior (d : Fin 3) (k : ℤ) : interior (gridLine d k) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  fin_cases d
  · have ht := aux_G2_strict_upper (gridLine 0 k) (fun t => (t, p.2)) (by fun_prop)
      p.1 k (by simpa using hp) (by intro x hx; simpa [gridLine, axisCoord] using le_of_eq hx)
    have he : p ∈ gridLine 0 k := interior_subset hp
    simp [gridLine, axisCoord] at he
    linarith
  · have ht := aux_G2_strict_upper (gridLine 1 k) (fun t => (p.1, t)) (by fun_prop)
      p.2 k (by simpa using hp) (by intro x hx; simpa [gridLine, axisCoord] using le_of_eq hx)
    have he : p ∈ gridLine 1 k := interior_subset hp
    simp [gridLine, axisCoord] at he
    linarith
  · have ht := aux_G2_strict_upper (gridLine 2 k) (fun t => (t - p.2, p.2)) (by fun_prop)
      (p.1 + p.2) k (by simpa using hp) (by intro x hx; simp [gridLine, axisCoord] at hx; linarith)
    have he : p ∈ gridLine 2 k := interior_subset hp
    simp [gridLine, axisCoord] at he
    linarith

lemma aux_G2_grid_compl_dense : Dense gridBoundaryᶜ := by
  have h : Dense (⋂ z : Fin 3 × ℤ, (gridLine z.1 z.2)ᶜ) := by
    apply dense_iInter_of_isOpen
    · intro z
      exact (aux_G2_gridline_closed z.1 z.2).isOpen_compl
    · intro z
      exact interior_eq_empty_iff_dense_compl.mp (aux_G2_gridline_empty_interior z.1 z.2)
  convert h using 1
  ext p
  simp [gridBoundary]

lemma aux_G2_bounds_convex (B : GridBounds) : Convex ℝ B.toRegion := by
  intro x hx y hy a b ha hb hab
  change (B.aLo : ℝ) ≤ x.1 ∧ x.1 ≤ B.aHi ∧ (B.bLo : ℝ) ≤ x.2 ∧
    x.2 ≤ B.bHi ∧ (B.sumLo : ℝ) ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ B.sumHi at hx
  change (B.aLo : ℝ) ≤ y.1 ∧ y.1 ≤ B.aHi ∧ (B.bLo : ℝ) ≤ y.2 ∧
    y.2 ≤ B.bHi ∧ (B.sumLo : ℝ) ≤ y.1 + y.2 ∧ y.1 + y.2 ≤ B.sumHi at hy
  change (B.aLo : ℝ) ≤ (a • x + b • y).1 ∧ (a • x + b • y).1 ≤ B.aHi ∧
    (B.bLo : ℝ) ≤ (a • x + b • y).2 ∧ (a • x + b • y).2 ≤ B.bHi ∧
    (B.sumLo : ℝ) ≤ (a • x + b • y).1 + (a • x + b • y).2 ∧
    (a • x + b • y).1 + (a • x + b • y).2 ≤ B.sumHi
  change (B.aLo : ℝ) ≤ a * x.1 + b * y.1 ∧ a * x.1 + b * y.1 ≤ B.aHi ∧
    (B.bLo : ℝ) ≤ a * x.2 + b * y.2 ∧ a * x.2 + b * y.2 ≤ B.bHi ∧
    (B.sumLo : ℝ) ≤ (a * x.1 + b * y.1) + (a * x.2 + b * y.2) ∧
    (a * x.1 + b * y.1) + (a * x.2 + b * y.2) ≤ B.sumHi
  rcases hx with ⟨hx1,hx2,hx3,hx4,hx5,hx6⟩
  rcases hy with ⟨hy1,hy2,hy3,hy4,hy5,hy6⟩
  have e1 := congrArg (fun t : ℝ => t * (B.aLo : ℝ)) hab
  have e2 := congrArg (fun t : ℝ => t * (B.aHi : ℝ)) hab
  have e3 := congrArg (fun t : ℝ => t * (B.bLo : ℝ)) hab
  have e4 := congrArg (fun t : ℝ => t * (B.bHi : ℝ)) hab
  have e5 := congrArg (fun t : ℝ => t * (B.sumLo : ℝ)) hab
  have e6 := congrArg (fun t : ℝ => t * (B.sumHi : ℝ)) hab
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · nlinarith only [e1, mul_nonneg ha (sub_nonneg.mpr hx1), mul_nonneg hb (sub_nonneg.mpr hy1)]
  · nlinarith only [e2, mul_nonneg ha (sub_nonneg.mpr hx2), mul_nonneg hb (sub_nonneg.mpr hy2)]
  · nlinarith only [e3, mul_nonneg ha (sub_nonneg.mpr hx3), mul_nonneg hb (sub_nonneg.mpr hy3)]
  · nlinarith only [e4, mul_nonneg ha (sub_nonneg.mpr hx4), mul_nonneg hb (sub_nonneg.mpr hy4)]
  · nlinarith only [e5, mul_nonneg ha (sub_nonneg.mpr hx5), mul_nonneg hb (sub_nonneg.mpr hy5)]
  · nlinarith only [e6, mul_nonneg ha (sub_nonneg.mpr hx6), mul_nonneg hb (sub_nonneg.mpr hy6)]

theorem cellsInBounds_region {B : GridBounds} (h : (interior B.toRegion).Nonempty) :
    region (cellsInBounds B) = B.toRegion := by
  apply Set.Subset.antisymm (aux_G2_region_subset B)
  have hd : interior B.toRegion ⊆ closure (interior B.toRegion ∩ gridBoundaryᶜ) :=
    aux_G2_grid_compl_dense.open_subset_closure_inter isOpen_interior
  have hc : interior B.toRegion ∩ gridBoundaryᶜ ⊆ region (cellsInBounds B) := by
    intro p hp
    obtain ⟨c, hc, _⟩ := off_grid_unique_cell hp.2
    have hm : c ∈ cellsInBounds B := aux_G2_interior_cell_bounds (interior_subset hp.1) hc.1
    simp only [region, Set.mem_iUnion]
    exact ⟨c, hm, hc.2⟩
  have hi : interior B.toRegion ⊆ region (cellsInBounds B) :=
    fun p hp => (aux_G2_region_closed B).closure_subset_iff.mpr hc (hd hp)
  have he := (aux_G2_bounds_convex B).closure_interior_eq_closure_of_nonempty_interior h
  intro p hp
  have hp' : p ∈ closure (interior B.toRegion) := by rw [he]; exact subset_closure hp
  exact (aux_G2_region_closed B).closure_subset_iff.mpr hi hp'

end HexD3
