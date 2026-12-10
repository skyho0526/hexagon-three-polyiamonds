module

public import HexD3Lib.Defs

@[expose] public section

namespace HexD3

def aux_G1_open (c : Cell) : Set Point :=
  {p | (c.a : ℝ) < p.1 ∧ p.1 < (c.a : ℝ) + 1 ∧
       (c.b : ℝ) < p.2 ∧ p.2 < (c.b : ℝ) + 1 ∧
       if c.lower then p.1 + p.2 < (c.a : ℝ) + (c.b : ℝ) + 1
       else (c.a : ℝ) + (c.b : ℝ) + 1 < p.1 + p.2}

lemma aux_G1_open_interior (c : Cell) : aux_G1_open c ⊆ interior (cellRegion c) := by
  apply interior_maximal
  · intro p hp
    simp only [aux_G1_open, Set.mem_setOf_eq] at hp
    simp only [cellRegion, Set.mem_setOf_eq]
    rcases hp with ⟨h₁,h₂,h₃,h₄,h₅⟩
    refine ⟨h₁.le,h₂.le,h₃.le,h₄.le, ?_⟩
    cases hc : c.lower <;> simp_all <;> linarith
  · cases hc : c.lower <;> simp only [aux_G1_open, hc, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false]
    all_goals
      simp only [Set.ofPred_and]
      apply IsOpen.inter (isOpen_lt continuous_const continuous_fst)
      apply IsOpen.inter (isOpen_lt continuous_fst continuous_const)
      apply IsOpen.inter (isOpen_lt continuous_const continuous_snd)
      apply IsOpen.inter (isOpen_lt continuous_snd continuous_const)
      first | exact isOpen_lt continuous_const (continuous_fst.add continuous_snd) | exact isOpen_lt (continuous_fst.add continuous_snd) continuous_const

theorem cell_self_and_unique (c : Cell) :
    cellCenter c ∈ interior (cellRegion c) ∧
    ∀ d : Cell, cellCenter c ∈ cellRegion d → d = c := by
  constructor
  · apply aux_G1_open_interior
    cases hc : c.lower <;> simp [aux_G1_open, cellCenter, hc] <;> norm_num <;> linarith
  · intro d hd
    have h := hd
    simp only [cellRegion, Set.mem_ofPred_eq, cellCenter] at h
    have ha : d.a = c.a := by
      have h₁ : (d.a : ℝ) < (c.a : ℝ) + 1 := by cases hc : c.lower <;> simp [hc] at h <;> linarith [h.1]
      have h₂ : (c.a : ℝ) < (d.a : ℝ) + 1 := by cases hc : c.lower <;> simp [hc] at h <;> linarith [h.2.1]
      have h₃ : d.a < c.a + 1 := by exact_mod_cast h₁
      have h₄ : c.a < d.a + 1 := by exact_mod_cast h₂
      omega
    have hb : d.b = c.b := by
      have h₁ : (d.b : ℝ) < (c.b : ℝ) + 1 := by cases hc : c.lower <;> simp [hc] at h <;> linarith [h.2.2.1]
      have h₂ : (c.b : ℝ) < (d.b : ℝ) + 1 := by cases hc : c.lower <;> simp [hc] at h <;> linarith [h.2.2.2.1]
      have h₃ : d.b < c.b + 1 := by exact_mod_cast h₁
      have h₄ : c.b < d.b + 1 := by exact_mod_cast h₂
      omega
    cases c with
    | mk a b l =>
      cases d with
      | mk x y m =>
        simp only at ha hb
        subst x; subst y
        cases l <;> cases m <;> simp_all [cellRegion, cellCenter] <;> linarith

theorem cell_closed_convex (c : Cell) :
    IsClosed (cellRegion c) ∧ Convex ℝ (cellRegion c) := by
  constructor
  · cases hc : c.lower <;> simp only [cellRegion, hc, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false]
    all_goals
      simp only [Set.ofPred_and]
      apply IsClosed.inter (isClosed_le continuous_const continuous_fst)
      apply IsClosed.inter (isClosed_le continuous_fst continuous_const)
      apply IsClosed.inter (isClosed_le continuous_const continuous_snd)
      apply IsClosed.inter (isClosed_le continuous_snd continuous_const)
      first | exact isClosed_le continuous_const (continuous_fst.add continuous_snd) | exact isClosed_le (continuous_fst.add continuous_snd) continuous_const
  · intro x hx y hy a b ha hb hab
    simp only [cellRegion, Set.mem_setOf_eq] at hx hy ⊢
    cases hc : c.lower <;> simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false] at hx hy ⊢ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
      rcases hx with ⟨hx1,hx2,hx3,hx4,hx5⟩ <;> rcases hy with ⟨hy1,hy2,hy3,hy4,hy5⟩ <;>
      (have hA : (a+b) * (c.a : ℝ) = (c.a : ℝ) := by rw [hab, one_mul];
       have hB : (a+b) * (c.b : ℝ) = (c.b : ℝ) := by rw [hab, one_mul];
       (repeat' constructor) <;> nlinarith [mul_nonneg ha (sub_nonneg.mpr hx1), mul_nonneg hb (sub_nonneg.mpr hy1), mul_nonneg ha (sub_nonneg.mpr hx2), mul_nonneg hb (sub_nonneg.mpr hy2), mul_nonneg ha (sub_nonneg.mpr hx3), mul_nonneg hb (sub_nonneg.mpr hy3), mul_nonneg ha (sub_nonneg.mpr hx4), mul_nonneg hb (sub_nonneg.mpr hy4), mul_nonneg ha (sub_nonneg.mpr hx5), mul_nonneg hb (sub_nonneg.mpr hy5)])

lemma aux_G1_off_grid {p : Point} (hp : p ∉ gridBoundary) :
    (∀ k : ℤ, p.1 ≠ k) ∧ (∀ k : ℤ, p.2 ≠ k) ∧ (∀ k : ℤ, p.1 + p.2 ≠ k) := by
  simp only [gridBoundary, Set.mem_iUnion, gridLine, Set.mem_ofPred_eq, not_exists] at hp
  refine ⟨?_, ?_, ?_⟩
  · intro k; simpa [axisCoord] using hp 0 k
  · intro k; simpa [axisCoord] using hp 1 k
  · intro k; simpa [axisCoord] using hp 2 k

lemma aux_G1_mem_open {p : Point} (hp : p ∉ gridBoundary) {c : Cell}
    (hc : p ∈ cellRegion c) : p ∈ aux_G1_open c := by
  obtain ⟨h₁,h₂,h₃⟩ := aux_G1_off_grid hp
  simp only [cellRegion, Set.mem_ofPred_eq] at hc
  simp only [aux_G1_open, Set.mem_ofPred_eq]
  have ha : p.1 ≠ (c.a : ℝ) + 1 := by simpa using h₁ (c.a + 1)
  have hb : p.2 ≠ (c.b : ℝ) + 1 := by simpa using h₂ (c.b + 1)
  have hs : p.1 + p.2 ≠ (c.a : ℝ) + (c.b : ℝ) + 1 := by simpa using h₃ (c.a + c.b + 1)
  rcases hc with ⟨a,b,d,e,f⟩
  refine ⟨lt_of_le_of_ne a (Ne.symm (h₁ c.a)), lt_of_le_of_ne b ha,
    lt_of_le_of_ne d (Ne.symm (h₂ c.b)), lt_of_le_of_ne e hb, ?_⟩
  cases hl : c.lower <;> simp [hl] at f ⊢
  · exact lt_of_le_of_ne f (Ne.symm hs)
  · exact lt_of_le_of_ne f hs

theorem off_grid_unique_cell {p : Point} (hp : p ∉ gridBoundary) :
    ∃! c : Cell, p ∈ interior (cellRegion c) ∧ p ∈ cellRegion c := by
  let a : ℤ := ⌊p.1⌋
  let b : ℤ := ⌊p.2⌋
  have ha := Int.floor_le p.1
  have hb := Int.floor_le p.2
  have ha' := Int.lt_floor_add_one p.1
  have hb' := Int.lt_floor_add_one p.2
  change (a : ℝ) ≤ p.1 at ha
  change (b : ℝ) ≤ p.2 at hb
  change p.1 < (a : ℝ) + 1 at ha'
  change p.2 < (b : ℝ) + 1 at hb'
  let c : Cell := ⟨a, b, decide (p.1 + p.2 < (a : ℝ) + (b : ℝ) + 1)⟩
  have hc : p ∈ cellRegion c := by
    simp only [cellRegion, Set.mem_ofPred_eq, c]
    refine ⟨ha, ha'.le, hb, hb'.le, ?_⟩
    split <;> simp_all <;> linarith
  refine ⟨c, ⟨aux_G1_open_interior c (aux_G1_mem_open hp hc), hc⟩, ?_⟩
  intro d hd
  have h := aux_G1_mem_open hp hd.2
  simp only [aux_G1_open, Set.mem_ofPred_eq] at h
  have hda : d.a = a := by
    have h₁ : d.a < a + 1 := by exact_mod_cast (show (d.a : ℝ) < (a : ℝ) + 1 by linarith [h.1, ha'])
    have h₂ : a < d.a + 1 := by exact_mod_cast (show (a : ℝ) < (d.a : ℝ) + 1 by linarith [h.2.1, ha])
    omega
  have hdb : d.b = b := by
    have h₁ : d.b < b + 1 := by exact_mod_cast (show (d.b : ℝ) < (b : ℝ) + 1 by linarith [h.2.2.1, hb'])
    have h₂ : b < d.b + 1 := by exact_mod_cast (show (b : ℝ) < (d.b : ℝ) + 1 by linarith [h.2.2.2.1, hb])
    omega
  cases d with
  | mk da db dl =>
    simp only at hda hdb
    subst da; subst db
    cases dl <;> simp_all [c, aux_G1_open] <;> linarith

theorem frontier_cell_subset_grid (c : Cell) : frontier (cellRegion c) ⊆ gridBoundary := by
  intro p hp
  by_contra h
  have hc : p ∈ cellRegion c := (cell_closed_convex c).1.closure_eq ▸ (frontier_subset_closure hp)
  have hi := aux_G1_open_interior c (aux_G1_mem_open h hc)
  exact (mem_frontier_iff_notMem_interior hc).mp hp hi

end HexD3
