module

public import HexD3Lib.N_G5
public import HexD3Lib.N_G1
public import HexD3Lib.N_G3
public import HexD3Lib.N_G4

@[expose] public section

namespace HexD3

theorem aux_G6_junction_on_grid {n : ℤ} {P : Fin 3 → Piece}
    (h : IsPartition n P) {p : Point} (hp : JunctionAt n P p) :
    p ∈ gridBoundary := by
  classical
  by_contra hn
  have hc (i : Fin 3) : ∃ c ∈ P i, p ∈ interior (cellRegion c) ∧ p ∈ cellRegion c := by
    have hm := hp.2 i
    simp only [region, Set.mem_iUnion] at hm
    obtain ⟨c, hcp, hpc⟩ := hm
    have hfront : p ∉ frontier (cellRegion c) := fun ht => hn (frontier_cell_subset_grid c ht)
    have hi : p ∈ interior (cellRegion c) := by
      have : p ∈ closure (cellRegion c) := subset_closure hpc
      have : p ∉ closure (cellRegion c) \ interior (cellRegion c) := hfront
      exact Classical.byContradiction (fun hn' => this ⟨‹p ∈ closure (cellRegion c)›, hn'⟩)
    exact ⟨c, hcp, hi, hpc⟩
  obtain ⟨c, hc0, hc0p⟩ := hc 0
  obtain ⟨d, hd1, hd1p⟩ := hc 1
  obtain ⟨e, he, heuniq⟩ := off_grid_unique_cell hn
  have hcd : c = d := (heuniq c hc0p).trans (heuniq d hd1p).symm
  have hdis := (partition_cells h).1 (show (0 : Fin 3) ≠ 1 by decide)
  exact Finset.disjoint_left.mp hdis hc0 (hcd ▸ hd1)

theorem aux_G6_interface_on_grid {n : ℤ} {P : Fin 3 → Piece}
    (h : IsPartition n P) {i j : Fin 3} (hij : i ≠ j)
    {p : Point} (hp : p ∈ interface P i j) : p ∈ gridBoundary := by
  classical
  by_contra hn
  have hc (i : Fin 3) (hm : p ∈ region (P i)) :
      ∃ c ∈ P i, p ∈ interior (cellRegion c) ∧ p ∈ cellRegion c := by
    simp only [region, Set.mem_iUnion] at hm
    obtain ⟨c, hcp, hpc⟩ := hm
    have hfront : p ∉ frontier (cellRegion c) := fun ht => hn (frontier_cell_subset_grid c ht)
    have hi : p ∈ interior (cellRegion c) := by
      have hcl : p ∈ closure (cellRegion c) := subset_closure hpc
      have hnot : p ∉ closure (cellRegion c) \ interior (cellRegion c) := hfront
      exact Classical.byContradiction (fun hn' => hnot ⟨hcl, hn'⟩)
    exact ⟨c, hcp, hi, hpc⟩
  obtain ⟨c, hc0, hc0p⟩ := hc i hp.1
  obtain ⟨d, hd1, hd1p⟩ := hc j hp.2
  obtain ⟨e, he, heuniq⟩ := off_grid_unique_cell hn
  have hcd : c = d := (heuniq c hc0p).trans (heuniq d hd1p).symm
  have hdis := (partition_cells h).1 hij
  exact Finset.disjoint_left.mp hdis hc0 (hcd ▸ hd1)

theorem aux_G6_local_cover {n : ℤ} {P : Fin 3 → Piece}
    (h : IsPartition n P) {i j : Fin 3} (hij : i ≠ j)
    {p : Point} (hp : p ∈ interface P i j)
    (hpint : p ∈ interior (hex n)) (hno : ¬ JunctionAt n P p) :
    ∃ U : Set Point, IsOpen U ∧ p ∈ U ∧
      U ⊆ region (P i) ∪ region (P j) := by
  classical
  have hk : ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by
    fin_cases i <;> fin_cases j <;> simp_all <;> first
      | exact ⟨2, by decide, by decide, by intro l; fin_cases l <;> simp⟩
      | exact ⟨1, by decide, by decide, by intro l; fin_cases l <;> simp⟩
      | exact ⟨0, by decide, by decide, by intro l; fin_cases l <;> simp⟩
  obtain ⟨k, hki, hkj, hall⟩ := hk
  have hpk : p ∉ region (P k) := by
    intro hmem
    apply hno
    refine ⟨hpint, ?_⟩
    intro l
    rcases hall l with rfl | rfl | rfl
    · exact hp.1
    · exact hp.2
    · exact hmem
  refine ⟨interior (hex n) ∩ (region (P k))ᶜ, ?_, ⟨hpint, hpk⟩, ?_⟩
  · exact isOpen_interior.inter (polyiamond_closed_solid (h.1 k)).1.isOpen_compl
  · intro q hq
    have hqhex : q ∈ hex n := interior_subset hq.1
    rw [← h.2.1] at hqhex
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hqhex
    rcases hall l with rfl | rfl | rfl
    · exact Or.inl hl
    · exact Or.inr hl
    · exact False.elim (hq.2 hl)

theorem aux_G6_junction_three_cells {n : ℤ} {P : Fin 3 → Piece}
    (h : IsPartition n P) {p : Point} (hp : JunctionAt n P p) :
    ∃ c : Fin 3 → Cell, Function.Injective c ∧ ∀ i, c i ∈ P i ∧ p ∈ cellRegion (c i) := by
  classical
  have hexists (i : Fin 3) : ∃ c, c ∈ P i ∧ p ∈ cellRegion c := by
    have hm := hp.2 i
    simp only [region, Set.mem_iUnion] at hm
    obtain ⟨c, hcp, hpc⟩ := hm
    exact ⟨c, hcp, hpc⟩
  choose c hc using hexists
  refine ⟨c, ?_, hc⟩
  intro i j heq
  by_contra hij
  have hd := (partition_cells h).1 hij
  exact Finset.disjoint_left.mp hd (hc i).1 (heq ▸ (hc j).1)

theorem aux_G6_three_cells_not_same_base (c : Fin 3 → Cell)
    (hc : Function.Injective c) :
    ¬ ((c 0).a = (c 1).a ∧ (c 0).a = (c 2).a ∧
       (c 0).b = (c 1).b ∧ (c 0).b = (c 2).b) := by
  intro ⟨ha01, ha02, hb01, hb02⟩
  have hd01 : c 0 ≠ c 1 := fun he => by
    have := hc he
    exact (by decide : (0 : Fin 3) ≠ 1) this
  have hd02 : c 0 ≠ c 2 := fun he => by
    have := hc he
    exact (by decide : (0 : Fin 3) ≠ 2) this
  have hd12 : c 1 ≠ c 2 := fun he => by
    have := hc he
    exact (by decide : (1 : Fin 3) ≠ 2) this
  have hl01 : (c 0).lower ≠ (c 1).lower := by
    intro hl
    apply hd01
    cases h0 : c 0 with
    | mk a b l =>
      cases h1 : c 1 with
      | mk a' b' l' =>
        simp_all
  have hl02 : (c 0).lower ≠ (c 2).lower := by
    intro hl
    apply hd02
    cases h0 : c 0 with
    | mk a b l =>
      cases h2 : c 2 with
      | mk a' b' l' =>
        simp_all
  have hl12 : (c 1).lower ≠ (c 2).lower := by
    intro hl
    apply hd12
    cases h1 : c 1 with
    | mk a b l =>
      cases h2 : c 2 with
      | mk a' b' l' =>
        simp_all
  generalize h0 : (c 0).lower = b0 at hl01 hl02
  generalize h1 : (c 1).lower = b1 at hl01 hl12
  generalize h2 : (c 2).lower = b2 at hl02 hl12
  cases b0 <;> cases b1 <;> cases b2 <;> simp_all

theorem aux_G6_junction_some_integer_coord {n : ℤ} {P : Fin 3 → Piece}
    (h : IsPartition n P) {p : Point} (hp : JunctionAt n P p) :
    (∃ a : ℤ, p.1 = (a : ℝ)) ∨ ∃ b : ℤ, p.2 = (b : ℝ) := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨c, hcinj, hc⟩ := aux_G6_junction_three_cells h hp
  have ha (i : Fin 3) : (c i).a = ⌊p.1⌋ := by
    have hm := (hc i).2
    simp only [cellRegion, Set.mem_ofPred_eq] at hm
    have hlt : p.1 < ((c i).a : ℝ) + 1 := by
      have hne : p.1 ≠ ((c i).a : ℝ) + 1 := by
        intro he
        apply hn.1 ((c i).a + 1)
        simpa using he
      exact lt_of_le_of_ne hm.2.1 hne
    exact (Int.floor_eq_iff.mpr ⟨hm.1, hlt⟩).symm
  have hb (i : Fin 3) : (c i).b = ⌊p.2⌋ := by
    have hm := (hc i).2
    simp only [cellRegion, Set.mem_ofPred_eq] at hm
    have hlt : p.2 < ((c i).b : ℝ) + 1 := by
      have hne : p.2 ≠ ((c i).b : ℝ) + 1 := by
        intro he
        apply hn.2 ((c i).b + 1)
        simpa using he
      exact lt_of_le_of_ne hm.2.2.2.1 hne
    exact (Int.floor_eq_iff.mpr ⟨hm.2.2.1, hlt⟩).symm
  apply aux_G6_three_cells_not_same_base c hcinj
  exact ⟨(ha 0).trans (ha 1).symm, (ha 0).trans (ha 2).symm,
    (hb 0).trans (hb 1).symm, (hb 0).trans (hb 2).symm⟩

lemma open_pos_smul {U : Set Point} (hU : IsOpen U) {x : Point} (hx : x ∈ U)
    (v : Point) : ∃ t : ℝ, 0 < t ∧ x + t • v ∈ U := by
  let f : ℝ → Point := fun t => x + t • v
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : (0 : ℝ) ∈ f ⁻¹' U := by simpa [f] using hx
  obtain ⟨e, he, hsub⟩ := Metric.mem_nhds_iff.mp ((hU.preimage hf).mem_nhds h0)
  have ht : e / 2 ∈ Metric.ball (0 : ℝ) e := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  exact ⟨e / 2, by linarith, hsub ht⟩

private lemma linear_positive {f : Point →L[ℝ] ℝ} (hf : f ≠ 0) :
    ∃ v : Point, 0 < f v := by
  by_contra! hn
  apply hf
  apply ContinuousLinearMap.ext
  intro v
  have h1 := hn v
  have h2 := hn (-v)
  simp only [map_neg] at h2
  change f v = 0
  linarith

private lemma weak_side_of_local_cover {U A B : Set Point} (hU : IsOpen U)
    (hc : IsClosed A) (hcover : U ⊆ A ∪ B) {f : Point →L[ℝ] ℝ} (hf : f ≠ 0)
    {c : ℝ} (hA : ∀ x ∈ A, f x ≤ c) (hB : ∀ x ∈ B, c ≤ f x) :
    U ∩ A = U ∩ {x | f x ≤ c} := by
  ext x
  refine ⟨fun hx => ⟨hx.1,hA _ hx.2⟩, fun hx => ⟨hx.1,?_⟩⟩
  apply hc.closure_subset
  apply mem_closure_iff.mpr
  intro W hW hxW
  obtain ⟨v,hv⟩ := linear_positive hf
  obtain ⟨t,ht,hy⟩ := open_pos_smul (hW.inter hU) ⟨hxW,hx.1⟩ (-v)
  refine ⟨_,hy.1,?_⟩
  rcases hcover hy.2 with h | h
  · exact h
  · have hle := hB _ h
    simp only [map_add, map_smul, map_neg, smul_eq_mul] at hle
    have hx' : f x ≤ c := hx.2
    nlinarith [mul_pos ht hv]

theorem local_two_pieces {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    {i j : Fin 3} (hij : i ≠ j) {p : Point} (hp : p ∈ interface P i j)
    (hpint : p ∈ interior (hex n)) (hno : ¬ JunctionAt n P p) :
    ∃ (d : Fin 3) (k : ℤ) (up : Bool) (U : Set Point), IsOpen U ∧ p ∈ U ∧
      p ∈ gridLine d k ∧ U ∩ region (P i) = U ∩ cutSide d k up ∧
      U ∩ region (P j) = U ∩ cutSide d k (!up) := by
  obtain ⟨U, hU, hpU, hcover⟩ := aux_G6_local_cover h hij hp hpint hno
  obtain ⟨f,c,hf,hi,hj⟩ := interface_separation h hij
  have hclosed (k : Fin 3) : IsClosed (region (P k)) := (polyiamond_closed_solid (h.1 k)).1
  have hAi := weak_side_of_local_cover hU (hclosed i) hcover hf hi hj
  have hAj : U ∩ region (P j) = U ∩ {x | c ≤ f x} := by
    simpa using weak_side_of_local_cover hU (hclosed j) (by rwa [Set.union_comm])
      (neg_ne_zero.mpr hf) (f := -f) (c := -c)
      (fun x hx => by simpa using hj x hx) (fun x hx => by simpa using hi x hx)
  have hpF : f p = c := le_antisymm (hi p hp.1) (hj p hp.2)
  have hf' : f.toLinearMap ≠ 0 := fun ez => hf (ContinuousLinearMap.ext fun x =>
    congrFun (congrArg DFunLike.coe ez) x)
  let v : Point := (-f (0,1), f (1,0))
  have hv : f v = 0 := by
    rw [show f v = f.toLinearMap v by rfl, linear_on_coords]
    simp [v, mul_comm]
  have hvne : v ≠ 0 := by
    intro hzero
    have ha : f (1,0) = 0 := congrArg Prod.snd hzero
    have hb : -f (0,1) = 0 := congrArg Prod.fst hzero
    apply hf'
    apply LinearMap.ext
    intro x
    rw [linear_on_coords]
    change x.1 * f (1, 0) + x.2 * f (0, 1) = 0
    simp [ha, neg_eq_zero.mp hb]
  obtain ⟨t,ht,htU⟩ := open_pos_smul hU hpU v
  let q := p + t • v
  have hpq : p ≠ q := by
    intro he
    have hn : t • v = 0 := by
      change p = p + t • v at he
      exact add_left_cancel (by simpa using he.symm : p + t • v = p + 0)
    exact (smul_eq_zero.mp hn).elim ht.ne' hvne
  have hqF : f q = c := by simp [q, hv, hpF]
  have hqi : q ∈ U ∩ region (P i) := by rw [hAi]; exact ⟨htU, hqF.le⟩
  have hqj : q ∈ U ∩ region (P j) := by rw [hAj]; exact ⟨htU, hqF.ge⟩
  have hq : q ∈ interface P i j := ⟨hqi.2,hqj.2⟩
  obtain ⟨d,k,hpd,hqd⟩ := common_gridLine_of_segment
    ((convex_iff_segment_subset.mp ((h.1 i).2.inter (h.1 j).2) hp hq).trans
      (aux_G5_interface_subset_grid h hij))
  obtain ⟨a,ha,hfcoord⟩ := linear_eq_axis_of_two_points f.toLinearMap hf' hpd hqd hpq
    (hpF.trans hqF.symm)
  have hfc (x : Point) : f x = a * axisCoord d x := hfcoord x
  have hc : c = a * (k : ℝ) := by
    rw [← hpF, hfc, show axisCoord d p = (k : ℝ) from hpd]
  rcases lt_or_gt_of_ne ha with han | hap
  · refine ⟨d,k,true,U,hU,hpU,hpd,?_,?_⟩
    · rw [hAi]
      ext x
      simp [cutSide, hfc, hc, mul_le_mul_left_of_neg han]
    · rw [hAj]
      ext x
      simp [cutSide, hfc, hc, mul_le_mul_left_of_neg han]
  · refine ⟨d,k,false,U,hU,hpU,hpd,?_,?_⟩
    · rw [hAi]
      ext x
      simp [cutSide, hfc, hc, mul_le_mul_iff_of_pos_left hap]
    · rw [hAj]
      ext x
      simp [cutSide, hfc, hc, mul_le_mul_iff_of_pos_left hap]

private lemma cell_of_vertical_edge {p : Point} {a b : ℤ}
    (ha : p.1 = (a : ℝ)) (hb : (b : ℝ) < p.2) (hb' : p.2 < (b : ℝ) + 1)
    {c : Cell} (hc : p ∈ cellRegion c) :
    c = ⟨a, b, true⟩ ∨ c = ⟨a - 1, b, false⟩ := by
  rcases c with ⟨x,y,l⟩
  simp only [cellRegion, Set.mem_ofPred_eq] at hc
  obtain ⟨hx,hx',hy,hy',hs⟩ := hc
  have hxy : x ≤ a ∧ a ≤ x+1 := by
    rw [ha] at hx hx'
    exact ⟨by exact_mod_cast hx, by exact_mod_cast hx'⟩
  have hyb : y = b := by
    have hh : y < b+1 := by
      have : (y : ℝ) < (b+1 : ℤ) := by push_cast; linarith
      exact_mod_cast this
    have hh' : b < y+1 := by
      have : (b : ℝ) < (y+1 : ℤ) := by push_cast; linarith
      exact_mod_cast this
    omega
  subst y
  have hcases : x = a ∨ x = a-1 := by omega
  rcases hcases with rfl | rfl <;> cases l <;> simp_all <;> push_cast at hs <;> linarith

private lemma at_most_two_on_vertical {p : Point} {a b : ℤ}
    (ha : p.1 = (a : ℝ)) (hb : (b : ℝ) < p.2) (hb' : p.2 < (b : ℝ) + 1)
    (c : Fin 3 → Cell) (hinj : Function.Injective c)
    (hc : ∀ i, p ∈ cellRegion (c i)) : False := by
  have h0 := cell_of_vertical_edge ha hb hb' (hc 0)
  have h1 := cell_of_vertical_edge ha hb hb' (hc 1)
  have h2 := cell_of_vertical_edge ha hb hb' (hc 2)
  have h01 : c 0 ≠ c 1 := hinj.ne (by decide)
  have h02 : c 0 ≠ c 2 := hinj.ne (by decide)
  have h12 : c 1 ≠ c 2 := hinj.ne (by decide)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all

theorem interior_junction_vertex {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    {p : Point} (hp : JunctionAt n P p) : ∃ v : ℤ × ℤ, p = latticePoint v := by
  obtain ⟨c,hcinj,hc⟩ := aux_G6_junction_three_cells h hp
  rcases aux_G6_junction_some_integer_coord h hp with ⟨a,ha⟩ | ⟨b,hb⟩
  · let b := ⌊p.2⌋
    have hle : (b : ℝ) ≤ p.2 := Int.floor_le _
    rcases eq_or_lt_of_le hle with he | hlt
    · exact ⟨(a,b),Prod.ext ha he.symm⟩
    · exact (at_most_two_on_vertical ha hlt (Int.lt_floor_add_one _) c hcinj
        (fun i => (hc i).2)).elim
  · let a := ⌊p.1⌋
    have hle : (a : ℝ) ≤ p.1 := Int.floor_le _
    rcases eq_or_lt_of_le hle with he | hlt
    · exact ⟨(a,b),Prod.ext he.symm hb⟩
    · let swapCell (x : Cell) : Cell := ⟨x.b,x.a,x.lower⟩
      have hswap : Function.Injective swapCell := by
        intro x y he
        cases x
        cases y
        simp_all [swapCell]
      have hmem (i : Fin 3) : p.swap ∈ cellRegion (swapCell (c i)) := by
        simpa [cellRegion, swapCell, add_comm, and_comm, and_left_comm, and_assoc] using (hc i).2
      exact (at_most_two_on_vertical hb hlt (Int.lt_floor_add_one _) (swapCell ∘ c)
        (hswap.comp hcinj) hmem).elim

end HexD3
