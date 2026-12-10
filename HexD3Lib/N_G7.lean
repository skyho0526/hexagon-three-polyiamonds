module

public import HexD3Lib.GridGeometry
public import HexD3Lib.N_G3
public import HexD3Lib.N_G4
public import HexD3Lib.N_G5
public import HexD3Lib.N_G6

@[expose] public section

namespace HexD3

lemma aux_G7_convex_hex (n : ℤ) : Convex ℝ (hex n) := by
  intro x hx y hy a b ha hb hab
  simp only [hex, Set.mem_ofPred_eq, abs_le] at hx hy ⊢
  change (-((n : ℤ) : ℝ) ≤ a*x.1+b*y.1 ∧ a*x.1+b*y.1 ≤ n) ∧
    (-((n : ℤ) : ℝ) ≤ a*x.2+b*y.2 ∧ a*x.2+b*y.2 ≤ n) ∧
    (-((n : ℤ) : ℝ) ≤ (a*x.1+b*y.1)+(a*x.2+b*y.2) ∧
      (a*x.1+b*y.1)+(a*x.2+b*y.2) ≤ n)
  rcases hx with ⟨⟨hx1, hx2⟩, ⟨hx3, hx4⟩, ⟨hx5, hx6⟩⟩
  rcases hy with ⟨⟨hy1, hy2⟩, ⟨hy3, hy4⟩, ⟨hy5, hy6⟩⟩
  have h1 := mul_nonneg ha (sub_nonneg.mpr hx1)
  have h2 := mul_nonneg ha (sub_nonneg.mpr hx2)
  have h3 := mul_nonneg ha (sub_nonneg.mpr hx3)
  have h4 := mul_nonneg ha (sub_nonneg.mpr hx4)
  have h5 := mul_nonneg ha (sub_nonneg.mpr hx5)
  have h6 := mul_nonneg ha (sub_nonneg.mpr hx6)
  have h7 := mul_nonneg hb (sub_nonneg.mpr hy1)
  have h8 := mul_nonneg hb (sub_nonneg.mpr hy2)
  have h9 := mul_nonneg hb (sub_nonneg.mpr hy3)
  have h10 := mul_nonneg hb (sub_nonneg.mpr hy4)
  have h11 := mul_nonneg hb (sub_nonneg.mpr hy5)
  have h12 := mul_nonneg hb (sub_nonneg.mpr hy6)
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩,
    ⟨by nlinarith, by nlinarith⟩⟩

theorem unique_interior_junction {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    {p q : Point} (hp : JunctionAt n P p) (hq : JunctionAt n P q) : p = q := by
  have hs : segment ℝ p q ⊆ Set.range latticePoint := by
    intro x hx
    have hint : x ∈ interior (hex n) :=
      (convex_iff_segment_subset.mp (aux_G7_convex_hex n).interior) hp.1 hq.1 hx
    have hall : ∀ i, x ∈ region (P i) := by
      intro i
      exact (convex_iff_segment_subset.mp (h.1 i).2) (hp.2 i) (hq.2 i) hx
    obtain ⟨v, hv⟩ := interior_junction_vertex h ⟨hint, hall⟩
    exact ⟨v, hv.symm⟩
  have ht := (Set.countable_range latticePoint).isTotallyDisconnected
  exact ht _ hs (convex_segment p q).isPreconnected (left_mem_segment ℝ p q)
    (right_mem_segment ℝ p q)

lemma aux_G7_interface_segment {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    {i j : Fin 3} (hij : i ≠ j)
    (hp : (interior (hex n) ∩ interface P i j).Nonempty) :
    ∃ u v : ℤ × ℤ, interface P i j = segment ℝ (latticePoint u) (latticePoint v) ∧
      segment ℝ (latticePoint u) (latticePoint v) ⊆ hex n ∧
      (u = v ∨ ∃ (d : Fin 3) (k : ℤ), interface P i j ⊆ gridLine d k) := by
  obtain ⟨p, _, hp⟩ := hp
  rcases interface_segment h hij with hempty | ⟨u, v, heq, hline⟩
  · rw [hempty] at hp
    exact False.elim hp
  · refine ⟨u, v, heq, ?_, hline⟩
    rw [← heq]
    intro x hx
    apply Set.mem_of_mem_of_subset ?_ (Set.Subset.rfl : hex n ⊆ hex n)
    rw [← h.2.1]
    exact Set.mem_iUnion.mpr ⟨i, hx.1⟩

lemma aux_G7_local_interface {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    {i j : Fin 3} (hij : i ≠ j) {p : Point} (hp : p ∈ interface P i j)
    (hpint : p ∈ interior (hex n)) (hno : ¬ JunctionAt n P p) :
    ∃ (d : Fin 3) (k : ℤ) (U : Set Point), IsOpen U ∧ p ∈ U ∧
      p ∈ gridLine d k ∧ U ∩ interface P i j = U ∩ gridLine d k := by
  obtain ⟨d, k, up, U, hU, hpU, hpL, hi, hj⟩ :=
    local_two_pieces h hij hp hpint hno
  refine ⟨d, k, U, hU, hpU, hpL, ?_⟩
  ext x
  have hi' := Set.ext_iff.mp hi x
  have hj' := Set.ext_iff.mp hj x
  simp only [Set.mem_inter_iff, interface, cutSide, gridLine, Set.mem_ofPred_eq] at *
  cases up <;> simp_all only [Bool.false_eq_true, ↓reduceIte, Bool.not_false,
    Bool.not_true] <;> constructor <;> intro hx <;> (aesop <;> linarith)

lemma aux_G7_gridLine_not_isolated (d : Fin 3) (k : ℤ) (p : Point)
    (hp : p ∈ gridLine d k) (U : Set Point) (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ q ∈ U ∩ gridLine d k, q ≠ p := by
  let v : Point := if d = 0 then (0, 1) else if d = 1 then (1, 0) else (1, -1)
  let f : ℝ → Point := fun t => p + t • v
  have hf : Continuous f := by
    exact continuous_const.add (continuous_id.smul continuous_const)
  have h0 : (0 : ℝ) ∈ f ⁻¹' U := by simpa [f] using hpU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp ((hU.preimage hf).mem_nhds h0)
  have ht : ε / 2 ∈ f ⁻¹' U := hεU (by
    rw [Metric.mem_ball, Real.dist_eq]
    have : 0 < ε / 2 := by linarith
    simp only [sub_zero, abs_of_pos this]
    linarith)
  refine ⟨f (ε / 2), ⟨ht, ?_⟩, ?_⟩
  · fin_cases d <;> simp_all [f, v, gridLine, axisCoord] <;> linarith
  · intro heq
    have h := congrArg Prod.fst heq
    have h' := congrArg Prod.snd heq
    fin_cases d <;> simp_all [f, v] <;> linarith

lemma aux_G7_interface_nondegenerate {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    {i j : Fin 3} (hij : i ≠ j) {p : Point} (hp : p ∈ interface P i j)
    (hpint : p ∈ interior (hex n)) (hno : ¬ JunctionAt n P p) :
    ∃ q ∈ interface P i j, q ≠ p := by
  obtain ⟨d, k, U, hU, hpU, hpL, hlocal⟩ :=
    aux_G7_local_interface h hij hp hpint hno
  obtain ⟨q, hq, hne⟩ := aux_G7_gridLine_not_isolated d k p hpL U hU hpU
  have hq' : q ∈ U ∩ interface P i j := hlocal.symm ▸ hq
  exact ⟨q, hq'.2, hne⟩

lemma aux_G7_gridLine_unique {d e : Fin 3} {k l : ℤ} {p q : Point}
    (hp : p ∈ gridLine d k ∩ gridLine e l)
    (hq : q ∈ gridLine d k ∩ gridLine e l) (hne : p ≠ q) : d = e ∧ k = l := by
  simp only [Set.mem_inter_iff, gridLine, Set.mem_setOf_eq] at hp hq
  fin_cases d <;> fin_cases e <;> simp_all [axisCoord] <;>
    first | exact_mod_cast hp.1.symm.trans hp.2 | exact hne (Prod.ext (by linarith) (by linarith))

lemma aux_G7_local_on_line {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    {i j : Fin 3} (hij : i ≠ j) {p : Point} (hp : p ∈ interface P i j)
    (hpint : p ∈ interior (hex n)) (hno : ¬ JunctionAt n P p)
    {d : Fin 3} {k : ℤ} (hline : interface P i j ⊆ gridLine d k) :
    ∃ U : Set Point, IsOpen U ∧ p ∈ U ∧
      U ∩ interface P i j = U ∩ gridLine d k := by
  obtain ⟨e, l, U, hU, hpU, hpL, heq⟩ := aux_G7_local_interface h hij hp hpint hno
  obtain ⟨q, hq, hne⟩ := aux_G7_gridLine_not_isolated e l p hpL U hU hpU
  have hqi : q ∈ interface P i j := (heq.symm ▸ hq).2
  have hlines := aux_G7_gridLine_unique ⟨hpL, hline hp⟩ ⟨hq.2, hline hqi⟩ hne.symm
  obtain ⟨rfl, rfl⟩ := hlines
  exact ⟨U, hU, hpU, heq⟩

lemma connected_local_cover {D A : Set Point}
    (hd : IsPreconnected D) (ha : IsClosed A) (hne : (D ∩ A).Nonempty)
    (hlocal : ∀ p ∈ D ∩ A, ∃ U : Set Point, IsOpen U ∧ p ∈ U ∧ U ∩ D ⊆ A) :
    D ⊆ A := by
  have hcover : D ⊆ A ∪ closure (D \ A) := by
    intro p hp
    by_cases h : p ∈ A
    · exact Or.inl h
    · exact Or.inr (subset_closure ⟨hp, h⟩)
  have hempty : D ∩ (A ∩ closure (D \ A)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro p ⟨hp, hpa, hc⟩
    obtain ⟨U, ho, hpu, hs⟩ := hlocal p ⟨hp, hpa⟩
    obtain ⟨q, hqu, hqd, hqa⟩ := mem_closure_iff.mp hc U ho hpu
    exact hqa (hs ⟨hqu, hqd⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hd A (closure (D \ A))
    ha isClosed_closure hcover hempty with h | h
  · exact h
  · obtain ⟨p, hp, hpa⟩ := hne
    have : p ∈ D ∩ (A ∩ closure (D \ A)) := ⟨hp, hpa, h hp⟩
    rw [hempty] at this
    exact this.elim

theorem interface_full_no_junction {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    {i j : Fin 3} (hij : i ≠ j)
    (hp : (interior (hex n) ∩ interface P i j).Nonempty)
    (hno : ∀ p ∈ interface P i j, ¬ JunctionAt n P p) :
    ∃ (d : Fin 3) (k : ℤ), interface P i j = hex n ∩ gridLine d k := by
  obtain ⟨p, hpi, hpa⟩ := hp
  obtain ⟨q, hqa, hqp⟩ := aux_G7_interface_nondegenerate h hij hpa hpi (hno p hpa)
  obtain ⟨u, v, heq, hh, hline⟩ := aux_G7_interface_segment h hij ⟨p, hpi, hpa⟩
  rcases hline with rfl | ⟨d, k, hline⟩
  · rw [heq, segment_same, Set.mem_singleton_iff] at hpa hqa
    exact (hqp (hqa.trans hpa.symm)).elim
  · let D := interior (hex n) ∩ gridLine d k
    have hD : Convex ℝ D := (aux_G7_convex_hex n).interior.inter (gridLine_convex d k)
    have hclosed : IsClosed (interface P i j) :=
      (polyiamond_closed_solid (h.1 i)).1.inter (polyiamond_closed_solid (h.1 j)).1
    have hsub : D ⊆ interface P i j := by
      apply connected_local_cover hD.isPreconnected hclosed ⟨p, ⟨hpi, hline hpa⟩, hpa⟩
      rintro x ⟨⟨hxi, hxl⟩, hxa⟩
      obtain ⟨U, ho, hx, hUL⟩ := aux_G7_local_on_line h hij hxa hxi (hno x hxa) hline
      refine ⟨U, ho, hx, fun y hy => ?_⟩
      have hyl : y ∈ U ∩ gridLine d k := ⟨hy.1, hy.2.2⟩
      rw [← hUL] at hyl
      exact hyl.2
    refine ⟨d, k, Set.Subset.antisymm (fun x hx => ⟨hh (heq ▸ hx), hline hx⟩) ?_⟩
    rintro x ⟨hx, hxL⟩
    have hseg : openSegment ℝ p x ⊆ D := fun y hy =>
      ⟨(aux_G7_convex_hex n).openSegment_interior_self_subset_interior hpi hx hy,
        (gridLine_convex d k).openSegment_subset (hline hpa) hxL hy⟩
    apply closure_minimal (hseg.trans hsub) hclosed
    rw [closure_openSegment]
    exact right_mem_segment ℝ p x

end HexD3
