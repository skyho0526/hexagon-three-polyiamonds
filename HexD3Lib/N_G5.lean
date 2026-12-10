module

public import HexD3Lib.GridGeometry
public import HexD3Lib.N_G1
public import HexD3Lib.N_G2
public import HexD3Lib.N_G3

@[expose] public section

namespace HexD3

lemma aux_G5_hex_convex (n : ℤ) : Convex ℝ (hex n) := by
  intro x hx y hy a b ha hb hab
  simp only [hex, Set.mem_ofPred_eq, abs_le] at hx hy ⊢
  rcases hx with ⟨⟨hx1, hx2⟩, ⟨hx3, hx4⟩, hx5, hx6⟩
  rcases hy with ⟨⟨hy1, hy2⟩, ⟨hy3, hy4⟩, hy5, hy6⟩
  change (-((n : ℤ) : ℝ) ≤ a*x.1+b*y.1 ∧ a*x.1+b*y.1 ≤ n) ∧
    (-((n : ℤ) : ℝ) ≤ a*x.2+b*y.2 ∧ a*x.2+b*y.2 ≤ n) ∧
    (-((n : ℤ) : ℝ) ≤ (a*x.1+b*y.1)+(a*x.2+b*y.2) ∧
      (a*x.1+b*y.1)+(a*x.2+b*y.2) ≤ n)
  constructor
  · constructor <;> nlinarith
  constructor
  · constructor <;> nlinarith
  constructor <;> nlinarith

lemma aux_G5_interface_closed_convex {n : ℤ} {P : Fin 3 → Piece}
    (h : IsPartition n P) (i j : Fin 3) :
    IsClosed (interface P i j) ∧ Convex ℝ (interface P i j) := by
  exact ⟨((polyiamond_closed_solid (h.1 i)).1).inter
      ((polyiamond_closed_solid (h.1 j)).1),
    (h.1 i).2.inter (h.1 j).2⟩

lemma aux_G5_interface_compact {n : ℤ} {P : Fin 3 → Piece}
    (h : IsPartition n P) (i j : Fin 3) : IsCompact (interface P i j) := by
  apply IsCompact.of_isClosed_subset
    ((isCompact_Icc : IsCompact (Set.Icc (-(n : ℝ)) (n : ℝ))).prod
      (isCompact_Icc : IsCompact (Set.Icc (-(n : ℝ)) (n : ℝ))))
    (aux_G5_interface_closed_convex h i j).1
  intro p hp
  have hphex : p ∈ hex n := by
    rw [← h.2.1]
    exact Set.mem_iUnion.mpr ⟨i, hp.1⟩
  simp only [hex, Set.mem_ofPred_eq, abs_le] at hphex
  exact ⟨hphex.1, hphex.2.1⟩

lemma aux_G5_interface_interior_empty {n : ℤ} {P : Fin 3 → Piece}
    (h : IsPartition n P) {i j : Fin 3} (hij : i ≠ j) :
    interior (interface P i j) = ∅ := by
  rw [interface, interior_inter]
  exact Set.disjoint_iff_inter_eq_empty.mp (h.2.2 hij)

lemma aux_G5_interface_frontier {n : ℤ} {P : Fin 3 → Piece}
    (h : IsPartition n P) {i j : Fin 3} (hij : i ≠ j) :
    interface P i j ⊆ frontier (region (P i)) ∩ frontier (region (P j)) := by
  have hdis (a b : Fin 3) (hab : a ≠ b) :
      Disjoint (interior (region (P a))) (region (P b)) := by
    have hd := (h.2.2 hab).closure_right isOpen_interior
    rwa [(polyiamond_closed_solid (h.1 b)).2.2] at hd
  intro p hp
  constructor
  · exact (mem_frontier_iff_notMem_interior hp.1).2
      (fun hi => Set.disjoint_left.mp (hdis i j hij) hi hp.2)
  · exact (mem_frontier_iff_notMem_interior hp.2).2
      (fun hj => Set.disjoint_left.mp (hdis j i hij.symm) hj hp.1)

lemma aux_G5_grid_intersection {p : Point} {d e : Fin 3} {k l : ℤ}
    (hne : d ≠ e) (hd : p ∈ gridLine d k) (he : p ∈ gridLine e l) :
    ∃ v : ℤ × ℤ, p = latticePoint v := by
  fin_cases d <;> fin_cases e <;> norm_num at hne <;>
    norm_num [gridLine, axisCoord] at hd he
  · refine ⟨⟨k, l⟩, ?_⟩
    ext <;> simp [latticePoint] <;> linarith
  · refine ⟨⟨k, l - k⟩, ?_⟩
    ext <;> simp [latticePoint] <;> (try push_cast) <;> linarith
  · refine ⟨⟨l, k⟩, ?_⟩
    ext <;> simp [latticePoint] <;> linarith
  · refine ⟨⟨l - k, k⟩, ?_⟩
    ext <;> simp [latticePoint] <;> (try push_cast) <;> linarith
  · refine ⟨⟨l, k - l⟩, ?_⟩
    ext <;> simp [latticePoint] <;> (try push_cast) <;> linarith
  · refine ⟨⟨k - l, l⟩, ?_⟩
    ext <;> simp [latticePoint] <;> (try push_cast) <;> linarith

lemma aux_G5_interface_subset_grid {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    {i j : Fin 3} (hij : i ≠ j) : interface P i j ⊆ gridBoundary := by
  intro p hp
  by_contra hg
  obtain ⟨c, hc, huniq⟩ := off_grid_unique_cell hg
  rcases hp with ⟨hpi, hpj⟩
  obtain ⟨ci, hci, hpci⟩ := Set.mem_iUnion₂.mp hpi
  obtain ⟨cj, hcj, hpcj⟩ := Set.mem_iUnion₂.mp hpj
  have hint (d : Cell) (hd : p ∈ cellRegion d) : p ∈ interior (cellRegion d) := by
    apply mem_interior_iff_notMem_frontier hd |>.2
    intro hf
    exact hg (frontier_cell_subset_grid d hf)
  have heqi : ci = c := huniq ci ⟨hint ci hpci, hpci⟩
  have heqj : cj = c := huniq cj ⟨hint cj hpcj, hpcj⟩
  have hd := (partition_cells h).1 hij
  apply Finset.disjoint_left.mp hd hci
  simpa [heqi, heqj] using hcj

theorem interior_interface_exists {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P) :
    ∃ (p : Point) (i j : Fin 3), i ≠ j ∧ p ∈ interior (hex n) ∧ p ∈ interface P i j := by
  classical
  have hsub (i : Fin 3) : region (P i) ⊆ hex n := by
    intro p hp
    rw [← h.2.1]
    exact Set.mem_iUnion.mpr ⟨i, hp⟩
  have hclosed (i : Fin 3) : IsClosed (region (P i)) :=
    (polyiamond_closed_solid (h.1 i)).1
  have hne (i : Fin 3) : (interior (region (P i))).Nonempty :=
    (polyiamond_closed_solid (h.1 i)).2.1
  have hdis (i j : Fin 3) (hij : i ≠ j) :
      Disjoint (interior (region (P i))) (region (P j)) := by
    have hd := (h.2.2 hij).closure_right isOpen_interior
    rwa [(polyiamond_closed_solid (h.1 j)).2.2] at hd
  obtain ⟨x, hx⟩ := hne 0
  obtain ⟨y, hy⟩ := hne 1
  have hxH : x ∈ interior (hex n) := interior_mono (hsub 0) hx
  have hyH : y ∈ interior (hex n) := interior_mono (hsub 1) hy
  by_contra hn
  have hnone : ∀ p ∈ interior (hex n), ∀ i j : Fin 3, i ≠ j →
      ¬ (p ∈ region (P i) ∧ p ∈ region (P j)) := by
    intro p hp i j hij hpij
    exact hn ⟨p, i, j, hij, hp, hpij⟩
  have hcover : interior (hex n) ⊆ region (P 0) ∪ (region (P 1) ∪ region (P 2)) := by
    intro p hp
    have hp' : p ∈ hex n := interior_subset hp
    rw [← h.2.1] at hp'
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp'
    fin_cases i <;> simp_all
  have hsep : interior (hex n) ∩ (region (P 0) ∩ (region (P 1) ∪ region (P 2))) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    rcases hp with ⟨hp, hp0, hp1 | hp2⟩
    · exact hnone p hp 0 1 (by decide) ⟨hp0, hp1⟩
    · exact hnone p hp 0 2 (by decide) ⟨hp0, hp2⟩
  have hc := isPreconnected_iff_subset_of_disjoint_closed.mp (aux_G5_hex_convex n).interior.isPreconnected
    (region (P 0)) (region (P 1) ∪ region (P 2)) (hclosed 0)
    ((hclosed 1).union (hclosed 2)) hcover hsep
  rcases hc with hc | hc
  · exact (Set.disjoint_left.mp (hdis 1 0 (by decide)) hy (hc hyH))
  · rcases hc hxH with hx1 | hx2
    · exact (Set.disjoint_left.mp (hdis 0 1 (by decide)) hx hx1)
    · exact (Set.disjoint_left.mp (hdis 0 2 (by decide)) hx hx2)

lemma interface_separation {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    {i j : Fin 3} (hij : i ≠ j) :
    ∃ (f : Point →L[ℝ] ℝ) (u : ℝ), f ≠ 0 ∧
      (∀ p ∈ region (P i), f p ≤ u) ∧ ∀ p ∈ region (P j), u ≤ f p := by
  have hd := (h.2.2 hij).closure_right isOpen_interior
  rw [(polyiamond_closed_solid (h.1 j)).2.2] at hd
  exact geometric_hahn_banach_of_nonempty_interior (h.1 i).2 (h.1 j).2 hd
    (polyiamond_closed_solid (h.1 i)).2.1
    ((polyiamond_closed_solid (h.1 j)).2.1.mono interior_subset)

private theorem interface_section_extreme_lattice {P : Fin 3 → Piece} {i j : Fin 3}
    {d : Fin 3} {k : ℤ} {t : ℝ} (ht : gridParam d k t ∈ interface P i j)
    (hminmax : (∀ u, gridParam d k u ∈ interface P i j → t ≤ u) ∨
      (∀ u, gridParam d k u ∈ interface P i j → u ≤ t)) :
    ∃ v : ℤ × ℤ, gridParam d k t = latticePoint v := by
  obtain ⟨c, hc, htc⟩ := Set.mem_iUnion₂.mp ht.1
  obtain ⟨c', hc', htc'⟩ := Set.mem_iUnion₂.mp ht.2
  let B := (cellBounds c).inter (cellBounds c')
  have hB : B.toRegion = cellRegion c ∩ cellRegion c' := by
    rw [gridBounds_inter_region, cellBounds_region, cellBounds_region]
  have hsub : B.toRegion ∩ gridLine d k ⊆ interface P i j := by
    rw [hB]
    exact fun p hp => ⟨Set.mem_iUnion₂.mpr ⟨c, hc, hp.1.1⟩,
      Set.mem_iUnion₂.mpr ⟨c', hc', hp.1.2⟩⟩
  have htB : gridParam d k t ∈ B.toRegion ∩ gridLine d k :=
    ⟨hB.symm ▸ (show gridParam d k t ∈ cellRegion c ∩ cellRegion c' from ⟨htc, htc'⟩),
      gridParam_zero_axis _ _ _⟩
  rcases gridSection_interval B d k with he | ⟨l,u,hlu,he⟩
  · rw [he] at htB
    exact htB.elim
  · rw [he, (gridParam_injective d k).mem_set_image] at htB
    have h (v : ℝ) (hv : v ∈ Set.Icc (l : ℝ) (u : ℝ)) :
        gridParam d k v ∈ interface P i j :=
      hsub (he.symm ▸ Set.mem_image_of_mem _ hv)
    have hlu' : (l : ℝ) ≤ u := by exact_mod_cast hlu
    rcases hminmax with hh | hh
    · have htl : t = (l : ℝ) := le_antisymm (hh _ (h _ ⟨le_rfl, hlu'⟩)) htB.1
      rw [htl]
      exact gridParam_lattice d k l
    · have htu : t = (u : ℝ) := le_antisymm htB.2 (hh _ (h _ ⟨hlu', le_rfl⟩))
      rw [htu]
      exact gridParam_lattice d k u

theorem interface_segment {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    {i j : Fin 3} (hij : i ≠ j) :
    interface P i j = ∅ ∨
      ∃ u v : ℤ × ℤ, interface P i j = segment ℝ (latticePoint u) (latticePoint v) ∧
        (u = v ∨ ∃ (d : Fin 3) (k : ℤ), interface P i j ⊆ gridLine d k) := by
  let K := interface P i j
  by_cases hne : K.Nonempty
  · have hc := (aux_G5_interface_closed_convex h i j).2
    have hg := aux_G5_interface_subset_grid h hij
    have hline : ∃ (d : Fin 3) (k : ℤ), K ⊆ gridLine d k := by
      obtain ⟨p, hp⟩ := hne
      by_cases hs : ∀ q ∈ K, q = p
      · obtain ⟨d, hd⟩ := Set.mem_iUnion.mp (hg hp)
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hd
        exact ⟨d,k,fun q hq => hs q hq ▸ hk⟩
      · push Not at hs
        obtain ⟨q,hq,hnq⟩ := hs
        obtain ⟨d,k,hpd,hqd⟩ := common_gridLine_of_segment
          ((convex_iff_segment_subset.mp hc hp hq).trans hg)
        obtain ⟨f,c,hf,hi,hj⟩ := interface_separation h hij
        have he (x : Point) (hx : x ∈ K) : f x = c := le_antisymm (hi x hx.1) (hj x hx.2)
        have hf' : f.toLinearMap ≠ 0 := fun ez => hf (ContinuousLinearMap.ext fun x =>
          congrFun (congrArg DFunLike.coe ez) x)
        obtain ⟨a,ha,hf'⟩ := linear_eq_axis_of_two_points f.toLinearMap hf' hpd hqd hnq.symm
          ((he p hp).trans (he q hq).symm)
        refine ⟨d,k,fun x hx => ?_⟩
        change axisCoord d x = (k : ℝ)
        change axisCoord d p = (k : ℝ) at hpd
        apply mul_left_cancel₀ ha
        rw [← hf', ← hpd, ← hf']
        exact (he x hx).trans (he p hp).symm
    obtain ⟨d,k,hline⟩ := hline
    let C := gridParam d k ⁻¹' K
    have hC : C.Nonempty := by
      obtain ⟨p,hp⟩ := hne
      have hd := hline hp
      rw [← range_gridParam] at hd
      obtain ⟨t,rfl⟩ := hd
      exact ⟨t,hp⟩
    have hcompact : IsCompact C := by
      apply IsCompact.of_isClosed_subset (isCompact_Icc (α := ℝ) (a := -(n:ℝ)) (b := n))
        ((aux_G5_interface_closed_convex h i j).1.preimage (gridParam_continuous d k))
      intro t ht
      have hh : gridParam d k t ∈ hex n := by
        rw [← h.2.1]
        exact Set.mem_iUnion.mpr ⟨i, (show gridParam d k t ∈ interface P i j from ht).1⟩
      simp [hex] at hh
      fin_cases d <;> simp [gridParam] at hh <;>
        first | exact abs_le.mp hh.1 | exact abs_le.mp hh.2.1
    obtain ⟨a,ha,hmin⟩ := hcompact.exists_isMinOn hC continuous_id.continuousOn
    obtain ⟨b,hb,hmax⟩ := hcompact.exists_isMaxOn hC continuous_id.continuousOn
    obtain ⟨u,hu⟩ := interface_section_extreme_lattice (show gridParam d k a ∈ K from ha)
      (Or.inl (fun _ hx => hmin hx))
    obtain ⟨v,hv⟩ := interface_section_extreme_lattice (show gridParam d k b ∈ K from hb)
      (Or.inr (fun _ hx => hmax hx))
    refine Or.inr ⟨u,v,?_,Or.inr ⟨d,k,hline⟩⟩
    rw [← hu, ← hv]
    apply Set.Subset.antisymm _ (convex_iff_segment_subset.mp hc ha hb)
    intro x hx
    have hx' := hline hx
    rw [← range_gridParam] at hx'
    obtain ⟨t,rfl⟩ := hx'
    rw [← image_segment ℝ (gridParam d k), segment_eq_Icc (show a ≤ b from hmin hb)]
    exact ⟨t,⟨hmin hx,hmax hx⟩,rfl⟩
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

end HexD3
