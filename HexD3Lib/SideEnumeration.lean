module

public import HexD3Lib.N_E2

@[expose] public section

namespace HexD3

private theorem segment_extremePoints {p q : Plane} (hne : p ≠ q) :
    (segment ℝ p q).extremePoints ℝ = {p, q} := by
  rw [segment_eq_image_lineMap, extremePoints_affine_image _
    (AffineMap.lineMap_injective ℝ hne), Set.extremePoints_Icc zero_le_one]
  simp

private theorem sym2_eq_of_segment_eq {p q a b : Plane} (hpq : p ≠ q) (hab : a ≠ b)
    (h : segment ℝ p q = segment ℝ a b) : s(p, q) = s(a, b) := by
  have he : ({p, q} : Set Plane) = {a, b} := by
    rw [← segment_extremePoints hpq, ← segment_extremePoints hab, h]
  have hp : p = a ∨ p = b := by
    have : p ∈ ({a, b} : Set Plane) := by rw [← he]; simp
    simpa using this
  have hq : q = a ∨ q = b := by
    have : q ∈ ({a, b} : Set Plane) := by rw [← he]; simp
    simpa using this
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact (hpq rfl).elim
  · rfl
  · exact Sym2.eq_swap
  · exact (hpq rfl).elim

private theorem gridParam_dist (d : Fin 3) (k : ℤ) (l u : ℝ) (hlu : l ≤ u) :
    dist (toPlane (gridParam d k l)) (toPlane (gridParam d k u)) = u - l := by
  have hd := plane_sqdist (gridParam d k l) (gridParam d k u)
  have hn := dist_nonneg (x := toPlane (gridParam d k l)) (y := toPlane (gridParam d k u))
  have hsq : (u - l) ^ 2 = dist (toPlane (gridParam d k l)) (toPlane (gridParam d k u)) ^ 2 := by
    fin_cases d <;> simp [gridParam] at hd ⊢ <;> nlinarith
  exact (sq_eq_sq₀ (sub_nonneg.mpr hlu) hn).1 hsq |>.symm

theorem lengthsOf_eq_map (l : List ℤ) :
    lengthsOf l = (l.map (fun x : ℤ => (x : ℝ)) : List ℝ) := by
  simp [lengthsOf, List.bind_eq_flatMap, ← List.map_eq_flatMap]
  rfl

theorem grid_side_lengths (B : GridBounds) (h : (interior B.toRegion).Nonempty) :
    HasSideLengths B.toRegion (lengthsOf (gridSideLengths B)) := by
  classical
  have hI := h
  obtain ⟨z, hz⟩ := h
  rw [gridBounds_interior] at hz
  have hab (d : Fin 3) : gridAxisLo B d < gridAxisHi B d := by
    obtain ⟨ha, ha', hb, hb', hc, hc'⟩ := hz
    fin_cases d
    · exact_mod_cast ha.trans ha'
    · exact_mod_cast hb.trans hb'
    · exact_mod_cast hc.trans hc' 
  obtain ⟨e, he⟩ := toPlane_linearEquiv
  have ht : Function.Injective toPlane := he ▸ e.injective
  let lo (r : Fin 3 × Bool) := gridSectionLo B r.1 (gridSideOffset B r)
  let hi (r : Fin 3 × Bool) := gridSectionHi B r.1 (gridSideOffset B r)
  let point (r : Fin 3 × Bool) (x : ℤ) := gridParam r.1 (gridSideOffset B r) (x : ℝ)
  let side (r : Fin 3 × Bool) : Sym2 Plane := s(toPlane (point r (lo r)), toPlane (point r (hi r)))
  let indices := gridSideIndices.filter (fun r => 0 < gridSideWidth B r)
  have hk (r : Fin 3 × Bool) :
      gridAxisLo B r.1 ≤ gridSideOffset B r ∧ gridSideOffset B r ≤ gridAxisHi B r.1 := by
    cases r with | mk d b => cases b <;> simp [gridSideOffset, (hab d).le]
  have hg (r : Fin 3 × Bool) :
      (gridSideOffset B r = gridAxisLo B r.1 ∨ gridSideOffset B r = gridAxisHi B r.1) := by
    cases r with | mk d b => cases b <;> simp [gridSideOffset]
  have hineq {r : Fin 3 × Bool} (hr : r ∈ indices) : lo r < hi r := by
    have hr' : 0 < gridSideWidth B r := by simpa only [indices, List.mem_filter, decide_eq_true_eq] using
      (List.mem_filter.mp hr).2
    exact sub_pos.mp hr'
  have hpne {r : Fin 3 × Bool} (hr : r ∈ indices) : point r (lo r) ≠ point r (hi r) := by
    intro h
    exact (hineq hr).ne (Int.cast_injective (gridParam_injective r.1 _ h))
  have hmem (r : Fin 3 × Bool) : r ∈ gridSideIndices := by
    rcases r with ⟨d,b⟩
    fin_cases d <;> cases b <;> simp [gridSideIndices]
  have hseg (r : Fin 3 × Bool) (hle : lo r ≤ hi r) :
      toPlane '' (B.toRegion ∩ gridLine r.1 (gridSideOffset B r)) =
        segment ℝ (toPlane (point r (lo r))) (toPlane (point r (hi r))) := by
    rw [gridSection_eq _ _ _ (hk r).1 (hk r).2]
    change toPlane '' (gridParam r.1 (gridSideOffset B r) '' Set.Icc (lo r : ℝ) (hi r : ℝ)) = _
    rw [← segment_eq_Icc (by exact_mod_cast hle), image_segment, ← he]
    exact image_segment ℝ e.toLinearMap.toAffineMap _ _
  have hinj (r : Fin 3 × Bool) (hr : r ∈ indices) (r' : Fin 3 × Bool) (hr' : r' ∈ indices)
      (heq : side r = side r') : r = r' := by
    have hw (x : ℤ) : point r x ∈ gridLine r.1 (gridSideOffset B r) := gridParam_zero_axis _ _ _
    have hw' (x : ℤ) : point r' x ∈ gridLine r'.1 (gridSideOffset B r') := gridParam_zero_axis _ _ _
    have heq' := Sym2.eq_iff.mp heq
    have hp : point r (lo r) ∈ gridLine r'.1 (gridSideOffset B r') := by
      rcases heq' with hh | hh
      · exact (ht hh.1).symm ▸ hw' (lo r')
      · exact (ht hh.1).symm ▸ hw' (hi r')
    have hq : point r (hi r) ∈ gridLine r'.1 (gridSideOffset B r') := by
      rcases heq' with hh | hh
      · exact (ht hh.2).symm ▸ hw' (hi r')
      · exact (ht hh.2).symm ▸ hw' (lo r')
    obtain ⟨hd, hval⟩ := gridLine_eq_of_two_points ⟨hw _, hp⟩ ⟨hw _, hq⟩ (hpne hr)
    rcases r with ⟨d,b⟩
    rcases r' with ⟨d',b'⟩
    change d = d' at hd
    subst d'
    cases b <;> cases b' <;> simp [gridSideOffset] at hval ⊢
    · exact (hab d).ne hval
    · exact (hab d).ne hval.symm
  have hnodup : (indices.map side).Nodup :=
    List.Nodup.map_on hinj (List.Nodup.filter _ (by decide +kernel : gridSideIndices.Nodup))
  refine ⟨⟨indices.map side, hnodup⟩, ?_, ?_⟩
  · intro p q
    change s(p, q) ∈ (indices.map side : Multiset (Sym2 Plane)) ↔ _
    rw [Multiset.mem_coe, List.mem_map]
    constructor
    · rintro ⟨r, hr, hrpq⟩
      have hs := hseg r (hineq hr).le
      have hn : toPlane (point r (lo r)) ≠ toPlane (point r (hi r)) := ht.ne (hpne hr)
      rcases Sym2.eq_iff.mp hrpq with heq | heq
      · have hp : toPlane (point r (lo r)) = p := heq.1
        have hq : toPlane (point r (hi r)) = q := heq.2
        exact (grid_sides hI p q).2 ⟨r.1, _, hg r, hp ▸ hq ▸ hn, hp ▸ hq ▸ hs⟩
      · have hp : toPlane (point r (lo r)) = q := heq.1
        have hq : toPlane (point r (hi r)) = p := heq.2
        rw [hp, hq, segment_symm] at hs
        exact (grid_sides hI p q).2 ⟨r.1, _, hg r, (hp ▸ hq ▸ hn).symm, hs⟩
    · intro hs
      obtain ⟨d,k,hk',hne,hs⟩ := (grid_sides hI p q).1 hs
      obtain ⟨r,hrd,hrk⟩ : ∃ r : Fin 3 × Bool, r.1 = d ∧ gridSideOffset B r = k := by
        rcases hk' with hkl | hkh
        · exact ⟨(d,false), rfl, hkl.symm⟩
        · exact ⟨(d,true), rfl, hkh.symm⟩
      rw [← hrd, ← hrk] at hs
      have hlt : lo r < hi r := by
        by_contra! hh
        have hsub : Set.Icc (lo r : ℝ) (hi r : ℝ) ⊆ {(lo r : ℝ)} := by
          intro x hx
          have hh' : (hi r : ℝ) ≤ lo r := by exact_mod_cast hh
          exact Set.mem_singleton_iff.mpr (le_antisymm (hx.2.trans hh') hx.1)
        have hu : toPlane '' (gridParam r.1 (gridSideOffset B r) '' Set.Icc (lo r : ℝ) (hi r : ℝ)) ⊆
            {toPlane (point r (lo r))} := by
          simpa [point] using Set.image_mono (f := toPlane)
            (Set.image_mono (f := gridParam r.1 (gridSideOffset B r)) hsub)
        rw [gridSection_eq _ _ _ (hk r).1 (hk r).2] at hs
        rw [hs] at hu
        exact hne ((hu (left_mem_segment ℝ p q)).trans (hu (right_mem_segment ℝ p q)).symm)
      have hr : r ∈ indices := List.mem_filter.mpr ⟨hmem r, decide_eq_true (sub_pos.mpr hlt)⟩
      exact ⟨r,hr,sym2_eq_of_segment_eq (ht.ne (hpne hr)) hne ((hseg r hlt.le).symm.trans hs)⟩
  · change ((indices.map side : List (Sym2 Plane)) : Multiset (Sym2 Plane)).map sideLength = _
    rw [Multiset.map_coe, List.map_map]
    rw [lengthsOf_eq_map]
    unfold gridSideLengths
    change ((indices.map (sideLength ∘ side) : List ℝ) : Multiset ℝ) =
      (((gridSideIndices.map (gridSideWidth B)).filter (fun w => 0 < w)).map
        (fun x : ℤ => (x : ℝ)) : List ℝ)
    rw [List.filter_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro r hr
    change dist (toPlane (point r (lo r))) (toPlane (point r (hi r))) = (gridSideWidth B r : ℝ)
    rw [gridParam_dist _ _ _ _ (by exact_mod_cast (hineq hr).le)]
    exact Int.cast_sub _ _ |>.symm

end HexD3
