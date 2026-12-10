module

public import HexD3Lib.Defs

@[expose] public section

namespace HexD3

theorem axisLinear_apply (d : Fin 3) (p : Point) : axisLinear d p = axisCoord d p := by
  fin_cases d <;> rfl

theorem axisCoord_continuous (d : Fin 3) : Continuous (axisCoord d) := by
  fin_cases d
  · exact continuous_fst
  · exact continuous_snd
  · exact continuous_fst.add continuous_snd

theorem gridLine_closed (d : Fin 3) (k : ℤ) : IsClosed (gridLine d k) :=
  isClosed_eq (axisCoord_continuous d) continuous_const

theorem gridLine_convex (d : Fin 3) (k : ℤ) : Convex ℝ (gridLine d k) := by
  have h : gridLine d k = (axisLinear d) ⁻¹' {(k : ℝ)} := by
    ext p
    change axisCoord d p = (k : ℝ) ↔ axisLinear d p = (k : ℝ)
    rw [axisLinear_apply]
  rw [h]
  exact (convex_singleton _).linear_preimage (axisLinear d)

theorem hex_eq_gridBounds (n : ℤ) : hex n = (hexBounds n).toRegion := by
  ext p
  simp only [hex, GridBounds.toRegion, hexBounds, Set.mem_ofPred_eq, abs_le, Int.cast_neg]
  tauto

theorem gridParam_zero_axis (d : Fin 3) (k : ℤ) (u : ℝ) :
    gridParam d k u ∈ gridLine d k := by
  fin_cases d <;> simp [gridParam, gridLine, axisCoord]

theorem gridParam_injective (d : Fin 3) (k : ℤ) : Function.Injective (gridParam d k) := by
  intro u v h
  fin_cases d
  · simpa [gridParam] using congrArg Prod.snd h
  · simpa [gridParam] using congrArg Prod.fst h
  · simpa [gridParam] using congrArg Prod.fst h

theorem range_gridParam (d : Fin 3) (k : ℤ) : Set.range (gridParam d k) = gridLine d k := by
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    exact gridParam_zero_axis d k u
  · intro h
    fin_cases d
    · refine ⟨p.2, Prod.ext ?_ ?_⟩ <;>
        simp_all [gridParam, gridLine, axisCoord]
    · refine ⟨p.1, Prod.ext ?_ ?_⟩ <;>
        simp_all [gridParam, gridLine, axisCoord]
    · refine ⟨p.1, Prod.ext ?_ ?_⟩ <;>
        simp_all [gridParam, gridLine, axisCoord] <;> linarith

theorem gridParam_mem_bounds (B : GridBounds) (d : Fin 3) (k : ℤ) (t : ℝ) :
    gridParam d k t ∈ B.toRegion ↔
      gridAxisLo B d ≤ k ∧ k ≤ gridAxisHi B d ∧
        t ∈ Set.Icc (gridSectionLo B d k : ℝ) (gridSectionHi B d k : ℝ) := by
  fin_cases d <;>
    simp [gridParam, GridBounds.toRegion, gridAxisLo, gridAxisHi, gridSectionLo,
      gridSectionHi, Int.cast_min, Int.cast_max, max_le_iff, le_min_iff] <;> grind

theorem gridSection_eq (B : GridBounds) (d : Fin 3) (k : ℤ)
    (hl : gridAxisLo B d ≤ k) (hh : k ≤ gridAxisHi B d) :
    B.toRegion ∩ gridLine d k =
      gridParam d k '' Set.Icc (gridSectionLo B d k : ℝ) (gridSectionHi B d k : ℝ) := by
  ext q
  constructor
  · rintro ⟨hq, hd⟩
    rw [← range_gridParam] at hd
    obtain ⟨v, rfl⟩ := hd
    exact ⟨v, (gridParam_mem_bounds B d k v).1 hq |>.2.2, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(gridParam_mem_bounds B d k v).2 ⟨hl, hh, hv⟩, gridParam_zero_axis d k v⟩

theorem gridSection_interval (B : GridBounds) (d : Fin 3) (k : ℤ) :
    B.toRegion ∩ gridLine d k = ∅ ∨
      ∃ l u : ℤ, l ≤ u ∧
        B.toRegion ∩ gridLine d k = gridParam d k '' Set.Icc (l : ℝ) (u : ℝ) := by
  by_cases h : (B.toRegion ∩ gridLine d k).Nonempty
  · obtain ⟨p, hp, hd⟩ := h
    rw [← range_gridParam] at hd
    obtain ⟨t, rfl⟩ := hd
    obtain ⟨hl, hh, ht⟩ := (gridParam_mem_bounds B d k t).1 hp
    exact Or.inr ⟨_, _, by exact_mod_cast ht.1.trans ht.2, gridSection_eq B d k hl hh⟩
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp h)

theorem gridLine_eq_of_two_points {d e : Fin 3} {k l : ℤ} {p q : Point}
    (hp : p ∈ gridLine d k ∩ gridLine e l)
    (hq : q ∈ gridLine d k ∩ gridLine e l) (hne : p ≠ q) : d = e ∧ k = l := by
  simp only [Set.mem_inter_iff, gridLine, Set.mem_ofPred_eq] at hp hq
  fin_cases d <;> fin_cases e <;> simp_all [axisCoord] <;>
    first | exact_mod_cast hp.1.symm.trans hp.2 | exact hne (Prod.ext (by linarith) (by linarith))

theorem gridParam_lattice (d : Fin 3) (k t : ℤ) :
    ∃ p : ℤ × ℤ, gridParam d k (t : ℝ) = latticePoint p := by
  fin_cases d
  · exact ⟨(k, t), by simp [gridParam, latticePoint]⟩
  · exact ⟨(t, k), by simp [gridParam, latticePoint]⟩
  · exact ⟨(t, k - t), by simp [gridParam, latticePoint, sub_eq_add_neg]⟩

theorem cellBounds_region (c : Cell) : (cellBounds c).toRegion = cellRegion c := by
  rcases c with ⟨a,b,l⟩
  cases l <;> ext p <;>
    simp [cellBounds, GridBounds.toRegion, cellRegion, baseOfSum] <;> grind

theorem gridBounds_inter_region (B C : GridBounds) :
    (B.inter C).toRegion = B.toRegion ∩ C.toRegion := by
  ext p
  simp [GridBounds.inter, GridBounds.toRegion, Int.cast_min, Int.cast_max, max_le_iff, le_min_iff]
  tauto

theorem gridParam_continuous (d : Fin 3) (k : ℤ) : Continuous (gridParam d k) :=
  continuous_const.add (continuous_id.smul continuous_const)

theorem linear_on_coords (f : Point →ₗ[ℝ] ℝ) (p : Point) :
    f p = p.1 * f (1,0) + p.2 * f (0,1) := by
  have h : p.1 • ((1,0) : Point) + p.2 • ((0,1) : Point) = p := by
    apply Prod.ext <;> simp
  conv_lhs => rw [← h]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem linear_eq_axis_of_two_points (f : Point →ₗ[ℝ] ℝ) (hf : f ≠ 0)
    {d : Fin 3} {k : ℤ} {p q : Point} (hp : p ∈ gridLine d k) (hq : q ∈ gridLine d k)
    (hne : p ≠ q) (he : f p = f q) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ x, f x = a * axisCoord d x := by
  let a := f (1,0)
  let b := f (0,1)
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hh
    apply hf
    apply LinearMap.ext
    intro x
    rw [linear_on_coords]
    simp [show f (1,0) = 0 from hh.1, show f (0,1) = 0 from hh.2]
  have he' : p.1*a + p.2*b = q.1*a + q.2*b := by simpa only [a, b, ← linear_on_coords] using he
  fin_cases d
  · have hx : p.1 = q.1 := (show p.1 = (k : ℝ) from hp).trans (show q.1 = (k : ℝ) from hq).symm
    have hy : p.2 ≠ q.2 := fun hh => hne (Prod.ext hx hh)
    have hb : b = 0 := by
      have hh : (p.2 - q.2) * b = 0 := by rw [hx] at he'; linarith only [show (p.2 - q.2)*b = p.2*b-q.2*b by ring, he']
      exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hy)
    exact ⟨a, hab.resolve_right (not_not.mpr hb), fun x => by
      rw [linear_on_coords]; change x.1*a + x.2*b = a*x.1; rw [hb]; ring⟩
  · have hy : p.2 = q.2 := (show p.2 = (k : ℝ) from hp).trans (show q.2 = (k : ℝ) from hq).symm
    have hx : p.1 ≠ q.1 := fun hh => hne (Prod.ext hh hy)
    have ha : a = 0 := by
      have hh : (p.1 - q.1) * a = 0 := by rw [hy] at he'; linarith only [show (p.1 - q.1)*a = p.1*a-q.1*a by ring, he']
      exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hx)
    exact ⟨b, hab.resolve_left (not_not.mpr ha), fun x => by
      rw [linear_on_coords]; change x.1*a + x.2*b = b*x.2; rw [ha]; ring⟩
  · have hs : p.1 + p.2 = q.1 + q.2 :=
      (show p.1 + p.2 = (k : ℝ) from hp).trans (show q.1 + q.2 = (k : ℝ) from hq).symm
    have hx : p.1 ≠ q.1 := fun hh => hne (Prod.ext hh (by linarith))
    have hab' : a = b := by
      have hh : (p.1 - q.1) * (a - b) = 0 := by
        nlinarith [congrArg (fun t : ℝ => t*b) hs]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hx))
    exact ⟨a, by simpa [← hab'] using hab, fun x => by
      rw [linear_on_coords]; change x.1*a + x.2*b = a*(x.1+x.2); rw [← hab']; ring⟩

theorem common_gridLine_of_segment {p q : Point} (h : segment ℝ p q ⊆ gridBoundary) :
    ∃ (d : Fin 3) (k : ℤ), p ∈ gridLine d k ∧ q ∈ gridLine d k := by
  by_contra! hn
  let f : ℝ → Point := fun t => p + t • (q - p)
  have hc (d : Fin 3) (k : ℤ) : (f ⁻¹' gridLine d k).Countable := by
    apply Set.Subsingleton.countable
    intro a ha b hb
    change axisCoord d (p + a • (q - p)) = (k : ℝ) at ha
    change axisCoord d (p + b • (q - p)) = (k : ℝ) at hb
    simp only [← axisLinear_apply, map_add, map_smul, smul_eq_mul] at ha hb
    by_cases hz : axisLinear d (q - p) = 0
    · have hr : axisLinear d p = (k : ℝ) := by simpa [hz] using ha
      have hq : axisLinear d q = (k : ℝ) := by rw [map_sub] at hz; linarith
      exact (hn d k ((axisLinear_apply d p).symm.trans hr)
        ((axisLinear_apply d q).symm.trans hq)).elim
    · have he : (a - b) * axisLinear d (q - p) = 0 := by
        have hh : (a - b) * axisLinear d (q - p) =
            a * axisLinear d (q - p) - b * axisLinear d (q - p) := by ring
        linarith only [ha, hb, hh]
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hz)
  have hi : (Set.Icc (0 : ℝ) 1).Countable := by
    apply (Set.countable_iUnion fun d => Set.countable_iUnion (hc d)).mono
    intro t ht
    have hft : f t ∈ segment ℝ p q := by
      rw [segment_eq_image']
      exact ⟨t, ht, rfl⟩
    simpa only [gridBoundary, Set.preimage_iUnion] using
      (show t ∈ f ⁻¹' gridBoundary from h hft)
  exact zero_ne_one (hi.isTotallyDisconnected _ Set.Subset.rfl
    (convex_Icc (0 : ℝ) 1).isPreconnected ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)

end HexD3
