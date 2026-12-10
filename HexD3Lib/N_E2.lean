module

public import HexD3Lib.GridGeometry
public import HexD3Lib.N_S1
public import HexD3Lib.N_G2

@[expose] public section

namespace HexD3

lemma extremePoints_affine_image {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ᵃ[ℝ] F) (hf : Function.Injective f)
    (A : Set E) : (f '' A).extremePoints ℝ = f '' A.extremePoints ℝ := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := hy.1
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    intro a ha b hb hs
    apply hf
    apply hy.2 (Set.mem_image_of_mem f ha) (Set.mem_image_of_mem f hb)
    rw [← image_openSegment ℝ f]
    exact Set.mem_image_of_mem f hs
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Set.mem_image_of_mem f hx.1, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hs
    rw [← image_openSegment ℝ f] at hs
    exact congrArg f (hx.2 ha hb (hf.mem_set_image.mp hs))

private theorem gridBounds_closed (B : GridBounds) : IsClosed B.toRegion :=
  (isClosed_le continuous_const continuous_fst).inter
  ((isClosed_le continuous_fst continuous_const).inter
  ((isClosed_le continuous_const continuous_snd).inter
  ((isClosed_le continuous_snd continuous_const).inter
  ((isClosed_le continuous_const (continuous_fst.add continuous_snd)).inter
  (isClosed_le (continuous_fst.add continuous_snd) continuous_const)))))

private theorem gridBounds_frontier_plane (B : GridBounds) (p : Point)
    (hp : p ∈ frontier B.toRegion) :
    ∃ (d : Fin 3) (k : ℤ),
      (k = (![B.aLo, B.bLo, B.sumLo] : Fin 3 → ℤ) d ∨
       k = (![B.aHi, B.bHi, B.sumHi] : Fin 3 → ℤ) d) ∧ p ∈ gridLine d k := by
  by_contra! hn
  have hlt (d : Fin 3) :
      ((![B.aLo, B.bLo, B.sumLo] : Fin 3 → ℤ) d : ℝ) < axisCoord d p ∧
      axisCoord d p < ((![B.aHi, B.bHi, B.sumHi] : Fin 3 → ℤ) d : ℝ) := by
    have hnp (k : ℤ) (hk :
        k = (![B.aLo, B.bLo, B.sumLo] : Fin 3 → ℤ) d ∨
        k = (![B.aHi, B.bHi, B.sumHi] : Fin 3 → ℤ) d) : axisCoord d p ≠ (k : ℝ) :=
      hn d k hk
    have hl := hnp _ (Or.inl rfl)
    have hh := hnp _ (Or.inr rfl)
    have hr : p ∈ B.toRegion := by
      have := frontier_subset_closure hp
      rwa [(gridBounds_closed B).closure_eq] at this
    fin_cases d <;> simp [GridBounds.toRegion, axisCoord] at hr hl hh ⊢ <;> grind
  apply Set.disjoint_left.mp disjoint_interior_frontier ?_ hp
  rw [gridBounds_interior]
  have h0 := hlt 0
  have h1 := hlt 1
  have h2 := hlt 2
  simpa [axisCoord, and_assoc] using And.intro h0 (And.intro h1 h2)

private theorem gridSection_face {B : GridBounds} {d : Fin 3} {k : ℤ}
    (hk : k = (![B.aLo, B.bLo, B.sumLo] : Fin 3 → ℤ) d ∨
          k = (![B.aHi, B.bHi, B.sumHi] : Fin 3 → ℤ) d) :
    IsExtreme ℝ B.toRegion (B.toRegion ∩ gridLine d k) := by
  have hbounds (x : Point) (hx : x ∈ B.toRegion) :
      ((![B.aLo, B.bLo, B.sumLo] : Fin 3 → ℤ) d : ℝ) ≤ axisCoord d x ∧
      axisCoord d x ≤ ((![B.aHi, B.bHi, B.sumHi] : Fin 3 → ℤ) d : ℝ) := by
    fin_cases d <;> simp [GridBounds.toRegion, axisCoord] at hx ⊢ <;> tauto
  refine ⟨Set.inter_subset_left, ?_⟩
  rintro p hp q hq z ⟨_, hz⟩ ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨hp, ?_⟩
  change axisCoord d (a • p + b • q) = (k : ℝ) at hz
  simp only [← axisLinear_apply, map_add, map_smul, smul_eq_mul] at hz
  have hp' := hbounds p hp
  have hq' := hbounds q hq
  rw [← axisLinear_apply] at hp' hq'
  change axisCoord d p = (k : ℝ)
  rw [← axisLinear_apply]
  rcases hk with hk | hk
  · have hp'' : 0 ≤ axisLinear d p - (k : ℝ) := by rw [hk]; linarith
    have hq'' : 0 ≤ axisLinear d q - (k : ℝ) := by rw [hk]; linarith
    by_contra hn
    have hp''' : 0 < axisLinear d p - (k : ℝ) :=
      lt_of_le_of_ne hp'' (by intro he; apply hn; linarith)
    nlinarith [mul_pos ha hp''', mul_nonneg hb.le hq'',
      congrArg (fun x : ℝ => x * (k : ℝ)) hab]
  · have hp'' : 0 ≤ (k : ℝ) - axisLinear d p := by rw [hk]; linarith
    have hq'' : 0 ≤ (k : ℝ) - axisLinear d q := by rw [hk]; linarith
    by_contra hn
    have hp''' : 0 < (k : ℝ) - axisLinear d p :=
      lt_of_le_of_ne hp'' (by intro he; apply hn; linarith)
    nlinarith [mul_pos ha hp''', mul_nonneg hb.le hq'',
      congrArg (fun x : ℝ => x * (k : ℝ)) hab]

private theorem gridSection_frontier {B : GridBounds} {d : Fin 3} {k : ℤ}
    (hk : k = (![B.aLo, B.bLo, B.sumLo] : Fin 3 → ℤ) d ∨
          k = (![B.aHi, B.bHi, B.sumHi] : Fin 3 → ℤ) d) :
    B.toRegion ∩ gridLine d k ⊆ frontier B.toRegion := by
  intro x hx
  apply (mem_frontier_iff_notMem_interior hx.1).2
  intro hi
  rw [gridBounds_interior] at hi
  have hx' : axisCoord d x = (k : ℝ) := hx.2
  rcases hk with hk | hk <;> rw [hk] at hx' <;> fin_cases d <;>
    simp [axisCoord] at hi hx' <;> grind

theorem grid_sides {B : GridBounds} (h : (interior B.toRegion).Nonempty) :
    ∀ p q : Plane, IsSide (toPlane '' B.toRegion) p q ↔
      ∃ (d : Fin 3) (k : ℤ),
        (k = (![B.aLo, B.bLo, B.sumLo] : Fin 3 → ℤ) d ∨
          k = (![B.aHi, B.bHi, B.sumHi] : Fin 3 → ℤ) d) ∧
        p ≠ q ∧ toPlane '' (B.toRegion ∩ gridLine d k) = segment ℝ p q := by
  obtain ⟨e, he⟩ := toPlane_linearEquiv
  intro p q
  obtain ⟨p, rfl⟩ := e.surjective p
  obtain ⟨q, rfl⟩ := e.surjective q
  have heS : ∀ A : Set Point, e '' frontier A = frontier (e '' A) :=
    e.toContinuousLinearEquiv.toHomeomorph.image_frontier
  have hes : e '' segment ℝ p q = segment ℝ (e p) (e q) :=
    image_segment ℝ e.toLinearMap.toAffineMap p q
  rw [← he]
  change IsSide (e '' B.toRegion) (e p) (e q) ↔ ∃ (d : Fin 3) (k : ℤ),
    (k = (![B.aLo, B.bLo, B.sumLo] : Fin 3 → ℤ) d ∨
      k = (![B.aHi, B.bHi, B.sumHi] : Fin 3 → ℤ) d) ∧
    e p ≠ e q ∧ e '' (B.toRegion ∩ gridLine d k) = segment ℝ (e p) (e q)
  simp only [IsSide, ← image_extremePoints e, ← heS, ← hes,
    e.injective.mem_set_image,
    (e.injective.image_injective).eq_iff, Set.image_subset_image_iff e.injective]
  constructor
  · rintro ⟨hne, hp, hq, hs⟩
    have hm := midpoint_mem_openSegment (𝕜 := ℝ) p q
    obtain ⟨d, k, hk, hline⟩ := gridBounds_frontier_plane B _ (hs (openSegment_subset_segment _ _ _ hm))
    have hface := gridSection_face (B := B) hk
    have hmid : midpoint ℝ p q ∈ B.toRegion ∩ gridLine d k := by
      refine ⟨?_, hline⟩
      rw [← (gridBounds_closed B).closure_eq]
      exact frontier_subset_closure (hs (openSegment_subset_segment _ _ _ hm))
    have hpf := hface.left_mem_of_mem_openSegment hp.1 hq.1 hmid hm
    have hqf := hface.right_mem_of_mem_openSegment hp.1 hq.1 hmid hm
    have hpe := inter_extremePoints_subset_extremePoints_of_subset Set.inter_subset_left ⟨hpf, hp⟩
    have hqe := inter_extremePoints_subset_extremePoints_of_subset Set.inter_subset_left ⟨hqf, hq⟩
    rcases gridSection_interval B d k with he | ⟨l, u, hlu, he⟩
    · rw [he] at hpf
      exact False.elim hpf
    · have hends : (B.toRegion ∩ gridLine d k).extremePoints ℝ =
          {gridParam d k (l : ℝ), gridParam d k (u : ℝ)} := by
        rw [he, extremePoints_affine_image _ (gridParam_injective d k),
          Set.extremePoints_Icc (by exact_mod_cast hlu)]
        simp
      rw [hends] at hpe hqe
      have heq : B.toRegion ∩ gridLine d k =
          segment ℝ (gridParam d k (l : ℝ)) (gridParam d k (u : ℝ)) := by
        rw [he, ← segment_eq_Icc (by exact_mod_cast hlu), image_segment]
      refine ⟨d, k, hk, hne, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpe hqe
      rcases hpe with rfl | rfl <;> rcases hqe with rfl | rfl
      · exact (hne rfl).elim
      · exact heq
      · rwa [segment_symm]
      · exact (hne rfl).elim
  · rintro ⟨d, k, hk, hne, hsec⟩
    have hface := gridSection_face (B := B) hk
    have hfront := gridSection_frontier (B := B) hk
    have hpf : p ∈ B.toRegion ∩ gridLine d k := by rw [hsec]; exact left_mem_segment ℝ p q
    have hqf : q ∈ B.toRegion ∩ gridLine d k := by rw [hsec]; exact right_mem_segment ℝ p q
    obtain ⟨a, rfl⟩ : p ∈ Set.range (gridParam d k) := range_gridParam d k ▸ hpf.2
    obtain ⟨b, rfl⟩ : q ∈ Set.range (gridParam d k) := range_gridParam d k ▸ hqf.2
    refine ⟨hne, hface.extremePoints_subset_extremePoints ?_,
      hface.extremePoints_subset_extremePoints ?_, by rwa [← hsec]⟩
    all_goals
      rw [hsec, ← image_segment, extremePoints_affine_image _ (gridParam_injective d k),
        segment_eq_Icc', Set.extremePoints_Icc (min_le_max)]
      apply Set.mem_image_of_mem
      rcases le_total a b with hab | hab
      · simp [min_eq_left hab, max_eq_right hab]
      · simp [min_eq_right hab, max_eq_left hab]

end HexD3
