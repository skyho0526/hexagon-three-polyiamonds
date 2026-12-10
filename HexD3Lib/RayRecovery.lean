module

public import HexD3Lib.GridRays
public import HexD3Lib.N_G5
public import HexD3Lib.N_S2

@[expose] public section

namespace HexD3

theorem frame_linearEquiv (g : Fin 6 × Bool) :
    ∃ e : Point ≃ₗ[ℝ] Point, (e : Point → Point) = frame g := by
  refine ⟨{ toFun := frame g
            invFun := frame (aux_S2_inv g)
            left_inv := fun p => (aux_S2_inverse g p).1
            right_inv := fun p => (aux_S2_inverse g p).2
            map_add' := ?_
            map_smul' := ?_ }, rfl⟩
  · intro p q
    rcases g with ⟨r,b⟩
    fin_cases r <;> cases b <;> apply Prod.ext <;>
      simp [frame, rotate60, reflect, Function.iterate_succ_apply] <;> ring
  · intro a p
    rcases g with ⟨r,b⟩
    fin_cases r <;> cases b <;> apply Prod.ext <;>
      simp [frame, rotate60, reflect, Function.iterate_succ_apply] <;> ring

theorem frame_lattice (g : Fin 6 × Bool) (v : ℤ × ℤ) :
    frame g (latticePoint v) = latticePoint (frameLattice g v) := by
  rcases g with ⟨r,b⟩
  fin_cases r <;> cases b <;> apply Prod.ext <;>
    simp [frame,frameLattice,latticePoint,rotate60,reflect,Function.iterate_succ_apply]

theorem frame_direction (g : Fin 6 × Bool) (d : Fin 6) :
    frame g (direction d) = direction (frameDirection g d) := by
  rcases g with ⟨r,b⟩
  fin_cases r <;> cases b <;> fin_cases d <;>
    norm_num [frame,frameDirection,direction,rotate60,reflect,Function.iterate_succ_apply,
      Matrix.cons_val, Fin.isValue]

theorem frame_ray_image (g : Fin 6 × Bool) (n : ℤ) (v : ℤ × ℤ) (d : Fin 6) :
    frame g '' rayInHex n v d = rayInHex n (frameLattice g v) (frameDirection g d) := by
  obtain ⟨e,he⟩ := frame_linearEquiv g
  have hlin (t : ℝ) :
      frame g (latticePoint v + t • direction d) =
        latticePoint (frameLattice g v) + t • direction (frameDirection g d) := by
    rw [← he, map_add, map_smul, he, frame_lattice, frame_direction]
  ext p
  constructor
  · rintro ⟨x,⟨hx,t,ht,rfl⟩,rfl⟩
    exact ⟨frame_hex g n ▸ Set.mem_image_of_mem _ hx,t,ht,hlin t⟩
  · rintro ⟨hp,t,ht,rfl⟩
    rw [← hlin] at hp ⊢
    have hx : latticePoint v + t • direction d ∈ hex n := by
      rw [← frame_hex g n, ← he] at hp
      exact e.injective.mem_set_image.mp hp
    exact ⟨_,⟨hx,t,ht,rfl⟩,rfl⟩

theorem partition_frame_preimage {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    (g : Fin 6 × Bool) :
    ∃ Q : Fin 3 → Piece, IsPartition n Q ∧ ∀ i, frame g '' region (Q i) = region (P i) := by
  obtain ⟨e,he⟩ := frame_linearEquiv g
  obtain ⟨f,hf⟩ := frame_cell_equiv g
  let Q : Fin 3 → Piece := fun i => (P i).image f.symm
  have hmem (i : Fin 3) (c : Cell) : c ∈ Q i ↔ f c ∈ P i := by
    simp only [Q,Finset.mem_image,f.symm_apply_eq]
    exact ⟨fun ⟨a,ha,he⟩ => he ▸ ha, fun hc => ⟨f c,hc,rfl⟩⟩
  have hreg (i : Fin 3) : e '' region (Q i) = region (P i) := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨c,hc,hx⟩ := Set.mem_iUnion₂.mp hx
      have hm := Set.mem_image_of_mem e hx
      rw [he, hf] at hm
      exact Set.mem_iUnion₂.mpr ⟨f c,(hmem i c).1 hc, by simpa only [he] using hm⟩
    · intro hp
      obtain ⟨c,hc,hp⟩ := Set.mem_iUnion₂.mp hp
      have hm : p ∈ cellRegion (f (f.symm c)) := by simpa only [Equiv.apply_symm_apply] using hp
      rw [← hf, ← he] at hm
      obtain ⟨x,hx,rfl⟩ := hm
      exact ⟨x,Set.mem_iUnion₂.mpr ⟨f.symm c,(hmem i _).2 (by simpa using hc),hx⟩,rfl⟩
  have hpre (i : Fin 3) : region (Q i) = e.symm '' region (P i) := by
    rw [← hreg]
    exact (e.toEquiv.symm_image_image _).symm
  refine ⟨Q,⟨?_,?_,?_⟩,?_⟩
  · intro i
    refine ⟨?_,?_⟩
    · obtain ⟨c,hc⟩ := (h.1 i).1
      exact ⟨f.symm c,(hmem i _).2 (by simpa using hc)⟩
    · rw [hpre]
      exact (h.1 i).2.linear_image e.symm.toLinearMap
  · simp_rw [hpre]
    rw [← Set.image_iUnion,h.2.1]
    have hh : e '' hex n = hex n := he.symm ▸ frame_hex g n
    exact (congrArg (Set.image e.symm) hh).symm.trans (e.toEquiv.symm_image_image _)
  · intro i j hij
    have him (s : Set Point) : e.symm '' interior s = interior (e.symm '' s) :=
      e.toContinuousLinearEquiv.symm.toHomeomorph.image_interior s
    rw [hpre,hpre, ← him (region (P i)), ← him (region (P j))]
    exact Set.disjoint_image_of_injective e.symm.injective (h.2.2 hij)
  · simpa only [he] using hreg

theorem frame_preimage_interface {n : ℤ} {P Q : Fin 3 → Piece}
    {g : Fin 6 × Bool} (hQ : ∀ i, frame g '' region (Q i) = region (P i))
    {v w : ℤ × ℤ} (hv : frameLattice g w = v) {i j : Fin 3} {d : Fin 6}
    (hr : interface P i j = rayInHex n v (frameDirection g d)) :
    interface Q i j = rayInHex n w d := by
  obtain ⟨e,he⟩ := frame_linearEquiv g
  apply e.injective.image_injective
  rw [he, frame_ray_image, hv, ← hr, interface, Set.image_inter (he ▸ e.injective), hQ, hQ]
  rfl

theorem frame_preimage_interior {n : ℤ} {g : Fin 6 × Bool} {v w : ℤ × ℤ}
    (hv : frameLattice g w = v) (hi : latticePoint v ∈ interior (hex n)) :
    latticePoint w ∈ interior (hex n) := by
  obtain ⟨e,he⟩ := frame_linearEquiv g
  have hh : e '' hex n = hex n := he.symm ▸ frame_hex g n
  have him : e '' interior (hex n) = interior (e '' hex n) :=
    e.toContinuousLinearEquiv.toHomeomorph.image_interior (hex n)
  have hi' : e (latticePoint w) ∈ e '' interior (hex n) := by
    rw [him,hh,he,frame_lattice,hv]
    exact hi
  exact e.injective.mem_set_image.mp hi'

theorem pairwise_ray_relabel {n : ℤ} {P : Fin 3 → Piece} {v : ℤ × ℤ} {d : Fin 3 → Fin 6}
    (hr : ThreeRays n P v d) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ∃ σ : Equiv.Perm (Fin 3),
      interface P (σ 0) (σ 1) = rayInHex n v (d a) ∧
      interface P (σ 1) (σ 2) = rayInHex n v (d b) ∧
      interface P (σ 2) (σ 0) = rayInHex n v (d c) := by
  obtain ⟨_,σ,hσ⟩ := hr
  let f : Fin 3 → Fin 3 := ![b+2,c+2,a+2]
  have hf : Function.Injective f := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [f, eq_comm]
  let τ := (Equiv.ofBijective f ⟨hf,Finite.injective_iff_surjective.mp hf⟩).trans σ
  have hc (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
      (j+2 = i ∧ k+2 = i+1) ∨ (k+2 = i ∧ j+2 = i+1) := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  have hpair (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
      interface P (σ (j+2)) (σ (k+2)) = rayInHex n v (d i) := by
    rcases hc i j k hij hjk hki with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [h1,h2,hσ]
    · rw [h1,h2,interface,Set.inter_comm,← interface,hσ]
  exact ⟨τ,hpair a b c hab hbc hca,hpair b c a hbc hca hab,hpair c a b hca hab hbc⟩

theorem ray_interface_sides {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    {v : ℤ × ℤ} (hv : latticePoint v ∈ interior (hex n))
    {i j : Fin 3} (hij : i ≠ j) {r : Fin 6}
    (hr : interface P i j = rayInHex n v r) :
    ∃ up : Bool, region (P i) ⊆ cutSide (rayAxis r) (rayOffset v r) up ∧
      region (P j) ⊆ cutSide (rayAxis r) (rayOffset v r) (!up) := by
  let p := latticePoint v
  let q := rayParam v r (1/2)
  have hp : p ∈ interface P i j := hr.symm ▸ ⟨interior_subset hv,0,le_rfl,by simp [p]⟩
  have hq : q ∈ interface P i j := hr.symm ▸
    ⟨interior_subset (rayParam_half_interior hv r),1/2,by norm_num,rfl⟩
  have hpl : p ∈ gridLine (rayAxis r) (rayOffset v r) :=
    range_rayParam v r ▸ ⟨0,rayParam_zero _ _⟩
  have hql : q ∈ gridLine (rayAxis r) (rayOffset v r) :=
    range_rayParam v r ▸ ⟨1/2,rfl⟩
  have hpq : p ≠ q := by
    change latticePoint v ≠ rayParam v r (1/2)
    rw [← rayParam_zero v r]
    exact (rayParam_injective v r).ne (by norm_num)
  obtain ⟨f,c,hf,hi,hj⟩ := interface_separation h hij
  have he (x : Point) (hx : x ∈ interface P i j) : f x = c :=
    le_antisymm (hi x hx.1) (hj x hx.2)
  have hf' : f.toLinearMap ≠ 0 := fun ez => hf (ContinuousLinearMap.ext fun x =>
    congrFun (congrArg DFunLike.coe ez) x)
  obtain ⟨a,ha,hfa⟩ := linear_eq_axis_of_two_points f.toLinearMap hf' hpl hql hpq
    ((he p hp).trans (he q hq).symm)
  have hfc (x : Point) : f x = a * axisCoord (rayAxis r) x := hfa x
  have hc : c = a * (rayOffset v r : ℝ) := by
    rw [← he p hp, hfc, show axisCoord (rayAxis r) p = _ from hpl]
  rcases lt_or_gt_of_ne ha with han | hap
  · refine ⟨true,fun x hx => ?_,fun x hx => ?_⟩
    · simpa [cutSide, hfc, hc, mul_le_mul_left_of_neg han] using hi x hx
    · simpa [cutSide, hfc, hc, mul_le_mul_left_of_neg han] using hj x hx
  · refine ⟨false,fun x hx => ?_,fun x hx => ?_⟩
    · simpa [cutSide, hfc, hc, mul_le_mul_iff_of_pos_left hap] using hi x hx
    · simpa [cutSide, hfc, hc, mul_le_mul_iff_of_pos_left hap] using hj x hx

theorem ray_half_mem {n : ℤ} {v : ℤ × ℤ} (hv : latticePoint v ∈ interior (hex n)) (r : Fin 6) :
    rayParam v r (1/2) ∈ rayInHex n v r :=
  ⟨interior_subset (rayParam_half_interior hv r), 1/2, by norm_num, rfl⟩

theorem gridBounds_convex (B : GridBounds) : Convex ℝ B.toRegion := by
  have he : B.toRegion =
      (axisLinear 0 ⁻¹' Set.Icc (B.aLo : ℝ) (B.aHi : ℝ)) ∩
      ((axisLinear 1 ⁻¹' Set.Icc (B.bLo : ℝ) (B.bHi : ℝ)) ∩
        (axisLinear 2 ⁻¹' Set.Icc (B.sumLo : ℝ) (B.sumHi : ℝ))) := by
    ext p
    simp [axisLinear_apply, axisCoord, GridBounds.toRegion, and_assoc]
  rw [he]
  exact ((convex_Icc _ _).linear_preimage _).inter
    (((convex_Icc _ _).linear_preimage _).inter ((convex_Icc _ _).linear_preimage _))

theorem partition_restore {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    (σ : Equiv.Perm (Fin 3)) (B : Fin 3 → GridBounds)
    (hsub : ∀ i, region (P (σ i)) ⊆ (B i).toRegion)
    (hhex : ∀ i, (B i).toRegion ⊆ hex n)
    (hdis : Pairwise (fun i j => Disjoint (interior (B i).toRegion) (B j).toRegion)) :
    ∀ i, region (P (σ i)) = (B i).toRegion := by
  intro i
  apply Set.Subset.antisymm (hsub i)
  have hI := (polyiamond_closed_solid (h.1 (σ i))).2.1.mono (interior_mono (hsub i))
  have hin : interior (B i).toRegion ⊆ region (P (σ i)) := by
    intro p hp
    have hph := hhex i (interior_subset hp)
    rw [← h.2.1] at hph
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hph
    obtain ⟨j,rfl⟩ := σ.surjective j
    by_cases hij : i = j
    · exact hij.symm ▸ hj
    · exact (Set.disjoint_left.mp (hdis hij) hp (hsub j hj)).elim
  have hc := closure_minimal hin (polyiamond_closed_solid (h.1 (σ i))).1
  rw [(gridBounds_convex (B i)).closure_interior_eq_closure_of_nonempty_interior hI] at hc
  exact subset_closure.trans hc

theorem piece_subset_hex {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P) (i : Fin 3) :
    region (P i) ⊆ hex n := by
  rw [← h.2.1]
  intro x hx
  exact Set.mem_iUnion.mpr ⟨i,hx⟩

theorem interior_hex_bounds {n : ℤ} {s t : ℤ}
    (h : latticePoint (s,t) ∈ interior (hex n)) : |s| < n ∧ |t| < n ∧ |s+t| < n := by
  rw [hex_eq_gridBounds, gridBounds_interior] at h
  simp only [Set.mem_ofPred_eq,hexBounds,latticePoint,Prod.fst,Prod.snd,Int.cast_neg] at h
  obtain ⟨ha,ha',hb,hb',hc,hc'⟩ := h
  simp only [abs_lt]
  exact ⟨⟨by exact_mod_cast ha,by exact_mod_cast ha'⟩,
    ⟨by exact_mod_cast hb,by exact_mod_cast hb'⟩,
    ⟨by exact_mod_cast hc,by exact_mod_cast hc'⟩⟩

theorem frame_lattice_surjective (g : Fin 6 × Bool) : Function.Surjective (frameLattice g) := by
  intro v
  refine ⟨frameLattice (aux_S2_inv g) v, ?_⟩
  have h : latticePoint (frameLattice g (frameLattice (aux_S2_inv g) v)) = latticePoint v := by
    rw [← frame_lattice, ← frame_lattice]
    exact (aux_S2_inverse g (latticePoint v)).2
  exact Prod.ext (Int.cast_injective (congrArg Prod.fst h))
    (Int.cast_injective (congrArg Prod.snd h))

theorem interface_swap {P : Fin 3 → Piece} (i j : Fin 3) :
    interface P i j = interface P j i := Set.inter_comm _ _

theorem ray_interface_oriented {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    {v : ℤ × ℤ} (hv : latticePoint v ∈ interior (hex n))
    {i j : Fin 3} (hij : i ≠ j) {r : Fin 6}
    (hr : interface P i j = rayInHex n v r) {x : Point} (hx : x ∈ region (P j))
    (hl : axisCoord (rayAxis r) x < (rayOffset v r : ℝ)) :
    region (P i) ⊆ cutSide (rayAxis r) (rayOffset v r) true ∧
      region (P j) ⊆ cutSide (rayAxis r) (rayOffset v r) false := by
  obtain ⟨up,hi,hj⟩ := ray_interface_sides h hv hij hr
  cases up
  · exact (hl.not_ge (hj hx)).elim
  · exact ⟨hi,hj⟩

end HexD3
