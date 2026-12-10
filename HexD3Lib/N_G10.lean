module

public import HexD3Lib.RayRecovery

@[expose] public section

namespace HexD3

set_option maxRecDepth 10000 in
private theorem t_direction_order :
    ∀ d : Fin 3 → Fin 6, d 0 ≠ d 1 → d 1 ≠ d 2 → d 2 ≠ d 0 →
      (∃ i j : Fin 3, d i + 3 = d j) →
      ∃ (g : Fin 6 × Bool) (i j k : Fin 3), i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
        d i = frameDirection g 4 ∧ d j = frameDirection g 3 ∧ d k = frameDirection g 1 := by
  decide +kernel

private theorem canonical_t_regions {n s t : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    (σ : Equiv.Perm (Fin 3)) (hv : latticePoint (s,t) ∈ interior (hex n))
    (h01 : interface P (σ 0) (σ 1) = rayInHex n (s,t) 4)
    (h12 : interface P (σ 1) (σ 2) = rayInHex n (s,t) 3)
    (h20 : interface P (σ 2) (σ 0) = rayInHex n (s,t) 1) :
    ∀ i, region (P (σ i)) = (tBounds n s t i).toRegion := by
  have hp01 : rayParam (s,t) 4 (1/2) ∈ interface P (σ 0) (σ 1) := h01.symm ▸ ray_half_mem hv 4
  have hp12 : rayParam (s,t) 3 (1/2) ∈ interface P (σ 1) (σ 2) := h12.symm ▸ ray_half_mem hv 3
  have h02 := (interface_swap (P := P) (σ 0) (σ 2)).trans h20
  have h21 := (interface_swap (P := P) (σ 2) (σ 1)).trans h12
  have hA := ray_interface_oriented h hv (σ.injective.ne (by decide)) h01 hp12.1
    (by norm_num [rayAxis,rayOffset,axisCoord,rayParam,latticePoint,direction])
  have hB := ray_interface_oriented h hv (σ.injective.ne (by decide)) h02 hp12.2
    (by norm_num [rayAxis,rayOffset,axisCoord,rayParam,latticePoint,direction])
  have hC := ray_interface_oriented h hv (σ.injective.ne (by decide)) h21 hp01.2
    (by norm_num [rayAxis,rayOffset,axisCoord,rayParam,latticePoint,direction])
  have hs := (interior_hex_bounds hv).1
  have ht := (interior_hex_bounds hv).2.1
  have hs' : |(s : ℝ)| < n := by exact_mod_cast hs
  have ht' : |(t : ℝ)| < n := by exact_mod_cast ht
  apply partition_restore h σ (tBounds n s t)
  · intro i x hx
    have hH := piece_subset_hex h (σ i) hx
    fin_cases i
    · have ha := hA.1 hx
      simp [cutSide,rayAxis,rayOffset,axisCoord] at ha
      simp [hex,abs_le] at hH
      simp [tBounds,capBounds,hexBounds,GridBounds.toRegion]
      tauto
    · have ha := hA.2 hx
      have hb := hC.2 hx
      simp [cutSide,rayAxis,rayOffset,axisCoord] at ha hb
      simp [hex,abs_le] at hH
      simp [tBounds,hexBounds,GridBounds.toRegion]
      tauto
    · have ha := hB.2 hx
      have hb := hC.1 hx
      simp [cutSide,rayAxis,rayOffset,axisCoord] at ha hb
      simp [hex,abs_le] at hH
      simp [tBounds,hexBounds,GridBounds.toRegion]
      tauto
  · intro i x hx
    simp only [abs_lt] at hs' ht'
    fin_cases i <;> simp [tBounds,capBounds,hexBounds,GridBounds.toRegion] at hx <;>
      simp [hex,abs_le] <;> grind
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    rw [gridBounds_interior] at hx
    fin_cases i <;> fin_cases j <;>
      simp [tBounds,capBounds,hexBounds,GridBounds.toRegion] at hij hx hy <;> grind

theorem tform_of_opposite_rays {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    {v : ℤ × ℤ} (hv : JunctionAt n P (latticePoint v))
    {d : Fin 3 → Fin 6} (hr : ThreeRays n P v d) (hd : HasOppositeRays d) :
    ∃ s t, TForm n P s t := by
  obtain ⟨g,i,j,k,hij,hjk,hki,hi,hj,hk⟩ :=
    t_direction_order d (hr.1.ne (by decide)) (hr.1.ne (by decide)) (hr.1.ne (by decide)) hd
  obtain ⟨σ,h01,h12,h20⟩ := pairwise_ray_relabel hr hij hjk hki
  rw [hi] at h01
  rw [hj] at h12
  rw [hk] at h20
  obtain ⟨⟨s,t⟩,hw⟩ := frame_lattice_surjective g v
  obtain ⟨Q,hQ,himg⟩ := partition_frame_preimage h g
  have hwi := frame_preimage_interior hw hv.1
  obtain ⟨hs,ht,hst⟩ := interior_hex_bounds hwi
  refine ⟨s,t,hs,ht,hst,g,σ,?_⟩
  have hreg := canonical_t_regions hQ σ hwi (frame_preimage_interface himg hw h01)
    (frame_preimage_interface himg hw h12) (frame_preimage_interface himg hw h20)
  intro l
  rw [← hreg, himg]

end HexD3
