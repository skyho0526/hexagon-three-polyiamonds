module

public import HexD3Lib.RayRecovery

@[expose] public section

namespace HexD3

private theorem normalize_even_vertex {n : ℤ} {v : ℤ × ℤ}
    (hv : latticePoint v ∈ interior (hex n)) :
    ∃ (a b : ℤ) (g : Fin 6 × Bool), 0 ≤ a ∧ 0 ≤ b ∧ a+b < n ∧
      g.1.val % 2 = 0 ∧ frameLattice g (a,b) = v := by
  rcases v with ⟨x,y⟩
  obtain ⟨hx',hy',hxy'⟩ := interior_hex_bounds hv
  simp only [abs_lt] at hx' hy' hxy'
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · exact ⟨x,y,(0,false),hx,hy,hxy'.2,rfl,rfl⟩
    · by_cases hxy : 0 ≤ x+y
      · refine ⟨x+y,-y,(0,true),by omega,by omega,by omega,rfl,?_⟩
        apply Prod.ext <;> simp [frameLattice]
      · refine ⟨-x-y,x,(4,false),by omega,hx,by omega,rfl,?_⟩
        apply Prod.ext <;> simp [frameLattice,Function.iterate_succ_apply] <;> omega
  · by_cases hy : 0 ≤ y
    · by_cases hxy : 0 ≤ x+y
      · refine ⟨-x,x+y,(2,true),by omega,by omega,by omega,rfl,?_⟩
        apply Prod.ext <;> simp [frameLattice,Function.iterate_succ_apply] <;> omega
      · refine ⟨y,-x-y,(2,false),hy,by omega,by omega,rfl,?_⟩
        apply Prod.ext <;> simp [frameLattice,Function.iterate_succ_apply] <;> omega
    · refine ⟨-y,-x,(4,true),by omega,by omega,by omega,rfl,?_⟩
      apply Prod.ext <;> simp [frameLattice,Function.iterate_succ_apply] <;> omega

private theorem frameLattice_rotate (g : Fin 6 × Bool) (w : ℤ × ℤ) :
    frameLattice (g.1+1,g.2) w = frameLattice (1,false) (frameLattice g w) := by
  rcases g with ⟨r,b⟩
  fin_cases r <;> cases b <;> apply Prod.ext <;>
    simp [frameLattice,Function.iterate_succ_apply] <;> omega

private theorem normalize_y_vertex {n : ℤ} {v : ℤ × ℤ}
    (hv : latticePoint v ∈ interior (hex n)) (odd : Bool) :
    ∃ (a b : ℤ) (g : Fin 6 × Bool), 0 ≤ a ∧ 0 ≤ b ∧ a+b < n ∧
      g.1.val % 2 = (if odd then 1 else 0) ∧ frameLattice g (a,b) = v := by
  cases odd
  · exact normalize_even_vertex hv
  · obtain ⟨w,hw⟩ := frame_lattice_surjective (1,false) v
    obtain ⟨a,b,g,ha,hb,hab,hg,hgw⟩ := normalize_even_vertex (frame_preimage_interior hw hv)
    refine ⟨a,b,(g.1+1,g.2),ha,hb,hab,?_,?_⟩
    · have hp : ∀ r : Fin 6, r.val % 2 = 0 → (r+1).val % 2 = 1 := by decide +kernel
      exact hp g.1 hg
    · rw [frameLattice_rotate,hgw,hw]

private theorem y_alternate_parity {d : Fin 3 → Fin 6} (hd : HasAlternateRays d) :
    ∃ odd : Bool, Set.range d = {r : Fin 6 | r.val % 2 = (if odd then 1 else 0)} := by
  obtain ⟨a,ha⟩ := hd
  have h (a : Fin 6) : ∀ r : Fin 6,
      (r = a ∨ r = a+2 ∨ r = a+4) ↔ r.val % 2 = a.val % 2 := by
    fin_cases a <;> decide
  rw [ha]
  by_cases hp : a.val % 2 = 0
  · refine ⟨false,?_⟩
    ext r
    simpa [hp] using h a r
  · have hp' : a.val % 2 = 1 := by omega
    refine ⟨true,?_⟩
    ext r
    simpa [hp'] using h a r

private theorem frame_even_ray_parity :
    ∀ (g : Fin 6 × Bool) (r : Fin 6), r.val % 2 = 0 →
      (frameDirection g r).val % 2 = g.1.val % 2 := by
  decide +kernel

private theorem frameDirection_injective (g : Fin 6 × Bool) :
    Function.Injective (frameDirection g) := by
  have h : ∀ (g : Fin 6 × Bool) (a b : Fin 6),
      frameDirection g a = frameDirection g b → a = b := by decide +kernel
  exact h g

private theorem canonical_y_regions {n s t : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    (σ : Equiv.Perm (Fin 3)) (hv : latticePoint (s,t) ∈ interior (hex n))
    (h01 : interface P (σ 0) (σ 1) = rayInHex n (s,t) 0)
    (h12 : interface P (σ 1) (σ 2) = rayInHex n (s,t) 2)
    (h20 : interface P (σ 2) (σ 0) = rayInHex n (s,t) 4) :
    ∀ i, region (P (σ i)) = (yBounds n s t i).toRegion := by
  have hp12 : rayParam (s,t) 2 (1/2) ∈ interface P (σ 1) (σ 2) := h12.symm ▸ ray_half_mem hv 2
  have hp20 : rayParam (s,t) 4 (1/2) ∈ interface P (σ 2) (σ 0) := h20.symm ▸ ray_half_mem hv 4
  have h10 := (interface_swap (P := P) (σ 1) (σ 0)).trans h01
  have h02 := (interface_swap (P := P) (σ 0) (σ 2)).trans h20
  have hA := ray_interface_oriented h hv (σ.injective.ne (by decide)) h02 hp12.2
    (by norm_num [rayAxis,rayOffset,axisCoord,rayParam,latticePoint,direction])
  have hB := ray_interface_oriented h hv (σ.injective.ne (by decide)) h10 hp20.2
    (by norm_num [rayAxis,rayOffset,axisCoord,rayParam,latticePoint,direction])
  have hC := ray_interface_oriented h hv (σ.injective.ne (by decide)) h12 hp20.1
    (by norm_num [rayAxis,rayOffset,axisCoord,rayParam,latticePoint,direction])
  obtain ⟨hs,ht,hst⟩ := interior_hex_bounds hv
  have hs' : |(s : ℝ)| < n := by exact_mod_cast hs
  have ht' : |(t : ℝ)| < n := by exact_mod_cast ht
  have hst' : |(s : ℝ) + t| < n := by exact_mod_cast hst
  apply partition_restore h σ (yBounds n s t)
  · intro i x hx
    have hH := piece_subset_hex h (σ i) hx
    simp [hex,abs_le] at hH
    fin_cases i
    · have ha := hA.1 hx
      have hb := hB.2 hx
      simp [cutSide,rayAxis,rayOffset,axisCoord] at ha hb
      simp [yBounds,hexBounds,GridBounds.toRegion]
      tauto
    · have hb := hB.1 hx
      have hc := hC.1 hx
      simp [cutSide,rayAxis,rayOffset,axisCoord] at hb hc
      simp [yBounds,hexBounds,GridBounds.toRegion]
      tauto
    · have ha := hA.2 hx
      have hc := hC.2 hx
      simp [cutSide,rayAxis,rayOffset,axisCoord] at ha hc
      simp [yBounds,hexBounds,GridBounds.toRegion]
      tauto
  · intro i x hx
    simp only [abs_lt] at hs' ht' hst'
    fin_cases i <;> simp [yBounds,hexBounds,GridBounds.toRegion] at hx <;>
      simp [hex,abs_le] <;> grind
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    rw [gridBounds_interior] at hx
    fin_cases i <;> fin_cases j <;>
      simp [yBounds,hexBounds,GridBounds.toRegion] at hij hx hy <;> grind

theorem yform_of_alternate_rays {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    {v : ℤ × ℤ} (hv : JunctionAt n P (latticePoint v))
    {d : Fin 3 → Fin 6} (hr : ThreeRays n P v d) (hd : HasAlternateRays d) :
    ∃ a b, YForm n P a b := by
  obtain ⟨odd,hd⟩ := y_alternate_parity hd
  obtain ⟨a,b,g,ha,hb,hab,hg,hw⟩ := normalize_y_vertex hv.1 odd
  have he (r : Fin 6) (h : r.val % 2 = 0) : frameDirection g r ∈ Set.range d := by
    rw [hd]
    exact (frame_even_ray_parity g r h).trans hg
  obtain ⟨i,hi⟩ := he 0 (by decide)
  obtain ⟨j,hj⟩ := he 2 (by decide)
  obtain ⟨k,hk⟩ := he 4 (by decide)
  have hinj := frameDirection_injective g
  have hij : i ≠ j := fun h => (by decide : (0 : Fin 6) ≠ 2)
    (hinj (hi.symm.trans ((congrArg d h).trans hj)))
  have hjk : j ≠ k := fun h => (by decide : (2 : Fin 6) ≠ 4)
    (hinj (hj.symm.trans ((congrArg d h).trans hk)))
  have hki : k ≠ i := fun h => (by decide : (4 : Fin 6) ≠ 0)
    (hinj (hk.symm.trans ((congrArg d h).trans hi)))
  obtain ⟨σ,h01,h12,h20⟩ := pairwise_ray_relabel hr hij hjk hki
  rw [hi] at h01
  rw [hj] at h12
  rw [hk] at h20
  obtain ⟨Q,hQ,himg⟩ := partition_frame_preimage h g
  have hwi := frame_preimage_interior hw hv.1
  refine ⟨a,b,ha,hb,hab,g,σ,?_⟩
  have hreg := canonical_y_regions hQ σ hwi (frame_preimage_interface himg hw h01)
    (frame_preimage_interface himg hw h12) (frame_preimage_interface himg hw h20)
  intro l
  rw [← hreg,himg]

end HexD3
