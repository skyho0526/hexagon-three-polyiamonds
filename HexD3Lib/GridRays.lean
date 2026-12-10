module

public import HexD3Lib.GridGeometry
public import HexD3Lib.N_G2

@[expose] public section

namespace HexD3

lemma rayParam_zero (v : ℤ × ℤ) (r : Fin 6) :
    rayParam v r 0 = latticePoint v := by simp [rayParam]

lemma direction_opposite (r : Fin 6) : direction (r + 3) = -direction r := by
  fin_cases r <;> norm_num [direction, Matrix.cons_val, Fin.isValue]

lemma direction_ne_zero (r : Fin 6) : direction r ≠ 0 := by
  fin_cases r <;> norm_num [direction, Matrix.cons_val, Fin.isValue, Prod.ext_iff]

lemma rayParam_injective (v : ℤ × ℤ) (r : Fin 6) : Function.Injective (rayParam v r) := by
  intro a b hab
  change latticePoint v + a • direction r = latticePoint v + b • direction r at hab
  have hh := sub_eq_zero.mpr (add_left_cancel hab)
  rw [← sub_smul] at hh
  exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right (direction_ne_zero r))

lemma range_rayParam (v : ℤ × ℤ) (r : Fin 6) :
    Set.range (rayParam v r) = gridLine (rayAxis r) (rayOffset v r) := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    fin_cases r <;> simp [rayParam,rayOffset,rayAxis,gridLine,axisCoord,latticePoint,direction] <;> ring
  · intro hp
    fin_cases r <;>
      simp [rayOffset,rayAxis,gridLine,axisCoord] at hp <;>
      first
      | (refine ⟨p.1-(v.1:ℝ), Prod.ext ?_ ?_⟩ <;> simp [rayParam,latticePoint,direction] <;> linarith)
      | (refine ⟨p.2-(v.2:ℝ), Prod.ext ?_ ?_⟩ <;> simp [rayParam,latticePoint,direction] <;> linarith)
      | (refine ⟨(v.1:ℝ)-p.1, Prod.ext ?_ ?_⟩ <;> simp [rayParam,latticePoint,direction] <;> linarith)
      | (refine ⟨(v.2:ℝ)-p.2, Prod.ext ?_ ?_⟩ <;> simp [rayParam,latticePoint,direction] <;> linarith)

lemma rayParam_half_interior {n : ℤ} {v : ℤ × ℤ} (hv : latticePoint v ∈ interior (hex n))
    (r : Fin 6) : rayParam v r (1/2) ∈ interior (hex n) := by
  rw [hex_eq_gridBounds, gridBounds_interior] at hv ⊢
  simp [hexBounds, latticePoint] at hv
  obtain ⟨hx,hx',hy,hy',hz,hz'⟩ := hv
  have hInt : -n < v.1 ∧ v.1 < n ∧ -n < v.2 ∧ v.2 < n ∧ -n < v.1+v.2 ∧ v.1+v.2 < n := by
    exact ⟨by exact_mod_cast hx, by exact_mod_cast hx', by exact_mod_cast hy, by exact_mod_cast hy',
      by exact_mod_cast hz, by exact_mod_cast hz'⟩
  have hs (x : ℤ) (hlo : -n < x) (hhi : x < n) :
      -(n : ℝ)+1 ≤ x ∧ (x : ℝ) ≤ n-1 := by
    exact ⟨by exact_mod_cast (show -n+1 ≤ x by omega),
      by exact_mod_cast (show x ≤ n-1 by omega)⟩
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hInt
  obtain ⟨ha,ha'⟩ := hs _ h1 h2
  obtain ⟨hb,hb'⟩ := hs _ h3 h4
  obtain ⟨hc,hc'⟩ := hs _ h5 h6
  push_cast at hc hc'
  fin_cases r <;> simp [rayParam,rayAxis,hexBounds,latticePoint,direction] <;>
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

end HexD3
