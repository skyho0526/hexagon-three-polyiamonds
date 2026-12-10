module

public import HexD3Lib.Defs

@[expose] public section

namespace HexD3

theorem toPlane_linearEquiv :
    ∃ e : Point ≃ₗ[ℝ] Plane, (e : Point → Plane) = toPlane := by
  have hs : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  let e : Point ≃ₗ[ℝ] Plane :=
    { toFun := toPlane
      invFun := fun v => (v 0 - v 1 / Real.sqrt 3, 2 * v 1 / Real.sqrt 3)
      left_inv := by
        intro p
        simp only [toPlane, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
        apply Prod.ext <;> field_simp <;> ring
      right_inv := by
        intro v
        ext i
        fin_cases i <;> simp [toPlane] <;> field_simp <;> ring
      map_add' := by
        intro p q
        ext i
        fin_cases i <;> simp [toPlane] <;> ring
      map_smul' := by
        intro c p
        ext i
        fin_cases i <;> simp [toPlane] <;> ring }
  exact ⟨e, rfl⟩

theorem plane_sqdist (p q : Point) :
    dist (toPlane p) (toPlane q) ^ 2 =
      (p.1 - q.1) ^ 2 + (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [toPlane, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sq_abs]
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [hs]

end HexD3
