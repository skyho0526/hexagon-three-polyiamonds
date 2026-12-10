module

public import HexD3Lib.Defs

@[expose] public section

namespace HexD3

lemma aux_A1_sqrt_bounds : (17 / 10 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 7 / 4 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hp := Real.sqrt_nonneg 3
  constructor <;> nlinarith

lemma aux_A1_floor_bounds (n : ℤ) :
    (xMinus n : ℝ) ≤ (n : ℝ) * Real.sqrt 3 ∧
      (n : ℝ) * Real.sqrt 3 < (xMinus n : ℝ) + 1 := by
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

theorem candidate_range {n : ℤ} (hn : 4 ≤ n) :
    n < xMinus n ∧ xMinus n < xPlus n ∧ xPlus n < 2 * n ∧ 3 * n ≤ 2 * xMinus n := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hfloor := aux_A1_floor_bounds n
  have hs := aux_A1_sqrt_bounds
  have hl := mul_pos (show (0 : ℝ) < n by linarith) (sub_pos.mpr hs.1)
  have hu := mul_pos (show (0 : ℝ) < n by linarith) (sub_pos.mpr hs.2)
  have hupperR : ((xMinus n : ℝ) + 1) < 2 * n := by nlinarith
  have hupper : xMinus n + 1 < 2 * n := by exact_mod_cast hupperR
  have hlower : 3 * n ≤ 2 * xMinus n := by
    by_cases heq : n = 4
    · subst n
      have h6 : (6 : ℤ) ≤ xMinus 4 := by
        apply Int.le_floor.mpr
        norm_num
        nlinarith [aux_A1_sqrt_bounds.1]
      omega
    · have hn5 : 5 ≤ n := by omega
      have hn5R : (5 : ℝ) ≤ n := by exact_mod_cast hn5
      have hR : 3 * (n : ℝ) ≤ 2 * (xMinus n : ℝ) := by nlinarith
      exact_mod_cast hR
  unfold xPlus
  omega

theorem candidate_error_signs {n : ℤ} (hn : 4 ≤ n) :
    err n (xMinus n) < 0 ∧ 0 < err n (xPlus n) := by
  have hn0 : n ≠ 0 := by omega
  have hirr : Irrational ((n : ℝ) * Real.sqrt 3) :=
    (show Irrational (Real.sqrt 3) by norm_num).intCast_mul hn0
  have hf := aux_A1_floor_bounds n
  have hne := hirr.ne_int (xMinus n)
  have hleft : (xMinus n : ℝ) < (n : ℝ) * Real.sqrt 3 := lt_of_le_of_ne hf.1 (Ne.symm hne)
  have hright : (n : ℝ) * Real.sqrt 3 < (xPlus n : ℝ) := by simpa [xPlus] using hf.2
  have hpos : (0 : ℝ) < (xMinus n : ℝ) := by
    have h := (candidate_range hn).1
    exact_mod_cast (show 0 < xMinus n by omega)
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hleftsq : (xMinus n : ℝ)^2 < 3 * (n : ℝ)^2 := by nlinarith
  have hrightsq : 3 * (n : ℝ)^2 < (xPlus n : ℝ)^2 := by nlinarith
  constructor
  · have : (xMinus n)^2 < 3 * n^2 := by exact_mod_cast hleftsq
    unfold err
    omega
  · have : 3 * n^2 < (xPlus n)^2 := by exact_mod_cast hrightsq
    unfold err
    omega

end HexD3
