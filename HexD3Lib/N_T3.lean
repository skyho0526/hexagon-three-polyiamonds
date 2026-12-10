module

public import HexD3Lib.Defs

@[expose] public section

namespace HexD3

theorem rho_nearest (n x : ℤ) :
    (∀ k : ℤ, rho n x ≤ |x - n - 4 * k|) ∧
      |x - n - 4 * tBest n x| = rho n x ∧ 0 ≤ rho n x ∧ rho n x ≤ 2 := by
  have hr : 0 ≤ (x - n) % 4 ∧ (x - n) % 4 < 4 :=
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  unfold rho tBest
  dsimp only
  simp only [min_def]
  constructor
  · intro k
    have ha := abs_nonneg (x - n - 4 * k)
    have hb := le_abs_self (x - n - 4 * k)
    have hc := neg_le_abs (x - n - 4 * k)
    split_ifs <;> omega
  · have hr2 : 0 ≤ (x - n + 2) % 4 ∧ (x - n + 2) % 4 < 4 :=
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    rw [abs_eq_max_neg]
    simp only [max_def]
    split_ifs <;> omega

theorem best_tGap {n x : ℤ} (hx : n < x) (hxn : x < 2 * n) :
    0 ≤ tBest n x ∧ tBest n x < x - n ∧
      tGap n x (tBest n x) = gamma n x * rho n x ∧
      ∀ t : ℤ, -n < t → t < x - n → gamma n x * rho n x ≤ tGap n x t := by
  have hr := rho_nearest n x
  have hg : 0 ≤ gamma n x := by unfold gamma; omega
  have hb0 : 0 ≤ tBest n x := by unfold tBest; apply Int.ediv_nonneg <;> omega
  have hb1 : tBest n x < x - n := by
    unfold tBest
    have h := Int.ediv_mul_le (x - n + 2) (by decide : (4 : ℤ) ≠ 0)
    omega
  refine ⟨hb0, hb1, ?_, ?_⟩
  · simp only [tGap, if_pos hb0]
    congr 1
    have he : 4 * tBest n x - (x - n) = -(x - n - 4 * tBest n x) := by ring
    rw [he, abs_neg]
    exact hr.2.1
  · intro t ht htx
    by_cases ht0 : 0 ≤ t
    · simp only [tGap, if_pos ht0]
      apply mul_le_mul_of_nonneg_left _ hg
      have h := hr.1 t
      rw [← abs_neg (x - n - 4 * t)] at h
      convert h using 1 <;> congr 1 <;> ring
    · simp only [tGap, if_neg ht0]
      have hρ : rho n x ≤ x - n := by
        have h := hr.1 0
        simpa [abs_of_nonneg (by omega : 0 ≤ x - n)] using h
      have hγ : 0 ≤ 2 * gamma n x + t := by unfold gamma; omega
      have hmul := mul_nonneg (show 0 ≤ -t by omega) hγ
      have hmul2 := mul_le_mul_of_nonneg_left hρ hg
      nlinarith

end HexD3
