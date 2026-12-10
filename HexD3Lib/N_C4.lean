module

public import HexD3Lib.Defs
public import HexD3Lib.N_C3

@[expose] public section

namespace HexD3

lemma aux_C4_spread_cast (a b c : ℕ) :
    ((spread a b c : ℕ) : ℚ) = spread (a : ℚ) (b : ℚ) (c : ℚ) := by
  unfold spread
  rw [Nat.cast_sub (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))]
  simp [max_assoc, min_assoc]

lemma aux_C4_formula (a b c m : ℚ) (hs : a + b + c = 3 * m) :
    spread a b c = max |b - c| ((3 * |a - m| + |b - c|) / 2) := by
  unfold spread
  simp only [max_def, min_def, abs]
  split_ifs <;> linarith

lemma aux_C4_mean (a b c m : ℚ) (hs : a + b + c = 3 * m) :
    3 * |a - m| / 2 ≤ spread a b c := by
  rw [aux_C4_formula a b c m hs]
  have := abs_nonneg (b - c)
  have := le_max_right |b - c| ((3 * |a - m| + |b - c|) / 2)
  linarith

theorem spread_mean_lower {n : ℤ} {P : Fin 3 → Piece} (hn : 0 < n) (h : IsPartition n P)
    (i : Fin 3) : 3 * |(area (P i) : ℚ) - 2 * (n : ℚ) ^ 2| / 2 ≤ (defect P : ℚ) := by
  have hs : (area (P 0) : ℚ) + (area (P 1) : ℚ) + (area (P 2) : ℚ) = 3 * (2 * (n : ℚ) ^ 2) := by
    have ht := total_area hn h
    have htq : (area (P 0) : ℚ) + (area (P 1) : ℚ) + (area (P 2) : ℚ) = 6 * (n : ℚ) ^ 2 := by exact_mod_cast ht
    linarith
  unfold defect
  rw [aux_C4_spread_cast]
  fin_cases i
  · exact aux_C4_mean _ _ _ _ hs
  · have hh := aux_C4_mean (area (P 1) : ℚ) (area (P 0) : ℚ) (area (P 2) : ℚ) (2 * (n : ℚ)^2) (by linarith)
    simpa [spread, max_comm, min_comm] using hh
  · have hh := aux_C4_mean (area (P 2) : ℚ) (area (P 0) : ℚ) (area (P 1) : ℚ) (2 * (n : ℚ)^2) (by linarith)
    simpa [spread, max_comm, max_left_comm, max_assoc, min_comm, min_left_comm, min_assoc] using hh

set_option maxHeartbeats 2000000 in
theorem spread_gap_eq {n : ℤ} {P : Fin 3 → Piece} (hn : 0 < n) (h : IsPartition n P)
    (σ : Equiv.Perm (Fin 3)) :
    (defect P : ℚ) =
      gapDefect ((area (P (σ 0)) : ℤ) - 2 * n ^ 2)
        |(area (P (σ 1)) : ℤ) - (area (P (σ 2)) : ℤ)| := by
  have hs : (area (P 0) : ℚ) + (area (P 1) : ℚ) + (area (P 2) : ℚ) = 3 * (2 * (n : ℚ) ^ 2) := by
    have ht := total_area hn h
    have htq : (area (P 0) : ℚ) + (area (P 1) : ℚ) + (area (P 2) : ℚ) = 6 * (n : ℚ) ^ 2 := by exact_mod_cast ht
    linarith
  have h01 : σ 0 ≠ σ 1 := fun h => by have hh := σ.injective h; norm_num at hh
  have h02 : σ 0 ≠ σ 2 := fun h => by have hh := σ.injective h; norm_num at hh
  have h12 : σ 1 ≠ σ 2 := fun h => by have hh := σ.injective h; norm_num at hh
  have hsum : (area (P (σ 0)) : ℚ) + (area (P (σ 1)) : ℚ) + (area (P (σ 2)) : ℚ) = 3 * (2 * (n : ℚ)^2) := by
    generalize σ 0 = i0 at *
    generalize σ 1 = i1 at *
    generalize σ 2 = i2 at *
    fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;> simp_all <;> linarith
  have hspread : spread (area (P 0) : ℚ) (area (P 1) : ℚ) (area (P 2) : ℚ) =
      spread (area (P (σ 0)) : ℚ) (area (P (σ 1)) : ℚ) (area (P (σ 2)) : ℚ) := by
    generalize σ 0 = i0 at *
    generalize σ 1 = i1 at *
    generalize σ 2 = i2 at *
    fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
      simp_all [spread, max_comm, max_left_comm, max_assoc, min_comm, min_left_comm, min_assoc] <;>
      simp only [max_def, min_def] <;> split_ifs <;> linarith
  unfold defect
  rw [aux_C4_spread_cast, hspread, aux_C4_formula _ _ _ _ hsum]
  simp only [gapDefect, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast]

end HexD3
