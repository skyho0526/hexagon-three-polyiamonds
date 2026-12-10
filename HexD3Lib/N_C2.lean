module

public import HexD3Lib.Defs
public import HexD3Lib.N_C1

@[expose] public section

namespace HexD3

lemma aux_C2_sum_affine (a b c d : ℤ) (h : a ≤ b) :
    2 * (∑ x ∈ Finset.Ico a b, (c * x + d)) =
      (b - a) * (c * (a + b - 1) + 2 * d) := by
  rw [Int.Ico_eq_finset_map, Finset.sum_map]
  let m := (b - a).toNat
  have hm : (m : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
  have ht := Finset.sum_range_sub (fun i : ℕ => c * (i : ℤ) ^ 2 +
      (2 * c * a - c + 2 * d) * (i : ℤ)) m
  have he : (∑ i ∈ Finset.range m, (2 * (c * (a + (i : ℤ)) + d))) =
      c * (m : ℤ) ^ 2 + (2 * c * a - c + 2 * d) * (m : ℤ) := by
    calc
      _ = ∑ i ∈ Finset.range m, ((c * ((i : ℤ) + 1) ^ 2 +
          (2 * c * a - c + 2 * d) * ((i : ℤ) + 1)) -
          (c * (i : ℤ) ^ 2 + (2 * c * a - c + 2 * d) * (i : ℤ))) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = _ := by simpa using ht
  change 2 * (∑ i ∈ Finset.range m, (c * (a + (i : ℤ)) + d)) = _
  rw [Finset.mul_sum, he, hm]
  ring

lemma aux_C2_hex_neg (n b : ℤ) (_hn : 0 < n) (hb : -n ≤ b ∧ b < 0) :
    ((rowCount (hexBounds n) b true + rowCount (hexBounds n) b false : ℕ) : ℤ) =
      4*n + 2*b + 1 := by
  simp only [rowCount, hexBounds, ↓reduceIte, Bool.false_eq_true]
  have h1 : min n (n - b - 0) = n := min_eq_left (by omega)
  have h2 : min n (n - b - 1) = n := min_eq_left (by omega)
  have h3 : max (-n) (-n - b - 0) = -n - b := by simpa using (max_eq_right (show -n ≤ -n - b from by omega))
  have h4 : max (-n) (-n - b - 1) = -n - b - 1 := max_eq_right (by omega)
  rw [h1, h2, h3, h4, Nat.cast_add, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  ring

lemma aux_C2_hex_pos (n b : ℤ) (hn : 0 < n) (hb : 0 ≤ b ∧ b < n) :
    ((rowCount (hexBounds n) b true + rowCount (hexBounds n) b false : ℕ) : ℤ) =
      4*n - 2*b - 1 := by
  simp only [rowCount, hexBounds, ↓reduceIte, Bool.false_eq_true]
  have h1 : min n (n - b - 0) = n - b := by simpa using (min_eq_right (show n - b ≤ n from by omega))
  have h2 : min n (n - b - 1) = n - b - 1 := min_eq_right (by omega)
  have h3 : max (-n) (-n - b - 0) = -n := max_eq_left (by omega)
  have h4 : max (-n) (-n - b - 1) = -n := max_eq_left (by omega)
  rw [h1, h2, h3, h4, Nat.cast_add, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  ring

lemma aux_C2_split (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) (f : ℤ → ℤ) :
    (∑ x ∈ Finset.Ico a c, f x) =
      (∑ x ∈ Finset.Ico a b, f x) + ∑ x ∈ Finset.Ico b c, f x := by
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.sum_union
    (Finset.Ico_disjoint_Ico_consecutive a b c)]

theorem hex_cell_count {n : ℤ} (hn : 0 < n) :
    (area (cellsInBounds (hexBounds n)) : ℤ) = 6 * n ^ 2 := by
  rw [area_by_rows, Nat.cast_sum]
  change (∑ b ∈ Finset.Ico (-n) n,
      ((rowCount (hexBounds n) b true + rowCount (hexBounds n) b false : ℕ) : ℤ)) = _
  rw [aux_C2_split (-n) 0 n (by omega) (by omega)]
  have hneg : (∑ b ∈ Finset.Ico (-n) 0,
      ((rowCount (hexBounds n) b true + rowCount (hexBounds n) b false : ℕ) : ℤ)) =
      ∑ b ∈ Finset.Ico (-n) 0, (2*b + (4*n+1)) := by
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mem_Ico] at hb
    rw [aux_C2_hex_neg n b hn hb]
    ring
  have hpos : (∑ b ∈ Finset.Ico 0 n,
      ((rowCount (hexBounds n) b true + rowCount (hexBounds n) b false : ℕ) : ℤ)) =
      ∑ b ∈ Finset.Ico 0 n, ((-2)*b + (4*n-1)) := by
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mem_Ico] at hb
    rw [aux_C2_hex_pos n b hn hb]
    ring
  rw [hneg, hpos]
  have h₁ := aux_C2_sum_affine (-n) 0 2 (4*n+1) (by omega)
  have h₂ := aux_C2_sum_affine 0 n (-2) (4*n-1) (by omega)
  nlinarith

lemma aux_C2_cap_neg (n s b : ℤ) (hs : 0 ≤ s) (hsn : s < n)
    (hb : -n ≤ b ∧ b < 0) :
    ((rowCount (capBounds n s) b true + rowCount (capBounds n s) b false : ℕ) : ℤ) =
      2 * (n-s) := by
  simp only [rowCount, capBounds, hexBounds, ↓reduceIte, Bool.false_eq_true]
  have h1 : min n (n-b-0) = n := min_eq_left (by omega)
  have h2 : min n (n-b-1) = n := min_eq_left (by omega)
  have h3 : max s (-n-b-0) = s := max_eq_left (by omega)
  have h4 : max s (-n-b-1) = s := max_eq_left (by omega)
  rw [h1, h2, h3, h4, Nat.cast_add, Int.toNat_of_nonneg (by omega)]
  ring

lemma aux_C2_cap_pos (n s b : ℤ) (hs : 0 ≤ s) (hsn : s < n)
    (hb : 0 ≤ b ∧ b < n-s) :
    ((rowCount (capBounds n s) b true + rowCount (capBounds n s) b false : ℕ) : ℤ) =
      2 * (n-s-b) - 1 := by
  simp only [rowCount, capBounds, hexBounds, ↓reduceIte, Bool.false_eq_true]
  have h1 : min n (n-b-0) = n-b := by simpa using (min_eq_right (show n-b ≤ n from by omega))
  have h2 : min n (n-b-1) = n-b-1 := min_eq_right (by omega)
  have h3 : max s (-n-b-0) = s := max_eq_left (by omega)
  have h4 : max s (-n-b-1) = s := max_eq_left (by omega)
  rw [h1, h2, h3, h4, Nat.cast_add, Int.toNat_of_nonneg (by omega),
      Int.toNat_of_nonneg (by omega)]
  ring

lemma aux_C2_cap_zero (n s b : ℤ) (hs : 0 ≤ s) (hsn : s < n)
    (hb : n-s ≤ b ∧ b < n) :
    ((rowCount (capBounds n s) b true + rowCount (capBounds n s) b false : ℕ) : ℤ) = 0 := by
  have hb0 : 0 ≤ b := by omega
  simp only [rowCount, capBounds, hexBounds, ↓reduceIte, Bool.false_eq_true]
  have h1 : min n (n-b-0) = n-b := by simpa using (min_eq_right (show n-b ≤ n from by omega))
  have h2 : min n (n-b-1) = n-b-1 := min_eq_right (by omega)
  have h3 : max s (-n-b-0) = s := max_eq_left (by omega)
  have h4 : max s (-n-b-1) = s := max_eq_left (by omega)
  rw [h1, h2, h3, h4, Int.toNat_of_nonpos (by omega), Int.toNat_of_nonpos (by omega)]
  rfl

theorem cap_nonneg_count {n s : ℤ} (hs : 0 ≤ s) (hsn : s < n) :
    (area (cellsInBounds (capBounds n s)) : ℤ) = (2 * n - s) ^ 2 - n ^ 2 := by
  rw [area_by_rows, Nat.cast_sum]
  change (∑ b ∈ Finset.Ico (-n) n,
      ((rowCount (capBounds n s) b true + rowCount (capBounds n s) b false : ℕ) : ℤ)) = _
  rw [aux_C2_split (-n) 0 n (by omega) (by omega)]
  rw [aux_C2_split 0 (n-s) n (by omega) (by omega)]
  have hneg : (∑ b ∈ Finset.Ico (-n) 0,
      ((rowCount (capBounds n s) b true + rowCount (capBounds n s) b false : ℕ) : ℤ)) =
      ∑ b ∈ Finset.Ico (-n) 0, (0*b + 2*(n-s)) := by
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mem_Ico] at hb
    rw [aux_C2_cap_neg n s b hs hsn hb]
    ring
  have hpos : (∑ b ∈ Finset.Ico 0 (n-s),
      ((rowCount (capBounds n s) b true + rowCount (capBounds n s) b false : ℕ) : ℤ)) =
      ∑ b ∈ Finset.Ico 0 (n-s), ((-2)*b + (2*(n-s)-1)) := by
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mem_Ico] at hb
    rw [aux_C2_cap_pos n s b hs hsn hb]
    ring
  have hzero : (∑ b ∈ Finset.Ico (n-s) n,
      ((rowCount (capBounds n s) b true + rowCount (capBounds n s) b false : ℕ) : ℤ)) = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_Ico] at hb
    exact aux_C2_cap_zero n s b hs hsn hb
  rw [hneg, hpos, hzero]
  have h₁ := aux_C2_sum_affine (-n) 0 0 (2*(n-s)) (by omega)
  have h₂ := aux_C2_sum_affine 0 (n-s) (-2) (2*(n-s)-1) (by omega)
  nlinarith

end HexD3
