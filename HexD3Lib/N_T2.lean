module

public import HexD3Lib.Defs
public import HexD3Lib.N_C1
public import HexD3Lib.N_C3
public import HexD3Lib.N_C4
public import HexD3Lib.N_G2
public import HexD3Lib.N_S3

@[expose] public section

namespace HexD3

lemma aux_T2_gap {n x t : ℤ} (hx : n < x) (hxn : x < 2 * n)
    (ht : -n < t) (htx : t < x - n) :
    |2 * tLowerArea n (2 * n - x) t - (6 * n ^ 2 - (x ^ 2 - n ^ 2))| =
      tGap n x t := by
  have hn : 0 < n := by omega
  by_cases h : 0 ≤ t
  · simp only [tLowerArea, tGap, if_neg (not_lt.mpr h), if_pos h, gamma]
    have hg : 0 ≤ 3 * n - x := by omega
    calc
      _ = |(3 * n - x) * (4 * t - (x - n))| := by congr 1 <;> ring
      _ = (3 * n - x) * |4 * t - (x - n)| := by rw [abs_mul, abs_of_nonneg hg]
  · have htneg : t < 0 := by omega
    simp only [tLowerArea, tGap, if_pos htneg, if_neg h, gamma]
    rw [abs_of_nonpos]
    · ring
    · nlinarith [sq_nonneg (x - 2 * n), mul_nonneg (show 0 ≤ -t by omega)
        (show 0 ≤ 2 * (3 * n - x) + t by omega)]

lemma aux_T2_row {n x b : ℤ} (hx : n < x) (hxn : x < 2*n)
    (hb : -n ≤ b) (hbhi : b < x-n) :
    ((rowCount (tBounds n (2*n-x) 0 1) b true +
      rowCount (tBounds n (2*n-x) 0 1) b false : ℕ) : ℤ) =
      tLowerArea n (2*n-x) (b+1) - tLowerArea n (2*n-x) b := by
  have hn : 0 < n := by omega
  have hs : 0 < 2*n-x := by omega
  simp only [rowCount, tBounds, hexBounds, Matrix.cons_val_one, Matrix.cons_val_zero,
    Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Int.toNat_of_nonneg]
  by_cases h : b < 0
  · have hb1 : b+1 ≤ 0 := by omega
    have h1 : min (2*n-x) (n-b-0) = 2*n-x := min_eq_left (by omega)
    have h2 : min (2*n-x) (n-b-1) = 2*n-x := min_eq_left (by omega)
    have h3 : max (-n) (-n-b-0) = -n-b-0 := max_eq_right (by omega)
    have h4 : max (-n) (-n-b-1) = -n-b-1 := max_eq_right (by omega)
    simp only [h1, h2, h3, h4]
    have hc : 0 ≤ 2*n-x - (-n-b-0) := by omega
    have hd : 0 ≤ 2*n-x - (-n-b-1) := by omega
    rw [Int.toNat_of_nonneg hc, Int.toNat_of_nonneg hd]
    simp only [tLowerArea, if_pos h]
    by_cases he : b+1 < 0
    · simp only [if_pos he]; ring
    · have : b = -1 := by omega
      subst b
      norm_num
      ring
  · have hb0 : 0 ≤ b := by omega
    have h1 : min (2*n-x) (n-b-0) = 2*n-x := min_eq_left (by omega)
    have h2 : min (2*n-x) (n-b-1) = 2*n-x := min_eq_left (by omega)
    have h3 : max (-n) (-n-b-0) = -n := max_eq_left (by omega)
    have h4 : max (-n) (-n-b-1) = -n := max_eq_left (by omega)
    simp only [h1, h2, h3, h4]
    have hc : 0 ≤ 2*n-x - (-n) := by omega
    rw [Int.toNat_of_nonneg hc]
    simp only [tLowerArea, if_neg h, if_neg (show ¬ b+1 < 0 by omega)]
    ring

theorem t_lower_count {n x t : ℤ} (hx : n < x) (hxn : x < 2 * n)
    (ht : -n < t) (htx : t < x - n) :
    (area (cellsInBounds (tBounds n (2 * n - x) t 1)) : ℤ) = tLowerArea n (2 * n - x) t := by
  have hn : 0 < n := by omega
  have hlen : 0 ≤ t - (-n) := by omega
  have hcast : ((t - (-n)).toNat : ℤ) = t - (-n) := Int.toNat_of_nonneg hlen
  rw [area_by_rows]
  simp only [tBounds, hexBounds, Matrix.cons_val_one, Matrix.cons_val_zero,
    Nat.cast_sum, Nat.cast_add]
  rw [← integerInterval_eq_Ico, integerInterval, Finset.sum_image]
  · have hrow : ∀ i ∈ Finset.range (t - -n).toNat,
        ((rowCount (tBounds n (2*n-x) t 1) (-n + (i : ℤ)) true +
          rowCount (tBounds n (2*n-x) t 1) (-n + (i : ℤ)) false : ℕ) : ℤ) =
        tLowerArea n (2*n-x) (-n + ((i+1 : ℕ) : ℤ)) -
          tLowerArea n (2*n-x) (-n + (i : ℤ)) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hiint : (i : ℤ) < t - -n := by
        exact_mod_cast (by simpa [hcast] using hi')
      have hr := aux_T2_row (n := n) (x := x) (b := -n + (i : ℤ)) hx hxn (by omega) (by omega)
      simpa only [rowCount, tBounds, hexBounds, Matrix.cons_val_one, Matrix.cons_val_zero,
        Nat.cast_add, Nat.cast_succ, add_assoc] using hr
    simp only [← Nat.cast_add]
    change (∑ i ∈ Finset.range (t - -n).toNat,
      ((rowCount (tBounds n (2*n-x) t 1) (-n + (i : ℤ)) true +
        rowCount (tBounds n (2*n-x) t 1) (-n + (i : ℤ)) false : ℕ) : ℤ)) = _
    rw [Finset.sum_congr rfl hrow]
    change (∑ i ∈ Finset.range (t - -n).toNat,
      ((fun j : ℕ => tLowerArea n (2*n-x) (-n + (j : ℤ))) (i+1) -
        (fun j : ℕ => tLowerArea n (2*n-x) (-n + (j : ℤ))) i)) = _
    have hsum := Finset.sum_range_sub (fun j : ℕ => tLowerArea n (2*n-x) (-n + (j : ℤ))) (t - -n).toNat
    rw [hsum]
    simp only [Nat.cast_zero, add_zero, hcast]
    have hz : tLowerArea n (2*n-x) (-n) = 0 := by
      simp only [tLowerArea, if_pos (show -n < 0 by omega)]
      ring
    rw [hz, sub_zero]
    have he : -n + (t - -n) = t := by ring
    rw [he]
  · intro a ha b hb hab
    exact_mod_cast (add_left_cancel hab)

theorem t_defect_formula {n x t : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    (hx : n < x) (hxn : x < 2 * n) (ht : TForm n P (2 * n - x) t) :
    (defect P : ℚ) = gapDefect (err n x) (tGap n x t) := by
  have hn : 0 < n := by omega
  have hs : 0 < 2*n-x := by omega
  obtain ⟨hsabs, htabs, hstabs, g, σ, hform⟩ := ht
  have htlow : -n < t := (abs_lt.mp htabs).1
  have hthi : t < x-n := by have hh := (abs_lt.mp hstabs).2; omega
  have hint : (interior (tBounds n (2*n-x) t 1).toRegion).Nonempty := by
    rw [gridBounds_interior]
    refine ⟨(0, -(n : ℝ) + 1/2), ?_⟩
    have hnR : (1 : ℝ) ≤ n := by
      have : 1 ≤ n := by omega
      exact_mod_cast this
    have hsR : (0 : ℝ) < (2*n-x : ℤ) := by exact_mod_cast hs
    have hsr : (2*n-x : ℤ) < n := by omega
    have hsrR : ((2*n-x : ℤ) : ℝ) < n := by exact_mod_cast hsr
    have htR : (-(n : ℝ)) + 1 ≤ t := by
      have : -n + 1 ≤ t := by omega
      exact_mod_cast this
    simp only [Set.mem_setOf_eq, tBounds, hexBounds, Matrix.cons_val_one,
      Matrix.cons_val_zero, GridBounds.toRegion, Prod.fst, Prod.snd, Int.cast_neg]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hreg := cellsInBounds_region hint
  have harea : area (P (σ 1)) = area (cellsInBounds (tBounds n (2*n-x) t 1)) := by
    apply area_of_frame_image
    rw [hreg]
    exact hform 1
  have hlower : (area (P (σ 1)) : ℤ) = tLowerArea n (2*n-x) t := by
    rw [harea]
    exact t_lower_count hx hxn htlow hthi
  have hcap : CapAt n (P (σ 0)) (2*n-x) := by
    refine ⟨g, ?_⟩
    simpa [tBounds] using hform 0
  have ha := (cap_areas (n := n) (s := 2*n-x) (S := P (σ 0))
    (by omega) (by omega) hcap).2 (by omega)
  have hfirst : (area (P (σ 0)) : ℤ) = x^2-n^2 := by
    convert ha using 1 <;> ring
  have hsum := total_area hn h
  have hperm := Equiv.sum_comp σ (fun i => (area (P i) : ℤ))
  simp only [Fin.sum_univ_three] at hperm
  have hthird : (area (P (σ 2)) : ℤ) =
      6*n^2 - (x^2-n^2) - tLowerArea n (2*n-x) t := by omega
  have hgap : |(area (P (σ 1)) : ℤ) - (area (P (σ 2)) : ℤ)| = tGap n x t := by
    rw [hlower, hthird]
    convert aux_T2_gap hx hxn htlow hthi using 1 <;> congr 1 <;> ring
  rw [spread_gap_eq hn h σ, hgap, hfirst]
  congr 1
  unfold err
  ring

end HexD3
