module

public import HexD3Lib.Defs
public import HexD3Lib.N_C1
public import HexD3Lib.N_C3
public import HexD3Lib.N_G2
public import HexD3Lib.N_S3

@[expose] public section

namespace HexD3

lemma aux_Y1_sum_range (m : ℕ) (c d : ℤ) :
    2 * (∑ k ∈ Finset.range m, (c + d * (k : ℤ))) =
      2 * m * c + d * m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih]

lemma aux_Y1_sum_interval (l u c d : ℤ) (h : l ≤ u) :
    2 * (∑ k ∈ Finset.Ico l u, (c + d * k)) =
      2 * (u - l) * (c + d * l) + d * (u - l) * (u - l - 1) := by
  rw [Int.Ico_eq_finset_map, Finset.sum_map]
  have hm : (((u - l).toNat : ℕ) : ℤ) = u - l := Int.toNat_of_nonneg (by omega)
  have hh := aux_Y1_sum_range (u - l).toNat (c + d * l) d
  rw [hm] at hh
  convert hh using 1
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  change c + d * (l + (k : ℤ)) = c + d * l + d * (k : ℤ)
  ring

lemma aux_Y1_row_first_neg {n a b t : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b < n) (ht : -n ≤ t ∧ t < 0) :
    ((rowCount (yBounds n a b 0) t true + rowCount (yBounds n a b 0) t false : ℕ) : ℤ) =
      2 * (n - a) := by
  simp only [rowCount, yBounds, hexBounds, Matrix.cons_val_zero, Bool.false_eq_true,
    ↓reduceIte, Nat.cast_add]
  have h₁ : min n (n - t - 0) = n := min_eq_left (by omega)
  have h₂ : min n (n - t - 1) = n := min_eq_left (by omega)
  have h₃ : max a (-n - t - 0) = a := max_eq_left (by omega)
  have h₄ : max a (-n - t - 1) = a := max_eq_left (by omega)
  rw [h₁, h₂, h₃, h₄, Int.toNat_of_nonneg (by omega)]
  ring

lemma aux_Y1_row_first_pos {n a b t : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b < n) (ht : 0 ≤ t ∧ t < b) :
    ((rowCount (yBounds n a b 0) t true + rowCount (yBounds n a b 0) t false : ℕ) : ℤ) =
      2 * (n - a - t) - 1 := by
  simp only [rowCount, yBounds, hexBounds, Matrix.cons_val_zero, Bool.false_eq_true,
    ↓reduceIte, Nat.cast_add]
  have h₁ : min n (n - t - 0) = n - t - 0 := min_eq_right (by omega)
  have h₂ : min n (n - t - 1) = n - t - 1 := min_eq_right (by omega)
  have h₃ : max a (-n - t - 0) = a := max_eq_left (by omega)
  have h₄ : max a (-n - t - 1) = a := max_eq_left (by omega)
  rw [h₁, h₂, h₃, h₄, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  ring

lemma aux_Y1_row_second {n a b t : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b < n) (ht : b ≤ t ∧ t < n) :
    ((rowCount (yBounds n a b 1) t true + rowCount (yBounds n a b 1) t false : ℕ) : ℤ) =
      2 * (n - a - b) := by
  simp only [rowCount, yBounds, hexBounds, Matrix.cons_val_one, Matrix.cons_val_zero,
    Bool.false_eq_true, ↓reduceIte, Nat.cast_add]
  have h₁ : min n (n - t - 0) = n - t - 0 := min_eq_right (by omega)
  have h₂ : min n (n - t - 1) = n - t - 1 := min_eq_right (by omega)
  have h₃ : max (-n) (a + b - t - 0) = a + b - t - 0 := max_eq_right (by omega)
  have h₄ : max (-n) (a + b - t - 1) = a + b - t - 1 := max_eq_right (by omega)
  rw [h₁, h₂, h₃, h₄, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  ring

lemma aux_Y1_interior {n a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < n) :
    ∀ i : Fin 3, (interior (yBounds n a b i).toRegion).Nonempty := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have hab' : (a : ℝ) + b < n := by exact_mod_cast hab
  intro i
  fin_cases i
  · rw [gridBounds_interior]
    refine ⟨(((a : ℝ) + n) / 2, ((b : ℝ) - n) / 2), ?_⟩
    simp only [Set.mem_ofPred_eq]
    norm_num [yBounds, hexBounds]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rw [gridBounds_interior]
    refine ⟨((a : ℝ) / 2, ((b : ℝ) + n) / 2), ?_⟩
    simp only [Set.mem_ofPred_eq]
    norm_num [yBounds, hexBounds]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rw [gridBounds_interior]
    refine ⟨(((a : ℝ) - n) / 2, (b : ℝ) / 2), ?_⟩
    simp only [Set.mem_ofPred_eq]
    norm_num [yBounds, hexBounds]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma aux_Y1_areas_of_counts {n a b : ℤ} {P : Fin 3 → Piece}
    (h : IsPartition n P) (hy : YForm n P a b)
    (hc : ∀ i : Fin 2, (area (cellsInBounds (yBounds n a b i.castSucc)) : ℤ) =
      yArea n a b i.castSucc) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, (area (P (σ i)) : ℤ) = yArea n a b i := by
  obtain ⟨ha, hb, hab, g, σ, hg⟩ := hy
  have hn : 0 < n := by omega
  have heq : ∀ i, area (P (σ i)) = area (cellsInBounds (yBounds n a b i)) := by
    intro i
    apply area_of_frame_image
    rw [cellsInBounds_region (aux_Y1_interior ha hb hab i)]
    exact hg i
  have h0 := hc 0
  have h1 := hc 1
  have e0 := heq 0
  have e1 := heq 1
  have hs : (area (P (σ 0)) : ℤ) + area (P (σ 1)) + area (P (σ 2)) = 6 * n ^ 2 := by
    have hp := total_area hn h
    have eqsum := Equiv.sum_comp σ (fun i => (area (P i) : ℤ))
    norm_num [Fin.sum_univ_succ] at eqsum
    omega
  refine ⟨σ, ?_⟩
  intro i
  fin_cases i
  · exact (congrArg (fun k : ℕ => (k : ℤ)) e0).trans h0
  · exact (congrArg (fun k : ℕ => (k : ℤ)) e1).trans h1
  · have ee0 : (area (P (σ 0)) : ℤ) = yArea n a b 0 :=
      (congrArg (fun k : ℕ => (k : ℤ)) e0).trans h0
    have ee1 : (area (P (σ 1)) : ℤ) = yArea n a b 1 :=
      (congrArg (fun k : ℕ => (k : ℤ)) e1).trans h1
    norm_num [yArea] at ee0 ee1 ⊢
    nlinarith

theorem y_first_two_counts {n a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < n) :
    ∀ i : Fin 2, (area (cellsInBounds (yBounds n a b i.castSucc)) : ℤ) =
      yArea n a b i.castSucc := by
  have hn : 0 < n := by omega
  intro i
  fin_cases i
  · have hf := congrArg (fun z : ℕ => (z : ℤ)) (area_by_rows (yBounds n a b 0))
    simp only [Nat.cast_sum, yBounds, hexBounds, Matrix.cons_val_zero] at hf
    have hd : Disjoint (Finset.Ico (-n) 0) (Finset.Ico 0 b) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      simp only [Finset.mem_Ico] at hx hy
      omega
    have hu : Finset.Ico (-n) 0 ∪ Finset.Ico 0 b = Finset.Ico (-n) b :=
      Finset.Ico_union_Ico_eq_Ico (by omega) hb
    rw [← hu, Finset.sum_union hd] at hf
    have hneg : (∑ t ∈ Finset.Ico (-n) 0,
        ((rowCount (yBounds n a b 0) t true + rowCount (yBounds n a b 0) t false : ℕ) : ℤ)) =
        ∑ t ∈ Finset.Ico (-n) 0, (2 * (n-a) + 0*t) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [aux_Y1_row_first_neg ha hb hab (Finset.mem_Ico.mp ht)]
      ring
    have hpos : (∑ t ∈ Finset.Ico 0 b,
        ((rowCount (yBounds n a b 0) t true + rowCount (yBounds n a b 0) t false : ℕ) : ℤ)) =
        ∑ t ∈ Finset.Ico 0 b, (2*(n-a)-1 + (-2)*t) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [aux_Y1_row_first_pos ha hb hab (Finset.mem_Ico.mp ht)]
      ring
    simp only [yBounds, hexBounds, Matrix.cons_val_zero] at hneg hpos
    rw [hneg, hpos] at hf
    have hneg' := aux_Y1_sum_interval (-n) 0 (2*(n-a)) 0 (by omega)
    have hpos' := aux_Y1_sum_interval 0 b (2*(n-a)-1) (-2) hb
    norm_num [yArea, yBounds, hexBounds] at ⊢
    nlinarith [hf, hneg', hpos']
  · have hf := congrArg (fun z : ℕ => (z : ℤ)) (area_by_rows (yBounds n a b 1))
    simp only [Nat.cast_sum, yBounds, hexBounds, Matrix.cons_val_one, Matrix.cons_val_zero] at hf
    have he : (∑ t ∈ Finset.Ico b n,
        ((rowCount (yBounds n a b 1) t true + rowCount (yBounds n a b 1) t false : ℕ) : ℤ)) =
        ∑ t ∈ Finset.Ico b n, (2*(n-a-b) + 0*t) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [aux_Y1_row_second ha hb hab (Finset.mem_Ico.mp ht)]
      ring
    simp only [yBounds, hexBounds, Matrix.cons_val_one, Matrix.cons_val_zero] at he
    rw [he] at hf
    have hs := aux_Y1_sum_interval b n (2*(n-a-b)) 0 (by omega)
    norm_num [yArea, yBounds, hexBounds] at ⊢
    nlinarith [hf, hs]

theorem y_areas {n a b : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P) (hy : YForm n P a b) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, (area (P (σ i)) : ℤ) = yArea n a b i := by
  exact aux_Y1_areas_of_counts h hy (y_first_two_counts hy.1 hy.2.1 hy.2.2.1)

end HexD3
