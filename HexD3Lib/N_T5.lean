module

public import HexD3Lib.Defs
public import HexD3Lib.N_T1
public import HexD3Lib.N_T3
public import HexD3Lib.N_G2
public import HexD3Lib.N_E1
public import HexD3Lib.N_E3
public import HexD3Lib.N_E4

@[expose] public section

namespace HexD3

lemma aux_T5_interiors {n s t : ℤ} (hs : 0 < s) (hsn : s < n)
    (ht : 0 ≤ t) (htm : t < n - s) :
    ∀ i : Fin 3, (interior (tBounds n s t i).toRegion).Nonempty := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hsn' : (s : ℝ) < n := by exact_mod_cast hsn
  have ht' : (0 : ℝ) ≤ t := by exact_mod_cast ht
  have htm' : (t : ℝ) < n - s := by exact_mod_cast htm
  intro i
  fin_cases i
  · rw [gridBounds_interior]
    refine ⟨(((s : ℝ) + n) / 2, 0), ?_⟩
    norm_num [tBounds, capBounds, hexBounds]
    repeat' apply And.intro
    all_goals linarith
  · rw [gridBounds_interior]
    refine ⟨(0, ((t : ℝ) - n) / 2), ?_⟩
    norm_num [tBounds, capBounds, hexBounds]
    repeat' apply And.intro
    all_goals linarith
  · rw [gridBounds_interior]
    refine ⟨(0, ((t : ℝ) + n) / 2), ?_⟩
    norm_num [tBounds, capBounds, hexBounds]
    repeat' apply And.intro
    all_goals linarith

theorem t_best_admissible {n x : ℤ} (hx : n < x) (hxn : x < 2 * n) :
    Admissible n (boundsPartition (tBounds n (2 * n - x) (tBest n x))) := by
  let s := 2 * n - x
  let t := tBest n x
  have hs : 0 < s := by dsimp [s]; omega
  have hsn : s < n := by dsimp [s]; omega
  have ht : 0 ≤ t := (best_tGap hx hxn).1
  have htm : t < n - s := by dsimp [s, t]; have := (best_tGap hx hxn).2.1; omega
  have hn : 0 < n := by omega
  have hp := (t_partition hx hxn (t := t) (by omega) (by dsimp [s] at htm; omega)).1
  have hr (i : Fin 3) : region (boundsPartition (tBounds n s t) i) = (tBounds n s t i).toRegion :=
    cellsInBounds_region (aux_T5_interiors hs hsn ht htm i)
  have h0 := cap_side_lengths hs hsn
  have h12 := t_side_lengths hs hsn ht htm
  have h0' : HasSideLengths (region (boundsPartition (tBounds n s t) 0))
      (lengthsOf [2*n-s, n-s, n, n-s]) := by rw [hr]; exact h0
  have h1' : HasSideLengths (region (boundsPartition (tBounds n s t) 1))
      (lengthsOf (if t = 0 then [n+s, n, s, n] else [n+s, t, n, s, n+t])) := by rw [hr]; exact h12.1
  have h2' : HasSideLengths (region (boundsPartition (tBounds n s t) 2))
      (lengthsOf [n-s-t, s, n, n-t, n+s]) := by rw [hr]; exact h12.2
  have h02 : ¬ Congruent (boundsPartition (tBounds n s t) 0) (boundsPartition (tBounds n s t) 2) := by
    intro h
    have he := congrArg Multiset.card (side_lengths_congruent h h0' h2')
    simp [lengthsOf] at he
  have h01 : ¬ Congruent (boundsPartition (tBounds n s t) 0) (boundsPartition (tBounds n s t) 1) := by
    intro h
    have he := side_lengths_congruent h h0' h1'
    by_cases hz : t = 0
    · rw [if_pos hz] at he
      have hc := congrArg (Multiset.count (n : ℝ)) he
      have hns : (n : ℝ) ≠ (s : ℝ) := by exact_mod_cast (ne_of_gt hsn)
      have hnm : (n : ℝ) ≠ ((n-s : ℤ) : ℝ) := by exact_mod_cast (show n ≠ n-s by omega)
      have hnx : (n : ℝ) ≠ ((2*n-s : ℤ) : ℝ) := by exact_mod_cast (show n ≠ 2*n-s by omega)
      have hnp : (n : ℝ) ≠ ((n+s : ℤ) : ℝ) := by exact_mod_cast (show n ≠ n+s by omega)
      push_cast at hns hnm hnx hnp
      simp [lengthsOf, List.count_cons, hns, hnm, hnx, hnp, Ne.symm hns, Ne.symm hnm, Ne.symm hnx, Ne.symm hnp] at hc
    · rw [if_neg hz] at he
      have hc := congrArg Multiset.card he
      simp [lengthsOf] at hc
  have h12' : ¬ Congruent (boundsPartition (tBounds n s t) 1) (boundsPartition (tBounds n s t) 2) := by
    intro h
    have he := side_lengths_congruent h h1' h2'
    by_cases hz : t = 0
    · rw [if_pos hz] at he
      have hc := congrArg Multiset.card he
      simp [lengthsOf] at hc
    · rw [if_neg hz] at he
      have hc := congrArg (Multiset.count ((n+t : ℤ) : ℝ)) he
      have hpos : 0 < t := by omega
      have hntn : (n+t : ℤ) ≠ n := by omega
      have hnts : (n+t : ℤ) ≠ s := by omega
      have hntt : (n+t : ℤ) ≠ t := by omega
      have hntm : (n+t : ℤ) ≠ n-s-t := by omega
      have hntsub : (n+t : ℤ) ≠ n-t := by omega
      have hntn' : ((n+t : ℤ) : ℝ) ≠ (n : ℝ) := by exact_mod_cast hntn
      have hnts' : ((n+t : ℤ) : ℝ) ≠ (s : ℝ) := by exact_mod_cast hnts
      have hntt' : ((n+t : ℤ) : ℝ) ≠ (t : ℝ) := by exact_mod_cast hntt
      have hntm' : ((n+t : ℤ) : ℝ) ≠ ((n-s-t : ℤ) : ℝ) := by exact_mod_cast hntm
      have hntsub' : ((n+t : ℤ) : ℝ) ≠ ((n-t : ℤ) : ℝ) := by exact_mod_cast hntsub
      push_cast at hntn' hnts' hntt' hntm' hntsub'
      simp [lengthsOf, List.count_cons, hntn', hnts', hntt', hntm', hntsub',
        Ne.symm hntn', Ne.symm hnts', Ne.symm hntt', Ne.symm hntm', Ne.symm hntsub'] at hc

  constructor
  · exact hp
  · change Pairwise (fun i j => ¬ Congruent (boundsPartition (tBounds n s t) i)
        (boundsPartition (tBounds n s t) j))
    have hsym {S T : Piece} : Congruent S T → Congruent T S := by
      rintro ⟨f, hf⟩
      refine ⟨f.symm, ?_⟩
      rw [← hf, Set.image_image]
      simp
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h01
    · exact h02
    · exact fun h => h01 (hsym h)
    · exact (hij rfl).elim
    · exact h12'
    · exact fun h => h02 (hsym h)
    · exact fun h => h12' (hsym h)
    · exact (hij rfl).elim

end HexD3
