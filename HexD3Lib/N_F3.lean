module

public import HexD3Lib.Defs
public import HexD3Lib.N_F1
public import HexD3Lib.N_G2
public import HexD3Lib.N_E1
public import HexD3Lib.N_E3

@[expose] public section

namespace HexD3

lemma aux_F3_interior (n s u : ℤ) (hs : 0 < s) (hsn : s < n)
    (hu : 0 < u) (hun : u < n) :
    ∀ i : Fin 3, (interior (parallelBounds n s u i).toRegion).Nonempty := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hsn' : (s : ℝ) < n := by exact_mod_cast hsn
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hun' : (u : ℝ) < n := by exact_mod_cast hun
  intro i
  fin_cases i
  · rw [gridBounds_interior]
    refine ⟨((s + n : ℝ) / 2, -(s + n : ℝ) / 4), ?_⟩
    simp [parallelBounds, capBounds, hexBounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rw [gridBounds_interior]
    refine ⟨(-(u + n : ℝ) / 2, (u + n : ℝ) / 4), ?_⟩
    simp [parallelBounds, capBounds, hexBounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rw [gridBounds_interior]
    refine ⟨(0, 0), ?_⟩
    simp [parallelBounds, capBounds, hexBounds]
    exact ⟨hu, hs, by omega⟩

lemma aux_F3_four_ne_six (a b c d e f g h i j : ℤ) :
    lengthsOf [a,b,c,d] ≠ lengthsOf [e,f,g,h,i,j] := by
  intro he
  have hc := congrArg Multiset.card he
  simp [lengthsOf] at hc

lemma aux_F3_caps_ne (n s u : ℤ) (hs : 0 < s) (hsn : s < n)
    (hu : 0 < u) (hun : u < n) (hne : s ≠ u) :
    lengthsOf [2*n-s,n-s,n,n-s] ≠ lengthsOf [2*n-u,n-u,n,n-u] := by
  intro he
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hsn' : (s : ℝ) < n := by exact_mod_cast hsn
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hun' : (u : ℝ) < n := by exact_mod_cast hun
  have hne' : (s : ℝ) ≠ u := by exact_mod_cast hne
  have hmem : (↑(2*n-s) : ℝ) ∈ lengthsOf [2*n-u,n-u,n,n-u] := by
    rw [← he]
    simp [lengthsOf]
  have hmem' : (↑(2*n-u) : ℝ) ∈ lengthsOf [2*n-s,n-s,n,n-s] := by
    rw [he]
    simp [lengthsOf]
  simp [lengthsOf] at hmem hmem'
  rcases hmem with h | h | h | h <;> rcases hmem' with h' | h' | h' | h' <;> (first | omega | linarith)

-- F3
theorem parallel_admissible {n x y : ℤ} (hx : n < x) (hxn : x < 2 * n)
    (hy : n < y) (hyn : y < 2 * n) (hne : x ≠ y) :
    Admissible n (boundsPartition (parallelBounds n (2 * n - x) (2 * n - y))) := by
  let s := 2*n-x
  let u := 2*n-y
  have hs : 0 < s := by dsimp [s]; omega
  have hsn : s < n := by dsimp [s]; omega
  have hu : 0 < u := by dsimp [u]; omega
  have hun : u < n := by dsimp [u]; omega
  have hsu : s ≠ u := by dsimp [s,u]; omega
  let P := boundsPartition (parallelBounds n s u)
  have hp : IsPartition n P := (parallel_partition hx hxn hy hyn).1
  have hr (i : Fin 3) : region (P i) = (parallelBounds n s u i).toRegion :=
    cellsInBounds_region (aux_F3_interior n s u hs hsn hu hun i)
  have h0 : HasSideLengths (region (P 0)) (lengthsOf [2*n-s,n-s,n,n-s]) := by
    rw [hr]; exact cap_side_lengths hs hsn
  have h1 : HasSideLengths (region (P 1)) (lengthsOf [2*n-u,n-u,n,n-u]) := by
    rw [hr]; exact (parallel_side_lengths hs hsn hu hun).1
  have h2 : HasSideLengths (region (P 2)) (lengthsOf [2*n-s,s,u,2*n-u,u,s]) := by
    rw [hr]; exact (parallel_side_lengths hs hsn hu hun).2
  change Admissible n P
  refine ⟨hp, ?_⟩
  intro i j hij hc
  fin_cases i <;> fin_cases j
  all_goals try contradiction
  · exact aux_F3_caps_ne n s u hs hsn hu hun hsu (side_lengths_congruent hc h0 h1)
  · exact aux_F3_four_ne_six _ _ _ _ _ _ _ _ _ _ (side_lengths_congruent hc h0 h2)
  · exact aux_F3_caps_ne n s u hs hsn hu hun hsu (side_lengths_congruent hc h1 h0).symm
  · exact aux_F3_four_ne_six _ _ _ _ _ _ _ _ _ _ (side_lengths_congruent hc h1 h2)
  · exact aux_F3_four_ne_six _ _ _ _ _ _ _ _ _ _ (side_lengths_congruent hc h2 h0).symm
  · exact aux_F3_four_ne_six _ _ _ _ _ _ _ _ _ _ (side_lengths_congruent hc h2 h1).symm

end HexD3
