module

public import HexD3Lib.SideEnumeration

@[expose] public section

namespace HexD3

theorem cap_side_lengths {n s : ℤ} (hs : 0 < s) (hsn : s < n) :
    HasSideLengths (capBounds n s).toRegion (lengthsOf [2*n-s, n-s, n, n-s]) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hsn' : (s : ℝ) < n := by exact_mod_cast hsn
  have hint : (interior (capBounds n s).toRegion).Nonempty := by
    refine ⟨(((s : ℝ) + n) / 2, 0), ?_⟩
    rw [gridBounds_interior]
    simp only [Set.mem_ofPred_eq, capBounds, hexBounds, Prod.fst, Prod.snd, Int.cast_neg]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  convert grid_side_lengths _ hint using 1
  simp (disch := omega) [List.filter_cons, gridSideLengths, gridSideIndices, gridSideWidth, gridSideOffset,
    gridAxisLo, gridAxisHi, gridSectionLo, gridSectionHi, capBounds, hexBounds,
        show n - -n - s = 2 * n - s by omega, show n - s - -n = 2 * n - s by omega]
  simp [hs, hsn, show 0 < n by omega, show s < n*2 by omega, show ¬ s < 0 by omega]
  (try split_ifs) <;> try omega
  simp only [lengthsOf_eq_map, List.map_cons, List.map_nil, ← Multiset.cons_coe,
    Multiset.coe_nil, ← Multiset.singleton_add]
  ac_rfl

theorem parallel_side_lengths {n s u : ℤ} (hs : 0 < s) (hsn : s < n)
    (hu : 0 < u) (hun : u < n) :
    HasSideLengths (parallelBounds n s u 1).toRegion (lengthsOf [2*n-u, n-u, n, n-u]) ∧
    HasSideLengths (parallelBounds n s u 2).toRegion (lengthsOf [2*n-s, s, u, 2*n-u, u, s]) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hun' : (u : ℝ) < n := by exact_mod_cast hun
  have hleft : (interior (parallelBounds n s u 1).toRegion).Nonempty := by
    refine ⟨((-(u : ℝ) - n) / 2, 0), ?_⟩
    rw [gridBounds_interior]
    simp only [Set.mem_ofPred_eq, parallelBounds, hexBounds, Int.cast_neg, Matrix.cons_val,
      Fin.isValue, Prod.fst, Prod.snd]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hmid : (interior (parallelBounds n s u 2).toRegion).Nonempty := by
    refine ⟨(0, 0), ?_⟩
    rw [gridBounds_interior]
    simp [parallelBounds, hexBounds, hs', hu', hn]
  constructor
  · convert grid_side_lengths _ hleft using 1
    simp (disch := omega) [List.filter_cons, gridSideLengths, gridSideIndices, gridSideWidth, gridSideOffset,
      gridAxisLo, gridAxisHi, gridSectionLo, gridSectionHi, parallelBounds, hexBounds,
            show n - (u + -n) = 2*n-u by omega, show -u - -n = n-u by omega]
    simp [hs, hu, hsn, hun, show 0 < n by omega, show u < n+n by omega,
      show s < n*2 by omega, show ¬ u < 0 by omega,
      show n - (u + -n) = n*2-u by omega]
    have he : n - (u + -n) = n * 2 - u := by omega
    (try split_ifs) <;> try omega
    simp only [he, lengthsOf_eq_map, List.map_cons, List.map_nil, ← Multiset.cons_coe,
      Multiset.coe_nil, ← Multiset.singleton_add]
    rw [show n - (-n + u) = 2*n-u by omega]
    ac_rfl
  · convert grid_side_lengths _ hmid using 1
    simp (disch := omega) [List.filter_cons, gridSideLengths, gridSideIndices, gridSideWidth, gridSideOffset,
      gridAxisLo, gridAxisHi, gridSectionLo, gridSectionHi, parallelBounds, hexBounds,
            show n - (u + -n) = 2*n-u by omega, show n - s - -n = 2*n-s by omega]
    simp [hs, hu, hsn, hun, show 0 < n by omega, show u < n+n by omega,
      show s < n*2 by omega, show ¬ u < 0 by omega,
      show n - (u + -n) = n*2-u by omega]
    have he : n - (u + -n) = n * 2 - u := by omega
    (try split_ifs) <;> try omega
    simp only [he, lengthsOf_eq_map, List.map_cons, List.map_nil, ← Multiset.cons_coe,
      Multiset.coe_nil, ← Multiset.singleton_add]
    rw [show n - (-n + u) = 2*n-u by omega]
    ac_rfl

end HexD3
