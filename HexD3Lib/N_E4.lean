module

public import HexD3Lib.SideEnumeration

@[expose] public section

namespace HexD3

lemma aux_E4_interior (B : GridBounds) (p : Point)
    (h : (B.aLo : ℝ) < p.1 ∧ p.1 < B.aHi ∧
      (B.bLo : ℝ) < p.2 ∧ p.2 < B.bHi ∧
      (B.sumLo : ℝ) < p.1 + p.2 ∧ p.1 + p.2 < B.sumHi) :
    p ∈ interior B.toRegion := by
  let U : Set Point := {q | (B.aLo : ℝ) < q.1 ∧ q.1 < B.aHi ∧
      (B.bLo : ℝ) < q.2 ∧ q.2 < B.bHi ∧
      (B.sumLo : ℝ) < q.1 + q.2 ∧ q.1 + q.2 < B.sumHi}
  have ho : IsOpen U := by
    dsimp [U]
    simp only [Set.ofPred_and]
    apply IsOpen.inter
    · exact isOpen_lt continuous_const continuous_fst
    apply IsOpen.inter
    · exact isOpen_lt continuous_fst continuous_const
    apply IsOpen.inter
    · exact isOpen_lt continuous_const continuous_snd
    apply IsOpen.inter
    · exact isOpen_lt continuous_snd continuous_const
    apply IsOpen.inter
    · exact isOpen_lt continuous_const (continuous_fst.add continuous_snd)
    · exact isOpen_lt (continuous_fst.add continuous_snd) continuous_const
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (ho.mem_nhds h)
  intro q hq
  exact ⟨hq.1.le, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.1.le,
    hq.2.2.2.2.1.le, hq.2.2.2.2.2.le⟩

lemma aux_E4_interiors {n s t : ℤ} (hs : 0 < s) (hsn : s < n)
    (ht : 0 ≤ t) (htm : t < n - s) :
    (interior (tBounds n s t 1).toRegion).Nonempty ∧
    (interior (tBounds n s t 2).toRegion).Nonempty := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hsn' : (s : ℝ) < n := by exact_mod_cast hsn
  have ht' : (0 : ℝ) ≤ t := by exact_mod_cast ht
  have htm' : (t : ℝ) < n - s := by exact_mod_cast htm
  constructor
  · refine ⟨(0, -(n : ℝ) / 2), aux_E4_interior _ _ ?_⟩
    simp only [tBounds, hexBounds, Int.cast_neg, Int.cast_zero,
      Matrix.cons_val_one, Matrix.cons_val_zero, Prod.fst, Prod.snd]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · refine ⟨(0, ((n : ℝ) + t) / 2), aux_E4_interior _ _ ?_⟩
    simp only [tBounds, hexBounds, Int.cast_neg, Matrix.cons_val, Fin.isValue,
      Prod.fst, Prod.snd]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem t_side_lengths {n s t : ℤ} (hs : 0 < s) (hsn : s < n)
    (ht : 0 ≤ t) (htm : t < n - s) :
    HasSideLengths (tBounds n s t 1).toRegion
      (lengthsOf (if t = 0 then [n+s, n, s, n] else [n+s, t, n, s, n+t])) ∧
    HasSideLengths (tBounds n s t 2).toRegion
      (lengthsOf [n-s-t, s, n, n-t, n+s]) := by
  obtain ⟨hlo,hhi⟩ := aux_E4_interiors hs hsn ht htm
  constructor
  · convert grid_side_lengths _ hlo using 1
    by_cases hzero : t = 0 <;>
      simp (disch := omega) [List.filter_cons, hzero, gridSideLengths, gridSideIndices, gridSideWidth, gridSideOffset,
        gridAxisLo, gridAxisHi, gridSectionLo, gridSectionHi, tBounds, hexBounds,
                show t - -n = n+t by omega, show s - -n = n+s by omega] <;>
      simp [hs, hsn, hzero, show 0 < n by omega, show 0 < n+s by omega,
        show 0 < n+t by omega, show ¬ n-t < s by omega,
        show 0 < t ↔ t ≠ 0 by omega] <;>
      (try split_ifs) <;> (try omega) <;>
      simp only [lengthsOf_eq_map, List.map_cons, List.map_nil, ← Multiset.cons_coe,
        Multiset.coe_nil, ← Multiset.singleton_add] <;> ac_rfl
  · convert grid_side_lengths _ hhi using 1
    simp (disch := omega) [List.filter_cons, gridSideLengths, gridSideIndices, gridSideWidth, gridSideOffset,
      gridAxisLo, gridAxisHi, gridSectionLo, gridSectionHi, tBounds, hexBounds,
            show s - -n = n+s by omega]
    simp [htm, hs, show 0 < n by omega, show 0 < n+s by omega, show t < n by omega,
      show ¬ 0 < n + (-n-t) by omega]
    (try split_ifs) <;> try omega
    simp only [lengthsOf_eq_map, List.map_cons, List.map_nil, ← Multiset.cons_coe,
      Multiset.coe_nil, ← Multiset.singleton_add]
    ac_rfl

end HexD3
