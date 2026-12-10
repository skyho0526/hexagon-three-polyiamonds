module

public import HexD3Lib.Defs
public import HexD3Lib.N_G1
public import HexD3Lib.N_G2

@[expose] public section

namespace HexD3

lemma aux_G3_center_mem {S : Piece} {c : Cell} :
    cellCenter c ∈ region S ↔ c ∈ S := by
  constructor
  · intro h
    simp only [region, Set.mem_iUnion] at h
    obtain ⟨d, hd, hcd⟩ := h
    have := (cell_self_and_unique c).2 d hcd
    simpa [this] using hd
  · intro h
    exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨h, interior_subset (cell_self_and_unique c).1⟩⟩

lemma aux_G3_cell_subset {S : Piece} {c : Cell} (hc : c ∈ S) :
    cellRegion c ⊆ region S := by
  intro x hx
  exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hc, hx⟩⟩

theorem region_injective : Function.Injective region := by
  intro S T h
  ext c
  rw [← aux_G3_center_mem, h, aux_G3_center_mem]

theorem polyiamond_closed_solid {S : Piece} (h : IsPolyiamond S) :
    IsClosed (region S) ∧ (interior (region S)).Nonempty ∧
    closure (interior (region S)) = region S := by
  have hc : IsClosed (region S) := by
    unfold region
    exact isClosed_biUnion_finset (fun c _ => (cell_closed_convex c).1)
  obtain ⟨c, hcS⟩ := h.1
  have hi : (interior (region S)).Nonempty :=
    ⟨cellCenter c, interior_mono (aux_G3_cell_subset hcS) (cell_self_and_unique c).1⟩
  exact ⟨hc, hi, (h.2.closure_interior_eq_closure_of_nonempty_interior hi).trans hc.closure_eq⟩

theorem partition_cells {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P) :
    Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      Finset.univ.biUnion P = cellsInBounds (hexBounds n) := by
  have hsubset (i : Fin 3) : region (P i) ⊆ hex n := by
    rw [← h.2.1]
    exact Set.subset_iUnion (fun i => region (P i)) i
  have hhex : (hexBounds n).toRegion = hex n := by
    ext p
    simp only [GridBounds.toRegion, hexBounds, hex, Set.mem_ofPred_eq, Int.cast_neg, abs_le]
    tauto
  have hinterior : (interior (hexBounds n).toRegion).Nonempty := by
    obtain ⟨x, hx⟩ := (polyiamond_closed_solid (h.1 0)).2.1
    exact ⟨x, interior_mono (by simpa [hhex] using hsubset 0) hx⟩
  constructor
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro c hci hcj
    have hi := interior_mono (aux_G3_cell_subset hci) (cell_self_and_unique c).1
    have hj := interior_mono (aux_G3_cell_subset hcj) (cell_self_and_unique c).1
    exact Set.disjoint_left.mp (h.2.2 hij) hi hj
  · apply region_injective
    rw [cellsInBounds_region hinterior, hhex, ← h.2.1]
    ext x
    simp only [region, Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, ⟨i, hi⟩, hx⟩
      exact ⟨i, c, hi, hx⟩
    · rintro ⟨i, c, hi, hx⟩
      exact ⟨c, ⟨i, hi⟩, hx⟩

end HexD3
