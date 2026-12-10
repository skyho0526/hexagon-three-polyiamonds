module

public import HexD3Lib.Defs
public import HexD3Lib.N_G6
public import HexD3Lib.N_G8
public import HexD3Lib.N_G9
public import HexD3Lib.N_G10
public import HexD3Lib.N_G11

@[expose] public section

namespace HexD3

theorem partition_classification {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P) :
    (∃ s u, FullChords n P s u) ∨ (∃ s t, TForm n P s t) ∨ (∃ a b, YForm n P a b) := by
  classical
  by_cases hj : ∃ p, JunctionAt n P p
  · obtain ⟨p, hp⟩ := hj
    obtain ⟨v, rfl⟩ := interior_junction_vertex h hp
    obtain ⟨d, hr, hd⟩ := junction_rays h hp
    rcases hd with ho | ha
    · exact Or.inr (Or.inl (tform_of_opposite_rays h hp hr ho))
    · exact Or.inr (Or.inr (yform_of_alternate_rays h hp hr ha))
  · exact Or.inl (full_chords_no_junction h (fun p hp => hj ⟨p, hp⟩))

end HexD3
