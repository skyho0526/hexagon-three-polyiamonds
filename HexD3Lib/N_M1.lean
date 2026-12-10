module

public import HexD3Lib.Defs

@[expose] public section

namespace HexD3

theorem minimum_eq_of_witness {n : ℤ} {q : ℚ}
    (hw : ∃ P : Fin 3 → Piece, Admissible n P ∧ (defect P : ℚ) = q)
    (hl : ∀ P : Fin 3 → Piece, Admissible n P → q ≤ (defect P : ℚ)) :
    D3 n = (↑q : WithTop ℚ) := by
  obtain ⟨P, hP, hq⟩ := hw
  have hmin : sInf {d : WithTop ℕ | ∃ P : Fin 3 → Piece, Admissible n P ∧ d = ↑(defect P)} = ↑(defect P) := by
    apply le_antisymm
    · exact sInf_le ⟨P, hP, rfl⟩
    · apply le_sInf
      rintro d ⟨Q, hQ, rfl⟩
      have h : (defect P : ℚ) ≤ (defect Q : ℚ) := hq ▸ hl Q hQ
      have hnat : defect P ≤ defect Q := by exact_mod_cast h
      exact_mod_cast hnat
  unfold D3
  rw [hmin]
  change (↑(defect P : ℚ) : WithTop ℚ) = ↑q
  rw [hq]

end HexD3
