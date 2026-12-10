module

public import HexD3Lib.Defs
public import HexD3Lib.N_M3
public import HexD3Lib.N_M4

@[expose] public section

namespace HexD3

-- M5
theorem target_lower {n : ℤ} (hn : 2 ≤ n) (P : Fin 3 → Piece) (h : Admissible n P) :
    targetValue n ≤ (defect P : ℚ) := by
  by_cases hn4 : 4 ≤ n
  · exact target_lower_large hn4 h
  · exact target_lower_small hn (lt_of_not_ge hn4) h

end HexD3
