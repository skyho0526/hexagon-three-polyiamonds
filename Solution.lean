module

public import HexD3Lib

@[expose] public section

namespace HexD3

theorem hex_three_piece_min_defect (n : ℤ) (hn : 2 ≤ n) :
    D3 n = ↑(if 4 ≤ n then
      min (min (typeII n (xMinus n)) (typeII n (xPlus n)))
        (typeI n (xMinus n) (xPlus n))
      else typeII n (xMinus n)) := by
  apply aux_op_R1 <;> assumption

end HexD3
