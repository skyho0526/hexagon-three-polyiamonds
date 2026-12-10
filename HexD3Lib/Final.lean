module

public import HexD3Lib.N_G1
public import HexD3Lib.N_G2
public import HexD3Lib.N_G3
public import HexD3Lib.N_S1
public import HexD3Lib.N_S2
public import HexD3Lib.N_S3
public import HexD3Lib.N_G4
public import HexD3Lib.N_G5
public import HexD3Lib.N_G6
public import HexD3Lib.N_G7
public import HexD3Lib.N_G8
public import HexD3Lib.N_G9
public import HexD3Lib.N_G10
public import HexD3Lib.N_G11
public import HexD3Lib.N_G12
public import HexD3Lib.N_C1
public import HexD3Lib.N_C2
public import HexD3Lib.N_C3
public import HexD3Lib.N_C4
public import HexD3Lib.N_Y1
public import HexD3Lib.N_Y2
public import HexD3Lib.N_T1
public import HexD3Lib.N_T2
public import HexD3Lib.N_T3
public import HexD3Lib.N_T4
public import HexD3Lib.N_E1
public import HexD3Lib.N_E2
public import HexD3Lib.N_E3
public import HexD3Lib.N_E4
public import HexD3Lib.N_T5
public import HexD3Lib.N_F1
public import HexD3Lib.N_F2
public import HexD3Lib.N_F3
public import HexD3Lib.N_A1
public import HexD3Lib.N_A2
public import HexD3Lib.N_A3
public import HexD3Lib.N_M1
public import HexD3Lib.N_M2
public import HexD3Lib.N_M3
public import HexD3Lib.N_M4
public import HexD3Lib.N_M5

@[expose] public section

namespace HexD3

theorem aux_op_R1 (n : ℤ) (hn : 2 ≤ n) :
    D3 n = ↑(if 4 ≤ n then
      min (min (typeII n (xMinus n)) (typeII n (xPlus n)))
        (typeI n (xMinus n) (xPlus n))
      else typeII n (xMinus n)) := by
  change D3 n = (↑(targetValue n) : WithTop ℚ)
  exact minimum_eq_of_witness (target_witness hn) (target_lower hn)


end HexD3
