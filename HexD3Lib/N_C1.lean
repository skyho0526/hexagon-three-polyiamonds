module

public import HexD3Lib.Defs
public import HexD3Lib.N_G2

@[expose] public section

namespace HexD3

def aux_C1_rows (B : GridBounds) : Finset (Σ _ : ℤ, Σ _ : Bool, ℤ) :=
  (Finset.Ico B.bLo B.bHi).sigma fun b =>
    Finset.univ.sigma fun d : Bool =>
      Finset.Ico (max B.aLo (B.sumLo - b - (if d then 0 else 1)))
        (min B.aHi (B.sumHi - b - (if d then 0 else 1)))

lemma aux_C1_mem (B : GridBounds) (c : Cell) :
    c ∈ cellsInBounds B ↔ (⟨c.b, c.lower, c.a⟩ : Σ _ : ℤ, Σ _ : Bool, ℤ) ∈ aux_C1_rows B := by
  simp only [cellsInBounds, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, and_true, Prod.exists, exists_and_left,
    integerInterval_eq_Ico, Finset.mem_Ico, baseOfSum,
    aux_C1_rows, Finset.mem_sigma, max_le_iff, lt_min_iff]
  cases c with
  | mk a b d =>
    simp only [Cell.mk.injEq, exists_and_left]
    simp only [true_and]
    constructor
    · rintro ⟨⟨a₁, b₁, h, rfl, rfl, _⟩, h₁, h₂⟩
      omega
    · intro h
      refine ⟨⟨a, b, ?_, rfl, rfl, ⟨d, rfl⟩⟩, ?_, ?_⟩ <;> omega

lemma aux_C1_card (B : GridBounds) :
    (aux_C1_rows B).card =
      ∑ b ∈ Finset.Ico B.bLo B.bHi, (rowCount B b true + rowCount B b false) := by
  simp [aux_C1_rows, Finset.card_sigma, Int.card_Ico, rowCount]

theorem area_by_rows (B : GridBounds) :
    area (cellsInBounds B) =
      ∑ b ∈ Finset.Ico B.bLo B.bHi, (rowCount B b true + rowCount B b false) := by
  rw [← aux_C1_card]
  unfold area
  apply Finset.card_bij (fun c _ => ⟨c.b, c.lower, c.a⟩)
  · intro c hc
    exact (aux_C1_mem B c).mp hc
  · intro c _ d _ h
    cases c; cases d
    simp_all
  · intro ⟨b, d, a⟩ h
    exact ⟨⟨a, b, d⟩, (aux_C1_mem B _).mpr h, rfl⟩

end HexD3
