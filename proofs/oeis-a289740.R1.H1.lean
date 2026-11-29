import OMAReductions.R_oeis_a289740_R1

open OMA.S_oeis_a289740

private def sixthValues : List (ZMod 31) := [0, 1, 2, 4, 8, 16]

private theorem sixth_mem : ∀ a : ZMod 31, a ^ 6 ∈ sixthValues := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem no_sum_fifteen :
    ∀ a ∈ sixthValues, ∀ b ∈ sixthValues, ∀ c ∈ sixthValues, a + b + c ≠ 15 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a289740_R1.H1 := by
  change Nat.Prime 31 ∧ HasMissingResidue 31
  refine ⟨by decide, 15, ?_⟩
  rintro ⟨a, b, c, h⟩
  exact no_sum_fifteen _ (sixth_mem a) _ (sixth_mem b) _ (sixth_mem c) h
