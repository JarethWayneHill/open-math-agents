import OMAReductions.R_oeis_a349661_R1

/- Entry i gives a witness for i+1. Each entry stores x, y, z, w in 2, 4, 5, 2 bits. -/
private def witnessBlocks : Array ℕ := #[
  0x4c02430292148880051428814048281340980c844403141880c04400114088040,
  0x44c05542a80584c8073439814a88803541a81c840a87143881c04c405342980d0,
  0x50aa8504a225054403741b805a540093449815888924644922485068914488240,
  0x9802c245a22d058287743b82525450b345980e054809544a82c8d000b145882c0,
  0x5c02c505b22d89880d346982d249289744b834854c0d146883404d001940c82ca,
  0x4d4055c7923c85c80f147883c09890d546a8b8c40b87943c82605c4053c6a2350,
  0x6068f547a835a5cc0d746b83ca602893c7a23d0d1003b41d82e058e8f34798358,
  0x8982c2c2e217060a9134898aa95540b3c89244845811148884409900b945c8268,
  0x64830707c23e089903d41e817241a91548a81f06440d946c844a6400f747b8450,
  0x64c20e49a24d055811748b83e2e091334998c949d2879c9924c864513149884c0]

private def witness (i : ℕ) : ℕ :=
  (witnessBlocks[i / 20]! >>> (13 * (i % 20))) % 8192

private def witnessX (code : ℕ) : ℕ := code % 4
private def witnessY (code : ℕ) : ℕ := code / 4 % 16
private def witnessZ (code : ℕ) : ℕ := code / 64 % 32
private def witnessW (code : ℕ) : ℕ := code / 2048

private def represented (code : ℕ) : ℕ :=
  2 * witnessX code ^ 4 + 2 * witnessY code ^ 2 + witnessZ code ^ 2 + 4 ^ witnessW code

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem witness_table : ∀ b : Fin 10, ∀ j : Fin 20,
    let i := 20 * b.val + j.val
    represented (witness i) = 2 * (i + 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a349661_R1.H1 := by
  intro n hbound hpos
  let i := n - 1
  let b : Fin 10 := ⟨i / 20, by dsimp [i]; omega⟩
  let j : Fin 20 := ⟨i % 20, Nat.mod_lt _ (by decide)⟩
  have hi : 20 * b.val + j.val = i := by
    dsimp [b, j]
    omega
  have hn : i + 1 = n := by
    dsimp [i]
    omega
  have hw := witness_table b j
  dsimp only at hw
  rw [hi, hn] at hw
  let code := witness i
  exact ⟨witnessX code, witnessY code, witnessZ code, witnessW code, hw⟩
