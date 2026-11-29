import OMAReductions.R_oeis_a306861_R1

open OMA.S_oeis_a306861

theorem OMA.solution : OMA.R_oeis_a306861_R1.H2 := by
  intro d k hd
  let A := (10 : ℕ) ^ d / 8
  let B := (10 : ℕ) ^ k
  let R := repunit k
  have h8 : 8 ∣ (10 : ℕ) ^ d :=
    (by decide : 8 ∣ (10 : ℕ) ^ 3).trans (Nat.pow_dvd_pow 10 hd)
  have hA : 8 * A = (10 : ℕ) ^ d := Nat.mul_div_cancel' h8
  have hbase : 100 ≤ (10 : ℕ) ^ (d - 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 2 ≤ d - 1)
  have hexp : (10 : ℕ) ^ d = 10 * 10 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  have hlower : (10 : ℕ) ^ (d - 1) ≤ A - 1 := by omega
  have hupper : A - 1 < (10 : ℕ) ^ d := by omega
  have hlen : (Nat.digits 10 (A - 1)).length = d := by
    apply le_antisymm
    · exact (Nat.digits_length_le_iff (by decide) _).mpr hupper
    · have hlt : d - 1 < (Nat.digits 10 (A - 1)).length :=
        (Nat.lt_digits_length_iff (by decide) _).mpr hlower
      omega
  have hmod : B % 9 = 1 := by
    dsimp [B]
    rw [Nat.pow_mod]
    norm_num
  have hB : 9 * R + 1 = B := by
    change 9 * ((B - 1) / 9) + 1 = B
    have hdiv := Nat.mod_add_div B 9
    rw [hmod] at hdiv
    have hsub : B - 1 = 9 * (B / 9) := by omega
    rw [hsub, Nat.mul_div_cancel_left _ (by decide : 0 < 9)]
    omega
  have ha : 1 ≤ A := by omega
  have hb : 1 ≤ B := by omega
  have hab : 1 ≤ A * B := by simpa using Nat.mul_le_mul ha hb
  unfold wrap
  rw [hlen, pow_add]
  change R * ((10 : ℕ) ^ d * B) + (A - 1) * B + R = (8 * R + 1) * (A * B - 1)
  rw [← hA]
  apply Int.ofNat_inj.mp
  push_cast [Nat.cast_sub ha, Nat.cast_sub hab]
  have hBZ : (B : ℤ) = 9 * (R : ℤ) + 1 := by exact_mod_cast hB.symm
  rw [hBZ]
  ring
