import OMAReductions.R_oeis_a307792_R1_H1_R1

private theorem triangle_period (n : ℕ) :
    (n * (n + 1) / 2) % 100 = ((n % 200) * (n % 200 + 1) / 2) % 100 := by
  have hr : n ≡ n % 200 [MOD 200] := (Nat.mod_modEq n 200).symm
  have hmul := hr.mul (hr.add_right 1)
  change (n * (n + 1)) % 200 = ((n % 200) * (n % 200 + 1)) % 200 at hmul
  rw [← Nat.mod_mul_right_div_self _ 2 100, ← Nat.mod_mul_right_div_self _ 2 100, hmul]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem tens_table :
    ∀ r ∈ ([17, 22, 26, 28, 37, 42, 57, 62, 71, 73, 77, 82, 96, 97, 98, 101,
      102, 103, 117, 122, 126, 128, 137, 142, 157, 162, 171, 173, 177, 182, 196,
      197, 198] : List ℕ), 5 ≤ r ∧ 5 ∣ (r * (r + 1) / 2) % 100 / 10 := by
  decide +kernel

private theorem five_not_dvd_smooth (u v w : ℕ) : ¬ 5 ∣ 2 ^ u * 3 ^ v * 7 ^ w := by
  intro h
  rcases Nat.prime_five.dvd_mul.mp h with h | h
  · rcases Nat.prime_five.dvd_mul.mp h with h | h
    · exact (by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow h)
    · exact (by decide : ¬ 5 ∣ 3) (Nat.prime_five.dvd_of_dvd_pow h)
  · exact (by decide : ¬ 5 ∣ 7) (Nat.prime_five.dvd_of_dvd_pow h)

theorem OMA.solution : OMA.R_oeis_a307792_R1_H1_R1.H2 := by
  intro u v w
  dsimp only
  intro hres hprod
  let n := 2 ^ u * 3 ^ v * 7 ^ w
  let t := n * (n + 1) / 2
  change (Nat.digits 10 t).prod = n at hprod
  obtain ⟨hsmall, hbad⟩ := tens_table (n % 200) hres
  have hn : 5 ≤ n := hsmall.trans (Nat.mod_le _ _)
  have hmul : 30 ≤ n * (n + 1) := Nat.mul_le_mul hn (show 6 ≤ n + 1 by omega)
  have htail : 0 < t / 10 := by
    dsimp [t]
    omega
  have ht : 0 < t := by omega
  have hmem : t / 10 % 10 ∈ Nat.digits 10 t := by
    rw [Nat.digits_def' (by decide) ht]
    apply List.mem_cons_of_mem
    rw [Nat.digits_def' (by decide) htail]
    simp
  have h5 : 5 ∣ t / 10 % 10 := by
    rw [← Nat.mod_mul_right_div_self t 10 10]
    rw [← triangle_period n] at hbad
    exact hbad
  have hn5 : 5 ∣ n := by
    rw [← hprod]
    exact h5.trans (List.dvd_prod hmem)
  exact False.elim (five_not_dvd_smooth u v w hn5)
