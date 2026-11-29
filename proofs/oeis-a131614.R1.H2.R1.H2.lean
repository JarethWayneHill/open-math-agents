import OMAReductions.R_oeis_a131614_R1_H2_R1
import Mathlib

private theorem eight_mem_digits {n i : ℕ} (h : n / 10 ^ i % 10 = 8) :
    8 ∈ Nat.digits 10 n := by
  induction i generalizing n with
  | zero =>
    have hn : 0 < n := by
      by_contra! hn
      simp [Nat.eq_zero_of_le_zero hn] at h
    rw [Nat.digits_of_two_le_of_pos (by decide) hn]
    exact List.mem_cons.mpr (Or.inl (by simpa using h.symm))
  | succ i ih =>
    have hn : 0 < n := by
      by_contra! hn
      simp [Nat.eq_zero_of_le_zero hn] at h
    rw [Nat.digits_of_two_le_of_pos (by decide) hn]
    apply List.mem_cons_of_mem
    apply ih
    rwa [Nat.div_div_eq_div_mul, ← pow_succ']

private theorem last_four_period (k : ℕ) :
    3 ^ k % 10000 = 3 ^ (k % 500) % 10000 := by
  have hunit : (3 ^ 500 : ℕ) % 10000 = 1 := by decide +kernel
  have hpow : ((3 ^ 500 : ℕ) ^ (k / 500)) % 10000 = 1 := by
    rw [Nat.pow_mod, hunit]
    simp
  conv_lhs => rw [← Nat.mod_add_div k 500, pow_add, pow_mul, Nat.mul_mod]
  rw [hpow, mul_one, Nat.mod_mod]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem fourth_digit_table :
    ∀ r ∈ ([15, 26, 45, 82, 97, 102, 106, 108, 116, 150, 154, 191, 196, 203,
      214, 220, 228, 241, 251, 253, 255, 299, 301, 305, 317, 330, 339, 352,
      363, 372, 400, 413, 434, 457, 488, 495] : List ℕ),
      (3 ^ r : ℕ) % 10000 / 1000 = 8 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a131614_R1_H2_R1.H2 := by
  intro k _ hk
  have h := fourth_digit_table (k % 500) hk
  rw [← last_four_period] at h
  exact eight_mem_digits (i := 3) (by norm_num; omega)
