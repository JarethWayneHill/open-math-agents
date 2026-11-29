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

private theorem last_three_period (k : ℕ) :
    3 ^ k % 1000 = 3 ^ (k % 100) % 1000 := by
  have hunit : (3 ^ 100 : ℕ) % 1000 = 1 := by decide +kernel
  have hpow : ((3 ^ 100 : ℕ) ^ (k / 100)) % 1000 = 1 := by
    rw [Nat.pow_mod, hunit]
    simp
  conv_lhs => rw [← Nat.mod_add_div k 100, pow_add, pow_mul, Nat.mul_mod]
  rw [hpow, mul_one, Nat.mod_mod]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem residue_table : ∀ r : Fin 100,
    r.val ∈ ([4, 7, 9, 18, 23, 24, 27, 29, 32, 38, 40, 44, 47, 49,
      58, 62, 64, 65, 67, 69, 70, 78, 79, 81, 84, 87, 89, 98] : List ℕ) →
    let n := (3 ^ r.val : ℕ) % 1000
    n % 10 = 8 ∨ n / 10 % 10 = 8 ∨ n / 100 % 10 = 8 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a131614_R1_H2_R1.H1 := by
  intro k _ hk
  have h := residue_table ⟨k % 100, Nat.mod_lt _ (by decide)⟩ hk
  change (3 ^ (k % 100) : ℕ) % 1000 % 10 = 8 ∨
    (3 ^ (k % 100) : ℕ) % 1000 / 10 % 10 = 8 ∨
    (3 ^ (k % 100) : ℕ) % 1000 / 100 % 10 = 8 at h
  rw [← last_three_period] at h
  rcases h with h | h | h
  · exact eight_mem_digits (i := 0) (by norm_num; omega)
  · exact eight_mem_digits (i := 1) (by norm_num; omega)
  · exact eight_mem_digits (i := 2) (by norm_num; omega)
