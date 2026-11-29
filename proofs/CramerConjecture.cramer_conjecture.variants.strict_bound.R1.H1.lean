import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1
import Mathlib

/-!
For each of the first 46 relevant gaps, the kernel verifies
`9 * (p_(n+1) - p_n) ≤ 4 * k^2`, where `k = floor(log₂ p_n)`.
Since `log 2 > 2/3`, this bounds the gap strictly by `(log p_n)^2`.
-/

namespace OMA.CramerSmallGaps

private def primeTable (n : ℕ) : ℕ :=
  ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
    67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139,
    149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
    227, 229, 233] : List ℕ).getD n 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
private theorem tableEntries (i : Fin 51) :
    (primeTable i.val).Prime ∧ Nat.count Nat.Prime (primeTable i.val) = i.val := by
  fin_cases i <;> decide +kernel

private lemma nth_eq_table (n : ℕ) (hn : n < 51) : Nat.nth Nat.Prime n = primeTable n := by
  obtain ⟨hprime, hcount⟩ := tableEntries ⟨n, hn⟩
  change Nat.count Nat.Prime (primeTable n) = n at hcount
  calc
    Nat.nth Nat.Prime n = Nat.nth Nat.Prime (Nat.count Nat.Prime (primeTable n)) :=
      congrArg (Nat.nth Nat.Prime) hcount.symm
    _ = primeTable n := Nat.nth_count hprime

private theorem gapChecks (i : Fin 50) :
    4 ≤ i.val →
    let p := primeTable i.val
    let q := primeTable (i.val + 1)
    let k := p.log2
    0 < k ∧ 2 ^ k ≤ p ∧ 9 * (q - p) ≤ 4 * k ^ 2 := by
  fin_cases i <;> decide +kernel

private lemma log_sq_gt_gap (p q k : ℕ) (hk : 0 < k) (hp : 2 ^ k ≤ p)
    (hgap : 9 * (q - p) ≤ 4 * k ^ 2) :
    ((q - p : ℕ) : ℝ) < (Real.log (p : ℝ)) ^ 2 := by
  have hpow : (2 : ℝ) ^ k ≤ (p : ℝ) := by exact_mod_cast hp
  have hpow_pos : (0 : ℝ) < 2 ^ k := by positivity
  have hlog := (Real.log_le_log_iff hpow_pos (hpow_pos.trans_le hpow)).2 hpow
  rw [Real.log_pow] at hlog
  have htwo : (2 : ℝ) / 3 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hlt : (k : ℝ) * (2 / 3) < Real.log (p : ℝ) :=
    (mul_lt_mul_of_pos_left htwo hk').trans_le hlog
  have hbase : (0 : ℝ) < (k : ℝ) * (2 / 3) := by positivity
  have hsum : 0 < Real.log (p : ℝ) + (k : ℝ) * (2 / 3) := by linarith
  have hsquare := mul_pos (sub_pos.mpr hlt) hsum
  have hgap' : (9 : ℝ) * ((q - p : ℕ) : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by exact_mod_cast hgap
  nlinarith only [hsquare, hgap']

end OMA.CramerSmallGaps

open OMA.CramerSmallGaps in
theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1.H1 := by
  intro n hlo hhi
  obtain ⟨hk, hp, hg⟩ := gapChecks ⟨n, hhi⟩ hlo
  have hgap := log_sq_gt_gap _ _ _ hk hp hg
  rw [CramerConjecture.cramerRatio, primeGap, nth_eq_table (n + 1) (by omega),
    nth_eq_table n (by omega)]
  exact (div_lt_one (lt_of_le_of_lt (by positivity) hgap)).2 hgap
