import OMAReductions.R_OeisA17666_conjecture_R1_H2_R2
import Mathlib.NumberTheory.ArithmeticFunction.Misc

open scoped ArithmeticFunction.sigma

private theorem prime_not_dvd_sigma_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ¬ p ∣ σ 1 (p ^ e) := by
  have hsum : p ∣ ∑ i ∈ Finset.range e, p ^ (i + 1) := by
    apply Finset.dvd_sum
    intro i _
    rw [pow_succ]
    exact Nat.dvd_mul_left p (p ^ i)
  intro h
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ', pow_zero] at h
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hsum).mpr h)

theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R2.H1 := by
  intro b k p hb _ _ hp hpb hrest heq
  have hb0 : b ≠ 0 := by omega
  have hsplit : p ^ b.factorization p * (b / p ^ b.factorization p) = b :=
    Nat.ordProj_mul_ordCompl_eq_self b p
  have hcop : (p ^ b.factorization p).Coprime (b / p ^ b.factorization p) :=
    (Nat.coprime_ordCompl hp hb0).pow_left _
  have hdiv : p ∣ σ 1 b := by
    rw [heq]
    exact dvd_mul_of_dvd_right hpb k
  rw [← hsplit, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop] at hdiv
  exact hrest ((hp.dvd_mul.mp hdiv).resolve_left (prime_not_dvd_sigma_pow hp _))
