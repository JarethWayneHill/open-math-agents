import OMAReductions.R_OeisA87571_conjecture_R1
import Mathlib.Tactic.NormNum.Prime

private theorem a_ne_zero_of_prime_concat {n k : ℕ} (hk : k < n)
    (hp : (OeisA87571.concatNum n k).Prime) : OeisA87571.a n ≠ 0 := by
  have hm : OeisA87571.concatNum n k ∈ (List.range n).map (OeisA87571.concatNum n) :=
    List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  unfold OeisA87571.a
  split
  next p h =>
    have hp' : decide p.Prime = true :=
      List.find?_some (p := fun q : ℕ => decide q.Prime) h
    exact (of_decide_eq_true hp').ne_zero
  next h =>
    exact False.elim ((List.find?_eq_none.mp h _ hm) (decide_eq_true hp))

theorem OMA.solution : OMA.R_OeisA87571_conjecture_R1.H1 := by
  intro M hM
  refine ⟨384, by omega, by decide, by decide, by norm_num, ?_⟩
  have hc : OeisA87571.concatNum 384 1 = 384383 := by decide +kernel
  apply a_ne_zero_of_prime_concat (k := 1) (by decide)
  rw [hc]
  norm_num
