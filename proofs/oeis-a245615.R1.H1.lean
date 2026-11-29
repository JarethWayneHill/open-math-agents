import OMAReductions.R_oeis_a245615_R1

open Finset

namespace A245615InitialSegment

private def avoidsSmall (m : ℕ) : Prop := ¬ 2 ∣ m ∧ ¬ 3 ∣ m ∧ ¬ 5 ∣ m ∧ ¬ 7 ∣ m

private instance (m : ℕ) : Decidable (avoidsSmall m) :=
  inferInstanceAs (Decidable (¬ 2 ∣ m ∧ ¬ 3 ∣ m ∧ ¬ 5 ∣ m ∧ ¬ 7 ∣ m))

private theorem smallPrimeCases : ∀ p : Fin 12, Nat.Prime p.val →
    p.val = 2 ∨ p.val = 3 ∨ p.val = 5 ∨ p.val = 7 ∨ p.val = 11 := by decide +kernel

private theorem minFac_iff {m : ℕ} (hm : 1 < m) :
    (11 * m).minFac = 11 ↔ avoidsSmall m := by
  constructor
  · intro h
    have excludes (p : ℕ) (hp : 2 ≤ p) (hpl : p < 11) : ¬ p ∣ m := by
      intro hv
      have hle := Nat.minFac_le_of_dvd hp (dvd_mul_of_dvd_right hv 11)
      omega
    exact ⟨excludes 2 (by decide) (by decide), excludes 3 (by decide) (by decide),
      excludes 5 (by decide) (by decide), excludes 7 (by decide) (by decide)⟩
  · intro h
    let p := (11 * m).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hle : p ≤ 11 := Nat.minFac_le_of_dvd (by decide) (dvd_mul_right 11 m)
    have hpd := hp.dvd_mul.mp (Nat.minFac_dvd (11 * m))
    have hcases := smallPrimeCases ⟨p, by omega⟩ hp
    change p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 at hcases
    rcases hcases with h2 | h3 | h5 | h7 | h11
    · rw [h2] at hpd
      exact False.elim (h.1 (hpd.resolve_left (by decide)))
    · rw [h3] at hpd
      exact False.elim (h.2.1 (hpd.resolve_left (by decide)))
    · rw [h5] at hpd
      exact False.elim (h.2.2.1 (hpd.resolve_left (by decide)))
    · rw [h7] at hpd
      exact False.elim (h.2.2.2 (hpd.resolve_left (by decide)))
    · exact h11

private def signed (m : ℕ) : ℤ :=
  if 1 < m ∧ avoidsSmall m then (-1) ^ ((Nat.digits 2 (11 * m)).sum + 1) else 0

private def blockSum (a n : ℕ) : ℤ := ∑ i ∈ range n, signed (a + i)

private theorem rareSum_mul (m : ℕ) :
    OMA.S_oeis_a245615.rareSum (11 * m) = blockSum 0 (m + 1) := by
  let S := (Ioc 11 (11 * m)).filter (fun j => j.minFac = 11)
  let T := (range (m + 1)).filter (fun t => 1 < t ∧ (11 * t).minFac = 11)
  have factor (j : ℕ) (hj : j ∈ S) : 11 * (j / 11) = j := by
    have hd := Nat.minFac_dvd j
    rw [(mem_filter.mp hj).2] at hd
    simpa only [Nat.mul_comm] using Nat.div_mul_cancel hd
  calc
    OMA.S_oeis_a245615.rareSum (11 * m) =
        ∑ t ∈ T, (-1 : ℤ) ^ ((Nat.digits 2 (11 * t)).sum + 1) := by
      change (∑ j ∈ S, (-1 : ℤ) ^ ((Nat.digits 2 j).sum + 1)) = _
      refine sum_bij' (fun j _ => j / 11) (fun t _ => 11 * t) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        have hmul := factor j hj
        obtain ⟨hI, hmin⟩ := mem_filter.mp hj
        obtain ⟨hl, hu⟩ := mem_Ioc.mp hI
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by simpa only [hmul] using hmin⟩
      · intro t ht
        obtain ⟨ht, hl, hmin⟩ := mem_filter.mp ht
        have hu := mem_range.mp ht
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hmin⟩
      · intro j hj
        exact factor j hj
      · intro t _
        exact Nat.mul_div_cancel_left t (by decide)
      · intro j hj
        rw [factor j hj]
    _ = blockSum 0 (m + 1) := by
      rw [show T = (range (m + 1)).filter
        (fun t => 1 < t ∧ (11 * t).minFac = 11) from rfl, sum_filter]
      simp only [blockSum, zero_add]
      apply sum_congr rfl
      intro t _
      by_cases ht : 1 < t
      · simp [signed, ht, minFac_iff ht]
      · simp [signed, ht]

private theorem blockSum_add (a b c : ℕ) :
    blockSum a (b + c) = blockSum a b + blockSum (a + b) c := by
  induction c with
  | zero => simp [blockSum]
  | succ c ih =>
    simp only [blockSum, Nat.add_succ, sum_range_succ] at ih ⊢
    rw [ih, add_assoc, Nat.add_assoc a b c]

private theorem blockSum_head (a n : ℕ) :
    blockSum a (n + 1) = signed a + blockSum (a + 1) n := by
  rw [Nat.add_comm n 1, blockSum_add]
  simp [blockSum]

/-- The scan fails if any running sum is negative, including its initial and final states. -/
private def scan (a : ℕ) (n : ℕ) (s : ℤ) : Option ℤ :=
  if 0 ≤ s then
    match n with
    | 0 => some s
    | k + 1 => scan (a + 1) k (s + signed a)
  else none

private theorem scan_bad {a n : ℕ} {s : ℤ} (hn : ¬ 0 ≤ s) : scan a n s = none := by
  cases n <;> simp [scan, hn]

private theorem scan_sound {a n : ℕ} {s t : ℤ} (h : scan a n s = some t) :
    s + blockSum a n = t ∧ ∀ k ≤ n, 0 ≤ s + blockSum a k := by
  have hs : 0 ≤ s := by
    by_contra hn
    have hfalse : (none : Option ℤ) = some t := (scan_bad hn).symm.trans h
    cases hfalse
  induction n generalizing a s with
  | zero =>
    have he : s = t := by simpa [scan, hs] using h
    refine ⟨by simpa [blockSum] using he, ?_⟩
    intro k hk
    have : k = 0 := by omega
    simpa [this, blockSum] using hs
  | succ n ih =>
    have hnext : scan (a + 1) n (s + signed a) = some t := by
      simpa [scan, hs] using h
    have hpos : 0 ≤ s + signed a := by
      by_contra hn
      have hfalse : (none : Option ℤ) = some t := (scan_bad hn).symm.trans hnext
      cases hfalse
    obtain ⟨ht, hk⟩ := ih hnext hpos
    refine ⟨by simpa only [blockSum_head, ← add_assoc] using ht, ?_⟩
    intro k hkn
    cases k with
    | zero => simpa [blockSum] using hs
    | succ k =>
      simpa only [blockSum_head, ← add_assoc] using hk k (by omega)

/-- Above this list's largest entry, trial division by the list certifies
primality below 132 squared. The equality case allows the listed primes too. -/
private def trialPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
    61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]

private theorem trialPrimes_complete : ∀ p : Fin 132, p.val.Prime → p.val ∈ trialPrimes := by
  decide +kernel

private def primeBit (n : ℕ) : Bool :=
  decide (2 ≤ n) && trialPrimes.all (fun p => (n == p) || !(n % p == 0))

private theorem primeBit_sound {n : ℕ} (hn : n < 17408) (h : primeBit n = true) :
    n.Prime := by
  unfold primeBit at h
  have hh := Bool.and_eq_true_iff.mp h
  have h₂ : 2 ≤ n := of_decide_eq_true hh.1
  refine Nat.prime_def_le_sqrt.mpr ⟨h₂, ?_⟩
  intro m hm hms hd
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hpn := hpm.trans hd
  have hps : p ≤ n.sqrt := (Nat.le_of_dvd (by omega : 0 < m) hpm).trans hms
  have hs : n.sqrt < 132 := Nat.sqrt_lt.mpr (by omega)
  have hpl : p < n := hps.trans_lt (Nat.sqrt_lt_self (by omega))
  have hmem : p ∈ trialPrimes := trialPrimes_complete ⟨p, hps.trans_lt hs⟩ hp
  have htest := List.all_eq_true.mp hh.2 p hmem
  have hmod : n % p = 0 := Nat.mod_eq_zero_of_dvd hpn
  have hne : n ≠ p := hpl.ne'
  simp [hne, hmod] at htest

private def primeBlock (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => primeBlock a j + if primeBit (a + j) then 1 else 0

private theorem primeBlock_sound (a k : ℕ) (h : a + k ≤ 17408) :
    primeBlock a k ≤ Nat.count (fun j => Nat.Prime (a + j)) k := by
  induction k with
  | zero => simp [primeBlock]
  | succ k ih =>
    have hi := ih (by omega)
    rw [primeBlock, Nat.count_succ]
    apply Nat.add_le_add hi
    by_cases hp : primeBit (a + k) = true
    · have hp' := primeBit_sound (by omega) hp
      simp [hp, hp']
    · simp [hp]

-- Each row gives the signed sum and prime count before the next block.
private def checkpoints : Array (ℤ × ℕ) :=
  #[(0, 0), (10, 31), (18, 54), (21, 76), (18, 97),
    (22, 115), (18, 135), (26, 154), (29, 172), (38, 190),
    (42, 207), (46, 222), (50, 242), (46, 261), (49, 278),
    (48, 293), (41, 309), (43, 326), (42, 342), (41, 360),
    (46, 375), (45, 390), (47, 409), (52, 424), (65, 439),
    (71, 452), (73, 468), (78, 482), (88, 502), (89, 518),
    (95, 532), (94, 549), (101, 564), (111, 578), (108, 594),
    (107, 607), (113, 623), (126, 639), (125, 651), (121, 667),
    (136, 685), (144, 697), (151, 708), (156, 727), (158, 739),
    (160, 757), (170, 775), (175, 785), (168, 801), (173, 816),
    (173, 834), (171, 843), (164, 857), (168, 873), (171, 889),
    (173, 905), (167, 916), (156, 929), (159, 941), (156, 958),
    (146, 973), (138, 987), (138, 1002), (133, 1013), (128, 1028),
    (138, 1044), (135, 1057), (137, 1068), (132, 1084), (117, 1100),
    (117, 1113), (118, 1127), (121, 1142), (131, 1157), (126, 1173),
    (127, 1184), (139, 1199), (138, 1215), (142, 1229), (149, 1242),
    (147, 1254), (153, 1271), (156, 1283), (155, 1295), (157, 1310),
    (156, 1322), (147, 1336), (146, 1349), (155, 1362), (163, 1374),
    (174, 1389), (179, 1399), (174, 1409), (176, 1426), (186, 1440),
    (188, 1455), (196, 1469), (201, 1482), (198, 1498), (210, 1514),
    (210, 1526), (204, 1540), (203, 1555), (212, 1569), (216, 1580),
    (219, 1592), (220, 1605), (226, 1619), (235, 1633), (228, 1648),
    (234, 1659), (232, 1671), (242, 1681), (239, 1696), (244, 1709),
    (252, 1722), (252, 1739), (260, 1753), (258, 1764), (257, 1777),
    (270, 1794), (277, 1808), (281, 1820), (278, 1836), (267, 1848),
    (266, 1862), (269, 1877), (267, 1889), (272, 1900), (281, 1912),
    (281, 1924), (283, 1938), (286, 1948), (300, 1962), (303, 1975),
    (303, 1986), (294, 2002)]

private def sumAt (i : ℕ) : ℤ := (checkpoints.getD i (0, 0)).1
private def primesAt (i : ℕ) : ℕ := (checkpoints.getD i (0, 0)).2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checkedBlock (i : Fin 136) :
    scan (128 * i.val) 128 (sumAt i.val) = some (sumAt (i.val + 1)) ∧
    primesAt i.val + primeBlock (128 * i.val) 128 =
      primesAt (i.val + 1) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 65536 in
private theorem checkpoint_correct (i : ℕ) (hi : i ≤ 136) :
    blockSum 0 (128 * i) = sumAt i ∧ primesAt i ≤ Nat.count Nat.Prime (128 * i) := by
  induction i with
  | zero => decide
  | succ i ih =>
    obtain ⟨hs, hp⟩ := ih (by omega)
    obtain ⟨hscan, hc⟩ := checkedBlock ⟨i, by omega⟩
    have hsum := (scan_sound hscan).1
    rw [show 128 * (i + 1) = 128 * i + 128 by omega, blockSum_add, Nat.zero_add, hs,
      Nat.count_add]
    refine ⟨hsum, ?_⟩
    rw [← hc]
    exact Nat.add_le_add hp (primeBlock_sound (128 * i) 128 (by omega))

private theorem prefix_nonneg (m : ℕ) (hm : m < 17408) :
    0 ≤ blockSum 0 (m + 1) := by
  let i := m / 128
  let k := m % 128 + 1
  have hi : i < 136 := by dsimp [i]; omega
  have hk : k ≤ 128 := by dsimp [k]; omega
  have ht : m + 1 = 128 * i + k := by dsimp [i, k]; omega
  have hsum := (checkpoint_correct i hi.le).1
  have hpos := (scan_sound (checkedBlock ⟨i, hi⟩).1).2 k hk
  rw [ht, blockSum_add, Nat.zero_add, hsum]
  exact hpos

set_option maxRecDepth 65536 in
theorem certificate : OMA.R_oeis_a245615_R1.H1 := by
  intro n _ hn
  let p := Nat.nth Nat.Prime (n - 1)
  have hcnt : 2000 ≤ Nat.count Nat.Prime 17408 := by
    rw [show 17408 = 128 * 136 by decide]
    exact (show 2000 ≤ primesAt 136 by decide).trans (checkpoint_correct 136 (by decide)).2
  have hp : p < 17408 := Nat.nth_lt_of_lt_count (by omega)
  change 0 ≤ OMA.S_oeis_a245615.rareSum (11 * p)
  rw [rareSum_mul]
  exact prefix_nonneg p hp

end A245615InitialSegment

theorem OMA.solution : OMA.R_oeis_a245615_R1.H1 := A245615InitialSegment.certificate
