import OMAReductions.R_oeis_a307792_R1_H1_R1

private theorem triangle_period (n : ℕ) :
    (n * (n + 1) / 2) % 1000 = ((n % 2000) * (n % 2000 + 1) / 2) % 1000 := by
  have hr : n ≡ n % 2000 [MOD 2000] := (Nat.mod_modEq n 2000).symm
  have hmul := hr.mul (hr.add_right 1)
  change (n * (n + 1)) % 2000 = ((n % 2000) * (n % 2000 + 1)) % 2000 at hmul
  rw [← Nat.mod_mul_right_div_self _ 2 1000, ← Nat.mod_mul_right_div_self _ 2 1000, hmul]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem hundreds_table :
    ∀ r ∈ ([32, 33, 46, 56, 63, 78, 118, 138, 141, 148, 158, 161, 167, 176, 187,
      192, 202, 207, 212, 221, 232, 266, 268, 286, 293, 308, 311, 316, 346, 356,
      363, 367, 383, 387, 392, 402, 407, 412, 418, 431, 432, 448, 476, 523, 551,
      567, 568, 581, 587, 592, 602, 607, 612, 616, 632, 636, 643, 653, 683, 688,
      691, 706, 713, 731, 733, 767, 778, 787, 792, 802, 807, 812, 823, 832, 838,
      841, 851, 858, 861, 881, 921, 936, 943, 953, 966, 967, 986, 987, 988, 991,
      992, 993, 1001, 1002, 1003, 1006, 1007, 1008, 1011, 1012, 1013, 1032, 1033, 1046, 1056,
      1063, 1078, 1118, 1138, 1141, 1148, 1158, 1161, 1167, 1176, 1187, 1192, 1202, 1207, 1212,
      1221, 1232, 1266, 1268, 1286, 1293, 1308, 1311, 1316, 1346, 1356, 1363, 1367, 1383, 1387,
      1392, 1402, 1407, 1412, 1418, 1431, 1432, 1448, 1476, 1523, 1551, 1567, 1568, 1581, 1587,
      1592, 1602, 1607, 1612, 1616, 1632, 1636, 1643, 1653, 1683, 1688, 1691, 1706, 1713, 1731,
      1733, 1767, 1778, 1787, 1792, 1802, 1807, 1812, 1823, 1832, 1838, 1841, 1851, 1858, 1861,
      1881, 1921, 1936, 1943, 1953, 1966, 1967, 1986, 1987, 1988, 1991, 1992, 1993] : List ℕ),
      15 ≤ r ∧ 5 ∣ (r * (r + 1) / 2) % 1000 / 100 := by
  decide +kernel

private theorem five_not_dvd_smooth (u v w : ℕ) : ¬ 5 ∣ 2 ^ u * 3 ^ v * 7 ^ w := by
  intro h
  rcases Nat.prime_five.dvd_mul.mp h with h | h
  · rcases Nat.prime_five.dvd_mul.mp h with h | h
    · exact (by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow h)
    · exact (by decide : ¬ 5 ∣ 3) (Nat.prime_five.dvd_of_dvd_pow h)
  · exact (by decide : ¬ 5 ∣ 7) (Nat.prime_five.dvd_of_dvd_pow h)

theorem OMA.solution : OMA.R_oeis_a307792_R1_H1_R1.H3 := by
  intro u v w
  dsimp only
  intro hres hprod
  let n := 2 ^ u * 3 ^ v * 7 ^ w
  let t := n * (n + 1) / 2
  change (Nat.digits 10 t).prod = n at hprod
  obtain ⟨hsmall, hbad⟩ := hundreds_table (n % 2000) hres
  have hn : 15 ≤ n := hsmall.trans (Nat.mod_le _ _)
  have hmul : 240 ≤ n * (n + 1) := Nat.mul_le_mul hn (show 16 ≤ n + 1 by omega)
  have hsecond : 0 < t / 10 / 10 := by
    dsimp [t]
    omega
  have hfirst : 0 < t / 10 := by omega
  have ht : 0 < t := by omega
  have hmem : t / 100 % 10 ∈ Nat.digits 10 t := by
    have hdiv : t / 10 / 10 = t / 100 := Nat.div_div_eq_div_mul t 10 10
    rw [← hdiv, Nat.digits_def' (by decide) ht]
    apply List.mem_cons_of_mem
    rw [Nat.digits_def' (by decide) hfirst]
    apply List.mem_cons_of_mem
    rw [Nat.digits_def' (by decide) hsecond]
    simp
  have h5 : 5 ∣ t / 100 % 10 := by
    rw [← Nat.mod_mul_right_div_self t 100 10]
    rw [← triangle_period n] at hbad
    exact hbad
  have hn5 : 5 ∣ n := by
    rw [← hprod]
    exact h5.trans (List.dvd_prod hmem)
  exact False.elim (five_not_dvd_smooth u v w hn5)
