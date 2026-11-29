import OMAReductions.R_mo_366273_R1_H2_R1_H2_R1

open OMA.S_mo_366273

theorem OMA.solution : OMA.R_mo_366273_R1_H2_R1_H2_R1.H1 := by
  intro a z d _ hcert
  obtain ⟨t, e, htmod, hpar, hcert⟩ := hcert
  let s := (t + 2) / 3
  have ht : t = 3 * s - 2 := by
    dsimp [s]
    omega
  change Even (s - e) at hpar
  obtain ⟨y, hy⟩ := hpar
  let x := y + e
  have hs : s = x + y := by
    dsimp [x]
    omega
  have hpair : 108 * (g x + g y) + 16 = t * (t ^ 2 - 12 + 27 * e ^ 2) := by
    rw [ht, hs]
    simp only [g, x]
    ring
  have hscaled := hcert.trans hpair.symm
  refine ⟨x, y, z, ?_⟩
  nlinarith only [hscaled]
