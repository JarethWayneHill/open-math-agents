import OMAReductions.R_Erdos770_erdos_770_parts_ii_R1
import Mathlib.Data.ENat.Lattice
import Mathlib.Order.LiminfLimsup

open ENat Filter

theorem OMA.solution : OMA.R_Erdos770_erdos_770_parts_ii_R1.H1 := by
  intro h
  apply top_unique
  rw [← ENat.iSup_natCast]
  refine iSup_le fun B => ?_
  let M := max 2 B
  obtain ⟨N, hN⟩ := h M (le_max_left _ _)
  refine Filter.le_liminf_of_le (h := Filter.eventually_atTop.mpr ⟨N, ?_⟩)
  intro n hn
  obtain ⟨p, hp, _, hpow⟩ := hN n hn
  rw [Erdos770.h]
  refine le_sInf fun m hm => ?_
  by_contra! hsmall
  have hmM : m ≤ (M : ℕ∞) :=
    hsmall.le.trans (ENat.natCast_le_natCast.mpr (le_max_right _ _))
  have hmNat : m.toNat ≤ M := ENat.toNat_le_of_le_natCast hmM
  have hg : p ∣ ((Finset.Icc 2 m.toNat).image (fun i => i ^ n - 1)).gcd id := by
    apply Finset.dvd_gcd
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hi₂, hiₘ⟩ := Finset.mem_Icc.mp hi
    have hd : p ∣ i ^ n - i ^ n % p := Nat.dvd_sub_mod _
    simpa only [hpow i hi₂ (hiₘ.trans hmNat), id_eq] using hd
  exact hp.not_dvd_one (hm.2 ▸ hg)
