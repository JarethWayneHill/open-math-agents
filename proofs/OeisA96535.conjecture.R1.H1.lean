import OMAReductions.R_OeisA96535_conjecture_R1
import Mathlib.Tactic

/-! The recurrence is checked in blocks, carrying the two consecutive
values at the end of each block into the next one. -/

private def advancePair : ℕ → ℕ → (ℕ × ℕ) → ℕ × ℕ
  | 0, _, uv => uv
  | d + 1, n, (u, v) =>
    let sum := u + v
    let modulus := n + 2
    if sum < modulus then advancePair d (n + 1) (v, sum)
    else advancePair d (n + 1) (v, sum % modulus)

private theorem advancePair_succ (d n u v : ℕ) :
    advancePair (d + 1) n (u, v) = advancePair d (n + 1) (v, (u + v) % (n + 2)) := by
  simp only [advancePair]
  split
  · rename_i h
    rw [Nat.mod_eq_of_lt h]
  · rfl

private theorem advancePair_agrees (d n : ℕ) :
    advancePair d n (OeisA96535.a n, OeisA96535.a (n + 1)) =
      (OeisA96535.a (n + d), OeisA96535.a (n + d + 1)) := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    rw [advancePair_succ]
    have hnext : OeisA96535.a (n + 2) =
        (OeisA96535.a n + OeisA96535.a (n + 1)) % (n + 2) := by
      rw [OeisA96535.a.eq_3, Nat.add_comm (OeisA96535.a (n + 1)) (OeisA96535.a n)]
    rw [← hnext]
    simpa only [show n + 1 + d = n + (d + 1) by omega] using ih (n + 1)

private theorem checkpoint {n d u v u' v' : ℕ}
    (start : (OeisA96535.a n, OeisA96535.a (n + 1)) = (u, v))
    (finish : advancePair d n (u, v) = (u', v')) :
    (OeisA96535.a (n + d), OeisA96535.a (n + d + 1)) = (u', v') := by
  rw [← advancePair_agrees, start]
  exact finish

private theorem atIndex0 : (OeisA96535.a 0, OeisA96535.a 1) = (1, 1) := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex8192 : (OeisA96535.a 8192, OeisA96535.a 8193) = (218, 7386) :=
  checkpoint (d := 8192) atIndex0 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex16384 : (OeisA96535.a 16384, OeisA96535.a 16385) = (4025, 470) :=
  checkpoint (d := 8192) atIndex8192 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex21346 : (OeisA96535.a 21346, OeisA96535.a 21347) = (19, 12921) :=
  checkpoint (d := 4962) atIndex16384 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex21675 : (OeisA96535.a 21675, OeisA96535.a 21676) = (12, 3123) :=
  checkpoint (d := 329) atIndex21346 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex22043 : (OeisA96535.a 22043, OeisA96535.a 22044) = (5, 4987) :=
  checkpoint (d := 368) atIndex21675 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex23214 : (OeisA96535.a 23214, OeisA96535.a 23215) = (18, 19880) :=
  checkpoint (d := 1171) atIndex22043 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex24576 : (OeisA96535.a 24576, OeisA96535.a 24577) = (1775, 3222) :=
  checkpoint (d := 1362) atIndex23214 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex24903 : (OeisA96535.a 24903, OeisA96535.a 24904) = (4, 23650) :=
  checkpoint (d := 327) atIndex24576 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex26960 : (OeisA96535.a 26960, OeisA96535.a 26961) = (10, 13817) :=
  checkpoint (d := 2057) atIndex24903 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex30881 : (OeisA96535.a 30881, OeisA96535.a 30882) = (3, 8124) :=
  checkpoint (d := 3921) atIndex26960 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex32768 : (OeisA96535.a 32768, OeisA96535.a 32769) = (19821, 32308) :=
  checkpoint (d := 1887) atIndex30881 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex33389 : (OeisA96535.a 33389, OeisA96535.a 33390) = (8, 20217) :=
  checkpoint (d := 621) atIndex32768 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex33475 : (OeisA96535.a 33475, OeisA96535.a 33476) = (14, 6935) :=
  checkpoint (d := 86) atIndex33389 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex34885 : (OeisA96535.a 34885, OeisA96535.a 34886) = (13, 13699) :=
  checkpoint (d := 1410) atIndex33475 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex37262 : (OeisA96535.a 37262, OeisA96535.a 37263) = (15, 16270) :=
  checkpoint (d := 2377) atIndex34885 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex37535 : (OeisA96535.a 37535, OeisA96535.a 37536) = (16, 7404) :=
  checkpoint (d := 273) atIndex37262 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex38731 : (OeisA96535.a 38731, OeisA96535.a 38732) = (6, 5778) :=
  checkpoint (d := 1196) atIndex37535 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex40960 : (OeisA96535.a 40960, OeisA96535.a 40961) = (27353, 18512) :=
  checkpoint (d := 2229) atIndex38731 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex41842 : (OeisA96535.a 41842, OeisA96535.a 41843) = (1, 21913) :=
  checkpoint (d := 882) atIndex40960 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex49152 : (OeisA96535.a 49152, OeisA96535.a 49153) = (10429, 1709) :=
  checkpoint (d := 7310) atIndex41842 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex57344 : (OeisA96535.a 57344, OeisA96535.a 57345) = (22318, 4300) :=
  checkpoint (d := 8192) atIndex49152 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex60696 : (OeisA96535.a 60696, OeisA96535.a 60697) = (17, 55573) :=
  checkpoint (d := 3352) atIndex57344 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex65536 : (OeisA96535.a 65536, OeisA96535.a 65537) = (13099, 2096) :=
  checkpoint (d := 4840) atIndex60696 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex73728 : (OeisA96535.a 73728, OeisA96535.a 73729) = (4870, 41649) :=
  checkpoint (d := 8192) atIndex65536 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex74247 : (OeisA96535.a 74247, OeisA96535.a 74248) = (0, 58257) :=
  checkpoint (d := 519) atIndex73728 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex81920 : (OeisA96535.a 81920, OeisA96535.a 81921) = (9077, 25888) :=
  checkpoint (d := 7673) atIndex74247 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex86529 : (OeisA96535.a 86529, OeisA96535.a 86530) = (7, 17860) :=
  checkpoint (d := 4609) atIndex81920 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex90112 : (OeisA96535.a 90112, OeisA96535.a 90113) = (50038, 87971) :=
  checkpoint (d := 3583) atIndex86529 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex98304 : (OeisA96535.a 98304, OeisA96535.a 98305) = (71481, 16548) :=
  checkpoint (d := 8192) atIndex90112 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex106496 : (OeisA96535.a 106496, OeisA96535.a 106497) = (67940, 20937) :=
  checkpoint (d := 8192) atIndex98304 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex114688 : (OeisA96535.a 114688, OeisA96535.a 114689) = (36264, 31394) :=
  checkpoint (d := 8192) atIndex106496 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex122880 : (OeisA96535.a 122880, OeisA96535.a 122881) = (47344, 87673) :=
  checkpoint (d := 8192) atIndex114688 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex131072 : (OeisA96535.a 131072, OeisA96535.a 131073) = (47017, 31847) :=
  checkpoint (d := 8192) atIndex122880 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex138958 : (OeisA96535.a 138958, OeisA96535.a 138959) = (9, 78599) :=
  checkpoint (d := 7886) atIndex131072 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex139264 : (OeisA96535.a 139264, OeisA96535.a 139265) = (13140, 39947) :=
  checkpoint (d := 306) atIndex138958 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex143361 : (OeisA96535.a 143361, OeisA96535.a 143362) = (20, 94458) :=
  checkpoint (d := 4097) atIndex139264 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex147456 : (OeisA96535.a 147456, OeisA96535.a 147457) = (68136, 45495) :=
  checkpoint (d := 4095) atIndex143361 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex155648 : (OeisA96535.a 155648, OeisA96535.a 155649) = (46802, 65713) :=
  checkpoint (d := 8192) atIndex147456 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex163840 : (OeisA96535.a 163840, OeisA96535.a 163841) = (2865, 66324) :=
  checkpoint (d := 8192) atIndex155648 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex172032 : (OeisA96535.a 172032, OeisA96535.a 172033) = (159007, 50067) :=
  checkpoint (d := 8192) atIndex163840 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex180224 : (OeisA96535.a 180224, OeisA96535.a 180225) = (168309, 30186) :=
  checkpoint (d := 8192) atIndex172032 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex188416 : (OeisA96535.a 188416, OeisA96535.a 188417) = (129556, 126166) :=
  checkpoint (d := 8192) atIndex180224 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex196608 : (OeisA96535.a 196608, OeisA96535.a 196609) = (167965, 159870) :=
  checkpoint (d := 8192) atIndex188416 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex204800 : (OeisA96535.a 204800, OeisA96535.a 204801) = (61998, 120726) :=
  checkpoint (d := 8192) atIndex196608 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex212992 : (OeisA96535.a 212992, OeisA96535.a 212993) = (34221, 62193) :=
  checkpoint (d := 8192) atIndex204800 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex221184 : (OeisA96535.a 221184, OeisA96535.a 221185) = (166157, 58855) :=
  checkpoint (d := 8192) atIndex212992 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex229376 : (OeisA96535.a 229376, OeisA96535.a 229377) = (67513, 143177) :=
  checkpoint (d := 8192) atIndex221184 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex237568 : (OeisA96535.a 237568, OeisA96535.a 237569) = (112750, 208464) :=
  checkpoint (d := 8192) atIndex229376 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex245760 : (OeisA96535.a 245760, OeisA96535.a 245761) = (3246, 188914) :=
  checkpoint (d := 8192) atIndex237568 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex253952 : (OeisA96535.a 253952, OeisA96535.a 253953) = (7093, 62224) :=
  checkpoint (d := 8192) atIndex245760 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex262144 : (OeisA96535.a 262144, OeisA96535.a 262145) = (138002, 198609) :=
  checkpoint (d := 8192) atIndex253952 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex270336 : (OeisA96535.a 270336, OeisA96535.a 270337) = (57736, 183656) :=
  checkpoint (d := 8192) atIndex262144 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex278528 : (OeisA96535.a 278528, OeisA96535.a 278529) = (80136, 238570) :=
  checkpoint (d := 8192) atIndex270336 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex286720 : (OeisA96535.a 286720, OeisA96535.a 286721) = (222761, 253452) :=
  checkpoint (d := 8192) atIndex278528 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex293463 : (OeisA96535.a 293463, OeisA96535.a 293464) = (11, 4121) :=
  checkpoint (d := 6743) atIndex286720 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex294912 : (OeisA96535.a 294912, OeisA96535.a 294913) = (76701, 200421) :=
  checkpoint (d := 1449) atIndex293463 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex303104 : (OeisA96535.a 303104, OeisA96535.a 303105) = (2606, 105898) :=
  checkpoint (d := 8192) atIndex294912 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex311296 : (OeisA96535.a 311296, OeisA96535.a 311297) = (28001, 285471) :=
  checkpoint (d := 8192) atIndex303104 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex319488 : (OeisA96535.a 319488, OeisA96535.a 319489) = (265334, 168994) :=
  checkpoint (d := 8192) atIndex311296 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex327680 : (OeisA96535.a 327680, OeisA96535.a 327681) = (301916, 77028) :=
  checkpoint (d := 8192) atIndex319488 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex335872 : (OeisA96535.a 335872, OeisA96535.a 335873) = (179159, 135912) :=
  checkpoint (d := 8192) atIndex327680 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex344064 : (OeisA96535.a 344064, OeisA96535.a 344065) = (87521, 70461) :=
  checkpoint (d := 8192) atIndex335872 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex352256 : (OeisA96535.a 352256, OeisA96535.a 352257) = (206552, 332681) :=
  checkpoint (d := 8192) atIndex344064 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex360448 : (OeisA96535.a 360448, OeisA96535.a 360449) = (308750, 160820) :=
  checkpoint (d := 8192) atIndex352256 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex368640 : (OeisA96535.a 368640, OeisA96535.a 368641) = (195201, 68060) :=
  checkpoint (d := 8192) atIndex360448 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex376832 : (OeisA96535.a 376832, OeisA96535.a 376833) = (111893, 59003) :=
  checkpoint (d := 8192) atIndex368640 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex385024 : (OeisA96535.a 385024, OeisA96535.a 385025) = (344567, 91463) :=
  checkpoint (d := 8192) atIndex376832 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex393216 : (OeisA96535.a 393216, OeisA96535.a 393217) = (135375, 335180) :=
  checkpoint (d := 8192) atIndex385024 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex401408 : (OeisA96535.a 401408, OeisA96535.a 401409) = (238762, 131564) :=
  checkpoint (d := 8192) atIndex393216 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex409600 : (OeisA96535.a 409600, OeisA96535.a 409601) = (44026, 155510) :=
  checkpoint (d := 8192) atIndex401408 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex417792 : (OeisA96535.a 417792, OeisA96535.a 417793) = (138524, 295798) :=
  checkpoint (d := 8192) atIndex409600 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex425984 : (OeisA96535.a 425984, OeisA96535.a 425985) = (200455, 187526) :=
  checkpoint (d := 8192) atIndex417792 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex434176 : (OeisA96535.a 434176, OeisA96535.a 434177) = (224347, 206978) :=
  checkpoint (d := 8192) atIndex425984 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex442368 : (OeisA96535.a 442368, OeisA96535.a 442369) = (216831, 212007) :=
  checkpoint (d := 8192) atIndex434176 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex450560 : (OeisA96535.a 450560, OeisA96535.a 450561) = (162919, 396119) :=
  checkpoint (d := 8192) atIndex442368 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex458752 : (OeisA96535.a 458752, OeisA96535.a 458753) = (255144, 230154) :=
  checkpoint (d := 8192) atIndex450560 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex466944 : (OeisA96535.a 466944, OeisA96535.a 466945) = (245388, 211243) :=
  checkpoint (d := 8192) atIndex458752 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex475136 : (OeisA96535.a 475136, OeisA96535.a 475137) = (178511, 440903) :=
  checkpoint (d := 8192) atIndex466944 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex483328 : (OeisA96535.a 483328, OeisA96535.a 483329) = (12814, 427108) :=
  checkpoint (d := 8192) atIndex475136 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex491520 : (OeisA96535.a 491520, OeisA96535.a 491521) = (289553, 472070) :=
  checkpoint (d := 8192) atIndex483328 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex499712 : (OeisA96535.a 499712, OeisA96535.a 499713) = (495799, 365616) :=
  checkpoint (d := 8192) atIndex491520 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex507904 : (OeisA96535.a 507904, OeisA96535.a 507905) = (493212, 74081) :=
  checkpoint (d := 8192) atIndex499712 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex516096 : (OeisA96535.a 516096, OeisA96535.a 516097) = (132120, 415095) :=
  checkpoint (d := 8192) atIndex507904 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex524288 : (OeisA96535.a 524288, OeisA96535.a 524289) = (110980, 222489) :=
  checkpoint (d := 8192) atIndex516096 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex532480 : (OeisA96535.a 532480, OeisA96535.a 532481) = (121919, 55226) :=
  checkpoint (d := 8192) atIndex524288 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex540672 : (OeisA96535.a 540672, OeisA96535.a 540673) = (229054, 291297) :=
  checkpoint (d := 8192) atIndex532480 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex548864 : (OeisA96535.a 548864, OeisA96535.a 548865) = (155861, 181443) :=
  checkpoint (d := 8192) atIndex540672 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex557056 : (OeisA96535.a 557056, OeisA96535.a 557057) = (491465, 340871) :=
  checkpoint (d := 8192) atIndex548864 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex565248 : (OeisA96535.a 565248, OeisA96535.a 565249) = (252002, 169871) :=
  checkpoint (d := 8192) atIndex557056 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex573440 : (OeisA96535.a 573440, OeisA96535.a 573441) = (225598, 260287) :=
  checkpoint (d := 8192) atIndex565248 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex581632 : (OeisA96535.a 581632, OeisA96535.a 581633) = (387006, 458359) :=
  checkpoint (d := 8192) atIndex573440 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex589824 : (OeisA96535.a 589824, OeisA96535.a 589825) = (99879, 421313) :=
  checkpoint (d := 8192) atIndex581632 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex598016 : (OeisA96535.a 598016, OeisA96535.a 598017) = (420442, 86178) :=
  checkpoint (d := 8192) atIndex589824 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex606208 : (OeisA96535.a 606208, OeisA96535.a 606209) = (352938, 181933) :=
  checkpoint (d := 8192) atIndex598016 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex614400 : (OeisA96535.a 614400, OeisA96535.a 614401) = (264208, 221519) :=
  checkpoint (d := 8192) atIndex606208 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex622592 : (OeisA96535.a 622592, OeisA96535.a 622593) = (504396, 155858) :=
  checkpoint (d := 8192) atIndex614400 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex630784 : (OeisA96535.a 630784, OeisA96535.a 630785) = (75040, 330345) :=
  checkpoint (d := 8192) atIndex622592 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex638976 : (OeisA96535.a 638976, OeisA96535.a 638977) = (490046, 498618) :=
  checkpoint (d := 8192) atIndex630784 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex647168 : (OeisA96535.a 647168, OeisA96535.a 647169) = (476543, 550677) :=
  checkpoint (d := 8192) atIndex638976 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex655360 : (OeisA96535.a 655360, OeisA96535.a 655361) = (232313, 649439) :=
  checkpoint (d := 8192) atIndex647168 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex663552 : (OeisA96535.a 663552, OeisA96535.a 663553) = (397262, 257243) :=
  checkpoint (d := 8192) atIndex655360 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex671744 : (OeisA96535.a 671744, OeisA96535.a 671745) = (225232, 8433) :=
  checkpoint (d := 8192) atIndex663552 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex679936 : (OeisA96535.a 679936, OeisA96535.a 679937) = (210788, 515713) :=
  checkpoint (d := 8192) atIndex671744 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex688128 : (OeisA96535.a 688128, OeisA96535.a 688129) = (19491, 671343) :=
  checkpoint (d := 8192) atIndex679936 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex696320 : (OeisA96535.a 696320, OeisA96535.a 696321) = (284999, 88836) :=
  checkpoint (d := 8192) atIndex688128 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex704512 : (OeisA96535.a 704512, OeisA96535.a 704513) = (77609, 272317) :=
  checkpoint (d := 8192) atIndex696320 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex712704 : (OeisA96535.a 712704, OeisA96535.a 712705) = (92889, 399853) :=
  checkpoint (d := 8192) atIndex704512 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex720896 : (OeisA96535.a 720896, OeisA96535.a 720897) = (200116, 591095) :=
  checkpoint (d := 8192) atIndex712704 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex729088 : (OeisA96535.a 729088, OeisA96535.a 729089) = (582401, 35151) :=
  checkpoint (d := 8192) atIndex720896 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex737280 : (OeisA96535.a 737280, OeisA96535.a 737281) = (302212, 599950) :=
  checkpoint (d := 8192) atIndex729088 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex745472 : (OeisA96535.a 745472, OeisA96535.a 745473) = (623552, 404382) :=
  checkpoint (d := 8192) atIndex737280 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex753664 : (OeisA96535.a 753664, OeisA96535.a 753665) = (110112, 157437) :=
  checkpoint (d := 8192) atIndex745472 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex761856 : (OeisA96535.a 761856, OeisA96535.a 761857) = (345658, 83849) :=
  checkpoint (d := 8192) atIndex753664 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex770048 : (OeisA96535.a 770048, OeisA96535.a 770049) = (503516, 584395) :=
  checkpoint (d := 8192) atIndex761856 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex778240 : (OeisA96535.a 778240, OeisA96535.a 778241) = (304573, 295683) :=
  checkpoint (d := 8192) atIndex770048 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex786432 : (OeisA96535.a 786432, OeisA96535.a 786433) = (504493, 465284) :=
  checkpoint (d := 8192) atIndex778240 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex794624 : (OeisA96535.a 794624, OeisA96535.a 794625) = (468869, 630536) :=
  checkpoint (d := 8192) atIndex786432 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex802816 : (OeisA96535.a 802816, OeisA96535.a 802817) = (14555, 392075) :=
  checkpoint (d := 8192) atIndex794624 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex811008 : (OeisA96535.a 811008, OeisA96535.a 811009) = (161282, 354766) :=
  checkpoint (d := 8192) atIndex802816 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex819200 : (OeisA96535.a 819200, OeisA96535.a 819201) = (107007, 229552) :=
  checkpoint (d := 8192) atIndex811008 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex827392 : (OeisA96535.a 827392, OeisA96535.a 827393) = (680570, 3791) :=
  checkpoint (d := 8192) atIndex819200 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex835584 : (OeisA96535.a 835584, OeisA96535.a 835585) = (535333, 597489) :=
  checkpoint (d := 8192) atIndex827392 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex843776 : (OeisA96535.a 843776, OeisA96535.a 843777) = (703017, 644880) :=
  checkpoint (d := 8192) atIndex835584 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex851968 : (OeisA96535.a 851968, OeisA96535.a 851969) = (436884, 104646) :=
  checkpoint (d := 8192) atIndex843776 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex860160 : (OeisA96535.a 860160, OeisA96535.a 860161) = (311432, 591912) :=
  checkpoint (d := 8192) atIndex851968 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex868352 : (OeisA96535.a 868352, OeisA96535.a 868353) = (12903, 32099) :=
  checkpoint (d := 8192) atIndex860160 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex876544 : (OeisA96535.a 876544, OeisA96535.a 876545) = (354870, 202012) :=
  checkpoint (d := 8192) atIndex868352 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex884736 : (OeisA96535.a 884736, OeisA96535.a 884737) = (327028, 425225) :=
  checkpoint (d := 8192) atIndex876544 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex892928 : (OeisA96535.a 892928, OeisA96535.a 892929) = (75620, 187797) :=
  checkpoint (d := 8192) atIndex884736 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex901120 : (OeisA96535.a 901120, OeisA96535.a 901121) = (176853, 572951) :=
  checkpoint (d := 8192) atIndex892928 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex909312 : (OeisA96535.a 909312, OeisA96535.a 909313) = (794660, 892524) :=
  checkpoint (d := 8192) atIndex901120 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex917504 : (OeisA96535.a 917504, OeisA96535.a 917505) = (509579, 541328) :=
  checkpoint (d := 8192) atIndex909312 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex925696 : (OeisA96535.a 925696, OeisA96535.a 925697) = (118390, 230024) :=
  checkpoint (d := 8192) atIndex917504 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex933888 : (OeisA96535.a 933888, OeisA96535.a 933889) = (559581, 98273) :=
  checkpoint (d := 8192) atIndex925696 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex942080 : (OeisA96535.a 942080, OeisA96535.a 942081) = (104495, 900595) :=
  checkpoint (d := 8192) atIndex933888 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex950272 : (OeisA96535.a 950272, OeisA96535.a 950273) = (693864, 146206) :=
  checkpoint (d := 8192) atIndex942080 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex958464 : (OeisA96535.a 958464, OeisA96535.a 958465) = (145742, 926212) :=
  checkpoint (d := 8192) atIndex950272 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex966656 : (OeisA96535.a 966656, OeisA96535.a 966657) = (699672, 910053) :=
  checkpoint (d := 8192) atIndex958464 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex974848 : (OeisA96535.a 974848, OeisA96535.a 974849) = (286864, 59085) :=
  checkpoint (d := 8192) atIndex966656 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex983040 : (OeisA96535.a 983040, OeisA96535.a 983041) = (80738, 554992) :=
  checkpoint (d := 8192) atIndex974848 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex991232 : (OeisA96535.a 991232, OeisA96535.a 991233) = (730277, 180495) :=
  checkpoint (d := 8192) atIndex983040 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex999424 : (OeisA96535.a 999424, OeisA96535.a 999425) = (423371, 42004) :=
  checkpoint (d := 8192) atIndex991232 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1007616 : (OeisA96535.a 1007616, OeisA96535.a 1007617) = (566394, 24258) :=
  checkpoint (d := 8192) atIndex999424 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1015808 : (OeisA96535.a 1015808, OeisA96535.a 1015809) = (475135, 360682) :=
  checkpoint (d := 8192) atIndex1007616 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1024000 : (OeisA96535.a 1024000, OeisA96535.a 1024001) = (491348, 896692) :=
  checkpoint (d := 8192) atIndex1015808 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1032192 : (OeisA96535.a 1032192, OeisA96535.a 1032193) = (368655, 238484) :=
  checkpoint (d := 8192) atIndex1024000 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1040384 : (OeisA96535.a 1040384, OeisA96535.a 1040385) = (737360, 271728) :=
  checkpoint (d := 8192) atIndex1032192 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1048576 : (OeisA96535.a 1048576, OeisA96535.a 1048577) = (663723, 907432) :=
  checkpoint (d := 8192) atIndex1040384 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1056768 : (OeisA96535.a 1056768, OeisA96535.a 1056769) = (614044, 199843) :=
  checkpoint (d := 8192) atIndex1048576 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1064960 : (OeisA96535.a 1064960, OeisA96535.a 1064961) = (662636, 1023371) :=
  checkpoint (d := 8192) atIndex1056768 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1073152 : (OeisA96535.a 1073152, OeisA96535.a 1073153) = (470882, 98993) :=
  checkpoint (d := 8192) atIndex1064960 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1081344 : (OeisA96535.a 1081344, OeisA96535.a 1081345) = (957878, 298478) :=
  checkpoint (d := 8192) atIndex1073152 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1089536 : (OeisA96535.a 1089536, OeisA96535.a 1089537) = (804084, 599159) :=
  checkpoint (d := 8192) atIndex1081344 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1097728 : (OeisA96535.a 1097728, OeisA96535.a 1097729) = (2582, 466464) :=
  checkpoint (d := 8192) atIndex1089536 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1105920 : (OeisA96535.a 1105920, OeisA96535.a 1105921) = (975844, 944076) :=
  checkpoint (d := 8192) atIndex1097728 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1114112 : (OeisA96535.a 1114112, OeisA96535.a 1114113) = (610438, 188992) :=
  checkpoint (d := 8192) atIndex1105920 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1122304 : (OeisA96535.a 1122304, OeisA96535.a 1122305) = (463560, 833462) :=
  checkpoint (d := 8192) atIndex1114112 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1130496 : (OeisA96535.a 1130496, OeisA96535.a 1130497) = (1031877, 366542) :=
  checkpoint (d := 8192) atIndex1122304 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1138688 : (OeisA96535.a 1138688, OeisA96535.a 1138689) = (447796, 31934) :=
  checkpoint (d := 8192) atIndex1130496 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1146880 : (OeisA96535.a 1146880, OeisA96535.a 1146881) = (1012971, 840925) :=
  checkpoint (d := 8192) atIndex1138688 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1155072 : (OeisA96535.a 1155072, OeisA96535.a 1155073) = (965449, 53881) :=
  checkpoint (d := 8192) atIndex1146880 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1163264 : (OeisA96535.a 1163264, OeisA96535.a 1163265) = (541792, 625761) :=
  checkpoint (d := 8192) atIndex1155072 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1171456 : (OeisA96535.a 1171456, OeisA96535.a 1171457) = (398722, 709187) :=
  checkpoint (d := 8192) atIndex1163264 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1179648 : (OeisA96535.a 1179648, OeisA96535.a 1179649) = (874477, 1074430) :=
  checkpoint (d := 8192) atIndex1171456 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1187840 : (OeisA96535.a 1187840, OeisA96535.a 1187841) = (370664, 18886) :=
  checkpoint (d := 8192) atIndex1179648 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1196032 : (OeisA96535.a 1196032, OeisA96535.a 1196033) = (912154, 50847) :=
  checkpoint (d := 8192) atIndex1187840 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1204224 : (OeisA96535.a 1204224, OeisA96535.a 1204225) = (505557, 520203) :=
  checkpoint (d := 8192) atIndex1196032 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1212416 : (OeisA96535.a 1212416, OeisA96535.a 1212417) = (587414, 793497) :=
  checkpoint (d := 8192) atIndex1204224 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1220608 : (OeisA96535.a 1220608, OeisA96535.a 1220609) = (267301, 548946) :=
  checkpoint (d := 8192) atIndex1212416 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1228800 : (OeisA96535.a 1228800, OeisA96535.a 1228801) = (961980, 804601) :=
  checkpoint (d := 8192) atIndex1220608 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1236992 : (OeisA96535.a 1236992, OeisA96535.a 1236993) = (676516, 1174877) :=
  checkpoint (d := 8192) atIndex1228800 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1245184 : (OeisA96535.a 1245184, OeisA96535.a 1245185) = (815527, 484977) :=
  checkpoint (d := 8192) atIndex1236992 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1253376 : (OeisA96535.a 1253376, OeisA96535.a 1253377) = (529209, 730684) :=
  checkpoint (d := 8192) atIndex1245184 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1261568 : (OeisA96535.a 1261568, OeisA96535.a 1261569) = (1259946, 607260) :=
  checkpoint (d := 8192) atIndex1253376 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1269760 : (OeisA96535.a 1269760, OeisA96535.a 1269761) = (905999, 291654) :=
  checkpoint (d := 8192) atIndex1261568 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1277952 : (OeisA96535.a 1277952, OeisA96535.a 1277953) = (11188, 6018) :=
  checkpoint (d := 8192) atIndex1269760 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1286144 : (OeisA96535.a 1286144, OeisA96535.a 1286145) = (85352, 411664) :=
  checkpoint (d := 8192) atIndex1277952 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1294336 : (OeisA96535.a 1294336, OeisA96535.a 1294337) = (649338, 1209199) :=
  checkpoint (d := 8192) atIndex1286144 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1302528 : (OeisA96535.a 1302528, OeisA96535.a 1302529) = (1096844, 591921) :=
  checkpoint (d := 8192) atIndex1294336 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1310720 : (OeisA96535.a 1310720, OeisA96535.a 1310721) = (912916, 60072) :=
  checkpoint (d := 8192) atIndex1302528 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem atIndex1318490 : (OeisA96535.a 1318490, OeisA96535.a 1318491) = (2, 1197798) :=
  checkpoint (d := 7770) atIndex1310720 (by decide +kernel)

private theorem first_at {n u v : ℕ}
    (h : (OeisA96535.a n, OeisA96535.a (n + 1)) = (u, v)) :
    OeisA96535.a n = u := congrArg Prod.fst h

theorem OMA.solution : OMA.R_OeisA96535_conjecture_R1.H1 := by
  intro k N hk hN
  interval_cases k
  · exact ⟨74247, by omega, first_at (n := 74247) atIndex74247⟩
  · exact ⟨41842, by omega, first_at (n := 41842) atIndex41842⟩
  · exact ⟨1318490, by omega, first_at (n := 1318490) atIndex1318490⟩
  · exact ⟨30881, by omega, first_at (n := 30881) atIndex30881⟩
  · exact ⟨24903, by omega, first_at (n := 24903) atIndex24903⟩
  · exact ⟨22043, by omega, first_at (n := 22043) atIndex22043⟩
  · exact ⟨38731, by omega, first_at (n := 38731) atIndex38731⟩
  · exact ⟨86529, by omega, first_at (n := 86529) atIndex86529⟩
  · exact ⟨33389, by omega, first_at (n := 33389) atIndex33389⟩
  · exact ⟨138958, by omega, first_at (n := 138958) atIndex138958⟩
  · exact ⟨26960, by omega, first_at (n := 26960) atIndex26960⟩
  · exact ⟨293463, by omega, first_at (n := 293463) atIndex293463⟩
  · exact ⟨21675, by omega, first_at (n := 21675) atIndex21675⟩
  · exact ⟨34885, by omega, first_at (n := 34885) atIndex34885⟩
  · exact ⟨33475, by omega, first_at (n := 33475) atIndex33475⟩
  · exact ⟨37262, by omega, first_at (n := 37262) atIndex37262⟩
  · exact ⟨37535, by omega, first_at (n := 37535) atIndex37535⟩
  · exact ⟨60696, by omega, first_at (n := 60696) atIndex60696⟩
  · exact ⟨23214, by omega, first_at (n := 23214) atIndex23214⟩
  · exact ⟨21346, by omega, first_at (n := 21346) atIndex21346⟩
  · exact ⟨143361, by omega, first_at (n := 143361) atIndex143361⟩
