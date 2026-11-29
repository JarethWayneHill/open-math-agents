import OMAReductions.R_oeis_a282986_R1_H1_R1
import Mathlib

/-!
Rule 541 leaves every cell ON after the first update except the origin.
At later times, pack only the OFF cells into a single finite word, with
consecutive rows 433 bits apart. Shifts implement the four neighbour lookups
away from the seams. All of the required cells lie in this region.
-/

namespace OMA.Rule541FiniteAxis

open OMA.S_oeis_a282986
open OMA.R_oeis_a282986_R1_H1_R1

private def difference (a b : ℕ) : ℕ := a ^^^ (a &&& b)

private lemma testBit_difference (a b i : ℕ) :
    (difference a b).testBit i = (a.testBit i && !b.testBit i) := by
  simp only [difference, Nat.testBit_xor, Nat.testBit_land]
  cases a.testBit i <;> cases b.testBit i <;> decide

private def next (c a b d e : ℕ) : ℕ :=
  let parity := a ^^^ b ^^^ d ^^^ e
  let two := (a &&& b) ||| (d &&& e) ||| ((a ||| b) &&& (d ||| e))
  difference parity two ||| difference (difference two parity) c |||
    difference c (a ||| b ||| d ||| e)

private lemma next_spec (c a b d e i : ℕ) :
    (!(next c a b d e).testBit i) =
      Nat.testBit 541 ((!c.testBit i).toNat + 2 *
        ((!a.testBit i).toNat + (!b.testBit i).toNat +
         (!d.testBit i).toNat + (!e.testBit i).toNat)) := by
  simp only [next, testBit_difference, Nat.testBit_lor, Nat.testBit_land, Nat.testBit_xor]
  cases c.testBit i <;> cases a.testBit i <;> cases b.testBit i <;>
    cases d.testBit i <;> cases e.testBit i <;> decide

private def index (x y : ℕ) : ℕ := x + 433 * y

private def board : ℕ → ℕ
  | 0 => 2 ^ index 216 216
  | t + 1 =>
    let b := board t
    next b (b >>> 1) (b <<< 1) (b >>> 433) (b <<< 433)

private lemma first_step (x y : ℤ) :
    cell 541 1 x y = !(decide (x = 0 ∧ y = 0)) := by
  by_cases h : 0 < |x| + |y|
  · rw [cell_background 0 x y (by simpa using h)]
    have hne : ¬ (x = 0 ∧ y = 0) := by
      rintro ⟨rfl, rfl⟩
      simp at h
    simp [hne]
  · have hx : x = 0 := by
      have := abs_nonneg y
      have : |x| = 0 := le_antisymm (by omega) (abs_nonneg x)
      exact abs_eq_zero.mp this
    have hy : y = 0 := by
      have := abs_nonneg x
      have : |y| = 0 := le_antisymm (by omega) (abs_nonneg y)
      exact abs_eq_zero.mp this
    subst x
    subst y
    decide

private lemma board_spec (t x y : ℕ) (hx : t ≤ x) (hseam : x + t < 433) (hy : t ≤ y) :
    (!(board t).testBit (index x y)) = cell 541 (t + 1) ((x : ℤ) - 216) ((y : ℤ) - 216) := by
  induction t generalizing x y with
  | zero =>
    rw [board, Nat.testBit_two_pow, first_step]
    have hindex : index 216 216 = index x y ↔ (x : ℤ) - 216 = 0 ∧ (y : ℤ) - 216 = 0 := by
      unfold index
      omega
    by_cases h : index 216 216 = index x y
    · simp only [decide_eq_true h, decide_eq_true (hindex.mp h)]
    · simp only [decide_eq_false h, decide_eq_false (fun hxy => h (hindex.mpr hxy))]
  | succ t ih =>
    rw [board, next_spec, cell_succ]
    simp only [Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
      decide_eq_true (show 1 ≤ index x y by unfold index; omega),
      decide_eq_true (show 433 ≤ index x y by unfold index; omega), Bool.true_and]
    rw [show 1 + index x y = index (x + 1) y by unfold index; omega,
      show index x y - 1 = index (x - 1) y by unfold index; omega,
      show 433 + index x y = index x (y + 1) by unfold index; omega,
      show index x y - 433 = index x (y - 1) by unfold index; omega]
    rw [ih x y (by omega) (by omega) (by omega),
      ih (x + 1) y (by omega) (by omega) (by omega),
      ih (x - 1) y (by omega) (by omega) (by omega),
      ih x (y + 1) (by omega) (by omega) (by omega),
      ih x (y - 1) (by omega) (by omega) (by omega)]
    rw [show ((x + 1 : ℕ) : ℤ) - 216 = (x : ℤ) - 216 + 1 by omega,
      show ((x - 1 : ℕ) : ℤ) - 216 = (x : ℤ) - 216 - 1 by omega,
      show ((y + 1 : ℕ) : ℤ) - 216 = (y : ℤ) - 216 + 1 by omega,
      show ((y - 1 : ℕ) : ℤ) - 216 = (y : ℤ) - 216 - 1 by omega]

private def value (t x y : ℕ) : Bool := !(board (t - 1)).testBit (index (216 + x) (216 + y))

private lemma value_spec (t x y : ℕ) (ht : 1 ≤ t) (hx : x + t ≤ 217) (hy : t ≤ 217) :
    value t x y = cell 541 t (x : ℤ) (y : ℤ) := by
  unfold value
  rw [board_spec (t - 1) (216 + x) (216 + y) (by omega) (by omega) (by omega)]
  congr 1 <;> omega

private lemma value_axis (t x : ℕ) (ht : 1 ≤ t) (hx : x + t ≤ 217) :
    value t x 0 = cell 541 t (-(x : ℤ)) 0 := by
  rw [cell_neg_fst]
  simpa using value_spec t x 0 ht hx (by omega)

private def axisBlock (t start length : ℕ) : ℕ :=
  (board (t - 1) >>> index (216 + start) 216) &&& (2 ^ length - 1)

private lemma axisBlock_bit (t start length i : ℕ) (hi : i < length) :
    (axisBlock t start length).testBit i = !(value t (start + i) 0) := by
  simp only [axisBlock, value, Nat.testBit_land, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true, Bool.not_not]
  congr 1
  unfold index
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 40000 in
private theorem axisCheck :
    ∀ t : Fin 104, 30 ≤ t.val →
      axisBlock (t.val + 4) 0 14 = axisBlock t.val 0 14 ∧
      axisBlock (t.val + 4) 14 (t.val - 9) = axisBlock t.val 10 (t.val - 9) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 40000 in
private theorem initialStripCheck :
    (∀ (x : Fin 12) (y : Fin 6), value 104 x.val y.val =
      Nat.testBit 38670320681349892004762190609873926347521366966156266901396490554489933392218142495763787350370236596091086311282380 (x.val + 16 * y.val)) ∧
    (∀ (x : Fin 84) (y : Fin 6), 12 ≤ x.val → value 104 x.val y.val =
      Nat.testBit 74295188225020415089080004725 (x.val % 4 + 4 * y.val)) ∧
    (∀ (u : Fin 22) (y : Fin 14), (y.val ≤ 5 → u.val ≤ 20) →
      (6 ≤ y.val → u.val + y.val ≤ 26) → value 104 (104 - u.val) y.val =
      Nat.testBit 178396057115178988571422695724553743351033940539859320677422809407704288917455604985798131175593892268774949768517278614741524962296289169095180166615231271685914862345324778813140367985885688945799567000244046507964279515926257943611623433026761887529047423901318588611211137224710295035789382378867164180548233370047734424720469013133082594494476051403448216613073284710053478192524841714074790222281308459734892337693093356871783731461538900677073245048336718296218632262117380059203863694990240107672345358806128768205132454729727874153 (u.val + 32 * y.val)) := by
  decide +kernel

end OMA.Rule541FiniteAxis

open OMA.Rule541FiniteAxis in
theorem OMA.solution : OMA.R_oeis_a282986_R1_H1_R1.H2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht ht'
    obtain ⟨hNear, hFar⟩ := axisCheck ⟨t, ht'⟩ ht
    constructor
    · intro j hj
      rw [← value_axis (t + 4) j (by omega) (by omega),
        ← value_axis t j (by omega) (by omega)]
      have h := congrArg (fun b : ℕ => b.testBit j) hNear
      simpa only [axisBlock_bit _ _ _ _ hj, Nat.zero_add, Bool.not_inj_iff] using h
    · intro j hj hj'
      rw [← value_axis (t + 4) j (by omega) (by omega),
        ← value_axis t (j - 4) (by omega) (by omega)]
      have h := congrArg (fun b : ℕ => b.testBit (j - 14)) hFar
      have hi : j - 14 < t - 9 := by omega
      simpa only [axisBlock_bit _ _ _ _ hi, show 14 + (j - 14) = j by omega,
        show 10 + (j - 14) = j - 4 by omega, Bool.not_inj_iff] using h
  · intro x y hy hx
    rw [← value_spec 104 x y (by omega) (by omega) (by omega)]
    exact initialStripCheck.1 ⟨x, by omega⟩ ⟨y, by omega⟩
  · intro x y hy hx hx'
    rw [← value_spec 104 x y (by omega) (by omega) (by omega)]
    exact initialStripCheck.2.1 ⟨x, by omega⟩ ⟨y, by omega⟩ hx
  · intro u y hy hTip hTriangle
    have hu : u < 22 := by
      by_cases h : y ≤ 5
      · have := hTip h
        omega
      · have := hTriangle (by omega)
        omega
    rw [← value_spec 104 (104 - u) y (by omega) (by omega) (by omega)]
    exact initialStripCheck.2.2 ⟨u, hu⟩ ⟨y, by omega⟩ hTip hTriangle
