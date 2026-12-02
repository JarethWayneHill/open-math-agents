import OMAReductions.R_arxiv_2608_27058_R1

namespace OMA.R_arxiv_2608_27058_R1_H3_R2

open OMA.S_arxiv_2608_27058 (zigzag)

/-- From index two onward the sequence along the mod-p period is affine modulo
p². Expressing the slope as a difference via addition keeps the statement in ℕ. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    let D := Nat.lcm (p - 1) 4
    ∀ n : ℕ, 2 ≤ n → ∀ j : ℕ,
      zigzag (n + j * D) + j * zigzag n ≡
        zigzag n + j * zigzag (n + D) [MOD p ^ 2]

/-- The remaining obstruction is a mixed p³/mod-p test, restricted to indices
passing one affine congruence involving only two starter evaluations mod p². -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    let D := Nat.lcm (p - 1) 4
    ∀ a : ℕ, 1 ≤ a → a ≤ D →
      p ∣ zigzag a → p ∣ zigzag (a + 1) → p ∣ zigzag (a + 2) →
      ∀ j : ℕ, a + j * D < 3 + p ^ 2 * D →
        (j * zigzag (a + 1) ≡ zigzag (a + 1) + j * zigzag (a + 1 + D) [MOD p ^ 2]) →
        ¬ (p ^ 3 ∣ zigzag (a + j * D) ∧ p ∣ zigzag (a + j * D + 2))

theorem main : H1 → H2 → OMA.R_arxiv_2608_27058_R1.H3 := by
  intro hAffine hResidual p hp hp2
  dsimp only
  intro a ha haD h₀ h₁ h₂ j hj
  rintro ⟨h₃, h₄, h₅⟩
  have haff := hAffine p hp hp2 (a + 1) (by omega) j
  have hind : a + 1 + j * Nat.lcm (p - 1) 4 = a + j * Nat.lcm (p - 1) 4 + 1 := by omega
  rw [hind] at haff
  have hz := Nat.modEq_zero_iff_dvd.mpr h₄
  have hlin := (Nat.ModEq.add_right (j * zigzag (a + 1)) hz).symm.trans haff
  exact hResidual p hp hp2 a ha haD h₀ h₁ h₂ j hj (by simpa only [Nat.zero_add] using hlin) ⟨h₃, h₅⟩

end OMA.R_arxiv_2608_27058_R1_H3_R2
