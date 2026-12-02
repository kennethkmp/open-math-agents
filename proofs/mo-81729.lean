import OMAStatements.S_mo_81729

-- A composite number congruent to 3 modulo 4 has four distinct divisors:
-- 1, two complementary factors, and the number itself.
private theorem divisor_criterion (m : ℕ) (hm : m % 4 = 3) :
    m.divisors.card ≤ 3 ↔ m.Prime := by
  constructor
  · intro hc
    by_contra hp
    obtain ⟨a, b, ha, hb, rfl⟩ :=
      (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ m)).mp hp
    have hab : a ≠ b := by
      intro e
      rw [← e, Nat.mul_mod] at hm
      have := Nat.mod_lt a (by decide : 0 < 4)
      interval_cases a % 4 <;> norm_num at hm
    have hn : a * b ≠ 0 := by omega
    have h₁ : 1 ≠ a := by rintro rfl; simp at hb
    have h₂ : 1 ≠ b := by rintro rfl; simp at ha
    apply hc.not_gt
    refine Finset.three_lt_card_iff.mpr
      ⟨1, a, b, a * b, ?_, ?_, ?_, ?_, h₁, h₂, by omega, hab, ha.ne, hb.ne⟩ <;>
      simp [Nat.mem_divisors, hn]
  · intro hp
    rw [hp.divisors]
    exact Finset.card_le_two.trans (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_81729.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  apply divisor_criterion
  have : 0 < 2 ^ k := by positivity
  norm_num [pow_add]
  omega
