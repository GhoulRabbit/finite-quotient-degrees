import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorial.Basic

namespace Orbit

/-- No distant factorial, of either sign, can be mistaken for a requested
positive distance. The use of p^B as an auxiliary cutoff is deliberately crude. -/
theorem separate_factorials (p B : ℕ) (hp : 2 ≤ p) :
    ∃ r : ℕ, 2 * B < p^r ∧
    ∀ d : ℕ, 0 < d → d ≤ B → ∀ j : ℕ,
      (j.factorial ≡ d [MOD p^r] → j.factorial = d) ∧
      ¬ (p^r ∣ j.factorial + d) := by
  let m := p^B
  have hm : B < m := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp _)
  let r := 2 * B + m.factorial
  have hr : r < p^r := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp _)
  have br : B ≤ r := by unfold r; omega
  have big : 2*B + m.factorial < p^r := hr
  refine ⟨r, by omega, ?_⟩
  intro d hd hdb j
  rcases le_total m j with hj | hj
  · have div : m ∣ j.factorial := Nat.dvd_factorial (by omega) hj
    have grow : m ∣ p^r := Nat.pow_dvd_pow p br
    have bad : ¬ m ∣ d := fun h => (not_le.mpr (hdb.trans_lt hm)) (Nat.le_of_dvd hd h)
    constructor
    · intro eq
      exact (bad ((eq.dvd_iff grow).mp div)).elim
    · intro eq
      exact bad ((Nat.dvd_add_iff_right div).mpr (grow.trans eq))
  · have hj' := Nat.factorial_le hj
    constructor
    · intro eq
      exact eq.eq_of_lt_of_lt (by omega) (by omega)
    · intro eq
      have too := Nat.le_of_dvd (show 0 < j.factorial + d by omega) eq
      omega

end Orbit