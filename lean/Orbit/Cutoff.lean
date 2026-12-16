import Orbit.Gates
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.ModEq

namespace Orbit

/-- Using e alone as the stage cutoff would fail for the second power of 5. -/
theorem short_cutoff_fails : ¬ (5 : ℕ)^2 ∣ D 6 := by decide

theorem factorial_power (p : ℕ) (hp : 0 < p) (e : ℕ) :
    p^e ∣ (p*e).factorial := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ', Nat.mul_succ]
    have hn : 0 < p*e+p := by omega
    have aux : p ∣ p*e+p := Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_refl _)
    generalize h : p*e+p = n at hn aux ⊢
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.factorial_succ]
      have le : p * e ≤ n := by omega
      exact Nat.mul_dvd_mul aux (ih.trans (Nat.factorial_dvd_factorial le))

theorem late_factorial (p e s : ℕ) (hp : 0 < p) (late : p*e ≤ s) :
    p^e ∣ D s :=
  (factorial_power p hp e).trans (Nat.factorial_dvd_factorial (late.trans (Nat.le_add_right s 2)))

theorem compatible_tail (p e s t N T : ℕ) (hp : 0 < p) (late : max (p*e) t ≤ s)
    (slope : N ≡ T [MOD p^e]) (v h : ℕ) :
    D (min s t)*N*v + D s*h ≡ D t*T*v [MOD p^e] := by
  have a : p*e ≤ s := (le_max_left ..).trans late
  have b : t ≤ s := (le_max_right ..).trans late
  have kill : D s ≡ 0 [MOD p^e] := Nat.modEq_zero_iff_dvd.mpr (late_factorial p e s hp a)
  rw [min_eq_right b]
  have eq := ((slope.mul_left (D t)).mul_right v).add (kill.mul_right h)
  simpa only [zero_mul,add_zero] using eq

end Orbit