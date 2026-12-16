import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Orbit

def digitSum (p : ℕ) : ℕ → ℕ
| 0 => 1
| k+1 => digitSum p k + p ^ ((k+1)^2)

theorem digit_bounds (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    k < digitSum p k ∧ digitSum p k ≤ (k+1) * p ^ (k^2) := by
  induction k with
  | zero => simp [digitSum]
  | succ k ih =>
    have pos : 0 < p := by omega
    have hpow : 0 < p ^ ((k+1)^2) := pow_pos pos _
    have hk : k^2 ≤ (k+1)^2 := by rw [show (k+1)^2=k^2+2*k+1 by ring]; omega
    have hl := ih.2.trans (Nat.mul_le_mul_left (k+1) (Nat.pow_le_pow_right pos hk))
    rw [digitSum]
    constructor
    · omega
    · rw [Nat.succ_mul]
      exact Nat.add_le_add_right hl _

theorem stable_digit (p k n : ℕ) (hk : k ≤ n) :
    digitSum p k ≡ digitSum p n [MOD p^((k+1)^2)] := by
  induction n, hk using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ n h ih =>
    refine ih.trans ?_
    rw [digitSum, Nat.modEq_iff_dvd' (Nat.le_add_right ..), Nat.add_sub_cancel_left]
    exact Nat.pow_dvd_pow p (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)

theorem affine_witness (p : ℕ) (hp : 2 ≤ p) (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0)
    (k : ℕ) (hk : a.natAbs + b.natAbs ≤ k) :
    ¬ (↑(p ^ ((k+1)^2)) : ℤ) ∣ a * (digitSum p k : ℤ) + b := by
  have pos : 0 < p := by omega
  obtain ⟨lo,hi⟩ := digit_bounds p hp k
  have hn : a * (digitSum p k : ℤ) + b ≠ 0 := by
    intro eq
    by_cases az : a = 0
    · simp [az] at eq
      exact h.elim (fun x => x az) (fun x => x eq)
    · have z : a * (digitSum p k : ℤ) = -b := eq_neg_of_add_eq_zero_left eq
      have he := congrArg Int.natAbs z
      rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] at he
      have e := Nat.le_mul_of_pos_left (digitSum p k) (Int.natAbs_pos.mpr az)
      omega
  have hs : k < p^k := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp _)
  have top : k+1 ≤ p^k := hs
  have small : (a * (digitSum p k : ℤ) + b).natAbs < p ^ ((k+1)^2) := by
    refine lt_of_le_of_lt (Int.natAbs_add_le _ _) ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    calc
      _ ≤ a.natAbs * digitSum p k + b.natAbs * digitSum p k :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
      _ = (a.natAbs+b.natAbs)*digitSum p k := (add_mul ..).symm
      _ < p^k * digitSum p k := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hk hs) (by omega)
      _ ≤ p^k * (p^k * p^(k^2)) :=
        Nat.mul_le_mul_left _ (hi.trans (Nat.mul_le_mul_right _ top))
      _ = p^(k+(k+k^2)) := by rw [← pow_add, ← pow_add]
      _ ≤ p^((k+1)^2) := Nat.pow_le_pow_right pos (by rw [show (k+1)^2=k^2+2*k+1 by ring]; omega)
  intro divides
  have contra := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr divides)
  rw [Int.natAbs_natCast] at contra
  omega

theorem protected_residue (p : ℕ) (hp : 2 ≤ p) (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0)
    (k n N : ℕ) (hk : a.natAbs + b.natAbs ≤ k) (hn : k ≤ n)
    (congr : digitSum p n ≡ N [MOD p^((k+1)^2)]) :
    ¬ (↑(p ^ ((k+1)^2)) : ℤ) ∣ a * (N : ℤ) + b := by
  intro bad
  have eq := (stable_digit p k n hn).trans congr
  have lift := ((Int.natCast_modEq_iff.mpr eq).mul_left a).add_right b
  have div := Int.modEq_iff_dvd.mp lift
  apply affine_witness p hp a b h k hk
  obtain ⟨u, hu⟩ := bad
  obtain ⟨v, hv⟩ := div
  refine ⟨u - v, ?_⟩
  rw [mul_sub, ← hu, ← hv, sub_sub_cancel]

end Orbit