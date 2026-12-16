import Orbit.Slope
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace Orbit

/-- Index zero holds the constant coefficient. The other coefficients can
repeat, according to any schedule of positions. -/
def partialDigit (p : ℕ) (c : ℕ → ℤ) : ℕ → ℤ
| 0 => c 0
| k+1 => partialDigit p c k + c (k+1) * (↑(p ^ ((k+1)^2)) : ℤ)

theorem partial_bound (p M : ℕ) (c : ℕ → ℤ) (hc : ∀ j, (c j).natAbs ≤ M) (k : ℕ) :
    (partialDigit p c k).natAbs ≤ M * digitSum p k := by
  induction k with
  | zero => simpa [partialDigit, digitSum] using hc 0
  | succ k ih =>
    rw [partialDigit, digitSum, mul_add]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ih ?_)
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ (hc _)

theorem partial_zero (p M : ℕ) (hp : 2 ≤ p) (c : ℕ → ℤ)
    (hc : ∀ j, (c j).natAbs ≤ M) (k : ℕ) (h : M ≤ k)
    (dv : (↑(p^((k+1)^2)) : ℤ) ∣ partialDigit p c k) :
    partialDigit p c k = 0 := by
  have hs : k < p^k := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp _)
  have hm := h.trans_lt hs
  have pos : 0 < p := by omega
  obtain ⟨lo,hi⟩ := digit_bounds p hp k
  have small : (partialDigit p c k).natAbs < p ^ ((k+1)^2) := by
    calc
      _ ≤ M * digitSum p k := partial_bound p M c hc k
      _ < p^k * digitSum p k := Nat.mul_lt_mul_of_pos_right hm (by omega)
      _ ≤ p^k * (p^k * p^(k^2)) :=
        Nat.mul_le_mul_left _ (hi.trans (Nat.mul_le_mul_right _ hs))
      _ = p^(k+(k+k^2)) := by rw [← pow_add, ← pow_add]
      _ ≤ p^((k+1)^2) := Nat.pow_le_pow_right pos (by rw [show (k+1)^2=k^2+2*k+1 by ring]; omega)
  by_contra bad
  have big := Nat.le_of_dvd (Int.natAbs_pos.mpr bad) (Int.natAbs_dvd_natAbs.mpr dv)
  rw [Int.natAbs_natCast] at big
  omega

theorem partial_stable (p : ℕ) (c : ℕ → ℤ) (k n : ℕ) (kn : k ≤ n) :
    (↑(p ^ ((k+1)^2)) : ℤ) ∣ partialDigit p c n - partialDigit p c k := by
  induction n, kn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [partialDigit, add_sub_right_comm]
    refine Int.dvd_add ih (dvd_mul_of_dvd_right ?_ _)
    exact Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p (Nat.pow_le_pow_left (Nat.succ_le_succ h) _))

theorem earlier_zero (p M K : ℕ) (hp : 2 ≤ p) (c : ℕ → ℤ)
    (hc : ∀ j, (c j).natAbs ≤ M)
    (dv : (↑(p^((K+1)^2)) : ℤ) ∣ partialDigit p c K)
    (k : ℕ) (h : M ≤ k) (hk : k ≤ K) : partialDigit p c k = 0 := by
  have decrease : (↑(p ^ ((k+1)^2)) : ℤ) ∣ (↑(p ^ ((K+1)^2)) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p (Nat.pow_le_pow_left (Nat.succ_le_succ hk) _))
  have d := Int.dvd_sub (decrease.trans dv) (partial_stable p c k K hk)
  rw [sub_sub_cancel] at d
  exact partial_zero p M hp c hc k h d

/-- One nonzero coefficient in the interval (M,K] guarantees detection at
the explicit precision (K+1)^2. -/
theorem sparse_witness (p M K : ℕ) (hp : 2 ≤ p) (c : ℕ → ℤ)
    (hc : ∀ j, (c j).natAbs ≤ M)
    (hit : ∃ j, M < j ∧ j ≤ K ∧ c j ≠ 0) :
    ¬ (↑(p^((K+1)^2)) : ℤ) ∣ partialDigit p c K := by
  intro dv
  obtain ⟨j, h₁, h₂, ne⟩ := hit
  cases j with
  | zero => omega
  | succ i =>
    have prev := earlier_zero p M K hp c hc dv i (by omega) (by omega)
    have cur := earlier_zero p M K hp c hc dv (i+1) (by omega) h₂
    rw [partialDigit, prev, zero_add] at cur
    have pos : 0 < p := by omega
    exact (mul_ne_zero ne (by positivity)) cur


/-- The next positive integer of 2-adic valuation i is within the next 2^(i+1) slots. -/
theorem next_position (M i : ℕ) :
    ∃ j, M < j ∧ j ≤ M + 2^(i+1) ∧ padicValNat 2 j = i := by
  let x := 2 ^ i
  let q := (M+x) / (2*x)
  have xpos : 0 < x := by dsimp [x]; positivity
  have low : (2*x)*q ≤ M+x := Nat.mul_div_le _ _
  have high : M+x < (2*x)*q+2*x := by
    have e := Nat.mod_add_div (M+x) (2*x)
    have r := Nat.mod_lt (M+x) (show 0 < 2*x by omega)
    dsimp only [q]
    omega
  refine ⟨2^i*(2*q+1), ?_, ?_, ?_⟩
  · rw [show 2^i*(2*q+1) = (2*x)*q+x by dsimp [x]; ring]
    omega
  · rw [show 2^i*(2*q+1) = (2*x)*q+x by dsimp [x]; ring, pow_succ]
    change (2*x)*q+x ≤ M+x*2
    omega
  · have ho : ¬ 2 ∣ (2*q+1) := by omega
    rw [padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd ho, add_zero]

def digitOrder : ℕ → ℕ
| 0 => 0
| j+1 => 1 + padicValNat 2 (j+1)

theorem digit_position (M r i : ℕ) (h : i + 1 ≤ r) :
    ∃ j, M < j ∧ j ≤ M + 2^r ∧ digitOrder j = i+1 := by
  obtain ⟨j,lo,hi,eq⟩ := next_position M i
  refine ⟨j, lo, hi.trans (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < 2) h) M), ?_⟩
  cases j with
  | zero => omega
  | succ j => rw [digitOrder, eq, Nat.add_comm]

/-- The constant coefficient and the zero coefficients outside the finite list are
included. The power is chosen independently of the active step position. -/
theorem ordered_precision (p M r : ℕ) (hp : 2 ≤ p) (a : ℕ → ℤ)
    (hc : ∀ i, (a i).natAbs ≤ M) (tail : ∀ i, r < i → a i = 0) (ne : ∃ i, a i ≠ 0) :
    ¬ (↑(p ^ ((M + 2^r + 1)^2)) : ℤ) ∣ partialDigit p (a ∘ digitOrder) (M+2^r) := by
  by_cases pos : ∃ i, a (i+1) ≠ 0
  · obtain ⟨i, hi⟩ := pos
    have hr : i+1 ≤ r := le_of_not_gt fun h => hi (tail _ h)
    obtain ⟨j, h₁, h₂, h₃⟩ := digit_position M r i hr
    exact sparse_witness p M _ hp _ (fun j => hc _) ⟨j,h₁,h₂,by simpa only [Function.comp_apply, h₃] using hi⟩
  · push_neg at pos
    have constant (k : ℕ) : partialDigit p (a ∘ digitOrder) k = a 0 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [partialDigit, ih, Function.comp_apply, digitOrder, add_comm 1, pos, zero_mul, add_zero]
    intro div
    have zero := partial_zero p M hp (a ∘ digitOrder) (fun j => hc _) (M+2^r) (Nat.le_add_right _ _) div
    rw [constant] at zero
    obtain ⟨i,h⟩ := ne
    cases i with
    | zero => exact h zero
    | succ i => exact h (pos i)

def prefixInt (a : ℕ → ℤ) : ℕ → ℤ
| 0 => a 0
| k+1 => prefixInt a k + a (k+1)

def weight (a : ℕ → ℤ) : ℕ → ℕ
| 0 => (a 0).natAbs
| k+1 => weight a k + (a (k+1)).natAbs

theorem prefix_bound (a : ℕ → ℤ) (k : ℕ) :
    (prefixInt a k).natAbs ≤ weight a k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [prefixInt, weight]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right ih _)

theorem weight_mono (a : ℕ → ℤ) (k r : ℕ) (h : k ≤ r) :
    weight a k ≤ weight a r := by
  induction r,h using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ r _ ih => rw [weight]; exact ih.trans (Nat.le_add_right _ _)

theorem weight_entry (a : ℕ → ℤ) (r i : ℕ) (h : i ≤ r) :
    (a i).natAbs ≤ weight a r := by
  apply le_trans _ (weight_mono a i r h)
  cases i with
  | zero => exact Nat.le_refl _
  | succ i => rw [weight]; exact Nat.le_add_left _ _

def afterStep (a : ℕ → ℤ) (r b : ℕ) : ℕ → ℤ
| 0 => prefixInt a (min r b)
| i+1 => a (i+1)

/-- The single exponent in Section 3.3 works simultaneously for all steps b. -/
theorem step_precision (p r : ℕ) (hp : 2 ≤ p) (a : ℕ → ℤ)
    (tail : ∀ i, r < i → a i = 0) (ne : ∃ i, a i ≠ 0) (b : ℕ) :
    ¬ (↑(p ^ ((weight a r + 2^r + 1)^2)) : ℤ) ∣
      partialDigit p (afterStep a r b ∘ digitOrder) (weight a r+2^r) := by
  apply ordered_precision p _ r hp
  · intro i
    cases i with
    | zero => exact (prefix_bound a _).trans (weight_mono a _ _ (min_le_left _ _))
    | succ i =>
      rw [afterStep]
      by_cases h : i+1 ≤ r
      · exact weight_entry a _ _ h
      · rw [tail _ (Nat.lt_of_not_ge h)]; simp
  · intro i hi
    cases i with
    | zero => omega
    | succ i => exact tail _ hi
  · by_cases pos : ∃ i, a (i+1) ≠ 0
    · obtain ⟨i,h⟩ := pos
      exact ⟨i+1,h⟩
    · push_neg at pos
      have all (k : ℕ) : prefixInt a k = a 0 := by
        induction k with
        | zero => rfl
        | succ k ih => rw [prefixInt, ih, pos, add_zero]
      obtain ⟨i,h⟩ := ne
      cases i with
      | zero => exact ⟨0, by rw [afterStep, all]; exact h⟩
      | succ i => exact False.elim (h (pos i))

end Orbit
