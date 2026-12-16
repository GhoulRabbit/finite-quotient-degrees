import Orbit.Gates
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Commute

namespace Orbit
/-! A row records a finite oracle computation. The enumerations and the reductions
themselves belong to the paper. Here we prove the two stopping criteria, in
particular when the first changed answer arrives after the target event. -/
def Cut (pos injury : ℕ → Prop) (k : ℕ) :=
  (∀ s, pos s → k < s) ∧ (∀ t, injury t → k < t)

theorem sound_cut (pos injury : ℕ → Prop) (k : ℕ)
    (trace : ∀ s, pos s → ∃ t, injury t)
    (cost : ∀ s t, pos s → injury t → min s t + 2 < k)
    (clean : Cut pos injury k) : ¬∃ s, pos s := by
  rintro ⟨s, hs⟩
  obtain ⟨t, ht⟩ := trace s hs
  have h := cost s t hs ht
  have h₁ := clean.1 s hs
  have h₂ := clean.2 t ht
  omega

/-- Finite certificates in the two-triple construction yield an exact
negative criterion, including the possibility of unused rows. -/
theorem negative_test
    (pos used : ℕ → Prop) (injury : ℕ → ℕ → Prop) (bound : ℕ → ℕ)
    (trace : ∀ r, used r → ∀ s, pos s → ∃ t, injury r t)
    (cost : ∀ r, used r → ∀ s t, pos s → injury r t → min s t + 2 < bound r)
    (stable : (¬∃ s, pos s) → ∃ r, used r ∧ ∀ t, ¬injury r t) :
    (¬∃ s, pos s) ↔ ∃ r, used r ∧ Cut pos (injury r) (bound r) := by
  constructor
  · intro h
    obtain ⟨r, hr, hfree⟩ := stable h
    exact ⟨r, hr, fun s hs => (h ⟨s,hs⟩).elim, fun t ht => (hfree t ht).elim⟩
  · rintro ⟨r, hr, hc⟩
    exact sound_cut pos (injury r) (bound r) (trace r hr) (cost r hr) hc

/-- An entry smaller than the observable finite bound would already be visible.
The only remaining markers are trivial in the finite quotient. -/
theorem negative_separator {G : Type*} [Group G] [Fintype G]
    (pos : ℕ → Prop) (z y v : G) (Y : ℕ → G) (N : ℕ → ℕ)
    (nz : z ≠ 1) (active : ∀ s, pos s →
      z = y ^ N s * v ^ D s ∨ ∃ i, z = Y i ^ N s * v ^ D s)
    (early : ∀ s ≤ Fintype.card G, ¬pos s)
    (zero : y = 1) (small : ∀ i < Fintype.card G, Y i = 1)
    (far : ∀ i, Fintype.card G ≤ i → Y i = 1) : ¬∃ s, pos s := by
  rintro ⟨s, hs⟩
  have h := no_hidden_marker z y v Y (N s) s nz small far zero (active s hs)
  exact early s (by omega) hs

/-- A single assignment remains valid when a positive stage arrives late.
The third coordinate allows an independent pure h test. -/
theorem valid_even_late {R : Type*} [CommRing R] (s t N : ℕ) (theta v h : R)
    (late : t ≤ s) (slope : (N : R) = theta) (kill : (D s : R) = 0) :
    (D (min s t) : R) * N * v + (D s : R) * h = (D t : R) * theta * v := by
  rw [min_eq_right late, slope, kill, zero_mul, add_zero]

/-- Why the large coefficient on the third coordinate permits a finite test
for every possible cancellation in the word problem. -/
theorem cancellation_window (a c : ℤ) (s : ℕ)
    (nz : a ≠ 0) (eq : a * (D s : ℤ) + c = 0) : s ≤ c.natAbs := by
  have hd : s ≤ D s := by
    exact (Nat.le_add_right s 2).trans (Nat.self_le_factorial (s+2))
  have hc : c = -(a * (D s : ℤ)) := by omega
  rw [hc, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
  exact hd.trans (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr nz))

end Orbit