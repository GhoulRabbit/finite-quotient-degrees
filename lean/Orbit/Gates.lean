import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Factorial.Basic

/-! Algebraic steps in the reductions. All ordinals used below are stages in ℕ. -/
namespace Orbit

variable {G : Type*} [Group G]

/-- A root of a mover also moves the point. -/
theorem root_moves {α : Type*} [MulAction G α] (y : G) (n : ℕ) (i : α)
    (moved : (y ^ n) • i ≠ i) : y • i ≠ i := by
  intro fix
  apply moved
  clear moved
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, fix, ih]

theorem read_marker {α : Type*} [MulAction G α] (P : Prop)
    (z y : G) (i : α) (mz : z • i ≠ i)
    (off : ¬P → y = 1) (on : P → ∃ n : ℕ, z = y ^ n) :
    y • i ≠ i ↔ P := by
  constructor
  · intro my
    by_contra no
    exact my (by rw [off no, one_smul])
  · intro yes
    obtain ⟨n, hn⟩ := on yes
    rw [hn] at mz
    exact root_moves y n i mz

variable [Fintype G]

theorem factorial_kills (x : G) {j : ℕ} (h : Fintype.card G ≤ j) :
    x ^ j.factorial = 1 := by
  obtain ⟨k, he⟩ := Nat.dvd_factorial Fintype.card_pos h
  rw [he, pow_mul, pow_card_eq_one, one_pow]

def D (k : ℕ) : ℕ := (k + 2).factorial

theorem far_marker (a t : G) {j : ℕ} (hj : Fintype.card G ≤ j) :
    let b := t ^ j.factorial * a * (t ^ j.factorial)⁻¹
    a * b * a⁻¹ * b⁻¹ = 1 := by
  simp [factorial_kills t hj, mul_assoc]

theorem detects_one (z y v : G) (N s : ℕ)
    (nz : z ≠ 1) (link : z = y ^ N * v ^ D s)
    (late : Fintype.card G ≤ s + 2) : y ≠ 1 := by
  intro trivial
  apply nz
  rw [link, trivial, one_pow, one_mul]
  exact factorial_kills v late

/-- If the visible finite pattern is all zero, no late positive stage is possible. -/
theorem no_hidden_marker (z y v : G) (Y : ℕ → G) (N s : ℕ)
    (nz : z ≠ 1) (small : ∀ i < Fintype.card G, Y i = 1)
    (far : ∀ i, Fintype.card G ≤ i → Y i = 1)
    (zero : y = 1)
    (link : z = y ^ N * v ^ D s ∨ ∃ i, z = Y i ^ N * v ^ D s) :
    s + 2 < Fintype.card G := by
  by_contra! le
  rcases link with fixed | ⟨i, varying⟩
  · exact detects_one z y v N s nz fixed le zero
  · apply detects_one z (Y i) v N s nz varying le
    rcases lt_or_ge i (Fintype.card G) with less | ge
    · exact small i less
    · exact far i ge

theorem bound_reads_min (u v h : G) (N s t : ℕ)
    (nz : u ≠ 1)
    (link : u = v ^ (D (min s t) * N) * h ^ D s) :
    min s t + 2 < Fintype.card G := by
  by_contra! le
  have le' : Fintype.card G ≤ s + 2 := le.trans (Nat.add_le_add_right (min_le_left _ _) _)
  apply nz
  rw [link, pow_mul, D, D, factorial_kills v le, factorial_kills h le',
      one_pow, one_mul]

end Orbit