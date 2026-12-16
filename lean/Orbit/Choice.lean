import Orbit.Gates
import Mathlib.Data.Nat.ModEq

namespace Orbit

/-- Two different endpoints in a finite list force an adjacent change. -/
theorem first_jump {α : Type*} (u : ℕ → α) (k : ℕ) (h : u 0 ≠ u k) :
    ∃ i < k, u i ≠ u (i+1) := by
  induction k with
  | zero => exact (h rfl).elim
  | succ k ih =>
    by_cases t : u k = u (k+1)
    · obtain ⟨i, hi, hne⟩ := ih (fun eq => h (eq.trans t))
      exact ⟨i, Nat.lt_succ_of_lt hi, hne⟩
    · exact ⟨k, Nat.lt_succ_self _, t⟩

variable {G : Type*} [Group G] [Fintype G]

theorem reduce_order (z : G) (m : ℕ) :
    z ^ m = z ^ (m % Fintype.card G) := by
  calc
    z ^ m = z ^ (m % Fintype.card G + Fintype.card G * (m / Fintype.card G)) := by
      rw [Nat.mod_add_div]
    _ = z ^ (m % Fintype.card G) := by rw [pow_add, pow_mul, pow_card_eq_one, one_pow, mul_one]

/-- The adjusted images are read at one fixed precision, the order of the table. -/
def residual (z : G) (x : ℕ → G) (b : ℕ → ℕ → ℕ) (i s : ℕ) : G :=
  x i * (z ^ b i s)⁻¹

theorem residual_stable (z : G) (x : ℕ → G) (b : ℕ → ℕ → ℕ)
    (i s t : ℕ) (eq : b i s ≡ b i t [MOD Fintype.card G]) :
    residual z x b i s = residual z x b i t := by
  unfold residual
  rw [reduce_order z (b i s), reduce_order z (b i t)]
  exact congrArg (fun m : ℕ => x i * (z ^ m)⁻¹) eq

/-- Even aliases removed far beyond the inspected stage have equal neighbors. -/
theorem equal_if_removed (z : G) (x : ℕ → G) (b : ℕ → ℕ → ℕ)
    (i s : ℕ) (v : G)
    (later : Fintype.card G ≤ s)
    (eq : ∀ j, b j s ≡ b j (Fintype.card G) [MOD Fintype.card G])
    (relation : residual z x b i s = residual z x b (i+1) s * v ^ D s) :
    residual z x b i (Fintype.card G) = residual z x b (i+1) (Fintype.card G) := by
  have kill : v ^ D s = 1 := factorial_kills v (by omega : Fintype.card G ≤ s + 2)
  rw [kill, mul_one] at relation
  rw [← residual_stable z x b i _ _ (eq i), ← residual_stable z x b (i+1) _ _ (eq (i+1))]
  exact relation

/-- One finite image recovers a genuine choice. The assumptions give only the
terminal vanishing, residue coherence and the relations for removed indices. -/
theorem recover_choice (z : G) (x : ℕ → G) (b : ℕ → ℕ → ℕ)
    (E : ℕ → Prop) (start : x 0 = z) (visible : z ≠ 1)
    (finish : x (Fintype.card G) = 1)
    (zero : b 0 (Fintype.card G) = 0)
    (far : Fintype.card G ∣ b (Fintype.card G) (Fintype.card G))
    (stable : ∀ s ≥ Fintype.card G, ∀ j, b j s ≡ b j (Fintype.card G) [MOD Fintype.card G])
    (rule : ∀ i < Fintype.card G, ¬E i → ∃ s ≥ Fintype.card G, ∃ v : G,
        residual z x b i s = residual z x b (i+1) s * v ^ D s) :
    ∃ i < Fintype.card G,
      residual z x b i (Fintype.card G) ≠ residual z x b (i+1) (Fintype.card G) ∧ E i := by
  let k := Fintype.card G
  let u := fun i => residual z x b i k
  have hstart : u 0 = z := by simp [u, residual, k, zero, start]
  obtain ⟨r, hr⟩ := far
  have hfinish : u k = 1 := by
    simp only [u, residual, k, finish, hr, pow_mul, pow_card_eq_one, one_pow, inv_one, mul_one]
  have different : u 0 ≠ u k := by rw [hstart, hfinish]; exact visible
  obtain ⟨i, hi, hne⟩ := first_jump u k different
  refine ⟨i,hi,hne,?_⟩
  by_contra off
  obtain ⟨s, hs, v, hv⟩ := rule i hi off
  exact hne (equal_if_removed z x b i s v hs (stable s hs) hv)

/-- Adding a unit step at a surviving index changes exactly one difference. -/
theorem step_away (i k : ℕ) (h : i ≠ k) :
    (if i ≤ k then (1 : ℤ) else 0) = (if i + 1 ≤ k then 1 else 0) := by
  split_ifs <;> omega

theorem step_here (k : ℕ) :
    (if k ≤ k then (1 : ℤ) else 0) - (if k + 1 ≤ k then 1 else 0) = 1 := by
  simp

end Orbit
