import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Abel


/-! Finite cyclic models. No division by two and no restriction on characteristic. -/
namespace Orbit.Circulant

variable {I A : Type*} [AddCommGroup I] [Fintype I] [CommRing A]

def form (b : I → A) (x y : I → A) : A :=
  ∑ i, ∑ j, x i * y j * b (j - i)

variable (b : I → A)

theorem left (x y z : I → A) : form b (x + y) z = form b x z + form b y z := by
  simp only [form, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem right (x y z : I → A) : form b x (y + z) = form b x y + form b x z := by
  simp only [form, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem cocycle (x y z : I → A) :
    form b x y + form b (x + y) z = form b y z + form b x (y + z) := by
  rw [left, right]
  abel

def rotate (k : I) (x : I → A) : I → A := fun i => x (i - k)

theorem invariant (k : I) (x y : I → A) :
    form b (rotate k x) (rotate k y) = form b x y := by
  let sub : I ≃ I := ⟨fun i => i-k, fun i => i+k, fun i => sub_add_cancel i k, fun i => add_sub_cancel_right i k⟩
  unfold form
  refine Fintype.sum_equiv sub _ _ ?_
  intro i
  refine Fintype.sum_equiv sub _ _ ?_
  intro j
  change x (i-k) * y (j-k) * b (j-i) = x (i-k) * y (j-k) * b (j-k-(i-k))
  rw [show j-k-(i-k)=j-i by abel]

abbrev Base (I A : Type*) := A × (I → A)

def prod (s t : Base I A) : Base I A :=
  (s.1 + t.1 + form b s.2 t.2, s.2 + t.2)

def inv (s : Base I A) : Base I A :=
  (-s.1 + form b s.2 s.2, -s.2)

theorem assoc (r s t : Base I A) :
    prod b (prod b r s) t = prod b r (prod b s t) := by
  simp only [prod, left, right]
  exact Prod.ext (by dsimp; abel) (by dsimp; abel)

theorem inverse (s : Base I A) : prod b (inv b s) s = 0 := by
  have n : form b (-s.2) s.2 = -form b s.2 s.2 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← left, neg_add_cancel]
    simp [form]
  simp only [prod, inv, n, neg_add_cancel]
  exact Prod.ext (by change -s.1 + form b s.2 s.2 + s.1 + -form b s.2 s.2 = 0; abel) rfl

def shift (k : I) (s : Base I A) : Base I A := (s.1, rotate k s.2)

theorem shift_prod (k : I) (s t : Base I A) :
    shift k (prod b s t) = prod b (shift k s) (shift k t) := by
  simp only [prod, shift, invariant]
  rfl

omit [Fintype I] [CommRing A] in
theorem shift_shift (k l : I) (s : Base I A) :
    shift k (shift l s) = shift (k + l) s := by
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  change s.2 (i-k-l) = s.2 (i-(k+l))
  rw [sub_sub]

def times (s t : Base I A × I) : Base I A × I :=
  (prod b s.1 (shift s.2 t.1), s.2+t.2)

theorem times_assoc (r s t : Base I A × I) :
    times b (times b r s) t = times b r (times b s t) := by
  simp only [times, shift_prod, shift_shift, assoc, add_assoc]

theorem times_id (s : Base I A × I) : times b s 0 = s := by
  have z (i : I) : shift i (0 : Base I A) = 0 := rfl
  have f (x : I → A) : form b x 0 = 0 := by simp [form]
  change (prod b s.1 (shift s.2 0), s.2+0) = _
  rw [z, add_zero]
  simp [prod, f]

theorem id_times (s : Base I A × I) : times b 0 s = s := by
  have z (x : Base I A) : shift 0 x = x := by
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    change x.2 (i-0) = x.2 i
    rw [sub_zero]
  have f (x : I → A) : form b 0 x = 0 := by simp [form]
  change (prod b 0 (shift 0 s.1), 0+s.2) = _
  rw [z, zero_add]
  simp [prod, f]

theorem times_inverse (s : Base I A × I) :
    times b (shift (-s.2) (inv b s.1), -s.2) s = 0 := by
  change (prod b (shift (-s.2) (inv b s.1)) (shift (-s.2) s.1), -s.2+s.2) = _
  rw [← shift_prod, inverse, neg_add_cancel]
  rfl

variable [DecidableEq I]

def unitAt (i : I) : I → A := fun j => if j = i then 1 else 0

theorem on_units (i j : I) : form b (unitAt i) (unitAt j) = b (j-i) := by
  classical
  simp [form, unitAt, ite_mul, mul_ite]

theorem signed (i j : I) :
    prod b (0, unitAt i) (0, unitAt j) =
      prod b (b (j-i) - b (i-j), 0) (prod b (0, unitAt j) (0, unitAt i)) := by
  have z (x : I → A) : form b 0 x = 0 := by simp [form]
  simp only [prod, on_units, z, zero_add, add_zero, sub_add_cancel]
  rw [add_comm (unitAt i : I → A) (unitAt j)]

end Orbit.Circulant