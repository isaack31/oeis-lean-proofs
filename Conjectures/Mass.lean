import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Support
import Conjectures.Third

/-! Explicit bounds on signs of integer polynomials via the sum
of absolute coefficients. -/
namespace HT.Stable
open Polynomial Finset

noncomputable def mass (p : Polynomial ℤ) : ℕ := ∑ i ∈ p.support, (p.coeff i).natAbs

private theorem mass_over {p : Polynomial ℤ} {s : Finset ℕ} (h : p.support ⊆ s) :
    mass p = ∑ i ∈ s, (p.coeff i).natAbs := by
  refine sum_subset h fun i _ hi => ?_
  simp [not_not.mp (mt Polynomial.mem_support_iff.mpr hi)]

theorem mass_add (p q : Polynomial ℤ) : mass (p + q) ≤ mass p + mass q := by
  rw [mass_over Polynomial.support_add,
    mass_over (show p.support ⊆ p.support ∪ q.support from subset_union_left),
    mass_over (show q.support ⊆ p.support ∪ q.support from subset_union_right),
    ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add]; exact Int.natAbs_add_le _ _

theorem mass_sub (p q : Polynomial ℤ) : mass (p - q) ≤ mass p + mass q := by
  rw [sub_eq_add_neg]
  simpa only [mass, support_neg, coeff_neg, Int.natAbs_neg] using mass_add p (-q)

@[simp] theorem mass_monomial (i : ℕ) (a : ℤ) :
    mass (monomial i a) = a.natAbs := by
  by_cases h : a = 0
  · simp [mass, h]
  · simp [mass, support_monomial i h]

@[simp] theorem mass_C (a : ℤ) : mass (C a) = a.natAbs := by
  simpa using mass_monomial 0 a

@[simp] theorem mass_Xpow (k : ℕ) : mass ((X : Polynomial ℤ)^k) = 1 := by
  simp [mass, support_X_pow (one_ne_zero : (1 : ℤ) ≠ 0)]

theorem mass_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    mass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (mass_add _ _).trans (Nat.add_le_add_left ih _)

theorem mass_mul (p q : Polynomial ℤ) : mass (p * q) ≤ mass p * mass q := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow, q.as_sum_support_C_mul_X_pow, sum_mul]
  unfold mass
  rw [sum_mul]
  refine (mass_sum _ _).trans (sum_le_sum fun i _ => ?_)
  rw [mul_sum, mul_sum]
  refine (mass_sum _ _).trans (sum_le_sum fun j _ => ?_)
  rw [C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial, monomial_mul_monomial,
    mass_monomial, Int.natAbs_mul]

private theorem abs_sum_le (s : Finset ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem partial_eval {p : Polynomial ℤ} {s : Finset ℕ} (d k r : ℕ)
    (hd : 1 ≤ d) (hs : s ⊆ p.support) (hk : ∀ i ∈ s, i+r ≤ k) :
    (∑ i ∈ s, p.coeff i * (d : ℤ)^i).natAbs * d^r ≤ mass p * d^k := by
  refine (Nat.mul_le_mul_right _ (abs_sum_le s _)).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_right (d^k)
    (sum_le_sum_of_subset (f := fun i => (p.coeff i).natAbs) hs))
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, mul_assoc, ← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (hk i hi))

theorem eval_bound (p : Polynomial ℤ) (d k : ℕ) (hd : 1 ≤ d) (hk : p.natDegree ≤ k) :
    (p.eval (d:ℤ)).natAbs ≤ mass p * d^k := by
  rw [eval_eq_sum, sum_def]
  simpa only [pow_zero, mul_one] using
    partial_eval (p := p) d k 0 hd (Finset.Subset.refl _)
      (fun i hi => (le_natDegree_of_mem_supp i hi).trans hk)

/-- The leading term need not be a unit. A guaranteed margin c lets
us divide the required bound on d by c. -/
theorem eval_tail {p : Polynomial ℤ} {d c : ℕ} (hp : p ≠ 0) (hd : mass p < c*d) :
    (p.eval (d:ℤ) - p.leadingCoeff * (↑(d^p.natDegree) : ℤ)).natAbs < c*d^p.natDegree := by
  let s := p.support.erase p.natDegree
  have pos : 0 < d := by by_contra! h; rw [show d = 0 by omega, mul_zero] at hd; omega
  have eq : p.eval (d:ℤ) - p.leadingCoeff * (↑(d^p.natDegree) : ℤ) =
      ∑ i ∈ s, p.coeff i * (d : ℤ)^i := by
    rw [sub_eq_iff_eq_add, eval_eq_sum, sum_def, Int.natCast_pow]
    exact (sum_erase_add p.support (fun i => p.coeff i * (d:ℤ)^i)
      (natDegree_mem_support_of_nonzero hp)).symm
  rw [eq]
  have b := partial_eval (p := p) d p.natDegree 1 pos
    (erase_subset p.natDegree p.support) (fun i hi =>
      (le_natDegree_of_mem_supp i (mem_erase.mp hi).2).lt_of_ne (mem_erase.mp hi).1)
  have e := b.trans_lt (Nat.mul_lt_mul_of_pos_right hd (Nat.pow_pos pos))
  rw [pow_one, mul_right_comm c] at e
  exact Nat.lt_of_mul_lt_mul_right e

theorem eval_pos_of_margin {p : Polynomial ℤ} {d c : ℕ} (hp : p ≠ 0)
    (margin : (c:ℤ) ≤ p.leadingCoeff) (hd : mass p < c*d) :
    0 < p.eval (d:ℤ) := by
  have h := eval_tail hp hd
  have t := mul_le_mul_of_nonneg_right margin
    (show (0:ℤ) ≤ ↑(d^p.natDegree) by omega)
  rw [← Nat.cast_mul] at t
  omega

theorem eval_sign {p : Polynomial ℤ} {d : ℕ} (hp : p ≠ 0) (hd : mass p < d) :
    (0 < p.eval (d:ℤ) ↔ 0 < p.leadingCoeff) ∧ p.eval (d:ℤ) ≠ 0 := by
  have small := eval_tail (c := 1) hp (by simpa only [one_mul] using hd)
  rw [one_mul] at small
  rcases (leadingCoeff_ne_zero.mpr hp).lt_or_gt with neg | pos'
  · have t := mul_le_mul_of_nonneg_right (show p.leadingCoeff ≤ -1 by omega)
      (show (0 : ℤ) ≤ ↑(d^p.natDegree) by omega)
    rw [neg_one_mul] at t
    omega
  · have t := mul_le_mul_of_nonneg_right (show 1 ≤ p.leadingCoeff by omega)
      (show (0 : ℤ) ≤ ↑(d^p.natDegree) by omega)
    rw [one_mul] at t
    omega

end HT.Stable
