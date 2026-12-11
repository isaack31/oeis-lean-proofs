import Conjectures.Permanent
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.GroupTheory.Perm.Fin

/-! From the permutation definition in Mathlib to the column recurrence. -/
namespace HT
open Matrix Equiv Finset

/-- Only the first row is shifted by t. At t = 0 this is precisely
the upper Hessenberg–Toeplitz matrix with subdiagonal b and row a. -/
def shifted (n b : ℕ) (a : Seq) (t : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j =>
    if i.val = 0 then a (j.val+t)
    else if i.val ≤ j.val then a (j.val-i.val)
    else if i.val = j.val+1 then b else 0

def ht (n b : ℕ) (a : Seq) : Matrix (Fin n) (Fin n) ℕ := shifted n b a 0

def minor0 {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℕ) (i : Fin (n+1)) :
    Matrix (Fin n) (Fin n) ℕ :=
  M.submatrix (fun j => Equiv.swap 0 i j.succ) Fin.succ

theorem laplace {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℕ) :
    M.permanent = ∑ i : Fin (n+1), M i 0 * (minor0 M i).permanent := by
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.permanent, mul_sum, Fin.prod_univ_succ,
    Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ,
    minor0, Matrix.submatrix_apply]

theorem minorFirst (n b : ℕ) (a : Seq) (t : ℕ) :
    minor0 (shifted (n+1) b a t) 0 = shifted n b a 0 := by
  ext i j
  simp only [minor0, Matrix.submatrix_apply, Equiv.swap_self, Equiv.refl_apply,
    shifted, Matrix.of_apply, Fin.val_succ, Nat.succ_ne_zero, if_false]
  split_ifs <;> first | rfl | contradiction | omega | (apply congrArg a; omega)

theorem minorSecond (n b : ℕ) (a : Seq) (t : ℕ) :
    minor0 (shifted (n+2) b a t) (Fin.succ 0) = shifted (n+1) b a (t+1) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [minor0, Matrix.submatrix_apply, Equiv.swap_apply_right,
      shifted, Matrix.of_apply, Fin.val_succ, Fin.val_zero, if_true]
    exact congrArg a (by omega)
  · have h : Equiv.swap (0 : Fin (n+2)) (Fin.succ 0) i.succ.succ = i.succ.succ := by
      rw [Equiv.swap_apply_def, if_neg (Fin.succ_ne_zero _),
        if_neg (by intro e; exact Fin.succ_ne_zero i (Fin.succ_injective _ e))]
    simp only [minor0, Matrix.submatrix_apply, h, shifted, Matrix.of_apply, Fin.val_succ, Nat.succ_ne_zero, if_false]
    split_ifs <;> first | rfl | contradiction | omega | (apply congrArg a; omega)

theorem matrixStep (n b : ℕ) (a : Seq) (t : ℕ) :
    (shifted (n+2) b a t).permanent =
    a t * (shifted (n+1) b a 0).permanent +
    b * (shifted (n+1) b a (t+1)).permanent := by
  rw [laplace, Fin.sum_univ_succ, Fin.sum_univ_succ, minorFirst, minorSecond]
  have z (i : Fin n) : shifted (n+2) b a t i.succ.succ 0 = 0 := by
    simp [shifted]
  have r : shifted (n+2) b a t 0 0 = a t := by simp [shifted]
  have s : shifted (n+2) b a t (Fin.succ 0) 0 = b := by simp [shifted]
  simp only [r, s, z, zero_mul, sum_const_zero, add_zero]

theorem column (n b : ℕ) (a : Seq) (t : ℕ) :
    b^t * (shifted (n+1) b a t).permanent = col (W b a) n t := by
  induction n generalizing t with
  | zero =>
    rw [laplace]
    simp [Matrix.permanent_isEmpty, shifted, col, W]
  | succ n ih =>
    rw [matrixStep, col]
    change _ = col (W b a) n (t+1) + W b a t * col (W b a) n 0
    rw [← ih, ← ih, pow_succ, pow_zero]
    unfold W
    ring

theorem formula (n b : ℕ) (a : Seq) :
    (ht n b a).permanent = perm (W b a) n := by
  cases n with
  | zero => exact Matrix.permanent_isEmpty
  | succ n => simpa [ht, perm] using column n b a 0

/-- OEIS A403328 = A403267 for every n ≥ 7, with Matrix.permanent. -/
theorem maximumPermanent (n : ℕ) (hn : 7 ≤ n) :
    Valid n (n+1) (best n) ∧ ∀ b a, Valid n b a →
      (ht n b a).permanent ≤ (ht n (n+1) (best n)).permanent := by
  refine ⟨legal n, fun b a v => ?_⟩
  rw [formula, formula]
  exact maximum n b a hn v

/-- All assignments whose subdiagonal is at most n lose by more than
H_(n−1)/34, hence by more than n^n/34. -/
theorem permanentGap (n b : ℕ) (a : Seq) (hn : 9 ≤ n) (v : Valid n b a) (hb : b ≤ n) :
    n^n ≤ H (B n) (A n) (n-1) ∧
    H (B n) (A n) (n-1) <
      34 * ((ht n (n+1) (best n)).permanent - (ht n b a).permanent) := by
  refine ⟨Hlower n (by omega), ?_⟩
  rw [formula, formula]
  change H (B n) (A n) (n-1) < 34 * (perm (A n) n - perm (W b a) n)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  have : perm (W b a) (m+2) ≤ perm (B (m+2)) (m+2) := lowerCase v hb
  have := bigGap m hn
  rw [show m+2-1 = m+1 by omega]
  omega

theorem permanentMargin (n b : ℕ) (a : Seq) (hn : 9 ≤ n) (v : Valid n b a) (hb : b ≤ n) :
    (ht n b a).permanent + n^n / 34 < (ht n (n+1) (best n)).permanent := by
  obtain ⟨lo, hi⟩ := permanentGap n b a hn v hb
  omega

#print axioms maximumPermanent
end HT
