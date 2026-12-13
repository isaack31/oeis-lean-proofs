import Conjectures.Mass
import Conjectures.RankKernel
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Integer polynomials in the subdiagonal d = n+1. Dividing the block
of order j by d^j would give the equivalent polynomial in z = 1/d.
Keeping the powers here avoids any division or approximation. -/
namespace HT.Stable
open Polynomial Finset
noncomputable section

def block : ℕ → Polynomial ℤ
  | 0 => 1
  | j+1 => ∑ i ∈ range (j+1), X^i * (X-C ((i:ℤ)+1)) * block (j-i)
termination_by j => j
decreasing_by omega

def square (j : ℕ) : Polynomial ℤ :=
  ∑ i ∈ range (j+1), block i * block (j-i)

def cost (k : ℕ) (f : Seq) : Polynomial ℤ :=
  ∑ j ∈ range k, X^(k-1-j) * (C ((j:ℤ)+1-f j) * square j)

theorem block_eval {n j : ℕ} (hj : j ≤ n) :
    (block j).eval ((n:ℤ)+1) = (perm (A n) j : ℤ) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp [block]
    | succ j =>
      rw [block, expansion, conv, eval_finset_sum, Nat.cast_sum]
      refine sum_congr rfl fun i hi => ?_
      have t := mem_range.mp hi
      simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_C,
        ih (j-i) (by omega) (by omega), A, W, best, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_add, Nat.cast_one, Nat.cast_sub (show i ≤ n by omega)]
      ring

theorem square_eval {n j : ℕ} (hj : j ≤ n) :
    (square j).eval ((n:ℤ)+1) = (H (A n) (A n) j : ℤ) := by
  rw [square, eval_finset_sum, H, conv, Nat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  have t := mem_range.mp hi
  rw [eval_mul, block_eval (by omega : i ≤ n), block_eval (by omega : j-i ≤ n),
    Nat.cast_mul]

theorem cost_eval (n k : ℕ) (f : Seq) (hn : 1 ≤ n) (fit : 2*k ≤ n+1) :
    lossAt n k f = ((n:ℤ)+1)^(n-k) * (cost k f).eval ((n:ℤ)+1) := by
  rw [lossIdentity n k f hn fit, cost, eval_finset_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have t := mem_range.mp hj
  rw [eval_mul, eval_pow, eval_X, eval_mul, eval_C, square_eval (by omega : j ≤ n),
    ← mul_assoc, ← pow_add, show n-k+(k-1-j)=n-1-j by omega, mul_assoc]

theorem block_zero (j : ℕ) : (block j).eval 0 = (-1:ℤ)^j := by
  induction j with
  | zero => simp [block]
  | succ j ih =>
    rw [block, eval_finset_sum, sum_eq_single 0]
    · simp [ih, pow_succ]
    · intro i _ ne
      simp [zero_pow ne]
    · simp

theorem square_zero (j : ℕ) :
    (square j).eval 0 = ((j:ℤ)+1)*(-1:ℤ)^j := by
  rw [square, eval_finset_sum]
  have e : ∀ i ∈ range (j+1), (block i * block (j-i)).eval 0 = (-1:ℤ)^j := by
    intro i hi
    have := mem_range.mp hi
    rw [eval_mul, block_zero, block_zero, ← pow_add, show i+(j-i)=j by omega]
  rw [sum_congr rfl e]
  simp

theorem cost_succ (k : ℕ) (f : Seq) :
    cost (k+1) f = X * cost k f + C ((k:ℤ)+1-f k) * square k := by
  rw [cost, cost, sum_range_succ, mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [← mul_assoc X, ← pow_succ', show k-1-j+1=k-j by omega]

/-- Successively reading the constant coefficients recovers the full suffix. -/
theorem cost_injective {k : ℕ} {a b : Seq} (eq : cost k a = cost k b) :
    ∀ j < k, a j = b j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [cost_succ, cost_succ] at eq
    have e := congrArg (Polynomial.eval (0:ℤ)) eq
    simp only [eval_add, eval_mul, eval_X, zero_mul, zero_add, eval_C, square_zero] at e
    have hk : a k = b k := by
      have nz : ((k:ℤ)+1)*(-1:ℤ)^k ≠ 0 :=
        mul_ne_zero (by omega) (pow_ne_zero _ (by decide))
      have := mul_right_cancel₀ nz e
      omega
    rw [hk] at eq
    have p := ih (mul_left_cancel₀ X_ne_zero (add_right_cancel eq))
    intro j hj
    rcases (by omega : j < k ∨ j = k) with l | rfl
    · exact p j l
    · exact hk

theorem degreeSum {s : Finset ℕ} {f : ℕ → Polynomial ℤ} {k : ℕ}
    (h : ∀ i ∈ s, (f i).natDegree ≤ k) : (∑ i ∈ s, f i).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  rw [finset_sum_coeff]
  exact sum_eq_zero fun i hi => coeff_eq_zero_of_natDegree_lt ((h i hi).trans_lt hm)

theorem block_deg (j : ℕ) : (block j).natDegree ≤ j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp [block]
    | succ j =>
      rw [block]
      apply degreeSum
      intro i hi
      have := mem_range.mp hi
      refine natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le
        (ih (j-i) (by omega))).trans ?_)
      rw [natDegree_X_pow, natDegree_X_sub_C]
      omega

theorem square_deg (j : ℕ) : (square j).natDegree ≤ j := by
  apply degreeSum
  intro i hi
  have := mem_range.mp hi
  exact natDegree_mul_le.trans ((Nat.add_le_add (block_deg _) (block_deg _)).trans (by omega))

theorem cost_deg (k : ℕ) (f : Seq) : (cost k f).natDegree ≤ k-1 := by
  apply degreeSum
  intro j hj
  have := mem_range.mp hj
  refine natDegree_mul_le.trans ((Nat.add_le_add (natDegree_X_pow _).le
    (natDegree_mul_le.trans (Nat.add_le_add (natDegree_C _).le (square_deg j)))).trans ?_)
  omega

theorem block_top (j : ℕ) :
    (block (j+1)).coeff (j+1) = ∑ i ∈ range (j+1), (block i).coeff i := by
  rw [block, finset_sum_coeff, ← sum_range_reflect (fun i => (block i).coeff i)]
  refine sum_congr rfl fun i hi => ?_
  have t := mem_range.mp hi
  have p := coeff_mul_add_eq_of_natDegree_le (f := (X:Polynomial ℤ)^i)
    (g := X-C ((i:ℤ)+1)) (natDegree_X_pow i).le (natDegree_X_sub_C _).le
  have q := coeff_mul_add_eq_of_natDegree_le
    (natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow i).le
      (natDegree_X_sub_C ((i:ℤ)+1)).le)) (block_deg (j-i))
  rw [show i+1+(j-i)=j+1 by omega, p] at q
  rw [q, Nat.add_sub_cancel]
  simp [coeff_one]

theorem block_power (j : ℕ) : (block (j+1)).coeff (j+1) = (2:ℤ)^j := by
  induction j with
  | zero => simp [block, coeff_one]
  | succ j ih =>
    rw [block_top (j+1), sum_range_succ, ← block_top, ih, pow_succ]
    ring

theorem square_top (j : ℕ) :
    (square (j+2)).coeff (j+2) = ((j:ℤ)+5)*2^j := by
  have h : (square (j+2)).coeff (j+2) =
      ∑ i ∈ range (j+2+1), (block i).coeff i * (block (j+2-i)).coeff (j+2-i) := by
    rw [square, finset_sum_coeff]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    have q := coeff_mul_add_eq_of_natDegree_le (block_deg i) (block_deg (j+2-i))
    rw [show i+(j+2-i)=j+2 by omega] at q
    exact q
  rw [h, sum_range_succ, sum_range_succ']
  have middle : (∑ i ∈ range (j+1), (block (i+1)).coeff (i+1) *
      (block (j+2-(i+1))).coeff (j+2-(i+1))) = (↑j+1:ℤ)*2^j := by
    calc
      _ = ∑ _i ∈ range (j+1), (2:ℤ)^j := by
        refine sum_congr rfl fun i hi => ?_
        have := mem_range.mp hi
        rw [show j+2-(i+1)=j-i+1 by omega, block_power, block_power, ← pow_add,
          show i+(j-i)=j by omega]
      _ = _ := by simp
  rw [middle]
  simp only [Nat.sub_zero, Nat.sub_self, block_power (j+1), show block 0 = 1 by rw [block],
    coeff_one_zero, pow_succ]
  ring

theorem squareSum (m : ℕ) (hm : 2 ≤ m) :
    (∑ i ∈ range m, (square i).coeff i) = ((m:ℤ)+1)*2^(m-2) := by
  induction m, hm using Nat.le_induction with
  | base =>
    norm_num [square, sum_range_succ, block, coeff_sub, coeff_X, coeff_one]
  | succ m hm ih =>
    have h := square_top (m-2)
    rw [Nat.sub_add_cancel hm] at h
    rw [sum_range_succ, ih, h, show m+1-2=m-2+1 by omega, pow_succ,
      Nat.cast_sub hm, Nat.cast_add]
    norm_num
    ring

theorem cost_top {L m : ℕ} (hm : 2 ≤ m) (ml : m ≤ L) (σ : Equiv.Perm (Fin m)) :
    (cost L (word σ)).coeff (L-1) ≤ ((m:ℤ)-1)*((m:ℤ)+1)*2^(m-2) := by
  rw [cost, finset_sum_coeff]
  have term (j : ℕ) (hj : j < L) :
      (X^(L-1-j) * (C ((j:ℤ)+1-word σ j) * square j)).coeff (L-1) =
        ((j:ℤ)+1-word σ j)*(square j).coeff j := by
    have e := coeff_X_pow_mul (C ((j:ℤ)+1-word σ j) * square j) (L-1-j) j
    rw [show j+(L-1-j)=L-1 by omega, coeff_C_mul] at e
    exact e
  rw [← sum_subset (s₁ := range m) (s₂ := range L) (range_mono ml)]
  · rw [mul_assoc, ← squareSum m hm, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h := mem_range.mp hi
    rw [term i (by omega)]
    have nonneg : 0 ≤ (square i).coeff i := by
      by_cases t : 2 ≤ i
      · have a := square_top (i-2)
        rw [Nat.sub_add_cancel t] at a
        rw [a]
        positivity
      · interval_cases i <;> norm_num [square, block, sum_range_succ, coeff_sub, coeff_X, coeff_one]
    have := (wordShape σ).1 i h
    exact mul_le_mul_of_nonneg_right (by omega) nonneg
  · intro j hj out
    rw [term j (mem_range.mp hj), word, dif_neg (mt mem_range.mpr out)]
    simp

end
end HT.Stable
