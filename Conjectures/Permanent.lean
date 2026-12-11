import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

open Finset

/-! Extremal upper Hessenberg–Toeplitz permanents in the composition
formulation of OEIS A403328. Index 0 denotes the main diagonal. -/
namespace HT
abbrev Seq := ℕ → ℕ
def tail (u : Seq) : Seq := fun i => u (i+1)
def conv (u v : Seq) (m : ℕ) := ∑ i ∈ range (m+1), u i * v (m-i)

theorem comm (u v : Seq) (m) : conv u v m = conv v u m := by
  unfold conv
  rw [← sum_range_reflect (fun i => u i * v (m-i))]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  simp only [Nat.add_sub_cancel, show m - (m-i) = i by omega, mul_comm]

@[simp] theorem conv_zero (u v : Seq) : conv u v 0 = u 0 * v 0 := by simp [conv]

theorem step (u v : Seq) (k) :
    conv u v (k+1) = conv (tail u) v k + u 0 * v (k+1) := by
  unfold conv
  rw [sum_range_succ']
  simp [tail]

theorem shift (u v : Seq) (k) :
    conv u v (k+1) = conv u (tail v) k + u (k+1) * v 0 := by
  rw [comm, step, comm (tail v), mul_comm (v 0)]

theorem distribute (u v w : Seq) (a k : ℕ) :
    conv (fun i => u i + a * v i) w k = conv u w k + a * conv v w k := by
  simp [conv, add_mul, mul_assoc, sum_add_distrib, mul_sum]

theorem assoc (u v w : Seq) (k) :
    conv (conv u v) w k = conv u (conv v w) k := by
  induction k generalizing u with
  | zero => simp [mul_assoc]
  | succ k ih =>
    have h : tail (conv u v) = fun i => conv (tail u) v i + u 0 * tail v i :=
      funext fun _ => step _ _ _
    rw [step, h, distribute, ih, step u, step v, conv_zero]
    ring

/-- col u k j is the convolution with the row starting at index j.
Structural recursion makes the finite end cases reducible in the kernel. -/
def col (u : Seq) : ℕ → Seq
  | 0 => u
  | k+1 => fun j => col u k (j+1) + u j * col u k 0

def perm (u : Seq) : Seq
  | 0 => 1
  | k+1 => col u k 0

@[simp] theorem empty (u : Seq) : perm u 0 = 1 := rfl
theorem expansion (u : Seq) (m) : perm u (m+1) = conv u (perm u) m := by
  suffices ∀ j, col u m j = conv (fun i => u (i+j)) (perm u) m from this 0
  induction m with
  | zero => intro j; simp [col]
  | succ k ih =>
    intro j
    simp only [col, step _ _ k, ih (j+1)]
    simp [perm]
    congr 1
    funext i
    exact congrArg u (show i + (j+1) = i+1+j by omega)

def W (b : ℕ) (a : Seq) : Seq := fun i => b^i * a i
def H (u v : Seq) : Seq := conv (perm u) (perm v)

@[simp] theorem hzero (u v : Seq) : H u v 0 = 1 := by simp [H]
theorem hstep (u v : Seq) (m) :
    H u v (m+1) = conv u (H u v) m + perm v (m+1) := by
  have t : tail (perm u) = conv u (perm u) := funext (expansion u)
  unfold H
  rw [step, t, assoc, empty, one_mul]

theorem hstep' (u v : Seq) (m) :
    H u v (m+1) = conv v (H u v) m + perm u (m+1) := by
  have e : H u v = H v u := funext (comm _ _)
  rw [e, hstep]

/-- Subtract the two expansions of H without truncated subtraction in ℕ. -/
theorem compare (u v : Seq) (m) (hc : conv u (H u v) m ≤ conv v (H u v) m) :
    perm u (m+1) ≤ perm v (m+1) := by
  have := hstep u v m
  have := hstep' u v m
  omega

/-- Discrete summation by parts with nonnegative decreasing weights. -/
theorem major (x y w : Seq) (m : ℕ)
    (pre : ∀ k ≤ m, ∑ i ∈ range k, x i ≤ ∑ i ∈ range k, y i)
    (dec : ∀ i j, i ≤ j → j < m → w j ≤ w i) :
    ∑ i ∈ range m, x i * w i ≤ ∑ i ∈ range m, y i * w i := by
  induction m generalizing w with
  | zero => simp
  | succ k ih =>
    have split (a : Seq) :
        (∑ i ∈ range (k+1), a i * w i) =
        (∑ i ∈ range k, a i * (w i - w k)) + (∑ i ∈ range (k+1), a i) * w k := by
      rw [sum_mul, sum_range_succ, sum_range_succ (fun i => a i * w k), ← add_assoc,
        ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_add, Nat.sub_add_cancel (dec i k (mem_range.mp hi).le (by omega))]
    rw [split x, split y]
    exact Nat.add_le_add (ih (fun i => w i - w k) (fun j hj => pre j (by omega))
      (fun i j a b => Nat.sub_le_sub_right (dec i j a (by omega)) _))
      (Nat.mul_le_mul_right _ (pre _ le_rfl))

/-- The k largest distinct integers at most N maximize the sum. -/
theorem topSum (a : Seq) (N k : ℕ) (hk : k ≤ N)
    (bd : ∀ i < k, a i ≤ N)
    (inj : ∀ i < k, ∀ j < k, a i = a j → i = j) :
    ∑ i ∈ range k, a i ≤ ∑ i ∈ range k, (N-i) := by
  let c := N-k
  let f := fun i => N-a i
  let g := fun j => k-j
  have t : ∑ i ∈ range k, g (f i) ≤ ∑ j ∈ range k, g j := by
    have e : Set.InjOn f (↑(range k)) := by
      intro i hi j hj hij
      have ai := bd i (mem_range.mp hi)
      have aj := bd j (mem_range.mp hj)
      exact inj i (mem_range.mp hi) j (mem_range.mp hj) (by unfold f at hij; omega)
    rw [← sum_image e]
    apply le_of_le_of_eq (sum_le_sum_of_subset (subset_union_left (s₂ := range k)))
    symm
    apply sum_subset subset_union_right
    intro i _ hi
    have := mt mem_range.mpr hi
    unfold g
    omega
  calc
    _ ≤ ∑ i ∈ range k, (c + g (f i)) := by
      refine sum_le_sum fun i hi => ?_
      have := bd i (mem_range.mp hi)
      unfold c g f
      omega
    _ ≤ ∑ i ∈ range k, (c + g i) := by rw [sum_add_distrib, sum_add_distrib]; omega
    _ = _ := by
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      unfold c g
      omega

/-- The subdiagonal and n row entries are distinct members of [1,n+1].
Values of a beyond the row are immaterial. -/
structure Valid (n b : ℕ) (a : Seq) : Prop where
  sub : 1 ≤ b ∧ b ≤ n+1
  bound : ∀ i < n, 1 ≤ a i ∧ a i ≤ n+1
  away : ∀ i < n, a i ≠ b
  inj : ∀ i < n, ∀ j < n, a i = a j → i = j

def best (n : ℕ) : Seq := fun i => n-i
def alt (n : ℕ) : Seq := fun i => n-i + if i=0 then 1 else 0
def A (n : ℕ) := W (n+1) (best n)
def B (n : ℕ) := W n (alt n)

theorem legal (n) : Valid n (n+1) (best n) := by
  constructor <;> (try unfold best) <;> intros <;> omega

/-- Bound each prefix by adjoining the subdiagonal as one more distinct value. -/
theorem withSub {n b k a} (v : Valid n b a) (hk : k ≤ n) :
    (∑ i ∈ range k, a i) + b ≤ (∑ i ∈ range k, (n-i)) + (n+1) := by
  let f : Seq := fun i => if i = k then b else a i
  have t := topSum f (n+1) (k+1) (by omega) (by
    intro i hi
    have := v.sub
    unfold f
    split
    · omega
    · exact (v.bound _ (by omega)).2) (by
    intro i hi j hj e
    unfold f at e
    split at e <;> split at e
    · omega
    · exact False.elim (v.away j (by omega) e.symm)
    · exact False.elim (v.away i (by omega) e)
    · exact v.inj _ (by omega) _ (by omega) e)
  rw [sum_range_succ, sum_range_succ' (fun i => n+1-i)] at t
  have h : ∑ i ∈ range k, f i = ∑ i ∈ range k, a i :=
    sum_congr rfl fun i hi => if_neg (mem_range.mp hi).ne
  rw [h] at t
  simpa [f] using t

def scaled (n b : ℕ) (a : Seq) : Seq := fun i => (if i=0 then n else b) * a i

/-- For b ≤ n, scale the first entry by n and each later entry by b.
The alternate row, scaled uniformly by n, dominates every prefix. -/
theorem otherPrefix {n b k a} (v : Valid n b a) (hb : b ≤ n) (hk : k ≤ n) :
    ∑ i ∈ range k, scaled n b a i ≤ ∑ i ∈ range k, n * alt n i := by
  match k with
  | 0 => simp
  | 1 =>
    have h := (v.bound 0 (by omega)).2
    simpa [scaled,alt] using Nat.mul_le_mul_left n h
  | j+2 =>
    let S := ∑ i ∈ range (j+2), (n-i)
    have hs : n+(n-1) ≤ S := by
      have t := sum_le_sum_of_subset (f := fun i => n-i)
        (range_mono (show 2 ≤ j+2 by omega))
      simpa [S, sum_range_succ] using t
    have e : (∑ i ∈ range (j+2), scaled n b a i) + b * a 0 =
        b * (∑ i ∈ range (j+2), a i) + n * a 0 := by
      rw [sum_range_succ', sum_range_succ' a]
      simp only [scaled, Nat.succ_ne_zero, if_false, if_true, mul_add, mul_sum]
      ring
    have d : (∑ i ∈ range (j+2), n * alt n i) = n * (S + 1) := by
      rw [← mul_sum, sum_range_succ']
      unfold S
      rw [sum_range_succ' (fun i => n-i) (j+1)]
      simp [alt,add_assoc]
    rw [d]
    have w : (∑ i ∈ range (j+2), a i) + b ≤ S + (n+1) := withSub v hk
    have h := (v.bound 0 (by omega)).2
    have h1 := Nat.mul_le_mul_left b w
    have h2 := Nat.mul_le_mul_left (n-b) h
    by_cases be : b = n
    · subst b; nlinarith
    · have h4 := Nat.mul_le_mul_left (n-b) (show n+b ≤ S by omega)
      have : n-b+b=n := by omega
      nlinarith [congrArg (fun x => x * a 0) this, congrArg (fun x => x * S) this,
        congrArg (fun x => x * (n+1)) this, congrArg (fun x => x * (n+b)) this]

theorem grows {u v : Seq} {d n : ℕ} (h0 : d ≤ u 0 + v 0)
    (p : ∀ i, 1 ≤ i → i < n → d * perm v i ≤ perm v (i+1)) :
    ∀ k < n, d * H u v k ≤ H u v (k+1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => simpa [hstep, expansion] using h0
    | succ k =>
      rw [hstep u v (k+1), shift, hstep u v k, mul_add]
      refine Nat.add_le_add (le_trans ?_ (Nat.le_add_right _ _)) (p _ (by omega) hk)
      unfold conv
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ (ih _ (by omega) (by omega))

theorem down {d n m : ℕ} {h : Seq} (hh : ∀ k < n, d*h k ≤ h (k+1)) (hm : m < n)
    (i j : ℕ) (hij : i ≤ j) (hj : j < m+1) :
    d^j * h (m-j) ≤ d^i * h (m-i) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    apply le_trans _ (ih (by omega))
    rw [pow_succ, mul_assoc]
    have t := hh (m-(j+1)) (by omega)
    rw [show m-(j+1)+1 = m-j by omega] at t
    exact Nat.mul_le_mul_left _ t

theorem agrow (n i : ℕ) (hi : 1 ≤ i) (hin : i < n) :
    (n+1)*perm (A n) i ≤ perm (A n) (i+1) := by
  cases i with
  | zero => omega
  | succ i =>
    rw [expansion _ (i+1), step, show A n 0 = n by simp [A,W,best],
      add_mul, one_mul, add_comm, add_le_add_iff_right]
    rw [expansion]
    apply sum_le_sum
    intro j hj
    have := mem_range.mp hj
    apply Nat.mul_le_mul_right
    simp only [A, W, tail, best, pow_succ, mul_assoc]
    apply Nat.mul_le_mul_left
    exact le_trans (show n-j ≤ n+1 by omega)
      (Nat.le_mul_of_pos_right _ (by omega))

theorem bgrow (n i : ℕ) : n*perm (B n) i ≤ perm (B n) (i+1) := by
  rw [expansion]
  cases i with
  | zero => simp [B,W,alt]
  | succ k =>
    rw [step, show B n 0 = n+1 by simp [B,W,alt]]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.le_succ n)) (Nat.le_add_left _ _)

theorem bestPrefix {n a} (v : Valid n (n+1) a) (k) (hk : k ≤ n) :
    ∑ i ∈ range k, a i ≤ ∑ i ∈ range k, best n i :=
  topSum a n k hk (by
    intro i hi
    have := v.bound i (by omega)
    have := v.away i (by omega)
    omega) (fun i hi j hj => v.inj i (by omega) j (by omega))

/-- If b = n + 1, the decreasing first row dominates any other row. -/
theorem topCase {m a} (v : Valid (m+1) (m+1+1) a) :
    perm (W (m+1+1) a) (m+1) ≤ perm (A (m+1)) (m+1) := by
  apply compare
  let h := H (W (m+1+1) a) (A (m+1))
  have g : ∀ k < m+1, (m+1+1) * h k ≤ h (k+1) := by
    refine grows ?_ (agrow (m+1))
    have := (v.bound 0 (by omega)).1
    simp [A, W, best]
    omega
  have t := major a (best (m+1)) (fun i => (m+1+1)^i * h (m-i)) (m+1)
    (bestPrefix v)
    (down g (show m < m+1 by omega))
  simpa only [conv, A, W, h, mul_assoc, mul_comm, mul_left_comm] using t

/-- Scale once for both the weak and strict comparisons with B. At the
last index the inequality is strict if n ≥ 3 and b < n, since H₀ = 1. -/
theorem lowerComparison {m b a} (v : Valid (m+1) b a) (hb : b ≤ m+1) :
    perm (W b a) (m+1) ≤ perm (B (m+1)) (m+1) ∧
    (3 ≤ m+1 → b < m+1 → perm (W b a) (m+1) < perm (B (m+1)) (m+1)) := by
  let n := m+1
  let h := H (W b a) (B n)
  have g : ∀ k < n, n * h k ≤ h (k+1) := by
    refine grows ?_ (fun i _ _ => bgrow n i)
    simp [W,B,alt]
    omega
  let left : Seq := fun i => n * (W b a i * h (m-i))
  let right : Seq := fun i => scaled n b a i * (n^i * h (m-i))
  have pointwise (i) (_ : i ∈ range n) : left i ≤ right i := by
    cases i with
    | zero => simp [left,right,W,scaled,mul_assoc]
    | succ i =>
      simp only [left,right,W,scaled,Nat.succ_ne_zero,if_false,pow_succ]
      have hp := Nat.pow_le_pow_left (show b ≤ n from hb) i
      calc
        _ ≤ n * ((n^i * b * a (i+1)) * h (m-(i+1))) := by gcongr
        _ = _ := by ring
  have bound : ∑ i ∈ range n, right i ≤ n * conv (B n) h m := by
    refine le_trans (major (scaled n b a) (fun i => n * alt n i)
      (fun i => n^i * h (m-i)) n (fun k hk => otherPrefix v hb hk)
      (down g (show m < n by unfold n; omega))) ?_
    exact le_of_eq (by simp only [conv,B,W,n,h,mul_sum,mul_assoc,mul_comm,mul_left_comm])
  have total : n * conv (W b a) h m = ∑ i ∈ range n, left i := by
    rw [conv,mul_sum]
  constructor
  · apply compare
    exact Nat.le_of_mul_le_mul_left (total.le.trans ((sum_le_sum pointwise).trans bound))
      (Nat.succ_pos m)
  · intro hn lt
    have last : left m < right m := by
      have hp : b^(m-1) < n^(m-1) := Nat.pow_lt_pow_left lt (by omega)
      have eq : ∀ x : ℕ, x^m = x^(m-1) * x := by
        intro x
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      simp only [left,right,scaled,if_neg (by omega : m ≠ 0),W,eq b,eq n,Nat.sub_self,
        h,hzero,mul_one]
      calc
        _ < n * (n^(m-1) * b * a m) :=
          Nat.mul_lt_mul_of_pos_left
            (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hp v.sub.1)
              (v.bound m (by omega)).1) (Nat.succ_pos m)
        _ = _ := by ring
    have strict := sum_lt_sum pointwise ⟨m,mem_range.mpr (Nat.lt_succ_self m),last⟩
    have gap := Nat.lt_of_mul_lt_mul_left (total.trans_lt (strict.trans_le bound))
    unfold h n at gap
    have := hstep (W b a) (B (m+1)) m
    have := hstep' (W b a) (B (m+1)) m
    omega

theorem lowerCase {m b a} (v : Valid (m+1) b a) (hb : b ≤ m+1) :
    perm (W b a) (m+1) ≤ perm (B (m+1)) (m+1) :=
  (lowerComparison v hb).1

/-- If the weights grow by a factor at most d, the permanent grows by a
factor at most u₀ + d. Both candidates satisfy u₀ + d = 2n. -/
theorem upperRatio (u : Seq) (d : ℕ) (hu : ∀ i, u (i+1) ≤ d * u i) (k) :
    perm u (k+1) ≤ (d+u 0)*perm u k := by
  rw [expansion]
  cases k with
  | zero => simp
  | succ k =>
    rw [step, add_mul]
    apply Nat.add_le_add_right
    rw [expansion]
    unfold conv
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (hu i)

theorem upperA (n i : ℕ) : perm (A n) (i+1) ≤ 2*n*perm (A n) i := by
  have ratio (j : ℕ) : A n (j+1) ≤ n*A n j := by
    simp only [A, W, best, pow_succ]
    rw [mul_assoc, mul_left_comm n]
    apply Nat.mul_le_mul_left
    by_cases h : j < n
    · have eq : n-j = (n-(j+1))+1 := by omega
      rw [eq, mul_add, add_mul]
      omega
    · simp [Nat.sub_eq_zero_of_le (by omega : n ≤ j+1)]
  simpa only [show A n 0 = n by simp [A,W,best], two_mul] using upperRatio (A n) n ratio i

theorem upperB (n i : ℕ) (hn : 1 ≤ n) : perm (B n) (i+1) ≤ 2*n*perm (B n) i := by
  have ratio (j : ℕ) : B n (j+1) ≤ (n-1)*B n j := by
    simp only [B, W, alt, pow_succ, Nat.succ_ne_zero, if_false, add_zero]
    rw [mul_assoc, mul_left_comm (n-1)]
    apply Nat.mul_le_mul_left
    by_cases h : j < n
    · have eq : n-j = (n-(j+1))+1 := by omega
      apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
      have en : n-1+1 = n := by omega
      rw [eq, mul_add, mul_one]
      have hmul := congrArg (fun x => x * (n-(j+1))) en
      simp only [add_mul,one_mul] at hmul
      omega
    · simp [Nat.sub_eq_zero_of_le (by omega : n ≤ j+1)]
  have eq : n-1+B n 0 = 2*n := by simp [B,W,alt]; omega
  rw [← eq]
  exact upperRatio (B n) (n-1) ratio i

def wt (p : Seq) : Seq := fun i => i * p i

theorem weighted (p q : Seq) (c : ℕ) (hp : ∀ i, p (i+1) ≤ c*p i) (m) :
    conv (wt p) q (m+1) ≤ c * (conv (wt p) q m + conv p q m) := by
  rw [step, show wt p 0 = 0 by simp [wt], zero_mul, add_zero]
  unfold conv
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [tail, wt]
  calc
    _ ≤ (i+1) * (c*p i) * q (m-i) := by gcongr; exact hp i
    _ = _ := by ring

theorem balance (p q : Seq) (m) :
    conv (wt p) q m + conv (wt q) p m = m * conv p q m := by
  rw [comm (wt q)]
  unfold conv
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have e := Nat.add_sub_of_le (mem_range_succ_iff.mp hi)
  unfold wt
  calc
    _ = (i+(m-i)) * (p i * q (m-i)) := by ring
    _ = _ := by rw [e]

/-- A bound for H at every index, keeping the factors that telescope. -/
theorem hgrowth (n k : ℕ) (hn : 1 ≤ n) :
    (k+1) * H (B n) (A n) (k+1) ≤ 2*n*(k+2) * H (B n) (A n) k := by
  let p := perm (B n)
  let q := perm (A n)
  have w := Nat.add_le_add (weighted p q (2*n) (fun i => upperB n i hn) k)
    (weighted q p (2*n) (upperA n) k)
  rw [balance, comm q p k] at w
  change (k+1)*conv p q (k+1) ≤ 2*n*(k+2)*conv p q k
  linarith only [w, congrArg (fun x => 2*n*x) (balance p q k)]

theorem telescope (n i : ℕ) (hn : 1 ≤ n) (hi : i < n) :
    (n-i) * H (B n) (A n) (n-1) ≤ n*(2*n)^i * H (B n) (A n) (n-1-i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have step := hgrowth n (n-1-(i+1)) hn
    rw [show n-1-(i+1)+1 = n-1-i by omega, show n-1-(i+1)+2 = n-i by omega] at step
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n-i by omega)
    rw [pow_succ]
    calc
      _ = (n-1-i)*((n-i)*H (B n) (A n) (n-1)) := by
        rw [show n-(i+1) = n-1-i by omega]; ring
      _ ≤ (n-1-i)*(n*(2*n)^i * H (B n) (A n) (n-1-i)) :=
        Nat.mul_le_mul_left _ (ih (by omega))
      _ = n*(2*n)^i * ((n-1-i)*H (B n) (A n) (n-1-i)) := by ring
      _ ≤ n*(2*n)^i * (2*n*(n-i)*H (B n) (A n) (n-1-(i+1))) := Nat.mul_le_mul_left _ step
      _ = _ := by ring

/-- Contribution of index j+1. Index zero is the sole loss. -/
def bonus (n j : ℕ) := ((n+1)^(j+1) - n^(j+1)) * (n-(j+1))
def scaledBonus (n j : ℕ) := (2*n)^(4-j) * bonus n j * (n-(j+1))

theorem bonus_eq (n j : ℕ) : B n (j+1) + bonus n j = A n (j+1) := by
  simp only [bonus, A, B, best, alt, W, Nat.succ_ne_zero, if_false, add_zero]
  rw [← add_mul, Nat.add_sub_of_le (Nat.pow_le_pow_left (Nat.le_succ n) _)]

set_option maxHeartbeats 1500000 in
/-- Clearing denominators and shifting by 9 leaves a polynomial with
positive coefficients. This avoids real analysis and rounded estimates. -/
theorem fiveBonuses (n : ℕ) (hn : 9 ≤ n) :
    35 * (n*(2*n)^5) < 34 * ∑ j ∈ range 5, scaledBonus n j := by
  let old := fun j => (2*n)^(4-j) * B n (j+1) * (n-(j+1))
  apply Nat.lt_of_add_lt_add_left (n := 34 * ∑ j ∈ range 5, old j)
  rw [← mul_add, ← sum_add_distrib]
  have add (j) : old j + scaledBonus n j =
      (2*n)^(4-j) * A n (j+1) * (n-(j+1)) := by
    rw [← bonus_eq]
    unfold old scaledBonus
    ring
  simp_rw [add]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold old
  rw [Nat.add_comm 9 k]
  norm_num [Finset.sum_range_succ, A, B, W, alt, best, Nat.add_sub_assoc]
  linarith only [Nat.zero_le k, Nat.zero_le (k^2), Nat.zero_le (k^3),
    Nat.zero_le (k^4), Nat.zero_le (k^5), Nat.zero_le (k^6)]

/-- Each of the n summands is at least n^(n−1), by retaining only
the product along the main diagonal of each block. -/
theorem Hlower (n : ℕ) (hn : 1 ≤ n) : n^n ≤ H (B n) (A n) (n-1) := by
  have grow (u : Seq) (hu : n ≤ u 0) (k : ℕ) : n^k ≤ perm u k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', expansion, conv, sum_range_succ', Nat.sub_zero]
      exact le_trans (Nat.mul_le_mul hu ih) (Nat.le_add_left _ _)
  have lower : (∑ _ ∈ range (n-1+1), n^(n-1)) ≤ H (B n) (A n) (n-1) := by
    apply sum_le_sum
    intro i hi
    have eq : n^(n-1) = n^i * n^(n-1-i) := by
      rw [← pow_add, Nat.add_sub_of_le (mem_range_succ_iff.mp hi)]
    rw [eq]
    exact Nat.mul_le_mul (grow (B n) (by simp [B,W,alt]) _) (grow (A n) (by simp [A,W,best]) _)
  simpa [sum_const, Nat.sub_add_cancel hn, ← pow_succ'] using lower

theorem pay (n : ℕ) (hn : 9 ≤ n) :
    35 * H (B n) (A n) (n-1) <
      34 * ∑ j ∈ range (n-1), bonus n j * H (B n) (A n) (n-1-(j+1)) := by
  let h := H (B n) (A n)
  have ph : 0 < h (n-1) := lt_of_lt_of_le (Nat.pow_pos (by omega)) (Hlower n (by omega))
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left 34 (sum_le_sum_of_subset (range_mono (by omega : 5 ≤ n-1))))
  apply Nat.lt_of_mul_lt_mul_left (a := n*(2*n)^5)
  rw [mul_left_comm _ 35, ← mul_assoc 35, mul_left_comm _ 34]
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (fiveBonuses n hn) ph)
  rw [mul_assoc 34]
  apply Nat.mul_le_mul_left
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  have tel := telescope n (j+1) (by omega) (by omega)
  calc
    _ = (2*n)^(4-j) * bonus n j * ((n-(j+1)) * h (n-1)) := by rw [scaledBonus, mul_assoc]
    _ ≤ (2*n)^(4-j) * bonus n j * (n*(2*n)^(j+1) * h (n-1-(j+1))) :=
      Nat.mul_le_mul_left _ tel
    _ = _ := by
      rw [show 5 = (4-j)+(j+1) by omega, pow_add]
      unfold h
      ring

theorem bigGap (m : ℕ) (hn : 9 ≤ m+2) :
    34 * perm (B (m+2)) (m+2) + H (B (m+2)) (A (m+2)) (m+1) < 34 * perm (A (m+2)) (m+2) := by
  let n := m+2
  let h := H (B n) (A n)
  have cost : 35 * h (m+1) < 34 * ∑ j ∈ range (m+1), bonus n j * h (m-j) := by
    simpa [n,h,Nat.sub_sub] using pay (m+2) hn
  have gap : 34 * conv (B n) h (m+1) + h (m+1) < 34 * conv (A n) h (m+1) := by
    have e : tail (A n) = fun j => tail (B n) j + bonus n j :=
      funext fun j => (bonus_eq n j).symm
    rw [step, step (A n), e, show B n 0 = n+1 by simp [B,W,alt],
      show A n 0 = n by simp [A,W,best]]
    simp only [conv,add_mul,sum_add_distrib,one_mul]
    omega
  change 34 * perm (B (m+2)) (m+1+1) + H (B (m+2)) (A (m+2)) (m+1) < 34 * perm (A (m+2)) (m+1+1)
  unfold h n at gap
  have := hstep (B (m+2)) (A (m+2)) (m+1)
  have := hstep' (B (m+2)) (A (m+2)) (m+1)
  omega

theorem bigStrict (m : ℕ) (hn : 9 ≤ m+2) :
    perm (B (m+2)) (m+2) < perm (A (m+2)) (m+2) := by
  have := bigGap m hn
  omega

theorem finalistStrict (n : ℕ) (hn : 7 ≤ n) : perm (B n) n < perm (A n) n := by
  by_cases large : 9 ≤ n
  · have := bigStrict (n-2) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)] at this
  · interval_cases n <;> decide +kernel

theorem finalist (n : ℕ) (hn : 7 ≤ n) : perm (B n) n ≤ perm (A n) n :=
  (finalistStrict n hn).le

theorem maximum (n b : ℕ) (a : Seq) (hn : 7 ≤ n) (v : Valid n b a) :
    perm (W b a) n ≤ perm (A n) n := by
  cases n with
  | zero => omega
  | succ m =>
    have := v.sub
    by_cases h : b = m+2
    · subst b; exact topCase v
    · exact le_trans (lowerCase v (by omega)) (finalist _ hn)

theorem A403328 (n : ℕ) (hn : 7 ≤ n) :
    Valid n (n+1) (best n) ∧
    ∀ b a, Valid n b a → perm (W b a) n ≤ perm (W (n+1) (best n)) n :=
  ⟨legal n, fun b a v => maximum n b a hn v⟩

#print axioms A403328
end HT
