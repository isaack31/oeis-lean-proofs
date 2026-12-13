import Conjectures.Margin

/-! Second largest distinct permanent, with no restriction on the subdiagonal.
We measure the cost of each deficient prefix against the optimum A. -/

namespace HT
open Finset

/-- Swap only the final two entries of the decreasing row. -/
def swapped (n : ℕ) : Seq := fun i =>
  if i+2 = n then 1 else if i+1 = n then 2 else n-i

def loss (n : ℕ) := (n-1)*(n+1)^(n-2)

theorem legalSwap (n : ℕ) (hn : 3 ≤ n) : Valid n (n+1) (swapped n) := by
  constructor <;> (try unfold swapped) <;> intros <;> (try split_ifs at *) <;> omega

/-- A deficient prefix costs at least the drop in the weights there. -/
private theorem majorLoss {a c w : Seq} {n i t : ℕ}
    (pre : ∀ k ≤ n, ∑ j ∈ range k, a j ≤ ∑ j ∈ range k, c j)
    (dec : ∀ j k, j ≤ k → k < n → w k ≤ w j)
    (hi : i+1 < n) (drop : w (i+1) + t ≤ w i)
    (lt : ∑ j ∈ range (i+1), a j < ∑ j ∈ range (i+1), c j) :
    (∑ j ∈ range n, a j * w j) + t ≤ ∑ j ∈ range n, c j * w j := by
  let z : Seq := fun j => if j ≤ i then w j - t else w j
  have dz : ∀ j k, j ≤ k → k < n → z k ≤ z j := by
    intro j k jk kn
    have := dec j k jk kn
    unfold z
    split_ifs with h h' h'
    · omega
    · omega
    · have := dec (i+1) k (by omega) kn
      have := dec j i h' (by omega)
      omega
    · assumption
  have split (x : Seq) : (∑ j ∈ range n, x j * w j) =
      (∑ j ∈ range n, x j * z j) + (∑ j ∈ range (i+1), x j) * t := by
    have sub : ∑ j ∈ range (i+1), x j = ∑ j ∈ range n, if j ≤ i then x j else 0 := by
      calc
        _ = ∑ j ∈ range (i+1), if j ≤ i then x j else 0 :=
          sum_congr rfl fun j hj => (if_pos (mem_range_succ_iff.mp hj)).symm
        _ = _ := sum_subset (range_mono hi.le)
          (fun _ _ h => if_neg (mt mem_range_succ_iff.mpr h))
    rw [sub, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold z
    split_ifs with h
    · rw [← mul_add, Nat.sub_add_cancel (by have := dec j i h (by omega); omega)]
    · simp
  rw [split a, split c, add_assoc, ← Nat.succ_mul]
  exact Nat.add_le_add (major a c z n pre dz) (Nat.mul_le_mul_right _ lt)

private theorem hg {n : ℕ} {a : Seq} (v : Valid n (n+1) a) (hn : 1 ≤ n) :
    ∀ k < n, (n+1) * H (W (n+1) a) (A n) k ≤ H (W (n+1) a) (A n) (k+1) := by
  refine grows ?_ (agrow n)
  have := (v.bound 0 hn).1
  simp [A, W, best]
  omega

/-- Isolate the first increase in A's coefficients. -/
private theorem coeffGrow (n k : ℕ) (hk : k+1 < n) (h : Seq) :
    conv (A n) h k + ((n-2)*(n+1)+1) * h k ≤ conv (tail (A n)) h k := by
  unfold conv
  rw [sum_range_succ', sum_range_succ' (fun i => tail (A n) i * h (k-i)),
    Nat.sub_zero, add_assoc]
  apply Nat.add_le_add
  · refine sum_le_sum fun i hi => Nat.mul_le_mul_right _ ?_
    have := mem_range.mp hi
    simp only [tail, A, W, best, pow_succ (n+1) (i+1), mul_assoc]
    exact Nat.mul_le_mul_left _ ((show n-(i+1) ≤ n+1 by omega).trans
      (Nat.le_mul_of_pos_right _ (by omega)))
  · rw [← add_mul]
    apply Nat.mul_le_mul_right
    simp only [tail, A, W, best, pow_zero, one_mul, Nat.sub_zero]
    have : n-1 = n-2+1 := by omega
    rw [this]
    exact le_of_eq (by ring)

/-- Away from the last cut, every single weight drop exceeds the entire
cost of swapping the last two entries. -/
private theorem hDrop {n : ℕ} {a : Seq} (v : Valid n (n+1) a)
    (k : ℕ) (hk : k+1 < n) :
    let h := H (W (n+1) a) (A n)
    (n+1)*h (k+1) + (n-1)*(n+1)^(k+1) < h (k+2) := by
  let u := W (n+1) a
  let h := H u (A n)
  have hp (j : ℕ) (hj : j < n) : (n+1)^j ≤ h j := by
    induction j with
    | zero => simp [h]
    | succ j ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ (ih (by omega))).trans (hg v (by omega) j (by omega))
  have p : perm u (k+1) + (n+1)^(k+1) ≤ perm u (k+2) := by
    rw [expansion u (k+1), shift, empty, mul_one]
    apply Nat.add_le_add
    · rw [conv, sum_range_succ', Nat.sub_zero]
      exact (Nat.le_mul_of_pos_left _ (by simpa [u,W] using (v.bound 0 (by omega)).1 :
        0 < u 0)).trans (Nat.le_add_left _ _)
    · exact Nat.le_mul_of_pos_right _ (v.bound _ hk).1
  have c := coeffGrow n k hk h
  have extra := Nat.mul_le_mul_left ((n-2)*(n+1)+1) (hp k (by omega))
  have x : (n-1)*(n+1)^(k+1) < ((n-2)*(n+1)+1)*(n+1)^k + (n+1)^(k+1) := by
    rw [show n-1 = n-2+1 by omega, pow_succ]
    nlinarith only [Nat.pow_pos (Nat.succ_pos n) (n := k)]
  have first : h (k+1) = conv (A n) h k + perm u (k+1) := hstep' _ _ _
  have second : h (k+2) = conv (tail (A n)) h k + n*h (k+1) + perm u (k+2) := by
    have e := hstep' u (A n) (k+1)
    rw [step (A n), show A n 0 = n by simp [A, W, best]] at e
    exact e
  change (n+1)*h (k+1) + _ < h (k+2)
  rw [add_mul, one_mul]
  omega


/-- No prefix of length at most n−2 can be deficient within this loss. -/
private theorem rigid {m : ℕ} {a : Seq} (v : Valid (m+2) (m+3) a)
    (close : perm (A (m+2)) (m+2) ≤ perm (W (m+3) a) (m+2) + loss (m+2)) :
    ∀ i < m, a i = best (m+2) i := by
  let h := H (W (m+3) a) (A (m+2))
  let w : Seq := fun i => (m+3)^i * h (m+1-i)
  have dec : ∀ i j, i ≤ j → j < m+2 → w j ≤ w i :=
    down (hg v (by omega)) (Nat.lt_succ_self (m+1))
  have eq (k : ℕ) (hk : k ≤ m) :
      ∑ i ∈ range k, a i = ∑ i ∈ range k, best (m+2) i := by
    cases k with
    | zero => simp
    | succ i =>
      have drop : w (i+1) + (loss (m+2)+1) ≤ w i := by
        have s := hDrop v (m-(i+1)) (by omega)
        dsimp only at s
        rw [show m-(i+1)+2 = m+1-i by omega, show m-(i+1)+1 = m+1-(i+1) by omega] at s
        have t := Nat.mul_lt_mul_of_pos_left s (Nat.pow_pos (Nat.succ_pos (m+2)) (n := i))
        rw [mul_add, ← mul_assoc, ← pow_succ, mul_left_comm ((m+3)^i) (m+2-1),
          ← pow_add, show i+(m+1-(i+1)) = m+2-2 by omega] at t
        exact (Nat.add_assoc _ _ _).symm.le.trans t
      apply (bestPrefix v _ (by omega)).eq_of_not_lt
      intro deficient
      have t := majorLoss (bestPrefix v) dec (by omega) drop deficient
      have comp : conv (W (m+3) a) h (m+1) + (loss (m+2)+1) ≤ conv (A (m+2)) h (m+1) := by
        simpa only [conv, A, W, w, show m+2+1 = m+3 by rfl, mul_assoc, mul_comm, mul_left_comm] using t
      unfold h at comp
      have := hstep (W (m+3) a) (A (m+2)) (m+1)
      have := hstep' (W (m+3) a) (A (m+2)) (m+1)
      change perm (A (m+2)) (m+1+1) ≤ perm (W (m+3) a) (m+1+1) + loss (m+2) at close
      omega
  intro i hi
  have t := eq (i+1) hi
  rw [sum_range_succ, sum_range_succ, eq i hi.le] at t
  exact Nat.add_left_cancel t

private theorem lastTwo {m : ℕ} {a : Seq} (v : Valid (m+2) (m+3) a)
    (pre : ∀ i < m, a i = best (m+2) i) :
    (∀ i < m+2, a i = best (m+2) i) ∨ (∀ i < m+2, a i = swapped (m+2) i) := by
  have low (j : ℕ) (hj : m ≤ j) (hj' : j < m+2) : 1 ≤ a j ∧ a j ≤ 2 := by
    have := v.bound j hj'
    have := v.away j hj'
    refine ⟨by omega, ?_⟩
    by_contra! h
    have e := pre (m+2-a j) (by omega)
    unfold best at e
    have := v.inj (m+2-a j) (by omega) j hj' (by omega)
    omega
  have x := low m le_rfl (by omega)
  have y := low (m+1) (by omega) (by omega)
  have z : a m ≠ a (m+1) := fun h => (Nat.ne_of_lt (Nat.lt_succ_self m))
    (v.inj _ (by omega) _ (by omega) h)
  by_cases e : a m = 2
  · left
    intro i hi
    by_cases h : i < m
    · exact pre i h
    · unfold best
      rcases (by omega : i = m ∨ i = m+1) with rfl | rfl <;> omega
  · right
    intro i hi
    unfold swapped
    by_cases h : i < m
    · rw [pre i h]
      unfold best
      split_ifs <;> omega
    · rcases (by omega : i = m ∨ i = m+1) with rfl | rfl <;> split_ifs <;> omega

/-- Only the last two summands in the convolution comparison change. -/
theorem swapLoss (n : ℕ) (hn : 3 ≤ n) :
    (ht n (n+1) (swapped n)).permanent + loss n = (ht n (n+1) (best n)).permanent := by
  rw [formula, formula]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  let u := W (m+3) (swapped (m+2))
  let h := H u (A (m+2))
  have one : h 1 = (m+2)+(m+2) := by
    simp [h, u, hstep, expansion, A, W, swapped, best, show m ≠ 0 by omega]
  have pre : ∑ i ∈ range m, u i * h (m+1-i) =
      ∑ i ∈ range m, A (m+2) i * h (m+1-i) := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    simp only [u, A, W, swapped, best, if_neg (show i+2 ≠ m+2 by omega),
      if_neg (show i+1 ≠ m+2 by omega)]
  have diff : conv u h (m+1) + loss (m+2) = conv (A (m+2)) h (m+1) := by
    unfold conv
    rw [sum_range_succ, sum_range_succ, sum_range_succ (fun i => A (m+2) i * h (m+1-i)),
      sum_range_succ (fun i => A (m+2) i * h (m+1-i)), pre, Nat.sub_self,
      show m+1-m = 1 by omega, one, show h 0 = 1 from hzero _ _]
    simp only [u, A, W, swapped, best, loss, if_true, show m+1+2 ≠ m+2 by omega,
      if_false, show m+2-m = 2 by omega, show m+2-(m+1) = 1 by omega,
      show m+2-1 = m+1 by omega, show m+2-2 = m by omega, pow_succ _ m]
    ring
  change perm u (m+1+1) + loss (m+2) = perm (A (m+2)) (m+1+1)
  unfold h at diff
  have := hstep u (A (m+2)) (m+1)
  have := hstep' u (A (m+2)) (m+1)
  omega


/-- The subdiagonal constraint in the earlier sharp bound is essential. -/
private theorem lossBound (n : ℕ) (hn : 3 ≤ n) : 3 * loss n < n^n := by
  have est (k : ℕ) (hk : k ≤ n) : (n+1-k)*(n+1)^k ≤ (n+1)*n^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e : (n+1-(k+1))*(n+1) ≤ (n+1-k)*n := by
        rw [show n+1-k = (n+1-(k+1))+1 by omega]
        nlinarith [show n+1-(k+1) ≤ n by omega]
      rw [pow_succ, pow_succ]
      nlinarith only [Nat.mul_le_mul_right ((n+1)^k) e, Nat.mul_le_mul_right n (ih (by omega))]
  have e := est (n-2) (by omega)
  rw [show n+1-(n-2) = 3 by omega] at e
  have f : (n-1)*(n+1) < n^2 := by
    nlinarith [show n-1+1 = n by omega]
  unfold loss
  rw [mul_left_comm, ← show n^(n-2)*n^2 = n^n by rw [← pow_add, Nat.sub_add_cancel (by omega)]]
  exact (Nat.mul_le_mul_left _ e).trans_lt (by
    rw [← mul_assoc, mul_comm _ (n^(n-2))]
    exact Nat.mul_lt_mul_of_pos_left f (Nat.pow_pos (by omega)))

/-- Classification inside b = n+1, valid even before A is globally optimal. -/
theorem topTwo (n : ℕ) (hn : 3 ≤ n) (a : Seq) (v : Valid n (n+1) a)
    (close : (ht n (n+1) (swapped n)).permanent ≤ (ht n (n+1) a).permanent) :
    ht n (n+1) a = ht n (n+1) (best n) ∨ ht n (n+1) a = ht n (n+1) (swapped n) := by
  have t := (swapLoss n hn).symm.le.trans (Nat.add_le_add_right close (loss n))
  rw [formula, formula] at t
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  exact (lastTwo v (rigid v t)).imp ht_congr ht_congr

/-- A valid witness strictly below the maximum, and unique among all
admissible matrices with score in the half-open interval [second, max). -/
def UniqueSecond (n b : ℕ) (a : Seq) : Prop :=
  Valid n b a ∧
  (ht n b a).permanent < (ht n (winningSub n) (winningRow n)).permanent ∧
  ∀ c x, Valid n c x →
    (ht n c x).permanent < (ht n (winningSub n) (winningRow n)).permanent →
    (ht n b a).permanent ≤ (ht n c x).permanent → ht n c x = ht n b a

theorem secondLarge (n : ℕ) (hn : 8 ≤ n) : UniqueSecond n (n+1) (swapped n) := by
  unfold UniqueSecond winningSub winningRow
  rw [if_pos (show 7 ≤ n by omega), if_pos (show 7 ≤ n by omega)]
  have eq := swapLoss n (by omega)
  refine ⟨legalSwap n (by omega), ?_, ?_⟩
  · have pos : 0 < loss n := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    omega
  intro b a v below close
  by_cases hb : b = n+1
  · subst b
    exact (topTwo n (by omega) a v close).resolve_left (fun h => below.ne (congrArg _ h))
  · have := v.sub
    have := largeGap n b a hn v (by omega)
    have := lossBound n (by omega)
    omega

theorem secondSeven : UniqueSecond 7 7 (alt 7) := by
  unfold UniqueSecond winningSub winningRow
  rw [if_pos (by decide), if_pos (by decide)]
  refine ⟨legalAlt 7 (by decide), by rw [formula, formula]; decide +kernel, ?_⟩
  intro b a v below close
  have := v.sub
  by_cases hb : b = 8
  · subst b
    have c : (ht 7 8 (swapped 7)).permanent < (ht 7 7 (alt 7)).permanent := by
      rw [formula, formula]
      decide +kernel
    rcases topTwo 7 (by decide) a v (c.le.trans close) with e | e
    · exact False.elim (below.ne (congrArg Matrix.permanent e))
    · rw [e] at close
      exact False.elim (c.not_ge close)
  rw [formula, formula] at close
  have e : b = 7 := by
    by_contra h
    exact ((lowerComparison v (by omega)).2 (by decide) (by omega)).not_ge close
  subst b
  exact ht_congr (altUnique v (by decide) close)

end HT
