import Conjectures.Third

/-! A sharp prefix barrier. Positions of an adjacent transposition are
one-based, so k = 1 exchanges the two first entries. We also treat that
exception, where the main diagonal is two less than the subdiagonal. -/
namespace HT
open Finset

def adjacent (n k : ℕ) : Seq := fun i =>
  if i+1 = k then n-k else if i = k then n-k+1 else n-i

theorem legalAdjacent (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    Valid n (n+1) (adjacent n k) := by
  constructor <;> (try unfold adjacent) <;> intros <;> (try split_ifs at *) <;> omega

private theorem adjacentHead {n k : ℕ} (hk : 1 ≤ k) :
    adjacent n k 0 = n ∨ (k = 1 ∧ adjacent n k 0 = n-1) := by
  unfold adjacent
  split_ifs <;> omega

private theorem adjacentCoeff {n k r : ℕ} (hn : 8 ≤ n) (hk : 1 ≤ k) (hkn : k < n)
    (hr : r ≤ 2) (i : ℕ) (hi : i+1 < n) :
    r * W (n+1) (adjacent n k) i < W (n+1) (adjacent n k) (i+1) := by
  have sm : adjacent n k i ≤ adjacent n k (i+1) + 2 := by
    unfold adjacent
    split_ifs <;> omega
  have pos := ((legalAdjacent n k hk hkn).bound (i+1) hi).1
  simp only [W, pow_succ, mul_assoc]
  rw [mul_left_comm r]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos n))
  nlinarith

/-- A positive coefficient difference convolved with a growing sequence
inherits the growth, strictly because of the end term. -/
private theorem convGap {u w : Seq} {r b : ℕ} (k : ℕ)
    (pos : ∀ i ≤ k+1, r * u i < u (i+1))
    (g : ∀ i ≤ k, b * w i ≤ w (i+1)) (hw : w 0 = 1) :
    r * conv u w (k+1) + b * conv (tail u) w k <
      conv (tail u) w (k+1) + b * (r * conv u w k) := by
  rw [shift, shift (tail u), hw, mul_one, mul_one, mul_add, add_right_comm,
    add_right_comm (conv (tail u) (tail w) k)]
  refine Nat.add_lt_add_of_le_of_lt ?_ (pos _ le_rfl)
  simp only [conv, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have h := (mem_range.mp hi).le
  have t := pos i h
  have s := g (k-i) (by omega)
  simp only [tail]
  obtain ⟨x, e⟩ := Nat.exists_eq_add_of_le t.le
  rw [e]
  nlinarith only [Nat.mul_le_mul_left x s]

private theorem adjGrowth {n k : ℕ} (hn : 8 ≤ n) (hk : 1 ≤ k) (hkn : k < n)
    (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) :
    let u := W (n+1) (adjacent n k)
    (n+1) * perm u j ≤ perm u (j+1) := by
  let u := W (n+1) (adjacent n k)
  have hc : u 0 + (n+1-u 0) = n+1 ∧ n+1-u 0 ≤ 2 := by
    have := adjacentHead (n := n) hk
    simp [u, W]
    omega
  cases j with
  | zero => omega
  | succ i =>
    have e : (n+1-u 0) * conv u (perm u) i ≤ conv (tail u) (perm u) i := by
      rw [conv, conv, mul_sum]
      apply sum_le_sum
      intro t ht
      rw [← mul_assoc]
      have := mem_range.mp ht
      exact Nat.mul_le_mul_right _ (adjacentCoeff hn hk hkn hc.2 t (by omega)).le
    change (n+1)*perm u (i+1) ≤ perm u (i+2)
    rw [expansion u (i+1), step, expansion u i]
    nlinarith only [e, congrArg (fun z => z * conv u (perm u) i) hc.1]

private theorem adjSecond {n k : ℕ} (hn : 8 ≤ n) (hk : 1 ≤ k) (hkn : k < n)
    (j : ℕ) (hj : j+1 < n) :
    let u := W (n+1) (adjacent n k)
    (n+1)*perm u (j+1) + perm u (j+1) < perm u (j+2) + (n+1)*perm u j := by
  let u := W (n+1) (adjacent n k)
  have hc : u 0 + (n+1-u 0) = n+1 ∧ n+1-u 0 ≤ 2 ∧ u 0 < n+1 := by
    have := adjacentHead (n := n) hk
    simp [u, W]
    omega
  change (n+1)*perm u (j+1) + perm u (j+1) < perm u (j+2) + (n+1)*perm u j
  cases j with
  | zero =>
    have t : (n+1)*perm u 1 ≤ perm u 2 := adjGrowth hn hk hkn 1 le_rfl hj
    exact Nat.add_lt_add_of_le_of_lt t (by rw [empty, mul_one]; exact hc.2.2)
  | succ m =>
    have g (i : ℕ) (_ : i ≤ m) : 1 * perm u i ≤ perm u (i+1) := by
      have h : 0 < u 0 := by
        simpa [u, W] using ((legalAdjacent n k hk hkn).bound 0 (by omega)).1
      rw [one_mul, expansion, conv, sum_range_succ', Nat.sub_zero]
      exact (Nat.le_mul_of_pos_left _ h).trans (Nat.le_add_left _ _)
    have gap := convGap (u := u) m
      (fun i hi => adjacentCoeff hn hk hkn hc.2.1 i (by omega)) g (empty _)
    rw [one_mul, one_mul, ← expansion, ← expansion] at gap
    have exp (i : ℕ) : perm u (i+2) = conv (tail u) (perm u) i + u 0 * perm u (i+1) := by
      rw [expansion u (i+1), step]
    linarith only [gap, exp m, exp (m+1),
      congrArg (fun z => z * perm u (m+1)) hc.1, congrArg (fun z => z * perm u (m+2)) hc.1]

private theorem adjConvex {n k : ℕ} (hn : 8 ≤ n) (hk : 1 ≤ k) (hkn : k+1 < n)
    (j : ℕ) (hj : j+1 < n) :
    let h := H (W (n+1) (adjacent n k)) (W (n+1) (adjacent n (k+1)))
    (n+1)*h (j+1) + (n+1)*h (j+1) < h (j+2) + (n+1)*((n+1)*h j) := by
  let u := W (n+1) (adjacent n k)
  let v := W (n+1) (adjacent n (k+1))
  let h := H u v
  have v0 : v 0 = n := by simp [v, W, adjacent, show k ≠ 0 by omega]
  have frame (i : ℕ) : (n+1)*h (i+1) + conv (tail v) h i + perm u (i+2) =
      h (i+2) + conv v h i + perm u (i+1) := by
    have p : h (i+1) = conv v h i + perm u (i+1) := hstep' _ _ _
    have q : h (i+2) = conv (tail v) h i + n*h (i+1) + perm u (i+2) := by
      unfold h
      rw [hstep' u v (i+1), step, v0]
    linarith only [p, q]
  have s : (n+1)*perm u (j+1) + perm u (j+1) < perm u (j+2) + (n+1)*perm u j :=
    adjSecond hn hk (by omega) j hj
  change (n+1)*h (j+1) + (n+1)*h (j+1) < h (j+2) + (n+1)*((n+1)*h j)
  cases j with
  | zero =>
    have p : h 1 = conv v h 0 + perm u 1 := hstep' _ _ _
    have growth : conv v h 0 < conv (tail v) h 0 := by
      simp only [conv_zero, show h 0 = 1 from hzero _ _, mul_one, tail]
      simpa only [one_mul] using adjacentCoeff hn (by omega : 1 ≤ k+1) hkn
        (by decide : 1 ≤ 2) 0 (by omega)
    rw [conv_zero, show h 0 = 1 from hzero _ _, mul_one, v0] at p
    rw [empty, mul_one] at s
    rw [show h 0 = 1 from hzero _ _, mul_one]
    linarith only [growth, frame 0, s, congrArg (fun z => (n+1)*z) p]
  | succ m =>
    have hg : ∀ i < n, (n+1)*h i ≤ h (i+1) := by
      refine grows (u := u) (v := v) ?_ (adjGrowth hn (by omega) hkn)
      have := adjacentHead (n := n) hk
      rw [v0]
      simp only [u, W, pow_zero, one_mul]
      omega
    have gap := convGap (u := v) m
      (fun i hi => adjacentCoeff hn (by omega) hkn (by decide : 1 ≤ 2) i (by omega))
      (fun i (_ : i ≤ m) => hg i (by omega)) (hzero _ _)
    rw [one_mul, one_mul] at gap
    linarith only [s, gap, frame (m+1), congrArg (fun z => (n+1)*z) (frame m)]

private theorem adjEntry {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (i : ℕ) :
    adjacent n k i + (if i = k-1 then 1 else 0) =
      best n i + (if i = k then 1 else 0) := by
  unfold adjacent best
  split_ifs <;> omega

private theorem adjSum {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (j : ℕ) (w : Seq) :
    (∑ i ∈ range j, adjacent n k i * w i) + (if k-1 < j then w (k-1) else 0) =
      (∑ i ∈ range j, best n i * w i) + (if k < j then w k else 0) := by
  have t := sum_congr (s₁ := range j) rfl fun i _ =>
    congrArg (fun z => z * w i) (adjEntry hk hkn i)
  simpa only [add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_range] using t

theorem adjacentStep {n k : ℕ} (hn : 8 ≤ n) (hk : 1 ≤ k) (hkn : k+1 < n) :
    perm (W (n+1) (adjacent n k)) n < perm (W (n+1) (adjacent n (k+1))) n := by
  let u := W (n+1) (adjacent n k)
  let v := W (n+1) (adjacent n (k+1))
  let h := H u v
  let w : Seq := fun i => (n+1)^i * h (n-1-i)
  have convex : w k + w k < w (k-1) + w (k+1) := by
    have e := adjConvex hn hk hkn (n-1-(k+1)) (by omega)
    dsimp only at e
    rw [show n-1-(k+1)+1 = n-1-k by omega, show n-1-(k+1)+2 = n-1-(k-1) by omega] at e
    have t := Nat.mul_lt_mul_of_pos_left e (Nat.pow_pos (Nat.succ_pos n) (n := k-1))
    rw [mul_add, mul_add, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hk,
      ← mul_assoc ((n+1)^(k-1)) (n+1), ← pow_succ, Nat.sub_add_cancel hk,
      ← mul_assoc, ← pow_succ] at t
    exact t
  have s := adjSum hk (show k < n by omega) n w
  have t := adjSum (by omega : 1 ≤ k+1) hkn n w
  simp only [if_pos (show k-1 < n by omega), if_pos (show k < n by omega),
    if_pos hkn, Nat.add_sub_cancel] at s t
  have cmp : conv u h (n-1) < conv v h (n-1) := by
    have e : (∑ i ∈ range n, adjacent n k i * w i) <
        ∑ i ∈ range n, adjacent n (k+1) i * w i := by omega
    simpa only [conv, Nat.sub_add_cancel (show 1 ≤ n by omega), u, v, W, w,
      mul_comm, mul_assoc, mul_left_comm] using e
  have f := hstep u v (n-1)
  have g := hstep' u v (n-1)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at f g
  change perm u n < perm v n
  unfold h at cmp
  omega

theorem adjacentStrict {n k p : ℕ} (hn : 8 ≤ n) (hk : 1 ≤ k) (hkp : k < p) (hpn : p < n) :
    perm (W (n+1) (adjacent n k)) n < perm (W (n+1) (adjacent n p)) n := by
  induction p, hkp using Nat.le_induction with
  | base => exact adjacentStep hn hk hpn
  | succ p hp ih =>
    exact (ih (by omega)).trans (adjacentStep hn (by omega) hpn)

/-- Among rows that change the first p positions, the unique best
competitor exchanges positions p and p+1. -/
theorem prefixBarrier {n p : ℕ} {a : Seq} (hn : 8 ≤ n) (hp : 2 ≤ p) (hpn : p < n)
    (v : Valid n (n+1) a)
    (h : perm (W (n+1) (adjacent n p)) n ≤ perm (W (n+1) a) n) :
    (∀ i < p, a i = best n i) ∨ (∀ i < n, a i = adjacent n p i) := by
  have force (k : ℕ) (hk : 1 ≤ k) (hkp : k ≤ p) (start : k = 1 → 2 ≤ a 0)
      (deficit : ∑ i ∈ range k, a i < ∑ i ∈ range k, best n i) :
      ∀ i < n, a i = adjacent n p i := by
    have pre (j : ℕ) (hj : j ≤ n) :
        ∑ i ∈ range j, a i ≤ ∑ i ∈ range j, adjacent n k i := by
      have le := bestPrefix v j hj
      have t := adjSum hk (show k < n by omega) j (fun _ => 1)
      simp only [mul_one] at t
      by_cases eq : j = k
      · subst j
        split_ifs at t <;> omega
      · split_ifs at t <;> omega
    have score : perm (W (n+1) (adjacent n k)) n ≤ perm (W (n+1) a) n := by
      by_cases e : k = p
      · exact e.symm ▸ h
      · exact (adjacentStrict hn hk (by omega : k < p) hpn).le.trans h
    have row : ∀ i < n, a i = adjacent n k i := by
      have := adjacentHead (n := n) hk
      have := (v.bound 0 (by omega)).1
      cases n with
      | zero => omega
      | succ m =>
        exact rowUnique v (by omega) (by omega) (by omega)
          (adjGrowth hn hk (by omega)) pre score
    by_cases e : k = p
    · exact e ▸ row
    · have eq := congrArg Matrix.permanent (ht_congr (b := n+1) row)
      rw [formula, formula] at eq
      exact False.elim ((adjacentStrict hn hk (by omega : k < p) hpn).not_ge (eq ▸ h))
  by_cases deficit : ∃ k, 2 ≤ k ∧ k ≤ p ∧ ∑ i ∈ range k, a i < ∑ i ∈ range k, best n i
  · obtain ⟨k, hk, hkp, lt⟩ := deficit
    exact Or.inr (force k (by omega) hkp (by omega) lt)
  push_neg at deficit
  have equal (k : ℕ) (hk : 2 ≤ k) (hkp : k ≤ p) :
      ∑ i ∈ range k, a i = ∑ i ∈ range k, best n i :=
    le_antisymm (bestPrefix v k (by omega)) (deficit k hk hkp)
  have pair := equal 2 le_rfl hp
  simp only [sum_range_succ, sum_range_zero, zero_add, best, Nat.sub_zero] at pair
  have h₀ := (v.bound 0 (by omega)).2
  have h₁ := (v.bound 1 (by omega)).2
  have := v.away 0 (by omega)
  by_cases e : a 0 = n
  · left
    intro i hi
    by_cases z : i = 0
    · simpa [z, best] using e
    have t := equal (i+1) (by omega) hi
    have prior : ∑ j ∈ range i, a j = ∑ j ∈ range i, best n j := by
      by_cases o : i = 1
      · simp [o, best, e]
      · exact equal i (by omega) hi.le
    rw [sum_range_succ, sum_range_succ, prior] at t
    exact Nat.add_left_cancel t
  · exact Or.inr (force 1 le_rfl (by omega) (by omega) (by simp [best]; omega))

#print axioms prefixBarrier
end HT
