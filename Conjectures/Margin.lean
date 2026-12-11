import Conjectures.Unique

/-! A sharp uniform lower bound for the drop in the permanent when the
subdiagonal is smaller than n+1. The equality case is also unique. -/
open Finset
namespace HT

/-- After normalization by n^k, both candidates dominate the reference
recurrence in dimension d, provided d ≤ n. -/
theorem referenceLower (n d b : ℕ) (a : Seq) (hd : d ≤ n) (hb : n ≤ b)
    (ha : ∀ i, n-i ≤ a i) (k : ℕ) :
    n^k * perm (W d (best d)) k ≤ d^k * perm (W b a) k := by
  have coeff (i : ℕ) : n^(i+1) * W d (best d) i ≤ d^(i+1) * W b a i := by
    have comp : n * (d-i) ≤ d * a i := by
      apply le_trans _ (Nat.mul_le_mul_left _ (ha i))
      by_cases hi : d ≤ i
      · simp [Nat.sub_eq_zero_of_le hi]
      · have e := Nat.sub_add_cancel (by omega : i ≤ d)
        have f := Nat.sub_add_cancel (by omega : i ≤ n)
        nlinarith [Nat.mul_le_mul_right i hd, congrArg (fun x => n*x) e, congrArg (fun x => d*x) f]
    simp only [W, best, pow_succ]
    calc
      _ = d^i * n^i * (n * (d-i)) := by ring
      _ ≤ d^i * b^i * (d * a i) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb i)) comp
      _ = _ := by ring
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [expansion, expansion, conv, conv, mul_sum, mul_sum]
      apply sum_le_sum
      intro i hi
      have hk := mem_range.mp hi
      have factor (r : ℕ) : r^(k+1) = r^(i+1) * r^(k-i) := by
        rw [← pow_add, show i+1+(k-i) = k+1 by omega]
      rw [factor n, factor d, mul_mul_mul_comm, mul_mul_mul_comm (d^(i+1))]
      exact Nat.mul_le_mul (coeff i) (ih _ (by omega))

def refP (d : ℕ) := perm (W d (best d))

/-- The normalized reference recurrence is nondecreasing. -/
theorem refStep (d k : ℕ) : d * refP d k ≤ refP d (k+1) := by
  unfold refP
  rw [expansion, conv, sum_range_succ', Nat.sub_zero]
  simp only [W, best, Nat.sub_zero, pow_zero, one_mul]
  exact Nat.le_add_left _ _

theorem refProduct (d r c : ℕ) (base : ∀ i ≤ r, c*d^r ≤ refP d i * refP d (r-i))
    (i j : ℕ) (h : r ≤ i+j) : c*d^(i+j) ≤ refP d i * refP d j := by
  induction i generalizing j with
  | zero =>
    rw [Nat.zero_add] at h ⊢
    induction j, h using Nat.le_induction with
    | base => simpa using base 0 (Nat.zero_le r)
    | succ j _ ih =>
      rw [pow_succ']
      simpa only [Nat.zero_add, mul_assoc, mul_comm, mul_left_comm] using
        (Nat.mul_le_mul_left d ih).trans (show _ ≤ refP d 0 * refP d (j+1) by
          rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (refStep d j))
  | succ i ih =>
    by_cases hr : r ≤ i+j
    · rw [show i+1+j = (i+j)+1 by omega, pow_succ', mul_left_comm c]
      apply le_trans (Nat.mul_le_mul_left _ (ih _ hr))
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (refStep d i)
    · rw [show i+1+j = r by omega]
      simpa only [show r-(i+1) = j by omega] using base (i+1) (by omega)

theorem referenceH (n d r c : ℕ) (hd : 1 ≤ d) (dn : d ≤ n) (rn : r < n)
    (base : ∀ i ≤ r, c*d^r ≤ refP d i * refP d (r-i)) :
    c * n^n ≤ H (B n) (A n) (n-1) := by
  have lower : (∑ _ ∈ range (n-1+1), c*n^(n-1)) ≤ H (B n) (A n) (n-1) := by
    refine sum_le_sum fun i hi => ?_
    have e := Nat.add_sub_of_le (mem_range_succ_iff.mp hi)
    have a := referenceLower n d (n+1) (best n) dn (by omega) (fun _ => le_rfl) (n-1-i)
    have b := referenceLower n d n (alt n) dn le_rfl (fun _ => Nat.le_add_right _ _) i
    have mul := Nat.mul_le_mul b a
    rw [mul_mul_mul_comm, mul_mul_mul_comm (d^i), ← pow_add, ← pow_add, e] at mul
    have ref := refProduct d r c base i (n-1-i) (by omega)
    rw [e] at ref
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hd (n := n-1))
    rw [show d^(n-1)*(c*n^(n-1)) = n^(n-1)*(c*d^(n-1)) by ring]
    exact (Nat.mul_le_mul_left _ ref).trans mul
  have hn : 1 ≤ n := by omega
  simpa [sum_const,Nat.sub_add_cancel hn,
    mul_left_comm n c, ← pow_succ'] using lower

/-- A fixed ten-step certificate. -/
theorem Hscaled (n : ℕ) (hn : 11 ≤ n) : 171*n^n ≤ H (B n) (A n) (n-1) := by
  apply referenceH n 11 10 171 (by decide) hn (by omega)
  intro i hi
  interval_cases i <;> decide +kernel

/-- For n ≥ 9, any admissible matrix with smaller subdiagonal loses
more than five times n^n. -/
theorem largerGap (n b : ℕ) (a : Seq) (hn : 9 ≤ n) (v : Valid n b a) (hb : b ≤ n) :
    (ht n b a).permanent + 5*n^n < (ht n (n+1) (best n)).permanent := by
  by_cases h : 11 ≤ n
  · have := (permanentGap n b a hn v hb).2
    have := Hscaled n h
    omega
  · rw [formula, formula]
    have direct : perm (B n) n + 5*n^n < perm (A n) n := by
      interval_cases n <;> decide +kernel
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    exact lt_of_le_of_lt (Nat.add_le_add_right (lowerCase v hb) _) direct

/-- The optimal uniform coefficient is exactly 59547135 / 16777216.
The ratio is attained by B in dimension eight. -/
theorem sharpGap (n b : ℕ) (a : Seq) (hn : 8 ≤ n) (v : Valid n b a) (hb : b ≤ n) :
    59547135 * n^n ≤ 16777216 * ((ht n (n+1) (best n)).permanent - (ht n b a).permanent) := by
  by_cases h : 9 ≤ n
  · have := largerGap n b a h v hb
    omega
  · obtain rfl : n = 8 := by omega
    rw [formula, formula]
    have eq : 59547135 * 8^8 = 16777216 * (perm (A 8) 8 - perm (B 8) 8) := by decide +kernel
    rw [eq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (lowerCase v hb) _)

theorem gapAtEight : Valid 8 8 (alt 8) ∧
    59547135 * 8^8 = 16777216 * ((ht 8 (8+1) (best 8)).permanent - (ht 8 8 (alt 8)).permanent) := by
  constructor
  · exact legalAlt 8 (by decide)
  · rw [formula, formula]
    decide +kernel

theorem largeGap (n b : ℕ) (a : Seq) (hn : 8 ≤ n) (v : Valid n b a) (hb : b ≤ n) :
    (ht n b a).permanent + 3*n^n < (ht n (n+1) (best n)).permanent := by
  have := sharpGap n b a hn v hb
  have : 0 < n^n := Nat.pow_pos (by omega)
  omega

private theorem gap_strict {x y z : ℕ} (h : y + 5*z < x) :
    59547135*z ≠ 16777216*(x-y) := by
  apply ne_of_lt
  calc
    _ ≤ (16777216*5)*z := Nat.mul_le_mul_right z (by decide)
    _ = 16777216*(5*z) := Nat.mul_assoc _ _ _
    _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)

private theorem fixed_gap {x y z : ℕ} (a : 59547135 * 8^8 = 16777216 * (x-y))
    (b : 59547135 * 8^8 = 16777216 * (x-z)) : z ≤ y := by omega

/-- Equality in the normalized gap occurs exactly at the alternate
matrix B of order eight. The coefficients avoid division in ℕ. -/
theorem sharpGapEquality (n b : ℕ) (a : Seq) (hn : 8 ≤ n) (v : Valid n b a) (hb : b ≤ n) :
    59547135 * n^n = 16777216 * ((ht n (n+1) (best n)).permanent - (ht n b a).permanent) ↔
      n = 8 ∧ ht n b a = ht n n (alt n) := by
  constructor
  · intro eq
    have eight : n = 8 := by
      by_contra h
      exact gap_strict (largerGap n b a (by omega) v hb) eq
    subst n
    have win : (ht 8 8 (alt 8)).permanent ≤ (ht 8 b a).permanent := by
      exact @fixed_gap (ht 8 (8+1) (best 8)).permanent (ht 8 b a).permanent
        (ht 8 8 (alt 8)).permanent eq gapAtEight.2
    rw [formula,formula] at win
    have sub : b = 8 := by
      by_contra ne
      exact ((lowerComparison v hb).2 (by decide) (by omega)).not_ge win
    subst b
    exact ⟨rfl,ht_congr (altUnique v (by decide) win)⟩
  · rintro ⟨h,same⟩
    rw [same]
    subst n
    exact gapAtEight.2

end HT
