import Conjectures.RankPoly

/-! A computable stabilization bound. We retain all individual
coefficient majorants, instead of replacing them by powers of four. -/
namespace HT.Stable
open Polynomial Finset

def majorBlock (j : ℕ) := perm (fun i => i+2) j
def majorH := H (fun i => i+2) (fun i => i+2)
def budget (L : ℕ) := (L-1) * ∑ j ∈ range L, majorH j
def previousCutoff (L : ℕ) := max (2*L+10)
  (max (2*budget L + 1) (budget L + majorH L + majorH (L-1) + 1))

/-- Compare suffixes directly and reserve two units at the boundary.
This halves the previous sufficient order at every allowed length. -/
def cutoff (L : ℕ) := max (2*L+10) ((previousCutoff L + 1)/2)

theorem cutoff_bound {L d : ℕ} (h : cutoff L ≤ d) :
    2*L+10 ≤ d ∧ budget L < d ∧ budget L + majorH L + majorH (L-1) < 2*d := by
  unfold cutoff previousCutoff at h
  omega

theorem previousCutoff_mono : Monotone previousCutoff := by
  have increasing : Monotone majorH := by
    apply monotone_nat_of_le_succ
    intro j
    rw [majorH, hstep]
    cases j with
    | zero => simp [conv_zero]; omega
    | succ j => rw [step]; omega
  intro i j ij
  have b : budget i ≤ budget j := Nat.mul_le_mul (Nat.sub_le_sub_right ij 1)
    (sum_le_sum_of_subset (range_mono ij))
  have x := increasing ij
  have y := increasing (Nat.sub_le_sub_right ij 1)
  unfold previousCutoff
  omega

theorem cutoff_half {L : ℕ} (h : 4 ≤ L) :
    cutoff L - 1 = (previousCutoff L - 1)/2 := by
  have large : 8 ≤ ∑ j ∈ range L, majorH j :=
    le_trans (by decide +kernel : 8 ≤ ∑ j ∈ range 3, majorH j)
      (sum_le_sum_of_subset (range_mono (by omega)))
  have b : (L-1)*8 ≤ budget L := Nat.mul_le_mul_left _ large
  unfold cutoff previousCutoff
  omega

theorem cutoff_lt_previous {L : ℕ} (h : 4 ≤ L) : cutoff L < previousCutoff L := by
  have half := cutoff_half h
  have := (cutoff_bound (le_refl (cutoff L))).1
  omega

theorem majorBlock_bound (j : ℕ) : majorBlock j ≤ 4^j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [pow_succ']
    exact (upperRatio (fun i => i+2) 2 (fun i => by dsimp; omega) j).trans
      (Nat.mul_le_mul_left 4 ih)

theorem majorH_bound (j : ℕ) : majorH j ≤ (j+1)*4^j := by
  calc
    _ ≤ ∑ _i ∈ range (j+1), (4:ℕ)^j := by
      unfold majorH H conv
      refine sum_le_sum fun i hi => ?_
      refine (Nat.mul_le_mul (majorBlock_bound i) (majorBlock_bound (j-i))).trans ?_
      rw [← pow_add, Nat.add_sub_of_le (mem_range_succ_iff.mp hi)]
    _ = _ := by simp

theorem majorH_sum_bound (L : ℕ) : 3 * ∑ j ∈ range L, majorH j ≤ L*4^L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, mul_add, pow_succ]
    nlinarith only [ih, majorH_bound L, Nat.zero_le (4^L)]

theorem previousCutoff_improves {L : ℕ} (h : 4 ≤ L) : previousCutoff L < L^2*4^L := by
  have large : 4 ≤ 4^L := by
    simpa using Nat.pow_le_pow_right (n := 4) (by decide) (show 1 ≤ L by omega)
  have b : 3 * budget L ≤ L^2*4^L := by
    unfold budget
    rw [mul_left_comm, sq, mul_assoc L]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (majorH_sum_bound L)
  have prev : majorH (L-1) ≤ L*4^L := by
    refine (majorH_bound _).trans (Nat.mul_le_mul (by omega) ?_)
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have init : 2*L+10 < L^2*4^L := by
    exact lt_of_lt_of_le (by nlinarith : 2*L+10 < L^2*4) (Nat.mul_le_mul_left _ large)
  have last : 3 * (majorH L + majorH (L-1) + 1) < 2 * (L^2*4^L) := by
    have c := Nat.mul_lt_mul_of_pos_right (show 3*(2*L+2) < 2*L^2 by nlinarith)
      (show 0 < 4^L by omega)
    nlinarith only [c, majorH_bound L, prev, large]
  exact max_lt init (max_lt (by omega) (by omega))

theorem cutoff_improves {L : ℕ} (h : 4 ≤ L) : cutoff L < L^2*4^L :=
  (cutoff_lt_previous h).trans (previousCutoff_improves h)

theorem massBlock (j : ℕ) : mass (block j) ≤ majorBlock j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simpa only [block, pow_zero] using (mass_Xpow 0).le
    | succ j =>
      rw [block, majorBlock, expansion, conv]
      refine (mass_sum _ _).trans (sum_le_sum fun i _ => ?_)
      refine (mass_mul _ _).trans (Nat.mul_le_mul ?_ (ih (j-i) (by omega)))
      refine (mass_mul _ _).trans ?_
      rw [mass_Xpow, one_mul]
      refine (mass_sub _ _).trans ?_
      have x : mass X = 1 := by simpa only [pow_one] using mass_Xpow 1
      rw [x, mass_C]
      omega

theorem massSquare (j : ℕ) : mass (square j) ≤ majorH j := by
  unfold square majorH H conv
  refine (mass_sum _ _).trans (sum_le_sum fun i _ => ?_)
  exact (mass_mul _ _).trans (Nat.mul_le_mul (massBlock i) (massBlock (j-i)))

private theorem massLinear {L : ℕ} (c : ℕ → ℤ) (bound : ∀ j < L, (c j).natAbs ≤ L-1) :
    mass (∑ j ∈ range L, X^(L-1-j) * (C (c j) * square j)) ≤ budget L := by
  rw [budget, mul_sum]
  refine (mass_sum _ _).trans (sum_le_sum fun j hj => ?_)
  refine (mass_mul _ _).trans ?_
  rw [mass_Xpow, one_mul]
  refine (mass_mul _ _).trans (Nat.mul_le_mul ?_ (massSquare j))
  rw [mass_C]
  exact bound j (mem_range.mp hj)

theorem massCost {L : ℕ} {a : Seq} (ha : Shape L a) : mass (cost L a) ≤ budget L := by
  apply massLinear (fun j => (j:ℤ)+1-a j)
  intro j hj
  have := ha.1 j hj
  omega

/-- Subtract before taking absolute values. Each coefficient of a weight
is the difference of two digits, so one budget suffices for both words. -/
theorem massDiff {L : ℕ} {a b : Seq} (ha : Shape L a) (hb : Shape L b) :
    mass (cost L a - cost L b) ≤ budget L := by
  have eq : cost L a - cost L b =
      ∑ j ∈ range L, X^(L-1-j) * (C ((b j:ℤ)-a j) * square j) := by
    rw [cost, cost, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sub, ← sub_mul, ← map_sub, show (j:ℤ)+1-a j-((j:ℤ)+1-b j) = (b j:ℤ)-a j by ring]
  rw [eq]
  apply massLinear (fun j => (b j:ℤ)-a j)
  intro j hj
  have := ha.1 j hj
  have := hb.1 j hj
  omega

end HT.Stable
