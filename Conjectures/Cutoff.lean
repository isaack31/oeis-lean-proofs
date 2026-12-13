import Conjectures.RankPoly

/-! A computable stabilization bound. We retain all individual
coefficient majorants, instead of replacing them by powers of four. -/
namespace HT.Stable
open Polynomial Finset

def majorBlock (j : ℕ) := perm (fun i => i+2) j
def majorH := H (fun i => i+2) (fun i => i+2)
def budget (L : ℕ) := (L-1) * ∑ j ∈ range L, majorH j
def cutoff (L : ℕ) := max (2*L+10)
  (max (2*budget L + 1) (budget L + majorH L + majorH (L-1) + 1))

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

theorem cutoff_improves {L : ℕ} (h : 4 ≤ L) : cutoff L < L^2*4^L := by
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

theorem massCost {L : ℕ} {a : Seq} (ha : Shape L a) : mass (cost L a) ≤ budget L := by
  rw [budget, mul_sum, cost]
  refine (mass_sum _ _).trans (sum_le_sum fun j hj => ?_)
  refine (mass_mul _ _).trans ?_
  rw [mass_Xpow, one_mul]
  refine (mass_mul _ _).trans (Nat.mul_le_mul ?_ (massSquare j))
  rw [mass_C]
  have h := mem_range.mp hj
  have := ha.1 j h
  omega

end HT.Stable
