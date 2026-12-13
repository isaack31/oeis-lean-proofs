import Conjectures.RankPoly

/-! A rank-dependent width test. Fix the large-weight entries first.
A branch with zero remaining target contributes a whole factorial.
A branch with an unreachable target contributes zero. The proof uses
the permutation decomposition, so no row can be counted twice. -/
namespace HT.Stable
open Polynomial Finset Equiv

abbrev Words (L : ℕ) := Equiv.Perm (Fin L)

/-- Leading coefficient of the weight at position j, counted from the right. -/
def weight : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | j+2 => (j+5)*2^j

theorem weight_eq (j : ℕ) : (square j).coeff j = (weight j : ℤ) := by
  match j with
  | 0 | 1 => norm_num [weight, square, block, sum_range_succ, coeff_sub, coeff_X, coeff_one]
  | j+2 => rw [square_top, weight]; push_cast; rfl

/-- Here the permutation is read left to right, unlike word. -/
def points {k : ℕ} (a : Fin k → ℕ) (σ : Words k) : ℕ :=
  ∑ i : Fin k, a (σ i) * weight (k-1-i.val)

def remaining {k : ℕ} (a : Fin (k+1) → ℕ) (p : Fin (k+1)) (j : Fin k) :=
  a (Equiv.swap 0 p j.succ)

theorem points_step {k : ℕ} (a : Fin (k+1) → ℕ) (p : Fin (k+1)) (σ : Words k) :
    points a (Perm.decomposeFin.symm (p, σ)) =
      a p * weight k + points (remaining a p) σ := by
  rw [points, Fin.sum_univ_succ, Perm.decomposeFin_symm_apply_zero]
  simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Perm.decomposeFin_symm_apply_succ,
    Fin.val_succ, ← Nat.sub_sub, points, remaining]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => by rw [Nat.sub_right_comm])

def weightSum (k : ℕ) := ∑ j ∈ range k, weight j

/-- Number of completions attaining at least target points, given the
remaining letters a in any order, each no larger than limit. -/
def countWords (limit : ℕ) : (k : ℕ) → (Fin k → ℕ) → ℕ → ℕ
  | 0, _, t => if t = 0 then 1 else 0
  | k+1, a, t =>
    if t = 0 then (k+1).factorial else
    if limit * weightSum (k+1) < t then 0 else
    ∑ p : Fin (k+1), countWords limit k (remaining a p) (t - a p * weight k)

theorem points_bound {k L : ℕ} {a : Fin k → ℕ} (bound : ∀ i, a i ≤ L) (σ : Words k) :
    points a σ ≤ L * weightSum k := by
  rw [points, weightSum, ← sum_range_reflect weight, ← Fin.sum_univ_eq_sum_range
    (fun j => weight (k-1-j)) k, mul_sum]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (bound _)

theorem countWords_eq {L : ℕ} (k : ℕ) (a : Fin k → ℕ) (bound : ∀ i, a i ≤ L) (t : ℕ) :
    countWords L k a t = ∑ σ : Words k, if t ≤ points a σ then 1 else 0 := by
  induction k generalizing t with
  | zero =>
    simp [countWords, points, Words]
  | succ k ih =>
    rw [countWords]
    split
    · subst t
      simp [Words, Fintype.card_perm]
    split
    · rename_i impossible
      exact (sum_eq_zero fun σ _ => if_neg (not_le.mpr
        ((points_bound bound σ).trans_lt impossible))).symm
    rw [← Equiv.sum_comp Perm.decomposeFin.symm, Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => ?_
    rw [ih (remaining a p) (fun j => bound (Equiv.swap 0 p j.succ))]
    refine sum_congr rfl fun σ _ => ?_
    rw [points_step]
    split_ifs <;> omega

/-- Points for the unmodified suffix, and the threshold that leaves two
units of slack against the leading coefficient of the outer swap. -/
def fullPoints (L : ℕ) := ∑ j ∈ range L, (j+1)*weight j
def target (L : ℕ) := fullPoints L + 2 - (L+4)*2^(L-3)
def letters (L : ℕ) (i : Fin L) := i.val+1
def capacity (L : ℕ) := countWords L L (letters L) (target L)

private theorem count_at_target (L : ℕ) :
    capacity L = Fintype.card {σ : Words L // target L ≤ points (letters L) σ} := by
  rw [capacity, countWords_eq (L := L) L (letters L) (fun i => i.isLt), sum_boole, Fintype.card_subtype]
  rfl

theorem points_top {L : ℕ} (σ : Words L) :
    (cost L (word (Fin.revPerm.trans σ))).coeff (L-1) =
      (fullPoints L : ℤ) - points (letters L) σ := by
  have eq : points (letters L) σ =
      ∑ j ∈ range L, word (Fin.revPerm.trans σ) j * weight j := by
    rw [points, ← Fin.sum_univ_eq_sum_range
      (fun j => word (Fin.revPerm.trans σ) j * weight j) L]
    apply Fintype.sum_equiv Fin.revPerm
    intro i
    rw [word, dif_pos (Fin.revPerm i).isLt]
    change (↑(σ i)+1)*weight (L-1-i.val) =
      (↑(σ i.rev.rev)+1)*weight i.rev.val
    rw [Fin.rev_rev, Fin.val_rev, Nat.add_comm i.val, Nat.sub_sub]
  rw [cost, finset_sum_coeff, eq, fullPoints, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  have e := coeff_X_pow_mul (C ((j:ℤ)+1-word (Fin.revPerm.trans σ) j) * square j) (L-1-j) j
  rw [show j+(L-1-j)=L-1 by omega, coeff_C_mul, weight_eq] at e
  rw [e, sub_mul]
  push_cast
  rfl

/-- The capacity test stated directly in the polynomial notation used
by the stabilization argument. Reversal just changes the reading direction. -/
abbrev Counted (L : ℕ) := {σ : Words L //
  (cost L (word σ)).coeff (L-1) + 2 ≤ ((L:ℤ)+4)*2^(L-3)}

theorem capacity_eq (L : ℕ) : capacity L = Fintype.card (Counted L) := by
  rw [count_at_target]
  refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.mulRight (Fin.revPerm : Words L)) ?_)
  intro σ
  change target L ≤ points (letters L) σ ↔
    (cost L (word (Fin.revPerm.trans σ))).coeff (L-1) + 2 ≤ ((L:ℤ)+4)*2^(L-3)
  rw [points_top, target]
  have cast : (((L+4)*2^(L-3) : ℕ):ℤ) = ((L:ℤ)+4)*2^(L-3) := by push_cast; rfl
  omega

theorem capacity_examples :
    capacity 4 = 9 ∧ capacity 5 = 30 ∧ capacity 6 = 104 ∧
    capacity 7 = 412 ∧ capacity 8 = 1870 := by decide +kernel

end HT.Stable
