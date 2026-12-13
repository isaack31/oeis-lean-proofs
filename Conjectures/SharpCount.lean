import Conjectures.Capacity

/-! Exact cardinalities for arbitrary nonnegative positional scores.
The same decomposition used for the sufficient cutoff now applies to
each coefficient of a translated loss polynomial. -/
namespace HT.Stable.Sharp
open Finset Equiv

def score (w f : Seq) : ℕ → ℕ
  | 0 => 0
  | k+1 => score w f k + w k * f k

theorem score_eq (w f : Seq) (k : ℕ) :
    score w f k = ∑ i ∈ range k, w i * f i := by
  induction k with
  | zero => simp [score]
  | succ k ih => rw [score, ih, sum_range_succ]

theorem score_congr {f g : Seq} {k : ℕ} (h : ∀ i < k, f i = g i) (w : Seq) :
    score w f k = score w g k := by
  rw [score_eq, score_eq]
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

def pointsAt (w : Seq) {k : ℕ} (a : Fin k → ℕ) (σ : Words k) : ℕ :=
  ∑ i : Fin k, w (k-1-i.val) * a (σ i)

theorem points_step (w : Seq) {k : ℕ} (a : Fin (k+1) → ℕ) (p : Fin (k+1)) (σ : Words k) :
    pointsAt w a (Perm.decomposeFin.symm (p, σ)) =
      w k * a p + pointsAt w (remaining a p) σ := by
  rw [pointsAt, Fin.sum_univ_succ, Perm.decomposeFin_symm_apply_zero]
  simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Perm.decomposeFin_symm_apply_succ,
    Fin.val_succ, ← Nat.sub_sub, pointsAt, remaining]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => by rw [Nat.sub_right_comm])

theorem points_bound (w : Seq) {k L : ℕ} {a : Fin k → ℕ}
    (bound : ∀ i, a i ≤ L) (σ : Words k) :
    pointsAt w a σ ≤ score w (fun _ => L) k := by
  rw [pointsAt, score_eq, ← sum_range_reflect, ← Fin.sum_univ_eq_sum_range
    (fun j => w (k-1-j) * L) k]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (bound _)

def count (w : Seq) (L : ℕ) : (k : ℕ) → (Fin k → ℕ) → ℕ → ℕ
  | 0, _, t => if t = 0 then 1 else 0
  | k+1, a, t =>
    if t = 0 then (k+1).factorial else
    if score w (fun _ => L) (k+1) < t then 0 else
    ∑ p : Fin (k+1), count w L k (remaining a p) (t - w k * a p)

theorem count_eq (w : Seq) {L : ℕ} (k : ℕ) (a : Fin k → ℕ)
    (bound : ∀ i, a i ≤ L) (t : ℕ) :
    count w L k a t = ∑ σ : Words k, if t ≤ pointsAt w a σ then 1 else 0 := by
  induction k generalizing t with
  | zero => simp [count, pointsAt, Words]
  | succ k ih =>
    rw [count]
    split
    · subst t
      simp [Words, Fintype.card_perm]
    split
    · rename_i impossible
      exact (sum_eq_zero fun σ _ => if_neg (not_le.mpr
        ((points_bound w bound σ).trans_lt impossible))).symm
    rw [← Equiv.sum_comp Perm.decomposeFin.symm, Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => ?_
    rw [ih (remaining a p) (fun j => bound (Equiv.swap 0 p j.succ))]
    refine sum_congr rfl fun σ _ => ?_
    rw [points_step]
    split_ifs <;> omega

def total (L : ℕ) (w : Seq) (t : ℕ) := count w L L (letters L) t

theorem total_eq (L : ℕ) (w : Seq) (t : ℕ) :
    total L w t = Fintype.card {σ : Words L // t ≤ score w (word σ) L} := by
  have eq (σ : Words L) : pointsAt w (letters L) σ =
      score w (word (Fin.revPerm.trans σ)) L := by
    rw [pointsAt, score_eq, ← Fin.sum_univ_eq_sum_range
      (fun j => w j * word (Fin.revPerm.trans σ) j) L]
    apply Fintype.sum_equiv Fin.revPerm
    intro i
    rw [word, dif_pos (Fin.revPerm i).isLt]
    change w (L-1-i.val)*(↑(σ i)+1) =
      w i.rev.val*(↑(σ i.rev.rev)+1)
    rw [Fin.rev_rev, Fin.val_rev, Nat.add_comm i.val, Nat.sub_sub]
  rw [total, count_eq w _ _ (fun i => show letters L i ≤ L from i.isLt)]
  calc
    _ = ∑ σ : Words L, if t ≤ score w (word σ) L then 1 else 0 := by
      apply Fintype.sum_equiv (Equiv.mulRight (Fin.revPerm : Words L))
      intro σ
      rw [eq]
      rfl
    _ = _ := by rw [sum_boole, Fintype.card_subtype]; rfl

end HT.Stable.Sharp
