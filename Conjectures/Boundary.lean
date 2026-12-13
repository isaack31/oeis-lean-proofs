import Conjectures.Cutoff
import Conjectures.Barrier

/-! The exact cost of leaving a suffix of length L and the exclusion
of smaller subdiagonals, both in the original matrix model. -/
namespace HT.Stable
open Polynomial Finset

def outside (L : ℕ) : Seq := fun i =>
  if i = L then L else if i+1 = L then L+1 else i+1

noncomputable def edge (L : ℕ) : Polynomial ℤ := square L - X * square (L-1)

theorem boundary_entry {n L : ℕ} (h : L+1 ≤ n) :
    ht n (n+1) (adjacent n (n-L)) = entry n (L+1) (outside L) := by
  apply entryCongr
  · intro i hi
    unfold adjacent best
    split_ifs <;> omega
  · intro i hi
    unfold adjacent outside
    split_ifs <;> omega

theorem boundary_cost {L : ℕ} (h : 1 ≤ L) :
    cost (L+1) (outside L) = edge L := by
  have zero : cost (L-1) (outside L) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have := mem_range.mp hj
    have e : outside L j = j+1 := by unfold outside; split_ifs <;> omega
    simp [e]
  have pen : cost L (outside L) = -square (L-1) := by
    have s := cost_succ (L-1) (outside L)
    rw [Nat.sub_add_cancel h, zero] at s
    rw [s, show outside L (L-1) = L+1 by unfold outside; split_ifs <;> omega,
      show ((↑(L-1):ℤ)+1-↑(L+1:ℕ)) = -1 by omega]
    simp
  rw [cost_succ, pen, show outside L L = L by simp [outside], edge]
  simp
  ring

theorem mass_edge (L : ℕ) : mass (edge L) ≤ majorH L + majorH (L-1) := by
  refine (mass_sub _ _).trans (Nat.add_le_add (massSquare L) ((mass_mul _ _).trans ?_))
  rw [show mass X = 1 by simpa only [pow_one] using mass_Xpow 1, one_mul]
  exact massSquare _

theorem edge_deg {L : ℕ} (h : 1 ≤ L) : (edge L).natDegree ≤ L := by
  refine (natDegree_sub_le _ _).trans (max_le (square_deg _) (natDegree_mul_le.trans ?_))
  rw [natDegree_X]
  have := square_deg (L-1)
  omega

theorem edge_top {L : ℕ} (h : 3 ≤ L) :
    (edge L).coeff L = ((L:ℤ)+4)*2^(L-3) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [edge, coeff_sub, show j+3-1=j+2 by omega, coeff_X_mul,
    square_top (j+1), square_top j, Nat.add_sub_cancel, pow_succ]
  push_cast
  ring

theorem power_bound (n : ℕ) (hn : 1 ≤ n) : (n+1)^n ≤ 3*n^n := by
  have aux (k : ℕ) (hk : k ≤ n) :
      n^2*(n+1)^k ≤ (n^2+n*k+k^2)*n^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have t : (n^2+n*k+k^2)*(n+1) ≤ (n^2+n*(k+1)+(k+1)^2)*n := by
        nlinarith [Nat.mul_le_mul_right k (show k ≤ n by omega)]
      rw [pow_succ (n+1) k, pow_succ n k]
      nlinarith only [Nat.mul_le_mul_right (n+1) (ih (by omega)), Nat.mul_le_mul_right (n^k) t]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hn (n := 2))
  exact (aux n le_rfl).trans (le_of_eq (by ring))

theorem belowSuffix {n k b t : ℕ} {f a : Seq}
    (hn : 9 ≤ n) (v : Valid n b a) (hb : b ≤ n) (hk : 1 ≤ k)
    (fit : 2*k ≤ n+1) (price : (cost k f).eval ((n:ℤ)+1) ≤ (t:ℤ)*((n:ℤ)+1)^(k-1))
    (small : 3*t ≤ 5*(n+1)) :
    (ht n b a).permanent < (entry n k f).permanent := by
  have low := largerGap n b a hn v hb
  have aux : t*(n+1)^(n-1) ≤ 5*n^n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    calc
      _ ≤ t*(3*n^n) := Nat.mul_le_mul_left _ (power_bound n (by omega))
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right (n^n) small]
  have e := cost_eval n k f (by omega) fit
  have p := mul_le_mul_of_nonneg_left price (show (0:ℤ) ≤ ((n:ℤ)+1)^(n-k) by positivity)
  rw [← e, mul_left_comm, ← pow_add, show n-k+(k-1)=n-1 by omega] at p
  have a' : (t:ℤ)*((n:ℤ)+1)^(n-1) ≤ 5*(n:ℤ)^n := by exact_mod_cast aux
  have b' := p.trans a'
  rw [lossAt] at b'
  have r : ((ht n b a).permanent : ℤ) + 5*(n:ℤ)^n <
      ((ht n (n+1) (best n)).permanent : ℤ) := by exact_mod_cast low
  omega

/-- Order by polynomial loss is exactly reverse permanent order. -/
theorem byCost {n k : ℕ} {a f : Seq} (hn : 1 ≤ n) (fit : 2*k ≤ n+1)
    (lt : (cost k a).eval ((n:ℤ)+1) < (cost k f).eval ((n:ℤ)+1)) :
    (entry n k f).permanent < (entry n k a).permanent := by
  have p := mul_lt_mul_of_pos_left lt (show (0:ℤ) < ((n:ℤ)+1)^(n-k) by positivity)
  rw [← cost_eval n k a hn fit, ← cost_eval n k f hn fit, lossAt, lossAt] at p
  omega

end HT.Stable
