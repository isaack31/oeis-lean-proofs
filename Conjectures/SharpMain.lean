import Conjectures.SharpOrder
import Conjectures.StableTen

/-! From a coefficient certificate to a complete ranking of matrices, and
from a single crossing to the sharp threshold among *all* fixed suffix lists. -/
namespace HT.Stable.Sharp
open Polynomial

set_option maxHeartbeats 800000 in
theorem certify {m L D C n : ℕ} {w f : Table} (hl : 1 ≤ L)
    (model : Model L D w) (ok : ordered m L w f = true)
    (counts : ∀ j < L, ∃ c, column m L w f j c)
    (gap : ∀ t : ℤ, 0 ≤ t → (t+D)*(cost L (f m)).eval (t+D) < (edge L).eval (t+D))
    (low : ∀ t : ℤ, 0 ≤ t → (cost L (f m)).eval (t+D) ≤ (C:ℤ)*(t+D)^(L-1))
    (fit : 2*L+10 ≤ D) (sm : 3*C ≤ 5*D) (hd : D ≤ n+1) :
    Ranks (fun i : Fin (m+1) => entry n L (f i)) := by
  let t := (n:ℤ)+1-D
  have pos : 0 ≤ t := by unfold t; omega
  have z := gap t pos
  have price := low t pos
  rw [show t + ↑D = (n:ℤ)+1 by unfold t; omega] at z price
  have edgeLt : (ht n (n+1) (adjacent n (n-L))).permanent <
      (entry n L (f m)).permanent := by
    rw [boundary_entry (by omega)]
    have lt := mul_lt_mul_of_pos_left z (show (0:ℤ) < ((n:ℤ)+1)^(n-(L+1)) by positivity)
    rw [← mul_assoc, ← pow_succ, show n-(L+1)+1=n-L by omega,
      ← cost_eval n L _ (by omega) (by omega), ← boundary_cost hl,
      ← cost_eval n (L+1) _ (by omega) (by omega), lossAt, lossAt] at lt
    omega
  have ord : StrictAnti (fun i : Fin (m+1) => (entry n L (f i)).permanent) := by
    intro i j ij
    exact better model hl (by omega) hd (chain ok (Fin.lt_iff_val_lt_val.mp ij) (by omega))
  refine ⟨fun i => admissibleEntry (by omega) (legal_rows ok i (by omega)), ord, ?_⟩
  rintro M ⟨b, a, permutes, rfl⟩
  have v := valid_iff_perm.mpr permutes
  rcases lt_or_ge (ht n b a).permanent (entry n L (f m)).permanent with below | close
  · right
    intro i
    have le := ord.antitone (Fin.le_last i)
    exact below.trans_le le
  left
  by_cases hb : b = n+1
  · subst b
    have beats := edgeLt.trans_le close
    rw [formula, formula] at beats
    rcases prefixBarrier (by omega) (by omega : 2 ≤ n-L) (by omega) v beats.le with pre | eq
    · obtain ⟨σ,post⟩ := asWord (suffixShape (by omega : L ≤ n) v pre)
      by_cases marked : ∃ j < L, line m L w f j ≤ score (w j) (word σ) L
      · obtain ⟨j,hj,high⟩ := marked
        obtain ⟨c,col⟩ := counts j hj
        obtain ⟨i,same⟩ := fill hl ok hj col σ high
        exact ⟨i, entryCongr pre (fun k hk => (post k hk).trans (same k hk))⟩
      · rw [entryCongr pre post] at close
        exfalso
        refine close.not_gt (better model hl (by omega) hd ?_)
        intro j hj
        have h : score (w j) (word σ) L < line m L w f j :=
          lt_of_not_ge (fun ge => marked ⟨j, hj, ge⟩)
        unfold line at h
        unfold bonus
        split_ifs at * <;> omega
    · have bad := congrArg Matrix.permanent (ht_congr (b := n+1) eq)
      rw [formula, formula] at bad
      exact False.elim (beats.ne bad.symm)
  · have := v.sub
    exact False.elim (close.not_gt (belowSuffix (by omega) v (by omega) hl
      (by omega) price (by omega)))

/-- No width or digit restriction on competing templates. Each fixed
list must give the complete strict ranking from order N onwards. -/
def Stabilizes (r N : ℕ) : Prop :=
  ∃ L, ∃ f : Fin r → Seq, ∀ n : ℕ, N ≤ n → Ranks (fun i => entry n L (f i))

/-- The last m entries of the first row determine the smaller template. -/
theorem restrict {n m L K : ℕ} {f g : Seq} (le : m ≤ n)
    (eq : entry n L f = entry n K g) : entry m L f = entry m K g := by
  apply ht_congr
  intro i hi
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n-m+i, by omega⟩
  have e := congrArg (fun M : Mat n => M a b) eq
  change put n L f (n-m+i) = put n K g (n-m+i) at e
  simp only [put, show n-1-(n-m+i) = m-1-i by omega, show n-(n-m+i) = m-i by omega] at e
  exact e

theorem sharp {r L n : ℕ} {f : Fin r → Seq}
    (stable : ∀ k : ℕ, n+1 ≤ k → Ranks (fun i => entry k L (f i)))
    (i j : Fin r) (ij : i < j)
    (cross : (entry n L (f i)).permanent < (entry n L (f j)).permanent) (N : ℕ) :
    Stabilizes r N ↔ n+1 ≤ N := by
  refine ⟨?_, fun le => ⟨L, f, fun k hk => stable k (le.trans hk)⟩⟩
  rintro ⟨K,g,all⟩
  by_contra! h
  have eq (a : Fin r) : entry n K (g a) = entry n L (f a) :=
    restrict (Nat.le_succ n) ((all _ (by omega : N ≤ n+1)).agree (stable _ le_rfl) a a rfl)
  have prev : (entry n K (g j)).permanent < (entry n K (g i)).permanent :=
    (all n (by omega)).2.1 ij
  rw [eq i, eq j] at prev
  exact cross.not_ge prev.le

end HT.Stable.Sharp
