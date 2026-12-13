import Conjectures.Stability
import Conjectures.Ten

/-! Identify the first ten integer-key suffixes of the general theorem.
The same ten suffixes occur even when r and the working length increase. -/
namespace HT

private theorem nextRank {n r s : ℕ} {f : Fin r → Mat n} {g : Fin s → Mat n}
    (hf : Ranks f) (hg : Ranks g) (i : Fin r) (j : Fin s) (ij : i.val = j.val)
    (earlier : ∀ a b, a < i → a.val = b.val → f a = g b) :
    f i = g j ∨ (g j).permanent < (f i).permanent := by
  rcases hf.2.2 _ (hg.1 j) with ⟨k, eq⟩ | less
  · rcases lt_trichotomy k i with lt | rfl | gt
    · let b : Fin s := ⟨k.val, by omega⟩
      have bj : b < j := by change k.val < j.val; omega
      have same := eq.trans (earlier k b lt rfl)
      have ne : (g j).permanent < (g b).permanent := hg.2.1 bj
      exact False.elim (ne.ne (congrArg Matrix.permanent same))
    · exact Or.inl eq.symm
    · exact Or.inr (by rw [eq]; exact hf.2.1 gt)
  · exact Or.inr (less i)

/-- Strict complete rankings agree at every index they have in common. -/
theorem Ranks.agree {n r s : ℕ} {f : Fin r → Mat n} {g : Fin s → Mat n}
    (hf : Ranks f) (hg : Ranks g) (i : Fin r) (j : Fin s) (ij : i.val = j.val) :
    f i = g j := by
  suffices ∀ k : ℕ, ∀ a : Fin r, ∀ b : Fin s, a.val = k → b.val = k → f a = g b from
    this j.val i j ij rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a b ha hb
    rcases nextRank hf hg a b (ha.trans hb.symm)
      (fun x y lt eq => ih x.val (by omega) x y rfl eq.symm) with eq | less
    · exact eq
    rcases nextRank hg hf b a (hb.trans ha.symm)
      (fun x y lt eq => (ih x.val (by omega) y x eq.symm rfl).symm) with eq | more
    · exact eq.symm
    exact False.elim (less.not_ge more.le)

namespace Stable

private theorem readEnd (i : ℕ) {j : ℕ} (hj : 5 ≤ j) : ends 9 i j = j+1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hj
  unfold ends
  split <;> rfl

/-- Apply the general theorem with any r ≥ 10. Its first ten words are
exactly the displayed suffixes, extended by the original descending row. -/
theorem fixedRanksTen (r : ℕ) (hr : 10 ≤ r) :
    ∃ f : Fin r → Words (width r), FirstKeys f ∧
      (∀ i : Fin 10, word (f (i.castLE hr)) = ends 9 i) ∧
      ∀ n : ℕ, cutoff (width r) ≤ n+1 →
        Ranks (fun i => entry n (width r) (word (f i))) := by
  obtain ⟨f, keys, ranked⟩ := fixedRanks r
  refine ⟨f, keys, ?_, ranked⟩
  intro i
  funext j
  let n := cutoff (width r) + j + 9
  have large := ranked n (by unfold n; omega)
  have small := tenLarge n (by unfold n; omega)
  have same := large.agree small (i.castLE hr) i rfl
  have lt : j < n := by unfold n; omega
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n-1-j, by omega⟩
  have val := congrArg (fun M : Mat n => M a b) same
  change put n (width r) (word (f (i.castLE hr))) (n-1-j) = put n 5 (ends 9 i) (n-1-j) at val
  rw [put, put, show n-1-(n-1-j)=j by omega, show n-(n-1-j)=j+1 by omega] at val
  by_cases short : j < width r
  · rw [if_pos short] at val
    split at val
    · exact val
    · exact val.trans (readEnd _ (by omega)).symm
  · rw [if_neg short] at val
    simp only [word, dif_neg short]
    split at val
    · exact val
    · exact (readEnd _ (by omega)).symm

#print axioms fixedRanksTen
end Stable
end HT
