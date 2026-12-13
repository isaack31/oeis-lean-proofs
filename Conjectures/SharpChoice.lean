import Conjectures.SharpMain

/-! A ranked list solves a constrained problem as soon as a feasible row
occurs in the list. This works even if the predicate changes with n. -/
namespace HT.Stable.Sharp

def BestWith {n : ℕ} (p : Mat n → Prop) (A : Mat n) : Prop :=
  Admissible A ∧ p A ∧ ∀ B, Admissible B → p B → B ≠ A → B.permanent < A.permanent

theorem firstFit {n r : ℕ} {a : Fin r → Mat n} (ranked : Ranks a)
    (p : Mat n → Prop) (i : Fin r) (ok : p (a i)) (skip : ∀ j < i, ¬p (a j)) :
    BestWith p (a i) := by
  refine ⟨ranked.1 i, ok, ?_⟩
  intro B v fits ne
  rcases ranked.2.2 B v with ⟨j,rfl⟩ | less
  · rcases lt_trichotomy j i with lt | eq | gt
    · exact False.elim (skip j lt fits)
    · exact False.elim (ne (congrArg a eq))
    · exact ranked.2.1 gt
  · exact less i

/-- Number of choices on the link from the first site to the last slot. -/
def corner {n : ℕ} (pos : 0 < n) (A : Mat n) : ℕ := A ⟨0,pos⟩ ⟨n-1, by omega⟩

theorem firstCorner {n r L : ℕ} {f : Table} (pos : 0 < n) (hl : 1 ≤ L)
    (ranked : Ranks (fun i : Fin r => entry n L (f i)))
    (b : ℕ) (i : Fin r) (ok : b ≤ f i 0)
    (skip : every (fun j => decide (f j 0 < b)) i = true) :
    BestWith (fun A => b ≤ corner pos A) (entry n L (f i)) := by
  have read (j : Fin r) : corner pos (entry n L (f j)) = f j 0 := by
    change put n L (f j) (n-1) = _
    simp [put, show 0 < L by omega]
  apply firstFit ranked _ i
  · rw [read]; exact ok
  · intro j lt
    rw [read]
    exact not_le.mpr (of_decide_eq_true (every_eq skip j lt))

end HT.Stable.Sharp
