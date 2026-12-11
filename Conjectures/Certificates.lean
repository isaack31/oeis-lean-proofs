import Conjectures.Counting

/-! Small, independently checkable certificates. No correctness assumption
about the search program, the sorting key, or coordinate bounds is needed. -/
namespace Polyomino

/-- Stable radix passes on signed differences. Even in the event of a
collision, success proves equality with multiplicities. -/
def sortDiff (xs : Cells) : Nat → Cells
  | 0 => xs
  | k+1 =>
    let ys := sortDiff xs k
    let pick := fun p : Point => ((p.1+32).toNat * 64 + (p.2+32).toNat).testBit k
    ys.filter pick ++ ys.filter (fun p => !pick p)

theorem sorted_perm (xs : Cells) (k) : (sortDiff xs k).Perm xs := by
  induction k with
  | zero => exact .refl _
  | succ k ih => exact (List.filter_append_perm _ (sortDiff xs k)).trans ih

def table (s t : Cells) := sortDiff (cross s t) 12

theorem same_of_table {s t u v} (h : table s t = table u v) : Same s t u v := by
  have a : (table s t).Perm (cross s t) := sorted_perm _ _
  rw [h] at a
  exact a.symm.trans (sorted_perm _ _)

/-- Finite hypotheses sufficient for the two baseline conditions. -/
theorem based_of_checks {b n s} (len : List.length s = n) (nd : s.Nodup)
    (gr : check s) (lo : ∀ p ∈ s, 0 ≤ p.2)
    (up : ∀ p ∈ s, p.2 = 0 → p ∈ band b) (dn : ∀ p ∈ band b, p ∈ s) :
    Based b n s :=
  ⟨⟨len, nd, grows gr⟩,lo,fun _ => ⟨fun h => up _ h rfl, dn _⟩⟩

/-- For individual pairs we can also exclude every symmetry of the square.
The image of one fixed anchor determines the translation. -/
def rejects (s t : Cells) (p : Point) (d : Fin 8) : Bool :=
  t.all fun q => s.any fun x => !(t.contains (tr (diff q (orient d p)) (orient d x)))

def Incongruent (s t : Cells) : Prop :=
  ∀ d a, ¬ ∀ p ∈ s, tr a (orient d p) ∈ t

theorem rejects_sound {s t : Cells} (p : Point) (hp : p ∈ s)
    (ok : ∀ d, rejects s t p d) : Incongruent s t := by
  intro d a inc
  obtain ⟨x,hx,miss⟩ := List.any_eq_true.mp (List.all_eq_true.mp (ok d) _ (inc p hp))
  have sub : diff (tr a (orient d p)) (orient d p) = a := by simp [diff,tr]
  rw [sub] at miss
  simp [inc x hx] at miss

def StrongPair (n : Nat) : Prop :=
  ∃ s t, PairAt n s t ∧ Incongruent s t

theorem strong_of_checks {n s t} (hs : Shape n s) (ht : Shape n t)
    (eq : table s s = table t t) (h : Incongruent s t) : StrongPair n := by
  refine ⟨s,t,⟨hs,ht,fun v => List.Perm.count_eq (same_of_table eq) v,?_⟩,h⟩
  intro neg a inc
  cases neg
  · exact h 0 a inc
  · apply h 2 a
    intro p hp
    simpa [orient,move,diff,tr,sub_eq_add_neg] using inc p hp

theorem StrongPair.ambiguous {n} (h : StrongPair n) : Ambiguous n := by
  obtain ⟨s,t,p,_⟩ := h
  exact ⟨s,t,p⟩

end Polyomino
