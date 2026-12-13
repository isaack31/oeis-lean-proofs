import Conjectures.Second
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.FinRange

/-! Small orders, checked by kernel reduction on lists of permutations.
All indices outside the matrix are discarded before comparing rows. -/

namespace HT

private def encode (n b : ℕ) (a : Seq) : List ℕ :=
  b :: List.ofFn (fun i : Fin n => a i)

private theorem covers {n b : ℕ} {a : Seq} (v : Valid n b a) :
    encode n b a ∈ (List.range' 1 (n+1)).permutations' := by
  have nd : (encode n b a).Nodup := by
    rw [encode, List.nodup_cons, List.nodup_ofFn]
    constructor
    · simp only [List.mem_ofFn, not_exists]
      exact fun i => v.away i i.isLt
    · exact fun i j h => Fin.ext (v.inj _ i.isLt _ j.isLt h)
  apply List.mem_permutations'.mpr
  apply List.Subperm.perm_of_length_le (nd.subperm ?_)
  · simp [encode]
  intro x hx
  have h : 1 ≤ x ∧ x ≤ n+1 := by
    simp only [encode, List.mem_cons, List.mem_ofFn] at hx
    rcases hx with rfl | ⟨i, rfl⟩
    · exact v.sub
    · exact v.bound _ i.isLt
  exact List.mem_range'.mpr ⟨x-1, by omega, by omega⟩

private def score (n : ℕ) (l : List ℕ) :=
  perm (W (l[0]?.getD 0) fun i => l[i+1]?.getD 0) n

private theorem score_eq (n b : ℕ) (a : Seq) :
    score n (encode n b a) = (ht n b a).permanent := by
  unfold score encode
  rw [← formula]
  apply congrArg Matrix.permanent
  apply ht_congr
  intro i hi
  simp [hi]

private def checkSmall (n r : ℕ) (s : List ℕ) : Bool :=
  ((List.range' 1 (n+1)).permutations').all fun l =>
    decide (score n l < r) || l == s || decide (score n l = perm (B n) n)

private theorem certify {n b r : ℕ} {a : Seq} (hn : n < 7) (v : Valid n b a)
    (value : perm (W b a) n = r) (below : r < perm (B n) n)
    (cert : checkSmall n r (encode n b a) = true) : UniqueSecond n b a := by
  unfold UniqueSecond winningSub winningRow
  rw [if_neg (by omega), if_neg (by omega), formula, formula, value]
  refine ⟨v, below, ?_⟩
  intro c x vx h lo
  have q := List.all_eq_true.mp cert _ (covers vx)
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, score_eq] at q
  rw [formula] at h
  rcases q with (lt | eq) | eq
  · exact False.elim (lt.not_ge lo)
  · simp only [encode, List.cons.injEq] at eq
    obtain ⟨rfl, e⟩ := eq
    apply ht_congr
    intro i hi
    have same := congrArg (fun l : List ℕ => l[i]?) e
    simpa [List.getElem?_ofFn, hi] using same
  · rw [formula] at eq
    exact False.elim (h.ne eq)

def secondSub (n : ℕ) := if 8 ≤ n then n+1 else if n = 3 then 2 else n

def secondRow (n : ℕ) : Seq :=
  if 8 ≤ n then swapped n else if n = 7 then alt n else
  if n = 3 then fun i => if i = 0 then 4 else if i = 1 then 3 else 1
  else fun i => if i = 0 then n+1 else swapped n i

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem smallOrders (n : ℕ) (lo : 3 ≤ n) (hi : n < 7) :
    UniqueSecond n (secondSub n) (secondRow n) := by
  have v : Valid n (secondSub n) (secondRow n) := by
    unfold secondSub secondRow
    simp only [if_neg (show ¬ 8 ≤ n by omega), if_neg (show n ≠ 7 by omega)]
    by_cases three : n = 3
    · simp only [if_pos three]
      constructor <;> intros <;> (try split_ifs at *) <;> omega
    · simp only [if_neg three]
      constructor <;> (try unfold swapped) <;> intros <;> (try split_ifs at *) <;> omega
  interval_cases n
  · exact certify (by decide) v (r := 116) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact certify (by decide) v (r := 1957) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact certify (by decide) v (r := 46106) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact certify (by decide) v (r := 1336975) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

/-- Complete classification for every order with a unique maximum. -/
theorem secondPermanent (n : ℕ) (hn : 3 ≤ n) :
    UniqueSecond n (secondSub n) (secondRow n) := by
  by_cases h : 8 ≤ n
  · simpa only [secondSub, secondRow, if_pos h] using secondLarge n h
  by_cases e : n = 7
  · subst n
    exact secondSeven
  exact smallOrders n hn (by omega)

/-- At order two the two possible scores are 11 and 7. Both orders of
the remaining two entries work for each choice of main diagonal. -/
theorem secondTwo (b : ℕ) (a : Seq) (v : Valid 2 b a) :
    (ht 2 b a).permanent = if a 0 = 3 then 11 else 7 := by
  have hb := v.sub
  have h₀ := v.bound 0 (by decide)
  have h₁ := v.bound 1 (by decide)
  have x := v.away 0 (by decide)
  have y := v.away 1 (by decide)
  have z : a 0 ≠ a 1 := fun e => Nat.zero_ne_one (v.inj 0 (by decide) 1 (by decide) e)
  rw [formula]
  simp only [perm, col, W, Nat.zero_add, pow_zero, pow_one, one_mul]
  have cases : (b = 1 ∨ b = 2 ∨ b = 3) ∧ (a 0 = 1 ∨ a 0 = 2 ∨ a 0 = 3) := by omega
  rcases cases with ⟨hb | hb | hb, he | he | he⟩ <;> rw [hb, he] <;> norm_num <;> omega

/-- The two displayed matrices are admissible, strictly ranked and the only
ones at or above the second score. No optimality hypothesis is needed. -/
theorem twoHighest (n : ℕ) (hn : 3 ≤ n) :
    let F := ht n (winningSub n) (winningRow n)
    let S := ht n (secondSub n) (secondRow n)
    Valid n (winningSub n) (winningRow n) ∧ Valid n (secondSub n) (secondRow n) ∧
    S.permanent < F.permanent ∧
    ∀ b a, Valid n b a → S.permanent ≤ (ht n b a).permanent →
      ht n b a = F ∨ ht n b a = S := by
  obtain ⟨vf, win⟩ := uniqueMaximumPermanent n hn
  obtain ⟨vs, lt, second⟩ := secondPermanent n hn
  refine ⟨vf, vs, lt, ?_⟩
  intro b a v h
  rcases lt_or_ge (ht n b a).permanent (ht n (winningSub n) (winningRow n)).permanent with l | g
  · exact Or.inr (second b a v l h)
  · exact Or.inl (win b a v g).2.2

/-- Precisely four assignments have the second score at order two. -/
theorem secondTwoCases (b : ℕ) (a : Seq) :
    Valid 2 b a ∧ (ht 2 b a).permanent = 7 ↔
      (b = 2 ∧ a 0 = 1 ∧ a 1 = 3) ∨ (b = 3 ∧ a 0 = 1 ∧ a 1 = 2) ∨
      (b = 1 ∧ a 0 = 2 ∧ a 1 = 3) ∨ (b = 3 ∧ a 0 = 2 ∧ a 1 = 1) := by
  constructor
  · rintro ⟨v, e⟩
    rw [secondTwo b a v] at e
    have := v.sub
    have := v.bound 0 (by decide)
    have := v.bound 1 (by decide)
    have := v.away 0 (by decide)
    have := v.away 1 (by decide)
    have : a 0 ≠ a 1 := fun h => Nat.zero_ne_one (v.inj 0 (by decide) 1 (by decide) h)
    split at e <;> omega
  · intro h
    have v : Valid 2 b a := by
      constructor
      · omega
      · intro i hi
        interval_cases i <;> omega
      · intro i hi
        interval_cases i <;> omega
      · intro i hi j hj
        interval_cases i <;> interval_cases j <;> omega
    exact ⟨v, (secondTwo b a v).trans (if_neg (by omega))⟩

#print axioms twoHighest
#print axioms secondTwoCases
#print axioms secondPermanent
#print axioms swapLoss
#print axioms secondTwo
end HT
