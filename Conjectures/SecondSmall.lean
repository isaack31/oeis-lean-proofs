import Conjectures.Second

/-! Small orders. Prefix dominance reduces n = 3,...,6 to 2n−1
comparison rows per order. The independent Python check still tests
every permutation. -/

namespace HT
open Finset

/-- At fixed subdiagonal, a prefix bound by a comparison row starting
at or above b forces a strict score loss unless the rows agree.
The comparison row itself need not be a permutation. -/
private theorem matchRow {n b : ℕ} {a c : Seq} (hn : 3 ≤ n)
    (v : Valid n b a) (hc : b ≤ c 0)
    (pre : ∀ j ≤ n, ∑ i ∈ range j, a i ≤ ∑ i ∈ range j, c i)
    (rev : perm (W b c) n ≤ perm (W b a) n) :
    ∀ i < n, a i = c i := by
  cases n with
  | zero => omega
  | succ m =>
    have := v.sub
    refine rowUnique v hn (by omega) (by omega) ?_ pre rev
    intro i hi _
    cases i with
    | zero => omega
    | succ k =>
      rw [expansion _ (k+1), step, show W b c 0 = c 0 by simp [W]]
      exact (Nat.mul_le_mul_right _ hc).trans (Nat.le_add_left _ _)

/-- The decreasing row obtained by omitting b from n+1,...,1. -/
private def sortedRow (n b : ℕ) : Seq := fun i =>
  n-i + if i < n+1-b then 1 else 0

private theorem sortedPrefix {n b : ℕ} {a : Seq} (v : Valid n b a)
    (j : ℕ) (hj : j ≤ n) :
    ∑ i ∈ range j, a i ≤ ∑ i ∈ range j, sortedRow n b i := by
  by_cases h : j ≤ n+1-b
  · have t := topSum a (n+1) j (by omega)
      (fun i hi => (v.bound i (by omega)).2)
      (fun i hi k hk => v.inj i (by omega) k (by omega))
    refine t.trans_eq (sum_congr rfl fun i hi => ?_)
    have := mem_range.mp hi
    rw [sortedRow, if_pos (by omega)]
    omega
  · have e : {i ∈ range j | i < n+1-b} = range (n+1-b) := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    simp only [sortedRow, sum_add_distrib, sum_boole, e, card_range, Nat.cast_id]
    have := withSub v hj
    omega

private theorem altPrefix {n : ℕ} {a : Seq} (v : Valid n n a) (j : ℕ) (hj : j ≤ n) :
    ∑ i ∈ range j, a i ≤ ∑ i ∈ range j, alt n i := by
  simpa only [sortedRow, alt, show n+1-n = 1 by omega, Nat.lt_one_iff] using sortedPrefix v j hj

/-- Take one unit from position k-1 of B and give it to position k.
This lowers exactly the prefix of length k. When k = 1 the two leading
entries become n,n, a useful bound even though the row is inadmissible. -/
private def transfer (n k : ℕ) : Seq := fun i =>
  alt n i + (if i = k then 1 else 0) - (if i = k-1 then 1 else 0)

private theorem transferPrefix {n k : ℕ} {a : Seq} (v : Valid n n a)
    (hk : 1 ≤ k)
    (deficit : ∑ i ∈ range k, a i < ∑ i ∈ range k, alt n i)
    (j : ℕ) (hj : j ≤ n) :
    ∑ i ∈ range j, a i ≤ ∑ i ∈ range j, transfer n k i := by
  have le := altPrefix v j hj
  have eq : (∑ i ∈ range j, transfer n k i) + (∑ i ∈ range j, if i = k-1 then 1 else 0) =
      (∑ i ∈ range j, alt n i) + (∑ i ∈ range j, if i = k then 1 else 0) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => Nat.sub_add_cancel ?_
    have := mem_range.mp hi
    unfold alt
    split_ifs <;> omega
  simp only [sum_ite_eq', mem_range] at eq
  by_cases e : j = k
  · subst j
    split_ifs at eq <;> omega
  · split_ifs at eq <;> omega

/-- A nonmaximal score at b = n forces a deficit before the last prefix.
The total sums agree because both assignments permute the same list. -/
private theorem missingPrefix {n : ℕ} {a : Seq} (v : Valid n n a)
    (below : (ht n n a).permanent < (ht n n (alt n)).permanent) :
    ∃ k, 1 ≤ k ∧ k < n ∧ ∑ i ∈ range k, a i < ∑ i ∈ range k, alt n i := by
  by_contra! h
  have total := ((valid_iff_perm.mp v).trans
    (valid_iff_perm.mp (legalAlt n v.sub.1)).symm).sum_eq
  simp only [List.sum_cons, Nat.add_right_inj, List.sum_ofFn, Fin.sum_univ_eq_sum_range] at total
  have equal (k : ℕ) (hk : k ≤ n) :
      ∑ i ∈ range k, a i = ∑ i ∈ range k, alt n i := by
    rcases hk.eq_or_lt with rfl | lt
    · exact total
    by_cases zero : k = 0
    · simp [zero]
    exact le_antisymm (altPrefix v k hk) (h k (by omega) lt)
  apply below.ne
  apply congrArg Matrix.permanent
  apply ht_congr
  intro i hi
  have t := equal (i+1) hi
  rw [sum_range_succ, sum_range_succ, equal i hi.le] at t
  exact Nat.add_left_cancel t

def secondSub (n : ℕ) := if 8 ≤ n then n+1 else if n = 3 then 2 else n

def secondRow (n : ℕ) : Seq :=
  if 8 ≤ n then swapped n else if n = 7 then alt n else
  if n = 3 then fun i => if i = 0 then 4 else if i = 1 then 3 else 1
  else fun i => if i = 0 then n+1 else swapped n i

/-- Each comparison row either scores strictly less than the proposed
second matrix or describes that very matrix. -/
private abbrev Fits (n b : ℕ) (c : Seq) : Prop :=
  perm (W b c) n < perm (W (secondSub n) (secondRow n)) n ∨
    (b = secondSub n ∧ ∀ i : Fin n, c i = secondRow n i)

/-- The only finite score comparisons at orders three through six.
Besides B itself, we check A, the n-1 decreasing rows and n-1 transfers. -/
private theorem smallTable (n : ℕ) (lo : 3 ≤ n) (hi : n < 7) :
    perm (W (secondSub n) (secondRow n)) n < perm (B n) n ∧
    perm (A n) n < perm (W (secondSub n) (secondRow n)) n ∧
    ∀ j : Fin (n-1), Fits n (j.val+1) (sortedRow n (j.val+1)) ∧
      Fits n n (transfer n (j.val+1)) := by
  interval_cases n <;> decide +kernel

/-- Turn the bound for a comparison row into a classification of all
assignments it dominates. In particular this rules out ties. -/
private theorem exactRow {n b : ℕ} {a c : Seq} (hn : 3 ≤ n)
    (v : Valid n b a) (hc : b ≤ c 0)
    (pre : ∀ j ≤ n, ∑ i ∈ range j, a i ≤ ∑ i ∈ range j, c i)
    (fits : Fits n b c)
    (close : perm (W (secondSub n) (secondRow n)) n ≤ perm (W b a) n) :
    ht n b a = ht n (secondSub n) (secondRow n) := by
  rcases fits with lt | ⟨e, row⟩
  · have same := ht_congr (b := b) (matchRow hn v hc pre (lt.le.trans close))
    rw [← formula n b a, same, formula] at close
    exact False.elim (lt.not_ge close)
  · have ref : ht n b c = ht n (secondSub n) (secondRow n) := by
      rw [e]
      exact ht_congr (fun i hi => row ⟨i, hi⟩)
    rw [← formula, ← ref, formula] at close
    exact (ht_congr (matchRow hn v hc pre close)).trans ref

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
  obtain ⟨lt, top, table⟩ := smallTable n lo hi
  unfold UniqueSecond winningSub winningRow
  rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨v, by rw [formula, formula]; exact lt, ?_⟩
  intro b a va below close
  rw [formula, formula] at close
  have := va.sub
  have tests (j : ℕ) (hj : 1 ≤ j) (jn : j < n) :
      Fits n j (sortedRow n j) ∧ Fits n n (transfer n j) := by
    have t := table ⟨j-1, by omega⟩
    simpa only [Nat.sub_add_cancel hj] using t
  rcases lt_trichotomy b n with hb | rfl | hb
  · apply exactRow lo va _ (sortedPrefix va) (tests b (by omega) hb).1 close
    unfold sortedRow
    omega
  · obtain ⟨k, hk, kn, deficit⟩ := missingPrefix va below
    apply exactRow lo va _ (transferPrefix va hk deficit) (tests k hk kn).2 close
    simp only [transfer, alt]
    split_ifs <;> omega
  · obtain rfl : b = n+1 := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    exact False.elim (top.not_ge (close.trans (topCase va)))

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
