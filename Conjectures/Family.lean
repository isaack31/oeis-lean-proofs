import Conjectures.Seeds
import Conjectures.Symmetry
import Conjectures.Small
import Mathlib.Data.Nat.Prime.Infinite

/-! The two quantitative consequences for A402915. The threshold is
sufficient. No assertion of minimality is made. -/
namespace Polyomino

def Start (n : Nat) := ∃ s t, Ready n s t ∧ Skew s t

theorem Start.more {n} (h : Start n) : Start (n+7) := by
  obtain ⟨s,t,r,w⟩ := h
  exact ⟨_,_,r.more 4,w.more⟩

open Seeds in
theorem initial (n : Nat) (lo : 41 ≤ n) (hi : n ≤ 47) : Start n := by
  have cases : n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,start34.more 4,-1,18,3,by decide,by decide,by decide,
      by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,_,start35.more 4,-1,19,3,by decide,by decide,by decide,
      by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,_,start36.more 4,-2,19,3,by decide,by decide,by decide,
      by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,_,start44,-1,15,3,by decide,by decide,by decide,
      by decide,by decide,by decide +kernel⟩
  · exact ⟨_,_,start45,-1,16,3,by decide,by decide,by decide,
      by decide,by decide,by decide +kernel⟩
  · exact ⟨_,_,start46,-1,17,3,by decide,by decide,by decide,
      by decide,by decide,by decide +kernel⟩
  · exact ⟨_,_,start47,-1,18,3,by decide,by decide,by decide,
      by decide,by decide,by decide +kernel⟩

theorem allStarts (n : Nat) (hn : 41 ≤ n) : Start n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 47
    · exact initial n hn small
    · have step := (ih (n-7) (by omega) (by omega)).more
      rwa [Nat.sub_add_cancel (by omega : 7 ≤ n)] at step

/-- Two edge-connected sets with all overlap counts identical, even
after excluding every translation, rotation and reflection. -/
theorem allLargeStrong (n : Nat) (hn : 32 ≤ n) : StrongPair n := by
  by_cases large : 41 ≤ n
  · obtain ⟨s,t,r,w⟩ := allStarts n large
    exact ⟨s,t,r.pair,w.excludes_all r⟩
  have cases : n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨
      n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Small.pair32
  · exact Small.pair33
  · exact Small.pair34
  · exact Small.pair35
  · exact Small.pair36
  · exact Small.pair37
  · exact Small.pair38
  · exact Small.pair39
  · exact Small.pair40

theorem allLarge (n : Nat) (hn : 32 ≤ n) : Ambiguous n :=
  (allLargeStrong n hn).ambiguous

/-- The extra finite certificates leave only three areas between 20 and
31 outside the theorem. No nonexistence conclusion is drawn for them. -/
theorem almostAll (n : Nat) (hn : 20 ≤ n) (a : n ≠ 23) (b : n ≠ 29) (c : n ≠ 31) :
    StrongPair n := by
  by_cases large : 32 ≤ n
  · exact allLargeStrong n large
  have cases : n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 24 ∨ n = 25 ∨
      n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 30 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Small.pair20
  · exact Small.pair21
  · exact Small.pair22
  · exact Small.pair24
  · exact Small.pair25
  · exact Small.pair26
  · exact Small.pair27
  · exact Small.pair28
  · exact Small.pair30

theorem smallRefutations (n : Nat)
    (cases : n = 22 ∨ n = 26 ∨ n = 34 ∨ n = 37 ∨ n = 38) :
    StrongPair n ∧ ¬ Factors n := by
  refine ⟨almostAll n (by omega) (by omega) (by omega) (by omega),?_⟩
  rintro ⟨r,s,hr,hs,e⟩
  have h : r ≤ 6 ∨ s ≤ 6 := by
    by_contra! h
    have := Nat.mul_le_mul h.1 h.2
    omega
  rcases h with h | h
  · have : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> omega
  · have : s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> omega

theorem counterexample22 : StrongPair 22 ∧ ¬ Factors 22 := smallRefutations 22 (.inl rfl)

/-- Euclid's theorem gives unboundedly many prime counterexamples. -/
theorem unboundedPrimes (bound : Nat) :
    ∃ p, bound < p ∧ Nat.Prime p ∧ StrongPair p ∧ ¬ Factors p := by
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (bound+32)
  refine ⟨p,by omega,prime,allLargeStrong p (by omega),?_⟩
  rintro ⟨r,s,hr,hs,e⟩
  have := prime.eq_one_or_self_of_dvd r ⟨s,e⟩
  have := Nat.mul_le_mul_left r hs
  omega

/-- Every cover of the ambiguous free polyominoes has at least
ceil(5^floor((n−41)/7) / 4) members. -/
theorem exponential (n : Nat) (hn : 41 ≤ n) {m : Nat} (rep : Fin m → Cells)
    (cover : Covers n rep) : 5^((n-41)/7) ≤ 4*m := by
  let k := (n-41)/7
  let r := n-7*k
  have lo : 41 ≤ r := by unfold r k; omega
  have hi : r ≤ 47 := by unfold r k; omega
  obtain ⟨s,t,h,_⟩ := initial r lo hi
  exact h.count k rep (by rwa [show r+7*k = n by unfold r k; omega])

/-- In three residue classes the unextended seeds supply another factor five. -/
theorem exponentialExtra (n : Nat) (hn : 34 ≤ n) (res : (n-34)%7 ≤ 2)
    {m : Nat} (rep : Fin m → Cells) (cover : Covers n rep) : 5^((n-34)/7) ≤ 4*m := by
  let k := (n-34)/7
  have cases : n = 34+7*k ∨ n = 35+7*k ∨ n = 36+7*k := by unfold k; omega
  rcases cases with h|h|h
  · exact Seeds.start34.count k rep (by rwa [← h])
  · exact Seeds.start35.count k rep (by rwa [← h])
  · exact Seeds.start36.count k rep (by rwa [← h])

end Polyomino
