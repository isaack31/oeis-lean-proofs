import Conjectures.Matrix

/-! Equality cases of the extremal upper Hessenberg–Toeplitz permanent.
Only the values on the first row matter, so uniqueness is stated for the
matrix and the n relevant entries, not the unrestricted sequence. -/

namespace HT
open Finset

/-- At every strict drop of the weights, equal weighted sums force equal
prefixes. Lower the weights by one up to the drop and apply majorization. -/
theorem prefixTight {x y w : Seq} {n k : ℕ}
    (pre : ∀ j ≤ n, ∑ i ∈ range j, x i ≤ ∑ i ∈ range j, y i)
    (dec : ∀ i j, i ≤ j → j < n → w j ≤ w i)
    (rev : ∑ i ∈ range n, y i * w i ≤ ∑ i ∈ range n, x i * w i)
    (hk : k ≤ n) (pos : ∀ i < k, 0 < w i)
    (drop : ∀ i < k, ∀ j < n, k ≤ j → w j < w i) :
    ∑ i ∈ range k, x i = ∑ i ∈ range k, y i := by
  let z : Seq := fun i => if i < k then w i - 1 else w i
  have dec' : ∀ i j, i ≤ j → j < n → z j ≤ z i := by
    intro i j ij jn
    have := dec i j ij jn
    unfold z
    split_ifs with hj hi hi
    · omega
    · omega
    · have := drop i hi j jn (by omega)
      omega
    · assumption
  have split (a : Seq) : (∑ i ∈ range n, a i * w i) =
      (∑ i ∈ range n, a i * z i) + ∑ i ∈ range k, a i := by
    have sub : ∑ i ∈ range k, a i = ∑ i ∈ range n, if i < k then a i else 0 := by
      calc
        _ = ∑ i ∈ range k, if i < k then a i else 0 :=
          sum_congr rfl fun i hi => (if_pos (mem_range.mp hi)).symm
        _ = _ := sum_subset (range_mono hk) (fun _ _ h => if_neg (mt mem_range.mpr h))
    rw [sub, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold z
    split_ifs with h
    · rw [← Nat.mul_succ]
      exact congrArg (a i * ·) (by have := pos i h; omega)
    · simp
  rw [split y, split x] at rev
  have := major x y z n pre dec'
  have := pre k hk
  omega

/-- Every growth step after the first is strict because the final term
in the convolution has a positive row entry and multiplies H₀ = 1. -/
theorem growsStrict {u v : Seq} {d n : ℕ}
    (hu : ∀ i < n, 0 < u i)
    (g : ∀ k < n, d * H u v k ≤ H u v (k+1))
    (p : ∀ i, 1 ≤ i → i < n → d * perm v i ≤ perm v (i+1))
    (k : ℕ) (hk : k+1 < n) :
    d * H u v (k+1) < H u v (k+2) := by
  rw [hstep u v (k+1), shift, hstep u v k, mul_add]
  refine Nat.add_lt_add_of_lt_of_le ?_ (p _ (by omega) hk)
  apply lt_of_le_of_lt (b := conv u (tail (H u v)) k)
  · unfold conv
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (g _ (by omega))
  · rw [hzero, mul_one]
    exact Nat.lt_add_of_pos_right (hu _ hk)

/-- Rigidity for a fixed subdiagonal. The first strict drop determines a₀.
This in turn resolves the only possible tie in the weights, at the end. -/
theorem rowUnique {m b : ℕ} {a c : Seq} (v : Valid (m+1) b a)
    (hn : 3 ≤ m+1) (h0 : b ≤ a 0 + c 0) (hc : b < c 0 + c 0)
    (p : ∀ i, 1 ≤ i → i < m+1 → b * perm (W b c) i ≤ perm (W b c) (i+1))
    (pre : ∀ j ≤ m+1, ∑ i ∈ range j, a i ≤ ∑ i ∈ range j, c i)
    (rev : perm (W b c) (m+1) ≤ perm (W b a) (m+1)) :
    ∀ i < m+1, a i = c i := by
  let h := H (W b a) (W b c)
  let w : Seq := fun i => b^i * h (m-i)
  have hb : 0 < b := v.sub.1
  have g : ∀ k < m+1, b * h k ≤ h (k+1) :=
    grows (by simpa [W] using h0) p
  have dec : ∀ i j, i ≤ j → j < m+1 → w j ≤ w i := down g (Nat.lt_succ_self m)
  have pos : ∀ i < m+1, 0 < w i := by
    intro i hi
    apply lt_of_lt_of_le _ (dec i m (by omega) (by omega))
    simpa [w, h] using (Nat.pow_pos hb (n := m))
  have wr : ∑ i ∈ range (m+1), c i * w i ≤ ∑ i ∈ range (m+1), a i * w i := by
    have comp : conv (W b c) h m ≤ conv (W b a) h m := by
      unfold h
      have := hstep (W b a) (W b c) m
      have := hstep' (W b a) (W b c) m
      omega
    simpa only [conv, W, w, mul_assoc, mul_comm, mul_left_comm] using comp
  have hu : ∀ i < m+1, 0 < W b a i :=
    fun i hi => Nat.mul_pos (Nat.pow_pos hb) (v.bound i hi).1
  have tight (i : ℕ) (hi : i < m+1)
      (last : i+1 = m → b < a 0 + c 0) :
      ∑ j ∈ range (i+1), a j = ∑ j ∈ range (i+1), c j := by
    apply prefixTight pre dec wr hi (fun j hj => pos j (by omega))
    intro j hj l hl hli
    have d : b * h (m-(i+1)) < h (m-i) := by
      by_cases endStep : i+1 = m
      · have : m-i = 1 := by omega
        rw [this, ← endStep, Nat.sub_self]
        simpa [h, hstep, expansion, W] using last endStep
      · have t := growsStrict hu g p (m-(i+2)) (by omega)
        rw [show m-(i+2)+1 = m-(i+1) by omega,
          show m-(i+2)+2 = m-i by omega] at t
        exact t
    have step : w (i+1) < w i := by
      unfold w
      rw [pow_succ, mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left d (Nat.pow_pos hb)
    exact lt_of_le_of_lt (dec (i+1) l hli hl)
      (lt_of_lt_of_le step (dec j i (by omega) hi))
  have first : a 0 = c 0 := by
    simpa using tight 0 (by omega) (by omega)
  have all (j : ℕ) (hj : j ≤ m+1) :
      ∑ i ∈ range j, a i = ∑ i ∈ range j, c i := by
    cases j with
    | zero => simp
    | succ i => exact tight i hj (by omega)
  intro i hi
  have t := all (i+1) hi
  rw [sum_range_succ, sum_range_succ, all i (by omega)] at t
  exact Nat.add_left_cancel t

theorem bestUnique {m : ℕ} {a : Seq} (v : Valid (m+1) (m+2) a)
    (hn : 3 ≤ m+1) (rev : perm (A (m+1)) (m+1) ≤ perm (W (m+2) a) (m+1)) :
    ∀ i < m+1, a i = best (m+1) i := by
  apply rowUnique v hn _ _ (agrow (m+1)) _ rev
  · have := v.bound 0 (by omega)
    simp [best]
    omega
  · simp [best]
    omega
  · exact bestPrefix v

theorem altUnique {m : ℕ} {a : Seq} (v : Valid (m+1) (m+1) a)
    (hn : 3 ≤ m+1) (rev : perm (B (m+1)) (m+1) ≤ perm (W (m+1) a) (m+1)) :
    ∀ i < m+1, a i = alt (m+1) i := by
  apply rowUnique v hn _ _ (fun i _ _ => bgrow (m+1) i) _ rev
  · simp [alt]; omega
  · simp [alt]; omega
  · intro j hj
    have t := otherPrefix v le_rfl hj
    simp only [scaled, ite_self, ← mul_sum] at t
    exact Nat.le_of_mul_le_mul_left t (Nat.succ_pos m)

theorem legalAlt (n : ℕ) (hn : 1 ≤ n) : Valid n n (alt n) := by
  constructor <;> (try unfold alt) <;> intros <;> (try split_ifs at *) <;> omega

def winningSub (n : ℕ) := if 7 ≤ n then n+1 else n
def winningRow (n : ℕ) := if 7 ≤ n then best n else alt n

theorem winningValid (n : ℕ) (hn : 1 ≤ n) : Valid n (winningSub n) (winningRow n) := by
  unfold winningSub winningRow
  split
  · exact legal n
  · exact legalAlt n hn

theorem ht_congr {n b : ℕ} {a c : Seq} (row : ∀ i < n, a i = c i) :
    ht n b a = ht n b c := by
  ext i j
  simp only [ht, shifted, Matrix.of_apply, Nat.add_zero]
  split_ifs <;> first | rfl | exact row _ (by omega)

theorem winningUnique {m b : ℕ} {a : Seq} (hn : 3 ≤ m+1)
    (v : Valid (m+1) b a)
    (rev : perm (W (winningSub (m+1)) (winningRow (m+1))) (m+1) ≤ perm (W b a) (m+1)) :
    b = winningSub (m+1) ∧ ∀ i < m+1, a i = winningRow (m+1) i := by
  have := v.sub
  unfold winningSub winningRow at rev ⊢
  by_cases large : 7 ≤ m+1
  · rw [if_pos large, if_pos large] at rev ⊢
    by_cases h : b = m+2
    · subst b
      exact ⟨rfl, bestUnique v hn rev⟩
    · exact False.elim ((finalistStrict _ large).not_ge (rev.trans (lowerCase v (by omega))))
  · rw [if_neg large, if_neg large] at rev ⊢
    have small : perm (A (m+1)) (m+1) < perm (B (m+1)) (m+1) := by
      have lo : 2 ≤ m := by omega
      have hi : m ≤ 5 := by omega
      interval_cases m <;> decide +kernel
    by_cases h : b = m+2
    · subst b
      exact False.elim (small.not_ge (rev.trans (topCase v)))
    by_cases e : b = m+1
    · subst b
      exact ⟨rfl, altUnique v hn rev⟩
    · exact False.elim (((lowerComparison v (by omega)).2 hn (by omega)).not_ge rev)

/-- For n ≥ 3 the only valid matrices reaching or exceeding the proposed
maximum coincide with it entry by entry. -/
theorem uniqueMaximumPermanent (n : ℕ) (hn : 3 ≤ n) :
    Valid n (winningSub n) (winningRow n) ∧ ∀ b a, Valid n b a →
      (ht n (winningSub n) (winningRow n)).permanent ≤ (ht n b a).permanent →
      b = winningSub n ∧ (∀ i < n, a i = winningRow n i) ∧
        ht n b a = ht n (winningSub n) (winningRow n) := by
  refine ⟨winningValid n (by omega), fun b a v rev => ?_⟩
  rw [formula, formula] at rev
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨e, row⟩ := winningUnique hn v rev
    subst b
    exact ⟨rfl, row, ht_congr row⟩

/-- The exception at n = 2. A main diagonal of 3 leaves the two possible
orders of 1 and 2, both attaining 3² + 1 · 2 = 11. -/
theorem sizeTwo (b : ℕ) (a : Seq) (v : Valid 2 b a) :
    (ht 2 b a).permanent ≤ 11 ∧ ((ht 2 b a).permanent = 11 ↔
      a 0 = 3 ∧ ((b = 1 ∧ a 1 = 2) ∨ (b = 2 ∧ a 1 = 1))) := by
  have hb := v.sub
  have h₀ := v.bound 0 (by decide)
  have h₁ := v.bound 1 (by decide)
  have x := v.away 0 (by decide)
  have y := v.away 1 (by decide)
  have z : a 0 ≠ a 1 := fun e => Nat.zero_ne_one (v.inj 0 (by decide) 1 (by decide) e)
  rw [formula]
  simp only [perm, col, W, Nat.zero_add, pow_zero, pow_one, one_mul]
  have cases : (b = 1 ∨ b = 2 ∨ b = 3) ∧ (a 0 = 1 ∨ a 0 = 2 ∨ a 0 = 3) := by omega
  rcases cases with ⟨hb | hb | hb, he | he | he⟩ <;> rw [hb, he] <;> omega

/-- Optimality among all admissible upper Hessenberg–Toeplitz matrices. -/
def Optimal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  (∃ b a, Valid n b a ∧ M = ht n b a) ∧
  ∀ b a, Valid n b a → (ht n b a).permanent ≤ M.permanent

theorem twoOptima :
    Optimal (ht 2 1 (best 3)) ∧ Optimal (ht 2 2 (alt 2)) ∧
      ht 2 1 (best 3) ≠ ht 2 2 (alt 2) := by
  have v₁ : Valid 2 1 (best 3) := by
    constructor <;> (try unfold best) <;> intros <;> omega
  have v₂ := legalAlt 2 (by decide)
  refine ⟨⟨⟨1, best 3, v₁, rfl⟩, ?_⟩, ⟨⟨2, alt 2, v₂, rfl⟩, ?_⟩, ?_⟩
  · intro b a v
    rw [((sizeTwo _ _ v₁).2.mpr (by decide))]
    exact (sizeTwo b a v).1
  · intro b a v
    rw [((sizeTwo _ _ v₂).2.mpr (by decide))]
    exact (sizeTwo b a v).1
  · intro eq
    have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℕ => M 1 0) eq
    exact (by decide : (1 : ℕ) ≠ 2) e

/-- Among sizes n ≥ 2, the optimum is unique precisely for n ≥ 3. -/
theorem existsUniqueOptimal (n : ℕ) (hn : 2 ≤ n) :
    (∃! M : Matrix (Fin n) (Fin n) ℕ, Optimal M) ↔ 3 ≤ n := by
  constructor
  · rintro ⟨M, _, uniq⟩
    by_contra h
    obtain rfl : n = 2 := by omega
    obtain ⟨f, g, ne⟩ := twoOptima
    exact ne ((uniq _ f).trans (uniq _ g).symm)
  · intro h
    obtain ⟨v, win⟩ := uniqueMaximumPermanent n h
    refine ⟨ht n (winningSub n) (winningRow n), ⟨⟨_, _, v, rfl⟩, ?_⟩, ?_⟩
    · intro b a va
      by_contra! better
      exact better.ne (congrArg Matrix.permanent (win b a va better.le).2.2).symm
    · rintro M ⟨⟨b, a, va, rfl⟩, opt⟩
      exact (win b a va (opt _ _ v)).2.2

#print axioms existsUniqueOptimal
end HT
