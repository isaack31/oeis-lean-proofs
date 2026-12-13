import Conjectures.Second

/-! Third largest permanent for n ≥ 8. We use the leading-entry
growth criterion of McBratney (Lemma 4, Zenodo 25110793) for two
unsorted rows, then compare prefixes rather than sorting them. -/

namespace HT
open Finset

/-- Exchange 3 and 2, keeping 1 at the far end. -/
def thirdRow (n : ℕ) : Seq := fun i =>
  if i+3 = n then 2 else if i+2 = n then 3 else n-i

theorem legalThird (n : ℕ) (hn : 3 ≤ n) : Valid n (n+1) (thirdRow n) := by
  constructor <;> (try unfold thirdRow) <;> intros <;> (try split_ifs at *) <;> omega

/-- The factor 3n²−2n−2 written without truncated differences of polynomials. -/
def thirdFactor (n : ℕ) := 3*((n-2)*(n+1)+1)+(n+1)
def thirdLoss (n : ℕ) := thirdFactor n * (n+1)^(n-3)

theorem thirdFactor_eq (n : ℕ) (hn : 2 ≤ n) : thirdFactor n = 3*n^2 - 2*n - 2 := by
  have e : thirdFactor n + 2*n + 2 = 3*n^2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [thirdFactor, Nat.add_sub_cancel]
    ring
  omega

/-- McBratney's Lemma 4 in the case b = n+1 and a₀ = n.
In particular, no monotonicity of the remaining entries is needed. -/
theorem leadingGrowth {n : ℕ} {a : Seq} (v : Valid n (n+1) a) (a0 : a 0 = n)
    (i : ℕ) (hi : 1 ≤ i) (hin : i < n) :
    (n+1)*perm (W (n+1) a) i ≤ perm (W (n+1) a) (i+1) := by
  cases i with
  | zero => omega
  | succ i =>
    rw [expansion _ (i+1), step, show W (n+1) a 0 = n by simp [W, a0],
      add_mul, one_mul, add_comm, add_le_add_iff_right, expansion]
    apply sum_le_sum
    intro j hj
    have := mem_range.mp hj
    apply Nat.mul_le_mul_right
    simp only [W, tail, pow_succ, mul_assoc]
    exact Nat.mul_le_mul_left _ ((v.bound j (by omega)).2.trans
      (Nat.le_mul_of_pos_right _ (v.bound (j+1) (by omega)).1))

/-- The first three positive drops imply H₄ > 3d⁴. -/
private theorem four {n : ℕ} {a : Seq} (v : Valid n (n+1) a) (hn : 8 ≤ n) :
    3*(n+1)^4 < H (W (n+1) a) (A n) 4 := by
  have h1 := topHGrowth v (by omega) 0 (by omega)
  rw [hzero, mul_one] at h1
  have h2 := hDrop v 0 (by omega)
  have h3 := hDrop v 1 (by omega)
  have h4 := hDrop v 2 (by omega)
  norm_num at h1 h2 h3 h4
  have q : 2*(n+1)^2 < 3*n^2 := by nlinarith
  have e : (n-1)*(n+1)+1 = n^2 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [Nat.add_sub_cancel]
    ring
  linarith only [Nat.mul_le_mul_left ((n+1)^3) h1, Nat.mul_le_mul_left ((n+1)^2) h2,
    Nat.mul_le_mul_left (n+1) h3, h4, Nat.mul_lt_mul_of_pos_left q (show 0 < (n+1)^2 by positivity),
    congrArg (fun z => z*(n+1)^2) e]

/-- At cuts far from the right end, H alone already gives enough margin. -/
private theorem earlyDrop {n : ℕ} {a : Seq} (v : Valid n (n+1) a)
    (hn : 8 ≤ n) (k : ℕ) (lo : 4 ≤ k) (hi : k+1 < n) :
    let h := H (W (n+1) a) (A n)
    (n+1)*h (k+1) + thirdFactor n*(n+1)^k < h (k+2) := by
  have lower : 3*(n+1)^k < H (W (n+1) a) (A n) k := by
    induction k, lo using Nat.le_induction with
    | base => exact four v hn
    | succ k _ ih =>
      rw [pow_succ', mul_left_comm]
      exact (Nat.mul_lt_mul_of_pos_left (ih (by omega)) (Nat.succ_pos n)).trans_le
        (topHGrowth v (by omega) k (by omega))
  have p := permGain v k hi
  have parts := hDropParts n k hi (W (n+1) a)
  dsimp only [thirdFactor] at p parts ⊢
  have mul := Nat.mul_lt_mul_of_pos_left lower (Nat.succ_pos ((n-2)*(n+1)))
  rw [pow_succ'] at p
  simp only [Nat.succ_eq_add_one] at mul
  linarith only [p, parts, mul]

/-- Once a₀ and a₁ are fixed, growth from P₂ and H₁ suffices for all
earlier cuts, including the cut before the final three positions. -/
private theorem refinedDrop {n : ℕ} {a : Seq} (v : Valid n (n+1) a)
    (hn : 8 ≤ n) (a0 : a 0 = n) (a1 : a 1 = n-1)
    (k : ℕ) (lo : 1 ≤ k) (hi : k+1 < n) :
    let h := H (W (n+1) a) (A n)
    (n+1)*h (k+1) + thirdFactor n*(n+1)^k < h (k+2) := by
  let u := W (n+1) a
  let h := H u (A n)
  have lower : (n*n+(n+1)*(n-1))*(n+1)^(k-1) ≤ perm u (k+1) ∧
      2*n*(n+1)^(k-1) ≤ h k := by
    induction k, lo using Nat.le_induction with
    | base =>
      constructor
      · simp [u, perm, col, W, a0, a1, add_comm]
      · simp [h, u, hstep, W, A, best, a0, perm, col, two_mul]
    | succ k hk ih =>
      obtain ⟨p, q⟩ := ih (by omega)
      rw [show k+1-1 = k-1+1 by omega, pow_succ', mul_left_comm, mul_left_comm (2*n)]
      exact ⟨(Nat.mul_le_mul_left _ p).trans (leadingGrowth v a0 (k+1) (by omega) (by omega)),
        (Nat.mul_le_mul_left _ q).trans (topHGrowth v (by omega) k (by omega))⟩
  let K := (n-2)*(n+1)+1
  have poly : thirdFactor n * (n+1) < n*(n*n+(n+1)*(n-1)) + K*(2*n) := by
    unfold K thirdFactor
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show m+8-2=m+6 by omega, show m+8-1=m+7 by omega]
    linarith only [Nat.zero_le m, Nat.zero_le (m^2), Nat.zero_le (m^3)]
  have strict := Nat.mul_lt_mul_of_pos_right poly (Nat.pow_pos (Nat.succ_pos n) (n := k-1))
  have scale : (n+1)*(n+1)^(k-1) = (n+1)^k := by
    rw [← pow_succ', Nat.sub_add_cancel lo]
  rw [mul_assoc, scale, add_mul, mul_assoc n, mul_assoc K] at strict
  have part := hDropParts n k hi u
  have grow : (n+1)*perm u (k+1) ≤ perm u (k+2) := leadingGrowth v a0 _ (by omega) hi
  rw [add_mul, one_mul] at grow
  have t := strict.trans_le (Nat.add_le_add (Nat.mul_le_mul_left n lower.1)
    (Nat.mul_le_mul_left K lower.2))
  dsimp only [K, h, u] at t grow part ⊢
  omega


/-- Apply the drop estimate first to the first two cuts and then to
every cut before the final three positions. -/
private theorem beforeThree {m : ℕ} {a : Seq} (v : Valid (m+2) (m+3) a)
    (hn : 8 ≤ m+2) (close : perm (A (m+2)) (m+2) ≤
      perm (W (m+3) a) (m+2) + thirdLoss (m+2)) :
    ∀ i < m-1, a i = best (m+2) i := by
  let d := m+3
  let h := H (W d a) (A (m+2))
  have lock (r : ℕ) (hr : r ≤ m-1)
      (step : ∀ k, m-r ≤ k → k+1 < m+2 →
        d*h (k+1) + thirdFactor (m+2)*d^k < h (k+2)) :
      ∀ i < r, a i = best (m+2) i := by
    refine prefixLock v (by omega) (t := thirdLoss (m+2)+1) (by omega) ?_
    intro i hi
    have e := step (m-(i+1)) (by omega) (by omega)
    rw [show m-(i+1)+2 = m+1-i by omega, show m-(i+1)+1 = m+1-(i+1) by omega] at e
    have t := Nat.mul_lt_mul_of_pos_left e (Nat.pow_pos (Nat.succ_pos (m+2)) (n := i))
    unfold d at t
    rw [mul_add, ← mul_assoc, ← pow_succ, mul_left_comm ((m+3)^i) (thirdFactor (m+2)),
      ← pow_add, show i+(m-(i+1)) = m+2-3 by omega] at t
    exact (Nat.add_assoc _ _ _).symm.le.trans t
  have two := lock 2 (by omega) fun k lo hi => earlyDrop v hn k (by omega) hi
  have a0 : a 0 = m+2 := two 0 (by decide)
  have a1 : a 1 = m+2-1 := two 1 (by decide)
  exact lock (m-1) le_rfl fun k lo hi => refinedDrop v hn a0 a1 k (by omega) hi


/-- Exact cost of exchanging 3 and 2. Only H₁ and H₂ enter the comparison. -/
theorem thirdDifference (n : ℕ) (hn : 8 ≤ n) :
    (ht n (n+1) (thirdRow n)).permanent + thirdLoss n =
      (ht n (n+1) (best n)).permanent := by
  rw [formula, formula]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
  let u := W (m+4) (thirdRow (m+3))
  let h := H u (A (m+3))
  have a0 : thirdRow (m+3) 0 = m+3 := by unfold thirdRow; split_ifs <;> omega
  have a1 : thirdRow (m+3) 1 = m+2 := by unfold thirdRow; split_ifs <;> omega
  have one : h 1 = 2*(m+3) := by
    simp [h, u, hstep, expansion, A, W, best, a0, two_mul]
  have two : h 2 = 3*(m+3)^2 + 2*(m+4)*(m+2) := by
    simp [h, H, conv, sum_range_succ, u, perm, col, W, A, best, a0, a1]
    ring
  have pre : ∑ i ∈ range m, u i * h (m+2-i) =
      ∑ i ∈ range m, A (m+3) i * h (m+2-i) := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    simp only [u, A, W, thirdRow, best, if_neg (show i+3 ≠ m+3 by omega),
      if_neg (show i+2 ≠ m+3 by omega)]
  have diff : conv u h (m+2) + thirdLoss (m+3) = conv (A (m+3)) h (m+2) := by
    unfold conv
    rw [sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_succ (fun i => A (m+3) i * h (m+2-i)),
      sum_range_succ (fun i => A (m+3) i * h (m+2-i)),
      sum_range_succ (fun i => A (m+3) i * h (m+2-i)), pre, Nat.sub_self,
      show m+2-m = 2 by omega, show m+2-(m+1) = 1 by omega, one, two, show h 0 = 1 from hzero _ _]
    simp only [u, A, W, thirdRow, best, thirdLoss, thirdFactor, if_true,
      if_neg (show m+1+3 ≠ m+3 by omega), if_neg (show m+2+3 ≠ m+3 by omega),
      show m+3-m = 3 by omega,
      show m+3-(m+1) = 2 by omega, show m+3-(m+2) = 1 by omega,
      show m+3-2 = m+1 by omega, show m+3-3 = m by omega, pow_succ _ m]
    ring
  change perm u (m+2+1) + thirdLoss (m+3) = perm (A (m+3)) (m+2+1)
  unfold h at diff
  have := hstep u (A (m+3)) (m+2)
  have := hstep' u (A (m+3)) (m+2)
  omega

/-- Only one prefix changes and only by one unit. -/
private theorem thirdPrefix {n : ℕ} {a : Seq} (v : Valid n (n+1) a)
    (hn : 8 ≤ n) (deficit : ∑ i ∈ range (n-2), a i < ∑ i ∈ range (n-2), best n i)
    (j : ℕ) (hj : j ≤ n) :
    ∑ i ∈ range j, a i ≤ ∑ i ∈ range j, thirdRow n i := by
  have eq : (∑ i ∈ range j, thirdRow n i) + (∑ i ∈ range j, if i = n-3 then 1 else 0) =
      (∑ i ∈ range j, best n i) + (∑ i ∈ range j, if i = n-2 then 1 else 0) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    unfold thirdRow best
    split_ifs <;> omega
  have le := bestPrefix v j hj
  simp only [sum_ite_eq', mem_range] at eq
  by_cases e : j = n-2
  · subst j
    split_ifs at eq <;> omega
  · split_ifs at eq <;> omega

private theorem fixedThird {n : ℕ} {a : Seq} (v : Valid n (n+1) a) (hn : 8 ≤ n)
    (rev : (ht n (n+1) (thirdRow n)).permanent ≤ (ht n (n+1) a).permanent) :
    ht n (n+1) a = ht n (n+1) (best n) ∨ ht n (n+1) a = ht n (n+1) (swapped n) ∨
      ht n (n+1) a = ht n (n+1) (thirdRow n) := by
  have close := (thirdDifference n hn).symm.le.trans (Nat.add_le_add_right rev (thirdLoss n))
  rw [formula, formula] at close rev
  by_cases deficit : ∑ i ∈ range (n-2), a i < ∑ i ∈ range (n-2), best n i
  · right; right
    have a0 : thirdRow n 0 = n := by unfold thirdRow; split_ifs <;> omega
    have p := leadingGrowth (legalThird n (by omega)) a0
    have := (v.bound 0 (by omega)).1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    exact ht_congr (rowUnique v (by omega) (by omega) (by omega) p (thirdPrefix v hn deficit) rev)
  · have total := le_antisymm (bestPrefix v (n-2) (by omega)) (le_of_not_gt deficit)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    have pre := beforeThree v hn close
    have all : ∀ i < m, a i = best (m+2) i := by
      intro i hi
      by_cases endCut : i+1 = m
      · rw [show m+2-2 = i+1 by omega, sum_range_succ, sum_range_succ] at total
        have prior : ∑ j ∈ range i, a j = ∑ j ∈ range i, best (m+2) j :=
          sum_congr rfl fun j hj => pre j (by have := mem_range.mp hj; omega)
        rw [prior] at total
        exact Nat.add_left_cancel total
      · exact pre i (by omega)
    exact (lastTwo v all).imp ht_congr (fun e => Or.inl (ht_congr e))


private theorem compareCosts (n : ℕ) (hn : 8 ≤ n) :
    thirdLoss n = loss n + (2*n^2 - 2*n - 1)*(n+1)^(n-3) ∧ thirdLoss n < 3*loss n := by
  have e : thirdFactor n = (n-1)*(n+1) + (2*n^2 - 2*n - 1) := by
    have coeff := thirdFactor_eq n (by omega)
    have f : (n-1)*(n+1) + 1 = n^2 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
      rw [Nat.add_sub_cancel]
      ring
    have : n < n^2 := by nlinarith
    omega
  have lt : thirdFactor n < 3*((n-1)*(n+1)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    simp only [thirdFactor, Nat.add_sub_cancel, show m+2-1 = m+1 by omega]
    linarith
  have scale : loss n = (n-1)*(n+1)*(n+1)^(n-3) := by
    rw [loss, show n-2 = n-3+1 by omega, pow_succ', mul_assoc]
  rw [thirdLoss, scale, ← mul_assoc 3]
  exact ⟨by rw [e, add_mul], Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos (by omega))⟩

/-- All three ranks, unique witnesses and both exact gaps for the original
permutation problem. No hypothesis on the competing subdiagonal. -/
theorem threeHighest (n : ℕ) (hn : 8 ≤ n) :
    let F := ht n (n+1) (best n)
    let S := ht n (n+1) (swapped n)
    let T := ht n (n+1) (thirdRow n)
    Admissible F ∧ Admissible S ∧ Admissible T ∧
    T.permanent < S.permanent ∧ S.permanent < F.permanent ∧
    S.permanent + (n-1)*(n+1)^(n-2) = F.permanent ∧
    T.permanent + (2*n^2 - 2*n - 1)*(n+1)^(n-3) = S.permanent ∧
    ∀ M, Admissible M → M = F ∨ M = S ∨ M = T ∨ M.permanent < T.permanent := by
  obtain ⟨vf, vs, lt, diff, _⟩ := sharpSecond n hn
  obtain ⟨cost, ub⟩ := compareCosts n hn
  have t := thirdDifference n hn
  have s := swapLoss n (by omega)
  refine ⟨vf, vs, ⟨_, _, valid_iff_perm.mp (legalThird n (by omega)), rfl⟩,
    ?_, lt, diff, ?_, ?_⟩
  · have positive : 0 < (2*n^2 - 2*n - 1)*(n+1)^(n-3) := by
      have : 2*n+1 < 2*n^2 := by nlinarith
      exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    omega
  · omega
  rintro M ⟨b, a, permutes, rfl⟩
  have v := valid_iff_perm.mpr permutes
  by_cases hb : b = n+1
  · subst b
    rcases lt_or_ge (ht n (n+1) a).permanent (ht n (n+1) (thirdRow n)).permanent with low | rev
    · exact Or.inr (Or.inr (Or.inr low))
    · exact (fixedThird v hn rev).imp_right (fun h => h.imp_right Or.inl)
  · right; right; right
    have := v.sub
    have := largeGap n b a hn v (by omega)
    have := lossBound n (by omega)
    omega

#print axioms threeHighest
end HT
