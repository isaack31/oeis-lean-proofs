import Conjectures.SharpCount
import Conjectures.Boundary

/-! A certificate for a strict ranking on a whole half-line.
Rows are checked only against their successors. Counting the words above
a scalar score threshold for each coefficient proves completeness. -/
namespace HT.Stable.Sharp
open Finset Polynomial

abbrev Table := ℕ → Seq

/-- Decimal digits from the right, matching the suffix convention of entry. -/
def digits (a : ℕ) : Seq := fun i => a / 10^i % 10

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => p k && every p k

theorem every_eq {p : ℕ → Bool} {k : ℕ} (h : every p k = true) :
    ∀ i < k, p i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [every, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | lt
    · exact h.1
    · exact ih h.2 _ lt

def legal (L : ℕ) (f : Seq) : Bool :=
  every (fun j => decide (1 ≤ f j ∧ f j ≤ L) &&
    every (fun i => decide (f i ≠ f j)) j) L

private theorem parts {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  rwa [Bool.and_eq_true] at h

theorem shape {L : ℕ} {f : Seq} (h : legal L f = true) : Shape L f := by
  have p := every_eq h
  have ne (i j : ℕ) (ij : i < j) (hj : j < L) : f i ≠ f j :=
    of_decide_eq_true (every_eq (parts (p j hj)).2 i ij)
  refine ⟨fun i hi => of_decide_eq_true (parts (p i hi)).1, ?_⟩
  intro i hi j hj eq
  rcases lt_trichotomy i j with lt | e | gt
  · exact False.elim (ne i j lt hj eq)
  · exact e
  · exact False.elim (ne j i gt hi eq.symm)

def bonus (j : ℕ) := if j = 0 then 1 else 0

def ahead (L : ℕ) (w : Table) (a b : Seq) : Bool :=
  every (fun j => decide (score (w j) b L + bonus j ≤ score (w j) a L)) L

/-- The parameter m is the last index, hence the number of ranks is m+1. -/
def ordered (m L : ℕ) (w f : Table) : Bool :=
  every (fun i => legal L (f i) && ahead L w (f i) (f (i+1))) m && legal L (f m)

theorem legal_rows {m L : ℕ} {w f : Table} (ok : ordered m L w f = true) :
    ∀ i ≤ m, Shape L (f i) := by
  rw [ordered, Bool.and_eq_true] at ok
  intro i hi
  rcases hi.eq_or_lt with rfl | lt
  · exact shape ok.2
  · exact shape (parts (every_eq ok.1 _ lt)).1

theorem chain {m L : ℕ} {w f : Table} (ok : ordered m L w f = true)
    {i j : ℕ} (ij : i < j) (jm : j ≤ m) (k : ℕ) (hk : k < L) :
    score (w k) (f j) L + bonus k ≤ score (w k) (f i) L := by
  rw [ordered, Bool.and_eq_true] at ok
  have step (x : ℕ) (hx : x < m) :
      score (w k) (f (x+1)) L + bonus k ≤ score (w k) (f x) L :=
    of_decide_eq_true (every_eq (parts (every_eq ok.1 _ hx)).2 _ hk)
  induction j, ij using Nat.le_induction with
  | base => exact step _ jm
  | succ j hj ih =>
    have := step j jm
    have := ih (by omega)
    omega

/-- Each column certificate specifies how many rows must reach the
last row's score (constant term) or strictly exceed it (other terms). -/
def line (m L : ℕ) (w f : Table) (j : ℕ) :=
  score (w j) (f m) L + (if j = 0 then 0 else 1)

def column (m L : ℕ) (w f : Table) (j c : ℕ) : Prop :=
  1 ≤ c ∧ c ≤ m+1 ∧ line m L w f j ≤ score (w j) (f (c-1)) L ∧
  total L (w j) (line m L w f j) = c

instance (m L : ℕ) (w f : Table) (j c : ℕ) : Decidable (column m L w f j c) := by
  unfold column
  infer_instance

/-- The counted set is filled by the first c witnesses. -/
theorem fill {m L : ℕ} {w f : Table} (hl : 1 ≤ L) (ok : ordered m L w f = true)
    {j c : ℕ} (hj : j < L) (col : column m L w f j c)
    (σ : Words L) (high : line m L w f j ≤ score (w j) (word σ) L) :
    ∃ i : Fin (m+1), ∀ k < L, word σ k = f i k := by
  obtain ⟨hc, cm, last, num⟩ := col
  have valid (i : Fin c) : Shape L (f i) := legal_rows ok _ (by omega)
  choose g hg using fun i : Fin c => asWord (valid i)
  have he (i : Fin c) (k : ℕ) : score (w k) (f i) L = score (w k) (word (g i)) L :=
    score_congr (hg i) _
  have meets (i : Fin c) : line m L w f j ≤ score (w j) (word (g i)) L := by
    rw [← he i j]
    rcases (show i.val ≤ c-1 by omega).eq_or_lt with eq | lt
    · rw [eq]; exact last
    · have := chain ok lt (by omega) j hj
      omega
  let insert (i : Fin c) : {a : Words L // line m L w f j ≤ score (w j) (word a) L} :=
    ⟨g i, meets i⟩
  have distinct (i b : Fin c) (ib : i < b) : insert i ≠ insert b := by
    intro same
    have eq : g i = g b := congrArg Subtype.val same
    have lt := chain ok (show i.val < b.val from ib) (by omega) 0 hl
    rw [he i, he b, eq, show bonus 0 = 1 by rfl] at lt
    omega
  have inj : Function.Injective insert := by
    intro i b same
    rcases lt_trichotomy i b with lt | eq | gt
    · exact False.elim (distinct _ _ lt same)
    · exact eq
    · exact False.elim (distinct _ _ gt same.symm)
  rw [total_eq] at num
  have sur := ((Fintype.bijective_iff_injective_and_card insert).mpr
    ⟨inj, (Fintype.card_fin c).trans num.symm⟩).2
  obtain ⟨i, hit⟩ := sur ⟨σ, high⟩
  have eq : g i = σ := congrArg Subtype.val hit
  exact ⟨i.castLE cm, fun k hk => by rw [← eq]; exact (hg i k hk).symm⟩

def reward (L : ℕ) (w : Table) (f : Seq) (t : ℤ) :=
  ∑ j ∈ range L, (score (w j) f L : ℤ)*t^j

def Model (L D : ℕ) (w : Table) : Prop :=
  ∀ (f : Seq) (t : ℤ), (cost L f).eval (t+D) + reward L w f t =
    reward L w (fun i => i+1) t

theorem better {L D n : ℕ} {w : Table} (model : Model L D w)
    (hl : 1 ≤ L) (fit : 2*L ≤ n+1) (hd : D ≤ n+1) {f g : Seq}
    (lt : ∀ j < L, score (w j) g L + bonus j ≤ score (w j) f L) :
    (entry n L g).permanent < (entry n L f).permanent := by
  let t := (n:ℤ)+1-D
  have pos : 0 ≤ t := by unfold t; omega
  have e : reward L w g t < reward L w f t := by
    apply sum_lt_sum
    · intro j hj
      have := lt j (mem_range.mp hj)
      exact mul_le_mul_of_nonneg_right (by omega) (pow_nonneg pos j)
    · refine ⟨0, mem_range.mpr hl, ?_⟩
      have := lt 0 hl
      rw [show bonus 0 = 1 by rfl] at this
      simp only [pow_zero, mul_one]
      omega
  have a := model f t
  have b := model g t
  rw [show t + ↑D = (n:ℤ)+1 by unfold t; omega] at a b
  apply byCost (by omega) fit
  omega

end HT.Stable.Sharp
