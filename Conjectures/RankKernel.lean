import Conjectures.Third
import Mathlib.Data.Fintype.Perm

/-! A suffix is read from the right, with positions numbered from zero.
For an unchanged prefix, the two-row convolution becomes independent of
the suffix once the order is at least twice its length minus one. -/

namespace HT
open Finset

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℕ

/-- All displayed matrices occur, in strictly decreasing order. Every
other admissible matrix is strictly below *each* displayed score. -/
def Ranks {n r : ℕ} (f : Fin r → Mat n) : Prop :=
  (∀ i, Admissible (f i)) ∧ StrictAnti (fun i => (f i).permanent) ∧
  ∀ M, Admissible M → (∃ i, M = f i) ∨ ∀ i, M.permanent < (f i).permanent

namespace Stable

def Shape (k : ℕ) (f : Seq) : Prop :=
  (∀ i < k, 1 ≤ f i ∧ f i ≤ k) ∧
  (∀ i < k, ∀ j < k, f i = f j → i = j)

def put (n k : ℕ) (f : Seq) : Seq := fun i =>
  if n-1-i < k then f (n-1-i) else n-i

def entry (n k : ℕ) (f : Seq) : Mat n := ht n (n+1) (put n k f)

theorem legalPut {n k : ℕ} {f : Seq} (l : k ≤ n) (ok : Shape k f) :
    Valid n (n+1) (put n k f) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro i hi
    unfold put
    split
    · rename_i h
      have := ok.1 _ h
      omega
    · omega
  · intro i hi
    unfold put
    split
    · rename_i h
      have := ok.1 _ h
      omega
    · omega
  · intro i hi j hj
    unfold put
    split_ifs with h g g
    · intro eq
      have := ok.2 _ h _ g eq
      omega
    · have := ok.1 _ h
      omega
    · have := ok.1 _ g
      omega
    · omega

theorem admissibleEntry {n k : ℕ} {f : Seq} (l : k ≤ n) (ok : Shape k f) :
    Admissible (entry n k f) :=
  ⟨_, _, valid_iff_perm.mp (legalPut l ok), rfl⟩

theorem entryCongr {k n : ℕ} {a f : Seq}
    (pre : ∀ i < n-k, a i = best n i)
    (post : ∀ j < k, a (n-1-j) = f j) :
    ht n (n+1) a = entry n k f := by
  apply ht_congr
  intro i hi
  unfold put
  split
  · rename_i h
    simpa only [show n-1-(n-1-i)=i by omega] using post _ h
  · exact pre i (by omega)

theorem suffixShape {n k : ℕ} {a : Seq} (l : k ≤ n) (v : Valid n (n+1) a)
    (pre : ∀ i < n-k, a i = best n i) :
    Shape k (fun j => a (n-1-j)) := by
  constructor
  · intro j hj
    have := v.bound (n-1-j) (by omega)
    have := v.away (n-1-j) (by omega)
    dsimp
    refine ⟨by omega, ?_⟩
    by_contra! h
    have e := pre (n-a (n-1-j)) (by omega)
    unfold best at e
    have := v.inj (n-a (n-1-j)) (by omega) (n-1-j) (by omega) (by omega)
    omega
  · intro i hi j hj e
    have := v.inj _ (show n-1-i < n by omega) _ (show n-1-j < n by omega) e
    omega

def word {k : ℕ} (σ : Equiv.Perm (Fin k)) : Seq :=
  fun i => if h : i < k then (σ ⟨i,h⟩).val+1 else i+1

theorem wordShape {k : ℕ} (σ : Equiv.Perm (Fin k)) : Shape k (word σ) := by
  constructor
  · intro i hi
    simp only [word, dif_pos hi]
    have := (σ ⟨i,hi⟩).isLt
    omega
  · intro i hi j hj e
    simp only [word, dif_pos hi, dif_pos hj] at e
    exact congrArg Fin.val (σ.injective (Fin.ext (Nat.succ.inj e)))

theorem asWord {k : ℕ} {a : Seq} (ok : Shape k a) :
    ∃ σ : Equiv.Perm (Fin k), ∀ j < k, a j = word σ j := by
  let g : Fin k → Fin k := fun i => ⟨a i-1, by have := ok.1 i i.isLt; omega⟩
  have inj : Function.Injective g := by
    intro i j e
    have t := congrArg Fin.val e
    dsimp [g] at t
    have := ok.1 i i.isLt
    have := ok.1 j j.isLt
    exact Fin.ext (ok.2 i i.isLt j j.isLt (by omega))
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj), fun j hj => ?_⟩
  rw [word, dif_pos hj]
  change a j = a j-1+1
  have := ok.1 j hj
  omega

theorem commonBlock {n : ℕ} {a : Seq} {j : ℕ} (pre : ∀ i < j, a i = best n i) :
    perm (W (n+1) a) j = perm (A n) j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [expansion, expansion]
      unfold conv
      refine sum_congr rfl fun i hi => ?_
      have t := mem_range.mp hi
      rw [ih (j-i) (by omega) (fun u hu => pre u (by omega))]
      simp only [A, W, pre i t]

theorem commonH {n k : ℕ} {f : Seq} (fit : 2*k ≤ n+1)
    (j : ℕ) (hj : j < k) :
    H (W (n+1) (put n k f)) (A n) j = H (A n) (A n) j := by
  unfold H conv
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [commonBlock (n := n) (a := put n k f) (j := i)]
  intro t ht
  simp only [put, best, if_neg (show ¬ n-1-t < k by omega)]

def lossAt (n k : ℕ) (f : Seq) : ℤ :=
  ((ht n (n+1) (best n)).permanent : ℤ) - (entry n k f).permanent

theorem lossIdentity (n k : ℕ) (f : Seq) (hn : 1 ≤ n) (fit : 2*k ≤ n+1) :
    lossAt n k f =
      ∑ j ∈ range k, ((n:ℤ)+1)^(n-1-j) * ((j:ℤ)+1-f j) * (H (A n) (A n) j : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let n := m+1
  let u := W (n+1) (put n k f)
  let h := H u (A n)
  have e : lossAt n k f = (conv (A n) h m : ℤ) - conv u h m := by
    rw [lossAt, entry, formula, formula]
    have l := hstep u (A n) m
    have r := hstep' u (A n) m
    change (perm (A n) (m+1) : ℤ) - perm u (m+1) = _
    unfold h
    omega
  rw [e]
  simp only [conv, Nat.cast_sum, ← sum_sub_distrib]
  rw [← sum_range_reflect]
  change (∑ j ∈ range n, (((A n (n-1-j) * h (m-(n-1-j)) : ℕ) : ℤ) -
    ((u (n-1-j) * h (m-(n-1-j)) : ℕ) : ℤ))) = _
  rw [← sum_subset (s₁ := range k) (s₂ := range n) (range_mono (by unfold n; omega))]
  · refine sum_congr rfl fun j hj => ?_
    have t := mem_range.mp hj
    have r : m-(n-1-j)=j := by unfold n; omega
    have r' : n-1-(n-1-j)=j := by unfold n; omega
    have s : n-(n-1-j)=j+1 := by unfold n; omega
    have b : h j = H (A n) (A n) j := commonH fit j t
    rw [r, b]
    simp only [u, A, W, best, put, r', s, if_pos t, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_pow, n]
    ring
  · intro j hj miss
    have := mem_range.mp hj
    have := mt mem_range.mpr miss
    have t : ¬ n-1-(n-1-j)<k := by omega
    simp only [A, W, best, u, put, if_neg t, sub_self]

end Stable
end HT
