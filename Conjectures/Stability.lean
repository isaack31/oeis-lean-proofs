import Conjectures.Boundary
import Conjectures.RankSelect

/-! Stabilization of the first r distinct permanent values. We compare
polynomials at a single integer, then transfer the resulting order to
all sufficiently large matrices. The suffixes are independent of n. -/
namespace HT.Stable
open Polynomial Finset

/-- Enough smaller suffixes beat the best external adjacent swap. -/
def Width (m L : ℕ) : Prop :=
  4 ≤ L ∧ m ≤ L ∧ (m-1)*(m+1)*2^(m-2) < (L+4)*2^(L-3)

instance (m L : ℕ) : Decidable (Width m L) := by unfold Width; infer_instance

abbrev Words (L : ℕ) := Equiv.Perm (Fin L)
/-- Executable loss key for one proposed suffix, read from the right.
Only leading blocks of orders 0 through L-1 are needed. -/
def lossKey (L : ℕ) (f : Seq) : ℤ :=
  let d := cutoff L
  ∑ j ∈ range L, (d:ℤ)^(L-1-j) * (((j:ℤ)+1-f j) * (H (A (d-1)) (A (d-1)) j : ℤ))

def key {L : ℕ} (a : Words L) : ℤ := lossKey L (word a)

theorem lossKey_eq (L : ℕ) (f : Seq) :
    lossKey L f = (cost L f).eval (cutoff L : ℤ) := by
  have large : 2*L+10 ≤ cutoff L := le_max_left _ _
  rw [cost, eval_finset_sum]
  unfold lossKey
  dsimp only
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  have e := square_eval (by omega : j ≤ cutoff L-1)
  rw [show (↑(cutoff L-1):ℤ)+1 = (cutoff L:ℤ) by omega] at e
  rw [eval_mul, eval_pow, eval_X, eval_mul, eval_C, e]

theorem key_eq {L : ℕ} (a : Words L) :
    key a = (cost L (word a)).eval (cutoff L : ℤ) := lossKey_eq _ _

theorem key_injective (L : ℕ) : Function.Injective (key (L := L)) := by
  intro a b eq
  apply word_injective
  apply cost_injective
  by_contra ne
  have t := (mass_sub _ _).trans (Nat.add_le_add (massCost (wordShape a)) (massCost (wordShape b)))
  have d : mass (cost L (word a) - cost L (word b)) < cutoff L := by
    unfold cutoff
    omega
  have x := (eval_sign (sub_ne_zero.mpr ne) d).2
  rw [eval_sub] at x
  rw [key_eq, key_eq] at eq
  exact x (sub_eq_zero.mpr eq)

theorem key_lt {L n : ℕ} {a b : Words L} (hn : cutoff L ≤ n+1)
    (lt : key a < key b) : (entry n L (word b)).permanent < (entry n L (word a)).permanent := by
  have fit : 2*L+10 ≤ n+1 := le_trans (le_max_left _ _) hn
  apply byCost (by omega) (by omega)
  let p := cost L (word b) - cost L (word a)
  have bnd : mass p < cutoff L := by
    have t := (mass_sub _ _).trans (Nat.add_le_add (massCost (wordShape b)) (massCost (wordShape a)))
    unfold cutoff p
    omega
  have pos : 0 < p.eval (cutoff L : ℤ) := by
    rw [show p = _ - _ from rfl, eval_sub]
    rw [key_eq, key_eq] at lt
    exact sub_pos.mpr lt
  have ne : p ≠ 0 := by intro e; rw [e, eval_zero] at pos; omega
  have later := (eval_sign ne (bnd.trans_le hn)).1.mpr ((eval_sign ne bnd).1.mp pos)
  simp only [p, eval_sub, Nat.cast_add, Nat.cast_one, sub_pos] at later
  exact later

theorem priceBound {n L : ℕ} (hn : cutoff L ≤ n+1) (a : Words L)
    {b : ℕ} {f : Seq} (v : Valid n b f) (small : b ≤ n) (hl : 1 ≤ L) :
    (ht n b f).permanent < (entry n L (word a)).permanent := by
  have fit : 2*L+10 ≤ n+1 := le_trans (le_max_left _ _) hn
  apply belowSuffix (t := budget L) (by omega) v small hl (by omega) _
    (by unfold cutoff at hn; omega)
  have e := (eval_bound (cost L (word a)) (n+1) (L-1) (by omega) (cost_deg _ _)).trans
    (Nat.mul_le_mul_right _ (massCost (wordShape a)))
  have z := Int.le_natAbs.trans (Int.ofNat_le.mpr e)
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow] using z

theorem beatsEdge {m L n : ℕ} (hm : 2 ≤ m) (w : Width m L) (hn : cutoff L ≤ n+1)
    (a : Words m) :
    (ht n (n+1) (adjacent n (n-L))).permanent < (entry n L (word a)).permanent := by
  obtain ⟨hl,ml,gap⟩ := w
  have fit : 2*L+10 ≤ n+1 := le_trans (le_max_left _ _) hn
  let p := edge L - X * cost L (word a)
  have top : 0 < p.coeff L := by
    have sh := cost_top hm ml a
    have c := coeff_X_mul (cost L (word a)) (L-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ L)] at c
    rw [show p = _ - _ from rfl, coeff_sub, c, edge_top (by omega)]
    apply sub_pos.mpr (sh.trans_lt ?_)
    have h := Int.ofNat_lt.mpr gap
    simpa only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_pow,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using h
  have deg : p.natDegree ≤ L := by
    refine (natDegree_sub_le _ _).trans (max_le (edge_deg (by omega)) (natDegree_mul_le.trans ?_))
    rw [natDegree_X]
    have := cost_deg L (word a)
    omega
  have sign : 0 < p.leadingCoeff := by
    rw [← coeff_natDegree, natDegree_eq_of_le_of_coeff_ne_zero deg top.ne']
    exact top
  have nz : p ≠ 0 := leadingCoeff_ne_zero.mp sign.ne'
  have sh : Shape L (word a) := by
    obtain ⟨g, _, h⟩ := extendWord ml
    rw [← h a]
    exact wordShape _
  have small : mass p < n+1 := by
    have t := (mass_sub _ _).trans (Nat.add_le_add (mass_edge L) (mass_mul X (cost L (word a))))
    rw [show mass X = 1 by simpa only [pow_one] using mass_Xpow 1, one_mul] at t
    have := massCost sh
    unfold cutoff at hn
    unfold p
    omega
  have z := (eval_sign nz small).1.mpr sign
  simp only [p, eval_sub, eval_mul, eval_X, Nat.cast_add, Nat.cast_one, sub_pos] at z
  rw [boundary_entry (by omega)]
  have lt := mul_lt_mul_of_pos_left z (show (0:ℤ) < ((n:ℤ)+1)^(n-(L+1)) by positivity)
  rw [← mul_assoc, ← pow_succ, show n-(L+1)+1=n-L by omega,
    ← cost_eval n L _ (by omega) (by omega), ← boundary_cost (by omega : 1 ≤ L),
    ← cost_eval n (L+1) _ (by omega) (by omega), lossAt, lossAt] at lt
  omega


/-- A portable description of the witnesses, using just the integer
loss keys of the permutations of length L. -/
def FirstKeys {r L : ℕ} (f : Fin r → Words L) : Prop :=
  StrictMono (fun i => key (f i)) ∧ ∀ a, (∃ i, a = f i) ∨ ∀ i, key (f i) < key a

/-- The order on the selected suffixes is fixed before quantifying n.
Ranks uses all admissible matrices and Mathlib's permanent. -/
theorem ranks_of_width {r m L : ℕ} (hm : 2 ≤ m) (size : r ≤ m.factorial)
    (w : Width m L) :
    ∃ f : Fin r → Words L, FirstKeys f ∧ ∀ n : ℕ, cutoff L ≤ n+1 →
      Ranks (fun i => entry n L (word (f i))) := by
  let safe (σ : Words L) := ∀ n : ℕ, cutoff L ≤ n+1 →
    (ht n (n+1) (adjacent n (n-L))).permanent < (entry n L (word σ)).permanent
  have count : r ≤ Fintype.card (Equiv.Perm (Fin m)) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact size
  obtain ⟨g, inj, ext⟩ := extendWord w.2.1
  have ins (σ : Words m) : safe (g σ) := by
    intro n hn
    rw [ext]
    exact beatsEdge hm w hn σ
  have closed (a b : Words L) (le : key a ≤ key b) (hb : safe b) : safe a := by
    rcases le.eq_or_lt with same | lt
    · exact (key_injective L same).symm ▸ hb
    · exact fun n hn => (hb n hn).trans (key_lt hn lt)
  obtain ⟨f,mono,inside,total⟩ := selectRanks count key (key_injective L) g inj safe ins closed
  refine ⟨f, ⟨mono,total⟩, fun n hn => ?_⟩
  have fit : 2*L+10 ≤ n+1 := le_trans (le_max_left _ _) hn
  have hl := w.1
  refine ⟨fun i => admissibleEntry (by omega) (wordShape _),
    fun _ _ ij => key_lt hn (mono ij), ?_⟩
  rintro M ⟨b, a, permutes, rfl⟩
  have v := valid_iff_perm.mpr permutes
  by_cases hb : b = n+1
  · subst b
    by_cases close : (ht n (n+1) (adjacent n (n-L))).permanent <
        (ht n (n+1) a).permanent
    · rw [formula, formula] at close
      rcases prefixBarrier (by omega) (by omega : 2 ≤ n-L) (by omega) v close.le with pre | eq
      · obtain ⟨σ,post⟩ := asWord (suffixShape (by omega : L ≤ n) v pre)
        have mat := entryCongr pre post
        rw [mat]
        rcases total σ with ⟨i,rfl⟩ | below
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr fun i => key_lt hn (below i)
      · have bad := congrArg Matrix.permanent (ht_congr (b := n+1) eq)
        rw [formula, formula] at bad
        exact False.elim (close.ne bad.symm)
    · exact Or.inr fun i => (le_of_not_gt close).trans_lt (inside i n hn)
  · have := v.sub
    exact Or.inr fun i => priceBound hn (f i) v (by omega) (by omega)

/-- The original choice m + ceil(log₂(2m)) always works.
A smaller L can be certified directly with Width. -/
theorem width_sufficient {m q : ℕ} (hm : 2 ≤ m) (hq : 2*m ≤ 2^q) :
    Width m (m+q) := by
  have tq : 2 ≤ q := by
    by_contra! h
    interval_cases q <;> norm_num at hq <;> omega
  refine ⟨by omega, by omega, ?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a := 2)
  have ex : 2 * 2^(m+q-3) = 2^(m-2)*2^q := by
    rw [← pow_succ', ← pow_add, show m+q-3+1=m-2+q by omega]
  rw [mul_left_comm 2 (m+q+4), ex]
  have z : 2*((m-1)*(m+1)) < (m+q+4)*2^q := by
    have := Nat.mul_le_mul_left (m+q+4) hq
    have e : m-1+1 = m := by omega
    nlinarith
  nlinarith only [Nat.mul_lt_mul_of_pos_right z (show 0 < 2^(m-2) by positivity)]

def seed (r : ℕ) := Nat.find (show ∃ m : ℕ, 2 ≤ m ∧ r ≤ m.factorial from
  ⟨r+2, by omega, (show r ≤ r+2 by omega).trans (Nat.self_le_factorial _)⟩)

theorem seed_spec (r : ℕ) : 2 ≤ seed r ∧ r ≤ (seed r).factorial :=
  Nat.find_spec (p := fun m => 2 ≤ m ∧ r ≤ m.factorial) _

def overhead (m : ℕ) := Nat.find
  (show ∃ q : ℕ, 2*m ≤ 2^q from ⟨2*m, Nat.lt_two_pow_self.le⟩)

theorem originalWidth (r : ℕ) : Width (seed r) (seed r + overhead (seed r)) :=
  width_sufficient (seed_spec r).1 (Nat.find_spec (p := fun q => 2 * seed r ≤ 2 ^ q) _)

def width (r : ℕ) := Nat.find (show ∃ L, Width (seed r) L from ⟨_, originalWidth r⟩)

theorem width_spec (r : ℕ) : Width (seed r) (width r) := Nat.find_spec _

theorem improves (r : ℕ) :
    cutoff (width r) < (seed r + overhead (seed r))^2 * 4^(seed r + overhead (seed r)) := by
  have h : width r ≤ seed r + overhead (seed r) := Nat.find_min' _ (originalWidth r)
  apply (cutoff_improves (width_spec r).1).trans_le
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_right (by decide) h)

/-- Unconditional stabilization at every fixed rank, with an explicit sufficient bound. -/
theorem fixedRanks (r : ℕ) :
    ∃ f : Fin r → Words (width r), FirstKeys f ∧ ∀ n : ℕ, cutoff (width r) ≤ n+1 →
      Ranks (fun i => entry n (width r) (word (f i))) :=
  ranks_of_width (seed_spec r).1 (seed_spec r).2 (width_spec r)

set_option maxHeartbeats 3000000 in
/-- Examples of sufficient bounds on d = n+1, checked by kernel reduction. -/
theorem cutoff_examples :
    (width 10,cutoff (width 10)) = (6,16321) ∧
    (width 100,cutoff (width 100)) = (8,344345) ∧
    (width 1000,cutoff (width 1000)) = (10,6329953) := by decide +kernel

set_option maxHeartbeats 1000000 in
/-- Cross-language test vectors. These certify the integer evaluations
only. A single key evaluation by itself does not establish a rank. -/
theorem key_examples :
    lossKey 6 (fun i => [1,2,3,5,4,6][i]!) = 18523685661181275161281 ∧
    lossKey 8 (fun i => [3,2,1,6,4,5,7,8][i]!) = 43627844352452407191493192254975358266475 ∧
    lossKey 10 (fun i => [1,4,3,6,2,7,5,8,9,10][i]!) =
      4568377575774395735221848271201145850065308357919830089571576059 := by decide +kernel

#print axioms fixedRanks
#print axioms improves
end HT.Stable
