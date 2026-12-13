import Conjectures.TenSmall
import Conjectures.Boundary

/-! First ten ranks. After the sharp prefix barrier, just 24
four-symbol suffixes compete with one adjacent transposition.
All coefficient comparisons are made after shifting d = 10 + t.
The kernel checks the numerical table. Ring identities justify it
as a polynomial for *all* t, rather than at selected orders. -/
namespace HT.Stable
open Polynomial Finset

private def dot (f : Seq) (a b c d e : ℤ) : ℤ :=
  (1-(f 0:ℤ))*a + (2-(f 1:ℤ))*b + (3-(f 2:ℤ))*c + (4-(f 3:ℤ))*d + (5-(f 4:ℤ))*e

private def c0 (f : Seq) := dot f 10000 18000 40300 86360 179565
private def c1 (f : Seq) := dot f 4000 7400 17060 37676 80756
private def c2 (f : Seq) := dot f 600 1140 2703 6144 13560
private def c3 (f : Seq) := dot f 40 78 190 444 1008
private def c4 (f : Seq) := dot f 1 2 5 12 28

def price (f : Seq) (t : ℤ) :=
  c0 f + t*c1 f + t^2*c2 f + t^3*c3 f + t^4*c4 f

private abbrev cheaper (f g : Seq) : Prop :=
  c0 f < c0 g ∧ c1 f ≤ c1 g ∧ c2 f ≤ c2 g ∧ c3 f ≤ c3 g ∧ c4 f ≤ c4 g

set_option maxHeartbeats 1200000 in
private theorem price_id (f : Seq) (t : ℤ) :
    (cost 5 f).eval (t+10) = price f t := by
  norm_num [cost, square, block, sum_range_succ, eval_finset_sum, price, c0, c1, c2, c3, c4, dot]
  ring

private theorem price_lt {f g : Seq} (h : cheaper f g) {n : ℕ} (hn : 9 ≤ n) :
    (entry n 5 g).permanent < (entry n 5 f).permanent := by
  apply byCost (by omega) (by omega)
  let t := (n:ℤ)-9
  have pos : 0 ≤ t := by omega
  rw [show (n:ℤ)+1 = t+10 by omega, price_id, price_id]
  obtain ⟨a,b,c,d,e⟩ := h
  unfold price
  exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le
    (add_lt_add_of_lt_of_le a (mul_le_mul_of_nonneg_left b pos))
    (mul_le_mul_of_nonneg_left c (by positivity)))
    (mul_le_mul_of_nonneg_left d (by positivity)))
    (mul_le_mul_of_nonneg_left e (by positivity))

private theorem firstTen : ∀ i j : Fin 10, i < j → cheaper (ends 9 i) (ends 9 j) := by
  decide +kernel

private abbrev test (f : Seq) : Prop :=
  (∀ i j : Fin 4, f i = f j → i = j) →
  cheaper (ends 9 9) f ∨ ∃ i : Fin 10, ∀ j : Fin 5, f j = ends 9 i j

private theorem fourTable : ∀ a b c d : Fin 4,
    test (five (a.val+1) (b.val+1) (c.val+1) (d.val+1) 5) := by
  decide +kernel

private theorem edge16 {n : ℕ} (hn : 9 ≤ n) :
    (cost 5 (ends 9 9)).eval ((n:ℤ)+1) ≤ (16:ℤ)*((n:ℤ)+1)^4 := by
  let t := (n:ℤ)-9
  have pos : 0 ≤ t := by omega
  rw [show (n:ℤ)+1 = t+10 by omega, price_id]
  change price (five 1 2 3 5 4) t ≤ _
  norm_num [price, c0, c1, c2, c3, c4, dot, five]
  nlinarith only [pos, sq_nonneg t, pow_nonneg pos 3]

private theorem isEdge {n : ℕ} (hn : 9 ≤ n) :
    ht n (n+1) (adjacent n (n-4)) = entry n 5 (ends 9 9) := by
  rw [boundary_entry (by omega)]
  apply ht_congr
  intro i hi
  change put n 5 (outside 4) i = put n 5 (ends 9 9) i
  unfold put
  split
  · have eq : ∀ j : Fin 5, outside 4 j = ends 9 9 j := by decide +kernel
    exact eq ⟨_, by omega⟩
  · rfl

private theorem fourRows {n : ℕ} {a : Seq} (hn : 9 ≤ n) (v : Valid n (n+1) a)
    (pre : ∀ i < n-4, a i = best n i)
    (close : (entry n 5 (ends 9 9)).permanent ≤ (ht n (n+1) a).permanent) :
    ∃ i : Fin 10, ht n (n+1) a = entry n 5 (ends 9 i) := by
  let f : Seq := fun j => a (n-1-j)
  have ok : Shape 4 f := suffixShape (by omega : 4 ≤ n) v pre
  let g : Fin 4 → Fin 4 := fun j => ⟨f j - 1, by have := ok.1 _ j.isLt; omega⟩
  let x := five ((g 0).val+1) ((g 1).val+1) ((g 2).val+1) ((g 3).val+1) 5
  have eq (j : ℕ) (hj : j < 5) : f j = x j := by
    by_cases h : j < 4
    · have := (Nat.sub_add_cancel (ok.1 j h).1).symm
      interval_cases j <;> exact this
    · have : j = 4 := by omega
      subst j
      change a (n-1-4) = 5
      rw [pre _ (by omega), best]
      omega
  have nd : ∀ i j : Fin 4, x i = x j → i = j := by
    intro i j e
    rw [← eq _ (by omega : i.val < 5), ← eq _ (by omega : j.val < 5)] at e
    exact Fin.ext (ok.2 _ i.isLt _ j.isLt e)
  have shorter : ∀ i < n-5, a i = best n i := fun i hi => pre i (by omega)
  rcases fourTable (g 0) (g 1) (g 2) (g 3) nd with bad | ⟨i,row⟩
  · have same : ht n (n+1) a = entry n 5 x := entryCongr shorter eq
    rw [same] at close
    exact False.elim ((price_lt bad hn).not_ge close)
  · exact ⟨i, entryCongr shorter (fun j hj => (eq j hj).trans (row ⟨j,hj⟩))⟩

theorem tenLarge (n : ℕ) (hn : 9 ≤ n) :
    Ranks (fun i : Fin 10 => entry n 5 (ends 9 i)) := by
  refine ranksTenOfCut _ (fun i => admissibleEntry (by omega) (endsShape 9 i))
    (fun _ _ lt => price_lt (firstTen _ _ lt) hn) ?_
  rintro M ⟨b,a,p,rfl⟩ close
  have v := valid_iff_perm.mpr p
  change (entry n 5 (ends 9 9)).permanent ≤ (ht n b a).permanent at close
  by_cases hb : b = n+1
  · subst b
    have e := isEdge hn
    have rev := close
    rw [← e, formula, formula] at rev
    rcases prefixBarrier (by omega) (by omega : 2 ≤ n-4) (by omega) v rev with pre | eq
    · exact fourRows hn v pre close
    · exact ⟨9, (ht_congr eq).trans e⟩
  · have := v.sub
    exact False.elim ((belowSuffix (t := 16) hn v (by omega) (by decide : 1 ≤ 5)
      (by omega) (edge16 hn) (by omega)).not_ge close)

/-- Exact loss table in the shifted variable t=n-9 for ranks one through ten. -/
theorem tenLoss (n : ℕ) (hn : 9 ≤ n) (i : Fin 10) :
    lossAt n 5 (ends 9 i) = ((n:ℤ)+1)^(n-5) * price (ends 9 i) ((n:ℤ)-9) := by
  rw [cost_eval _ _ _ (by omega) (by omega), ← price_id,
    show (n:ℤ)-9+10 = (n:ℤ)+1 by ring]

/-- The third-to-fourth gap is exactly twice the first-to-second gap. -/
theorem fourthGap (n : ℕ) (hn : 8 ≤ n) :
    ((entry n 5 (ends n 2)).permanent : ℤ) - (entry n 5 (ends n 3)).permanent =
      2 * ((n:ℤ)-1) * ((n:ℤ)+1)^(n-2) := by
  by_cases h : n = 8
  · subst n
    rw [entry, entry, formula, formula]
    decide +kernel
  · have a := tenLoss n (by omega) 2
    have b := tenLoss n (by omega) 3
    have diff : price (ends 9 3) ((n:ℤ)-9) - price (ends 9 2) ((n:ℤ)-9) =
        2 * ((n:ℤ)-1) * ((n:ℤ)+1)^3 := by
      norm_num [price, ends, c0, c1, c2, c3, c4, dot, five]
      ring
    change ((entry n 5 (ends 9 2)).permanent : ℤ) - (entry n 5 (ends 9 3)).permanent = _
    have eq : lossAt n 5 (ends 9 3) - lossAt n 5 (ends 9 2) =
        ((n:ℤ)+1)^(n-5) * price (ends 9 3) ((n:ℤ)-9) -
        ((n:ℤ)+1)^(n-5) * price (ends 9 2) ((n:ℤ)-9) :=
      congrArg₂ (fun x y : ℤ => x-y) b a
    rw [← mul_sub, diff, lossAt, lossAt, sub_sub_sub_cancel_left] at eq
    rw [eq, show n-2 = n-5+3 by omega, pow_add]
    ring

/-- Difference between the ninth and tenth values, including the crossover. -/
theorem lastGap (n : ℕ) (hn : 8 ≤ n) :
    ((entry n 5 (ends n 8)).permanent : ℤ) - (entry n 5 (ends n 9)).permanent =
      if n = 8 then 409698 else
        let t := (n:ℤ)-9
        ((n:ℤ)+1)^(n-5) * (2545 + 3144*t + 849*t^2 + 86*t^3 + 3*t^4) := by
  by_cases h : n = 8
  · subst n
    rw [if_pos rfl, entry, entry, formula, formula]
    decide +kernel
  · have a := tenLoss n (by omega) 8
    have b := tenLoss n (by omega) 9
    have eq : ends n = ends 9 := by
      funext i
      unfold ends
      split <;> simp [h]
    rw [if_neg h, eq]
    rw [lossAt] at a b
    change ((ht n (n+1) (best n)).permanent : ℤ) - (entry n 5 (ends 9 8)).permanent =
      _ * price (five 1 4 2 3 5) _ at a
    change ((ht n (n+1) (best n)).permanent : ℤ) - (entry n 5 (ends 9 9)).permanent =
      _ * price (five 1 2 3 5 4) _ at b
    norm_num [price, c0, c1, c2, c3, c4, dot, five] at a b
    dsimp only
    linarith only [a,b]

end HT.Stable

namespace HT
open Stable

/-- All ten witnesses, strict ranks and exclusion of every other matrix.
At n=8 the ninth suffix is 45321, from n=9 onward it is 53241. -/
theorem tenHighest (n : ℕ) (hn : 8 ≤ n) :
    Ranks (fun i : Fin 10 => entry n 5 (ends n i)) := by
  by_cases eq : n = 8
  · subst n
    exact tenEight
  · have e : ends n = ends 9 := by
      funext t
      unfold ends
      split <;> simp [eq]
    rw [e]
    exact tenLarge n (by omega)

/-- The order-nine suffix list works for every larger order. The
strict order of its last two entries already fails at order eight. -/
theorem sharpTen (n : ℕ) (hn : 8 ≤ n) :
    Ranks (fun i : Fin 10 => entry n 5 (ends 9 i)) ↔ 9 ≤ n := by
  refine ⟨fun h => ?_, tenLarge n⟩
  by_contra! hsmall
  have eq : n = 8 := by omega
  subst n
  have rel := h.2.1 (show (8 : Fin 10) < 9 by decide)
  have bad : (entry 8 5 (ends 9 8)).permanent < (entry 8 5 (ends 9 9)).permanent := by
    rw [entry, entry, formula, formula]
    decide +kernel
  exact bad.not_ge rel.le

#print axioms sharpTen
#print axioms tenHighest
end HT
