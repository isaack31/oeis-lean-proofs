import Conjectures.Polyomino
import Mathlib.Data.Fintype.Prod

/-! A finite certificate for an infinite family. Cross-differences let us
extend the two shapes without recomputing their covariograms. -/
namespace Polyomino

abbrev Cells := List Point

def cross (s t : Cells) : Cells := s.flatMap fun p => t.map (diff p)

def Same (s t u v : Cells) : Prop := (cross s t).Perm (cross u v)

theorem Same.right {s t u v a b : Cells} (h : Same s t u v) (g : Same s a u b) :
    Same s (t ++ a) u (v ++ b) := by
  have split (p q r : Cells) : (cross p (q ++ r)).Perm (cross p q ++ cross p r) := by
    induction p with
    | nil => exact .refl _
    | cons x xs ih =>
      rw [show cross (x :: xs) (q ++ r) =
          (q.map (diff x) ++ r.map (diff x)) ++ cross xs (q ++ r) from
          by simp [cross]]
      refine ((List.Perm.refl _).append ih).trans ?_
      apply List.perm_iff_count.mpr
      intro z
      simp only [cross, List.flatMap_cons, List.count_append]
      omega
  exact (split s t a).trans ((List.Perm.append h g).trans (split u v b).symm)

theorem Same.left {s t u v a b : Cells} (h : Same s t u v) (g : Same a t b v) :
    Same (s ++ a) t (u ++ b) v := by
  simp only [Same, cross, List.flatMap_append]
  exact List.Perm.append h g

def tr (d p : Point) : Point := (d.1 + p.1, d.2 + p.2)

theorem tr_inj (d : Point) : Function.Injective (tr d) := by
  intro p q e
  simp [tr] at e; exact Prod.ext e.1 e.2

theorem Same.shift {s t u v : Cells} (h : Same s t u v) (d e : Point) :
    Same (s.map (tr d)) (t.map (tr e)) (u.map (tr d)) (v.map (tr e)) := by
  have eq (a b : Cells) : cross (a.map (tr d)) (b.map (tr e)) =
      (cross a b).map (tr (diff d e)) := by
    simp only [cross, List.flatMap_map, List.map_map, List.map_flatMap]
    congr 1
    funext p
    apply List.map_inj_left.mpr
    intro q _
    simp only [Function.comp_apply, tr, diff, Prod.mk.injEq]
    omega
  rw [Same, eq, eq]
  exact List.Perm.map _ h

theorem Same.reorder {s t u v s' t' u' v' : Cells} (h : Same s t u v)
    (hs : s'.Perm s) (ht : t'.Perm t) (hu : u'.Perm u) (hv : v'.Perm v) :
    Same s' t' u' v' := by
  have re {p q a b : Cells} (hp : p.Perm a) (hq : q.Perm b) :
      (cross p q).Perm (cross a b) :=
    (hp.flatMap_right _).trans (List.Perm.flatMap_left _ fun x _ => hq.map (diff x))
  exact (re hs ht).trans (List.Perm.trans h (re hu hv).symm)

/-- Each of the two bands has seven cells. -/
def band : Bool → Cells
  | false => [(0,0),(1,0),(2,0),(10,0),(11,0),(12,0),(13,0)]
  | true  => [(0,0),(1,0),(2,0),(3,0),(11,0),(12,0),(13,0)]

/-- Use a growth order that reaches the previous row from each block. -/
def strip (b : Bool) (e : Fin 5) : Cells :=
  if e.val < 2 then (band b).reverse else band b

def offset (e : Fin 5) : Point := ((e.val : Int) - 2, 1)
def extend (b : Bool) (e : Fin 5) (s : Cells) : Cells :=
  strip b e ++ s.map (tr (offset e))

theorem strip_perm (b e) : (strip b e).Perm (band b) := by
  unfold strip
  split
  · exact List.reverse_perm _
  · exact .refl _

/-- Cross terms in both directions are retained for the next extension. -/
structure Matched (s t : Cells) : Prop where
  full : Same s s t t
  pre : Same (band false) s (band true) t
  post : Same s (band false) t (band true)

theorem certified (s t u v : Cells) (k : Nat)
    (eq : passes (cross s t) k = passes (cross u v) k) : Same s t u v :=
  (rearrange _ k).symm.trans (eq.symm ▸ rearrange (cross u v) k : (passes (cross s t) k).Perm (cross u v))

theorem band_same : Same (band false) (band false) (band true) (band true) :=
  certified _ _ _ _ 8 (by decide +kernel)

@[simp] theorem map_zero (s : Cells) : s.map (tr (0,0)) = s := by
  have : tr (0,0) = id := by funext p; simp [tr]
  simp [this]

theorem Matched.extend_pair {s t} (h : Matched s t) (e : Fin 5) :
    Matched (extend false e s) (extend true e t) := by
  have l := h.pre.shift (0,0) (offset e)
  have r := h.post.shift (offset e) (0,0)
  simp only [map_zero] at l r
  have f := h.full.shift (offset e) (offset e)
  have p := strip_perm false e
  have q := strip_perm true e
  exact ⟨((band_same.reorder p p q q).right (l.reorder p (.refl _) q (.refl _))).left
      ((r.reorder (.refl _) p (.refl _) q).right f),
    (band_same.reorder (.refl _) p (.refl _) q).right l,
    (band_same.reorder p (.refl _) q (.refl _)).left r⟩

theorem Grows.translate {s} (h : Grows s) (d : Point) : Grows (s.map (tr d)) := by
  induction h with
  | start x => exact .start _
  | @add x xs _ edge ih =>
    obtain ⟨y,hy,he⟩ := edge
    refine .add ih ⟨tr d y, List.mem_map.mpr ⟨y,hy,rfl⟩, ?_⟩
    simpa [adjacent,tr] using he

def links (ys : Cells) : Cells → Bool
  | [] => true
  | x :: xs => (xs ++ ys).any (adjacent x) && links ys xs

theorem attach {ys zs : Cells} (h : Grows zs) (inc : ∀ p ∈ ys, p ∈ zs)
    (xs : Cells) (ok : links ys xs) : Grows (xs ++ zs) := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    rw [links, Bool.and_eq_true] at ok
    obtain ⟨y,hy,hadj⟩ := List.any_eq_true.mp ok.1
    exact .add (ih ok.2) ⟨y, List.mem_append.mpr ((List.mem_append.mp hy).imp_right (inc y)), hadj⟩

theorem strip_links : ∀ b e, links ((band b).map (tr (offset e))) (strip b e) := by
  decide +kernel

/-- All shapes start on the same baseline, so a translation can be recovered. -/
structure Based (b : Bool) (n : Nat) (s : Cells) : Prop where
  shape : Shape n s
  low : ∀ p ∈ s, 0 ≤ p.2
  floor : ∀ x : Int, (x,0) ∈ s ↔ (x,0) ∈ band b

theorem band_low (b) : ∀ p ∈ band b, p.2 = 0 := by cases b <;> decide
theorem Based.more {b n s} (h : Based b n s) (e : Fin 5) :
    Based b (n+7) (extend b e s) := by
  have he := strip_perm b e
  have flat (p) (hp : p ∈ strip b e) := band_low b p (he.mem_iff.mp hp)
  have above (p) (hp : p ∈ s.map (tr (offset e))) : 0 < p.2 := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have := h.low q hq
    simp only [tr,offset]
    omega
  obtain ⟨len,nd,gr⟩ := h.shape
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rw [extend, List.length_append, List.length_map, he.length_eq, len, Nat.add_comm]
    cases b <;> rfl
  · apply List.nodup_append.mpr
    refine ⟨he.nodup_iff.mpr (by cases b <;> decide),nd.map (tr_inj _),?_⟩
    rintro a ha _ hb rfl
    exact (above a hb).ne (flat a ha).symm
  · apply attach (gr.translate _) _ _ (strip_links b e)
    intro p hp
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := List.mem_map.mp hp
    have hy : y = 0 := band_low b _ hxy
    subst y
    exact List.mem_map.mpr ⟨_,(h.floor x).mpr hxy,rfl⟩
  · intro p hp
    exact (List.mem_append.mp hp).elim (fun a => (flat p a).ge) (fun a => (above p a).le)
  · intro x
    rw [extend, List.mem_append, he.mem_iff]
    exact or_iff_left_of_imp (fun a => False.elim (lt_irrefl (0 : Int) (above _ a)))

/-- The row opposite the band is wider than 14 positions. This prevents
central inversion even when the new strip is staggered. -/
def Wide (s t : Cells) : Prop :=
  ∃ x z y : Int, x+13 < z ∧ (x,y) ∈ s ∧ (z,y) ∈ s ∧ ∀ p ∈ t, p.2 ≤ y

structure Ready (n : Nat) (s t : Cells) : Prop where
  lhs : Based false n s
  rhs : Based true n t
  wide : Wide s t
  matchRows : Matched s t

theorem Based.origin {b n s} (h : Based b n s) : (0,0) ∈ s :=
  (h.floor 0).mpr (by cases b <;> decide)

theorem Based.bottom {b n s x} (h : Based b n s) (hx : (x,0) ∈ s) :
    0 ≤ x ∧ x ≤ 13 := by
  have := (h.floor x).mp hx
  cases b <;> simp [band] at this <;> omega

theorem Ready.more {n s t} (h : Ready n s t) (e : Fin 5) :
    Ready (n+7) (extend false e s) (extend true e t) := by
  refine ⟨h.lhs.more e,h.rhs.more e,?_,h.matchRows.extend_pair e⟩
  obtain ⟨x,z,y,gap,hx,hz,top⟩ := h.wide
  let d := offset e
  refine ⟨d.1+x,d.1+z,1+y, by omega, List.mem_append.mpr (.inr
    (List.mem_map.mpr ⟨_,hx,rfl⟩)), List.mem_append.mpr (.inr
    (List.mem_map.mpr ⟨_,hz,rfl⟩)),?_⟩
  intro p hp
  rcases List.mem_append.mp hp with a|a
  · have := band_low true p ((strip_perm true e).mem_iff.mp a)
    have h0 : 0 ≤ y := top _ h.rhs.origin
    omega
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp a
    exact Int.add_le_add_left (top q hq) 1

/-- The pair property is kept separate from the construction invariants. -/
def PairAt (n : Nat) (s t : Cells) : Prop :=
  Shape n s ∧ Shape n t ∧ (∀ v, cov s v = cov t v) ∧
    ∀ neg u, ¬ ∀ p ∈ s, move neg u p ∈ t

theorem Ready.pair {n s t} (h : Ready n s t) : PairAt n s t := by
  refine ⟨h.lhs.shape,h.rhs.shape,fun v => List.Perm.count_eq h.matchRows.full v,?_⟩
  rintro neg ⟨a,b⟩ inc
  obtain ⟨x,z,y,gap,hx,hz,top⟩ := h.wide
  have h0 := inc _ h.lhs.origin
  have h1 := inc _ hx
  have h2 := inc _ hz
  cases neg
  · simp only [move,Bool.false_eq_true,if_false,Int.add_zero] at h0 h1
    have low : 0 ≤ b := h.rhs.low _ h0
    have high : b+y ≤ y := top _ h1
    have : b = 0 := by omega
    subst b
    have e : (a+13,0) ∈ t := inc (13,0) ((h.lhs.floor _).mpr (by decide))
    have ea := h.rhs.bottom h0
    have eb := h.rhs.bottom e
    have : a = 0 := by omega
    subst a
    have miss : (10,0) ∈ t := inc (10,0) ((h.lhs.floor _).mpr (by decide))
    exact (by decide : (10,0) ∉ band true) ((h.rhs.floor _).mp miss)
  · simp only [move,if_true,diff,Int.sub_zero] at h0 h1 h2
    have high : b ≤ y := top _ h0
    have low : 0 ≤ b-y := h.rhs.low _ h1
    rw [show b-y = 0 by omega] at h1 h2
    have := h.rhs.bottom h1
    have := h.rhs.bottom h2
    omega

/-- Produce 5^k shapes. The lowest base-five digit describes the newest row. -/
def stack (b : Bool) (s : Cells) : Nat → Nat → Cells
  | 0, _ => s
  | k+1, i => extend b ⟨i%5, by omega⟩ (stack b s k (i/5))

theorem Ready.stack_pair {n s t} (h : Ready n s t) (k i : Nat) :
    Ready (n+7*k) (stack false s k i) (stack true t k i) := by
  induction k generalizing i with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (ih (i/5)).more _

theorem Based.stack_based {b n s} (h : Based b n s) (k i : Nat) :
    Based b (n+7*k) (stack b s k i) := by
  induction k generalizing i with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (ih (i/5)).more _

/-- If two grown shapes agree as sets, one can peel off the last band. -/
theorem peel {side n s t} (hs : Based side n s) (ht : Based side n t)
    {e f : Fin 5} (eq : ∀ p, p ∈ extend side e s ↔ p ∈ extend side f t) :
    e = f ∧ (∀ p, p ∈ s ↔ p ∈ t) := by
  have digit {a b : Cells} {i j : Fin 5} (ha : Based side n a) (hb : Based side n b)
      (inc : ∀ p, p ∈ extend side i a → p ∈ extend side j b) : j.val ≤ i.val := by
    have m := inc _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,ha.origin,rfl⟩)))
    rcases List.mem_append.mp m with h|h
    · have h0 := band_low side _ ((strip_perm side j).mem_iff.mp h)
      simp [tr,offset] at h0
    · obtain ⟨⟨x,y⟩,hp,hp'⟩ := List.mem_map.mp h
      simp only [tr,offset,Prod.mk.injEq] at hp'
      have : y = 0 := by omega
      subst y
      have := hb.bottom hp
      omega
  have ef := Fin.ext (Nat.le_antisymm (digit ht hs fun p => (eq p).mpr)
    (digit hs ht fun p => (eq p).mp))
  subst f
  refine ⟨rfl,fun p => ?_⟩
  have recover {u : Cells} (hu : Based side n u) (hp : p ∈ u) {v : Cells}
      (inc : ∀ q, q ∈ extend side e u → q ∈ extend side e v) : p ∈ v := by
    have m := inc _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,hp,rfl⟩)))
    rcases List.mem_append.mp m with h|h
    · have h0 := band_low side _ ((strip_perm side e).mem_iff.mp h)
      have := hu.low p hp
      simp only [tr,offset] at h0
      omega
    · obtain ⟨q,hq,equal⟩ := List.mem_map.mp h
      rwa [← tr_inj _ equal]
  exact ⟨fun hp => recover hs hp fun q => (eq q).mp,fun hp => recover ht hp fun q => (eq q).mpr⟩

theorem Based.decode {side n s} (h : Based side n s) (k i j : Nat) (hi : i < 5^k) (hj : j < 5^k)
    (eq : ∀ p, p ∈ stack side s k i ↔ p ∈ stack side s k j) : i = j := by
  induction k generalizing i j with
  | zero => simp at hi hj; omega
  | succ k ih =>
    rw [Nat.pow_succ] at hi hj
    have step := peel (h.stack_based k (i/5)) (h.stack_based k (j/5))
      (e := ⟨i%5, by omega⟩) (f := ⟨j%5, by omega⟩) eq
    have : i%5 = j%5 := congrArg Fin.val step.1
    have := ih (i/5) (j/5) (by omega) (by omega) step.2
    omega

end Polyomino
