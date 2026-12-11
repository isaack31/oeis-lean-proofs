import Conjectures.Growth

/-! Counting up to the eight symmetries of the square and translation.
We use covers, so the bound is independent of any canonical labelling. -/
namespace Polyomino

def orient (d : Fin 8) (p : Point) : Point :=
  match d.val with
  | 0 => p
  | 1 => (-p.2, p.1)
  | 2 => (-p.1, -p.2)
  | 3 => (p.2, -p.1)
  | 4 => (-p.1, p.2)
  | 5 => (p.1, -p.2)
  | 6 => (p.2, p.1)
  | _ => (-p.2, -p.1)

/-- The set of cells of s is the translate by a of the set of cells of r. -/
def ImageOf (s r : Cells) (a : Point) : Prop :=
  ∀ p : Point, p ∈ s ↔ ∃ q ∈ r, tr a q = p

/-- A list of representatives covering all ambiguous shapes of area n.
Repetitions and arbitrary orders of the cells are harmless. -/
def Covers (n : Nat) {m : Nat} (rep : Fin m → Cells) : Prop :=
  ∀ s t, PairAt n s t → ∃ j : Fin m × Fin 8, ∃ a : Point,
    ImageOf s ((rep j.1).map (orient j.2)) a

theorem PairAt.symm {n s t} (h : PairAt n s t) : PairAt n t s := by
  refine ⟨h.2.1,h.1,fun v => (h.2.2.1 v).symm,?_⟩
  intro neg a inc
  have inj : Function.Injective (move neg a) := by
    intro x y he
    cases neg <;> simp [move,diff] at he <;> exact Prod.ext he.1 he.2
  have sub : t.map (move neg a) ⊆ s := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact inc _ hq
  have perm := ((h.2.1.2.1.map inj).subperm sub).perm_of_length_le
    (by rw [List.length_map,h.1.1,h.2.1.1])
  apply h.2.2.2 neg (if neg then a else (-a.1,-a.2))
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr hp)
  cases neg <;> simpa [move,diff] using hq

/-- At height zero the leftmost occupied column is zero, in both bands. -/
theorem Based.rigid {n s t r a c i j} (hs : Based i n s) (ht : Based j n t)
    (x : ImageOf s r a) (y : ImageOf t r c) :
    i = j ∧ (∀ p, p ∈ s ↔ p ∈ t) := by
  have bound {b b' u v d e} (hu : Based b n u) (hv : Based b' n v)
      (f : ImageOf u r d) (g : ImageOf v r e) :
      d.2 ≤ e.2 ∧ (d.2 = e.2 → d.1 ≤ e.1) := by
    obtain ⟨p,hp,eq⟩ := (f _).mp hu.origin
    have mem := (g _).mpr ⟨p,hp,rfl⟩
    have lo := hv.low _ mem
    simp only [tr,Prod.mk.injEq] at eq lo mem
    refine ⟨by omega, fun h => ?_⟩
    rw [show e.2+p.2 = 0 by omega] at mem
    have := hv.bottom mem
    omega
  have h := bound hs ht x y
  have g := bound ht hs y x
  have ac : a = c := Prod.ext (by omega) (by omega)
  subst c
  have eq (p) := (x p).trans (y p).symm
  have mark := (hs.floor 3).symm.trans ((eq _).trans (ht.floor 3))
  refine ⟨?_,eq⟩
  cases i <;> cases j <;> simp [band] at mark ⊢

/-- Both sides of the family count. The 2 · 5^k shapes are all different
modulo translations, and one free class accounts for at most eight. -/
theorem Ready.count {n s t} (h : Ready n s t) (k : Nat) {m} (rep : Fin m → Cells)
    (cover : Covers (n+7*k) rep) : 5^k ≤ 4*m := by
  let seed : Bool → Cells := fun b => if b then t else s
  let form (x : Bool × Fin (5^k)) := stack x.1 (seed x.1) k x.2.val
  have base (i) : Based i n (seed i) := by cases i; exact h.lhs; exact h.rhs
  have hit (x : Bool × Fin (5^k)) : ∃ j : Fin m × Fin 8, ∃ a : Point,
      ImageOf (form x) ((rep j.1).map (orient j.2)) a := by
    obtain ⟨b,i⟩ := x
    have pair := (h.stack_pair k i.val).pair
    cases b
    · exact cover _ _ pair
    · exact cover _ _ pair.symm
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice hit
  have inj : Function.Injective f := by
    rintro ⟨b,i⟩ ⟨c,j⟩ eq
    obtain ⟨a,ha⟩ := hf (b,i)
    obtain ⟨d,hd⟩ := hf (c,j)
    rw [eq] at ha
    obtain ⟨rfl,same⟩ := ((base b).stack_based k i.val).rigid
      ((base c).stack_based k j.val) ha hd
    exact Prod.ext rfl (Fin.ext ((base b).decode k i.val j.val i.isLt j.isLt same))
  have card := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_fin] at card
  omega

end Polyomino
