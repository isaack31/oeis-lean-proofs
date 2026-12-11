import Conjectures.Family

/-! A sharper count. Partition the orientations by whether the axes are
exchanged. Within one part the entire code, including its side, is unique. -/
namespace Polyomino

/-- Two distant cells on the last row, and its left endpoint. -/
structure Cap (s : Cells) (x z y : Int) : Prop where
  gap : x+13 < z
  left : (x,y) ∈ s
  right : (z,y) ∈ s
  top : ∀ p ∈ s, p.2 ≤ y ∧ (p.2 = y → x ≤ p.1)

theorem Cap.stack_cap {s x z y} (h : Cap s x z y) (hy : 0 < y)
    (b k i) : ∃ l r, Cap (stack b s k i) l r (y+k) := by
  induction k generalizing i with
  | zero => exact ⟨x,z,by simpa [stack]⟩
  | succ k ih =>
    obtain ⟨l,r,c⟩ := ih (i/5)
    let e : Fin 5 := ⟨i%5,by omega⟩
    let d := (offset e).1
    rw [show y+↑(k+1) = 1+(y+k) by omega]
    refine ⟨d+l,d+r,by have := c.gap; omega,
      List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,c.left,rfl⟩)),
      List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,c.right,rfl⟩)),?_⟩
    intro p hp
    rcases List.mem_append.mp hp with u|u
    · have := band_low b p ((strip_perm b e).mem_iff.mp u)
      omega
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp u
      have := c.top q hq
      change 1+q.2 ≤ 1+(y+k) ∧ (1+q.2 = 1+(y+k) → d+l ≤ d+q.1)
      omega

def Mirror (s t : Cells) : Prop := ∀ p ∈ s, (13-p.1,p.2) ∈ t

theorem Based.edge {b n s} (h : Based b n s) : (13,0) ∈ s :=
  (h.floor _).mpr (by cases b <;> decide)

/-- A possible reflection must also reflect the two shapes before the
latest extension. The two endpoints determine its horizontal offset. -/
theorem Mirror.peel {b c n s t e f} (h : Mirror (extend b e s) (extend c f t))
    (hs : Based b n s) (ht : Based c n t) : Mirror s t := by
  let a := (offset e).1
  let d := (offset f).1
  have move (p) (hp : p ∈ s) : (13-(a+p.1)-d,p.2) ∈ t := by
    have m := h _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,hp,rfl⟩)))
    rcases List.mem_append.mp m with u|u
    · have h0 := band_low c _ ((strip_perm c f).mem_iff.mp u)
      have := hs.low _ hp
      simp only [tr,offset] at h0
      omega
    · obtain ⟨q,hq,eq⟩ := List.mem_map.mp u
      change (d+q.1,1+q.2) = (13-(a+p.1),1+p.2) at eq
      rw [Prod.mk.injEq] at eq
      rwa [show (13-(a+p.1)-d,p.2) = q from Prod.ext (by dsimp; omega) (by dsimp; omega)]
  have l := ht.bottom (move _ hs.origin)
  have r := ht.bottom (move _ hs.edge)
  dsimp only at l r
  intro p hp
  rw [show 13-p.1 = 13-(a+p.1)-d by omega]
  exact move p hp

theorem Cap.noMirror {s t x z y b c n} (hs : Cap s x z y) (ht : Cap t x z y)
    (off : 13 < x+z) (u : Based b n s) (v : Based c n t) (k i j : Nat) :
    ¬ Mirror (stack b s k i) (stack c t k j) := by
  induction k generalizing i j with
  | zero =>
    intro h
    have q : (13-z,y) ∈ t := h _ hs.right
    have l : x ≤ 13-z := (ht.top _ q).2 rfl
    omega
  | succ k ih =>
    intro h
    exact ih (i/5) (j/5) (Mirror.peel (e := ⟨i%5,by omega⟩) (f := ⟨j%5,by omega⟩)
      h (u.stack_based _ _) (v.stack_based _ _))

/-- The diagonal of the signed permutation matrix can be read from
its action on the vector (1,1), once the exchange of axes is known. -/
def swaps (d : Fin 8) : Bool := d == 1 || d == 3 || d == 6 || d == 7
def sign (b : Bool) (x : Int) := if b then -x else x

theorem axes (d e : Fin 8) :
    ∃ b c, ∀ p, orient e p =
      (sign b (if swaps d = swaps e then (orient d p).1 else (orient d p).2),
       sign c (if swaps d = swaps e then (orient d p).2 else (orient d p).1)) := by
  have form (i : Fin 8) (p : Point) :
      orient i p = (sign (decide ((orient i (1,1)).1 < 0)) (if swaps i then p.2 else p.1),
        sign (decide ((orient i (1,1)).2 < 0)) (if swaps i then p.1 else p.2)) := by
    have cases : ∀ j : Fin 8, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 :=
      by decide
    rcases cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have xor (x y : Bool) (z : Int) : sign (x != y) (sign x z) = sign y z := by
    cases x <;> cases y <;> simp [sign]
  let dx := decide ((orient d (1,1)).1 < 0)
  let dy := decide ((orient d (1,1)).2 < 0)
  refine ⟨(if swaps d = swaps e then dx else dy) != decide ((orient e (1,1)).1 < 0),
    (if swaps d = swaps e then dy else dx) != decide ((orient e (1,1)).2 < 0),fun p => ?_⟩
  rw [form e p,form d p]
  cases hd : swaps d <;> cases he : swaps e <;> simp only [dx,dy,
    Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, xor]

def axisMap (same b c : Bool) (x y : Int) (p : Point) : Point :=
  (x+sign b (if same then p.1 else p.2), y+sign c (if same then p.2 else p.1))

theorem axes_of_images {s t : Cells} {r : Cells} {a c i j}
    (hs : ImageOf s (r.map (orient i)) a) (ht : ImageOf t (r.map (orient j)) c) :
    ∃ b e x y, ∀ p : Point, p ∈ s ↔ axisMap (decide (swaps i = swaps j)) b e x y p ∈ t := by
  obtain ⟨b,e,f⟩ := axes i j
  let same := decide (swaps i = swaps j)
  let x := c.1-sign b (if same then a.1 else a.2)
  let y := c.2-sign e (if same then a.2 else a.1)
  let M := axisMap same b e x y
  have inj : Function.Injective M := by
    intro p q eq
    simp only [M,axisMap,sign,Prod.mk.injEq] at eq
    apply Prod.ext <;> split_ifs at eq <;> omega
  have eq (w : Point) : tr c (orient j w) = M (tr a (orient i w)) := by
    rw [f]
    simp only [M,axisMap,x,y,same,decide_eq_true_eq,tr,sign,Prod.mk.injEq]
    split_ifs <;> omega
  refine ⟨b,e,x,y,fun p => ?_⟩
  change p ∈ s ↔ M p ∈ t
  rw [hs,ht]
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
    exact ⟨orient j w,List.mem_map.mpr ⟨_,hw,rfl⟩,eq w⟩
  · rintro ⟨q,hq,h⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
    exact ⟨orient i w,List.mem_map.mpr ⟨_,hw,rfl⟩,inj ((eq w).symm.trans h)⟩

/-- With the axes fixed, the wide last row forces the vertical direction.
A left-right reversal would have to mirror the original seeds. -/
theorem parallel_rigid {s t x z y n b c}
    (hs : Based b n s) (ht : Based c n t)
    (cap : Cap s x z y) (bound : ∀ q ∈ t, q.2 ≤ y) (forbid : ¬ Mirror s t)
    {u v : Bool} {a d : Int} (rel : ∀ p, p ∈ s ↔ axisMap true u v a d p ∈ t) :
    b = c ∧ (∀ p, p ∈ s ↔ p ∈ t) := by
  have m0 := (rel _).mp hs.origin
  have m1 := (rel _).mp cap.left
  have m2 := (rel _).mp cap.right
  have m3 := (rel _).mp hs.edge
  have lim {i j : Int} (hp : (i,j) ∈ t) :
      0 ≤ j ∧ j ≤ y ∧ (j = 0 → 0 ≤ i ∧ i ≤ 13) :=
    ⟨ht.low _ hp,bound _ hp,fun h => ht.bottom (h ▸ hp)⟩
  have p := lim m0
  have q := lim m1
  have r := lim m2
  have w := lim m3
  have := cap.gap
  cases v <;> cases u <;> simp only [sign, if_true, Bool.false_eq_true,
    if_false] at p q r w
  · have ad : a = 0 ∧ d = 0 := by omega
    have eq (l : Point) : l ∈ s ↔ l ∈ t := by
      simpa [axisMap,sign,ad.1,ad.2] using rel l
    have mark := (hs.floor 3).symm.trans ((eq _).trans (ht.floor 3))
    refine ⟨?_,eq⟩
    cases b <;> cases c <;> simp [band] at mark ⊢
  · have ad : a = 13 ∧ d = 0 := by omega
    apply False.elim
    apply forbid
    intro l hl
    simpa [axisMap,sign,ad.1,ad.2,sub_eq_add_neg] using (rel l).mp hl
  · omega
  · omega

/-- If two shapes are represented by the same free class but use
opposite axis orders, one has to span at least 13 units vertically. -/
theorem swap_requires_height {s t : Cells} {b n k u v a d}
    (hs : Based b n s) (low : ∀ q ∈ t, 0 ≤ q.2) (high : ∀ q ∈ t, q.2 ≤ (3:Int)+↑(k:Nat))
    (rel : ∀ p, p ∈ s ↔ axisMap false u v a d p ∈ t) : 2 ≤ k := by
  have h0 := (rel _).mp hs.origin
  have h1 := (rel _).mp hs.edge
  have := low _ h0
  have := low _ h1
  have := high _ h0
  have := high _ h1
  cases v <;> simp [axisMap,sign] at * <;> omega

/-- Conditions needed for the sharp count, independent of the particular
finite checks used to prove the local condition excluding an axis swap. -/
def NoSwap (s : Cells) : Prop :=
  ∀ {t b n k i}, Based b n t → 2 ≤ k → ∀ (a d : Int) (u v : Bool),
    ¬ ∀ p : Point, p ∈ stack b t k i ↔ (a+(if u then -p.2 else p.2),d+(if v then -p.1 else p.1)) ∈ s

def Seed (s t : Cells) (b : Bool) := if b then t else s

/-- Two full families, with no division by the order of the symmetry group. -/
theorem count_orbits {s t n x z} (h : Ready n s t)
    (cap : ∀ b, Cap (Seed s t b) x z 3) (off : 13 < x+z)
    (k : Nat) (ns : ∀ b i, NoSwap (stack b (Seed s t b) k i))
    {m} (rep : Fin m → Cells) (cover : Covers (n+7*k) rep) :
    2*5^k ≤ m := by
  let form (w : Bool × Fin (5^k)) := stack w.1 (Seed s t w.1) k w.2.val
  have base (i) : Based i n (Seed s t i) := by cases i; exact h.lhs; exact h.rhs
  have hit (w : Bool × Fin (5^k)) : ∃ j : Fin m × Fin 8, ∃ a : Point,
      ImageOf (form w) ((rep j.1).map (orient j.2)) a := by
    obtain ⟨b,i⟩ := w
    have pair := (h.stack_pair k i.val).pair
    cases b
    · exact cover _ _ pair
    · exact cover _ _ pair.symm
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice hit
  have inj : Function.Injective (fun w => (f w).1) := by
    rintro ⟨b,i⟩ ⟨c,j⟩ eq
    obtain ⟨a,ha⟩ := hf (b,i)
    obtain ⟨d,hd⟩ := hf (c,j)
    change (f (b,i)).1 = (f (c,j)).1 at eq
    rw [eq] at ha
    obtain ⟨u,v,l,r,rel⟩ := axes_of_images ha hd
    have si := (base b).stack_based k i.val
    have sj := (base c).stack_based k j.val
    obtain ⟨_,_,ci⟩ := (cap b).stack_cap (by decide) b k i.val
    obtain ⟨_,_,cj⟩ := (cap c).stack_cap (by decide) c k j.val
    have high := fun q hq => (cj.top q hq).1
    cases hsw : decide (swaps (f (b,i)).2 = swaps (f (c,j)).2) <;> rw [hsw] at rel
    · have hk := swap_requires_height si sj.low high rel
      exact False.elim (@ns c j.val (Seed s t b) b n k i.val (base b) hk l r u v rel)
    · have nm := (cap b).noMirror (cap c) off (base b) (base c) k i.val j.val
      obtain ⟨rfl,same⟩ := parallel_rigid si sj ci high nm rel
      exact Prod.ext rfl (Fin.ext ((base b).decode k i.val j.val i.isLt j.isLt same))
  simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] using
    Fintype.card_le_of_injective _ inj

end Polyomino
