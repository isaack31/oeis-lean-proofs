import Conjectures.Family

namespace Polyomino

/-- Each cell belongs to a run of at least three, and in either vertical
direction with any higher/lower row, there is a neighbour one row away
and at horizontal distance at most two. -/
def Regular (s : Cells) : Prop :=
  (∀ p ∈ s, ∃ l ∈ s, l.2 = p.2 ∧ l.1 ≤ p.1 ∧ p.1 ≤ l.1 + 2 ∧
    (l.1+1,l.2) ∈ s ∧ (l.1+2,l.2) ∈ s) ∧
  (∀ p ∈ s, ∀ q ∈ s, p.2 ≠ q.2 → ∃ r ∈ s, p.1-2 ≤ r.1 ∧ r.1 ≤ p.1+2 ∧
    (p.2 < q.2 → r.2 = p.2+1) ∧ (q.2 < p.2 → r.2 = p.2-1))

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem Regular.more {s b n} (h : Regular s) (hs : Based b n s) (e : Fin 5) :
    Regular (extend b e s) := by
  let d := offset e
  have far : -2 ≤ d.1 ∧ d.1 ≤ 2 := by simp [d,offset]; omega
  have d2 : d.2 = 1 := rfl
  have mem (p) : p ∈ extend b e s ↔ p ∈ band b ∨ ∃ q ∈ s, tr d q = p := by
    rw [extend,List.mem_append,(strip_perm b e).mem_iff,List.mem_map]
  have add {p} (hp : p ∈ s) : tr d p ∈ extend b e s :=
    (mem _).mpr (.inr ⟨_,hp,rfl⟩)
  have old {p} (hp : p ∈ band b) : p ∈ extend b e s :=
    (mem _).mpr (.inl hp)
  constructor
  · intro p hp
    rcases (mem _).mp hp with hb|⟨q,hq,rfl⟩
    · have r : Regular (band b) := by cases b <;> unfold Regular <;> decide +kernel
      obtain ⟨l,hl,f,g,j,k,m⟩ := r.1 p hb
      exact ⟨l,old hl,f,g,j,old k,old m⟩
    · obtain ⟨l,hl,f,g,j,k,m⟩ := h.1 q hq
      refine ⟨_,add hl,by simp [tr,f],by simp [tr,g],?_,?_,?_⟩
      · simp only [tr]; omega
      · simpa [tr,add_assoc] using add k
      · simpa [tr,add_assoc] using add m
  intro p hp q hq ne
  rcases (mem _).mp hp with hp|⟨x,hx,rfl⟩
  · have py := band_low _ _ hp
    have qy := (hs.more e).low _ hq
    have pm : p ∈ s := by
      obtain ⟨x,y⟩ := p
      change y = 0 at py
      subst y; exact (hs.floor x).mpr hp
    exact ⟨_,add pm,by simp only [tr]; omega,by simp only [tr]; omega,
      by simp only [tr]; omega,by omega⟩
  · have xy := hs.low _ hx
    by_cases zero : q.2 = 0
    · by_cases bot : x.2 = 0
      · have hb : (x.1,0) ∈ band b := (hs.floor _).mp (by rw [← bot]; exact hx)
        refine ⟨_,old hb,?_⟩
        simp only [tr]; omega
      · obtain ⟨r,hr,l,u,f,g⟩ := h.2 x hx _ hs.origin (by simp; omega)
        refine ⟨_,add hr,?_⟩
        simp only [tr] at *; omega
    · rcases (mem _).mp hq with hb|⟨y,hy,rfl⟩
      · exact (zero (band_low _ _ hb)).elim
      · obtain ⟨r,hr,l,u,f,g⟩ := h.2 x hx y hy (by simp [tr] at ne; exact ne)
        refine ⟨_,add hr,?_⟩
        simp only [tr] at *; omega

theorem Regular.stack_reg {s b n} (h : Regular s) (hs : Based b n s) (k i : Nat) :
    Regular (stack b s k i) := by
  induction k generalizing i with
  | zero => exact h
  | succ k ih => exact (ih (i/5)).more (hs.stack_based k (i/5)) _

theorem Based.rows {t b n} (ht : Based b n t) (k i : Nat) (y : Int)
    (lo : 0 ≤ y) (hi : y ≤ k) :
    ∃ c : Int, ∀ x : Int, (x,y) ∈ stack b t k i ↔ (x-c,0) ∈ band b := by
  induction k generalizing i y with
  | zero =>
    have : y = 0 := by omega
    subst y
    exact ⟨0,fun x => by simpa [stack] using ht.floor x⟩
  | succ k ih =>
    by_cases zero : y = 0
    · subst y
      exact ⟨0,fun x => by simpa using (ht.stack_based (k+1) i).floor x⟩
    obtain ⟨c,hc⟩ := ih (i/5) (y-1) (by omega) (by omega)
    let e : Fin 5 := ⟨i%5,by omega⟩
    let d := offset e
    have d2 : d.2 = 1 := rfl
    refine ⟨d.1+c, fun x => ?_⟩
    rw [stack, extend, List.mem_append, List.mem_map]
    constructor
    · rintro (a|⟨⟨u,v⟩,hp,he⟩)
      · exact (zero (band_low _ _ ((strip_perm _ _).mem_iff.mp a))).elim
      change tr d (u,v) = (x,y) at he
      simp only [tr,Prod.mk.injEq] at he
      rw [show x - (d.1+c) = u-c by omega, ← hc, show y-1 = v by omega]
      exact hp
    · intro h
      right
      refine ⟨(x-d.1,y-1),?_,?_⟩
      · rw [hc,show x-d.1-c = x-(d.1+c) by omega]
        exact h
      · change tr d _ = _
        simp [tr,d,offset]

theorem Regular.noSwap {s t b n k i} (h : Regular s) (ht : Based b n t) (hk : 2 ≤ k)
    (a d : Int) (u v : Bool) :
    ¬ ∀ p : Point, p ∈ stack b t k i ↔
      (a+(if u then -p.2 else p.2),d+(if v then -p.1 else p.1)) ∈ s := by
  intro eq
  let T := stack b t k i
  have B : Based b (n+7*k) T := ht.stack_based k i
  let f (x y : Int) : Point := (a+(if u then -y else y),d+(if v then -x else x))
  have useF (x y : Int) : (x,y) ∈ T ↔ f x y ∈ s := eq (x,y)
  have surj (q : Point) (hq : q ∈ s) : ∃ x y : Int, (x,y) ∈ T ∧ f x y = q := by
    let x := if v then d-q.2 else q.2-d
    let y := if u then a-q.1 else q.1-a
    have e : f x y = q := by
      unfold f x y; apply Prod.ext <;> simp only <;> split_ifs <;> omega
    exact ⟨x,y,(useF _ _).mpr (e ▸ hq),e⟩
  have rise (x : Int) (hx : (x,0) ∈ T) (z : Int) (hz : 0 ≤ z) (hu : z ≤ 2) :
      (x,z) ∈ T := by
    obtain ⟨l,hl,e,j,m,r1,r2⟩ := h.1 _ ((useF _ _).mp hx)
    obtain ⟨x0,y0,h0,q0⟩ := surj _ hl
    obtain ⟨x2,y2,h2,q2⟩ := surj _ r2
    have l0 := B.low _ h0
    have l2 := B.low _ h2
    apply (useF _ _).mpr
    have : f x z = l ∨ f x z = (l.1+1,l.2) ∨ f x z = (l.1+2,l.2) := by
      simp only [f,Prod.ext_iff] at q0 q2 e j m ⊢
      cases u <;> simp at q0 q2 e j m ⊢ <;> omega
    rcases this with e|e|e <;> rw [e] <;> assumption
  have aligned (y : Int) (lo : 0 ≤ y) (hi : y ≤ 2) (x : Int) :
      (x,y) ∈ T ↔ (x,0) ∈ band b := by
    obtain ⟨c,hc⟩ := ht.rows k i y lo (by omega)
    have left := (hc 0).mp (rise _ B.origin y lo hi)
    have right := (hc 13).mp (rise _ ((B.floor _).mpr (by cases b <;> decide)) y lo hi)
    have l := B.bottom ((B.floor _).mpr left)
    have r := B.bottom ((B.floor _).mpr right)
    have : c = 0 := by omega
    subst c
    simpa using hc x
  let j : Int := if b then 3 else 2
  have hj : j < 13 := by unfold j; split <;> omega
  have p := (useF j 0).mp ((B.floor _).mpr (by cases b <;> decide))
  have q := (useF 13 0).mp ((B.floor _).mpr (by cases b <;> decide))
  obtain ⟨r,hr,l,w,hp,hq⟩ := h.2 _ p _ q (by cases v <;> simp [f] <;> omega)
  obtain ⟨x,y,hxy,rfl⟩ := surj _ hr
  have low := B.low _ hxy
  have high : y ≤ 2 := by cases u <;> simp [f] at l w <;> omega
  have ex : x = j + 1 := by cases v <;> simp [f] at hp hq <;> omega
  subst x
  have miss : (j+1,0) ∉ band b := by cases b <;> decide
  exact miss ((aligned y low high _).mp hxy)

theorem regular_of_checks {s : Cells}
    (triples : ∀ p ∈ s, ∃ l ∈ s, l.2 = p.2 ∧ l.1 ≤ p.1 ∧ p.1 ≤ l.1 + 2 ∧
      (l.1+1,l.2) ∈ s ∧ (l.1+2,l.2) ∈ s)
    (up : ∀ p ∈ s, (∀ q ∈ s, q.2 ≤ p.2) ∨
      ∃ r ∈ s, p.1-2 ≤ r.1 ∧ r.1 ≤ p.1+2 ∧ r.2 = p.2+1)
    (down : ∀ p ∈ s, (∀ q ∈ s, p.2 ≤ q.2) ∨
      ∃ r ∈ s, p.1-2 ≤ r.1 ∧ r.1 ≤ p.1+2 ∧ r.2 = p.2-1) : Regular s := by
  refine ⟨triples,?_⟩
  intro p hp q hq neq
  by_cases lt : p.2 < q.2
  · rcases up p hp with h|⟨r,hr,l,w,f⟩
    · exact (lt.not_ge (h _ hq)).elim
    · exact ⟨r,hr,l,w,fun _ => f,by omega⟩
  · rcases down p hp with h|⟨r,hr,l,w,f⟩
    · have := h _ hq; omega
    · exact ⟨r,hr,l,w,by omega,fun _ => f⟩

namespace Seeds
theorem reg_p34 : Regular p34 := by apply regular_of_checks <;> decide +kernel
theorem reg_q34 : Regular q34 := by apply regular_of_checks <;> decide +kernel
theorem reg_p35 : Regular p35 := by apply regular_of_checks <;> decide +kernel
theorem reg_q35 : Regular q35 := by apply regular_of_checks <;> decide +kernel
theorem reg_p36 : Regular p36 := by apply regular_of_checks <;> decide +kernel
theorem reg_q36 : Regular q36 := by apply regular_of_checks <;> decide +kernel
theorem reg_p44 : Regular p44 := by apply regular_of_checks <;> decide +kernel
theorem reg_q44 : Regular q44 := by apply regular_of_checks <;> decide +kernel
theorem reg_p45 : Regular p45 := by apply regular_of_checks <;> decide +kernel
theorem reg_q45 : Regular q45 := by apply regular_of_checks <;> decide +kernel
theorem reg_p46 : Regular p46 := by apply regular_of_checks <;> decide +kernel
theorem reg_q46 : Regular q46 := by apply regular_of_checks <;> decide +kernel
theorem reg_p47 : Regular p47 := by apply regular_of_checks <;> decide +kernel
theorem reg_q47 : Regular q47 := by apply regular_of_checks <;> decide +kernel
end Seeds
end Polyomino
