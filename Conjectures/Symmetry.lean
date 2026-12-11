import Conjectures.Certificates
import Mathlib.Tactic.NormNum

/-! A choice of stagger that rules out all eight lattice symmetries.
The offset (2,1) makes the horizontal reach grow faster than the height. -/
namespace Polyomino

def Skew (s t : Cells) : Prop :=
  ∃ x z y : Int, 0 < y ∧ y < z ∧ x+13 < z ∧ (x,y) ∈ s ∧ (z,y) ∈ s ∧
    ∀ q ∈ t, q.2 ≤ y ∧ (q.2 = y → 13 < q.1 + z)

theorem Skew.more {s t} (h : Skew s t) :
    Skew (extend false 4 s) (extend true 4 t) := by
  obtain ⟨x,z,y,hy,hz,gap,hx,hr,top⟩ := h
  refine ⟨2+x,2+z,1+y,by omega,by omega,by omega, List.mem_append.mpr
    (.inr (List.mem_map.mpr ⟨_,hx,rfl⟩)), List.mem_append.mpr
    (.inr (List.mem_map.mpr ⟨_,hr,rfl⟩)),?_⟩
  intro p hp
  rcases List.mem_append.mp hp with a|a
  · have := band_low true p ((strip_perm true 4).mem_iff.mp a)
    omega
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp a
    have := top q hq
    change 1+q.2 ≤ 1+y ∧ (1+q.2 = 1+y → 13 < 2+q.1+(2+z))
    omega

theorem Skew.excludes_all {n s t} (h : Skew s t) (r : Ready n s t) :
    Incongruent s t := by
  obtain ⟨x,z,y,hy,hz,gap,hx,hr,top⟩ := h
  have limits {u v : Int} (hp : (u,v) ∈ t) :
      0 ≤ v ∧ v ≤ y ∧ (v = 0 → 0 ≤ u ∧ u ≤ 13) ∧ (v = y → 13 < u+z) :=
    ⟨r.rhs.low _ hp,(top _ hp).1,fun e => r.rhs.bottom (e ▸ hp),(top _ hp).2⟩
  rintro d ⟨a,b⟩ inc
  have od := inc _ r.lhs.origin
  have lo := inc _ hx
  have hi := inc _ hr
  have d13 := inc (13,0) ((r.lhs.floor _).mpr (by decide))
  have p := limits od
  have q := limits lo
  have w := limits hi
  have v := limits d13
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by
    clear inc od lo hi d13 p q w v; revert d
    decide
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r.pair.2.2.2 false (a,b) inc
  all_goals
    norm_num [orient, tr] at p q w v
    omega

end Polyomino
