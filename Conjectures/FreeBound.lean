import Conjectures.Orientations
import Conjectures.Regular

/-! No loss from the eight orientations. For each area 41 to 47 the
initial pair has a common asymmetric top row span. Both local geometric
conditions excluding an exchange of axes survive arbitrary extensions. -/
namespace Polyomino

def Marked (n : Nat) := ∃ s t x z, Ready n s t ∧ 13 < x+z ∧
  (∀ b, Cap (Seed s t b) x z 3) ∧ Regular s ∧ Regular t

set_option maxHeartbeats 3000000 in
open Seeds in
theorem marked (n : Nat) (lo : 41 ≤ n) (hi : n ≤ 47) : Marked n := by
  have cases : n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨_,_,-1,18,start34.more 4,by decide,?_,
      reg_p34.more start34.lhs 4,reg_q34.more start34.rhs 4⟩
    intro b; cases b <;> constructor <;> decide +kernel
  · refine ⟨_,_,-1,19,start35.more 4,by decide,?_,
      reg_p35.more start35.lhs 4,reg_q35.more start35.rhs 4⟩
    intro b; cases b <;> constructor <;> decide +kernel
  · refine ⟨_,_,-2,19,start36.more 4,by decide,?_,
      reg_p36.more start36.lhs 4,reg_q36.more start36.rhs 4⟩
    intro b; cases b <;> constructor <;> decide +kernel
  · refine ⟨_,_,-1,15,start44,by decide,?_,reg_p44,reg_q44⟩
    intro b; cases b <;> constructor <;> decide +kernel
  · refine ⟨_,_,-1,16,start45,by decide,?_,reg_p45,reg_q45⟩
    intro b; cases b <;> constructor <;> decide +kernel
  · refine ⟨_,_,-1,17,start46,by decide,?_,reg_p46,reg_q46⟩
    intro b; cases b <;> constructor <;> decide +kernel
  · refine ⟨_,_,-1,18,start47,by decide,?_,reg_p47,reg_q47⟩
    intro b; cases b <;> constructor <;> decide +kernel

/-- At each area n ≥ 41 every cover by free representatives of shapes
admitting a partner has at least twice five to the power floor((n−41)/7)
members. In particular both members of each constructed pair count. -/
theorem freeLowerBound (n : Nat) (hn : 41 ≤ n) {m : Nat} (rep : Fin m → Cells)
    (cover : Covers n rep) : 2*5^((n-41)/7) ≤ m := by
  let k := (n-41)/7
  let r := n-7*k
  have lo : 41 ≤ r := by unfold r k; omega
  have hi : r ≤ 47 := by unfold r k; omega
  obtain ⟨s,t,x,z,h,off,cap,p,q⟩ := marked r lo hi
  refine count_orbits h cap off k ?_ rep (by rwa [show r+7*k = n by unfold r k; omega])
  intro b i t' b' n' k' i' base hk a d u v
  have reg : Regular (stack b (Seed s t b) k i) := by
    cases b
    · exact p.stack_reg h.lhs k i
    · exact q.stack_reg h.rhs k i
  exact reg.noSwap base hk a d u v

end Polyomino
