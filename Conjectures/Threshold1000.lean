import Conjectures.Sharp1000
import Conjectures.SharpPoly
import Conjectures.SharpMain

/-! The exact threshold for the first 1000 matrices. -/
namespace HT.Stable.Sharp.R1000
open Finset Polynomial
set_option maxHeartbeats 5000000

theorem model : Model 8 612 w := by
  intro f t
  norm_num [cost, eval_finset_sum, sum_range_succ, sq0, sq1, sq2, sq3, sq4, sq5, sq6, sq7,
    reward, score, w, List.getD]
  ring

private theorem lastCost (x : ℤ) :
    (cost 8 (row 999)).eval x =
      (14)*x^1 + (-198)*x^2 + (1055)*x^3 + (-2648)*x^4 + (3192)*x^5 + (-1668)*x^6 + (280)*x^7 := by
  change (cost 8 (digits 85726341)).eval x = _
  norm_num [cost, eval_finset_sum, sum_range_succ, sq0, sq1, sq2, sq3, sq4, sq5, sq6, sq7, digits]
  ring

theorem gap (t : ℤ) (ht : 0 ≤ t) :
    (t+612)*(cost 8 (row 999)).eval (t+612) < (edge 8).eval (t+612) := by
  have e : (edge 8).eval (t+612) - (t+612)*(cost 8 (row 999)).eval (t+612) =
      1991614739818237306194825 + 26123469976637669484688*t^1 + 149910628450227449908*t^2 +
      491579673625472274*t^3 + 1007472995031110*t^4 + 1321450440536*t^5 +
      1083294072*t^6 + 507460*t^7 + 104*t^8 := by
    rw [lastCost]
    norm_num [edge, sq8, sq7]
    ring
  apply sub_pos.mp
  rw [e]
  positivity

theorem low (t : ℤ) (ht : 0 ≤ t) :
    (cost 8 (row 999)).eval (t+612) ≤ 280*(t+612)^7 := by
  have e : 280*(t+612)^7 - (cost 8 (row 999)).eval (t+612) =
      87366773454091093800 + 856983565878596050*t^1 + 3502575079355250*t^2 +
      7634861194849*t^3 + 9361326008*t^4 + 6121704*t^5 +
      1668*t^6 := by
    rw [lastCost]
    ring
  apply sub_nonneg.mp
  rw [e]
  positivity

theorem ranks (n : ℕ) (hn : 611 ≤ n) :
    Ranks (fun i : Fin 1000 => entry n 8 (row i)) :=
  certify (C := 280) (by decide) model order cols gap low (by decide) (by decide) (by omega)

/-- Ranks 416 and 417 in the stable list have the opposite order at n = 610. -/
theorem crossing :
    (entry 610 8 (row 415)).permanent < (entry 610 8 (row 416)).permanent := by
  have a := model (row 415) (-1)
  have b := model (row 416) (-1)
  have h : reward 8 w (row 415) (-1) < reward 8 w (row 416) (-1) := by decide +kernel
  rw [show (-1:ℤ)+↑(612:ℕ) = ↑(610:ℕ)+1 by decide] at a b
  apply byCost (by decide) (by decide)
  omega

theorem threshold (N : ℕ) : Stabilizes 1000 N ↔ 611 ≤ N :=
  sharp (n := 610) (f := fun i : Fin 1000 => row i) ranks 415 416 (by decide) crossing N

end HT.Stable.Sharp.R1000
