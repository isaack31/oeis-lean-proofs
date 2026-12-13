import Conjectures.Sharp100
import Conjectures.SharpPoly
import Conjectures.SharpMain

/-! The exact threshold for the first 100 matrices. -/
namespace HT.Stable.Sharp.R100
open Finset Polynomial
set_option maxHeartbeats 5000000

theorem model : Model 6 91 w := by
  intro f t
  norm_num [cost, eval_finset_sum, sum_range_succ, sq0, sq1, sq2, sq3, sq4, sq5,
    reward, score, w, List.getD]
  ring

private theorem lastCost (x : ℤ) :
    (cost 6 (row 99)).eval x =
      (-6)*x^0 + (75)*x^1 + (-320)*x^2 + (558)*x^3 + (-380)*x^4 + (76)*x^5 := by
  change (cost 6 (digits 546123)).eval x = _
  norm_num [cost, eval_finset_sum, sum_range_succ, sq0, sq1, sq2, sq3, sq4, sq5, digits]
  ring

theorem gap (t : ℤ) (ht : 0 ≤ t) :
    (t+91)*(cost 6 (row 99)).eval (t+91) < (edge 6).eval (t+91) := by
  have e : (edge 6).eval (t+91) - (t+91)*(cost 6 (row 99)).eval (t+91) =
      1291489945389 + 95451617262*t^1 + 2910321642*t^2 +
      46937728*t^3 + 422882*t^4 + 2020*t^5 +
      4*t^6 := by
    rw [lastCost]
    norm_num [edge, sq6, sq5]
    ring
  apply sub_pos.mp
  rw [e]
  positivity

theorem low (t : ℤ) (ht : 0 ≤ t) :
    (cost 6 (row 99)).eval (t+91) ≤ 76*(t+91)^5 := by
  have e : 76*(t+91)^5 - (cost 6 (row 99)).eval (t+91) =
      25640635663 + 1131623691*t^1 + 18728666*t^2 +
      137762*t^3 + 380*t^4 := by
    rw [lastCost]
    ring
  apply sub_nonneg.mp
  rw [e]
  positivity

theorem ranks (n : ℕ) (hn : 90 ≤ n) :
    Ranks (fun i : Fin 100 => entry n 6 (row i)) :=
  certify (C := 76) (by decide) model order cols gap low (by decide) (by decide) (by omega)

/-- Ranks 31 and 32 in the stable list have the opposite order at n = 89. -/
theorem crossing :
    (entry 89 6 (row 30)).permanent < (entry 89 6 (row 31)).permanent := by
  have a := model (row 30) (-1)
  have b := model (row 31) (-1)
  have h : reward 6 w (row 30) (-1) < reward 6 w (row 31) (-1) := by decide +kernel
  rw [show (-1:ℤ)+↑(91:ℕ) = ↑(89:ℕ)+1 by decide] at a b
  apply byCost (by decide) (by decide)
  omega

theorem threshold (N : ℕ) : Stabilizes 100 N ↔ 90 ≤ N :=
  sharp (n := 89) (f := fun i : Fin 100 => row i) ranks 30 31 (by decide) crossing N

end HT.Stable.Sharp.R100
