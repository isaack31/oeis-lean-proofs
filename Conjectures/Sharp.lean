import Conjectures.SharpChoice
import Conjectures.Threshold100
import Conjectures.Threshold1000

/-! Ordered thresholds and constrained designs. Rank numbers in comments start at one.
The design examples constrain only the top-right cell. All admissible subdiagonals and
first rows are included in the comparison. -/
namespace HT.Stable.Sharp

/-- No fixed list of any suffix length can give the complete first ten
ranks at every order starting before nine. At order eight the last pair
is reversed. Both competing lists must agree at order nine. -/
theorem R10.threshold (N : ℕ) : Stabilizes 10 N ↔ 9 ≤ N := by
  refine sharp (n := 8) (L := 5) (f := fun i : Fin 10 => ends 9 i)
    tenLarge 8 9 (by decide) ?_ N
  rw [entry, entry, formula, formula]
  decide +kernel

/-- At least five choices on the first-to-last link. Rank 45 is optimal. -/
theorem cornerFive {n : ℕ} (hn : 90 ≤ n) :
    BestWith (fun A : Mat n => 5 ≤ corner (by omega) A) (entry n 6 (digits 643215)) := by
  have eq : R100.row 44 = digits 643215 := rfl
  rw [← eq]
  exact firstCorner (by omega) (by decide) (R100.ranks n hn) 5 ⟨44, by decide⟩
    (by decide +kernel) (by decide +kernel)

/-- At least seven choices on the first-to-last link. Rank 799 is optimal. -/
theorem cornerSeven {n : ℕ} (hn : 611 ≤ n) :
    BestWith (fun A : Mat n => 7 ≤ corner (by omega) A) (entry n 8 (digits 86543217)) := by
  have eq : R1000.row 798 = digits 86543217 := rfl
  rw [← eq]
  exact firstCorner (by omega) (by decide) (R1000.ranks n hn) 7 ⟨798, by decide⟩
    (by decide +kernel) (by decide +kernel)

end HT.Stable.Sharp
