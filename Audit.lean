import Conjectures
import Lean.Util.CollectAxioms

/- Check the public claims, including the matrix bridge, after importing
the compiled library. Fail on any extra axiom, including sorryAx. -/
open Lean in
run_cmd do
  for name in [
    ``Polyomino.refutation, ``Polyomino.counterexample22, ``Polyomino.smallRefutations,
    ``Polyomino.allLarge, ``Polyomino.allLargeStrong, ``Polyomino.almostAll,
    ``Polyomino.unboundedPrimes, ``Polyomino.exponential, ``Polyomino.exponentialExtra,
    ``Polyomino.freeLowerBound,
    ``HT.maximumPermanent, ``HT.finalistStrict, ``HT.uniqueMaximumPermanent,
    ``HT.sizeTwo, ``HT.twoOptima, ``HT.existsUniqueOptimal,
    ``HT.permanentGap, ``HT.permanentMargin, ``HT.largerGap, ``HT.largeGap,
    ``HT.sharpGap, ``HT.gapAtEight, ``HT.sharpGapEquality,
    ``HT.formula, ``HT.valid_iff_perm, ``HT.sharpSecond,
    ``HT.topTwo, ``HT.swapLoss, ``HT.secondPermanent, ``HT.secondTwo,
    ``HT.twoHighest, ``HT.secondTwoCases,
    ``HT.leadingGrowth, ``HT.thirdDifference, ``HT.threeHighest] do
    let used ← collectAxioms name
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    for ax in used do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"{name} : {used}"
