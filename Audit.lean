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
    ``HT.leadingGrowth, ``HT.thirdDifference, ``HT.threeHighest,
    ``HT.adjacentStrict, ``HT.prefixBarrier, ``HT.Stable.lossIdentity, ``HT.Stable.cost_eval,
    ``HT.Stable.eval_sign, ``HT.Stable.lossKey_eq, ``HT.Stable.key_injective,
    ``HT.Stable.eval_pos_of_margin, ``HT.Stable.massDiff, ``HT.Stable.cutoff_half,
    ``HT.Stable.countWords_eq, ``HT.Stable.capacity_eq, ``HT.Stable.capacity_examples,
    ``HT.Stable.beatsEdgeOfMargin, ``HT.Stable.capacity_width, ``HT.Stable.ranks_of_capacity,
    ``HT.Stable.width_le_previous, ``HT.Stable.halves,
    ``HT.Stable.beatsEdge, ``HT.Stable.ranks_of_width, ``HT.Stable.fixedRanks,
    ``HT.Stable.improves, ``HT.Stable.cutoff_examples, ``HT.Stable.key_examples,
    ``HT.Stable.tenEight,
    ``HT.Stable.tenLarge, ``HT.Stable.tenLoss, ``HT.Stable.fourthGap, ``HT.Stable.lastGap,
    ``HT.tenHighest, ``HT.sharpTen, ``HT.Ranks.agree, ``HT.Stable.fixedRanksTen,
    ``HT.Stable.Sharp.R10.threshold, ``HT.Stable.Sharp.total_eq, ``HT.Stable.Sharp.fill, ``HT.Stable.Sharp.better,
    ``HT.Stable.Sharp.certify, ``HT.Stable.Sharp.restrict, ``HT.Stable.Sharp.sharp,
    ``HT.Stable.Sharp.R100.order, ``HT.Stable.Sharp.R100.cols, ``HT.Stable.Sharp.R100.model,
    ``HT.Stable.Sharp.R100.ranks, ``HT.Stable.Sharp.R100.crossing, ``HT.Stable.Sharp.R100.threshold,
    ``HT.Stable.Sharp.R1000.order, ``HT.Stable.Sharp.R1000.cols, ``HT.Stable.Sharp.R1000.model,
    ``HT.Stable.Sharp.R1000.ranks, ``HT.Stable.Sharp.R1000.crossing, ``HT.Stable.Sharp.R1000.threshold,
    ``HT.Stable.Sharp.firstFit, ``HT.Stable.Sharp.firstCorner,
    ``HT.Stable.Sharp.cornerFive, ``HT.Stable.Sharp.cornerSeven] do
    let used ← collectAxioms name
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    for ax in used do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"{name} : {used}"
