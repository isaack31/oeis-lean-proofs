import Conjectures
import Lean.Util.CollectAxioms

/- Check the public claims, including the matrix bridge, after importing
the compiled library. Fail on any extra axiom, including sorryAx. -/
open Lean in
run_cmd do
  for name in [``Polyomino.refutation, ``HT.maximumPermanent] do
    let used ← collectAxioms name
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    for ax in used do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"{name} : {used}"
