import LSWClassification
import Lean

/- Diagnostic only. No declaration of the formal proof imports this file.
   Follow both type and value references within the frozen project.
   Upstream modules in Lean and Mathlib cannot refer to these project files. -/
open Lean

set_option maxHeartbeats 20000000 in
run_cmd do
  let project : List Name := [`CTGrid, `EPSystem, `OHInput, `DVCore, `CTNormalize, `CTTransfer, `DVPositive, `OHStrip, `OHFinite, `OHBlocks, `OHRoute, `OHSimple, `OHSlots, `OHGreedy, `OHSmall, `EHFloor, `OHFloor, `OHColors, `OHSystem, `OHChart, `OHInverse, `OHSeedsA, `OHSeedsB, `OHSeedsC3, `OHSeedsC5, `OHSeedsR, `OHFamilies, `OHTwist, `OHSeedsE6, `OHSeedsE8, `OHSeedsE14, `OHSeedsE28, `OHSeedsE38, `OHBranches, `OHGeometry, `OHWidth, `ReducedArithmetic, `TCPrime, `TCFiber, `TCStair, `ETHeight, `TCFree, `EHCore, `EHForms, `EHPairs, `EHResult, `DVNoSix, `OOClass, `OOProject, `OOSupport, `OOGreedy, `OOForms, `OOWitness, `OOMain, `OOSeeds, `OOReduce, `OOResult, `DVMain, `CTPair, `CTTriple, `CTMain, `SLIndex, `SLGrow, `SLSeeds, `SLPull, `SLMain, `OSGrow, `OSFast, `OF0, `OF1, `OF2, `OF3, `OF4, `OF5, `OF6, `OF7, `OF8, `OSAll, `OSHeight, `OSChart, `OSEntry, `OSGap, `OSSmall, `OSCombine, `OSBounded, `OSParam, `OSMain, `OSPublished, `ESIndex, `ESGrow, `ESFast, `EF0, `EF1, `EF2, `EF3, `EF4, `EF5, `EF6, `EF7, `EF8, `ESAll, `ESHeight, `ESMaps, `ESChart, `ESEntry, `ESGap, `ESSmall, `ESCombine, `ESBounded, `ESParam, `ESMain, `ESPublished, `ESInitial, `ReducedResidues, `TNCore, `TNSeeds, `DRCore, `DRSeeds, `DRMain, `TNMain, `Proof.Statement, `Proof.Extension, `Proof.Seeds, `Proof.Circulant, `SixCore, `SixSeeds, `Six, `OddCore, `OddSeeds, `OddUpper, `DEProfile, `DEContact, `DETail, `DEStair, `DEHeight, `DEData, `DEPlane, `DEColor, `DESeats, `DEContactsGraph, `DEMember, `DERed, `DETiles, `DELocal, `DEBig, `DELink, `DECount, `DEWide, `DEResult, `W3Arithmetic, `W3Lift, `W3Result, `LSWTransport, `LSWCoprime, `LSWReduced, `LSWForward, `LSWOddTwo, `LSWClassification]
  let env ← getEnv
  let roots : List Name := [``LSW18.necessary,``LSW18.coprime_even,
    ``LSW18.forward_signed,``LSW18.raw,``LSW18.signed,``LSW18.author]
  for root in roots do
    let mut seen : NameSet := {}
    let mut work := [root]
    for _ in [:5000000] do
      let c :: rest := work | break
      work := rest
      if seen.contains c then continue
      let some idx := env.getModuleIdxFor? c | throwError "missing module for {c}"
      let modName := env.header.moduleNames[idx.toNat]!
      if !project.contains modName then continue
      seen := seen.insert c
      let some ci := env.find? c | throwError "missing declaration for {c}"
      for d in ci.getUsedConstantsAsSet do
        work := d :: work
    unless work.isEmpty do throwError "incomplete traversal"
    unless seen.contains root && seen.contains ``ColumnTransfer.PD do
      throwError "root or target missing"
    let gt := seen.contains ``OddHeight.WideForms
    let dhl := seen.contains ``ReducedResidues.DHL50
    let neg := root == ``LSW18.necessary
    let cop := root == ``LSW18.coprime_even
    if neg == gt || (neg || cop) == dhl then throwError "unexpected input at {root}"
    if neg || (!cop && root != ``LSW18.forward_signed) then
      for n in [``LSW18.necessary,``LSW18.odd_two,``LSW18.half,``DivisiblePD.NoSix.no_six,
           ``LSW18.OddTwo.impossible,``LSW18.OddTwo.advance,``LSW18.OddTwo.carry] do
        unless seen.contains n do throwError "missing negative reference {n} in {root}"
    unless neg || cop do
      for n in [``LSW18.forward,``LSW18.pull,``LSW18.inverse_range,``LSW18.reduced_rest,
          ``EvenOrder.classification,``OddOdd.raw,``OddHeight.inverse,``DistanceFour.prime_distance_four,
          ``Six.prime_distance_six,``TwoThree.upper,``DoubleEven.double_even,``ReducedResidues.classification,
          ``ThreeNine.odd_columns,``WidthThree.pd,``ColumnTransfer.transfer] do
        unless seen.contains n do throwError "missing positive reference {n} in {root}"
    logInfo m!"{root} reachable project declarations={seen.toArray.size} WideForms={gt} DHL50={dhl}"
  logInfo "DEPENDENCY_AUDIT_OK"
