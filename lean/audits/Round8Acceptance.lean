import YMEYM.Round8Assembly
import YMEYM.Round8ChannelPolynomials
import YMEYM.Round8ContactDivisibility
import YMEYM.Round8ConversionProof
import YMEYM.Round8CopySoft
import YMEYM.Round8Elementary
import YMEYM.Round8FourDim
import YMEYM.Round8LinearForm
import YMEYM.Round8NLSMResidue
import YMEYM.Round8PfaffianMinor
import YMEYM.Round8PlanarCrossing
import YMEYM.Round8ResidueCancel
import YMEYM.Round8Scaling
import YMEYM.Round8SeedContracts
import YMEYM.Round8SimplePoles
import YMEYM.Round8SoftAvoidance
import YMEYM.Round8SoftFace
import YMEYM.Round8SoftPath
import YMEYM.Round8SoftShift
import YMEYM.Round8Specialization
import YMEYM.Round8TraceWitness
import YMEYM.Round8YMResidue

open Lean Elab Command in
run_cmd do
  let roots := [(``PionProjection.Conversion.conversionIdentity, ``PionProjection.Conversion.ConversionIdentityContract),
    (``PionProjection.Contact.linearForm, ``PionProjection.Contact.LinearFormContract),
    (``PionProjection.Contact.softPathExists, ``PionProjection.Contact.SoftPathExistsContract),
    (``PionProjection.Contact.residueDivisibility, ``PionProjection.Contact.ResidueDivisibilityContract),
    (``PionProjection.Contact.copySoft, ``PionProjection.Contact.CopySoftContract),
    (``PionProjection.Contact.scaling, ``PionProjection.Contact.ScalingContract),
    (``PionProjection.Contact.simplePoles, ``PionProjection.Contact.SimplePolesContract),
    (``PionProjection.Contact.specialization, ``PionProjection.Contact.SpecializationContract),
    (``PionProjection.TracePair.tracePairWitness, ``PionProjection.TracePair.TracePairWitnessContract),
    (``PionProjection.Residues.distinctChannelsContract, ``PionProjection.Residues.DistinctChannelsContract),
    (``PionProjection.OddZero.cayleyOddContract, ``PionProjection.OddZero.CayleyOddContract),
    (``PionProjection.CutPhase.cutPhaseContract, ``PionProjection.CutPhase.CutPhaseContract),
    (``PionProjection.HalfParent.halfDivisorContract, ``PionProjection.HalfParent.HalfDivisorContract),
    (``PionProjection.PlanarTrees.sameChannelContract, ``PionProjection.PlanarTrees.SameChannelContract),
    (``PionProjection.Residues.nlsmResidueContract, ``PionProjection.Residues.NLSMResidueContract),
    (``PionProjection.PlanarTrees.crossingContract, ``PionProjection.PlanarTrees.CrossingContract),
    (``PionProjection.Residues.residueCancelContract, ``PionProjection.Residues.ResidueCancelContract),
    (``PionProjection.OddZero.projectedOddContract, ``PionProjection.OddZero.ProjectedOddContract),
    (``PionProjection.Residues.anchorCurrentContract, ``PionProjection.Residues.AnchorCurrentContract),
    (``PionProjection.Residues.fourPointContract, ``PionProjection.Residues.FourPointContract),
    (``PionProjection.PlanarTrees.treeExpansionContract, ``PionProjection.PlanarTrees.TreeExpansionContract),
    (``PionProjection.Contact.softFace, ``PionProjection.Contact.SoftFaceContract),
    (``PionProjection.Residues.ymResidueContract, ``PionProjection.Residues.YMResidueContract),
    (``PionProjection.Contact.assembly, ``PionProjection.Contact.AssemblyContract),
    (``PionProjection.FourDim.genericLocusContract, ``PionProjection.FourDim.GenericLocusContract),
    (``PionProjection.FourDim.genericNotInShellContract, ``PionProjection.FourDim.GenericNotInShellContract),
    (``PionProjection.FourDim.fourDimLiftContract, ``PionProjection.FourDim.FourDimLiftContract),
    (``PionProjection.FourDim.shiftRouteContract, ``PionProjection.FourDim.ShiftRouteContract),
    (``PionProjection.TracePair.minorIdentityContract, ``PionProjection.TracePair.MinorIdentityContract),
    (``PionProjection.TracePair.reducedPfaffianContract, ``PionProjection.TracePair.ReducedPfaffianContract),
    (``PionProjection.SoftShift.commonShiftContract, ``PionProjection.SoftShift.CommonShiftContract),
    (``PionProjection.SoftShift.shiftContract, ``PionProjection.SoftShift.ShiftContract),
    (``PionProjection.SoftShift.degreeCountContract, ``PionProjection.SoftShift.DegreeCountContract),
    (``PionProjection.SoftShift.fiveRelationContract, ``PionProjection.SoftShift.FiveRelationContract),
    (``PionProjection.SoftShift.rankAfterDeletionContract, ``PionProjection.SoftShift.RankAfterDeletionContract),
    (``PionProjection.SoftShift.channelTestContract, ``PionProjection.SoftShift.ChannelTestContract),
    (``PionProjection.SoftShift.halfParentTestContract, ``PionProjection.SoftShift.HalfParentTestContract),
    (``PionProjection.SoftShift.genericExistsContract, ``PionProjection.SoftShift.GenericExistsContract)]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for (thm, contract) in roots do
    let some (.thmInfo info) := (← getEnv).find? thm
      | throwError "{thm} is missing or is not a theorem"
    let some (.defnInfo baseline) := (← getEnv).find? contract
      | throwError "{contract} is missing or is not a definition"
    let expected := mkConst contract (info.levelParams.map Level.param)
    unless info.type == expected && info.levelParams.length == baseline.levelParams.length do
      throwError "{thm} does not have the exact frozen type or universe arity"
    let axioms ← Lean.collectAxioms thm
    unless axioms.all allowed.contains do
      throwError "{thm} uses an unexpected axiom: {axioms}"
    logInfo m!"Exact root type and universe arity verified for {thm}; axioms {axioms}"
