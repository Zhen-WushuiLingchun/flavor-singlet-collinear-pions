import BulkQuartic
import ContactCharge
import ContactRegular
import LinearContact
import LocalDifference
import LowerRank
import PfaffianPhase
import SevenVertex
import StrictAdjacentPole
import YMEYM.ActualF4LaurentResidue20261003
import YMEYM.ActualGenericHalfDivisor20261003
import YMEYM.ActualHalfCutLaurent20261003
import YMEYM.ActualSimplePathGapRegular20261003
import YMEYM.ActualYMSecondRow20261003
import YMEYM.ActualYMThirdRow20261003
import YMEYM.ConservedSoftAvoidance
import YMEYM.DRCyclicAnchors20261018
import YMEYM.DiskSoftConversion
import YMEYM.DoubleSoftAlgebra
import YMEYM.DoubleSoftChain
import YMEYM.DoubleSoftComponents
import YMEYM.DoubleSoftDomain
import YMEYM.DoubleSoftDomainTaylor
import YMEYM.DoubleSoftG1
import YMEYM.DoubleSoftNormalization
import YMEYM.DoubleSoftOperators
import YMEYM.DoubleSoftResponse
import YMEYM.HiddenZerosArc
import YMEYM.HiddenZerosBase
import YMEYM.HiddenZerosBulk
import YMEYM.HiddenZerosDiskGeneric
import YMEYM.HiddenZerosDiskPoints
import YMEYM.HiddenZerosEight
import YMEYM.HiddenZerosFixtureProof
import YMEYM.HiddenZerosRooted
import YMEYM.HiddenZerosRootedSkinny
import YMEYM.HiddenZerosSeven
import YMEYM.HiddenZerosSevenReleases
import YMEYM.HiddenZerosSource
import YMEYM.HiddenZerosTwoRootConsequences
import YMEYM.HiddenZerosTwoRootSupport
import YMEYM.KLTPrefixResidue
import YMEYM.LocalKLTApplication
import YMEYM.MetricProjection
import YMEYM.MixedSoftHardWard20261021
import YMEYM.PionProjectionEndpoint
import YMEYM.QTDSTreeIncidence20261003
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
import YMEYM.SepwordActualHalfCut20261003
import YMEYM.V118TrustedContracts

/- Frozen interface names for the 82 contracts added after the first scalar acceptance. -/
open Lean Elab Command in
run_cmd liftCoreM do
  let entries : List (Name × Name × Name) := [
    (`CompanionVerification.PionProjection.DoubleSoft.a1, `PionProjection.DoubleSoft.A1Contract, `PionProjection.DoubleSoft.a1),
    (`CompanionVerification.PionProjection.DoubleSoft.a1Components, `PionProjection.DoubleSoft.A1ComponentsContract, `PionProjection.DoubleSoft.a1Components),
    (`CompanionVerification.PionProjection.DoubleSoft.a2, `PionProjection.DoubleSoft.A2Contract, `PionProjection.DoubleSoft.a2),
    (`CompanionVerification.PionProjection.DoubleSoft.a3, `PionProjection.DoubleSoft.A3Contract, `PionProjection.DoubleSoft.a3),
    (`CompanionVerification.PionProjection.DoubleSoft.a3Taylor, `PionProjection.DoubleSoft.A3TaylorContract, `PionProjection.DoubleSoft.a3Taylor),
    (`CompanionVerification.PionProjection.DoubleSoft.g1, `PionProjection.DoubleSoft.G1Contract, `PionProjection.DoubleSoft.g1),
    (`CompanionVerification.PionProjection.DoubleSoft.g2, `PionProjection.DoubleSoft.G2Contract, `PionProjection.DoubleSoft.g2),
    (`CompanionVerification.PionProjection.DoubleSoft.chain, `PionProjection.DoubleSoft.ChainContract, `PionProjection.DoubleSoft.chain),
    (`CompanionVerification.PionProjection.DoubleSoft.advisorChain, `PionProjection.DoubleSoft.AdvisorChainContract, `PionProjection.DoubleSoft.advisorChain),
    (`CompanionVerification.PionProjection.DoubleSoft.ref13Normalization, `PionProjection.DoubleSoft.Ref13NormalizationContract, `PionProjection.DoubleSoft.ref13Normalization),
    (`CompanionVerification.PionProjection.DoubleSoft.ref13Operator, `PionProjection.DoubleSoft.Ref13OperatorContract, `PionProjection.DoubleSoft.ref13Operator),
    (`CompanionVerification.PionProjection.HiddenZeros.transportContract, `PionProjection.HiddenZeros.TransportContract, `PionProjection.HiddenZeros.transportContract),
    (`CompanionVerification.PionProjection.HiddenZeros.regularValueUnique, `PionProjection.HiddenZeros.RegularValueUniqueContract, `PionProjection.HiddenZeros.regularValueUnique),
    (`CompanionVerification.PionProjection.HiddenZeros.sourceRepresentationContract, `PionProjection.HiddenZeros.SourceRepresentationContract, `PionProjection.HiddenZeros.sourceRepresentationContract),
    (`CompanionVerification.PionProjection.HiddenZeros.genericDisk_identity, `PionProjection.HiddenZeros.GenericDiskContract, `PionProjection.HiddenZeros.genericDisk_identity),
    (`CompanionVerification.PionProjection.HiddenZeros.diskValue, `PionProjection.HiddenZeros.DiskValueContract, `PionProjection.HiddenZeros.diskValue),
    (`CompanionVerification.PionProjection.HiddenZeros.skinnyZero, `PionProjection.HiddenZeros.SkinnyZeroContract, `PionProjection.HiddenZeros.skinnyZero),
    (`CompanionVerification.PionProjection.HiddenZeros.bulkZero, `PionProjection.HiddenZeros.BulkZeroContract, `PionProjection.HiddenZeros.bulkZero),
    (`CompanionVerification.PionProjection.HiddenZeros.rectangleDegenerationContract, `PionProjection.HiddenZeros.RectangleDegenerationContract, `PionProjection.HiddenZeros.rectangleDegenerationContract),
    (`CompanionVerification.PionProjection.HiddenZeros.rootedIdentity, `PionProjection.HiddenZeros.RootedContract, `PionProjection.HiddenZeros.rootedIdentity),
    (`CompanionVerification.PionProjection.HiddenZeros.skinnyRelease, `PionProjection.HiddenZeros.SkinnyReleaseContract, `PionProjection.HiddenZeros.skinnyRelease),
    (`CompanionVerification.PionProjection.HiddenZeros.twoRoot, `PionProjection.HiddenZeros.TwoRootContract, `PionProjection.HiddenZeros.twoRoot),
    (`CompanionVerification.PionProjection.HiddenZeros.twoRootSupport, `PionProjection.HiddenZeros.TwoRootSupportContract, `PionProjection.HiddenZeros.twoRootSupport),
    (`CompanionVerification.PionProjection.HiddenZeros.twoPionArc, `PionProjection.HiddenZeros.TwoPionArcContract, `PionProjection.HiddenZeros.twoPionArc),
    (`CompanionVerification.PionProjection.HiddenZeros.wideEight, `PionProjection.HiddenZeros.WideEightContract, `PionProjection.HiddenZeros.wideEight),
    (`CompanionVerification.PionProjection.HiddenZeros.fixtureValues, `PionProjection.HiddenZeros.FixtureContract, `PionProjection.HiddenZeros.fixtureValues),
    (`CompanionVerification.PionProjection.HiddenZeros.sevenCompact, `PionProjection.HiddenZeros.SevenCompactContract, `PionProjection.HiddenZeros.sevenCompact),
    (`CompanionVerification.PionProjection.HiddenZeros.sevenReduced, `PionProjection.HiddenZeros.SevenReducedContract, `PionProjection.HiddenZeros.sevenReduced),
    (`CompanionVerification.PionProjection.HiddenZeros.sevenSum, `PionProjection.HiddenZeros.SevenSumContract, `PionProjection.HiddenZeros.sevenSum),
    (`CompanionVerification.PionProjection.HiddenZeros.sevenHardRelease, `PionProjection.HiddenZeros.SevenHardReleaseContract, `PionProjection.HiddenZeros.sevenHardRelease),
    (`CompanionVerification.PionProjection.HiddenZeros.sevenChargeRelease, `PionProjection.HiddenZeros.SevenChargeReleaseContract, `PionProjection.HiddenZeros.sevenChargeRelease),
    (`CompanionVerification.PionProjection.HiddenZeros.local_difference, `PionProjection.HiddenZeros.LocalDifferenceContract, `PionProjection.HiddenZeros.local_difference),
    (`CompanionVerification.PionProjection.HiddenZeros.charge_map, `PionProjection.HiddenZeros.ChargeMapContract, `PionProjection.HiddenZeros.charge_map),
    (`CompanionVerification.PionProjection.HiddenZeros.bulk_quartic, `PionProjection.HiddenZeros.BulkQuarticContract, `PionProjection.HiddenZeros.bulk_quartic),
    (`CompanionVerification.PionProjection.HiddenZeros.skinny_reach, `PionProjection.HiddenZeros.SkinnyReachContract, `PionProjection.HiddenZeros.skinny_reach),
    (`CompanionVerification.PionProjection.HiddenZeros.regular_point, `PionProjection.HiddenZeros.RegularPointContract, `PionProjection.HiddenZeros.regular_point),
    (`CompanionVerification.PionProjection.HiddenZeros.contact_product, `PionProjection.HiddenZeros.ContactProductContract, `PionProjection.HiddenZeros.contact_product),
    (`CompanionVerification.PionProjection.HiddenZeros.contact_uniqueness, `PionProjection.HiddenZeros.ContactUniquenessContract, `PionProjection.HiddenZeros.contact_uniqueness),
    (`CompanionVerification.PionProjection.HiddenZeros.diskPoints_regularValue, `PionProjection.HiddenZeros.DiskPointsContract, `PionProjection.HiddenZeros.diskPoints_regularValue),
    (`CompanionVerification.PionProjection.SevenVertex.seven_vertex, `PionProjection.SevenVertex.SevenVertexContract, `PionProjection.SevenVertex.seven_vertex),
    (`CompanionVerification.PionProjection.LinearContact.linear_contact, `PionProjection.LinearContact.LinearContactContract, `PionProjection.LinearContact.linear_contact),
    (`CompanionVerification.PionProjection.PfaffianPhase.pfaffian_phase, `PionProjection.PfaffianPhase.PfaffianPhaseContract, `PionProjection.PfaffianPhase.pfaffian_phase),
    (`CompanionVerification.PionProjection.KLTResidue.residueContract, `PionProjection.KLTResidue.ResidueContract, `PionProjection.KLTResidue.residueContract),
    (`CompanionVerification.PionProjection.KLTResidue.lower_rank, `PionProjection.KLTResidue.LowerRankContract, `PionProjection.KLTResidue.lower_rank),
    (`CompanionVerification.PionProjection.OddZero.projectedOddContract, `PionProjection.OddZero.ProjectedOddContract, `PionProjection.OddZero.projectedOddContract),
    (`CompanionVerification.PionProjection.OddZero.cayleyOddContract, `PionProjection.OddZero.CayleyOddContract, `PionProjection.OddZero.cayleyOddContract),
    (`CompanionVerification.PionProjection.CutPhase.cutPhaseContract, `PionProjection.CutPhase.CutPhaseContract, `PionProjection.CutPhase.cutPhaseContract),
    (`CompanionVerification.PionProjection.HalfParent.halfDivisorContract, `PionProjection.HalfParent.HalfDivisorContract, `PionProjection.HalfParent.halfDivisorContract),
    (`CompanionVerification.PionProjection.PlanarTrees.sameChannelContract, `PionProjection.PlanarTrees.SameChannelContract, `PionProjection.PlanarTrees.sameChannelContract),
    (`CompanionVerification.PionProjection.PlanarTrees.treeExpansionContract, `PionProjection.PlanarTrees.TreeExpansionContract, `PionProjection.PlanarTrees.treeExpansionContract),
    (`CompanionVerification.PionProjection.PlanarTrees.crossingContract, `PionProjection.PlanarTrees.CrossingContract, `PionProjection.PlanarTrees.crossingContract),
    (`CompanionVerification.PionProjection.Residues.anchorCurrentContract, `PionProjection.Residues.AnchorCurrentContract, `PionProjection.Residues.anchorCurrentContract),
    (`CompanionVerification.PionProjection.Residues.fourPointContract, `PionProjection.Residues.FourPointContract, `PionProjection.Residues.fourPointContract),
    (`CompanionVerification.PionProjection.Residues.ymResidueContract, `PionProjection.Residues.YMResidueContract, `PionProjection.Residues.ymResidueContract),
    (`CompanionVerification.PionProjection.Residues.nlsmResidueContract, `PionProjection.Residues.NLSMResidueContract, `PionProjection.Residues.nlsmResidueContract),
    (`CompanionVerification.PionProjection.Residues.distinctChannelsContract, `PionProjection.Residues.DistinctChannelsContract, `PionProjection.Residues.distinctChannelsContract),
    (`CompanionVerification.PionProjection.Residues.residueCancelContract, `PionProjection.Residues.ResidueCancelContract, `PionProjection.Residues.residueCancelContract),
    (`CompanionVerification.PionProjection.SoftShift.shiftContract, `PionProjection.SoftShift.ShiftContract, `PionProjection.SoftShift.shiftContract),
    (`CompanionVerification.PionProjection.SoftShift.degreeCountContract, `PionProjection.SoftShift.DegreeCountContract, `PionProjection.SoftShift.degreeCountContract),
    (`CompanionVerification.PionProjection.SoftShift.fiveRelationContract, `PionProjection.SoftShift.FiveRelationContract, `PionProjection.SoftShift.fiveRelationContract),
    (`CompanionVerification.PionProjection.SoftShift.rankAfterDeletionContract, `PionProjection.SoftShift.RankAfterDeletionContract, `PionProjection.SoftShift.rankAfterDeletionContract),
    (`CompanionVerification.PionProjection.SoftShift.channelTestContract, `PionProjection.SoftShift.ChannelTestContract, `PionProjection.SoftShift.channelTestContract),
    (`CompanionVerification.PionProjection.SoftShift.halfParentTestContract, `PionProjection.SoftShift.HalfParentTestContract, `PionProjection.SoftShift.halfParentTestContract),
    (`CompanionVerification.PionProjection.SoftShift.commonShiftContract, `PionProjection.SoftShift.CommonShiftContract, `PionProjection.SoftShift.commonShiftContract),
    (`CompanionVerification.PionProjection.SoftShift.genericExistsContract, `PionProjection.SoftShift.GenericExistsContract, `PionProjection.SoftShift.genericExistsContract),
    (`CompanionVerification.PionProjection.TracePair.minorIdentityContract, `PionProjection.TracePair.MinorIdentityContract, `PionProjection.TracePair.minorIdentityContract),
    (`CompanionVerification.PionProjection.TracePair.reducedPfaffianContract, `PionProjection.TracePair.ReducedPfaffianContract, `PionProjection.TracePair.reducedPfaffianContract),
    (`CompanionVerification.PionProjection.TracePair.tracePairWitness, `PionProjection.TracePair.TracePairWitnessContract, `PionProjection.TracePair.tracePairWitness),
    (`CompanionVerification.PionProjection.Contact.specialization, `PionProjection.Contact.SpecializationContract, `PionProjection.Contact.specialization),
    (`CompanionVerification.PionProjection.Contact.simplePoles, `PionProjection.Contact.SimplePolesContract, `PionProjection.Contact.simplePoles),
    (`CompanionVerification.PionProjection.Contact.residueDivisibility, `PionProjection.Contact.ResidueDivisibilityContract, `PionProjection.Contact.residueDivisibility),
    (`CompanionVerification.PionProjection.Contact.scaling, `PionProjection.Contact.ScalingContract, `PionProjection.Contact.scaling),
    (`CompanionVerification.PionProjection.Contact.linearForm, `PionProjection.Contact.LinearFormContract, `PionProjection.Contact.linearForm),
    (`CompanionVerification.PionProjection.Contact.copySoft, `PionProjection.Contact.CopySoftContract, `PionProjection.Contact.copySoft),
    (`CompanionVerification.PionProjection.Contact.softPathExists, `PionProjection.Contact.SoftPathExistsContract, `PionProjection.Contact.softPathExists),
    (`CompanionVerification.PionProjection.Contact.softFace, `PionProjection.Contact.SoftFaceContract, `PionProjection.Contact.softFace),
    (`CompanionVerification.PionProjection.Contact.assembly, `PionProjection.Contact.AssemblyContract, `PionProjection.Contact.assembly),
    (`CompanionVerification.PionProjection.FourDim.genericLocusContract, `PionProjection.FourDim.GenericLocusContract, `PionProjection.FourDim.genericLocusContract),
    (`CompanionVerification.PionProjection.FourDim.genericNotInShellContract, `PionProjection.FourDim.GenericNotInShellContract, `PionProjection.FourDim.genericNotInShellContract),
    (`CompanionVerification.PionProjection.FourDim.fourDimLiftContract, `PionProjection.FourDim.FourDimLiftContract, `PionProjection.FourDim.fourDimLiftContract),
    (`CompanionVerification.PionProjection.FourDim.shiftRouteContract, `PionProjection.FourDim.ShiftRouteContract, `PionProjection.FourDim.shiftRouteContract),
    (`CompanionVerification.PionProjection.Conversion.conversionIdentity, `PionProjection.Conversion.ConversionIdentityContract, `PionProjection.Conversion.conversionIdentity)]
  for (name, contract, witness) in entries do
    let some (.thmInfo proof) := (← getEnv).find? witness
      | throwError "Expected theorem {witness}"
    let some (.defnInfo spec) := (← getEnv).find? contract
      | throwError "Expected frozen proposition {contract}"
    unless spec.levelParams.length == proof.levelParams.length do
      throwError "Universe arity differs at {contract}"
    let levels := proof.levelParams.map Level.param
    unless proof.type == mkConst contract levels do
      throwError "The declared type of {witness} differs from {contract}"
    let namedLevels := spec.levelParams.map Level.param
    let actualType := proof.type.instantiateLevelParams proof.levelParams namedLevels
    addDecl (.thmDecl {
      name := name
      levelParams := spec.levelParams
      type := actualType
      value := mkConst witness namedLevels })
