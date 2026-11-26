import FlavorSingletCollinearPions

open Lean Elab Command in
run_cmd do
  let roots := [(``PionProjection.HiddenZeros.bulkZero, ``PionProjection.HiddenZeros.BulkZeroContract),
    (``PionProjection.HiddenZeros.bulk_quartic, ``PionProjection.HiddenZeros.BulkQuarticContract),
    (``PionProjection.HiddenZeros.charge_map, ``PionProjection.HiddenZeros.ChargeMapContract),
    (``PionProjection.HiddenZeros.contact_product, ``PionProjection.HiddenZeros.ContactProductContract),
    (``PionProjection.HiddenZeros.contact_uniqueness, ``PionProjection.HiddenZeros.ContactUniquenessContract),
    (``PionProjection.HiddenZeros.diskPoints_regularValue, ``PionProjection.HiddenZeros.DiskPointsContract),
    (``PionProjection.HiddenZeros.diskValue, ``PionProjection.HiddenZeros.DiskValueContract),
    (``PionProjection.HiddenZeros.fixtureValues, ``PionProjection.HiddenZeros.FixtureContract),
    (``PionProjection.HiddenZeros.genericDisk_identity, ``PionProjection.HiddenZeros.GenericDiskContract),
    (``PionProjection.HiddenZeros.local_difference, ``PionProjection.HiddenZeros.LocalDifferenceContract),
    (``PionProjection.HiddenZeros.rectangleDegenerationContract, ``PionProjection.HiddenZeros.RectangleDegenerationContract),
    (``PionProjection.HiddenZeros.regularValueUnique, ``PionProjection.HiddenZeros.RegularValueUniqueContract),
    (``PionProjection.HiddenZeros.regular_point, ``PionProjection.HiddenZeros.RegularPointContract),
    (``PionProjection.HiddenZeros.rootedIdentity, ``PionProjection.HiddenZeros.RootedContract),
    (``PionProjection.HiddenZeros.sevenChargeRelease, ``PionProjection.HiddenZeros.SevenChargeReleaseContract),
    (``PionProjection.HiddenZeros.sevenCompact, ``PionProjection.HiddenZeros.SevenCompactContract),
    (``PionProjection.HiddenZeros.sevenHardRelease, ``PionProjection.HiddenZeros.SevenHardReleaseContract),
    (``PionProjection.HiddenZeros.sevenReduced, ``PionProjection.HiddenZeros.SevenReducedContract),
    (``PionProjection.HiddenZeros.sevenSum, ``PionProjection.HiddenZeros.SevenSumContract),
    (``PionProjection.HiddenZeros.skinnyRelease, ``PionProjection.HiddenZeros.SkinnyReleaseContract),
    (``PionProjection.HiddenZeros.skinnyZero, ``PionProjection.HiddenZeros.SkinnyZeroContract),
    (``PionProjection.HiddenZeros.skinny_reach, ``PionProjection.HiddenZeros.SkinnyReachContract),
    (``PionProjection.HiddenZeros.sourceRepresentationContract, ``PionProjection.HiddenZeros.SourceRepresentationContract),
    (``PionProjection.HiddenZeros.transportContract, ``PionProjection.HiddenZeros.TransportContract),
    (``PionProjection.HiddenZeros.twoPionArc, ``PionProjection.HiddenZeros.TwoPionArcContract),
    (``PionProjection.HiddenZeros.twoRoot, ``PionProjection.HiddenZeros.TwoRootContract),
    (``PionProjection.HiddenZeros.twoRootSupport, ``PionProjection.HiddenZeros.TwoRootSupportContract),
    (``PionProjection.HiddenZeros.wideEight, ``PionProjection.HiddenZeros.WideEightContract),
    (``PionProjection.KLTResidue.lower_rank, ``PionProjection.KLTResidue.LowerRankContract),
    (``PionProjection.KLTResidue.residueContract, ``PionProjection.KLTResidue.ResidueContract),
    (``PionProjection.LinearContact.linear_contact, ``PionProjection.LinearContact.LinearContactContract),
    (``PionProjection.PfaffianPhase.pfaffian_phase, ``PionProjection.PfaffianPhase.PfaffianPhaseContract),
    (``PionProjection.SevenVertex.seven_vertex, ``PionProjection.SevenVertex.SevenVertexContract)]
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
