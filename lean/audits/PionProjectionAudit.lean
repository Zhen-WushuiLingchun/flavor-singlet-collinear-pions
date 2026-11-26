import YMEYM.PionProjectionEndpoint
import YMEYM.PionProjectionRegular

set_option pp.universes true

#print PionProjection.RegularContract
#print PionProjection.EndpointContract
#print PionProjection.GenericChannelsContract

#check @PionProjection.regularContract
#check @PionProjection.endpointContract
#check @PionProjection.genericChannelsContract

#print axioms PionProjection.regularContract
#print axioms PionProjection.endpointContract
#print axioms PionProjection.genericChannelsContract

open Lean Elab Command in
run_cmd do
  let roots := [(``PionProjection.regularContract, ``PionProjection.RegularContract),
    (``PionProjection.endpointContract, ``PionProjection.EndpointContract),
    (``PionProjection.genericChannelsContract, ``PionProjection.GenericChannelsContract)]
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
