import Lean

open Lean

partial def collectAxiomsDFS (env : Environment) (visited : NameSet) (axioms : NameSet)
    (n : Name) : NameSet × NameSet :=
  if visited.contains n then (visited, axioms)
  else
    let visited := visited.insert n
    match env.find? n with
    | some (.axiomInfo _) => (visited, axioms.insert n)
    | some (.thmInfo t) =>
      let deps := t.type.getUsedConstants ++ t.value.getUsedConstants
      deps.foldl (fun (v, a) d => collectAxiomsDFS env v a d) (visited, axioms)
    | some (.defnInfo d) =>
      let deps := d.type.getUsedConstants ++ d.value.getUsedConstants
      deps.foldl (fun (v, a) d => collectAxiomsDFS env v a d) (visited, axioms)
    | some (.opaqueInfo o) =>
      let deps := o.type.getUsedConstants ++ o.value.getUsedConstants
      deps.foldl (fun (v, a) d => collectAxiomsDFS env v a d) (visited, axioms)
    | _ => (visited, axioms)

def auditPrefix (env : Environment) (pfx : String) :
    Nat × Nat × Nat × Nat × Nat × Nat × Array String := Id.run do
  let mut total := 0
  let mut cNone := 0
  let mut cProp := 0
  let mut cQuot := 0
  let mut cBoth := 0
  let mut cBad := 0
  let mut badList : Array String := #[]
  for (name, info) in env.constants.toList do
    match name, info with
    | .str _ s, .thmInfo _ =>
      if s.startsWith pfx then
        total := total + 1
        let (_, axSet) := collectAxiomsDFS env {} {} name
        let axs := axSet.toList
        let hasProp := axs.contains `propext
        let hasQuot := axs.contains `Quot.sound
        let bad := axs.filter (fun a => a != `propext && a != `Quot.sound)
        if !bad.isEmpty then
          cBad := cBad + 1
          badList := badList.push s!"{name}:{bad}"
        else if hasProp && hasQuot then cBoth := cBoth + 1
        else if hasProp then cProp := cProp + 1
        else if hasQuot then cQuot := cQuot + 1
        else cNone := cNone + 1
    | _, _ => pure ()
  return (total, cNone, cProp, cQuot, cBoth, cBad, badList)

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `PillarX }, { module := `PillarXExt }] {}
  let (ct, cn, cp, cq, cb, cx, cbad) := auditPrefix env "pillar_x_t"
  let (et, en, ep, eq, eb, ex, ebad) := auditPrefix env "pillar_x_ext_g"
  let status :=
    if cx == 0 && ex == 0 && ct == 128 && et == 48 then "KERNEL_ONLY" else "CHECK_FAILED"
  let body :=
    s!"\{\"core\":\{\"theorems\":{ct},\"none\":{cn},\"propext\":{cp},\"quot_sound\":{cq},\"propext_quot\":{cb},\"bad_axioms\":{cx}}," ++
    s!"\"ext\":\{\"theorems\":{et},\"none\":{en},\"propext\":{ep},\"quot_sound\":{eq},\"propext_quot\":{eb},\"bad_axioms\":{ex}}," ++
    s!"\"status\":\"{status}\"}\n"
  IO.FS.createDirAll "generated"
  IO.FS.writeFile "generated/lean-audit.json" body
  IO.println body
  if !cbad.isEmpty then IO.println s!"BAD_CORE: {cbad}"
  if !ebad.isEmpty then IO.println s!"BAD_EXT: {ebad}"
