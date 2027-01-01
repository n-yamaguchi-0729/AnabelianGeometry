/- Independent Lean 4.37 replay of an import closure or its strict extension.
   The supervisor authenticates the prior run and checks the ordered artifacts
   before and after both processes. No serialized executable state is loaded. -/
import Lean
import Lean.Replay
import Lean.Util.FoldConsts

open Lean

private def rootsOf (xs : Array String) : IO (Array Import) := do
  unless !xs.isEmpty && xs.all (fun s => !s.toName.isAnonymous) do
    throw <| IO.userError "missing import"
  return xs.map fun s => {module := s.toName}

private def inventory (env : Environment) (roots : Array String) : IO Unit := do
  let mut uns := 0
  let mut part := 0
  let mut axioms := #[]
  let mut sorryUsers := #[]
  for (name, info) in env.constants.map₁ do
    if info.isUnsafe then uns := uns + 1
    if info.isPartial then part := part + 1
    if info matches .axiomInfo _ then axioms := axioms.push name.toString
    if info.getUsedConstantsAsSet.contains `sorryAx then sorryUsers := sorryUsers.push name.toString
  IO.println <| Json.compress <| Json.mkObj [
    ("phase", toJson "inventory"), ("roots", toJson roots),
    ("loaded_modules", toJson (env.header.moduleNames.map Name.toString)),
    ("constant_count", toJson env.constants.map₁.size), ("unsafe_skipped_count", toJson uns),
    ("partial_skipped_count", toJson part), ("axiom_names", toJson axioms),
    ("direct_sorry_users", toJson sorryUsers), ("axiom_policy_enforced", toJson false)]
  (← IO.getStdout).flush

private def sameEntry (x y : ConstantInfo) : Bool :=
  x == y && x.name == y.name && x.levelParams == y.levelParams &&
    x.type.equal y.type && x.isUnsafe == y.isUnsafe && x.isPartial == y.isPartial &&
    match x.value? true, y.value? true with
    | none, none => true
    | some a, some b => a.equal b
    | _, _ => false

-- Lean's normal replay skips an existing theorem with the same signature.
-- Submit divergent bodies in a separate, initially empty kernel instead.
private def verifyVariants (env : Environment) (variants : Array Name) : IO Unit := do
  if variants.isEmpty then return
  let mut stack := variants ++ #[`String.ofList, `Char.ofNat, `Eq]
  let mut inputs : Std.HashMap Name ConstantInfo := {}
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if inputs.contains n then continue
    let some ci := env.constants.map₁[n]? | throw <| IO.userError s!"missing variant dependency {n}"
    unless ci.name == n do throw <| IO.userError s!"incorrect variant key {n}"
    inputs := inputs.insert n ci
    unless ci.isUnsafe || ci.isPartial do
      for dep in ci.getUsedConstantsAsSet do
        if !inputs.contains dep then stack := stack.push dep
      if let .inductInfo v := ci then stack := stack ++ v.all.toArray
  let empty := (← mkEmptyEnvironment 0).toKernelEnv
  let checked ← Kernel.Environment.replay inputs empty
  for n in variants do
    let some actual := checked.find? n | throw <| IO.userError s!"unchecked variant {n}"
    let some expected := inputs[n]? | throw <| IO.userError s!"invalid variant {n}"
    unless (empty.find? n).isNone && sameEntry actual expected do
      throw <| IO.userError s!"unchecked proof body {n}"
    IO.println s!"REPLAY_VARIANT {n}"

private def compatibleTheorem (n : Name) (a b : TheoremVal) : Bool :=
  a.name == n && b.name == n && a.levelParams == b.levelParams && a.all == b.all &&
    a.type.eqv b.type

private def checkedClosure (e : Environment) (seed : Option Environment)
    (base : Kernel.Environment) : IO Unit := do
  let names := e.header.moduleNames
  let mut bins : Array (Array Name) := Array.replicate names.size #[]
  let mut reused := 0
  let mut variants := #[]
  let mut seen : Std.HashSet Name := {}
  if let some s := seed then
    let imported := names.foldl (fun (m : Std.HashSet Name) n => m.insert n) {}
    unless s.header.moduleNames.all imported.contains do
      throw <| IO.userError "base contains unrelated modules"
    for (n, x) in s.constants.map₁ do
      let some y := e.constants.map₁[n]? | throw <| IO.userError s!"missing base constant {n}"
      unless sameEntry x y do
        let .thmInfo a := x | throw <| IO.userError s!"changed definition {n}"
        let .thmInfo b := y | throw <| IO.userError s!"changed declaration kind {n}"
        -- Match Lean.Replay's theorem interface (Expr.eqv). A binder change
        -- never counts as reuse. Check the target body, with its exact type
        -- and dependencies, in a fresh kernel via verifyVariants below.
        unless compatibleTheorem n a b &&
            !x.isUnsafe && !x.isPartial && !y.isUnsafe && !y.isPartial do
          throw <| IO.userError s!"changed theorem signature {n}"
        if !a.type.equal b.type then
          IO.println s!"REPLAY_ALPHA {n}"
        variants := variants.push n
      unless x.isUnsafe || x.isPartial do
        let some z := base.find? n | throw <| IO.userError s!"missing certified entry {n}"
        unless sameEntry x z do throw <| IO.userError s!"different kernel entry {n}"
        reused := reused + 1
      seen := seen.insert n
  verifyVariants e variants
  let previous := seen.size
  for (n, info) in e.constants.map₁ do
    if seen.contains n then continue
    unless n == info.name do throw <| IO.userError s!"key mismatch {n}"
    if (base.find? n).isSome then throw <| IO.userError s!"unexpected preloaded {n}"
    let some origin := e.getModuleIdxFor? n | throw <| IO.userError s!"no origin {n}"
    unless origin.toNat < names.size do throw <| IO.userError s!"bad origin {n}"
    bins := bins.modify origin.toNat (fun b => b.push n)
  IO.println s!"REPLAY_BASE matched={previous} safe={reused} total={e.constants.map₁.size}"
  let mut k := base
  let mut todo := #[`String.ofList, `Char.ofNat, `Eq]
  let mut pending : Std.HashMap Name ConstantInfo := {}
  let mut submitted := 0
  let mut done := previous
  let mut start := 0
  for i in [:names.size] do
    todo := todo ++ bins[i]!
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      let some info := e.constants.map₁[n]? | throw <| IO.userError s!"missing dependency {n}"
      seen := seen.insert n
      pending := pending.insert n info
      if !info.isUnsafe && !info.isPartial then
        for dep in info.getUsedConstantsAsSet do
          if seen.contains dep then
            if seed.isSome then
              let some a := e.constants.map₁[dep]? | throw <| IO.userError s!"missing {dep}"
              if a.isUnsafe || a.isPartial then throw <| IO.userError s!"unchecked dependency {dep}"
          else todo := todo.push dep
        if let .inductInfo v := info then
          for dep in v.all do todo := todo.push dep
    if i + 1 == names.size || pending.size >= 4000 ||
        (names[i]!.getRoot == `Nyll && !pending.isEmpty) then
      if !pending.isEmpty then
        IO.println s!"REPLAY_BATCH {start}-{i} last={names[i]!} checked={done}/{e.constants.map₁.size} next={pending.size}"
        (← IO.getStdout).flush
        k ← Kernel.Environment.replay pending k
        for (n, info) in pending do
          unless info.isUnsafe || info.isPartial do
            let some actual := k.find? n | throw <| IO.userError s!"kernel omitted {n}"
            if info.isTheorem && !sameEntry info actual then
              throw <| IO.userError s!"kernel did not check the original proof {n}"
            submitted := submitted + 1
        done := done + pending.size
        pending := {}
      start := i + 1
  unless seen.size == done && done == e.constants.map₁.size && pending.isEmpty &&
      done > 0 && submitted + reused > 0 do throw <| IO.userError "incomplete kernel replay"
  IO.println s!"REPLAY_COMPLETE {done}/{done}"
  IO.println <| Json.compress <| Json.mkObj [
    ("phase", toJson "replay"), ("kernel", toJson "official Lean 4.37.0"),
    ("result", toJson "PASS"), ("axiom_policy_enforced", toJson false),
    ("reused", toJson (previous - variants.size)), ("reusedSafe", toJson (reused - variants.size)),
    ("variants", toJson variants.size), ("checkedSafe", toJson (submitted + variants.size)),
    ("total", toJson done)]

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let file :: roots := args | throw <| IO.userError "missing replay parameters"
  let inputs ← rootsOf roots.toArray
  withImportModules inputs {} (trustLevel := 0) fun env => do
    inventory env roots.toArray
    IO.println "REPLAY_START official_Lean_4_37_0_Environment_replay trustLevel=0"
    if file == "--fresh" then
      checkedClosure env none (← mkEmptyEnvironment 0).toKernelEnv
    else
      let seed ← IO.ofExcept <| (Json.parse (← IO.FS.readFile file)).bind
        (fun j => (fromJson? j : Except String (Array String)))
      withImportModules (← rootsOf seed) {} (trustLevel := 0) fun sub => do
        checkedClosure env (some sub) sub.toKernelEnv
