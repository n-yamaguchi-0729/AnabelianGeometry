/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

import Lean
import Lean.Replay
import Lean.Util.FoldConsts

open Lean

/-- Inventory is separate from the kernel-replay result: replay accepts axioms. -/
private def reportInventory (env : Environment) (roots : Array String) : IO Unit := do
  let constants := env.constants.map₁
  let mut unsafeCount := 0
  let mut partialCount := 0
  let mut axiomNames : Array String := #[]
  let mut directSorryUsers : Array String := #[]
  for (name, info) in constants do
    if info.isUnsafe then
      unsafeCount := unsafeCount + 1
    if info.isPartial then
      partialCount := partialCount + 1
    if let .axiomInfo _ := info then
      axiomNames := axiomNames.push name.toString
    if info.getUsedConstantsAsSet.contains "sorryAx".toName then
      directSorryUsers := directSorryUsers.push name.toString
  IO.println <| Json.compress <| Json.mkObj [
    ("phase", toJson "inventory"),
    ("roots", toJson roots),
    ("loaded_modules", toJson (env.header.moduleNames.map Name.toString)),
    ("constant_count", toJson constants.size),
    ("unsafe_skipped_count", toJson unsafeCount),
    ("partial_skipped_count", toJson partialCount),
    ("axiom_names", toJson axiomNames),
    ("direct_sorry_users", toJson directSorryUsers),
    ("axiom_policy_enforced", toJson false)
  ]
  (← IO.getStdout).flush

private def importsFor (args : Array String) : IO (Array Import) := do
  if args.isEmpty then
    throw <| IO.userError "Supply one or more exact library root module names."
  args.mapM fun arg => do
    let moduleName := arg.toName
    if moduleName.isAnonymous then
      throw <| IO.userError s!"Invalid module name: {arg}"
    pure ({ module := moduleName } : Import)

private def reportArtifacts (env : Environment) (label : String) : IO Unit := do
  let files ← env.header.moduleNames.mapM fun name => do
    let base ← findOLean name
    let paths ← [base, OLeanLevel.server.adjustFileName base,
      OLeanLevel.private.adjustFileName base, base.withExtension "ir.sig",
      base.withExtension "ir"].filterM fun p => p.pathExists
    if paths.isEmpty || paths.head! != base then
      throw <| IO.userError s!"Missing base object file for {name}"
    pure <| Json.mkObj [
      ("module", toJson name.toString),
      ("files", toJson (paths.map System.FilePath.toString))]
  IO.println <| Json.compress <| Json.mkObj [
    ("phase", toJson "artifacts"), ("label", toJson label), ("modules", toJson files)]
  (← IO.getStdout).flush

/-- Verify actual proof-body identity for every declaration the unchanged
kernel replay would process in the original whole environment. -/
private unsafe def auditCoverage (plan : System.FilePath) : IO Unit := do
  let raw ← IO.FS.readFile plan
  let rows ← IO.ofExcept <| (Json.parse raw).bind fun j =>
    (fromJson? j : Except String (Array (String × Array String)))
  if rows.isEmpty then
    throw <| IO.userError "Missing replay shards"
  let mut labels : Std.HashSet String := {}
  for (label, _) in rows do
    if labels.contains label then
      throw <| IO.userError s!"Duplicate shard {label}"
    labels := labels.insert label
  let fullImports ← importsFor #["Nyll"]
  withImportModules fullImports {} (trustLevel := 0) fun full => do
    let mut covered : Std.HashSet Name := {}
    for (label, roots) in rows do
      let inputs ← importsFor roots
      let names ← withImportModules inputs {} (trustLevel := 0) fun shard => do
        reportArtifacts shard label
        let mut names := #[]
        for (name, original) in full.constants.map₁ do
          if !original.isUnsafe && !original.isPartial && !covered.contains name then
            if let some candidate := shard.constants.map₁[name]? then
              if candidate == original then
                names := names.push name
        pure names
      for name in names do
        covered := covered.insert name
    let mut required := 0
    for (name, original) in full.constants.map₁ do
      if !original.isUnsafe && !original.isPartial then
        required := required + 1
        unless covered.contains name do
          throw <| IO.userError s!"No replay shard has the exact full-environment declaration {name}"
    IO.println <| Json.compress <| Json.mkObj [
      ("phase", toJson "exactCoverage"), ("required", toJson required),
      ("matched", toJson covered.size), ("result", toJson "PASS")]

/--
Read existing oleans once at private level, then use the unchanged official
Lean 4.37.0 kernel replay in a fresh trust-level-zero environment.
No imported initializers or environment extensions are executed.
-/
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | ["--audit-coverage", path] =>
    auditCoverage ⟨path⟩
    return 0
  | "--attest" :: label :: roots =>
    let inputs ← importsFor roots.toArray
    withImportModules inputs {} (trustLevel := 0) fun env => reportArtifacts env label
    return 0
  | roots =>
    let (label, roots) := match roots with
      | "--replay-attested" :: label :: roots => (some label, roots)
      | roots => (none, roots)
    let imports ← importsFor roots.toArray
    withImportModules imports {} (trustLevel := 0) fun env => do
      reportInventory env roots.toArray
      if let some label := label then
        reportArtifacts env label
      IO.println "REPLAY_START official_Lean_4_37_0_Environment_replay trustLevel=0"
      (← IO.getStdout).flush
      let replayEnv ← mkEmptyEnvironment (trustLevel := 0)
      -- Certify the entire private dependency closure before projecting the
      -- exported interface. Recheck all five original bodies in that interface.
      -- Then use only the exact verified constants as the seed for the rest.
      let focus := "Nyll.ClassFieldTheory.LubinTate.FiniteLevel.ParameterCongruence".toName
      let divisor := "Nyll.ClassFieldTheory.LubinTate.FiniteLevel.DivisionPolynomial".toName
      let active := env.header.moduleNames.contains focus
      let seed ← if active then importModules #[{module := focus}] {} (trustLevel := 0)
                 else pure replayEnv
      let seedNames := seed.header.moduleNames
      let names := seedNames ++ env.header.moduleNames
      let mut groups : Array (Array Name) := Array.replicate names.size #[]
      for (n, _) in env.constants.map₁ do
        let some origin := env.getModuleIdxFor? n
          | throw <| IO.userError s!"No origin for imported declaration {n}"
        let slot := match seed.getModuleIdxFor? n with
          | some idx => idx.toNat
          | none => seedNames.size + origin.toNat
        unless slot < names.size do throw <| IO.userError s!"Invalid origin for {n}"
        groups := groups.modify slot (fun xs => xs.push n)
      -- Lean resolves repeated equational theorems in import order. Check
      -- both proofs in separate environments without their names preloaded.
      let mut variants : Std.HashMap Name ConstantInfo := {}
      if active then
        unless seedNames.back? == some focus do throw <| IO.userError "Unexpected module order"
        for (n, sub) in seed.constants.map₁ do
          let some info := env.constants.map₁[n]?
            | throw <| IO.userError s!"Unexpected seedNames constant {n}"
          if info == sub && info.value? true == sub.value? true then continue
          let .thmInfo x := info
            | throw <| IO.userError s!"Changed root declaration kind {n}"
          let .thmInfo y := sub
            | throw <| IO.userError s!"Changed dependency declaration kind {n}"
          unless x.name == n && y.name == n && x.type == y.type &&
              x.levelParams == y.levelParams && x.all == y.all &&
              !info.isUnsafe && !sub.isUnsafe && !info.isPartial && !sub.isPartial &&
              (seed.getModuleIdxFor? n).map (·.toNat) != some (seedNames.size - 1) do
            throw <| IO.userError s!"Mismatched theorem signature or focus proof {n}"
          variants := variants.insert n sub
      if !variants.isEmpty then
        -- Verify every divergent original body with its own dependency
        -- closure before checking the other body in the focus import.
        let mut stack := #["String.ofList".toName, "Char.ofNat".toName, "Eq".toName]
        for (n, _) in variants do stack := stack.push n
        let mut inputs : Std.HashMap Name ConstantInfo := {}
        while !stack.isEmpty do
          let n := stack.back!
          stack := stack.pop
          if inputs.contains n then continue
          let some info := env.constants.map₁[n]?
            | throw <| IO.userError s!"Missing root dependency {n}"
          unless info.name == n do throw <| IO.userError s!"Wrong dependency key {n}"
          inputs := inputs.insert n info
          if !info.isUnsafe && !info.isPartial then
            for dep in info.getUsedConstantsAsSet do
              if !inputs.contains dep then stack := stack.push dep
            if let .inductInfo val := info then
              for dep in val.all do stack := stack.push dep
        IO.println s!"REPLAY_VARIANTS BEGIN count={variants.size} closure={inputs.size}"
        (← IO.getStdout).flush
        let initial ← mkEmptyEnvironment (trustLevel := 0)
        for (n, _) in variants do
          unless (initial.toKernelEnv.find? n).isNone do
            throw <| IO.userError s!"Preloaded root theorem {n}"
        let rootChecked ← Lean.Kernel.Environment.replay inputs initial.toKernelEnv
        for (n, _) in variants do
          let some original := inputs[n]? | throw <| IO.userError s!"Missing original {n}"
          let some (.thmInfo actual) := rootChecked.find? n
            | throw <| IO.userError s!"Missing replayed root theorem {n}"
          unless original == ConstantInfo.thmInfo actual && original.value? true == some actual.value do
            throw <| IO.userError s!"Changed root proof {n}"
          IO.println s!"REPLAY_VARIANTS ROOT {n}"
        (← IO.getStdout).flush
      let mut alternateCount := 0
      let mut didProject := false
      let mut checked := replayEnv.toKernelEnv
      let mut count := 0
      let mut seen : Std.HashSet Name := {}
      let mut todo := #["String.ofList".toName, "Char.ofNat".toName, "Eq".toName]
      let mut pending : Std.HashMap Name ConstantInfo := {}
      let mut start := 0
      for i in [:names.size] do
        todo := todo ++ groups[i]!
        while !todo.isEmpty do
          let n := todo.back!
          todo := todo.pop
          if seen.contains n then continue
          let some original := env.constants.map₁[n]? | continue
          -- The root variant already passed in isolation above.
          let info := variants[n]?.getD original
          if n != info.name then
            throw <| IO.userError s!"Inconsistent entry {n}"
          seen := seen.insert n
          pending := pending.insert n info
          if !info.isUnsafe && !info.isPartial then
            for dep in info.getUsedConstantsAsSet do
              if !seen.contains dep then todo := todo.push dep
            if let .inductInfo val := info then
              for dep in val.all do todo := todo.push dep
        if i + 1 == names.size || pending.size >= 12000 ||
            (names[i]!.getRoot == "Nyll".toName && !pending.isEmpty) then
          if !pending.isEmpty then
            IO.println s!"REPLAY_BATCH {start}-{i} last={names[i]!} checked={count}/{env.constants.map₁.size} next={pending.size}"
            (← IO.getStdout).flush
            if active && i + 1 == seedNames.size then
              unless count + pending.size == seed.constants.map₁.size do
                throw <| IO.userError "Incomplete private dependency seedNames"
              for (n, info) in seed.constants.map₁ do
                unless seen.contains n do throw <| IO.userError s!"Unchecked seedNames constant {n}"
                unless info.isUnsafe || info.isPartial || pending.contains n || (checked.find? n).isSome do
                  throw <| IO.userError s!"No kernel evidence for {n}"
              let api ← importModules #[{module := divisor}] {} (trustLevel := 0) (level := .exported)
              let mut required := #["String.ofList".toName, "Char.ofNat".toName, "Eq".toName]
              for (_, info) in pending do
                for dep in info.getUsedConstantsAsSet do required := required.push dep
              let mut audited : Std.HashSet Name := {}
              while !required.isEmpty do
                let n := required.back!
                required := required.pop
                if audited.contains n || pending.contains n then continue
                audited := audited.insert n
                let some shown := api.constants.map₁[n]?
                  | throw <| IO.userError s!"Missing interface constant {n}"
                let some actual := seed.constants.map₁[n]?
                  | throw <| IO.userError s!"Unverified interface constant {n}"
                unless shown.name == actual.name && shown.type == actual.type &&
                    shown.levelParams == actual.levelParams && !pending.contains n do
                  throw <| IO.userError s!"Interface signature changed for {n}"
                unless (checked.find? n).isSome && !actual.isUnsafe && !actual.isPartial &&
                    !shown.isUnsafe && !shown.isPartial do
                  throw <| IO.userError s!"Unverified public dependency {n}"
                unless (shown == actual && shown.value? true == actual.value? true) ||
                    (shown matches .axiomInfo _) do
                  throw <| IO.userError s!"Interface body changed for {n}"
                for dep in shown.getUsedConstantsAsSet do
                  if !audited.contains dep then required := required.push dep
              let mut localEnv := api.toKernelEnv
              let order := #[
                "LubinTate.standardLubinTatePolynomial_map_eq_of_parameter_eq",
                "LubinTate.standardLubinTatePolynomialIterate_map_eq_of_parameter_eq",
                "LubinTate.standardLubinTatePrimitivePolynomial_map_eq_of_parameter_eq",
                "LubinTate.standardLubinTatePrimitivePolynomial_eval₂_eq_of_parameter_eq",
                "LubinTate.standardLubinTatePrimitivePolynomial_eval₂_sub_mem_of_parameter_sub_mem"]
              unless pending.size == order.size do
                throw <| IO.userError "Unexpected ParameterCongruence batch"
              for label in order do
                let n := label.toName
                let some info := pending[n]?
                  | throw <| IO.userError s!"Missing focus theorem {n}"
                unless info.isTheorem && !info.isUnsafe && !info.isPartial && (localEnv.find? n).isNone do
                  throw <| IO.userError s!"Unexpected focus entry {n}"
                for dep in info.getUsedConstantsAsSet do
                  if pending.contains dep && (localEnv.find? dep).isNone then
                    throw <| IO.userError s!"Out-of-order dependency {dep} of {n}"
                let single : Std.HashMap Name ConstantInfo := ({} : Std.HashMap Name ConstantInfo).insert n info
                IO.println s!"REPLAY_FOCUS BEGIN {n}"
                (← IO.getStdout).flush
                localEnv ← Lean.Kernel.Environment.replay single localEnv
                if (localEnv.find? n).isNone then
                  throw <| IO.userError s!"Missing replayed focus theorem {n}"
                IO.println s!"REPLAY_FOCUS END {n}"
                (← IO.getStdout).flush
              for (n, original) in pending do
                let some (.thmInfo t) := localEnv.find? n
                  | throw <| IO.userError s!"Missing checked theorem {n}"
                unless original == ConstantInfo.thmInfo t && original.value? true == some t.value do
                  throw <| IO.userError s!"Replayed proof changed for {n}"
              checked := seed.toKernelEnv
              didProject := true
              IO.println s!"REPLAY_SCOPED certified={seed.constants.map₁.size} focus={pending.size}"
              (← IO.getStdout).flush
            else
              for (n, _) in pending do
                if variants.contains n && (checked.find? n).isSome then
                  throw <| IO.userError s!"Preloaded dependency theorem {n}"
              checked ← Lean.Kernel.Environment.replay pending checked
            for (n, info) in pending do
              if !info.isUnsafe && !info.isPartial && (checked.find? n).isNone then
                throw <| IO.userError s!"Missing replayed declaration {n}"
              if let some expected := variants[n]? then
                let some (.thmInfo actual) := checked.find? n
                  | throw <| IO.userError s!"Missing replayed dependency theorem {n}"
                unless !didProject && expected == ConstantInfo.thmInfo actual &&
                    expected.value? true == some actual.value do
                  throw <| IO.userError s!"Changed dependency proof {n}"
                alternateCount := alternateCount + 1
                IO.println s!"REPLAY_VARIANTS DEPENDENCY {n}"
            count := count + pending.size
            pending := {}
          start := i + 1
      unless didProject == active && pending.isEmpty && seen.size == count && count == env.constants.map₁.size && count > 0 do
        throw <| IO.userError s!"Incomplete kernel replay {count}/{env.constants.map₁.size}"
      unless alternateCount == variants.size do
        throw <| IO.userError "Incomplete duplicate proof coverage"
      IO.println s!"REPLAY_VARIANTS END count={alternateCount}"
      IO.println s!"REPLAY_COMPLETE {count}/{env.constants.map₁.size}"
      IO.println <| Json.compress <| Json.mkObj [
        ("phase", toJson "replay"),
        ("result", toJson "PASS"),
        ("kernel", toJson "official Lean 4.37.0"),
        ("axiom_policy_enforced", toJson false)
      ]
      return 0
