import EraseProof.MachineEnv.EnvBuildD

/-!
# The time of each declaration in the typed environment

`envTimes fs ms say P ts` builds the typed environment of `P` by the steps of `buildEnvD fs`, and then checks each declaration of `ts` by itself against it. `say` gets a line for each
step that takes `ms` milliseconds or is refused. All its types are types of Lean itself, so `native_code` (`Hydropus/NativeCopy.lean`) can copy it as machine code
(`Hydropus/EnvNative.lean`). The times are those of the thread on the processor, which other processes on the machine disturb less than the time of the clock.

This is a tool for measurements: no theorem mentions it.
-/

open Lean Erasure EraseProof
open EraseProof.ProgModel EraseProof.ProgModel.Gen

namespace EraseProof.MachineEnv.Lazy

/-- The time of this thread on the processor in ms, or that of the clock where the system does not give it. -/
def threadMs : IO Nat := do
  try
    let s ← IO.FS.readFile "/proc/thread-self/schedstat"
    return ((s.splitOn " ").headD "0").toNat! / 1000000
  catch _ => IO.monoMsNow

section
variable (run : {α : Type} → Name → (Nat → Except String α) → IO (Except String α))

/-- `buildEnvK`, where `run` chooses the fuel of each step. -/
def buildEnvT : (fuel : Nat) → (P : List ConstantInfo) → IO (Except String (GEnvK P))
  | _, [] => return .ok ⟨⟨_, _, _, .nil, .nil⟩, .new opsPar .nil⟩
  | 0, _ :: _ => return .error "fuel"
  | fuel + 1, .recInfo rv :: rest => do
    match hs : splitCtors rest with
    | ⟨(cvs, .inductInfo iv :: P'), hr⟩ =>
      match ← buildEnvT fuel P' with
      | .ok g =>
        if hN : iv.name = ``Nat ∧ cvs.length = 2 then
          match ← run iv.name (fun f => withOps g (stepNat (SlowW.wOff + f) g.1 ⟨iv, cvs, rv⟩ hN.2) ext_stepBlockW) with
          | .ok g' =>
            have heq : IndBlock.decls (ι := natSig) (fun _ => iv)
                (fun _ c => ctorAt ⟨iv, cvs, rv⟩ c.val) (fun _ => rv) ++ P' = .recInfo rv :: rest := by
              rw [natDecls_eq ⟨iv, cvs, rv⟩ hN.2, hr]; simp
            return .ok (g'.cast heq)
          | .error e => return .error e
        else
        match ← run iv.name (fun f => withOps g (stepBlock (SlowW.wOff + f) g.1 ⟨iv, cvs, rv⟩) ext_stepBlockW) with
        | .ok g' =>
          have heq : IndBlock.decls (IsOf ⟨iv, cvs, rv⟩) (CsOf ⟨iv, cvs, rv⟩) (RsOf ⟨iv, cvs, rv⟩) ++ P' =
              .recInfo rv :: rest := by rw [decls_eq, hr]; simp
          return .ok (g'.cast heq)
        | .error e => return .error e
      | .error e => return .error e
    | _ =>
      match splitBlock (.recInfo rv :: rest) with
      | some ⟨(ds, P'), hr⟩ =>
        match ← buildEnvT fuel P' with
        | .ok g =>
          match ← run rv.name (fun f => withOps g (stepBlockM (SlowW.wOff + f) g.1 ds) ext_stepBlockM) with
          | .ok g' => return .ok (g'.cast hr)
          | .error e => return .error e
        | .error e => return .error e
      | none => return .error s!"recursor {rv.name}: not at the head of a block of inductive types"
  | fuel + 1, .quotInfo qi :: .quotInfo ql :: .quotInfo qm :: .quotInfo qt :: P' => do
    match ← buildEnvT fuel P' with
    | .ok g => run ``Quot (fun f => withOps g (stepQuot (SlowW.wOff + f) g.1 qi ql qm qt) ext_stepQuot)
    | .error e => return .error e
  | fuel + 1, ci :: P' => do
    match ← buildEnvT fuel P' with
    | .ok g => run ci.name fun f => withOps g (stepDeclK g.1 g.2 ci f) ext_stepDecl
    | .error e => return .error e

end

/-- The fuels in turn, with a line for a step that takes `ms` milliseconds, and for a refusal. -/
def timedStep (ms : Nat) (say : String → IO Unit) {α : Type} (n : Name) (f : Nat → Except String α) : List Nat → IO (Except String α)
  | [] => return .error "no fuel"
  | k :: ks => do
    let t ← threadMs
    let r ← IO.lazyPure fun _ => f k
    let d := (← threadMs) - t
    match r with
    | .ok a =>
      if d ≥ ms then say s!"  {n}: ok at {k} | {d} ms"
      return .ok a
    | .error m =>
      say s!"  {n}: REFUSED at {k}: {m.take 200} | {d} ms"
      if ks.isEmpty then return .error m else timedStep ms say n f ks

/-- **The time of each declaration**: of `P` in the order of the program, then of each of `ts` by itself after `P`. -/
def envTimes (fs : List Nat) (ms : Nat) (say : String → IO Unit) (P ts : List ConstantInfo) : IO Unit := do
  let t ← threadMs
  match ← buildEnvT (fun n f => timedStep ms say n f fs) P.length P with
  | .error m => say s!"environment: REFUSED {m.take 200}, {(← threadMs) - t} ms"
  | .ok g =>
    say s!"environment: {P.length} declarations, {(← threadMs) - t} ms"
    for ci in ts do
      let t ← threadMs
      let r ← timedStep 1000000000 say ci.name (stepDeclK g.1 g.2 ci) fs
      say s!"{ci.name}: {if r.isOk then "ok" else "REFUSED"}, {(← threadMs) - t} ms"

end EraseProof.MachineEnv.Lazy
