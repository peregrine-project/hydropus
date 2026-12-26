import LcnfProof.Keq.Impl
import LeanToLambdaBox

/-!
# Running `checkImpl` on Lean's `init`-stage code

`#keq_check f` replays the compiler up to the `init` stage on `f` (`Erasure.FromLCNF.initDecl?`) and
runs `checkImpl` on the code of `f` against the kernel term of `f`: the value of `f._unsafe_rec`
(the compiled pre-definition, `getDeclInfo?`) if there is one, else the value of `f`. The
evaluation environment `σ` holds the constants that the term mentions, transitively through the
types and values of definitions (`closure`), with no remapping and no pre-definitions.

On a rejection, `diagImpl`, a copy of the checker that returns the reason, names the construct
where the comparison failed (the innermost failure along the last alternative tried).

`#keq_sweep M` runs the check on every declaration of module `M` for which the code generator
emits code, and prints one line per declaration and a summary of the rejection causes.
-/

open Lean Meta Elab Command Lean.Compiler.LCNF Erasure EraseProof

namespace LcnfProof.Keq.Run

/-- The constants the term mentions, transitively through types and values of definitions. -/
partial def closure (env : Environment) (roots : Array Name) (limit : Nat := 20000) :
    Array ConstantInfo := Id.run do
  let mut seen : NameSet := {}
  let mut out : Array ConstantInfo := #[]
  let mut todo := roots.toList
  while !todo.isEmpty && out.size < limit do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | continue
      out := out.push ci
      let mut used := ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := false) then used := used ++ v.getUsedConstants
      match ci with
      | .inductInfo iv => used := used ++ iv.ctors.toArray ++ iv.all.toArray
      | .ctorInfo cv => used := used.push cv.induct
      | .recInfo rv => used := used ++ rv.all.toArray
      | _ => pure ()
      -- `casesOn` of an inductive: its recursor
      for u in used do
        if !seen.contains u then todo := u :: todo
        if let some (.inductInfo _) := env.find? u then
          let r := mkRecName u
          if !seen.contains r then todo := r :: todo
  return out

/-- Remove metadata nodes (`SrcEval.mdata`: metadata is transparent to evaluation). -/
partial def stripMData (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ b => some (stripMData b)
    | _ => none

/-- A declaration with the metadata of its value removed. -/
def stripDecl : ConstantInfo → ConstantInfo
  | .defnInfo v => .defnInfo { v with value := stripMData v.value }
  | ci => ci

def kernelTermOf (env : Environment) (f : Name) : Option Expr :=
  match env.find? (Compiler.mkUnsafeRecName f) with
  | some (.defnInfo u) => some u.value
  | _ => match env.find? f with
    | some ci => ci.value? (allowOpaque := true)
    | none => none

/-- The parameters of the code whose LCNF type is erased (types and proofs). -/
partial def erasedParams (d : Decl .pure) : List FVarId :=
  let ofPs (ps : Array (Param .pure)) := ps.toList.filterMap fun p =>
    if p.type.isErased || p.type.isSort || p.type.isForall then some p.fvarId else none
  let rec go : Code .pure → List FVarId
    | .let _ k => go k
    | .fun d k _ | .jp d k => ofPs d.params ++ go d.value ++ go k
    | .cases cs => cs.alts.toList.flatMap fun
      | .alt _ ps code _ => ofPs ps ++ go code
      | .default code => go code
      | _ => []
    | _ => []
  match d.value with
  | .code c => ofPs d.params ++ go c
  | _ => ofPs d.params

/-! ## The diagnostic copy of the checker -/

def headDesc (e : Expr) : String :=
  match e.getAppFn with
  | .const c _ => s!"{c}/{e.getAppNumArgs}"
  | .lam .. => "λ"
  | .fvar _ => "fvar"
  | .bvar _ => "bvar"
  | .proj S i _ => s!"proj {S}.{i}"
  | .lit (.natVal n) => s!"lit {n}"
  | .lit (.strVal _) => "str"
  | .sort _ => "sort"
  | .forallE .. => "Π"
  | .letE .. => "let"
  | .mdata .. => "mdata"
  | .mvar _ => "mvar"
  | .app .. => "app"

def denDesc : Den → String
  | .erased => "◾"
  | .var _ => "var"
  | .lit (.nat n) => s!"lit {n}"
  | .lit _ => "lit"
  | .const c ds => s!"const {c}/{ds.length}"
  | .proj S i _ => s!"proj {S}.{i}"
  | .app f ds => s!"app ({denDesc f})/{ds.length}"
  | .clo ps _ _ => s!"clo/{ps.length}"
  | .either d _ => s!"either ({denDesc d})"

mutual
partial def diagImpl (σ : EvalEnv) (X : Aux) (n : Nat) (δ : DEnv) (e : Expr)
    (c : Code .pure) : Except String Unit := do
  if n = 0 then throw "fuel"
  let n := n - 1
  let orStep (r : Except String Unit) : Except String Unit :=
    match r with
    | .ok () => pure ()
    | .error msg => match headStep σ e with
      | some e' => diagImpl σ X n δ e' c
      | none => throw msg
  match c with
  | .let d k => diagImpl σ X n ((d.fvarId, letDen δ d.value) :: δ) e k
  | .fun d k _ => diagImpl σ X n ((d.fvarId, .clo (altVars d.params) d.value δ) :: δ) e k
  | .jp d k => diagImpl σ X n ((d.fvarId, .clo (altVars d.params) d.value δ) :: δ) e k
  | .return x => orStep (diagKConv σ X n (look δ x) e)
  | .jmp j args => orStep (diagKConv σ X n (mkAppD (look δ j) (args.toList.map (argDen δ))) e)
  | .cases cs =>
    let viaPick (msg : String) : Except String Unit :=
      match (pickCands σ e).findSome? fun m => match elimMajor? σ 4 m with
        | some mj => if discrHint σ X (look δ cs.discr) mj then expandAt e m else none
        | none => none with
      | some (F, m) => diagCasesCtx σ X n δ F m cs
      | none => throw msg
    let majorOk : Bool := match constSpine? e with
      | some (c, _, as) => match elimView σ c as with
        | some (_, mj, _, _) => discrHint σ X (look δ cs.discr) mj
        | none => false
      | none => false
    if isElim σ e then
      if majorOk then diagCases σ X n δ none e cs
      else viaPick s!"cases {cs.typeName}: the major premise of {headDesc e} is not the discriminant"
    else match headStep σ e with
      | some e' => diagImpl σ X n δ e' c
      | none => viaPick s!"cases {cs.typeName} vs {headDesc e} (no scrutinee)"
  | .unreach _ => throw s!"unreach vs {headDesc e}"
  | _ => throw "code"
partial def diagCasesCtx (σ : EvalEnv) (X : Aux) (n : Nat) (δ : DEnv) (F m : Expr)
    (cs : Cases .pure) : Except String Unit :=
  if isElim σ m then diagCases σ X n δ (some F) m cs
  else match headStep σ m with
    | some m' => diagCasesCtx σ X (n - 1) δ F m' cs
    | none => throw "no eliminator"
partial def diagCases (σ : EvalEnv) (X : Aux) (n : Nat) (δ : DEnv) (F : Option Expr) (e : Expr)
    (cs : Cases .pure) : Except String Unit := do
  match constSpine? e with
  | some (c, _, as) =>
    match elimView σ c as with
    | some (iv, m, minors, rest) =>
      diagKConv σ X n (look δ cs.discr) m
      for alt in cs.alts.toList do
        diagAlt σ X n δ F cs.discr (σ.casesOn? c).isNone iv minors rest (altCtors cs.alts.toList) alt
    | none => throw s!"cases {cs.typeName} vs {headDesc e}"
  | none => throw s!"cases {cs.typeName} vs {headDesc e}"
partial def diagAlt (σ : EvalEnv) (X : Aux) (n : Nat) (δ : DEnv) (F : Option Expr) (x : FVarId)
    (recE : Bool) (iv : InductiveVal) (minors rest : List Expr) (cov : List Name) :
    Alt .pure → Except String Unit
  | .alt ctor ps code _ =>
    match iv.ctors.idxOf? ctor with
    | some k => match minors[k]? with
      | some minor =>
        let ihs := dummyVars `_keq_ih (if recE then recFieldCount σ iv k else 0)
        if !(ihs.all (X.ers.contains ·)) then throw "induction hypotheses not erased" else
        diagImpl σ X n ((x, .either (look δ x) (.const ctor (List.replicate iv.numParams .erased ++
            (altVars ps).map Den.var))) :: δ)
          (wrapF F (mkAppN minor ((altVars ps).map Expr.fvar ++ ihs.map Expr.fvar ++ rest).toArray))
          code
      | none => throw "alt: no minor"
    | none => throw s!"alt: {ctor} not a constructor of {iv.name}"
  | .default code => do
    for k in List.range iv.ctors.length do
      match iv.ctors[k]? with
      | some ctor => if ctor ∈ cov then pure () else
        match minors[k]? with
        | some minor => diagImpl σ X n δ (wrapF F (mkAppN minor
            ((dfltVars σ iv recE k).map Expr.fvar ++ rest).toArray)) code
        | none => pure ()
      | none => pure ()
  | _ => throw "ctorAlt"
partial def diagOpen (σ : EvalEnv) (X : Aux) (n : Nat) (δ : DEnv) (ps : List FVarId)
    (e : Expr) (c : Code .pure) : Except String Unit :=
  match ps, e with
  | [], e => diagImpl σ X n δ e c
  | p :: ps, .lam _ _ b _ => diagOpen σ X n δ ps (b.instantiate1' (.fvar p)) c
  | p :: ps, e => diagOpen σ X n δ ps (.app e (.fvar p)) c
partial def diagKConv (σ : EvalEnv) (X : Aux) (n : Nat) (d : Den) (e : Expr) :
    Except String Unit := do
  if n = 0 then throw "fuel"
  let n := n - 1
  let pairs (ds : List Den) (es : List Expr) : Except String Unit := do
    unless ds.length == es.length do throw s!"arity {ds.length} vs {es.length}"
    for (d, e) in ds.zip es do diagKConv σ X n d e
  let direct : Except String Unit := match d with
    | .erased =>
      if irrB σ e || (match e with | .fvar p => X.ers.contains p | _ => false) then pure ()
      else throw s!"erased vs {headDesc e}"
    | .var x => if e == .fvar x then pure () else throw s!"var vs {headDesc e}"
    | .lit (.nat k) => if e == .lit (.natVal k) then pure () else throw s!"lit {k} vs {headDesc e}"
    | .lit (.str s) => if e == .lit (.strVal s) then pure () else throw s!"str vs {headDesc e}"
    | .lit _ => throw "machine literal"
    | .const c ds =>
      let r : Except String Unit := match constSpine? e with
        | some (c', _, es) => if decide (SameConst X c c') then pairs ds es
          else throw s!"const {c} vs {c'}"
        | none => throw s!"const {c} vs {headDesc e}"
      match r, aliasOf σ c with
      | .ok (), _ => pure ()
      | .error msg, some c' => match diagKConv σ X n (.const c' ds) e with
        | .ok () => pure ()
        | .error _ => throw msg
      | .error msg, none => throw msg
    | .proj S i d =>
      match e with
      | .proj S' i' e' => if S == S' && i == i' then diagKConv σ X n d e' else throw "proj index"
      | _ => match constSpine? e with
        | some (p, _, es) => match projFnOf σ p with
          | some (S', i', np) =>
            if S == S' && i == i' && es.length == np + 1 then
              match es[np]? with | some s => diagKConv σ X n d s | none => throw "projFn"
            else throw s!"proj {S}.{i} vs projFn {p}/{es.length}"
          | none => throw s!"proj {S}.{i} vs {headDesc e}"
        | none => throw s!"proj {S}.{i} vs {headDesc e}"
    | .app f ds =>
      let viaProj : Except String Unit := match f, constSpine? e with
        | .proj S i d0, some (p, _, es) => match projFnOf σ p with
          | some (S', i', np) =>
            if S == S' && i == i' && es.length == np + 1 + ds.length then do
              match es[np]? with | some s => diagKConv σ X n d0 s | none => throw "projFn"
              pairs ds (es.drop (np + 1))
            else throw s!"app (proj {S}.{i}) vs {headDesc e}"
          | none => throw s!"app (proj) vs {headDesc e}"
        | _, _ => throw "not projFn"
      match viaProj with
      | .ok () => pure ()
      | .error _ =>
        let viaApp : Except String Unit :=
          if !ds.isEmpty && ds.length ≤ (spine e).2.length then do
            diagKConv σ X n f (((spine e).2.take ((spine e).2.length - ds.length)).foldl .app
              (spine e).1)
            pairs ds ((spine e).2.drop ((spine e).2.length - ds.length))
          else throw s!"{denDesc d} vs {headDesc e}"
        match viaApp, f with
        | .ok (), _ => pure ()
        | .error msg, .clo ps body δ' =>
          if ps.length == ds.length then
            match diagImpl σ X n (ps.zip ds ++ δ') e body with
            | .ok () => pure ()
            | .error _ => throw msg
          else throw msg
        | .error msg, _ => throw msg
    | .clo ps body δ => diagOpen σ X n δ ps e body
    | .either d d' => match diagKConv σ X n d e with
      | .ok () => pure ()
      | .error _ => diagKConv σ X n d' e
  match direct with
  | .ok () => pure ()
  | .error msg => if headMatch X d e then throw msg else match headStep σ e with
    | some e' => diagKConv σ X n d e'
    | none => throw msg
end

/-! ## The commands -/

register_option keq.fuel : Nat := { defValue := 400, descr := "#keq_check: the fuel of checkImpl" }

/-- The verdict on one declaration: `none` if `checkImpl` accepts it, else the reason. -/
def checkDecl (f : Name) : CoreM (Option String) := do
  let env ← getEnv
  let fuel := keq.fuel.get (← getOptions)
  let some d ← Erasure.FromLCNF.initDecl? f | return some "no init-stage code"
  let .code body := d.value | return some "extern"
  let some e := kernelTermOf env f | return some "no kernel value"
  let e := stripMData e
  let decls := closure env (#[f, Compiler.mkUnsafeRecName f] ++ e.getUsedConstants)
  let σ : EvalEnv := ⟨decls.toList.map stripDecl, fun _ => false, fun _ => none⟩
  let csimp := (Compiler.CSimp.ext.getState env).map.toList.map fun (_, en) =>
    (en.fromDeclName, en.toDeclName)
  -- the variables a default alternative opens a minor premise with stand for fields the code
  -- cannot read: they are erased
  let dflt := dummyVars `_keq_dflt 32 ++ dummyVars `_keq_ih 32
  let X : Aux := { ers := erasedParams d ++ dflt, csimp }
  let ps := d.params.toList.map (·.fvarId)
  if checkOpen σ X fuel [] ps e body then return none
  match diagOpen σ X fuel [] ps e body with
  | .ok () => return some "checker rejects, diagnostic accepts"
  | .error msg => return some msg

elab "#keq_check " id:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverloadWithInfo id
  match ← checkDecl f with
  | none => logInfo m!"{f}: accepted"
  | some r => logInfo m!"{f}: rejected: {r}"

/-- The declarations of a module for which the code generator emits code. -/
def moduleDecls (m : Name) : CoreM (Array Name) := do
  let env ← getEnv
  let some idx := env.getModuleIdx? m | throwError "unknown module {m}"
  let names := (env.header.moduleData[idx.toNat]!).constNames
  let mut out := #[]
  for n in names do
    -- `_unsafe_rec` pre-definitions and matchers are checked through their users
    if (Compiler.isUnsafeRecName? n).isSome then continue
    if Meta.isMatcherCore env n then continue
    try
      if ← Compiler.LCNF.shouldGenerateCode n then out := out.push n
    catch _ => pure ()
  return out

register_option keq.trace : Bool := { defValue := false, descr := "#keq_sweep: print each name before its check" }

elab "#keq_sweep " m:ident : command => liftTermElabM do
  let ns ← moduleDecls m.getId
  let tr := keq.trace.get (← getOptions)
  let mut acc := 0
  let mut lines : Array String := #[]
  let mut causes : Std.HashMap String Nat := {}
  for n in ns do
    if tr then IO.FS.withFile "/tmp/keq-trace.txt" .append fun h => do h.putStrLn s!"{n}"; h.flush
    let r ← try checkDecl n catch ex => pure (some s!"error: {← ex.toMessageData.toString}")
    match r with
    | none => acc := acc + 1; lines := lines.push s!"{n}: accepted"
    | some why =>
      lines := lines.push s!"{n}: rejected: {why}"
      causes := causes.insert why (causes.getD why 0 + 1)
  let sorted := causes.toArray.qsort (fun a b => a.2 > b.2)
  logInfo m!"{m.getId}: {ns.size} declarations, {acc} accepted, {ns.size - acc} rejected\n{String.intercalate "\n" (sorted.toList.map fun (w, k) => s!"{k} × {w}")}\n---\n{String.intercalate "\n" lines.toList}"

end LcnfProof.Keq.Run
