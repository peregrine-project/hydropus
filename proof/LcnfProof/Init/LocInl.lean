import LcnfProof.Total.LocFun

/-!
# Inlining the tail-called local functions of the `init` stage

At the `init` stage LCNF binds each matcher alternative as a local function (`fun f ps := b`),
renames it by an alias `let a := f` and calls it in tail position (`let x := a args; return x`)
in the alternatives of a `cases`. `inl Λ c` inlines these calls:
it drops the `fun` and the aliases and replaces each tail call by the body, inlined in turn, after
`let p := a` for each parameter `p` and argument `a`. Join points are inlined the same way: `inl`
drops `jp j ps := b` and replaces each jump `jmp j as` (on at least one variable) by the inlined body
after `let p := a`. It fails (`none`) when a local function is used otherwise (as a
value, in a non-tail call, in a join point) or a freshness test fails.

`inl_sound`: a run of the inlined code returns the value of a run of the original code, in an
environment that holds the local functions' closures (`LocEnv`). The run of the original is the
simulation's target: the code relation (`VCode`) checks the inlined code, whose run the kernel
value is related to, and `inl_sound` carries the run back to the code that the eraser translates.
-/

open Lean Lean.Compiler.LCNF Erasure.FromLCNF LcnfProof LcnfProof.Keq

namespace LcnfProof.Init

/-- The termination proofs of the recursions on `Code .pure` in this file (`lcnf_decreasing`, whose
`omega` step fails here when `simp_wf` already closes the goal). -/
macro "inl_decreasing" : tactic => `(tactic| first
  | (simp_wf; done)
  | (simp_wf; have := sizeOf_funDecl_value ‹FunDecl .pure›; omega)
  | (simp_wf; have := sizeOf_alt_lt ‹_ ∈ Cases.alts _›; omega)
  | lcnf_decreasing)

/-! ## The variables of code -/

/-- Every variable that the code mentions, bound or free (an over-approximation of `Occ`). -/
def codeVars : Code .pure → List FVarId
  | .let d k => d.fvarId :: (letFV d.value ++ codeVars k)
  | .fun d k _ => d.fvarId :: (funParams d ++ (codeVars d.value ++ codeVars k))
  | .jp d k => d.fvarId :: (funParams d ++ (codeVars d.value ++ codeVars k))
  | .jmp j args => j :: args.toList.flatMap argFV
  | .cases c => c.discr :: (c.alts.attach.toList.flatMap fun ⟨a, _⟩ =>
      (altParts a).1.toList.map (·.fvarId) ++ codeVars (altParts a).2)
  | .return x => [x]
  | .unreach _ => []
termination_by c => sizeOf c
decreasing_by all_goals inl_decreasing

/-- A local function in scope: its name (or an alias), its parameters, its body, and the body
inlined (`inl [] b = some b'`). -/
structure LocFn where
  f : FVarId
  ps : Array (Param .pure)
  b : Code .pure
  b' : Code .pure
  /-- A join point: dropped from the inlined code, its inlined body put in place of each jump to it
  (the LCNF front kept the join point and the jumps). -/
  jp : Bool := false

abbrev LocCtx := List LocFn

def LocFn.pv (e : LocFn) : List FVarId := e.ps.toList.map (·.fvarId)

def LocCtx.names (Λ : LocCtx) : List FVarId := Λ.map (·.f)

/-- The first local function named `g`. -/
def LocCtx.get (Λ : LocCtx) (g : FVarId) : Option LocFn := Λ.find? (·.f == g)

/-- `y` names no local function, occurs in no local function's body and is no parameter of one. -/
def freshL (Λ : LocCtx) (y : FVarId) : Bool :=
  !(Λ.names.contains y) && Λ.all fun e => !((codeVars e.b).contains y) && !(e.pv.contains y)

/-- No variable of `ys` names a local function. -/
def notLoc (Λ : LocCtx) (ys : List FVarId) : Bool := ys.all fun y => !(Λ.names.contains y)

/-- `let p := a` for each parameter `p` and argument `a`, then `k`. -/
def aliasLets : List (Param .pure) → List FVarId → Code .pure → Code .pure
  | p :: ps, a :: as, k =>
    .let ⟨p.fvarId, p.binderName, p.type, .fvar a #[]⟩ (aliasLets ps as k)
  | _, _, k => k

/-- The variables of arguments that are all variables. -/
def argVars? (args : Array (Arg .pure)) : Option (List FVarId) :=
  args.toList.mapM fun | .fvar x => some x | _ => none

/-- An alternative with another code. -/
def altWith : Alt .pure → Code .pure → Alt .pure
  | .alt n ps _ h, c => .alt n ps c h
  | .ctorAlt i _ h, c => .ctorAlt i c h
  | .default _, c => .default c

theorem sizeOf_alts_toList_lt (c : Cases .pure) : sizeOf c.alts.toList < sizeOf c := by
  cases c with
  | mk tn rt d alts =>
    cases alts with
    | mk l => simp only [Cases.alts, Cases.mk.sizeOf_spec, Array.mk.sizeOf_spec]; omega

/-- The variable that the code returns, if it is `return x`. -/
def retVar? : Code .pure → Option FVarId
  | .return x => some x
  | _ => none

mutual
/-- **Inlining of tail-called local functions** under the local functions `Λ` in scope. -/
def inl (Λ : LocCtx) : Code .pure → Option (Code .pure)
  | .let d k =>
    match d.value with
    | .fvar g args =>
      match Λ.get g with
      | some e =>
        if args.isEmpty then
          -- an alias of a local function
          if freshL Λ d.fvarId then inl ({ e with f := d.fvarId, jp := false } :: Λ) k else none
        else
          -- a tail call of a local function
          match retVar? k, argVars? args with
          | some x, some as =>
            if x == d.fvarId && as.length == e.ps.size && e.pv.Nodup && notLoc Λ as &&
                as.all (fun a => !(e.pv.contains a)) then
              some (aliasLets e.ps.toList as e.b')
            else none
          | _, _ => none
      | none =>
        if notLoc Λ (letFV d.value) && freshL Λ d.fvarId then (fun k' => .let d k') <$> inl Λ k
        else none
    | _ =>
      if notLoc Λ (letFV d.value) && freshL Λ d.fvarId then (fun k' => .let d k') <$> inl Λ k
      else none
  | .fun d k _ =>
    if !(funParams d).isEmpty && (funParams d).Nodup && freshL Λ d.fvarId &&
        notLoc Λ (codeVars d.value) && (funParams d).all (freshL Λ) then
      match inl [] d.value with
      | some b' => inl (⟨d.fvarId, d.params, d.value, b', false⟩ :: Λ) k
      | none => none
    else none
  | .jp d k =>
    if (funParams d).Nodup && freshL Λ d.fvarId && notLoc Λ (codeVars d.value) &&
        (funParams d).all (freshL Λ) && !(codeVars d.value).contains d.fvarId &&
        !(funParams d).contains d.fvarId then
      match inl [] d.value with
      | some b' => inl (⟨d.fvarId, d.params, d.value, b', true⟩ :: Λ) k
      | none => none
    else none
  | .jmp j args =>
    -- a jump to a join point of `Λ` on variables (at least one): the body, inlined
    match Λ.get j, argVars? args with
    | some e, some as =>
      if e.jp && notLoc Λ as && !as.isEmpty && as.length == e.ps.size && e.pv.Nodup &&
          as.all (fun a => !(e.pv.contains a)) then
        some (aliasLets e.ps.toList as e.b')
      else none
    | _, _ => none
  | .cases c =>
    if Λ.names.contains c.discr then none else
      match inlAlts Λ c.alts.toList with
      | some alts' => some (.cases ⟨c.typeName, c.resultType, c.discr, alts'.toArray⟩)
      | none => none
  | .return x => if Λ.names.contains x then none else some (.return x)
  | .unreach ty => some (.unreach ty)
  | _ => none
termination_by c => sizeOf c
decreasing_by
  all_goals first
    | inl_decreasing
    | (simp_wf; have := sizeOf_alts_toList_lt ‹Cases .pure›; omega)
/-- `inl` on the alternatives of a `cases`, whose fields name no local function and occur in no
local function's body. -/
def inlAlts (Λ : LocCtx) : List (Alt .pure) → Option (List (Alt .pure))
  | [] => some []
  | a :: as =>
    if ((altParts a).1.toList.map (·.fvarId)).all (freshL Λ) then
      match inl Λ (altParts a).2, inlAlts Λ as with
      | some c', some as' => some (altWith a c' :: as')
      | _, _ => none
    else none
termination_by as => sizeOf as
decreasing_by
  all_goals first
    | (simp_wf; done)
    | (simp_wf; have := sizeOf_altParts_lt a; omega)
end

end LcnfProof.Init

namespace LcnfProof.Init

/-! ## Lemmas on alternatives and variables -/

theorem altFor_mem : ∀ {alts : List (Alt .pure)} {c : Name} {ps : List FVarId} {code : Code .pure},
    altFor alts c = some (ps, code) →
      (∃ a ∈ alts, (altParts a).1.toList.map (·.fvarId) = ps ∧ (altParts a).2 = code) ∨
        (∃ a ∈ alts, (altParts a).2 = code ∧ ps = []) := by
  intro alts c ps code h
  unfold altFor Option.orElse at h
  split at h
  · rename_i r h1
    cases h
    obtain ⟨a, ha, hr⟩ := List.exists_of_findSome?_eq_some h1
    left
    refine ⟨a, ha, ?_⟩
    cases a with
    | alt n ps' code' _ =>
      simp only at hr
      split at hr
      · cases hr; exact ⟨rfl, rfl⟩
      · cases hr
    | ctorAlt _ _ h => cases h
    | default _ => simp at hr
  · obtain ⟨a, ha, hr⟩ := List.exists_of_findSome?_eq_some h
    right
    refine ⟨a, ha, ?_⟩
    cases a with
    | alt _ _ _ _ => simp at hr
    | ctorAlt _ _ h => cases h
    | default code' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨rfl, rfl⟩

theorem onlyAlt_mem {alts : List (Alt .pure)} {ps : List FVarId} {code : Code .pure}
    (h : onlyAlt alts = some (ps, code)) : ∃ a ∈ alts, (altParts a).2 = code := by
  unfold onlyAlt at h
  split at h
  · cases h; exact ⟨_, List.mem_singleton_self _, rfl⟩
  · cases h; exact ⟨_, List.mem_singleton_self _, rfl⟩
  · cases h

theorem codeVars_cases_mem {c : Cases .pure} {a : Alt .pure} (ha : a ∈ c.alts) {x : FVarId}
    (hx : x ∈ codeVars (altParts a).2) : x ∈ codeVars (.cases c) := by
  rw [codeVars]
  refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨⟨a, ha⟩, ?_, ?_⟩)
  · simpa using ha
  · exact List.mem_append_right _ hx

/-- The free variables are among the variables. -/
theorem occ_codeVars {c : Code .pure} {x : FVarId} (h : Occ c x) : x ∈ codeVars c := by
  induction h with
  | letV h => rw [codeVars]; exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
  | letK _ _ ih => rw [codeVars]; exact List.mem_cons_of_mem _ (List.mem_append_right _ ih)
  | funV _ _ ih =>
    rw [codeVars]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ ih))
  | funK _ _ ih =>
    rw [codeVars]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ ih))
  | jpV _ _ ih =>
    rw [codeVars]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ ih))
  | jpK _ _ ih =>
    rw [codeVars]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ ih))
  | jmpJ => rw [codeVars]; exact List.mem_cons_self ..
  | jmpA h => rw [codeVars]; exact List.mem_cons_of_mem _ h
  | discr => rw [codeVars]; exact List.mem_cons_self ..
  | alt hf _ ih =>
    rcases altFor_mem hf with ⟨a, ha, -, rfl⟩ | ⟨a, ha, rfl, -⟩
    · exact codeVars_cases_mem (by simpa using ha) ih
    · exact codeVars_cases_mem (by simpa using ha) ih
  | onlyAlt hf _ ih =>
    obtain ⟨a, ha, rfl⟩ := onlyAlt_mem hf
    exact codeVars_cases_mem (by simpa using ha) ih
  | ret => rw [codeVars]; exact List.mem_cons_self ..

/-! ## Evaluation in environments that agree on the variables -/

theorem argVals_congr {ρ ρ' : Env} {args : Array (Arg .pure)}
    (h : ∀ y ∈ args.toList.flatMap argFV, ρ.find? y = ρ'.find? y) :
    argVals ρ args = argVals ρ' args := by
  unfold argVals
  generalize args.toList = l at h
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons]
    have h1 : argVal ρ a = argVal ρ' a := by
      cases a with
      | fvar x =>
        simp only [argVal]
        rw [h x (by simp [argFV])]
      | erased => rfl
      | type _ _ => rfl
    rw [h1, ih (fun y hy => h y (by simp only [List.flatMap_cons]; exact List.mem_append_right _ hy))]

theorem evalLet_congr {P : Prog} {ρ ρ' : Env} {v : LetValue .pure}
    (h : ∀ y ∈ letFV v, ρ.find? y = ρ'.find? y) : ∀ n, evalLet P n ρ v = evalLet P n ρ' v
  | 0 => by simp [evalLet]
  | n + 1 => by
    cases v with
    | lit l => cases l <;> rfl
    | erased => rfl
    | proj s i x _ =>
      simp only [evalLet]
      rw [h x (by simp [letFV])]
    | const c us args _ =>
      simp only [evalLet]
      rw [argVals_congr (fun y hy => h y (by simpa [letFV] using hy))]
    | fvar f args =>
      simp only [evalLet]
      rw [argVals_congr (fun y hy => h y (by simp only [letFV]; exact List.mem_cons_of_mem _ hy)),
        h f (by simp [letFV])]
    | _ => rfl

theorem find_bindParams_congr {ρ ρ' : Env} {y : FVarId} (h : ρ.find? y = ρ'.find? y)
    (ps : List FVarId) (vs : List Val) :
    (bindParams ρ ps vs).find? y = (bindParams ρ' ps vs).find? y := by
  simp only [bindParams, Env.find?, List.find?_append, Option.map_or] at h ⊢
  cases hf : List.find? (fun x => x.1 == y) (ps.zip vs).reverse with
  | some r => simp
  | none => simpa using h

theorem argVals_of_vars {ρ : Env} {args : Array (Arg .pure)} {as : List FVarId}
    (ha : argVars? args = some as) {vs : List Val} (hv : as.mapM (fun a => ρ.find? a) = some vs) :
    argVals ρ args = .ok vs := by
  unfold argVals
  unfold argVars? at ha
  generalize args.toList = l at ha
  induction l generalizing as vs with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at ha
    subst ha
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hv
    subst hv
    rfl
  | cons a l ih =>
    cases a with
    | fvar x =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at ha
      obtain ⟨x', hx', as', has', rfl⟩ := ha
      cases hx'
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hv
      obtain ⟨w, hw, ws, hws, rfl⟩ := hv
      rw [List.mapM_cons]
      show Res.bind (argVal ρ (.fvar x)) (fun b => Res.bind (l.mapM (argVal ρ))
        (fun bs => pure (b :: bs))) = .ok (w :: ws)
      simp only [argVal, hw, Res.ofOption]
      show Res.bind (l.mapM (argVal ρ)) (fun bs => pure (w :: bs)) = .ok (w :: ws)
      rw [ih hws has']
      rfl
    | erased => simp at ha
    | type _ _ => simp at ha

theorem mapM_find_cons {ρ : Env} {p : FVarId} {v : Val} : ∀ (as : List FVarId), (∀ b ∈ as, b ≠ p) →
    as.mapM (fun a => Env.find? ((p, v) :: ρ) a) = as.mapM (fun a => ρ.find? a)
  | [], _ => rfl
  | b :: bs, h => by
    rw [List.mapM_cons, List.mapM_cons, Env.find?_cons_ne (h b (.head _)),
      mapM_find_cons bs (fun c hc => h c (.tail _ hc))]

/-- The run of `let p := a` for each parameter: the continuation in the environment with the
parameters bound to the arguments' values, at a smaller clock. -/
theorem aliasLets_ok {P : Prog} : ∀ (ps : List (Param .pure)) (as : List FVarId) (k : Code .pure)
    (ρ : Env) (n : Nat) (w : Val), ps.length = as.length →
    (∀ a ∈ as, a ∉ ps.map (·.fvarId)) → evalCode P n ρ (aliasLets ps as k) = .ok w →
    ∃ m vs, m + ps.length ≤ n ∧ as.mapM (fun a => ρ.find? a) = some vs ∧
      evalCode P m (bindParams ρ (ps.map (·.fvarId)) vs) k = .ok w
  | [], [], k, ρ, n, w, _, _, h => ⟨n, [], by simp, rfl, by simpa [bindParams, aliasLets] using h⟩
  | [], _ :: _, _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, _, _, hl, _, _ => by simp at hl
  | p :: ps, a :: as, k, ρ, n, w, hl, hd, h => by
    simp only [aliasLets] at h
    cases n with
    | zero => simp [evalCode] at h
    | succ n =>
      rw [evalCode] at h
      obtain ⟨v, hv, hk⟩ := Res.bind_ok h
      cases n with
      | zero => simp [evalLet] at hv
      | succ n =>
        have hva : ρ.find? a = some v := by
          simp only [evalLet] at hv
          show ρ.find? a = some v
          have : argVals ρ #[] = .ok [] := rfl
          rw [this] at hv
          change (match ρ.find? a with
            | some v => applyVal P n v []
            | none => .stuck) = .ok v at hv
          cases hf : ρ.find? a with
          | none => rw [hf] at hv; cases hv
          | some u =>
            rw [hf] at hv
            cases n with
            | zero => simp [applyVal] at hv
            | succ n => simp only [applyVal] at hv; cases hv; rfl
        have hd' : ∀ b ∈ as, b ∉ ps.map (·.fvarId) := fun b hb hm =>
          hd b (List.mem_cons_of_mem _ hb) (List.mem_cons_of_mem _ hm)
        obtain ⟨m, vs, hm, hvs, hrun⟩ :=
          aliasLets_ok ps as k ((p.fvarId, v) :: ρ) (n + 1) w (by simpa using hl) hd' hk
        have hvs' : as.mapM (fun a => ρ.find? a) = some vs := by
          rw [← hvs, mapM_find_cons]
          intro b hb e
          exact hd b (List.mem_cons_of_mem _ hb) (by rw [e]; exact List.mem_cons_self ..)
        refine ⟨m, v :: vs, by simp at hm ⊢; omega, ?_, ?_⟩
        · simp [List.mapM_cons, hva, hvs']
        · simpa [bindParams, List.append_assoc] using hrun

/-! ## The alternatives of an inlined `cases` -/

/-- The alternatives of a constructor, as `altFor` searches them first. -/
def altA (c : Name) : Alt .pure → Option (List FVarId × Code .pure)
  | .alt n ps code _ => if n == c then some (ps.toList.map (·.fvarId), code) else none
  | _ => none

/-- The default alternative, as `altFor` searches it second. -/
def altD : Alt .pure → Option (List FVarId × Code .pure)
  | .default code => some ([], code)
  | _ => none

theorem altFor_eq (alts : List (Alt .pure)) (c : Name) :
    altFor alts c = (alts.findSome? (altA c)).orElse (fun _ => alts.findSome? altD) := by
  unfold altFor
  congr 1

/-- Related optional results: both none, or alternatives with the same fields whose codes are
related by `inl Λ`. -/
inductive ORel (Λ : LocCtx) : Option (List FVarId × Code .pure) → Option (List FVarId × Code .pure) → Prop
  | none : ORel Λ none none
  | some {ps : List FVarId} {code code' : Code .pure} : inl Λ code = some code' →
      ps.all (freshL Λ) = true → ORel Λ (some (ps, code)) (some (ps, code'))

theorem inlAlts_nil {Λ : LocCtx} {alts' : List (Alt .pure)} (h : inlAlts Λ [] = some alts') :
    alts' = [] := by
  rw [inlAlts] at h; cases h; rfl

theorem inlAlts_cons {Λ : LocCtx} {a : Alt .pure} {as alts' : List (Alt .pure)}
    (h : inlAlts Λ (a :: as) = some alts') :
    ∃ c' as', alts' = altWith a c' :: as' ∧ inl Λ (altParts a).2 = some c' ∧
      ((altParts a).1.toList.map (·.fvarId)).all (freshL Λ) = true ∧ inlAlts Λ as = some as' := by
  rw [inlAlts] at h
  split at h
  · rename_i hfr
    split at h
    · rename_i c' as' hc has
      cases h
      exact ⟨c', as', rfl, hc, hfr, has⟩
    · cases h
  · cases h

theorem findSome?_rel {Λ : LocCtx} {f : Alt .pure → Option (List FVarId × Code .pure)}
    (hf : ∀ a c', inl Λ (altParts a).2 = some c' →
      ((altParts a).1.toList.map (·.fvarId)).all (freshL Λ) = true → ORel Λ (f a) (f (altWith a c'))) :
    ∀ {alts alts' : List (Alt .pure)}, inlAlts Λ alts = some alts' →
      ORel Λ (alts.findSome? f) (alts'.findSome? f)
  | [], alts', h => by
    rw [inlAlts_nil h]; exact .none
  | a :: as, alts', h => by
    obtain ⟨c', as', rfl, hc, hfr, has⟩ := inlAlts_cons h
    have h1 := hf a c' hc hfr
    have ih := findSome?_rel hf has
    rw [List.findSome?_cons, List.findSome?_cons]
    revert h1
    generalize f a = x
    generalize f (altWith a c') = y
    intro h1
    cases h1 with
    | none => exact ih
    | some h2 h3 => exact .some h2 h3

theorem ORel.orElse {Λ : LocCtx} {o o' : Option (List FVarId × Code .pure)}
    {p p' : Unit → Option (List FVarId × Code .pure)} (h : ORel Λ o o') (hp : ORel Λ (p ()) (p' ())) :
    ORel Λ (o.orElse p) (o'.orElse p') := by
  cases h with
  | none => exact hp
  | some h1 h2 => exact .some h1 h2

theorem altFor_inl {Λ : LocCtx} {alts alts' : List (Alt .pure)} (h : inlAlts Λ alts = some alts')
    (c : Name) : ORel Λ (altFor alts c) (altFor alts' c) := by
  rw [altFor_eq, altFor_eq]
  refine ORel.orElse (findSome?_rel ?_ h) (findSome?_rel ?_ h)
  · intro a c' hc hfr
    cases a with
    | alt n ps code _ =>
      simp only [altA, altWith]
      split
      · exact .some hc (by simpa [altParts] using hfr)
      · exact .none
    | ctorAlt _ _ h => cases h
    | default _ => exact .none
  · intro a c' hc _
    cases a with
    | alt _ _ _ _ => exact .none
    | ctorAlt _ _ h => cases h
    | default _ => exact .some hc (by simp)

theorem onlyAlt_inl {Λ : LocCtx} {alts alts' : List (Alt .pure)} (h : inlAlts Λ alts = some alts') :
    ORel Λ (onlyAlt alts) (onlyAlt alts') := by
  rcases alts with _ | ⟨a, _ | ⟨b, as⟩⟩
  · rw [inlAlts_nil h]; exact .none
  · obtain ⟨c', as', rfl, hc, hfr, has⟩ := inlAlts_cons h
    rw [inlAlts_nil has]
    clear h has
    cases a with
    | alt n ps code _ => exact .some hc (by simpa [altParts] using hfr)
    | ctorAlt _ _ h => cases h
    | default code => exact .some hc (by simp)
  · obtain ⟨c', as', rfl, -, -, has⟩ := inlAlts_cons h
    obtain ⟨c'', as'', rfl, -, -, -⟩ := inlAlts_cons has
    clear h has
    cases a <;> cases b <;> first | exact .none | (rename_i h; cases h) | skip

/-! ## Runs of `cases` -/

/-- The alternative that a run of `cases` on `x` in `ρ` selects, with its environment. -/
inductive CaseSel (P : Prog) (alts : List (Alt .pure)) (ρ : Env) (x : FVarId) :
    Env → Code .pure → Prop
  | ctor {ctor : Name} {args : List Val} {ps : List FVarId} {code : Code .pure} {np nf : Nat} :
      ρ.find? x = some (.ctor ctor args) → altFor alts ctor = some (ps, code) →
      P.ctor? ctor = some (np, nf) →
      CaseSel P alts ρ x (if ps.isEmpty then ρ else bindParams ρ ps (args.drop np)) code
  | zero {ps : List FVarId} {code : Code .pure} :
      ρ.find? x = some (.nat 0) → altFor alts ``Nat.zero = some (ps, code) → CaseSel P alts ρ x ρ code
  | succ {k : Nat} {ps : List FVarId} {code : Code .pure} :
      ρ.find? x = some (.nat (k + 1)) → altFor alts ``Nat.succ = some (ps, code) →
      CaseSel P alts ρ x (bindParams ρ ps [.nat k]) code
  | erased {ps : List FVarId} {code : Code .pure} :
      ρ.find? x = some .erased → onlyAlt alts = some (ps, code) →
      CaseSel P alts ρ x (bindParams ρ ps (ps.map fun _ => .erased)) code

theorem cases_inv {P : Prog} {m : Nat} {ρ : Env} {cs : Cases .pure} {w : Val}
    (h : evalCode P (m + 1) ρ (.cases cs) = .ok w) :
    ∃ ρ' code, CaseSel P cs.alts.toList ρ cs.discr ρ' code ∧ evalCode P m ρ' code = .ok w := by
  rw [evalCode] at h
  split at h
  · rename_i ctor args hx
    try dsimp only at h
    split at h
    · rename_i ps code np nf ha hc
      exact ⟨_, code, .ctor hx ha hc, by split <;> simpa [*] using h⟩
    · cases h
  · rename_i hx
    try dsimp only at h
    split at h
    · rename_i ps code ha
      exact ⟨_, code, .zero hx ha, h⟩
    · cases h
  · rename_i k hx
    try dsimp only at h
    split at h
    · rename_i ps code ha
      exact ⟨_, code, .succ hx ha, h⟩
    · cases h
  · rename_i hx
    try dsimp only at h
    split at h
    · rename_i ps code ha
      exact ⟨_, code, .erased hx ha, h⟩
    · cases h
  · cases h

theorem cases_of_sel {P : Prog} {m : Nat} {ρ ρ' : Env} {cs : Cases .pure} {code : Code .pure}
    {w : Val} (hs : CaseSel P cs.alts.toList ρ cs.discr ρ' code) (h : evalCode P m ρ' code = .ok w) :
    evalCode P (m + 1) ρ (.cases cs) = .ok w := by
  rw [evalCode]
  cases hs with
  | ctor hx ha hc =>
    rw [hx]; simp only [ha, hc]
    split
    · rename_i hp; simpa [hp] using h
    · rename_i hp; simpa [hp] using h
  | zero hx ha => rw [hx]; simp only [ha]; exact h
  | succ hx ha => rw [hx]; simp only [ha]; exact h
  | erased hx ha => rw [hx]; simp only [ha]; exact h

/-! ## Lookups -/

theorem find_bindParams_notin {ρ : Env} {ps : List FVarId} {vs : List Val} {y : FVarId}
    (h : y ∉ ps) : (bindParams ρ ps vs).find? y = ρ.find? y := by
  simp only [bindParams, Env.find?]
  exact lk_bind_notin ps vs ρ h

theorem find_bindParams_mem {ρ ρ' : Env} {ps : List FVarId} {vs : List Val} {y : FVarId}
    (h : y ∈ ps) (hl : ps.length ≤ vs.length) :
    (bindParams ρ ps vs).find? y = (bindParams ρ' ps vs).find? y := by
  simp only [bindParams, Env.find?, List.find?_append]
  have : ((ps.zip vs).reverse.find? (·.1 == y)).isSome := by
    rw [List.find?_isSome]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    refine ⟨(ps[i], vs[i]'(by omega)), ?_, by simp⟩
    rw [List.mem_reverse]
    exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp this
  simp [hr]

theorem freshL_spec' {Λ : LocCtx} {y : FVarId} (h : freshL Λ y = true) :
    y ∉ Λ.names ∧ ∀ e ∈ Λ, y ∉ codeVars e.b ∧ y ∉ e.pv := by
  simpa [freshL] using h

theorem freshL_spec {Λ : LocCtx} {y : FVarId} (h : freshL Λ y = true) :
    y ∉ Λ.names ∧ ∀ e ∈ Λ, y ∉ codeVars e.b :=
  ⟨(freshL_spec' h).1, fun e he => ((freshL_spec' h).2 e he).1⟩

theorem notLoc_spec {Λ : LocCtx} {ys : List FVarId} (h : notLoc Λ ys = true) :
    ∀ y ∈ ys, y ∉ Λ.names := by
  simp only [notLoc, List.all_eq_true] at h
  intro y hy
  simpa using h y hy

theorem LocCtx.get_mem {Λ : LocCtx} {g : FVarId} {e : LocFn} (h : Λ.get g = some e) :
    e ∈ Λ ∧ e.f = g := by
  unfold LocCtx.get at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem LocCtx.mem_names {Λ : LocCtx} {e : LocFn} (h : e ∈ Λ) : e.f ∈ Λ.names :=
  List.mem_map_of_mem h

theorem retVar?_eq {k : Code .pure} {x : FVarId} (h : retVar? k = some x) : k = .return x := by
  cases k <;> simp [retVar?] at h; subst h; rfl

theorem argVars?_mem {args : Array (Arg .pure)} {as : List FVarId} (h : argVars? args = some as) :
    ∀ a ∈ as, a ∈ args.toList.flatMap argFV := by
  unfold argVars? at h
  generalize args.toList = l at h
  induction l generalizing as with
  | nil => simp at h; subst h; simp
  | cons x l ih =>
    cases x with
    | fvar y =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨y', hy', as', has', rfl⟩ := h
      cases hy'
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · simp [argFV]
      · simp only [List.flatMap_cons]; exact List.mem_append_right _ (ih has' a ha)
    | erased => simp at h
    | type _ _ => simp at h

theorem argVars?_length {args : Array (Arg .pure)} {as : List FVarId} (h : argVars? args = some as) :
    as.length = args.size := by
  unfold argVars? at h
  rw [← Array.length_toList]
  generalize args.toList = l at h
  induction l generalizing as with
  | nil => simp at h; subst h; rfl
  | cons x l ih =>
    cases x with
    | fvar y =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨y', hy', as', has', rfl⟩ := h
      simp [ih has']
    | erased => simp at h
    | type _ _ => simp at h

theorem evalLet_fvar_nil {P : Prog} {ρ : Env} {g : FVarId} {v : Val} (h : ρ.find? g = some v)
    (m : Nat) : evalLet P (m + 2) ρ (.fvar g #[]) = .ok v := by
  simp only [evalLet]
  show Res.bind (argVals ρ #[]) (fun vs => match ρ.find? g with
    | some v => applyVal P (m + 1) v vs
    | none => .stuck) = .ok v
  have : argVals ρ #[] = .ok [] := rfl
  rw [this]
  show (match ρ.find? g with
    | some v => applyVal P (m + 1) v []
    | none => .stuck) = .ok v
  rw [h]
  rfl

/-! ## Soundness -/

/-- The environments of the inlined code (`ρi`) and of the original code (`ρo`): they agree on the
variables of `X` that name no local function, and each local function of `Λ` holds in `ρo` the
closure of its body, whose environment agrees with `ρi` on the body's free variables other than
its parameters. -/
structure LocEnv (Λ : LocCtx) (X : FVarId → Prop) (ρi ρo : Env) : Prop where
  agree : ∀ y, X y → y ∉ Λ.names → ρi.find? y = ρo.find? y
  clo : ∀ e ∈ Λ, ∃ ρg : Env, ρo.find? e.f = some (.clo ρg e.pv e.b) ∧ inl [] e.b = some e.b' ∧
    ∀ y, Occ e.b y → y ∉ e.pv → ρi.find? y = ρg.find? y

theorem LocEnv.sub {Λ : LocCtx} {X Y : FVarId → Prop} {ρi ρo : Env} (h : LocEnv Λ X ρi ρo)
    (hXY : ∀ y, Y y → X y) : LocEnv Λ Y ρi ρo :=
  ⟨fun y hy hyn => h.agree y (hXY y hy) hyn, h.clo⟩

/-- `LocEnv` after binding a variable that names no local function and occurs in no local
function's body, in both environments. -/
theorem LocEnv.cons {Λ : LocCtx} {X Y : FVarId → Prop} {ρi ρo : Env} (h : LocEnv Λ X ρi ρo)
    {x : FVarId} (hx : freshL Λ x = true) (hXY : ∀ y, Y y → y ≠ x → X y) (v : Val) :
    LocEnv Λ Y ((x, v) :: ρi) ((x, v) :: ρo) := by
  obtain ⟨hxn, hxb⟩ := freshL_spec hx
  refine ⟨fun y hy hyn => ?_, fun e he => ?_⟩
  · by_cases hyx : y = x
    · subst hyx; rw [Env.find?_cons_eq, Env.find?_cons_eq]
    · rw [Env.find?_cons_ne hyx, Env.find?_cons_ne hyx]
      exact h.agree y (hXY y hy hyx) hyn
  · obtain ⟨ρg, hg, hb, hagr⟩ := h.clo e he
    have hfx : e.f ≠ x := fun h' => hxn (h' ▸ LocCtx.mem_names he)
    refine ⟨ρg, by rw [Env.find?_cons_ne hfx]; exact hg, hb, fun y hy hyp => ?_⟩
    have hyx : y ≠ x := fun h' => hxb e he (h' ▸ occ_codeVars hy)
    rw [Env.find?_cons_ne hyx]
    exact hagr y hy hyp

/-- `LocEnv` after binding the fields of an alternative in both environments. -/
theorem LocEnv.bind {Λ : LocCtx} {X Y : FVarId → Prop} {ρi ρo : Env} (h : LocEnv Λ X ρi ρo)
    {ps : List FVarId} (hps : ps.all (freshL Λ) = true) (hXY : ∀ y, Y y → X y) (vs : List Val) :
    LocEnv Λ Y (bindParams ρi ps vs) (bindParams ρo ps vs) := by
  have hf : ∀ p ∈ ps, freshL Λ p = true := by simpa using hps
  refine ⟨fun y hy hyn => find_bindParams_congr (h.agree y (hXY y hy) hyn) ps vs,
    fun e he => ?_⟩
  obtain ⟨ρg, hg, hb, hagr⟩ := h.clo e he
  have hfp : e.f ∉ ps := fun hm => (freshL_spec (hf _ hm)).1 (LocCtx.mem_names he)
  refine ⟨ρg, by rw [find_bindParams_notin hfp]; exact hg, hb, fun y hy hyp => ?_⟩
  have hyp' : y ∉ ps := fun hm => (freshL_spec (hf _ hm)).2 e he (occ_codeVars hy)
  rw [find_bindParams_notin hyp']
  exact hagr y hy hyp

theorem mapM_some_length {as : List FVarId} {f : FVarId → Option Val} :
    ∀ {vs : List Val}, as.mapM f = some vs → vs.length = as.length := by
  induction as with
  | nil => intro vs h; simp at h; subst h; rfl
  | cons a as ih =>
    intro vs h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, -, vs', hvs, rfl⟩ := h
    simp [ih hvs]

theorem mapM_find_congr {ρ ρ' : Env} {as : List FVarId} (h : ∀ a ∈ as, ρ.find? a = ρ'.find? a) :
    as.mapM (fun a => ρ.find? a) = as.mapM (fun a => ρ'.find? a) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (.head _), ih (fun b hb => h b (.tail _ hb))]

/-- The step of an ordinary `let` (a value that mentions no local function), from the soundness
of the continuation at smaller clocks. -/
theorem ord_let_step {P : Prog} {n : Nat} {Λ : LocCtx} {d : LetDecl .pure} {k k' : Code .pure}
    {ρi ρo : Env} {w : Val}
    (IH : ∀ m < n, ∀ ρi' ρo' w', LocEnv Λ (Occ k) ρi' ρo' → evalCode P m ρi' k' = .ok w' →
      ∃ n', evalCode P n' ρo' k = .ok w')
    (hnl : notLoc Λ (letFV d.value) = true) (hfr : freshL Λ d.fvarId = true)
    (henv : LocEnv Λ (Occ (.let d k)) ρi ρo) (hrun : evalCode P n ρi (.let d k') = .ok w) :
    ∃ n', evalCode P n' ρo (.let d k) = .ok w := by
  cases n with
  | zero => simp [evalCode] at hrun
  | succ m =>
    rw [evalCode] at hrun
    obtain ⟨v, hlet, hk⟩ := Res.bind_ok hrun
    have hlet' : evalLet P m ρo d.value = .ok v := by
      rw [← evalLet_congr (fun y hy => henv.agree y (.letV hy) (notLoc_spec hnl y hy)) m]
      exact hlet
    have henv' := henv.cons (Y := Occ k) hfr (fun y hy hyd => .letK hy hyd) v
    obtain ⟨n', hn'⟩ := IH m (Nat.lt_succ_self m) _ _ w henv' hk
    refine ⟨max n' m + 1, ?_⟩
    rw [evalCode]
    show Res.bind (evalLet P (max n' m) ρo d.value)
      (fun v => evalCode P (max n' m) ((d.fvarId, v) :: ρo) k) = .ok w
    rw [evalLet_mono hlet' (Nat.le_max_right n' m)]
    exact evalCode_mono hn' (Nat.le_max_left n' m)

/-- `argVals` on variable arguments depends only on their bindings. -/
theorem argVals_congr_vars {ρ ρ' : Env} {args : Array (Arg .pure)} {as : List FVarId}
    (ha : argVars? args = some as) (h : ∀ a ∈ as, ρ.find? a = ρ'.find? a) :
    argVals ρ args = argVals ρ' args := by
  unfold argVals
  unfold argVars? at ha
  generalize args.toList = l at ha
  induction l generalizing as with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | fvar x =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at ha
      obtain ⟨x', hx', as', has', rfl⟩ := ha
      cases hx'
      rw [List.mapM_cons, List.mapM_cons]
      rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) has']
      simp only [argVal]
      rw [h _ List.mem_cons_self]
    | erased => simp at ha
    | type _ _ => simp at ha

/-- A run of a jump. -/
theorem evalCode_jmp_inv {P : Prog} {m : Nat} {ρ : Env} {j : FVarId} {args : Array (Arg .pure)}
    {w : Val} (h : evalCode P (m + 1) ρ (.jmp j args) = .ok w) :
    ∃ vs ρ' ps body, argVals ρ args = .ok vs ∧ ρ.find? j = some (.clo ρ' ps body) ∧
      ps.length = vs.length ∧ evalCode P m (bindParams ρ' ps vs) body = .ok w := by
  rw [evalCode] at h
  rcases hav : argVals ρ args with vs | _ | _
  · rw [hav] at h
    change (match ρ.find? j with
      | some (.clo ρ' ps body) =>
        if ps.length == vs.length then evalCode P m (bindParams ρ' ps vs) body else .stuck
      | _ => .stuck) = .ok w at h
    split at h
    · rename_i ρ' ps body hj
      split at h
      · rename_i hl
        exact ⟨vs, ρ', ps, body, rfl, hj, by simpa using hl, h⟩
      · cases h
    · cases h
  · rw [hav] at h; cases h
  · rw [hav] at h; cases h

theorem evalCode_jmp_of {P : Prog} {m : Nat} {ρ ρ' : Env} {j : FVarId}
    {args : Array (Arg .pure)} {vs : List Val} {ps : List FVarId} {body : Code .pure}
    (hav : argVals ρ args = .ok vs) (hj : ρ.find? j = some (.clo ρ' ps body))
    (hl : ps.length = vs.length) :
    evalCode P (m + 1) ρ (.jmp j args) = evalCode P m (bindParams ρ' ps vs) body := by
  rw [evalCode, hav]
  change (match ρ.find? j with
      | some (.clo ρ' ps body) =>
        if ps.length == vs.length then evalCode P m (bindParams ρ' ps vs) body else .stuck
      | _ => .stuck) = _
  rw [hj]
  simp [hl]

/-- **Soundness of the inlining**: a run of the inlined code returns the value of a run of the
original code, in environments related by `LocEnv`. -/
theorem inl_sound {P : Prog} (n : Nat) {Λ : LocCtx} {c c' : Code .pure} {ρi ρo : Env} {w : Val}
    (h : inl Λ c = some c') (henv : LocEnv Λ (Occ c) ρi ρo) (hrun : evalCode P n ρi c' = .ok w) :
    ∃ n', evalCode P n' ρo c = .ok w := by
  match c with
  | .return x =>
    rw [inl] at h
    split at h
    · cases h
    · rename_i hx
      cases h
      cases n with
      | zero => simp [evalCode] at hrun
      | succ m =>
        refine ⟨m + 1, ?_⟩
        have hxn : x ∉ Λ.names := by simpa using hx
        rw [evalCode] at hrun ⊢
        rw [← henv.agree x .ret hxn]
        exact hrun
  | .unreach ty =>
    rw [inl] at h
    cases h
    cases n <;> simp [evalCode] at hrun
  | .jp d k =>
    rw [inl] at h
    split at h
    · rename_i hc
      split at h
      · rename_i b' hb'
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨⟨⟨-, hfr⟩, hnl⟩, -⟩, -⟩, -⟩ := hc
        obtain ⟨hdn, -⟩ := freshL_spec hfr
        have hbn := notLoc_spec hnl
        -- the join point is dropped: the inlined code runs in `ρi`, the original binds the closure
        have henv' : LocEnv (⟨d.fvarId, d.params, d.value, b', true⟩ :: Λ) (Occ k) ρi
            ((d.fvarId, .clo ρo (funParams d) d.value) :: ρo) := by
          refine ⟨fun y hy hyn => ?_, fun e he => ?_⟩
          · have hyd : y ≠ d.fvarId := fun h' => hyn (by simp [LocCtx.names, h'])
            have hyΛ : y ∉ Λ.names := fun h' => hyn (by simp [LocCtx.names] at h' ⊢; exact .inr h')
            rw [Env.find?_cons_ne hyd]
            exact henv.agree y (.jpK hy hyd) hyΛ
          · rcases List.mem_cons.mp he with rfl | he
            · refine ⟨ρo, Env.find?_cons_eq, hb', fun y hy hyp => ?_⟩
              exact henv.agree y (.jpV hy hyp) (hbn y (occ_codeVars hy))
            · obtain ⟨ρg, hg, hb, hagr⟩ := henv.clo e he
              have hfd : e.f ≠ d.fvarId := fun h' => hdn (h' ▸ LocCtx.mem_names he)
              exact ⟨ρg, by rw [Env.find?_cons_ne hfd]; exact hg, hb, hagr⟩
        obtain ⟨n', hn'⟩ := inl_sound n h henv' hrun
        exact ⟨n' + 1, by rw [evalCode]; exact hn'⟩
      · cases h
    · cases h
  | .jmp j args =>
    rw [inl] at h
    split at h
    · rename_i e as hge has
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
          List.isEmpty_eq_false_iff] at hc
        obtain ⟨⟨⟨⟨⟨-, hnl⟩, hne⟩, hlen⟩, hnd⟩, hdis⟩ := hc
        obtain ⟨heΛ, hef⟩ := LocCtx.get_mem hge
        obtain ⟨ρg, hg, hb', hagr⟩ := henv.clo e heΛ
        rw [hef] at hg
        have hdis' : ∀ a ∈ as, a ∉ e.ps.toList.map (·.fvarId) := by
          intro a ha
          simp only [List.all_eq_true] at hdis
          have := hdis a ha
          simpa [LocFn.pv] using this
        obtain ⟨m, vs, hm, hvs, hrb⟩ := aliasLets_ok e.ps.toList as e.b' ρi n w
          (by simpa using hlen.symm) hdis' hrun
        have hpos : 0 < e.ps.toList.length := by
          rw [← show as.length = e.ps.toList.length by simpa using hlen]
          exact List.length_pos_of_ne_nil hne
        have hlv : vs.length = as.length := mapM_some_length hvs
        -- the body's environments
        have henvb : LocEnv [] (Occ e.b) (bindParams ρi e.pv vs) (bindParams ρg e.pv vs) := by
          refine ⟨fun y hy _ => ?_, fun e' he' => (by cases he')⟩
          by_cases hyp : y ∈ e.pv
          · exact find_bindParams_mem hyp (by
              simp only [LocFn.pv, List.length_map, hlv]; simpa using hlen.ge)
          · rw [find_bindParams_notin hyp, find_bindParams_notin hyp]
            exact hagr y hy hyp
        obtain ⟨n'', hn''⟩ := inl_sound m hb' henvb hrb
        -- the arguments in the original environment
        have hag : ∀ a ∈ as, ρi.find? a = ρo.find? a := fun a ha =>
          henv.agree a (.jmpA (argVars?_mem has a ha)) (notLoc_spec hnl a ha)
        have hvso : as.mapM (fun a => ρo.find? a) = some vs := by
          rw [← hvs, mapM_find_congr hag]
        have hlen' : e.pv.length = vs.length := by
          simp only [LocFn.pv, List.length_map, hlv]; simpa using hlen.symm
        exact ⟨n'' + 1, by rw [evalCode_jmp_of (argVals_of_vars has hvso) hg hlen']; exact hn''⟩
      · cases h
    · cases h
  | .fun d k hp =>
    rw [inl] at h
    split at h
    · rename_i hc
      split at h
      · rename_i b' hb'
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq]
          at hc
        obtain ⟨⟨⟨⟨-, -⟩, hfr⟩, hnl⟩, -⟩ := hc
        obtain ⟨hdn, hdb⟩ := freshL_spec hfr
        have hbn := notLoc_spec hnl
        have henv' : LocEnv (⟨d.fvarId, d.params, d.value, b', false⟩ :: Λ) (Occ k) ρi
            ((d.fvarId, .clo ρo (funParams d) d.value) :: ρo) := by
          refine ⟨fun y hy hyn => ?_, fun e he => ?_⟩
          · have hyd : y ≠ d.fvarId := fun h' => hyn (by simp [LocCtx.names, h'])
            have hyΛ : y ∉ Λ.names := fun h' => hyn (by simp [LocCtx.names] at h' ⊢; exact .inr h')
            rw [Env.find?_cons_ne hyd]
            exact henv.agree y (.funK hy hyd) hyΛ
          · rcases List.mem_cons.mp he with rfl | he
            · refine ⟨ρo, Env.find?_cons_eq, hb', fun y hy hyp => ?_⟩
              exact henv.agree y (.funV hy hyp) (hbn y (occ_codeVars hy))
            · obtain ⟨ρg, hg, hb, hagr⟩ := henv.clo e he
              have hfd : e.f ≠ d.fvarId := fun h' => hdn (h' ▸ LocCtx.mem_names he)
              exact ⟨ρg, by rw [Env.find?_cons_ne hfd]; exact hg, hb, hagr⟩
        obtain ⟨n', hn'⟩ := inl_sound n h henv' hrun
        refine ⟨n' + 1, ?_⟩
        rw [evalCode]
        exact hn'
      · cases h
    · cases h
  | .let d k =>
    rw [inl] at h
    split at h
    · -- `d.value = .fvar g args`
      rename_i g args hv
      split at h
      · -- `g` is a local function
        rename_i e hge
        obtain ⟨heΛ, hef⟩ := LocCtx.get_mem hge
        obtain ⟨ρg, hg, hb', hagr⟩ := henv.clo e heΛ
        rw [hef] at hg
        split at h
        · -- an alias
          rename_i hargs
          have ha0 : args = #[] := by simpa using hargs
          subst ha0
          split at h
          · rename_i hfr
            obtain ⟨hdn, hdb⟩ := freshL_spec hfr
            have henv' : LocEnv ({ e with f := d.fvarId, jp := false } :: Λ) (Occ k) ρi
                ((d.fvarId, .clo ρg e.pv e.b) :: ρo) := by
              refine ⟨fun y hy hyn => ?_, fun e' he' => ?_⟩
              · have hyd : y ≠ d.fvarId := fun h' => hyn (by simp [LocCtx.names, h'])
                have hyΛ : y ∉ Λ.names := fun h' => hyn (by
                  simp [LocCtx.names] at h' ⊢; exact .inr h')
                rw [Env.find?_cons_ne hyd]
                exact henv.agree y (.letK hy hyd) hyΛ
              · rcases List.mem_cons.mp he' with rfl | he'
                · exact ⟨ρg, Env.find?_cons_eq, hb', hagr⟩
                · obtain ⟨ρg', hg', hb'', hagr'⟩ := henv.clo e' he'
                  have hfd : e'.f ≠ d.fvarId := fun h' => hdn (h' ▸ LocCtx.mem_names he')
                  exact ⟨ρg', by rw [Env.find?_cons_ne hfd]; exact hg', hb'', hagr'⟩
            obtain ⟨n', hn'⟩ := inl_sound n h henv' hrun
            refine ⟨n' + 3, ?_⟩
            rw [evalCode]
            rw [hv, evalLet_fvar_nil hg (n' + 0)]
            exact evalCode_mono hn' (by omega)
          · cases h
        · -- a tail call
          rename_i hargs
          split at h
          · rename_i x as hx has
            split at h
            · rename_i hc
              cases h
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
              obtain ⟨⟨⟨⟨hxd, hlen⟩, hnd⟩, hnl⟩, hdis⟩ := hc
              have hk := retVar?_eq hx
              subst hk; subst hxd
              have hdis' : ∀ a ∈ as, a ∉ e.ps.toList.map (·.fvarId) := by
                intro a ha
                simp only [List.all_eq_true] at hdis
                have := hdis a ha
                simpa [LocFn.pv] using this
              obtain ⟨m, vs, hm, hvs, hrb⟩ := aliasLets_ok e.ps.toList as e.b' ρi n w
                (by simpa using hlen.symm) hdis' hrun
              have hne : as ≠ [] := by
                intro h0
                have h1 : args.size = 0 := by rw [← argVars?_length has, h0]; rfl
                exact hargs (by simp [Array.isEmpty, h1])
              have hpos : 0 < e.ps.toList.length := by
                rw [← show as.length = e.ps.toList.length by simpa using hlen]
                exact List.length_pos_of_ne_nil hne
              have hlv : vs.length = as.length := mapM_some_length hvs
              -- the body's environments
              have henvb : LocEnv [] (Occ e.b) (bindParams ρi e.pv vs) (bindParams ρg e.pv vs) := by
                refine ⟨fun y hy _ => ?_, fun e' he' => (by cases he')⟩
                by_cases hyp : y ∈ e.pv
                · exact find_bindParams_mem hyp (by
                    simp only [LocFn.pv, List.length_map, hlv]; simpa using hlen.ge)
                · rw [find_bindParams_notin hyp, find_bindParams_notin hyp]
                  exact hagr y hy hyp
              obtain ⟨n'', hn''⟩ := inl_sound m hb' henvb hrb
              -- the arguments in the original environment
              have hag : ∀ a ∈ as, ρi.find? a = ρo.find? a := fun a ha =>
                henv.agree a (.letV (by rw [hv]; exact List.mem_cons_of_mem _ (argVars?_mem has a ha)))
                  (notLoc_spec hnl a ha)
              have hvso : as.mapM (fun a => ρo.find? a) = some vs := by
                rw [← hvs, mapM_find_congr hag]
              have hlen' : vs.length = e.pv.length := by
                simp only [LocFn.pv, List.length_map, hlv]; simpa using hlen
              refine ⟨n'' + 3, ?_⟩
              exact LcnfProof.Total.evalCode_tailCall hv hg (argVals_of_vars has hvso) hlen'
                (fun h0 => hne (List.length_eq_zero_iff.mp (by rw [← hlv, h0]; rfl))) hn''
            · cases h
          · cases h
      · -- an ordinary `let` of a variable application
        rename_i hge
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          obtain ⟨hnl, hfr⟩ := hc
          simp only [Functor.map, Option.map_eq_some_iff] at h
          obtain ⟨k', hk', rfl⟩ := h
          exact ord_let_step (fun m _ ρi' ρo' w' he hr => inl_sound m hk' he hr)
            hnl hfr henv hrun
        · cases h
    · -- any other `let`
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hnl, hfr⟩ := hc
        simp only [Functor.map, Option.map_eq_some_iff] at h
        obtain ⟨k', hk', rfl⟩ := h
        exact ord_let_step (fun m _ ρi' ρo' w' he hr => inl_sound m hk' he hr) hnl hfr henv hrun
      · cases h
  | .cases cs =>
    rw [inl] at h
    split at h
    · cases h
    · rename_i hdn
      have hdn' : cs.discr ∉ Λ.names := by simpa using hdn
      split at h
      · rename_i alts' halts
        cases h
        cases n with
        | zero => simp [evalCode] at hrun
        | succ m =>
          obtain ⟨ρ', code', hsel, hrun'⟩ := cases_inv hrun
          simp only [Cases.alts, Cases.discr, List.toList_toArray] at hsel
          have hdisc : ρi.find? cs.discr = ρo.find? cs.discr := henv.agree _ .discr hdn'
          cases hsel with
          | ctor hx ha hc =>
            rename_i ctor args ps np nf
            have hr := altFor_inl halts ctor
            rw [ha] at hr
            generalize hA : altFor cs.alts.toList ctor = A at hr
            cases hr with
            | some hinl hfr =>
              rename_i code
              have henv' : LocEnv Λ (Occ code) (if ps.isEmpty then ρi else bindParams ρi ps (args.drop np))
                  (if ps.isEmpty then ρo else bindParams ρo ps (args.drop np)) := by
                split
                · exact henv.sub fun y hy => .alt hA hy
                · exact henv.bind hfr (fun y hy => .alt hA hy) _
              obtain ⟨n', hn'⟩ := inl_sound m hinl henv' hrun'
              exact ⟨n' + 1, cases_of_sel (.ctor (hdisc ▸ hx) hA hc) hn'⟩
          | zero hx ha =>
            rename_i ps
            have hr := altFor_inl halts ``Nat.zero
            rw [ha] at hr
            generalize hA : altFor cs.alts.toList ``Nat.zero = A at hr
            cases hr with
            | some hinl hfr =>
              rename_i code
              obtain ⟨n', hn'⟩ := inl_sound m hinl (henv.sub fun y hy => .alt hA hy) hrun'
              exact ⟨n' + 1, cases_of_sel (.zero (hdisc ▸ hx) hA) hn'⟩
          | succ hx ha =>
            rename_i k ps
            have hr := altFor_inl halts ``Nat.succ
            rw [ha] at hr
            generalize hA : altFor cs.alts.toList ``Nat.succ = A at hr
            cases hr with
            | some hinl hfr =>
              rename_i code
              obtain ⟨n', hn'⟩ := inl_sound m hinl
                (henv.bind hfr (fun y hy => .alt hA hy) [.nat k]) hrun'
              exact ⟨n' + 1, cases_of_sel (.succ (hdisc ▸ hx) hA) hn'⟩
          | erased hx ha =>
            rename_i ps
            have hr := onlyAlt_inl halts
            rw [ha] at hr
            generalize hA : onlyAlt cs.alts.toList = A at hr
            cases hr with
            | some hinl hfr =>
              rename_i code
              obtain ⟨n', hn'⟩ := inl_sound m hinl
                (henv.bind hfr (fun y hy => .onlyAlt hA hy) _) hrun'
              exact ⟨n' + 1, cases_of_sel (.erased (hdisc ▸ hx) hA) hn'⟩
      · cases h
termination_by (n, sizeOf c)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; omega)

/-! ## Freshness -/

/-- The variables that the code binds. -/
def bindersOf : Code .pure → List FVarId
  | .let d k => d.fvarId :: bindersOf k
  | .fun d k _ => d.fvarId :: (funParams d ++ (bindersOf d.value ++ bindersOf k))
  | .jp d k => d.fvarId :: (funParams d ++ (bindersOf d.value ++ bindersOf k))
  | .cases c => c.alts.attach.toList.flatMap fun ⟨a, _⟩ =>
      (altParts a).1.toList.map (·.fvarId) ++ bindersOf (altParts a).2
  | _ => []
termination_by c => sizeOf c
decreasing_by all_goals inl_decreasing

theorem bindersOf_sub_codeVars {c : Code .pure} {y : FVarId} (h : y ∈ bindersOf c) :
    y ∈ codeVars c := by
  match c with
  | .let d k =>
    rw [bindersOf] at h; rw [codeVars]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (bindersOf_sub_codeVars h))
  | .fun d k _ =>
    rw [bindersOf] at h; rw [codeVars]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self ..
    · refine List.mem_cons_of_mem _ ?_
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_append_right _ (List.mem_append_left _ (bindersOf_sub_codeVars h))
        · exact List.mem_append_right _ (List.mem_append_right _ (bindersOf_sub_codeVars h))
  | .jp d k =>
    rw [bindersOf] at h; rw [codeVars]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self ..
    · refine List.mem_cons_of_mem _ ?_
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_append_right _ (List.mem_append_left _ (bindersOf_sub_codeVars h))
        · exact List.mem_append_right _ (List.mem_append_right _ (bindersOf_sub_codeVars h))
  | .cases cs =>
    rw [bindersOf] at h
    obtain ⟨⟨a, ha⟩, -, hm⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp hm with hm | hm
    · rw [codeVars]
      exact List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨⟨a, ha⟩, (by simpa using ha), List.mem_append_left _ hm⟩)
    · exact codeVars_cases_mem ha (bindersOf_sub_codeVars hm)
  | .return _ | .unreach _ | .jmp .. => simp [bindersOf] at h
termination_by sizeOf c
decreasing_by all_goals inl_decreasing

theorem bindersOf_cases_mem {c : Cases .pure} {a : Alt .pure} (ha : a ∈ c.alts) {x : FVarId}
    (hx : x ∈ (altParts a).1.toList.map (·.fvarId) ++ bindersOf (altParts a).2) :
    x ∈ bindersOf (.cases c) := by
  rw [bindersOf]
  exact List.mem_flatMap.mpr ⟨⟨a, ha⟩, (by simpa using ha), hx⟩

theorem bindersOf_alt {cs : Cases .pure} {k : Name} {ps : List FVarId} {code : Code .pure}
    (hf : altFor cs.alts.toList k = some (ps, code)) :
    (∀ y ∈ ps, y ∈ bindersOf (.cases cs)) ∧ (∀ y ∈ bindersOf code, y ∈ bindersOf (.cases cs)) := by
  rcases altFor_mem hf with ⟨a, ha, hps, rfl⟩ | ⟨a, ha, rfl, rfl⟩
  · exact ⟨fun y hy => bindersOf_cases_mem (by simpa using ha) (List.mem_append_left _ (hps ▸ hy)),
      fun y hy => bindersOf_cases_mem (by simpa using ha) (List.mem_append_right _ hy)⟩
  · exact ⟨fun y hy => (by cases hy),
      fun y hy => bindersOf_cases_mem (by simpa using ha) (List.mem_append_right _ hy)⟩

theorem find_bindParams_ne_none {ρ ρ' : Env} {ps : List FVarId} {ws : List Val} {y : FVarId}
    (h : (bindParams ρ' ps ws).find? y ≠ none) :
    (bindParams ρ ps ws).find? y ≠ none ∨ ρ'.find? y ≠ none := by
  simp only [bindParams, Env.find?, List.find?_append] at h ⊢
  cases hf : List.find? (fun x => x.1 == y) (ps.zip ws).reverse with
  | some r => left; simp
  | none => right; simpa [hf] using h

theorem find_bindParams_of_ne_none {ρ : Env} {ps : List FVarId} {ws : List Val} {y : FVarId}
    (h : ρ.find? y ≠ none) : (bindParams ρ ps ws).find? y ≠ none := by
  simp only [bindParams, Env.find?, List.find?_append] at h ⊢
  cases hf : List.find? (fun x => x.1 == y) (ps.zip ws).reverse with
  | some r => simp
  | none => simpa using h

/-- **Freshness depends only on the binders**: code fresh in `ρ` is fresh in an environment whose
bindings are bound in `ρ` or bind no binder of the code. -/
theorem LetFresh.transfer {ρ : Env} {c : Code .pure} (h : LetFresh ρ c) :
    ∀ {ρ' : Env}, (∀ y, ρ'.find? y ≠ none → ρ.find? y ≠ none ∨ y ∉ bindersOf c) →
      LetFresh ρ' c := by
  induction h with
  | ret => intros; exact .ret
  | jmp => intros; exact .jmp
  | unreach => intros; exact .unreach
  | @let_ ρ d k hx _ ih =>
    intro ρ' hρ'
    refine .let_ ?_ fun v => ih v ?_
    · by_contra hne
      rcases hρ' _ hne with h1 | h1
      · exact h1 hx
      · exact h1 (by rw [bindersOf]; exact List.mem_cons_self ..)
    · intro y hy
      by_cases hyd : y = d.fvarId
      · subst hyd; left; rw [Env.find?_cons_eq]; simp
      · rw [Env.find?_cons_ne hyd] at hy ⊢
        rcases hρ' y hy with h1 | h1
        · exact .inl h1
        · exact .inr fun hm => h1 (by rw [bindersOf]; exact List.mem_cons_of_mem _ hm)
  | @cases ρ cs hps _ ih =>
    intro ρ' hρ'
    refine .cases ?_ ?_
    · intro k ps code ha y hy
      by_contra hne
      rcases hρ' y hne with h1 | h1
      · exact h1 (hps k ps code ha y hy)
      · exact h1 ((bindersOf_alt ha).1 y hy)
    · intro k ps code ha ws
      refine ih k ps code ha ws fun y hy => ?_
      rcases find_bindParams_ne_none (ρ := ρ) hy with h1 | h1
      · exact .inl h1
      · rcases hρ' y h1 with h2 | h2
        · exact .inl (find_bindParams_of_ne_none h2)
        · exact .inr fun hm => h2 ((bindersOf_alt ha).2 y hm)
  | @jp ρ d k hx hps _ _ ihb ihk =>
    intro ρ' hρ'
    have hb : ∀ y, y ∈ bindersOf d.value → y ∈ bindersOf (.jp d k) := fun y hm => by
      rw [bindersOf]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hm))
    have hk : ∀ y, y ∈ bindersOf k → y ∈ bindersOf (.jp d k) := fun y hm => by
      rw [bindersOf]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hm))
    refine .jp ?_ ?_ (fun ws => ihb ws ?_) (fun v => ihk v ?_)
    · by_contra hne
      rcases hρ' _ hne with h1 | h1
      · exact h1 hx
      · exact h1 (by rw [bindersOf]; exact List.mem_cons_self ..)
    · intro y hy
      by_contra hne
      rcases hρ' _ hne with h1 | h1
      · exact h1 (hps y hy)
      · exact h1 (by rw [bindersOf]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hy))
    · intro y hy
      rcases find_bindParams_ne_none (ρ := ρ) hy with h1 | h1
      · exact .inl h1
      · rcases hρ' y h1 with h2 | h2
        · exact .inl (find_bindParams_of_ne_none h2)
        · exact .inr fun hm => h2 (hb y hm)
    · intro y hy
      by_cases hyd : y = d.fvarId
      · subst hyd; left; rw [Env.find?_cons_eq]; simp
      · rw [Env.find?_cons_ne hyd] at hy ⊢
        rcases hρ' y hy with h1 | h1
        · exact .inl h1
        · exact .inr fun hm => h1 (hk y hm)
  | @fun_ ρ d k hh hx hps _ _ ihb ihk =>
    intro ρ' hρ'
    have hb : ∀ y, y ∈ bindersOf d.value → y ∈ bindersOf (.fun d k hh) := fun y hm => by
      rw [bindersOf]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hm))
    have hk : ∀ y, y ∈ bindersOf k → y ∈ bindersOf (.fun d k hh) := fun y hm => by
      rw [bindersOf]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hm))
    refine .fun_ ?_ ?_ (fun ws => ihb ws ?_) (fun v => ihk v ?_)
    · by_contra hne
      rcases hρ' _ hne with h1 | h1
      · exact h1 hx
      · exact h1 (by rw [bindersOf]; exact List.mem_cons_self ..)
    · intro y hy
      by_contra hne
      rcases hρ' _ hne with h1 | h1
      · exact h1 (hps y hy)
      · exact h1 (by rw [bindersOf]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hy))
    · intro y hy
      rcases find_bindParams_ne_none (ρ := ρ) hy with h1 | h1
      · exact .inl h1
      · rcases hρ' y h1 with h2 | h2
        · exact .inl (find_bindParams_of_ne_none h2)
        · exact .inr fun hm => h2 (hb y hm)
    · intro y hy
      by_cases hyd : y = d.fvarId
      · subst hyd; left; rw [Env.find?_cons_eq]; simp
      · rw [Env.find?_cons_ne hyd] at hy ⊢
        rcases hρ' y hy with h1 | h1
        · exact .inl h1
        · exact .inr fun hm => h1 (hk y hm)

/-- The local functions of `Λ` at the environment `ρ` of the inlined code: each body is fresh at its
definition `ρe` with its parameters bound, its inlining keeps freshness, its parameters are
unbound at `ρe`, and `ρ` binds beyond `ρe` only variables that the body does not bind and that are
not parameters. -/
def LocFresh (Λ : LocCtx) (ρ : Env) : Prop :=
  ∀ e ∈ Λ, ∃ ρe : Env, (∀ ws, LetFresh (bindParams ρe e.pv ws) e.b) ∧
    (∀ ρ', LetFresh ρ' e.b → LetFresh ρ' e.b') ∧ (∀ y ∈ e.pv, ρe.find? y = none) ∧
    ∀ y, ρ.find? y ≠ none → ρe.find? y ≠ none ∨ (y ∉ bindersOf e.b ∧ y ∉ e.pv)

theorem LocFresh.cons {Λ : LocCtx} {ρ : Env} (h : LocFresh Λ ρ) {x : FVarId}
    (hx : freshL Λ x = true) (v : Val) : LocFresh Λ ((x, v) :: ρ) := by
  intro e he
  obtain ⟨ρe, h1, h2, h3, h4⟩ := h e he
  refine ⟨ρe, h1, h2, h3, fun y hy => ?_⟩
  by_cases hyx : y = x
  · subst hyx
    have := ((freshL_spec' hx).2 e he)
    exact .inr ⟨fun hm => this.1 (bindersOf_sub_codeVars hm), this.2⟩
  · rw [Env.find?_cons_ne hyx] at hy
    exact h4 y hy

theorem LocFresh.bind {Λ : LocCtx} {ρ : Env} (h : LocFresh Λ ρ) {ps : List FVarId}
    (hps : ps.all (freshL Λ) = true) (ws : List Val) : LocFresh Λ (bindParams ρ ps ws) := by
  have hf : ∀ p ∈ ps, freshL Λ p = true := by simpa using hps
  intro e he
  obtain ⟨ρe, h1, h2, h3, h4⟩ := h e he
  refine ⟨ρe, h1, h2, h3, fun y hy => ?_⟩
  by_cases hyp : y ∈ ps
  · have := ((freshL_spec' (hf y hyp)).2 e he)
    exact .inr ⟨fun hm => this.1 (bindersOf_sub_codeVars hm), this.2⟩
  · rw [find_bindParams_notin hyp] at hy
    exact h4 y hy

/-- `let p := a` for each parameter keeps freshness, when the parameters are distinct and unbound
and the continuation is fresh with them bound to any values. -/
theorem aliasLets_fresh {k : Code .pure} : ∀ (ps : List (Param .pure)) (as : List FVarId) (ρ : Env),
    ps.length = as.length → (ps.map (·.fvarId)).Nodup → (∀ y ∈ ps.map (·.fvarId), ρ.find? y = none) →
    (∀ vs : List Val, vs.length = ps.length → LetFresh (bindParams ρ (ps.map (·.fvarId)) vs) k) →
    LetFresh ρ (aliasLets ps as k)
  | [], [], ρ, _, _, _, hk => by simpa [aliasLets, bindParams] using hk [] rfl
  | [], _ :: _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _, _ => by simp at hl
  | p :: ps, a :: as, ρ, hl, hnd, hun, hk => by
    simp only [aliasLets]
    refine .let_ (hun _ (List.mem_cons_self ..)) fun v => ?_
    simp only [List.map_cons, List.nodup_cons] at hnd
    refine aliasLets_fresh ps as _ (by simpa using hl) hnd.2 (fun y hy => ?_) (fun vs hvs => ?_)
    · have hyp : y ≠ p.fvarId := fun e => hnd.1 (e ▸ hy)
      rw [Env.find?_cons_ne hyp]
      exact hun y (List.mem_cons_of_mem _ hy)
    · have := hk (v :: vs) (by simp [hvs])
      simpa [bindParams, List.append_assoc] using this

theorem sizeOf_altFor_lt {cs : Cases .pure} {k : Name} {ps : List FVarId} {code : Code .pure}
    (h : altFor cs.alts.toList k = some (ps, code)) : sizeOf code < sizeOf (Code.cases cs) := by
  have hc : sizeOf (Code.cases cs) = 1 + sizeOf cs := rfl
  rcases altFor_mem h with ⟨a, ha, -, rfl⟩ | ⟨a, ha, rfl, -⟩
  · have := sizeOf_alt_lt (c := cs) (Array.mem_toList_iff.mp ha); omega
  · have := sizeOf_alt_lt (c := cs) (Array.mem_toList_iff.mp ha); omega

/-- **The inlining keeps freshness**: the inlined code is fresh wherever the code is, under
`LocFresh`. -/
theorem inl_fresh {Λ : LocCtx} {c c' : Code .pure} {ρ : Env} (h : inl Λ c = some c')
    (hL : LocFresh Λ ρ) (hf : LetFresh ρ c) : LetFresh ρ c' := by
  match c with
  | .return x =>
    rw [inl] at h
    split at h
    · cases h
    · cases h; exact .ret
  | .unreach ty => rw [inl] at h; cases h; exact .unreach
  | .jp d k =>
    rw [inl] at h
    split at h
    · rename_i hc
      split at h
      · rename_i b' hb'
        cases hf with
        | jp hx hps hb hk =>
          have hL' : LocFresh (⟨d.fvarId, d.params, d.value, b', true⟩ :: Λ) ρ := by
            intro e he
            rcases List.mem_cons.mp he with rfl | he
            · exact ⟨ρ, hb, fun ρ' hρ' => inl_fresh hb' (fun _ h => by cases h) hρ', hps,
                fun y hy => .inl hy⟩
            · exact hL e he
          refine inl_fresh h hL' (LetFresh.transfer (hk .erased) fun y hy => .inl ?_)
          by_cases hyd : y = d.fvarId
          · subst hyd; rw [Env.find?_cons_eq]; simp
          · rw [Env.find?_cons_ne hyd]; exact hy
      · cases h
    · cases h
  | .jmp j args =>
    rw [inl] at h
    split at h
    · rename_i e as hge has
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hlen⟩, hnd⟩, -⟩ := hc
        obtain ⟨heΛ, -⟩ := LocCtx.get_mem hge
        obtain ⟨ρe, h1, h2, h3, h4⟩ := hL e heΛ
        refine aliasLets_fresh e.ps.toList as ρ (by simpa using hlen.symm) hnd ?_ ?_
        · intro y hy
          by_contra hne
          rcases h4 y hne with h5 | h5
          · exact h5 (h3 y hy)
          · exact h5.2 hy
        · intro vs hvs
          refine h2 _ (LetFresh.transfer (h1 vs) fun y hy => ?_)
          change (bindParams ρ e.pv vs).find? y ≠ none at hy
          by_cases hyp : y ∈ e.pv
          · left
            rw [← find_bindParams_mem hyp (by simp [LocFn.pv, hvs])]
            exact hy
          · rw [find_bindParams_notin hyp] at hy
            rcases h4 y hy with h5 | h5
            · left; rw [find_bindParams_notin hyp]; exact h5
            · exact .inr h5.1
      · cases h
    · cases h
  | .fun d k hp =>
    rw [inl] at h
    split at h
    · rename_i hc
      split at h
      · rename_i b' hb'
        cases hf with
        | fun_ hx hps hb hk =>
          have hL' : LocFresh (⟨d.fvarId, d.params, d.value, b', false⟩ :: Λ) ρ := by
            intro e he
            rcases List.mem_cons.mp he with rfl | he
            · exact ⟨ρ, hb, fun ρ' hρ' => inl_fresh hb' (fun _ h => by cases h) hρ', hps,
                fun y hy => .inl hy⟩
            · exact hL e he
          refine inl_fresh h hL' (LetFresh.transfer (hk .erased) fun y hy => .inl ?_)
          by_cases hyd : y = d.fvarId
          · subst hyd; rw [Env.find?_cons_eq]; simp
          · rw [Env.find?_cons_ne hyd]; exact hy
      · cases h
    · cases h
  | .let d k =>
    rw [inl] at h
    split at h
    · rename_i g args hv
      split at h
      · rename_i e hge
        obtain ⟨heΛ, -⟩ := LocCtx.get_mem hge
        split at h
        · -- an alias
          split at h
          · cases hf with
            | let_ hx hk =>
              have hL' : LocFresh ({ e with f := d.fvarId, jp := false } :: Λ) ρ := by
                intro e' he'
                rcases List.mem_cons.mp he' with rfl | he'
                · exact hL e heΛ
                · exact hL e' he'
              refine inl_fresh h hL' (LetFresh.transfer (hk .erased) fun y hy => .inl ?_)
              by_cases hyd : y = d.fvarId
              · subst hyd; rw [Env.find?_cons_eq]; simp
              · rw [Env.find?_cons_ne hyd]; exact hy
          · cases h
        · -- a tail call
          split at h
          · rename_i x as hx has
            split at h
            · rename_i hc
              cases h
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
              obtain ⟨⟨⟨⟨-, hlen⟩, hnd⟩, -⟩, -⟩ := hc
              obtain ⟨ρe, h1, h2, h3, h4⟩ := hL e heΛ
              refine aliasLets_fresh e.ps.toList as ρ (by simpa using hlen.symm) hnd ?_ ?_
              · intro y hy
                by_contra hne
                rcases h4 y hne with h5 | h5
                · exact h5 (h3 y hy)
                · exact h5.2 hy
              · intro vs hvs
                refine h2 _ (LetFresh.transfer (h1 vs) fun y hy => ?_)
                change (bindParams ρ e.pv vs).find? y ≠ none at hy
                by_cases hyp : y ∈ e.pv
                · left
                  rw [← find_bindParams_mem hyp (by simp [LocFn.pv, hvs])]
                  exact hy
                · rw [find_bindParams_notin hyp] at hy
                  rcases h4 y hy with h5 | h5
                  · left; rw [find_bindParams_notin hyp]; exact h5
                  · exact .inr h5.1
            · cases h
          · cases h
      · -- an ordinary `let`
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          obtain ⟨-, hfr⟩ := hc
          simp only [Functor.map, Option.map_eq_some_iff] at h
          obtain ⟨k', hk', rfl⟩ := h
          cases hf with
          | let_ hx hk => exact .let_ hx fun v => inl_fresh hk' (hL.cons hfr v) (hk v)
        · cases h
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨-, hfr⟩ := hc
        simp only [Functor.map, Option.map_eq_some_iff] at h
        obtain ⟨k', hk', rfl⟩ := h
        cases hf with
        | let_ hx hk => exact .let_ hx fun v => inl_fresh hk' (hL.cons hfr v) (hk v)
      · cases h
  | .cases cs =>
    rw [inl] at h
    split at h
    · cases h
    · split at h
      · rename_i alts' halts
        cases h
        cases hf with
        | cases hps hcode =>
          refine .cases ?_ ?_
          · intro k ps code' ha y hy
            simp only [Cases.alts, List.toList_toArray] at ha
            have hr := altFor_inl halts k
            rw [ha] at hr
            generalize hA : altFor cs.alts.toList k = A at hr
            cases hr with
            | some _ _ => exact hps k ps _ hA y hy
          · intro k ps code' ha ws
            simp only [Cases.alts, List.toList_toArray] at ha
            have hr := altFor_inl halts k
            rw [ha] at hr
            generalize hA : altFor cs.alts.toList k = A at hr
            cases hr with
            | some hinl hfr =>
              have := sizeOf_altFor_lt hA
              exact inl_fresh hinl (hL.bind hfr ws) (hcode k ps _ hA ws)
      · cases h
termination_by sizeOf c
decreasing_by
  all_goals first
    | inl_decreasing
    | omega
    | (have := sizeOf_funDecl_value ‹FunDecl .pure›; simp only [Code.fun.sizeOf_spec]; omega)
    | (simp only [Code.let.sizeOf_spec]; omega)
    | (have := sizeOf_funDecl_value d; simp; omega)

end LcnfProof.Init
