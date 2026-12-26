import Front.Lcnf.RtNatCheck

/-!
# Run-time types, decided

A typed signature `T` lists declarations with the run-time types (`LcnfProof.Total.RTy`) of
their parameters (`none`: no assumption) and of their result; `tsigOKB P T F` checks that the
code of each returns a value of the result type (`retTyB`) when the parameters hold values of
their types: `return` of a variable of the type, a `let` whose value has the type of the
variable's LCNF type (`letTyB`: a literal, `Nat.zero`, `Nat.succ`, `List.nil`, `List.cons`,
`Prod.mk`, or a call of a declaration of `T`, on variables of the types), and `cases` (the fields
of a typed discriminant get the types `RTy.fields` gives, `altTy`). `ty_call`: a call of a
declaration of `T` on values of the parameter types returns a value of the result type, by
induction on the evaluation clock (`ty_main`). `tyDenK` decides `RtTy` for denotations
(`rtTy_of_K`), with the variables of `N` holding numbers and those of `Γ` values of their types.
`tsigOf` computes the signature of a program from the LCNF types of its declarations.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF
open LcnfProof LcnfProof.Keq LcnfProof.Total

namespace Front.Lcnf.Check

/-- Declarations with the run-time types of their parameters and of their result. -/
abbrev TSig := List (Name × List (Option RTy) × RTy)

def tsigFind (T : TSig) (g : Name) : Option (List (Option RTy) × RTy) :=
  (T.find? (·.1 == g)).map (·.2)

/-- The run-time type of an LCNF type (`Nat`, `List`, `Prod`). -/
def tyOfLcnf : Expr → Option RTy
  | .const ``Nat [] => some .nat
  | .app (.const ``List _) a => (tyOfLcnf a).map .list
  | .app (.app (.const ``Prod _) a) b =>
    match tyOfLcnf a, tyOfLcnf b with
    | some ta, some tb => some (.prod ta tb)
    | _, _ => none
  | .sort _ => some .erased
  | _ => none

/-- The result type of a type with `n` leading binders. -/
def retTypeOf : Nat → Expr → Expr
  | n + 1, .forallE _ _ b _ => retTypeOf n b
  | _, e => e

/-- `x` has type `t` in `Γ`. -/
def varTyB (Γ : List (FVarId × RTy)) (x : FVarId) (t : RTy) : Bool :=
  Γ.any fun qt => qt.1 == x && qt.2 == t

theorem varTy_mem {Γ : List (FVarId × RTy)} {x : FVarId} {t : RTy} (h : varTyB Γ x t = true) :
    (x, t) ∈ Γ := by
  unfold varTyB at h
  obtain ⟨⟨q, u⟩, hm, hb⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact hm

/-- `Γ` without the variables of `ps`. -/
def dropVars (Γ : List (FVarId × RTy)) (ps : List FVarId) : List (FVarId × RTy) :=
  Γ.filter fun qt => !ps.contains qt.1

theorem tyEnv_dropVars {Γ : List (FVarId × RTy)} {ρ : Env} (h : TyEnv Γ ρ) (ps : List FVarId)
    (vs : List Val) : TyEnv (dropVars Γ ps) (bindParams ρ ps vs) := by
  intro q t hq
  simp only [dropVars, List.mem_filter] at hq
  have hnp : q ∉ ps := by simpa using hq.2
  obtain ⟨w, hw, ht⟩ := h q t hq.1
  refine ⟨w, ?_, ht⟩
  unfold Env.find? bindParams
  rw [lk_bind_notin ps vs ρ hnp]
  exact hw

theorem dropVars_sub {Γ : List (FVarId × RTy)} {ps : List FVarId} :
    ∀ qt ∈ dropVars Γ ps, qt ∈ Γ := fun _ h => (List.mem_filter.mp h).1

/-- The parameters with a type. -/
def paramTys (ps : List FVarId) (pts : List (Option RTy)) : List (FVarId × RTy) :=
  (ps.zip pts).filterMap fun po => po.2.map (po.1, ·)

/-- The values have the types of `pts` where one is given. -/
def ArgsTy (pts : List (Option RTy)) (ws : List Val) : Prop :=
  ws.length = pts.length ∧
    ∀ (j : Nat) (t : RTy) (w : Val), pts[j]? = some (some t) → ws[j]? = some w → HasTy t w

theorem tyEnv_paramTys {ps : List FVarId} {pts : List (Option RTy)} {ws : List Val}
    (hnd : ps.Nodup) (hl : ps.length = pts.length) (ha : ArgsTy pts ws) :
    TyEnv (paramTys ps pts) (bindParams [] ps ws) := by
  intro q t hq
  unfold paramTys at hq
  obtain ⟨⟨q', o⟩, hmem, hqo⟩ := List.mem_filterMap.mp hq
  cases o with
  | none => simp at hqo
  | some u =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hqo
    obtain ⟨rfl, rfl⟩ := hqo
    obtain ⟨j, hj, hjz⟩ := List.getElem_of_mem hmem
    have hjp : j < ps.length := by simp at hj; omega
    have hjm : j < pts.length := by simp at hj; omega
    have hjw : j < ws.length := by rw [ha.1]; exact hjm
    have hz2 : (ps.zip pts)[j] = (ps[j]'hjp, pts[j]'hjm) := List.getElem_zip
    rw [hjz] at hz2
    simp only [Prod.mk.injEq] at hz2
    refine ⟨ws[j], ?_, ha.2 j _ ws[j] (by rw [List.getElem?_eq_getElem hjm, ← hz2.2])
      (by simp [hjw])⟩
    unfold Env.find? bindParams
    rw [lk_bind_mem ps ws [] hnd j _ ws[j] (by rw [List.getElem?_eq_getElem hjp, hz2.1])
      (by simp [hjw])]

/-! ## Applications -/

/-- The application of `c` to `n` arguments has type `u`, given a test `chk` of the type of each
argument: a numeral, `List.nil`, `List.cons`, `Prod.mk` (constructors of the program with the
expected numbers of parameters and fields), or a declaration of `T`. -/
def appTyB (P : Prog) (T : TSig) (c : Name) (u : RTy) (n : Nat) (chk : Nat → RTy → Bool) :
    Bool :=
  (c == ``Nat.zero && n == 0 && u == .nat) ||
  (c == ``Nat.succ && n == 1 && u == .nat && chk 0 .nat) ||
  (c == ``List.nil && n == 1 && P.ctor? ``List.nil == some (1, 0) &&
    (match u with | .list _ => true | _ => false)) ||
  (c == ``List.cons && n == 3 && P.ctor? ``List.cons == some (1, 2) &&
    (match u with | .list t => chk 1 t && chk 2 (.list t) | _ => false)) ||
  (c == ``Prod.mk && n == 4 && P.ctor? ``Prod.mk == some (2, 2) &&
    (match u with | .prod a b => chk 2 a && chk 3 b | _ => false)) ||
  (match tsigFind T c with
    | some (pts, rt) => rt == u && n == pts.length &&
        (List.range n).all fun j => match pts[j]? with
          | some (some pt) => chk j pt
          | _ => true
    | none => false)

theorem appTy_sound {P : Prog} {T : TSig} {c : Name} {u : RTy} {ws : List Val} {w : Val}
    {n : Nat} {chk : Nat → RTy → Bool}
    (hz : P.ctor? ``Nat.zero = some (0, 0))
    (hs : ∀ w0 k w, constApp P k ``Nat.succ [w0] = .ok w → ∃ m, w0 = .nat m ∧ w = .nat (m + 1))
    (hcall : ∀ pts rt, tsigFind T c = some (pts, rt) → ArgsTy pts ws →
      constApp P n c ws = .ok w → HasTy rt w)
    (hb : appTyB P T c u ws.length chk = true)
    (hargs : ∀ (j : Nat) (t : RTy) (w' : Val), chk j t = true → ws[j]? = some w' → HasTy t w')
    (h : constApp P n c ws = .ok w) : HasTy u w := by
  simp only [appTyB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
  rcases hb with ((((⟨⟨rfl, hl⟩, rfl⟩ | ⟨⟨⟨rfl, hl⟩, rfl⟩, h0⟩) | ⟨⟨⟨rfl, hl⟩, hc⟩, hu⟩) |
    ⟨⟨⟨rfl, hl⟩, hc⟩, hu⟩) | ⟨⟨⟨rfl, hl⟩, hc⟩, hu⟩) | hT
  · rw [List.length_eq_zero_iff] at hl
    subst hl
    unfold constApp at h
    rw [hz] at h
    simp [mkCtor] at h
    subst h
    exact .nat 0
  · obtain ⟨w0, rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨m, -, rfl⟩ := hs w0 n w h
    exact .nat _
  · cases u with
    | list t =>
      unfold constApp at h
      rw [hc] at h
      simp [hl, mkCtor] at h
      subst h
      exact .nil
    | _ => simp at hu
  · cases u with
    | list t =>
      simp only [Bool.and_eq_true] at hu
      obtain ⟨h1, h2⟩ := hu
      match ws, hl with
      | [a, x, y], _ =>
        unfold constApp at h
        rw [hc] at h
        simp [mkCtor] at h
        subst h
        exact .cons (hargs 1 t x h1 rfl) (hargs 2 _ y h2 rfl)
    | _ => simp at hu
  · cases u with
    | prod a b =>
      simp only [Bool.and_eq_true] at hu
      obtain ⟨h1, h2⟩ := hu
      match ws, hl with
      | [x0, y0, p, q], _ =>
        unfold constApp at h
        rw [hc] at h
        simp [mkCtor] at h
        subst h
        exact .prod (hargs 2 a p h1 rfl) (hargs 3 b q h2 rfl)
    | _ => simp at hu
  · cases hf : tsigFind T c with
    | none => rw [hf] at hT; cases hT
    | some e =>
      obtain ⟨pts, rt⟩ := e
      rw [hf] at hT
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hT
      obtain ⟨⟨rfl, hl⟩, hall⟩ := hT
      refine hcall pts rt hf ⟨hl, fun j t w' hj hw' => ?_⟩ h
      have hjl : j < ws.length := (List.getElem?_eq_some_iff.mp hw').1
      have := hall j hjl
      rw [hj] at this
      exact hargs j t w' this hw'

/-! ## Code -/

theorem argVals_spec {ρ : Env} : ∀ {as : List (Arg .pure)} {vs : List Val},
    as.mapM (argVal ρ) = .ok vs → vs.length = as.length ∧
      ∀ (j : Nat) (x : FVarId) (w : Val), as[j]? = some (.fvar x) → vs[j]? = some w →
        ρ.find? x = some w
  | [], vs, h => by
    simp only [List.mapM_nil] at h; cases h; exact ⟨rfl, fun _ _ _ h => by simp at h⟩
  | a :: as, vs, h => by
    obtain ⟨v, vs', ha, has, rfl⟩ := argVals_cons h
    obtain ⟨hl, hj⟩ := argVals_spec has
    refine ⟨by simp [hl], fun j x w hj' hw => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj' hw
      subst hj' hw
      cases hx : ρ.find? x with
      | none => simp [argVal, hx, Res.ofOption] at ha
      | some w' => simp [argVal, hx, Res.ofOption] at ha; rw [ha]
    | succ j => exact hj j x w (by simpa using hj') (by simpa using hw)

/-- The value of a `let` has type `u`, the arguments being variables of `Γ`. -/
def letTyB (P : Prog) (T : TSig) (Γ : List (FVarId × RTy)) (v : LetValue .pure) (u : RTy) :
    Bool :=
  match v with
  | .lit (.nat _) => u == .nat
  | .const c _ args _ => appTyB P T c u args.size fun j t => match args[j]? with
      | some (.fvar x) => varTyB Γ x t
      | _ => false
  -- A `let` that renames a variable of `Γ`
  | .fvar x args => args.isEmpty && varTyB Γ x u
  | _ => false

/-- The type of the variable of a `let`: its LCNF type, if the value has it. -/
def letOTy (P : Prog) (T : TSig) (Γ : List (FVarId × RTy)) (d : LetDecl .pure) : Option RTy :=
  match tyOfLcnf d.type with
  | some u => if letTyB P T Γ d.value u then some u else none
  | none => none

/-- The typing context after a `let` of `x` of type `o`. -/
def letCtx (Γ : List (FVarId × RTy)) (x : FVarId) (o : Option RTy) : List (FVarId × RTy) :=
  (match o with | some u => [(x, u)] | none => []) ++ dropVars Γ [x]

/-- The typing context of an alternative of a `cases` on `x` with the fields `ps` of `k`. -/
def altTy (P : Prog) (Γ : List (FVarId × RTy)) (x : FVarId) (k : Name) (ps : List FVarId) :
    List (FVarId × RTy) :=
  match (Γ.find? (·.1 == x)).map (·.2) with
  | some t =>
    if t == .nat then
      (if k == ``Nat.succ then (match ps with | [y] => [(y, .nat)] | _ => []) else []) ++
        dropVars Γ ps
    else match t.fields k with
      | some (np, fts) =>
        if ps.length == fts.length && decide ps.Nodup && P.ctor? k == some (np, fts.length) then
          ps.zip fts ++ dropVars Γ ps
        else dropVars Γ ps
      | none => dropVars Γ ps
  | none => dropVars Γ ps

/-! ## Local functions

At the `init` stage each alternative of a matcher is a local function (`fun f ps := b`), renamed
by an alias (`let a := f`) and called in the alternatives of a `cases` (`let x := a args`). A local
signature records, for a variable bound to such a function, the typing context where it is
bound, its parameters and its body; a call with as many arguments as parameters has the type of
the `let` if the body has it under the recorded context and the types of the arguments at the call
(`argTys`; `retTyB`, checked at each call). -/

/-- A local function: its variable, the typing context where it is bound, its parameters, its
body. -/
abbrev LocSig := FVarId × List (FVarId × RTy) × List FVarId × Code .pure

def locFind (L : List LocSig) (g : FVarId) : Option LocSig := L.find? (·.1 == g)

/-- `L` without the entries of the variables `xs`. -/
def dropLoc (L : List LocSig) (xs : List FVarId) : List LocSig := L.filter fun e => !xs.contains e.1

/-- Each entry's variable holds the closure of its body, with an environment that the recorded
context types. -/
def LocEnv (L : List LocSig) (ρ : Env) : Prop :=
  ∀ g Γd ps body, (g, Γd, ps, body) ∈ L →
    ∃ ρc, ρ.find? g = some (.clo ρc ps body) ∧ TyEnv Γd ρc

/-- The types of the arguments of a call that `Γ` gives. -/
def argTys (Γ : List (FVarId × RTy)) (args : Array (Arg .pure)) : List (Option RTy) :=
  args.toList.map fun a => match a with
    | .fvar x => (Γ.find? (·.1 == x)).map (·.2)
    | _ => none

/-- A `let` of an application of a local function of `L` (or of an alias of one): its entry and
the arguments. -/
def letLoc (L : List LocSig) :
    LetValue .pure → Option (List (FVarId × RTy) × List FVarId × Code .pure × Array (Arg .pure))
  | .fvar g args => (locFind L g).map fun e => (e.2.1, e.2.2.1, e.2.2.2, args)
  | _ => none

/-- The code returns a value of type `t` when the variables of `Γ` hold values of their types and
those of `L` the local functions of their entries (fuel `n`). -/
def retTyB (P : Prog) (T : TSig) : Nat → List (FVarId × RTy) → List LocSig → Code .pure → RTy → Bool
  | 0, _, _, _, _ => false
  | _ + 1, Γ, _, .return x, t => varTyB Γ x t
  | n + 1, Γ, L, .let d k, t =>
    match letLoc L d.value with
    | some (Γd, ps, body, args) =>
      if args.isEmpty then
        retTyB P T n (dropVars Γ [d.fvarId]) ((d.fvarId, Γd, ps, body) :: dropLoc L [d.fvarId]) k t
      else
        match tyOfLcnf d.type with
        | some u =>
          ps.length == args.size && decide ps.Nodup &&
            retTyB P T n (paramTys ps (argTys Γ args) ++ dropVars Γd ps) [] body u &&
            retTyB P T n (letCtx Γ d.fvarId (some u)) (dropLoc L [d.fvarId]) k t
        | none => false
    | none => retTyB P T n (letCtx Γ d.fvarId (letOTy P T Γ d)) (dropLoc L [d.fvarId]) k t
  | n + 1, Γ, L, .fun d k _, t =>
    retTyB P T n (dropVars Γ [d.fvarId])
      ((d.fvarId, Γ, funParams d, d.value) :: dropLoc L [d.fvarId]) k t
  | n + 1, Γ, L, .cases cs, t => cs.alts.toList.all fun a => match a with
    | .alt k ps code _ =>
      retTyB P T n (altTy P Γ cs.discr k (ps.toList.map (·.fvarId)))
        (dropLoc L (ps.toList.map (·.fvarId))) code t
    | .default code => retTyB P T n Γ L code t
  | _ + 1, _, _, _, _ => false

/-- The signature is valid: each entry is a declaration with as many parameters as types, whose
code returns a value of the result type. -/
def tsigOKB (P : Prog) (T : TSig) (F : Nat) : Bool :=
  T.all fun e => match P.ctor? e.1, P.decl? e.1 with
    | none, some d => match d.value with
      | .code body => d.params.size == e.2.1.length && 0 < e.2.1.length &&
          decide (declParams d).Nodup && retTyB P T F (paramTys (declParams d) e.2.1) [] body e.2.2
      | _ => false
    | _, _ => false

theorem tsigOK_spec {P : Prog} {T : TSig} {F : Nat} (h : tsigOKB P T F = true) {g : Name}
    {pts : List (Option RTy)} {rt : RTy} (hg : tsigFind T g = some (pts, rt)) :
    ∃ d body, P.ctor? g = none ∧ P.decl? g = some d ∧ d.value = .code body ∧
      d.params.size = pts.length ∧ 0 < pts.length ∧ (declParams d).Nodup ∧
      retTyB P T F (paramTys (declParams d) pts) [] body rt = true := by
  unfold tsigFind at hg
  cases hf : T.find? (·.1 == g) with
  | none => rw [hf] at hg; cases hg
  | some e =>
    rw [hf] at hg
    simp only [Option.map_some, Option.some.injEq] at hg
    have hm := List.mem_of_find?_eq_some hf
    have hn : e.1 = g := by simpa using List.find?_some hf
    have := List.all_eq_true.mp h e hm
    rw [hn, hg] at this
    split at this
    · rename_i d hc hd
      split at this
      · rename_i body hv
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
        exact ⟨d, body, hc, hd, hv, h1, h2, h3, h4⟩
      · cases this
    · cases this

theorem tyEnv_letCtx {Γ : List (FVarId × RTy)} {ρ : Env} (h : TyEnv Γ ρ) (x : FVarId) (w : Val)
    (o : Option RTy) (ho : ∀ u, o = some u → HasTy u w) : TyEnv (letCtx Γ x o) ((x, w) :: ρ) := by
  have hd : TyEnv (dropVars Γ [x]) ((x, w) :: ρ) := tyEnv_dropVars h [x] [w]
  refine TyEnv.append ?_ hd
  cases o with
  | none => exact TyEnv.nil _
  | some u =>
    intro q t hq
    simp only [List.mem_singleton, Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact ⟨w, Env.find?_cons_eq, ho _ rfl⟩

/-! ### Local signatures -/

theorem locFind_mem {L : List LocSig} {g : FVarId} {e : LocSig} (h : locFind L g = some e) :
    e ∈ L ∧ e.1 = g := by
  unfold locFind at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem LocEnv.nil (ρ : Env) : LocEnv [] ρ := fun _ _ _ _ h => by cases h

theorem LocEnv.drop {L : List LocSig} {ρ : Env} (h : LocEnv L ρ) (xs : List FVarId) :
    LocEnv (dropLoc L xs) ρ := fun g Γd ps body hm =>
  h g Γd ps body (List.mem_filter.mp hm).1

theorem LocEnv.cons_drop {L : List LocSig} {ρ : Env} (h : LocEnv L ρ) (x : FVarId) (w : Val) :
    LocEnv (dropLoc L [x]) ((x, w) :: ρ) := by
  intro g Γd ps body hm
  simp only [dropLoc, List.mem_filter, List.contains_cons, List.contains_nil, Bool.or_false,
    Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hm
  obtain ⟨ρc, hc, ht⟩ := h g Γd ps body hm.1
  refine ⟨ρc, ?_, ht⟩
  rw [LcnfProof.Keq.Env.find?_cons_ne (x := x) (y := g) (by intro e; subst e; simp at hm)]
  exact hc

theorem LocEnv.bind_drop {L : List LocSig} {ρ : Env} (h : LocEnv L ρ) (ps : List FVarId)
    (vs : List Val) : LocEnv (dropLoc L ps) (bindParams ρ ps vs) := by
  intro g Γd qs body hm
  simp only [dropLoc, List.mem_filter, Bool.not_eq_true'] at hm
  have hnp : g ∉ ps := by simpa using hm.2
  obtain ⟨ρc, hc, ht⟩ := h g Γd qs body hm.1
  refine ⟨ρc, ?_, ht⟩
  unfold Env.find? bindParams
  rw [lk_bind_notin ps vs ρ hnp]
  exact hc

/-- The parameters of a local function bound to values of their types, over the environment of
its closure. -/
theorem tyEnv_paramTysR {ps : List FVarId} {pts : List (Option RTy)} {ws : List Val}
    {Γd : List (FVarId × RTy)} {ρc : Env}
    (hnd : ps.Nodup) (hl : ps.length = pts.length) (ha : ArgsTy pts ws) (hd : TyEnv Γd ρc) :
    TyEnv (paramTys ps pts ++ dropVars Γd ps) (bindParams ρc ps ws) := by
  refine TyEnv.append ?_ (tyEnv_dropVars hd ps ws)
  intro q t hq
  unfold paramTys at hq
  obtain ⟨⟨q', o⟩, hmem, hqo⟩ := List.mem_filterMap.mp hq
  cases o with
  | none => simp at hqo
  | some u =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hqo
    obtain ⟨rfl, rfl⟩ := hqo
    obtain ⟨j, hj, hjz⟩ := List.getElem_of_mem hmem
    have hjp : j < ps.length := by simp at hj; omega
    have hjm : j < pts.length := by simp at hj; omega
    have hjw : j < ws.length := by rw [ha.1]; exact hjm
    have hz2 : (ps.zip pts)[j] = (ps[j]'hjp, pts[j]'hjm) := List.getElem_zip
    rw [hjz] at hz2
    simp only [Prod.mk.injEq] at hz2
    refine ⟨ws[j], ?_, ha.2 j _ ws[j] (by rw [List.getElem?_eq_getElem hjm, ← hz2.2])
      (by simp [hjw])⟩
    unfold Env.find? bindParams
    rw [lk_bind_mem ps ws ρc hnd j _ ws[j] (by rw [List.getElem?_eq_getElem hjp, hz2.1])
      (by simp [hjw])]

theorem letLoc_spec {L : List LocSig} {v : LetValue .pure} {Γd : List (FVarId × RTy)}
    {ps : List FVarId} {body : Code .pure} {args : Array (Arg .pure)}
    (h : letLoc L v = some (Γd, ps, body, args)) :
    ∃ g, v = .fvar g args ∧ (g, Γd, ps, body) ∈ L := by
  cases v with
  | fvar g as =>
    simp only [letLoc, Option.map_eq_some_iff] at h
    obtain ⟨⟨g', Γd', ps', body'⟩, hf, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    obtain ⟨hm, hg⟩ := locFind_mem hf
    simp only at hg
    subst hg
    exact ⟨g', rfl, hm⟩
  | _ => simp [letLoc] at h

/-- The type of `x` found in `Γ` is a type of `x` in `Γ`. -/
theorem find_ty_mem {Γ : List (FVarId × RTy)} {x : FVarId} {t : RTy}
    (h : (Γ.find? (·.1 == x)).map (·.2) = some t) : (x, t) ∈ Γ := by
  cases hf : Γ.find? (·.1 == x) with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hf
    have hn : e.1 = x := by simpa using List.find?_some hf
    obtain ⟨e1, e2⟩ := e
    simp only at hn h
    subst hn h
    exact hm

theorem argTys_spec {Γ : List (FVarId × RTy)} {ρ : Env} {args : Array (Arg .pure)}
    {vs : List Val} (hG : TyEnv Γ ρ) (hv : argVals ρ args = .ok vs) : ArgsTy (argTys Γ args) vs := by
  unfold argVals at hv
  obtain ⟨hl, hj⟩ := argVals_spec hv
  refine ⟨by rw [hl, argTys, List.length_map], fun j t w hp hw => ?_⟩
  unfold argTys at hp
  rw [List.getElem?_map] at hp
  cases ha : args.toList[j]? with
  | none => rw [ha] at hp; cases hp
  | some a =>
    rw [ha] at hp
    cases a with
    | fvar x =>
      simp only [Option.map_some, Option.some.injEq] at hp
      obtain ⟨w0, hw0, ht⟩ := hG x t (find_ty_mem hp)
      have := hj j x w ha hw
      rw [this] at hw0; cases hw0; exact ht
    | _ => simp at hp

theorem altTy_ctor {P : Prog} {Γ : List (FVarId × RTy)} {ρ : Env} (hG : TyEnv Γ ρ) {x : FVarId}
    {k : Name} {args : List Val} {np nf : Nat} (hx : ρ.find? x = some (.ctor k args))
    (hpc : P.ctor? k = some (np, nf)) (ps : List FVarId) :
    TyEnv (altTy P Γ x k ps) (bindParams ρ ps (args.drop np)) := by
  unfold altTy
  cases hf : (Γ.find? (·.1 == x)).map (·.2) with
  | none => exact tyEnv_dropVars hG ps _
  | some t =>
    obtain ⟨w, hw, hwt⟩ := hG x t (find_ty_mem hf)
    rw [hx] at hw; cases hw
    simp only
    split
    · rename_i htn
      simp only [beq_iff_eq] at htn
      subst htn
      cases hwt
    · split
      · rename_i np' fts hft
        split
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          obtain ⟨⟨hl, hnd⟩, hpc'⟩ := hc
          rw [hpc] at hpc'
          simp only [Option.some.injEq, Prod.mk.injEq] at hpc'
          obtain ⟨rfl, -⟩ := hpc'
          exact TyEnv.append (TyEnv.fields hwt hft hnd hl ρ) (tyEnv_dropVars hG ps _)
        · exact tyEnv_dropVars hG ps _
      · exact tyEnv_dropVars hG ps _

theorem altTy_zero {P : Prog} {Γ : List (FVarId × RTy)} {ρ : Env} (hG : TyEnv Γ ρ) {x : FVarId}
    (hx : ρ.find? x = some (.nat 0)) (ps : List FVarId) : TyEnv (altTy P Γ x ``Nat.zero ps) ρ := by
  unfold altTy
  cases hf : (Γ.find? (·.1 == x)).map (·.2) with
  | none => exact hG.mono dropVars_sub
  | some t =>
    obtain ⟨w, hw, hwt⟩ := hG x t (find_ty_mem hf)
    rw [hx] at hw; cases hw
    cases hwt
    simp only [beq_self_eq_true, if_true]
    refine hG.mono fun qt hq => ?_
    simp only [List.mem_append] at hq
    rcases hq with hq | hq
    · simp at hq
    · exact dropVars_sub qt hq

theorem altTy_succ {P : Prog} {Γ : List (FVarId × RTy)} {ρ : Env} (hG : TyEnv Γ ρ) {x : FVarId}
    {m : Nat} (hx : ρ.find? x = some (.nat (m + 1))) (ps : List FVarId) :
    TyEnv (altTy P Γ x ``Nat.succ ps) (bindParams ρ ps [.nat m]) := by
  unfold altTy
  cases hf : (Γ.find? (·.1 == x)).map (·.2) with
  | none => exact tyEnv_dropVars hG ps _
  | some t =>
    obtain ⟨w, hw, hwt⟩ := hG x t (find_ty_mem hf)
    rw [hx] at hw; cases hw
    cases hwt
    simp only [beq_self_eq_true, if_true]
    refine TyEnv.append ?_ (tyEnv_dropVars hG ps _)
    split
    · rename_i y
      intro q t hq
      simp only [List.mem_singleton, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      exact ⟨.nat m, by simp [Env.find?, bindParams], .nat m⟩
    · exact TyEnv.nil _

theorem altTy_erased {P : Prog} {Γ : List (FVarId × RTy)} {ρ : Env} (hG : TyEnv Γ ρ)
    {x : FVarId} (hx : ρ.find? x = some .erased) (k : Name) (ps : List FVarId) (vs : List Val) :
    TyEnv (altTy P Γ x k ps) (bindParams ρ ps vs) := by
  unfold altTy
  cases hf : (Γ.find? (·.1 == x)).map (·.2) with
  | none => exact tyEnv_dropVars hG ps _
  | some t =>
    obtain ⟨w, hw, hwt⟩ := hG x t (find_ty_mem hf)
    rw [hx] at hw; cases hw
    cases hwt
    exact tyEnv_dropVars hG ps _

section
variable {P : Prog} {T : TSig} {F : Nat}
  (hz : P.ctor? ``Nat.zero = some (0, 0))
  (hs : ∀ w0 k w, constApp P k ``Nat.succ [w0] = .ok w → ∃ n, w0 = .nat n ∧ w = .nat (n + 1))
include hz hs

theorem letTy_sound {n : Nat}
    (ih : ∀ m < n, ∀ g pts rt ws w, tsigFind T g = some (pts, rt) → ArgsTy pts ws →
      constApp P m g ws = .ok w → HasTy rt w)
    {ρ : Env} {Γ : List (FVarId × RTy)} {v : LetValue .pure} {u : RTy} {w : Val}
    (hb : letTyB P T Γ v u = true) (hG : TyEnv Γ ρ) (h : evalLet P n ρ v = .ok w) :
    HasTy u w := by
  cases n with
  | zero => simp [evalLet] at h
  | succ n =>
    cases v with
    | lit l =>
      cases l with
      | nat k =>
        simp only [letTyB, beq_iff_eq] at hb
        subst hb
        simp only [evalLet] at h
        injection h with h
        subst h
        exact .nat k
      | _ => simp [letTyB] at hb
    | const c us args hp =>
      rw [evalLet_const] at h
      cases hav : argVals ρ args with
      | stuck => rw [hav] at h; cases h
      | timeout => rw [hav] at h; cases h
      | «ok» vs =>
        rw [hav] at h
        change constApp P n c vs = .ok w at h
        unfold argVals at hav
        obtain ⟨hl, hj⟩ := argVals_spec hav
        have hvl : vs.length = args.size := by rw [hl, Array.length_toList]
        simp only [letTyB] at hb
        rw [← hvl] at hb
        refine appTy_sound hz hs
          (fun pts rt hf ha h => ih n (Nat.lt_succ_self n) c pts rt vs w hf ha h) hb ?_ h
        intro j t w' hc hw'
        cases ha : args[j]? with
        | none => rw [ha] at hc; cases hc
        | some a =>
          rw [ha] at hc
          cases a with
          | fvar x =>
            obtain ⟨w0, hw0, ht⟩ := hG x t (varTy_mem hc)
            have := hj j x w' (by rw [Array.getElem?_toList]; exact ha) hw'
            rw [this] at hw0; cases hw0; exact ht
          | _ => cases hc
    | fvar x args =>
      simp only [letTyB, Bool.and_eq_true] at hb
      obtain ⟨hae, hxt⟩ := hb
      have ha0 : args = #[] := by simpa using hae
      subst ha0
      obtain ⟨w0, hw0, ht⟩ := hG x u (varTy_mem hxt)
      simp only [evalLet] at h
      cases hav : argVals ρ #[] with
      | stuck => rw [hav] at h; cases h
      | timeout => rw [hav] at h; cases h
      | «ok» vs =>
        have hvs : vs = [] := by
          unfold argVals at hav
          have := (argVals_spec hav).1
          simpa using this
        subst hvs
        rw [hav, hw0] at h
        change applyVal P n w0 [] = .ok w at h
        cases n with
        | zero => simp [applyVal] at h
        | succ n => simp only [applyVal] at h; injection h with h; subst h; exact ht
    | _ => simp [letTyB] at hb

variable (hsig : tsigOKB P T F = true)
include hsig

theorem ty_main : ∀ n,
    (∀ f ρ Γ L code t w, retTyB P T f Γ L code t = true → TyEnv Γ ρ → LocEnv L ρ →
      evalCode P n ρ code = .ok w → HasTy t w) ∧
    (∀ g pts rt ws w, tsigFind T g = some (pts, rt) → ArgsTy pts ws →
      constApp P n g ws = .ok w → HasTy rt w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hcode : ∀ f ρ Γ L code t w, retTyB P T f Γ L code t = true → TyEnv Γ ρ → LocEnv L ρ →
        evalCode P n ρ code = .ok w → HasTy t w := by
      intro f ρ Γ L code t w hb hG hL h
      induction f generalizing n ρ Γ L code w with
      | zero => simp [retTyB] at hb
      | succ f ihf =>
        cases n with
        | zero => simp [evalCode] at h
        | succ n =>
          cases code with
          | «return» x =>
            simp only [retTyB] at hb
            simp only [evalCode] at h
            obtain ⟨w', hw', ht⟩ := hG x t (varTy_mem hb)
            rw [hw'] at h; simp only [Res.ofOption] at h; cases h; exact ht
          | «let» d k =>
            simp only [retTyB] at hb
            simp only [evalCode] at h
            cases hl : evalLet P n ρ d.value with
            | stuck => rw [hl] at h; cases h
            | timeout => rw [hl] at h; cases h
            | «ok» v =>
              rw [hl] at h
              change evalCode P n ((d.fvarId, v) :: ρ) k = .ok w at h
              cases hll : letLoc L d.value with
              | none =>
                simp only [hll] at hb
                refine ihf n (fun m hm => ih m (by omega)) _ _ _ _ _ hb
                  (tyEnv_letCtx hG d.fvarId v _ fun u hu => ?_) (hL.cons_drop _ _) h
                unfold letOTy at hu
                split at hu
                · split at hu
                  · rename_i hlt
                    cases hu
                    exact letTy_sound hz hs (fun m hm => (ih m (by omega)).2) hlt hG hl
                  · cases hu
                · cases hu
              | some e =>
                obtain ⟨Γd, ps, body, args⟩ := e
                simp only [hll] at hb
                obtain ⟨g, hv, hm⟩ := letLoc_spec hll
                obtain ⟨ρc, hc, hTd⟩ := hL g Γd ps body hm
                rw [hv] at hl
                cases n with
                | zero => simp [evalLet] at hl
                | succ n =>
                  simp only [evalLet] at hl
                  cases hav : argVals ρ args with
                  | stuck => rw [hav] at hl; cases hl
                  | timeout => rw [hav] at hl; cases hl
                  | «ok» vs =>
                    rw [hav, hc] at hl
                    change applyVal P n (.clo ρc ps body) vs = .ok v at hl
                    split at hb
                    · -- an alias of the local function
                      rename_i hae
                      have hvs : vs = [] := by
                        unfold argVals at hav
                        have := (argVals_spec hav).1
                        rw [Array.length_toList, Array.isEmpty_iff.mp hae] at this
                        simpa using this
                      subst hvs
                      have hvc : v = .clo ρc ps body := by
                        cases n with
                        | zero => simp [applyVal] at hl
                        | succ n => simp only [applyVal] at hl; injection hl with hl; exact hl.symm
                      subst hvc
                      refine ihf (n + 1) (fun m hm => ih m (by omega)) _ _ _ _ _ hb
                        (by simpa [bindParams] using tyEnv_dropVars hG [d.fvarId] [.clo ρc ps body])
                        ?_ h
                      intro g' Γd' ps' body' hm'
                      rcases List.mem_cons.mp hm' with he | hm'
                      · simp only [Prod.mk.injEq] at he
                        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
                        exact ⟨ρc, LcnfProof.Keq.Env.find?_cons_eq, hTd⟩
                      · exact hL.cons_drop _ _ g' Γd' ps' body' hm'
                    · -- a call of the local function with all its arguments
                      rename_i hne
                      split at hb
                      · rename_i u hu
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
                        obtain ⟨⟨⟨hpl, hnd⟩, hbody⟩, hk⟩ := hb
                        have hA := argTys_spec hG hav
                        have hpl' : ps.length = (argTys Γ args).length := by
                          rw [argTys, List.length_map]; simpa using hpl
                        have hvl : vs.length = ps.length := by rw [hA.1, hpl']
                        have hvty : HasTy u v := by
                          cases n with
                          | zero => simp [applyVal] at hl
                          | succ n =>
                            cases vs with
                            | nil =>
                              exfalso
                              unfold argVals at hav
                              have := (argVals_spec hav).1
                              simp only [List.length_nil, Array.length_toList] at this
                              apply hne
                              rw [Array.isEmpty_iff]
                              exact Array.eq_empty_of_size_eq_zero this.symm
                            | cons v0 vs' =>
                              simp only [applyVal] at hl
                              have hlt : ¬ (v0 :: vs').length < ps.length := by omega
                              simp only [hlt, ↓reduceIte] at hl
                              cases hr : evalCode P n (bindParams ρc ps ((v0 :: vs').take ps.length)) body with
                              | stuck => rw [hr] at hl; cases hl
                              | timeout => rw [hr] at hl; cases hl
                              | «ok» r =>
                                rw [hr] at hl
                                change applyVal P n r ((v0 :: vs').drop ps.length) = .ok v at hl
                                have hdrop : (v0 :: vs').drop ps.length = [] := by
                                  rw [List.drop_eq_nil_iff]; omega
                                rw [hdrop] at hl
                                cases n with
                                | zero => simp [applyVal] at hl
                                | succ n =>
                                  simp only [applyVal] at hl
                                  injection hl with hl
                                  subst hl
                                  have htake : (v0 :: vs').take ps.length = v0 :: vs' := by
                                    rw [List.take_eq_self_iff]; omega
                                  rw [htake] at hr
                                  exact (ih (n + 1) (by omega)).1 _ _ _ _ body u r hbody
                                    (tyEnv_paramTysR hnd hpl' hA hTd) (LocEnv.nil _) hr
                        refine ihf (n + 1) (fun m hm => ih m (by omega)) _ _ _ _ _ hk
                          (tyEnv_letCtx hG d.fvarId v _ fun u' hu' => by cases hu'; exact hvty)
                          (hL.cons_drop _ _) h
                      · cases hb
          | cases cs =>
            simp only [retTyB, List.all_eq_true] at hb
            have ihn := fun m (hm : m < n) => ih m (by omega)
            simp only [evalCode] at h
            cases hd : ρ.find? cs.discr with
            | none => rw [hd] at h; cases h
            | some dv =>
              rw [hd] at h
              cases dv with
              | ctor ctor args =>
                simp only at h
                cases ha : LcnfProof.altFor cs.alts.toList ctor with
                | none => rw [ha] at h; cases h
                | some pc =>
                  obtain ⟨ps, code⟩ := pc
                  cases hpc : P.ctor? ctor with
                  | none => rw [ha, hpc] at h; cases h
                  | some npf =>
                    obtain ⟨np, nf⟩ := npf
                    rw [ha, hpc] at h
                    simp only at h
                    rw [evalCode_cases_bind] at h
                    rcases altFor_mem' ha with ⟨ps', info, hm, rfl⟩ | ⟨hm, rfl⟩
                    · have hb' := hb _ hm
                      simp only at hb'
                      exact ihf n ihn _ _ _ _ _ hb' (altTy_ctor hG hd hpc _) (hL.bind_drop _ _) h
                    · have hb' := hb _ hm
                      simp only at hb'
                      refine ihf n ihn _ _ _ _ _ hb' ?_ (by simpa [bindParams] using hL) h
                      simpa [bindParams] using hG
              | nat m =>
                cases m with
                | zero =>
                  simp only at h
                  cases ha : LcnfProof.altFor cs.alts.toList ``Nat.zero with
                  | none => rw [ha] at h; cases h
                  | some pc =>
                    obtain ⟨ps, code⟩ := pc
                    rw [ha] at h
                    simp only at h
                    rcases altFor_mem' ha with ⟨ps', info, hm, rfl⟩ | ⟨hm, rfl⟩
                    · have hb' := hb _ hm
                      simp only at hb'
                      exact ihf n ihn _ _ _ _ _ hb' (altTy_zero hG hd _) (hL.drop _) h
                    · exact ihf n ihn _ _ _ _ _ (hb _ hm) hG hL h
                | succ m =>
                  simp only at h
                  cases ha : LcnfProof.altFor cs.alts.toList ``Nat.succ with
                  | none => rw [ha] at h; cases h
                  | some pc =>
                    obtain ⟨ps, code⟩ := pc
                    rw [ha] at h
                    simp only at h
                    rcases altFor_mem' ha with ⟨ps', info, hm, rfl⟩ | ⟨hm, rfl⟩
                    · have hb' := hb _ hm
                      simp only at hb'
                      exact ihf n ihn _ _ _ _ _ hb' (altTy_succ hG hd _) (hL.bind_drop _ _) h
                    · have hb' := hb _ hm
                      simp only at hb'
                      refine ihf n ihn _ _ _ _ _ hb' ?_ (by simpa [bindParams] using hL) h
                      simpa [bindParams] using hG
              | erased =>
                simp only at h
                cases ha : onlyAlt cs.alts.toList with
                | none => rw [ha] at h; cases h
                | some pc =>
                  obtain ⟨ps, code⟩ := pc
                  rw [ha] at h
                  simp only at h
                  rcases onlyAlt_mem ha with ⟨k', ps', info, hal, rfl⟩ | ⟨hal, rfl⟩
                  · have hb' := hb (.alt k' ps' code info) (by rw [hal]; simp)
                    simp only at hb'
                    exact ihf n ihn _ _ _ _ _ hb' (altTy_erased hG hd _ _ _) (hL.bind_drop _ _) h
                  · have hb' := hb (.default code) (by rw [hal]; simp)
                    simp only at hb'
                    refine ihf n ihn _ _ _ _ _ hb' ?_ (by simpa [bindParams] using hL) h
                    simpa [bindParams] using hG
              | _ => simp only at h; cases h
          | «fun» d k hp =>
            simp only [retTyB] at hb
            simp only [evalCode] at h
            refine ihf n (fun m hm => ih m (by omega)) _ _ _ _ _ hb
              (by simpa [bindParams] using
                tyEnv_dropVars hG [d.fvarId] [.clo ρ (funParams d) d.value]) ?_ h
            intro g' Γd' ps' body' hm'
            rcases List.mem_cons.mp hm' with he | hm'
            · simp only [Prod.mk.injEq] at he
              obtain ⟨rfl, rfl, rfl, rfl⟩ := he
              exact ⟨ρ, LcnfProof.Keq.Env.find?_cons_eq, hG⟩
            · exact hL.cons_drop _ _ g' Γd' ps' body' hm'
          | _ => simp [retTyB] at hb
    refine ⟨hcode, ?_⟩
    intro g pts rt ws w hg hm h
    obtain ⟨d, body, hc, hd, hv, hsz, hpos, hnd, hb⟩ := tsigOK_spec hsig hg
    unfold constApp at h
    rw [hc, hd] at h
    simp only [hv] at h
    have hne : d.params.isEmpty = false := by
      cases hpe : d.params.isEmpty
      · rfl
      · simp only [Array.isEmpty_iff] at hpe
        rw [hpe] at hsz; simp at hsz; omega
    rw [hne] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases n with
    | zero => simp [applyVal] at h
    | succ n =>
      have hwl : ws.length = d.params.size := by rw [hm.1, hsz]
      cases ws with
      | nil => simp at hwl; omega
      | cons w0 ws' =>
        simp only [applyVal, List.nil_append, hd, hv] at h
        have hlt : ¬ (w0 :: ws').length < d.params.size := by omega
        simp only [hlt, ↓reduceIte] at h
        cases hr : evalCode P n (bindParams [] (declParams d) ((w0 :: ws').take d.params.size)) body with
        | stuck => rw [hr] at h; cases h
        | timeout => rw [hr] at h; cases h
        | «ok» r =>
          rw [hr] at h
          have hdrop : (w0 :: ws').drop d.params.size = [] := by
            rw [List.drop_eq_nil_iff]; omega
          change applyVal P n r ((w0 :: ws').drop d.params.size) = .ok w at h
          rw [hdrop] at h
          cases n with
          | zero => simp [applyVal] at h
          | succ n =>
            simp only [applyVal] at h
            injection h with h
            subst h
            have htake : (w0 :: ws').take d.params.size = w0 :: ws' := by
              rw [List.take_eq_self_iff]; omega
            rw [htake] at hr
            have hpl : (declParams d).length = pts.length := by
              simp [declParams, hsz]
            exact (ih (n + 1) (by omega)).1 F _ _ [] body rt r hb
              (tyEnv_paramTys hnd hpl hm) (LocEnv.nil _) hr

/-- **A call of a declaration of the typed signature on values of its parameter types returns a
value of its result type.** -/
theorem ty_call {g : Name} {pts : List (Option RTy)} {rt : RTy} {ws : List Val} {w : Val} {n : Nat}
    (hg : tsigFind T g = some (pts, rt)) (hm : ArgsTy pts ws) (h : constApp P n g ws = .ok w) :
    HasTy rt w :=
  (ty_main hz hs hsig n).2 g pts rt ws w hg hm h

end

/-! ## Constructor wrappers -/

/-- For a declaration whose code is `let x := C args; return x` (a constructor wrapper with
parameters, `instOfNatNat n := OfNat.mk _ n n` at the `init` stage): the index of the parameter
that the field `i` of the constructor holds, and the number of parameters. -/
def wrapField (P : Prog) (g : Name) (i : Nat) : Option (Nat × Nat) :=
  match P.ctor? g, P.decl? g with
  | none, some dg =>
    match dg.value with
    | .code (.let ld (.return x)) =>
      match ld.value with
      | .const c _ args _ =>
        if x == ld.fvarId && c != ``Nat.zero && c != ``Nat.succ && 0 < dg.params.size &&
            decide (declParams dg).Nodup then
          match P.ctor? c with
          | some (np, nf) =>
            if args.size == np + nf then
              match args[np + i]? with
              | some (.fvar p) => ((declParams dg).idxOf? p).map (·, dg.params.size)
              | _ => none
            else none
          | none => none
        else none
      | _ => none
    | _ => none
  | _, _ => none

/-- The field `i` of the result of a constructor wrapper is its argument `j`. -/
theorem wrapField_val {P : Prog} {g : Name} {i j ar : Nat} (hw : wrapField P g i = some (j, ar))
    {n : Nat} {ws : List Val} {c' : Name} {args' : List Val} {np' nf' : Nat} {v : Val}
    (hl : ws.length = ar) (hc : constApp P n g ws = .ok (.ctor c' args'))
    (hpc : P.ctor? c' = some (np', nf')) (ha : args'[np' + i]? = some v) : ws[j]? = some v := by
  unfold wrapField at hw
  split at hw
  · rename_i dg hcg hdg
    split at hw
    · rename_i ld x hv
      split at hw
      · rename_i c us args hp hld
        split at hw
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hcond
          obtain ⟨⟨⟨⟨hx, hz⟩, hs⟩, hpos⟩, hnd⟩ := hcond
          split at hw
          · rename_i np nf hpcc
            split at hw
            · rename_i hsz
              split at hw
              · rename_i p hap
                obtain ⟨j', hj', he⟩ := Option.map_eq_some_iff.mp hw
                simp only [Prod.mk.injEq] at he
                obtain ⟨rfl, rfl⟩ := he
                -- the run of the wrapper
                unfold constApp at hc
                rw [hcg, hdg] at hc
                simp only [hv] at hc
                have hne : dg.params.isEmpty = false := by
                  cases hpe : dg.params.isEmpty
                  · rfl
                  · simp only [Array.isEmpty_iff] at hpe; rw [hpe] at hpos; simp at hpos
                rw [hne] at hc
                simp only [Bool.false_eq_true, ↓reduceIte] at hc
                cases n with
                | zero => simp [applyVal] at hc
                | succ n =>
                  cases ws with
                  | nil => simp at hl; omega
                  | cons w0 ws' =>
                    simp only [applyVal, List.nil_append, hdg, hv] at hc
                    have hlt : ¬ (w0 :: ws').length < dg.params.size := by omega
                    simp only [hlt, ↓reduceIte] at hc
                    have htake : (w0 :: ws').take dg.params.size = w0 :: ws' := by
                      rw [List.take_eq_self_iff]; omega
                    have hdrop : (w0 :: ws').drop dg.params.size = [] := by
                      rw [List.drop_eq_nil_iff]; omega
                    rw [htake, hdrop] at hc
                    cases hr : evalCode P n (bindParams [] (declParams dg) (w0 :: ws'))
                        (.let ld (.return x)) with
                    | stuck => rw [hr] at hc; cases hc
                    | timeout => rw [hr] at hc; cases hc
                    | «ok» r =>
                      rw [hr] at hc
                      change applyVal P n r [] = .ok (.ctor c' args') at hc
                      cases n with
                      | zero => simp [applyVal] at hc
                      | succ n =>
                        simp only [applyVal] at hc
                        injection hc with hc
                        subst hc
                        -- the code: a constructor and its return
                        simp only [evalCode] at hr
                        cases hl2 : evalLet P n (bindParams [] (declParams dg) (w0 :: ws'))
                            ld.value with
                        | stuck => rw [hl2] at hr; cases hr
                        | timeout => rw [hl2] at hr; cases hr
                        | «ok» u =>
                          rw [hl2] at hr
                          change evalCode P n ((ld.fvarId, u) :: _) (.return x) = .ok _ at hr
                          cases n with
                          | zero => simp [evalCode] at hr
                          | succ n =>
                            simp only [evalCode] at hr
                            rw [hx, LcnfProof.Keq.Env.find?_cons_eq] at hr
                            simp only [Res.ofOption] at hr
                            injection hr with hr
                            subst hr
                            rw [hld, evalLet_const] at hl2
                            cases hav : argVals (bindParams [] (declParams dg) (w0 :: ws')) args with
                            | stuck => rw [hav] at hl2; cases hl2
                            | timeout => rw [hav] at hl2; cases hl2
                            | «ok» vs =>
                              rw [hav] at hl2
                              change constApp P n c vs = .ok _ at hl2
                              unfold constApp at hl2
                              simp only [hpcc] at hl2
                              split at hl2
                              · simp only [mkCtor, beq_iff_eq, hz, hs, ↓reduceIte, Res.ok.injEq,
                                  Val.ctor.injEq] at hl2
                                obtain ⟨rfl, rfl⟩ := hl2
                                rw [hpcc] at hpc
                                injection hpc with hpc
                                simp only [Prod.mk.injEq] at hpc
                                obtain ⟨rfl, rfl⟩ := hpc
                                unfold argVals at hav
                                obtain ⟨-, hjv⟩ := argVals_spec hav
                                have hfp := hjv _ p v (by rw [Array.getElem?_toList]; exact hap) ha
                                have hjq : (declParams dg)[j']? = some p := by
                                  rw [List.idxOf?_eq_some_iff] at hj'
                                  exact List.getElem?_eq_some_iff.mpr ⟨hj'.1, hj'.2.1⟩
                                unfold Env.find? bindParams at hfp
                                have hwj : j' < (w0 :: ws').length := by
                                  have := (List.getElem?_eq_some_iff.mp hjq).1
                                  simp [declParams] at this; omega
                                have := lk_bind_mem (declParams dg) (w0 :: ws') [] hnd j' p
                                  (w0 :: ws')[j'] hjq (List.getElem?_eq_getElem hwj)
                                rw [this] at hfp
                                injection hfp with hfp
                                rw [List.getElem?_eq_getElem hwj, hfp]
                              · cases hl2
              · cases hw
            · cases hw
          · cases hw
        · cases hw
      · cases hw
    · cases hw
  · cases hw

/-! ## Denotations -/

/-- `RtTy`, decided (fuel `k`): a number variable, a variable of `Γ`, a literal, or an application
(`appTyB`) whose arguments pass, recursively; both sides of an `either`. -/
def tyDenK (P : Prog) (T : TSig) (N : List FVarId) (Γ : List (FVarId × RTy)) :
    Nat → Den → RTy → Bool
  | _, .var x, t => (t == .nat && N.contains x) || varTyB Γ x t
  | _, .lit (.nat _), t => t == .nat
  | _, .erased, t => t == .erased
  | k + 1, .const c ds, t => appTyB P T c t ds.length fun j u => match ds[j]? with
      | some d => tyDenK P T N Γ k d u
      | none => false
  | k + 1, .either d d', t => tyDenK P T N Γ k d t && tyDenK P T N Γ k d' t
  | k + 1, .proj _ i (.const g ds), t =>
    match wrapField P g i with
    | some (j, ar) => ds.length == ar && (match ds[j]? with
        | some d => tyDenK P T N Γ k d t
        | none => false)
    | none => false
  | _, _, _ => false

theorem rtTy_of_K {σ : EvalEnv} {P : Prog} {T : TSig} {F : Nat} (hN : NatOK σ P)
    (hsig : tsigOKB P T F = true) {N : List FVarId} {Γ : List (FVarId × RTy)} :
    ∀ (k : Nat) {d : Den} {t : RTy}, tyDenK P T N Γ k d t = true → RtTy P N Γ d t
  | k, .var x, t, h => by
    intro ρ w hne hty hdw
    cases hdw with
    | var hw =>
      have h' : (t = .nat ∧ x ∈ N) ∨ varTyB Γ x t = true := by
        cases k <;> simpa [tyDenK] using h
      rcases h' with ⟨rfl, hx⟩ | h'
      · obtain ⟨n, hn⟩ := hne x hx; rw [hn] at hw; cases hw; exact .nat n
      · obtain ⟨w', hw', ht⟩ := hty x t (varTy_mem h'); rw [hw'] at hw; cases hw; exact ht
  | k, .lit (.nat n), t, h => by
    intro ρ w hne hty hdw
    have h' : t = .nat := by cases k <;> simpa [tyDenK] using h
    subst h'
    cases hdw; exact .nat n
  | k, .erased, t, h => by
    intro ρ w hne hty hdw
    have h' : t = .erased := by cases k <;> simpa [tyDenK] using h
    subst h'
    cases hdw; exact .erased
  | k + 1, .const c ds, t, h => by
    intro ρ w hne hty hdw
    cases hdw with
    | const hdl hc =>
      simp only [tyDenK] at h
      rw [DenValL.length_eq hdl] at h
      refine appTy_sound hN.pzero hN.psucc
        (fun pts rt hf ha h => ty_call hN.pzero hN.psucc hsig hf ha h) h ?_ hc
      intro j u w' hu hw'
      cases hj : ds[j]? with
      | none => rw [hj] at hu; cases hu
      | some d =>
        rw [hj] at hu
        obtain ⟨w2, hw2, hd2⟩ := DenValL.getElem? hdl hj
        rw [hw'] at hw2; cases hw2
        exact rtTy_of_K hN hsig k hu ρ _ hne hty hd2
  | k + 1, .either d d', t, h => by
    intro ρ w hne hty hdw
    simp only [tyDenK, Bool.and_eq_true] at h
    cases hdw with
    | eitherL h1 => exact rtTy_of_K hN hsig k h.1 ρ _ hne hty h1
    | eitherR h2 => exact rtTy_of_K hN hsig k h.2 ρ _ hne hty h2
  | k + 1, .proj S i (.const g ds), t, h => by
    intro ρ w hne hty hdw
    simp only [tyDenK] at h
    split at h
    · rename_i j ar hw
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hdl, h⟩ := h
      split at h
      · rename_i d hd
        cases hdw with
        | proj h1 hpc ha =>
          cases h1 with
          | const hdv hc =>
            have hl : _ := DenValL.length_eq hdv
            have hwj := wrapField_val hw (by rw [← hl, hdl]) hc hpc ha
            obtain ⟨w2, hw2, hd2⟩ := DenValL.getElem? hdv hd
            rw [hwj] at hw2; cases hw2
            exact rtTy_of_K hN hsig k h ρ _ hne hty hd2
      · cases h
    · cases h
  | 0, .const .., _, h | 0, .either .., _, h | _, .lit (.str _), _, h
  | _, .lit (.uint8 _), _, h | _, .lit (.uint16 _), _, h | _, .lit (.uint32 _), _, h
  | _, .lit (.uint64 _), _, h | _, .lit (.usize _), _, h
  | 0, .proj .., _, h | _ + 1, .proj _ _ .erased, _, h | _ + 1, .proj _ _ (.var _), _, h
  | _ + 1, .proj _ _ (.lit _), _, h | _ + 1, .proj _ _ (.proj ..), _, h
  | _ + 1, .proj _ _ (.app ..), _, h | _ + 1, .proj _ _ (.clo ..), _, h
  | _ + 1, .proj _ _ (.either ..), _, h
  | _, .app .., _, h | _, .clo .., _, h => by simp [tyDenK] at h

/-- `RtTy`, decided with nesting depth 6. -/
def tyDenB (P : Prog) (T : TSig) (N : List FVarId) (Γ : List (FVarId × RTy)) (d : Den)
    (t : RTy) : Bool :=
  tyDenK P T N Γ 6 d t

theorem rtTy_of_B {σ : EvalEnv} {P : Prog} {T : TSig} {F : Nat} (hN : NatOK σ P)
    (hsig : tsigOKB P T F = true) {N : List FVarId} {Γ : List (FVarId × RTy)} {d : Den} {t : RTy}
    (h : tyDenB P T N Γ d t = true) : RtTy P N Γ d t :=
  rtTy_of_K hN hsig 6 h

theorem rtNat_of_rtTy {P : Prog} {N : List FVarId} {Γ : List (FVarId × RTy)} {d : Den}
    (h : RtTy P N Γ d .nat) : RtNat P N Γ d := fun ρ w hne hty hdw => by
  cases h ρ w hne hty hdw with
  | nat n => exact ⟨n, rfl⟩

/-- A type for a denotation (fuel `k`), to be checked by `tyDenB`. -/
def inferTy (T : TSig) (N : List FVarId) (Γ : List (FVarId × RTy)) : Nat → Den → Option RTy
  | _, .var x => if N.contains x then some .nat else (Γ.find? (·.1 == x)).map (·.2)
  | _, .lit (.nat _) => some .nat
  | k + 1, .const c ds =>
    if c == ``Nat.zero || c == ``Nat.succ then some .nat
    else if c == ``List.cons then
      match ds with
      | [_, d, _] => (inferTy T N Γ k d).map .list
      | _ => none
    else if c == ``Prod.mk then
      match ds with
      | [_, _, a, b] =>
        match inferTy T N Γ k a, inferTy T N Γ k b with
        | some x, some y => some (.prod x y)
        | _, _ => none
      | _ => none
    else (tsigFind T c).map (·.2)
  | k + 1, .either d _ => inferTy T N Γ k d
  | _, _ => none

/-! ## The typed signature of a program -/

/-- The candidates: the declarations with parameters whose LCNF result type has a run-time type,
with the run-time types of the LCNF types of their parameters. -/
def tsigCands (P : Prog) (names : List Name) : TSig :=
  names.filterMap fun g => match P.decl? g with
    | some d =>
      if d.params.isEmpty then none
      else (tyOfLcnf (retTypeOf d.params.size d.type)).map fun rt =>
        (g, d.params.toList.map fun p => tyOfLcnf p.type, rt)
    | none => none

/-- One round: the entries whose code has the result type assuming the signature. -/
def tsigStep (P : Prog) (F : Nat) (T : TSig) : TSig :=
  T.filter fun e => match P.ctor? e.1, P.decl? e.1 with
    | none, some d => match d.value with
      | .code body => d.params.size == e.2.1.length && 0 < e.2.1.length &&
          decide (declParams d).Nodup && retTyB P T F (paramTys (declParams d) e.2.1) [] body e.2.2
      | _ => false
    | _, _ => false

/-- The typed signature: `k` rounds from the candidates. -/
def tsigOf (P : Prog) (F : Nat) (names : List Name) : Nat → TSig
  | 0 => tsigCands P names
  | k + 1 => tsigStep P F (tsigOf P F names k)

end Front.Lcnf.Check
