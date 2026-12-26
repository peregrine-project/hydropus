import LcnfProof.Init.FunCases
import LcnfProof.Init.FunSplit
import Front.Lcnf.Check
import LcnfProof.Init.FunAppN

/-!
# A checker for code with function-typed variables

`fchk` decides `FSem` (`Init/FunParam.lean`) for A-normal code built from `return`, `let` (the
application of a function-typed variable to a data variable, a call of the declaration itself, of a
declaration of the table `tbl` whose semantics `CallSem` is known, or of a declaration whose call on
variables `VConv` relates to the kernel call), `cases` on a data variable (with the alternative that
returns the discriminant, `fsem_casesR`) and `fun` (a closure passed to a call), against a kernel term
that it splits at the arguments of δ- and pre-definition spines (`Init/FunSplit.lean`), with the
conversion steps of `chk` (`convStep`). The parts without function-typed variables are discharged by
an oracle `rec` for `VCode`/`VConv` obligations (`chk` with a table of keys). `fchk_sound`: under
the soundness of `rec` and the semantics of the table, `fchk` gives `FSem` for every binding `Φ` of
the function-typed variables with the shape `Ft`.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF EraseProof.Nest

namespace LcnfProof.Init.FunChk

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloVar LcnfProof.Init.FunParam
  LcnfProof.Init.FunRec LcnfProof.Init.FunCall LcnfProof.Init.FunSplit Front.Lcnf.Check

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-! ## Shapes of the function-typed variables -/

/-- The variables of `Φ` with their types. -/
def shapeOf (Φ : List (FVarId × FTy × Expr)) : List (FVarId × FTy) := Φ.map fun x => (x.1, x.2.1)

/-- Equality of the types `data none` and `⇒`. -/
def ftyEq : FTy → FTy → Bool
  | .data none, .data none => true
  | .arr a b, .arr c d => ftyEq a c && ftyEq b d
  | _, _ => false

theorem ftyEq_eq : ∀ (a b : FTy), ftyEq a b = true → a = b
  | .arr a b, .arr c d, h => by
    simp only [ftyEq, Bool.and_eq_true] at h
    rw [ftyEq_eq a c h.1, ftyEq_eq b d h.2]
  | .data none, .data none, _ => rfl
  | .data (some _), b, h => by cases b <;> simp [ftyEq] at h
  | .data none, .data (some _), h => by simp [ftyEq] at h
  | .data none, .arr _ _, h | .data none, .ctor _ _, h => by simp [ftyEq] at h
  | .arr _ _, .data _, h | .arr _ _, .ctor _ _, h => by simp [ftyEq] at h
  | .ctor _ _, b, h => by cases b <;> simp [ftyEq] at h

def inFt (Ft : List (FVarId × FTy)) (y : FVarId) : Bool := Ft.any (·.1 == y)

theorem dom_shape (Φ : List (FVarId × FTy × Expr)) : dom Φ = (shapeOf Φ).map (·.1) := by
  simp [dom, shapeOf]

theorem not_dom_of {Φ : List (FVarId × FTy × Expr)} {Ft : List (FVarId × FTy)}
    (h : shapeOf Φ = Ft) {y : FVarId} (hy : inFt Ft y = false) : y ∉ dom Φ := by
  intro hm
  rw [dom_shape, h] at hm
  simp only [List.mem_map] at hm
  obtain ⟨p, hp, rfl⟩ := hm
  have : inFt Ft p.1 = true := List.any_eq_true.mpr ⟨p, hp, by simp⟩
  rw [hy] at this; cases this

/-- The kind of a variable for a parameter of kind `t`. -/
def kindB (Ft : List (FVarId × FTy)) (y : FVarId) : Option FTy → Bool
  | none => !inFt Ft y
  | some t => Ft.any fun p => p.1 == y && ftyEq p.2 t

theorem kindOK_of {Φ : List (FVarId × FTy × Expr)} {Ft : List (FVarId × FTy)}
    (h : shapeOf Φ = Ft) {y : FVarId} {t : Option FTy} (hk : kindB Ft y t = true) :
    KindOK Φ y t := by
  cases t with
  | none => exact not_dom_of h (by simpa [kindB] using hk)
  | some t =>
    simp only [kindB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨p, hp, rfl, ht⟩ := hk
    rw [← h] at hp
    simp only [shapeOf, List.mem_map] at hp
    obtain ⟨⟨f, t', lam⟩, hm, he⟩ := hp
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨lam, by rw [← ftyEq_eq _ _ ht]; exact hm⟩

/-- The kinds of a list of argument variables. -/
def kindsB (Ft : List (FVarId × FTy)) : List FVarId → List (Option FTy) → Bool
  | [], [] => true
  | y :: ys, t :: Ts => kindB Ft y t && kindsB Ft ys Ts
  | _, _ => false

theorem kindsB_spec {Φ : List (FVarId × FTy × Expr)} {Ft : List (FVarId × FTy)}
    (h : shapeOf Φ = Ft) : ∀ {ys : List FVarId} {Ts : List (Option FTy)}, kindsB Ft ys Ts = true →
    ys.length = Ts.length ∧ ∀ (i : Nat) y t, ys[i]? = some y → Ts[i]? = some t → KindOK Φ y t
  | [], [], _ => ⟨rfl, fun i y t hy => by simp at hy⟩
  | y :: ys, t :: Ts, hk => by
    simp only [kindsB, Bool.and_eq_true] at hk
    obtain ⟨hl, hi⟩ := kindsB_spec h hk.2
    refine ⟨by simp [hl], fun i y' t' hy ht => ?_⟩
    cases i with
    | zero => simp at hy ht; subst hy ht; exact kindOK_of h hk.1
    | succ i => exact hi i y' t' (by simpa using hy) (by simpa using ht)
  | [], _ :: _, hk | _ :: _, [], hk => by simp [kindsB] at hk

/-- No function-typed variable of the shape occurs. -/
def noFt (Ft : List (FVarId × FTy)) (e : Expr) : Bool := Ft.all fun p => !fvOcc p.1 e

theorem noFt_spec {Φ : List (FVarId × FTy × Expr)} {Ft : List (FVarId × FTy)} (h : shapeOf Φ = Ft)
    {e : Expr} (hn : noFt Ft e = true) : ∀ x ∈ Φ, fvOcc x.1 e = false := by
  intro x hx
  have hm : (x.1, x.2.1) ∈ Ft := by rw [← h]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
  have := List.all_eq_true.mp hn _ hm
  simpa using this

/-! ## Finding a strict subterm -/

def firstIdx (p : Expr → Bool) : List Expr → Option Nat
  | [] => none
  | a :: as => if p a then some 0 else (firstIdx p as).map (· + 1)

theorem firstIdx_spec {p : Expr → Bool} :
    ∀ {l : List Expr} {i : Nat}, firstIdx p l = some i → ∃ b, l[i]? = some b ∧ p b = true
  | [], _, h => by simp [firstIdx] at h
  | a :: as, i, h => by
    unfold firstIdx at h
    split at h
    · cases h; exact ⟨a, rfl, by assumption⟩
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      obtain ⟨b, hb, hp⟩ := firstIdx_spec hj
      exact ⟨b, by simpa using hb, hp⟩

/-- A spine of a declaration unfolded by δ (at most its λs) or with a pre-definition (exactly). -/
def spineOK (σ : EvalEnv) (g : Name) (us : List Level) (k : Nat) : Bool :=
  (match σ.unfold? g with
    | some (ci, eg) => decide (k ≤ lamArity (Pure.instLevels ci.levelParams us eg))
    | none => false) ||
  (match recHead? σ g with
    | some (_, pre) => k == lamArity pre
    | none => false)

/-- The subterm of `e` that satisfies `tgt` (`e` itself, or an argument of its spine) and `e` with
it replaced by `x`. -/
def splitFind (σ : EvalEnv) (x : FVarId) (tgt : Expr → Bool) (e : Expr) : Option (Expr × Expr) :=
  if tgt e then some (e, .fvar x) else
  match headOf e with
  | some (g, us) =>
    match firstIdx tgt (argsOf e) with
    | some i =>
      match (argsOf e)[i]? with
      | some a =>
        if spineOK σ g us (argsOf e).length && (argsOf e).all (fun b => !fvOcc x b) then
          some (a, mkAppN (.const g us) ((argsOf e).set i (.fvar x)).toArray)
        else none
      | none => none
    | none => none
  | none => none

theorem splitFind_sound {x : FVarId} {tgt : Expr → Bool} {e a e' : Expr}
    (h : splitFind σ x tgt e = some (a, e')) : tgt a = true ∧ Split σ C x a e e' := by
  unfold splitFind at h
  split at h
  · cases h; exact ⟨by assumption, split_self _ _⟩
  · split at h
    · rename_i g us hh
      split at h
      · rename_i i hi
        split at h
        · rename_i b hb
          split at h
          · rename_i hc
            cases h
            obtain ⟨b', hb', hp⟩ := firstIdx_spec hi
            rw [hb] at hb'; cases hb'
            simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not,
              Bool.not_true] at hc
            obtain ⟨hs, hx⟩ := hc
            have he := headOf_spec hh
            refine ⟨hp, ?_⟩
            unfold spineOK at hs
            simp only [Bool.or_eq_true] at hs
            rcases hs with hs | hs
            · split at hs
              · rename_i ci eg hu
                have := split_delta_arg (C := C) (us := us) hu (by simpa using hs) hb hx
                rwa [← he] at this
              · cases hs
            · split at hs
              · rename_i ci pre hr
                obtain ⟨hf, hdef, hcs, hat, -, hpre, -⟩ := recHead_sound hr
                have := split_deltaRec_arg (C := C) (us := us) hf hdef hcs hat hpre
                  (by simpa using hs) hb hx
                rwa [← he] at this
              · cases hs
          · cases h
        · cases h
      · cases h
    · cases h

/-! ## Targets -/

def appTgt (f y : FVarId) : Expr → Bool
  | .app (.fvar f') (.fvar y') => f' == f && y' == y
  | _ => false

theorem appTgt_eq {f y : FVarId} : ∀ {b : Expr}, appTgt f y b = true → b = .app (.fvar f) (.fvar y)
  | .app (.fvar f') (.fvar y'), h => by
    simp only [appTgt, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]
  | .bvar _, h | .fvar _, h | .mvar _, h | .sort _, h | .const _ _, h | .lam .., h
  | .forallE .., h | .letE .., h | .lit _, h | .mdata .., h | .proj .., h => by simp [appTgt] at h
  | .app (.bvar _) _, h | .app (.mvar _) _, h | .app (.sort _) _, h | .app (.const _ _) _, h
  | .app (.app _ _) _, h | .app (.lam ..) _, h | .app (.forallE ..) _, h | .app (.letE ..) _, h
  | .app (.lit _) _, h | .app (.mdata ..) _, h | .app (.proj ..) _, h => by simp [appTgt] at h
  | .app (.fvar _) (.bvar _), h | .app (.fvar _) (.mvar _), h | .app (.fvar _) (.sort _), h
  | .app (.fvar _) (.const _ _), h | .app (.fvar _) (.app _ _), h | .app (.fvar _) (.lam ..), h
  | .app (.fvar _) (.forallE ..), h | .app (.fvar _) (.letE ..), h | .app (.fvar _) (.lit _), h
  | .app (.fvar _) (.mdata ..), h | .app (.fvar _) (.proj ..), h => by simp [appTgt] at h

/-- The kernel target of `let r := f y₁ … yₖ`: the spine `f y₁ … yₖ`. -/
def appTgtN (f : FVarId) (ys : List FVarId) (b : Expr) : Bool :=
  exprEqB b (mkAppN (.fvar f) (ys.map Expr.fvar).toArray)

theorem appTgtN_eq {f : FVarId} {ys : List FVarId} {b : Expr} (h : appTgtN f ys b = true) :
    b = mkAppN (.fvar f) (ys.map Expr.fvar).toArray :=
  exprEqB_eq h

def varsEqB : List Expr → List FVarId → Bool
  | [], [] => true
  | .fvar a :: es, y :: ys => a == y && varsEqB es ys
  | _, _ => false

theorem varsEqB_eq : ∀ {es : List Expr} {ys : List FVarId}, varsEqB es ys = true →
    es = ys.map .fvar
  | [], [], _ => rfl
  | .fvar a :: es, y :: ys, h => by
    simp only [varsEqB, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, varsEqB_eq h.2]; rfl
  | [], _ :: _, h => by simp [varsEqB] at h
  | e :: es, [], h => by cases e <;> simp [varsEqB] at h
  | .bvar _ :: _, _ :: _, h | .mvar _ :: _, _ :: _, h | .sort _ :: _, _ :: _, h
  | .const _ _ :: _, _ :: _, h | .app _ _ :: _, _ :: _, h | .lam .. :: _, _ :: _, h
  | .forallE .. :: _, _ :: _, h | .letE .. :: _, _ :: _, h | .lit _ :: _, _ :: _, h
  | .mdata .. :: _, _ :: _, h | .proj .. :: _, _ :: _, h => by simp [varsEqB] at h

/-- A call of `g` on the variables `ys` (any levels). -/
def callTgt (g : Name) (ys : List FVarId) (b : Expr) : Bool :=
  match headOf b with
  | some (g', _) => g' == g && varsEqB (argsOf b) ys
  | none => false

theorem callTgt_eq {g : Name} {ys : List FVarId} {b : Expr} (h : callTgt g ys b = true) :
    ∃ us, headOf b = some (g, us) ∧ b = mkAppN (.const g us) (ys.map Expr.fvar).toArray := by
  unfold callTgt at h
  split at h
  · rename_i g' us hh
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hv⟩ := h
    refine ⟨us, hh, ?_⟩
    have := headOf_spec hh
    rw [varsEqB_eq hv] at this
    exact this
  · cases h

/-- The first λ. -/
def isLamB : Expr → Bool
  | .lam .. => true
  | _ => false

theorem isLam_of {b : Expr} (h : isLamB b = true) : IsLam b := by
  cases b <;> simp [isLamB] at h
  exact ⟨_, _, _, _, rfl⟩

/-! ## Side conditions -/

theorem argVars?_spec {args : Array (Arg .pure)} {ys : List FVarId}
    (h : Init.argVars? args = some ys) : args.toList = ys.map Arg.fvar := by
  unfold Init.argVars? at h
  generalize args.toList = l at h
  induction l generalizing ys with
  | nil => simp at h; subst h; rfl
  | cons a l ih =>
    cases a with
    | fvar x =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨x', hx', ys', hys', rfl⟩ := h
      cases hx'
      rw [ih hys']; rfl
    | erased => simp at h
    | type _ _ => simp at h

def isBox : LBTerm → Bool
  | .box => true
  | _ => false

theorem isBox_eq {t : LBTerm} (h : isBox t = true) : t = .box := by
  cases t <;> simp [isBox] at h ⊢

/-- The term is the constructor `k` applied to `np` closed fixed parameters that erase to `□`. -/
def nullary0 (σ : EvalEnv) (k : Name) (np : Nat) (m : Expr) : Bool :=
  match headOf m with
  | some (k', _) =>
    k' == k && (σ.casesOn? k).isNone && (argsOf m).length == np && noFV m &&
      (argsOf m).all fun a => fixedB σ a && isBox (srcErase σ a [])
  | none => false

theorem nullary0_eval {k : Name} {cv : ConstructorVal} {m v : Expr}
    (hk : findDecl σ.decls k = some (.ctorInfo cv)) (hf : cv.numFields = 0)
    (h : nullary0 σ k cv.numParams m = true) (hv : SrcEval σ C m v) :
    ∃ (us : List Level) (ps : List Expr), v = mkAppN (.const k us) ps.toArray ∧
      ps.length = cv.numParams ∧ ∀ a ∈ ps, srcErase σ a [] = .box := by
  unfold nullary0 at h
  split at h
  · rename_i k' us hh
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨rfl, hcs⟩, hl⟩, -⟩, hargs⟩ := h
    have he := headOf_spec hh
    rw [he] at hv
    obtain ⟨vs, hvl, hvs, rfl⟩ := srcEval_ctor_inv hk hcs (by rw [hl, hf]; rfl) hv
    have hvs' : vs = argsOf m := by
      apply List.ext_getElem?
      intro j
      cases ha : (argsOf m)[j]? with
      | none =>
        have : (argsOf m).length ≤ j := List.getElem?_eq_none_iff.mp ha
        exact List.getElem?_eq_none_iff.mpr (by omega)
      | some a =>
        obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp ha
        have hjv : j < vs.length := by omega
        have h1 := hvs j a vs[j] ha (by simp [hjv])
        have hfa := (hargs a (List.mem_of_getElem? ha)).1
        have hfix := fixedArg_of_B (C := C) hfa [] (fun _ _ h => by simp [sfind] at h)
        rw [substF_nil] at hfix
        rw [List.getElem?_eq_getElem hjv, hfix vs[j] h1]
    subst hvs'
    exact ⟨us, argsOf m, rfl, by simpa using hl, fun a ha => isBox_eq (hargs a ha).2⟩
  · cases h

theorem noFV_of_nullary0 {k : Name} {np : Nat} {m : Expr} (h : nullary0 σ k np m = true) :
    noFV m = true := by
  unfold nullary0 at h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact h.1.2
  · cases h

/-- No bound variable and no binder. -/
def bvFree : Expr → Bool
  | .const .. | .sort _ | .fvar _ | .lit _ => true
  | .app f a => bvFree f && bvFree a
  | _ => false

theorem inst_bvFree : ∀ {e : Expr}, bvFree e = true → ∀ (a : Expr) (d : Nat), e.instantiate1' a d = e
  | .const .., _, _, _ | .sort _, _, _, _ | .fvar _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f x, h, a, d => by
    simp only [bvFree, Bool.and_eq_true] at h
    show Expr.app (f.instantiate1' a d) (x.instantiate1' a d) = _
    rw [inst_bvFree h.1, inst_bvFree h.2]
  | .bvar _, h, _, _ | .mvar _, h, _, _ | .lam .., h, _, _ | .forallE .., h, _, _
  | .letE .., h, _, _ | .mdata .., h, _, _ | .proj .., h, _, _ => by simp [bvFree] at h

/-- The minor premise: `nullary0`, or a β-redex whose body is (the matcher's alternative
`(fun _ => c ps) ()`). -/
def nullaryB (σ : EvalEnv) (k : Name) (np : Nat) : Expr → Bool
  | .app (.lam _ _ b _) _ => bvFree b && nullary0 σ k np b
  | m => nullary0 σ k np m

theorem nullaryVal_of {k : Name} {cv : ConstructorVal} {minor : Expr}
    (hk : findDecl σ.decls k = some (.ctorInfo cv)) (hf : cv.numFields = 0)
    (h : nullaryB σ k cv.numParams minor = true) : NullaryVal σ C k cv.numParams minor := by
  intro θ v hv
  have hclosed : ∀ m, nullary0 σ k cv.numParams m = true → ∀ j, substF θ j m = m := fun m hm j =>
    (substF_ext m j fun q hq => by
      rw [fvOcc_of_noFV m (noFV_of_nullary0 hm) q] at hq; cases hq).trans (substF_nil m j)
  cases minor
  case app f a =>
    cases f
    case lam n T b bi =>
      simp only [nullaryB, Bool.and_eq_true] at h
      obtain ⟨hbv, h0⟩ := h
      simp only [substF] at hv
      rw [hclosed b h0 1] at hv
      obtain ⟨s', -, hb⟩ := srcEval_app_lam_inv hv
      rw [inst_bvFree hbv] at hb
      exact nullary0_eval hk hf h0 hb
    all_goals
      simp only [nullaryB] at h
      exact nullary0_eval hk hf h (by rwa [hclosed _ h 0] at hv)
  all_goals
    simp only [nullaryB] at h
    exact nullary0_eval hk hf h (by rwa [hclosed _ h 0] at hv)

def retB (code : Code .pure) (x : FVarId) : Bool :=
  match code with
  | .return y => y == x
  | _ => false

theorem retB_eq {code : Code .pure} {x : FVarId} (h : retB code x = true) : code = .return x := by
  cases code <;> simp [retB] at h
  rw [h]

/-! ## The checker -/

/-- The declaration being checked, if recursive (its name, levels, kinds of parameters, decreasing
parameter), and the table of declarations whose semantics is known. -/
structure FCtx where
  self : Option (Name × List Level × List (Option FTy) × Nat)
  tbl : List (Name × List Level × List (Option FTy))

/-- The hypothesis on the calls of the declaration to itself. -/
def FCtx.H (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (ctx : FCtx) : Nat → Prop :=
  match ctx.self with
  | some (g, us, Ts, i) => fun B =>
    CallSem σ C P g us Ts (fun as => ∃ a, as[i]? = some a ∧ Total.vsz a < B)
  | none => fun _ => True

/-- Distinct variables for the call of a declaration on variables. -/
def canon (k : Nat) : List FVarId := (List.range k).map fun i => ⟨Name.mkNum `_fchk i⟩

theorem canon_length (k : Nat) : (canon k).length = k := by simp [canon]

theorem canon_nodup (k : Nat) : (canon k).Nodup := by
  unfold canon
  refine List.Nodup.map (fun a b h => ?_) List.nodup_range
  simp only [FVarId.mk.injEq] at h
  simpa [Name.mkNum] using h

/-- The source of the semantics of a call: the declaration itself on a smaller decreasing argument,
a declaration of the table, or a callee whose call on variables `rec` relates. -/
def callSrc (rec : Q → Bool) (ctx : FCtx) (Ft : List (FVarId × FTy)) (R : RCtx) (g : Name)
    (us : List Level) (ys : List FVarId) : Bool :=
  (match ctx.self with
    | some (g0, us0, Ts0, i0) =>
      g0 == g && levelsEqB us0 us && kindsB Ft ys Ts0 &&
        (match ys[i0]? with
          | some y => R.lt.contains y && !inFt Ft y
          | none => false)
    | none => false) ||
  ctx.tbl.any (fun t => t.1 == g && levelsEqB t.2.1 us && kindsB Ft ys t.2.2) ||
  (kindsB Ft ys (ys.map fun _ => none) &&
    rec (.conv [] RCtx.none (.const g ((canon ys.length).map Den.var))
      (mkAppN (.const g us) ((canon ys.length).map Expr.fvar).toArray)))

/-- **The checker.** -/
def fchk (σ : EvalEnv) (P : Prog) (rec : Q → Bool) (ctx : FCtx) :
    Nat → List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Bool
  | 0, _, _, _, _, _ => false
  | n + 1, Ft, N, R, e, c =>
    (match c with
      | .return x => R.self.isNone && noFt Ft e && rec (.code N R [] e (.return x))
      | .let d k =>
        match d.value with
        | .fvar f args =>
          match Init.argVars? args with
          | some ys =>
            Ft.any (fun p => p.1 == f &&
                ftyEq p.2 (FTy.arrs (ys.map fun _ => .data none) (.data none))) &&
              ys.all (fun y => !inFt Ft y) &&
              match splitFind σ d.fvarId (appTgtN f ys) e with
              | some (_, e') => fchk σ P rec ctx n Ft N R e' k
              | none => false
          | none => false
        | .const g _ args _ =>
          match Init.argVars? args with
          | some ys =>
            match splitFind σ d.fvarId (callTgt g ys) e with
            | some (a, e') =>
              match headOf a with
              | some (_, us) =>
                spineOK σ g us ys.length && callSrc rec ctx Ft R g us ys &&
                  fchk σ P rec ctx n Ft N R e' k
              | none => false
            | none => false
          | none => false
        | _ => false
      | .cases cs =>
        match headOf e with
        | some (c0, us) =>
          match findDecl σ.decls c0, σ.casesOn? c0 with
          | some (.defnInfo _), some iv =>
            (argsOf e).length == casesArity iv &&
            (casesSortLevel iv us).all (fun l => !EvidentZero l) &&
            iv.name != ``Nat && !σ.propInd iv.name && Front.Lcnf.Ex3.ctorsInB σ.decls iv.name iv.ctors &&
            iv.ctors.all (Front.Lcnf.Ex9.casesSideB σ P iv (argsOf e) cs [] false) &&
            (match (argsOf e)[casesMajor iv]? with
              | some (.fvar x) =>
                x == cs.discr && !inFt Ft x &&
                iv.ctors.all fun k =>
                  match findDecl σ.decls k with
                  | some (.ctorInfo cv) =>
                    match (argsOf e)[casesMajor iv + 1 + cv.cidx]?, altFor cs.alts.toList k with
                    | some minor, some (ps, code) =>
                      fchk σ P rec ctx n Ft N (R.ext (.fvar x) ps) (betaN minor (ps.map .fvar)) code ||
                      (retB code x && ps.isEmpty && !valParams σ iv.name &&
                        nullaryB σ k cv.numParams minor)
                    | _, _ => false
                  | _ => false
              | _ => false)
          | _, _ => false
        | none => false
      | .fun d k _ =>
        R.self.isNone && !inFt Ft d.fvarId && !(funParams d).isEmpty &&
          decide (funParams d).Nodup &&
          match headOf e with
          | some (g, us) =>
            match firstIdx isLamB (argsOf e) with
            | some i =>
              match (argsOf e)[i]? with
              | some lam =>
                decide ((funParams d).length ≤ lamArity lam) &&
                  (funParams d).all (fun y => !fvOcc y lam) && noFt Ft lam &&
                  (argsOf e).all (fun b => !fvOcc d.fvarId b) &&
                  rec (.code N R [] (betaN lam ((funParams d).map .fvar)) d.value) &&
                  fchk σ P rec ctx n
                    ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) (.data none)) :: Ft)
                    N R (mkAppN (.const g us) ((argsOf e).set i (.fvar d.fvarId)).toArray) k
              | none => false
            | none => false
          | none => false
      | _ => false) ||
    (match convStep σ e with
      | some e' => fchk σ P rec ctx n Ft N R e' c
      | none => false)

/-! ## Soundness -/

theorem shapeOf_cons (f : FVarId) (t : FTy) (lam : Expr) (Φ : List (FVarId × FTy × Expr)) :
    shapeOf ((f, t, lam) :: Φ) = (f, t) :: shapeOf Φ := rfl

theorem argsEval_of_spineOK {g : Name} {us : List Level} {k : Nat} (h : spineOK σ g us k = true) :
    ∀ (as : List Expr) va, as.length = k → SrcEval σ C (mkAppN (.const g us) as.toArray) va →
      ∀ a ∈ as, ∃ v, SrcEval σ C a v := by
  unfold spineOK at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · split at h
    · rename_i ci eg hu
      exact argsEval_delta hu (by simpa using h)
    · cases h
  · split at h
    · rename_i ci pre hr
      obtain ⟨hf, hdef, hcs, hat, -, hpre, -⟩ := recHead_sound hr
      exact argsEval_deltaRec hf hdef hcs hat hpre (by simpa using h)
    · cases h

/-- The value of a call whose semantics `callSrc` finds. -/
theorem vsem_of_callSrc {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {rec : Q → Bool}
    (hrec : ∀ q, rec q = true → q.holds σ C P) {ctx : FCtx}
    (htbl : ∀ t ∈ ctx.tbl, CallSem σ C P t.1 t.2.1 t.2.2 (fun _ => True))
    {Φ : List (FVarId × FTy × Expr)} {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx}
    (hsh : shapeOf Φ = Ft) (hdnd : (dom Φ).Nodup) {val : LetValue .pure} {g : Name}
    {us0 us : List Level} {args : Array (Arg .pure)} {ys : List FVarId}
    (hval : val = .const g us0 args rfl) (hys : Init.argVars? args = some ys)
    (hsp : spineOK σ g us ys.length = true) (hsrc : callSrc rec ctx Ft R g us ys = true) :
    VSem σ C P (ctx.H σ C P) Φ N R val (mkAppN (.const g us) (ys.map Expr.fvar).toArray) := by
  have hargs := argVars?_spec hys
  have hstrict := argsEval_of_spineOK (C := C) hsp
  unfold callSrc at hsrc
  simp only [Bool.or_eq_true] at hsrc
  rcases hsrc with (hs | ht) | hd
  · -- the declaration itself
    split at hs
    · rename_i g0 us0' Ts0 i0 hself
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨⟨⟨rfl, hl⟩, hk⟩, hy⟩ := hs
      have hl' := levelsEqB_eq hl; subst hl'
      obtain ⟨hlen, hkind⟩ := kindsB_spec hsh hk
      split at hy
      · rename_i y hyi
        simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_eq_eq_not,
          Bool.not_true] at hy
        obtain ⟨hylt, hyF⟩ := hy
        refine vsem_call (Q := fun B as => ∃ a, as[i0]? = some a ∧ Total.vsz a < B) hval hargs
          hdnd hlen hkind (fun as va hl h => hstrict as va hl h) ?_ ?_
        · intro B hB
          unfold FCtx.H at hB
          rw [hself] at hB
          exact hB
        · intro θ B hsz
          obtain ⟨a, ha, hlt⟩ := hsz.2 y (by simpa using hylt)
          refine ⟨a, ?_, hlt⟩
          rw [List.getElem?_map, hyi]
          simp only [Option.map_some]
          rw [substF_fvar_some (by rw [sfind_phi_data (not_dom_of hsh hyF)]; exact ha)]
      · cases hy
    · cases hs
  · -- the table
    obtain ⟨t, htm, hc⟩ := List.any_eq_true.mp ht
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hg, hl⟩, hk⟩ := hc
    have hl' := levelsEqB_eq hl
    obtain ⟨hlen, hkind⟩ := kindsB_spec hsh hk
    refine vsem_call (Q := fun _ _ => True) hval hargs hdnd hlen hkind
      (fun as va hl h => hstrict as va hl h) (fun B _ => ?_) (fun _ _ _ => trivial)
    have := htbl t htm
    rw [hg, hl'] at this
    exact this
  · -- a callee related by `VConv`
    simp only [Bool.and_eq_true] at hd
    obtain ⟨hk, hr⟩ := hd
    obtain ⟨hlen, hkind⟩ := kindsB_spec hsh hk
    have hv : VConv σ C P [] RCtx.none (.const g ((canon ys.length).map Den.var))
        (mkAppN (.const g us) ((canon ys.length).map Expr.fvar).toArray) := hrec _ hr
    have hcs := callSem_of_vconv hwf hN (canon_nodup _) hv
    have hTs : (canon ys.length).map (fun _ => (none : Option FTy)) = ys.map fun _ => none := by
      simp [List.map_const', canon_length]
    rw [hTs] at hcs
    exact vsem_call (Q := fun _ _ => True) hval hargs hdnd hlen hkind
      (fun as va hl h => hstrict as va hl h) (fun _ _ => hcs) (fun _ _ _ => trivial)

/-- The kernel term of the continuation of a `fun`: the closure's λ replaced by its variable. -/
theorem substF_set_lam {es : List Expr} {i : Nat} {lam : Expr} {f : FVarId} (hi : es[i]? = some lam)
    (hf : ∀ b ∈ es, fvOcc f b = false) (g : Name) (us : List Level) (θ0 : List (FVarId × Expr)) :
    substF ((f, substF θ0 0 lam) :: θ0) 0 (mkAppN (.const g us) (es.set i (.fvar f)).toArray) =
      substF θ0 0 (mkAppN (.const g us) es.toArray) := by
  rw [substF_mkAppN, substF_mkAppN, substF_const, substF_const]
  congr 2
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_set]
  split
  · rename_i hij
    subst hij
    rw [hi]
    obtain ⟨hil, -⟩ := List.getElem?_eq_some_iff.mp hi
    simp only [hil, if_true, Option.map_some]
    rw [substF_fvar_some (a := substF θ0 0 lam) (by simp [sfind])]
  · cases hb : es[j]? with
    | none => rfl
    | some b =>
      simp only [Option.map_some, Option.some.injEq]
      exact substF_ext b 0 fun q hq => by
        have hqf : q ≠ f := by intro e; rw [e, hf b (List.mem_of_getElem? hb)] at hq; cases hq
        have hb' : (f == q) = false := by simpa using (Ne.symm hqf)
        simp [sfind, hb']

/-- **Soundness of the checker.** -/
theorem fchk_sound {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {rec : Q → Bool}
    (hrec : ∀ q, rec q = true → q.holds σ C P) {ctx : FCtx}
    (htbl : ∀ t ∈ ctx.tbl, CallSem σ C P t.1 t.2.1 t.2.2 (fun _ => True)) :
    ∀ (n : Nat) (Ft : List (FVarId × FTy)) (N : List FVarId) (R : RCtx) (e : Expr)
      (c : Code .pure) (Φ : List (FVarId × FTy × Expr)), shapeOf Φ = Ft → (Ft.map (·.1)).Nodup →
      fchk σ P rec ctx n Ft N R e c = true → FSem σ C P (ctx.H σ C P) Φ N R e c
  | 0, _, _, _, _, _, _, _, _, h => by simp [fchk] at h
  | n + 1, Ft, N, R, e, c, Φ, hsh, hnd, h => by
    have hdnd : (dom Φ).Nodup := by rw [dom_shape, hsh]; exact hnd
    unfold fchk at h
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · cases c
      case «return» x =>
        dsimp only at h
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
        obtain ⟨⟨hs, hn⟩, hr⟩ := h
        exact fsem_of_vcode hwf hN hs (hrec _ hr) (noFt_spec hsh hn) (by intro _ _ _ h; cases h)
      case «let» d k =>
        dsimp only at h
        split at h
        · -- the application of a function-typed variable
          rename_i f args hv
          split at h
          · rename_i ys hys
            simp only [Bool.and_eq_true] at h
            obtain ⟨⟨hf, hy⟩, h⟩ := h
            have hy' : ∀ y ∈ ys, inFt Ft y = false := fun y hm => by
              simpa using List.all_eq_true.mp hy y hm
            split at h
            · rename_i a e' hsp
              obtain ⟨ha, hsplit⟩ := splitFind_sound (C := C) hsp
              have ha' := appTgtN_eq ha
              subst ha'
              obtain ⟨p, hp, hpf⟩ := List.any_eq_true.mp hf
              simp only [Bool.and_eq_true, beq_iff_eq] at hpf
              obtain ⟨hpf1, hpt⟩ := hpf
              have hpt' := ftyEq_eq _ _ hpt
              rw [← hsh] at hp
              simp only [shapeOf, List.mem_map] at hp
              obtain ⟨⟨f', t', lam⟩, hm, he⟩ := hp
              rw [← he] at hpf1 hpt'
              simp only at hpf1 hpt'
              subst hpf1 hpt'
              have hval : d.value = .fvar f' (ys.map Arg.fvar).toArray := by
                rw [hv]
                have hargs := argVars?_spec hys
                cases args with
                | mk l => simp only at hargs; subst hargs; rfl
              exact fsem_let (FunAppN.vsem_appVar hval hdnd hm
                (fun y hm' => not_dom_of hsh (hy' y hm'))) hsplit
                (fchk_sound hwf hN hrec htbl n Ft N R e' k Φ hsh hnd h)
            · cases h
          · cases h
        · -- a call
          rename_i g us0 args hp0 hv
          split at h
          · rename_i ys hys
            split at h
            · rename_i a e' hsp
              split at h
              · rename_i g' us hh
                simp only [Bool.and_eq_true] at h
                obtain ⟨⟨hsp1, hsrc⟩, hk⟩ := h
                obtain ⟨ha, hsplit⟩ := splitFind_sound (C := C) hsp
                obtain ⟨us', hh', rfl⟩ := callTgt_eq ha
                rw [hh'] at hh
                cases hh
                have hval : d.value = .const g us0 args rfl := hv
                exact fsem_let (vsem_of_callSrc hwf hN hrec htbl hsh hdnd hval hys hsp1 hsrc)
                  hsplit (fchk_sound hwf hN hrec htbl n Ft N R e' k Φ hsh hnd hk)
              · cases h
            · cases h
          · cases h
        · cases h
      case cases cs =>
        dsimp only at h
        split at h
        · rename_i c0 us hh
          split at h
          · rename_i dv iv hdef hcs
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not,
              Bool.not_true] at h
            obtain ⟨⟨⟨⟨⟨⟨hlen, hsort⟩, hnat⟩, hprop⟩, hn⟩, hside⟩, h⟩ := h
            split at h
            · rename_i x hm
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h
              obtain ⟨⟨hdx, hxF⟩, halt⟩ := h
              have he := headOf_spec hh
              rw [he]
              refine fsem_casesR hwf hN hdef hcs hlen hnat hprop (sort_of hsort) hm hdx.symm
                (not_dom_of hsh hxF) ?_ ?_
              · intro k cv hk hi
                obtain ⟨h1, h2, h3, minor, ps, code, a1, a2, a3, a4, a5, -, a7, -⟩ :=
                  Front.Lcnf.Ex9.casesSide_of iv.ctors hn hside k cv hk hi
                exact ⟨h1, h2, h3, minor, ps, code, a1, a2, a3, a4, a5, a7⟩
              · intro k cv minor ps code hk hi hminor halt'
                have hkm := Front.Lcnf.Ex3.ctor_mem hn hk hi
                have := List.all_eq_true.mp halt k hkm
                simp only [hk, hminor, halt', Bool.or_eq_true, Bool.and_eq_true,
                  Bool.not_eq_eq_eq_not, Bool.not_true] at this
                rcases this with h1 | ⟨⟨⟨hret, hemp⟩, hvp⟩, hnull⟩
                · exact .inl (fchk_sound hwf hN hrec htbl n Ft N _ _ code Φ hsh hnd h1)
                · have hps : ps = [] := List.isEmpty_iff.mp hemp
                  subst hps
                  obtain ⟨-, -, -, minor', ps', code', a1, a2, a3, -⟩ :=
                    Front.Lcnf.Ex9.casesSide_of iv.ctors hn hside k cv hk hi
                  rw [hminor] at a1; cases a1
                  rw [halt'] at a2; cases a2
                  exact .inr ⟨retB_eq hret, rfl, hvp, nullaryVal_of hk (by simpa using a3.symm) hnull⟩
            · cases h
          · cases h
        · cases h
      case «fun» d k hp =>
        dsimp only at h
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_eq_eq_not,
          Bool.not_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨hself, hfF⟩, hne⟩, hnd'⟩, h⟩ := h
        split at h
        · rename_i g us hh
          split at h
          · rename_i i hi
            split at h
            · rename_i lam hlam
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.not_eq_eq_eq_not, Bool.not_true] at h
              obtain ⟨⟨⟨⟨⟨har, hocc⟩, hnF⟩, hfe⟩, hb⟩, hk⟩ := h
              obtain ⟨b, hb', hl⟩ := firstIdx_spec hi
              rw [hlam] at hb'; cases hb'
              have he := headOf_spec hh
              have hnd2 : (((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none)
                  (.data none)) :: Ft).map (·.1)).Nodup := by
                simp only [List.map_cons, List.nodup_cons]
                refine ⟨fun hm => ?_, hnd⟩
                have : inFt Ft d.fvarId = true := by
                  simp only [List.mem_map] at hm
                  obtain ⟨p, hp, hpe⟩ := hm
                  exact List.any_eq_true.mpr ⟨p, hp, by simp [hpe]⟩
                rw [hfF] at this; cases this
              refine fsem_fun (e' := mkAppN (.const g us) ((argsOf e).set i (.fvar d.fvarId)).toArray)
                hwf hN hself (by simpa using hne) hnd' har (isLam_of hl) hocc
                (noFt_spec hsh hnF) (hrec _ hb) (fun θ0 => ?_) (fun lamθ => ?_)
              · rw [substF_set_lam hlam hfe g us θ0, ← he]
              · exact fchk_sound hwf hN hrec htbl n _ N R _ k _ (by rw [shapeOf_cons, hsh]) hnd2 hk
            · cases h
          · cases h
        · cases h
      all_goals simp at h
    · split at h
      · rename_i e' hc
        exact fsem_conv (convStep_sound hc) (fchk_sound hwf hN hrec htbl n Ft N R e' c Φ hsh hnd h)
      · cases h

end LcnfProof.Init.FunChk
