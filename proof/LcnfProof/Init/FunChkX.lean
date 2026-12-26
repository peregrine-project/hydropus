import LcnfProof.Init.FunChk
import LcnfProof.Init.CloCap

/-!
# The checker with constructor values with closure fields

`fchkX` is `fchk` (`Init/FunChk.lean`) with two more cases of `let`, the cases of
`Init/CloData.lean`: the projection `let y := x.i` of a variable `x` of `Φ` at a constructor type
(a data field by `vsem_projData`, a field of function or constructor type by `vsemF_proj`, the
variable then in `Φ`), and the creation `let x := c ◾ … ◾ y₁ … yₖ` of a constructor value whose
fields are variables of `Φ` or data variables (`vsemF_ctor`, the variable in `Φ` at
`ctor c (fieldTys …)`). The kernel term is split as by `fchk` (`splitFind`). `fchkX_sound`: as
`fchk_sound`. The front (`Init/FunFront.lean`) and the census use `fchk`.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF EraseProof.Nest

namespace LcnfProof.Init.FunChkX

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloVar LcnfProof.Init.FunParam
  LcnfProof.Init.FunRec LcnfProof.Init.FunCall LcnfProof.Init.FunSplit Front.Lcnf.Check
  LcnfProof.Init.FunChk LcnfProof.Init.CloData LcnfProof.Init.CloCap LcnfProof.Init.CloRet

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-! ## Helpers -/

/-- The run-time type of a variable of the shape. -/
def ftLook (Ft : List (FVarId × FTy)) (x : FVarId) : Option FTy := (Ft.find? (·.1 == x)).map (·.2)

theorem ftLook_mem {Φ : List (FVarId × FTy × Expr)} {Ft : List (FVarId × FTy)}
    (hsh : shapeOf Φ = Ft) {x : FVarId} {t : FTy} (h : ftLook Ft x = some t) :
    ∃ ex, (x, t, ex) ∈ Φ := by
  unfold ftLook at h
  cases hf : Ft.find? (·.1 == x) with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hf
    have hx : p.1 = x := by simpa using List.find?_some hf
    rw [← hsh] at hm
    simp only [shapeOf, List.mem_map] at hm
    obtain ⟨⟨y, t', ex⟩, hmem, he⟩ := hm
    rw [← he] at hx h
    simp only at hx h
    subst hx h
    exact ⟨ex, hmem⟩

theorem ftLook_none {Φ : List (FVarId × FTy × Expr)} {Ft : List (FVarId × FTy)}
    (hsh : shapeOf Φ = Ft) {x : FVarId} (h : ftLook Ft x = none) : x ∉ dom Φ := by
  intro hm
  rw [dom_shape, hsh] at hm
  simp only [List.mem_map] at hm
  obtain ⟨p, hp, rfl⟩ := hm
  unfold ftLook at h
  cases hf : Ft.find? (·.1 == p.1) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf p hp)
  | some q => rw [hf] at h; cases h

def projTgt (S : Name) (i : Nat) (x : FVarId) : Expr → Bool
  | .proj S' i' (.fvar x') => S' == S && i' == i && x' == x
  | _ => false

theorem projTgt_eq {S : Name} {i : Nat} {x : FVarId} {b : Expr} (h : projTgt S i x b = true) :
    b = .proj S i (.fvar x) := by
  unfold projTgt at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rfl
  · cases h

def isDataNone : FTy → Bool
  | .data none => true
  | _ => false

theorem isDataNone_eq {t : FTy} (h : isDataNone t = true) : t = .data none := by
  unfold isDataNone at h; split at h <;> first | rfl | cases h

def notData : FTy → Bool
  | .data _ => false
  | _ => true

theorem notData_spec {t : FTy} (h : notData t = true) : ∀ x, t ≠ .data x := by
  intro x hx; subst hx; simp [notData] at h

def isErasedArg : Arg .pure → Bool
  | .erased => true
  | _ => false

theorem all_erased : ∀ {l : List (Arg .pure)}, l.all isErasedArg = true →
    l = List.replicate l.length .erased
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ha : a = .erased := by
      cases a <;> simp [isErasedArg] at h ⊢
    rw [ha, List.length_cons, List.replicate_succ, ← all_erased h.2]

/-- The arguments of a constructor application: `np` erased parameters, then variables. -/
def ctorArgs? (np : Nat) (args : Array (Arg .pure)) : Option (List FVarId) :=
  if (args.toList.take np).all isErasedArg && np ≤ args.toList.length then
    Init.argVars? ⟨args.toList.drop np⟩
  else none

theorem ctorArgs?_spec {np : Nat} {args : Array (Arg .pure)} {ys : List FVarId}
    (h : ctorArgs? np args = some ys) (pe : List Expr) (hpe : pe.length = np) :
    args.toList = pe.map (fun _ => Arg.erased) ++ ys.map Arg.fvar := by
  unfold ctorArgs? at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hall, hle⟩ := hc
    have hd : args.toList.drop np = ys.map Arg.fvar := argVars?_spec h
    have ht : args.toList.take np = List.replicate np .erased := by
      have := all_erased hall
      rwa [List.length_take, Nat.min_eq_left hle] at this
    calc args.toList = args.toList.take np ++ args.toList.drop np := (List.take_append_drop _ _).symm
      _ = _ := by rw [ht, hd, List.map_const', hpe]
  · cases h

/-- The kernel target of a constructor application: `g` applied to `np` parameters and the
variables `ys`. -/
def ctorTgt (g : Name) (np : Nat) (ys : List FVarId) (b : Expr) : Bool :=
  match headOf b with
  | some (g', _) => g' == g && (argsOf b).length == np + ys.length &&
      varsEqB ((argsOf b).drop np) ys
  | none => false

theorem ctorTgt_eq {g : Name} {np : Nat} {ys : List FVarId} {b : Expr}
    (h : ctorTgt g np ys b = true) :
    ∃ us pe, pe.length = np ∧ b = mkAppN (.const g us) (pe ++ ys.map Expr.fvar).toArray := by
  unfold ctorTgt at h
  split at h
  · rename_i g' us hh
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hl⟩, hv⟩ := h
    have he := headOf_spec hh
    refine ⟨us, (argsOf b).take np, by simp [hl], ?_⟩
    rw [← varsEqB_eq hv, List.take_append_drop]
    exact he
  · cases h

/-- The run-time types `τ ⇒ … ⇒ τ ⇒ r` with `k` arguments. -/
def arrsRest : FTy → Total.RTy → Nat → Option (Option Total.RTy)
  | .data r, _, 0 => some r
  | .arr (.data (some τ')) b, τ, k + 1 => if τ' = τ then arrsRest b τ k else none
  | _, _, _ => none

theorem arrsRest_spec : ∀ {b : FTy} {τ : Total.RTy} {k : Nat} {r : Option Total.RTy},
    arrsRest b τ k = some r → b = FTy.arrs (List.replicate k (.data (some τ))) (.data r)
  | .data r', _, 0, _, h => by simp [arrsRest] at h; subst h; rfl
  | .arr (.data (some τ')) b, τ, k + 1, r, h => by
    unfold arrsRest at h
    split at h
    · rename_i he
      subst he
      rw [arrsRest_spec h]
      rfl
    · cases h
  | .data _, _, _ + 1, _, h => by simp [arrsRest] at h
  | .arr .., _, 0, _, h => by simp [arrsRest] at h
  | .ctor .., _, _, _, h => by simp [arrsRest] at h
  | .arr (.data none) _, _, _ + 1, _, h => by simp [arrsRest] at h
  | .arr (.arr ..) _, _, _ + 1, _, h => by simp [arrsRest] at h
  | .arr (.ctor ..) _, _, _ + 1, _, h => by simp [arrsRest] at h

/-- The argument type and the result of `τ ⇒ … ⇒ τ ⇒ r` with `k ≥ 1` arguments. -/
def arrsData? (t : FTy) (k : Nat) : Option (Total.RTy × Option Total.RTy) :=
  match t, k with
  | .arr (.data (some τ)) b, k + 1 => (arrsRest b τ k).map fun r => (τ, r)
  | _, _ => none

theorem arrsData?_spec {t : FTy} {k : Nat} {τ : Total.RTy} {r : Option Total.RTy}
    (h : arrsData? t k = some (τ, r)) :
    t = FTy.arrs (List.replicate k (.data (some τ))) (.data r) := by
  unfold arrsData? at h
  split at h
  · rename_i τ' b k'
    cases hr : arrsRest b τ' k' with
    | none => rw [hr] at h; cases h
    | some r' =>
      rw [hr] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [arrsRest_spec hr]
      rfl
  · cases h

/-! ## Splits below application heads and projections -/

/-- The head of `F` stays a projection or a λ under every substitution. -/
def stableHead (F : Expr) : Bool :=
  match F.getAppFn with
  | .proj .. => true
  | .lam .. => true
  | _ => false

theorem getAppFn_substF (θ : List (FVarId × Expr)) (k : Nat) :
    ∀ (e : Expr), stableHead e = true → stableHead (substF θ k e) = true
  | .app f a, h => by
    have : stableHead f = true := by simpa [stableHead, Expr.getAppFn] using h
    have ih := getAppFn_substF θ k f this
    simpa [stableHead, Expr.getAppFn, substF_app] using ih
  | .proj .., _ => by simp [stableHead, Expr.getAppFn, substF]
  | .lam .., _ => by simp [stableHead, Expr.getAppFn, substF]
  | .bvar _, h | .fvar _, h | .mvar _, h | .sort _, h | .const _ _, h | .forallE .., h
  | .letE .., h | .lit _, h | .mdata .., h => by simp [stableHead, Expr.getAppFn] at h

theorem stable_not_const {F : Expr} (h : stableHead F = true) (b : Expr) (c : Name)
    (us : List Level) : (Expr.app F b).getAppFn ≠ .const c us := by
  intro he
  simp only [Expr.getAppFn] at he
  simp [stableHead, he] at h

/-- **The struct of a projection** as the place of a strict subterm. -/
theorem split_proj {x : FVarId} {S : Name} {i : Nat} {a E E' : Expr} (hS : σ.propInd S = false)
    (hs : Split σ C x a E E') : Split σ C x a (.proj S i E) (.proj S i E') := by
  intro θ0 v h
  rw [substF_proj] at h
  obtain ⟨m, fs, hm, hcv, hfi⟩ := srcEval_proj_inv hS h
  obtain ⟨va, hva, hE'⟩ := hs θ0 m hm
  exact ⟨va, hva, by rw [substF_proj]; exact .proj hE' hcv hfi⟩

/-- `splitFind` below application heads with a stable head and below projections. -/
def splitFindX (σ : EvalEnv) (x : FVarId) (tgt : Expr → Bool) : Nat → Expr → Option (Expr × Expr)
  | 0, e => splitFind σ x tgt e
  | n + 1, e =>
    match splitFind σ x tgt e with
    | some r => some r
    | none =>
      match e with
      | .app F b =>
        if !fvOcc x b && stableHead F then
          match splitFindX σ x tgt n F with
          | some (a, F') => if stableHead F' then some (a, .app F' b) else none
          | none => none
        else none
      | .proj S i E =>
        if !σ.propInd S then
          match splitFindX σ x tgt n E with
          | some (a, E') => some (a, .proj S i E')
          | none => none
        else none
      | _ => none

theorem splitFindX_sound {x : FVarId} {tgt : Expr → Bool} :
    ∀ {n : Nat} {e a e' : Expr}, splitFindX σ x tgt n e = some (a, e') →
      tgt a = true ∧ Split σ C x a e e'
  | 0, _, _, _, h => splitFind_sound h
  | n + 1, e, a, e', h => by
    unfold splitFindX at h
    split at h
    · rename_i r hr
      cases h
      exact splitFind_sound hr
    · split at h
      · rename_i F b
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
          obtain ⟨hb, hF⟩ := hc
          split at h
          · rename_i a0 F' hr
            split at h
            · rename_i hF'
              cases h
              obtain ⟨ht, hs⟩ := splitFindX_sound hr
              refine ⟨ht, split_app_congr hs hb (fun θ0 c us => ?_) (fun θ0 c us => ?_)⟩
              · exact stable_not_const (getAppFn_substF θ0 0 _ hF) _ c us
              · exact stable_not_const (getAppFn_substF θ0 0 _ hF') _ c us
            · cases h
          · cases h
        · cases h
      · rename_i S i E
        split at h
        · rename_i hc
          simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hc
          split at h
          · rename_i a0 E' hr
            cases h
            obtain ⟨ht, hs⟩ := splitFindX_sound hr
            exact ⟨ht, split_proj hc hs⟩
          · cases h
        · cases h
      · cases h

/-! ## The checker -/

def fchkX (σ : EvalEnv) (P : Prog) (rec : Q → Bool) (ctx : FCtx)
    (tblT : List (Name × List Level × List (Option FTy) × FTy)) :
    Nat → List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Bool
  | 0, _, _, _, _, _ => false
  | n + 1, Ft, N, R, e, c =>
    ((match c with
      | .return x => R.self.isNone && noFt Ft e && rec (.code N R [] e (.return x))
      | .let d k =>
        match d.value with
        | .fvar f args =>
          match Init.argVars? args with
          | some ys =>
            Ft.any (fun p => p.1 == f &&
                ftyEq p.2 (FTy.arrs (ys.map fun _ => .data none) (.data none))) &&
              ys.all (fun y => !inFt Ft y) &&
              match splitFindX σ d.fvarId (appTgtN f ys) 8 e with
              | some (_, e') => fchkX σ P rec ctx tblT n Ft N R e' k
              | none => false
          | none => false
        | .const g _ args _ =>
          match Init.argVars? args with
          | some ys =>
            match splitFindX σ d.fvarId (callTgt g ys) 8 e with
            | some (a, e') =>
              match headOf a with
              | some (_, us) =>
                spineOK σ g us ys.length && callSrc rec ctx Ft R g us ys &&
                  fchkX σ P rec ctx tblT n Ft N R e' k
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
                      fchkX σ P rec ctx tblT n Ft N (R.ext (.fvar x) ps) (betaN minor (ps.map .fvar)) code ||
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
                  fchkX σ P rec ctx tblT n
                    ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) (.data none)) :: Ft)
                    N R (mkAppN (.const g us) ((argsOf e).set i (.fvar d.fvarId)).toArray) k
              | none => false
            | none => false
          | none => false
      | _ => false) ||
    (match convStep σ e with
      | some e' => fchkX σ P rec ctx tblT n Ft N R e' c
      | none => false)) ||
    (match c with
      | .let d k =>
        match d.value with
        | .proj S i x _ =>
          match ftLook Ft x with
          | some (.ctor _ fs) =>
            match fs[i]? with
            | some t =>
              !σ.propInd S && !inFt Ft d.fvarId &&
              match splitFindX σ d.fvarId (projTgt S i x) 8 e with
              | some (_, e') =>
                (isDataNone t && fchkX σ P rec ctx tblT n Ft N R e' k) ||
                  (notData t && fchkX σ P rec ctx tblT n ((d.fvarId, t) :: Ft) N R e' k)
              | none => false
            | none => false
          | _ => false
        | .const g _ args _ =>
          (match findDecl σ.decls g with
          | some (.ctorInfo cv) =>
            match ctorArgs? cv.numParams args with
            | some ys =>
              !σ.propInd cv.induct && P.ctor? g == some (cv.numParams, cv.numFields) &&
                g != ``Nat.zero && g != ``Nat.succ && ys.length == cv.numFields &&
                !inFt Ft d.fvarId &&
                match splitFindX σ d.fvarId (ctorTgt g cv.numParams ys) 8 e with
                | some (_, e') =>
                  fchkX σ P rec ctx tblT n
                    ((d.fvarId, .ctor g (fieldTys (ys.map (ftLook Ft)))) :: Ft) N R e' k
                | none => false
            | none => false
          | _ => false) ||
          (match Init.argVars? args with
            | some ys =>
              !inFt Ft d.fvarId &&
              match tblT.find? (fun r => r.1 == g && kindsB Ft ys r.2.2.1) with
              | some r =>
                match splitFindX σ d.fvarId (callTgt g ys) 8 e with
                | some (a, e') =>
                  match headOf a with
                  | some (_, us) =>
                    levelsEqB r.2.1 us && spineOK σ g us ys.length &&
                      fchkX σ P rec ctx tblT n ((d.fvarId, r.2.2.2) :: Ft) N R e' k
                  | none => false
                | none => false
              | none => false
            | none => false)
        | .fvar f args =>
          match Init.argVars? args with
          | some ys =>
            match ftLook Ft f with
            | some tf =>
              match arrsData? tf ys.length with
              | some (τ, _) =>
                ys.all (fun y => !inFt Ft y) && ys.all (fun y => R.ty.contains (y, τ)) &&
                match splitFindX σ d.fvarId (appTgtN f ys) 8 e with
                | some (_, e') => fchkX σ P rec ctx tblT n Ft N R e' k
                | none => false
              | none => false
            | none => false
          | none => false
        | _ => false
      | .fun d k _ =>
        !inFt Ft d.fvarId && !(funParams d).isEmpty && decide (funParams d).Nodup &&
          (funParams d).all (fun y => !inFt Ft y) &&
          match headOf e with
          | some (g, us) =>
            match firstIdx isLamB (argsOf e) with
            | some i =>
              match (argsOf e)[i]? with
              | some lam =>
                decide ((funParams d).length ≤ lamArity lam) &&
                  (funParams d).all (fun y => !fvOcc y lam) &&
                  (argsOf e).all (fun b => !fvOcc d.fvarId b) &&
                  fchkX σ P rec ctx tblT n Ft N R (betaN lam ((funParams d).map .fvar)) d.value &&
                  fchkX σ P rec ctx tblT n
                    ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) (.data none)) :: Ft)
                    N R (mkAppN (.const g us) ((argsOf e).set i (.fvar d.fvarId)).toArray) k
              | none => false
            | none => false
          | none => false
      | _ => false)

/-! ## Soundness -/

/-- **Soundness of the checker.** -/
theorem fchkX_sound {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {rec : Q → Bool}
    (hrec : ∀ q, rec q = true → q.holds σ C P) {ctx : FCtx}
    (htbl : ∀ t ∈ ctx.tbl, CallSem σ C P t.1 t.2.1 t.2.2 (fun _ => True))
    {tblT : List (Name × List Level × List (Option FTy) × FTy)}
    (htblT : ∀ r ∈ tblT, CallSemT σ C P r.1 r.2.1 r.2.2.1 r.2.2.2) :
    ∀ (n : Nat) (Ft : List (FVarId × FTy)) (N : List FVarId) (R : RCtx) (e : Expr)
      (c : Code .pure) (Φ : List (FVarId × FTy × Expr)), shapeOf Φ = Ft → (Ft.map (·.1)).Nodup →
      fchkX σ P rec ctx tblT n Ft N R e c = true → FSem σ C P (ctx.H σ C P) Φ N R e c
  | 0, _, _, _, _, _, _, _, _, h => by simp [fchkX] at h
  | n + 1, Ft, N, R, e, c, Φ, hsh, hnd, h => by
    have hdnd : (dom Φ).Nodup := by rw [dom_shape, hsh]; exact hnd
    unfold fchkX at h
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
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
              obtain ⟨ha, hsplit⟩ := splitFindX_sound (C := C) hsp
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
                (fchkX_sound hwf hN hrec htbl htblT n Ft N R e' k Φ hsh hnd h)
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
                obtain ⟨ha, hsplit⟩ := splitFindX_sound (C := C) hsp
                obtain ⟨us', hh', rfl⟩ := callTgt_eq ha
                rw [hh'] at hh
                cases hh
                have hval : d.value = .const g us0 args rfl := hv
                exact fsem_let (vsem_of_callSrc hwf hN hrec htbl hsh hdnd hval hys hsp1 hsrc)
                  hsplit (fchkX_sound hwf hN hrec htbl htblT n Ft N R e' k Φ hsh hnd hk)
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
                · exact .inl (fchkX_sound hwf hN hrec htbl htblT n Ft N _ _ code Φ hsh hnd h1)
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
              · exact fchkX_sound hwf hN hrec htbl htblT n _ N R _ k _ (by rw [shapeOf_cons, hsh]) hnd2 hk
            · cases h
          · cases h
        · cases h
      all_goals simp at h
    · split at h
      · rename_i e' hc
        exact fsem_conv (convStep_sound hc) (fchkX_sound hwf hN hrec htbl htblT n Ft N R e' c Φ hsh hnd h)
      · cases h
    · have hext : ∀ {x : FVarId} {t : FTy}, inFt Ft x = false →
          (((x, t) :: Ft).map (·.1)).Nodup := by
        intro x t hxF
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, hnd⟩
        have : inFt Ft x = true := by
          simp only [List.mem_map] at hm
          obtain ⟨p, hp, hpe⟩ := hm
          exact List.any_eq_true.mpr ⟨p, hp, by simp [hpe]⟩
        rw [hxF] at this; cases this
      split at h
      · rename_i d k
        split at h
        · -- the projection of a field
          rename_i S i x hpu hv
          split at h
          · rename_i c0 fs hlook
            split at h
            · rename_i t hft
              simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
              obtain ⟨⟨hS, hdF⟩, h⟩ := h
              split at h
              · rename_i a e' hsp
                obtain ⟨ha, hsplit⟩ := splitFindX_sound (C := C) hsp
                have ha' := projTgt_eq ha
                subst ha'
                obtain ⟨ex, hm⟩ := ftLook_mem hsh hlook
                simp only [Bool.or_eq_true, Bool.and_eq_true] at h
                rcases h with ⟨hdn, hk⟩ | ⟨hnd', hk⟩
                · have ht := isDataNone_eq hdn
                  subst ht
                  exact fsem_let (vsem_projData hv hdnd hm hft hS) hsplit
                    (fchkX_sound hwf hN hrec htbl htblT n Ft N R e' k Φ hsh hnd hk)
                · exact fsem_letF (vsemF_proj hv hdnd hm hft hS (notData_spec hnd')) hsplit
                    (fun va => fchkX_sound hwf hN hrec htbl htblT n _ N R e' k _
                      (by rw [shapeOf_cons, hsh]) (hext hdF) hk)
              · cases h
            · cases h
          · cases h
        · -- the creation of a constructor value, or a call returning at a run-time type
          rename_i g us0 args hpu hv
          simp only [Bool.or_eq_true] at h
          rcases h with h | h
          · split at h
            · rename_i cv hcv
              split at h
              · rename_i ys hys
                simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq,
                  bne_iff_ne, ne_eq] at h
                obtain ⟨⟨⟨⟨⟨⟨hp, hPc⟩, h0⟩, h1⟩, hyl⟩, hdF⟩, h⟩ := h
                split at h
                · rename_i a e' hsp
                  obtain ⟨ha, hsplit⟩ := splitFindX_sound (C := C) hsp
                  obtain ⟨us, pe, hpe, rfl⟩ := ctorTgt_eq ha
                  have hargs := ctorArgs?_spec hys pe hpe
                  refine fsem_letF (vsemF_ctor (Ts := ys.map (ftLook Ft)) hv hargs hcv hp hPc h0 h1
                    hpe hyl (by simp) hdnd ?_) hsplit (fun va => fchkX_sound hwf hN hrec htbl htblT n _ N
                      R e' k _ (by rw [shapeOf_cons, hsh]) (hext hdF) h)
                  intro j y t hy ht
                  rw [List.getElem?_map, hy] at ht
                  simp only [Option.map_some, Option.some.injEq] at ht
                  subst ht
                  cases hl : ftLook Ft y with
                  | none => exact ftLook_none hsh hl
                  | some t' => exact ftLook_mem hsh hl
                · cases h
              · cases h
            · cases h
          · split at h
            · rename_i ys hys
              simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
              obtain ⟨hdF, h⟩ := h
              split at h
              · rename_i r hr
                have hrm := List.mem_of_find?_eq_some hr
                have hrp := List.find?_some hr
                simp only [Bool.and_eq_true, beq_iff_eq] at hrp
                obtain ⟨hrg, hkd⟩ := hrp
                obtain ⟨hlen, hkind⟩ := kindsB_spec hsh hkd
                split at h
                · rename_i a e' hsp
                  split at h
                  · rename_i g' us hh
                    simp only [Bool.and_eq_true] at h
                    obtain ⟨⟨hlv, hsp1⟩, hk2⟩ := h
                    obtain ⟨ha, hsplit⟩ := splitFindX_sound (C := C) hsp
                    obtain ⟨us', hh', rfl⟩ := callTgt_eq ha
                    rw [hh'] at hh
                    cases hh
                    have hl' := levelsEqB_eq hlv
                    have hcs := htblT r hrm
                    rw [hrg, hl'] at hcs
                    have hval : d.value = .const g us0 args rfl := hv
                    exact fsem_letF (vsemF_call hval (argVars?_spec hys) hdnd hlen hkind
                      (fun as va hl h => argsEval_of_spineOK (C := C) hsp1 as va hl h) hcs) hsplit
                      (fun va => fchkX_sound hwf hN hrec htbl htblT n _ N R e' k _ (by rw [shapeOf_cons, hsh]) (hext hdF) hk2)
                  · cases h
                · cases h
              · cases h
            · cases h
        · -- the application of a function-typed variable at typed data arguments
          rename_i f args hv
          split at h
          · rename_i ys hys
            split at h
            · rename_i tf hl
              split at h
              · rename_i τ r0 harr
                simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not,
                  Bool.not_true, List.contains_iff_mem] at h
                obtain ⟨⟨hy, hyt⟩, h⟩ := h
                split at h
                · rename_i a e' hsp
                  obtain ⟨ha, hsplit⟩ := splitFindX_sound (C := C) hsp
                  have ha' := appTgtN_eq ha
                  subst ha'
                  obtain ⟨ex, hm⟩ := ftLook_mem hsh hl
                  have htf := arrsData?_spec harr
                  subst htf
                  have hm' : (f, FTy.arrs (ys.map fun _ => FTy.data (some τ)) (.data r0), ex) ∈ Φ := by
                    rwa [List.map_const']
                  have hval : d.value = .fvar f (ys.map Arg.fvar).toArray := by
                    rw [hv]
                    have hargs := argVars?_spec hys
                    cases args with
                    | mk l => simp only at hargs; subst hargs; rfl
                  exact fsem_let (vsem_appVarT hval hdnd hm' (fun y hm2 => not_dom_of hsh (hy y hm2))
                    hyt) hsplit (fchkX_sound hwf hN hrec htbl htblT n Ft N R e' k Φ hsh hnd h)
                · cases h
              · cases h
            · cases h
          · cases h
        · cases h
      · -- a closure that captures variables of `Φ`
        rename_i d k hp
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq,
          List.all_eq_true] at h
        obtain ⟨⟨⟨⟨hfF, hne⟩, hnd'⟩, hpF⟩, h⟩ := h
        split at h
        · rename_i g us hh
          split at h
          · rename_i i hi
            split at h
            · rename_i lam hlam
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.not_eq_eq_eq_not, Bool.not_true] at h
              obtain ⟨⟨⟨⟨har, hocc⟩, hfe⟩, hb⟩, hk⟩ := h
              obtain ⟨b, hb', hl⟩ := firstIdx_spec hi
              rw [hlam] at hb'; cases hb'
              have he := headOf_spec hh
              refine CloCap.fsem_funCap
                (e' := mkAppN (.const g us) ((argsOf e).set i (.fvar d.fvarId)).toArray) (lam := lam)
                (by simpa using hne) hnd' har (isLam_of hl) hocc
                (fun y hy => not_dom_of hsh (hpF y hy))
                (fchkX_sound hwf hN hrec htbl htblT n Ft N R _ d.value Φ hsh hnd hb) (fun θ0 => ?_)
                (fun lamθ => fchkX_sound hwf hN hrec htbl htblT n _ N R _ k _ (by rw [shapeOf_cons, hsh])
                  (hext hfF) hk)
              rw [substF_set_lam hlam hfe g us θ0, ← he]
            · cases h
          · cases h
        · cases h
      · cases h

end LcnfProof.Init.FunChkX
