import Front.Lcnf.Instance9Code
import LcnfProof.Total.TyCheck
import LcnfProof.Total.ConvOr
import Front.Lcnf.CasesPush
import Front.Lcnf.RecCasesX
import LcnfProof.Init.LocInl0
import LcnfProof.Keq.OfNatLit
import LcnfProof.Init.LocInl
import LcnfProof.Init.ProjFn

/-!
# A decision procedure for the code relation

`chk σ P n q` decides, with fuel `n`, an obligation `q` of the code relation for an empty
join-point stack: `VConv σ C P N R d e` (`Q.conv`) or `VCode σ C P N R [] δ e c` (`Q.code`), for
every conversion `C` (`chk_sound`). The fragment: variables, literals, `Nat.zero`, saturated
constructors, calls of declarations (`app`, through a pre-definition `appRec`, recursive calls
`recCall`) with the number parameters read off the arguments (`NatDen`, `RtNat`), projections,
metadata, erased type constants
(atoms that `srcErase` reads as `□`), local functions called in tail position and join points
(inlined at their calls and jumps), `return`, `let` (the
kernel term of the value found among the strict subterms, `strictSubs`), `cases`, `casesD`,
`natCases`, `natCasesD` (and `natCasesK`, `natCasesDK` on any discriminant when `Nat`'s
constructors are `Nat.zero` and `Nat.succ`), and the conversions δ of a definition and β on fixed arguments, or
at an argument that the unfolding does not use (`convStep`, `unusedStep`), before a
rule.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF EraseProof.Nest
open LcnfProof LcnfProof.Keq LcnfProof.Sim LcnfProof.Checked Pipeline
open LcnfProof.Total (RTy natOfTy)
open Front.Lcnf.Ex9 (spine_eq casesSideB casesSide_of casesDSide_of freshB fresh_params fresh_top)

namespace Front.Lcnf.Check

/-! ## Closed terms, number denotations -/

/-- No free variable. -/
def noFV : Expr → Bool
  | .fvar _ => false
  | .app f a => noFV f && noFV a
  | .lam _ t b _ | .forallE _ t b _ => noFV t && noFV b
  | .letE _ t v b _ => noFV t && noFV v && noFV b
  | .mdata _ e | .proj _ _ e => noFV e
  | _ => true

theorem fvOcc_of_noFV : ∀ (e : Expr), noFV e = true → ∀ q, fvOcc q e = false
  | .fvar _, h, _ => by simp [noFV] at h
  | .app f a, h, q => by
    simp only [noFV, Bool.and_eq_true] at h
    simp [fvOcc, fvOcc_of_noFV f h.1 q, fvOcc_of_noFV a h.2 q]
  | .lam _ t b _, h, q => by
    simp only [noFV, Bool.and_eq_true] at h
    simp [fvOcc, fvOcc_of_noFV t h.1 q, fvOcc_of_noFV b h.2 q]
  | .forallE _ t b _, h, q => by
    simp only [noFV, Bool.and_eq_true] at h
    simp [fvOcc, fvOcc_of_noFV t h.1 q, fvOcc_of_noFV b h.2 q]
  | .letE _ t v b _, h, q => by
    simp only [noFV, Bool.and_eq_true] at h
    simp [fvOcc, fvOcc_of_noFV t h.1.1 q, fvOcc_of_noFV v h.1.2 q, fvOcc_of_noFV b h.2 q]
  | .mdata _ e, h, q => by simp only [noFV] at h; simp [fvOcc, fvOcc_of_noFV e h q]
  | .proj _ _ e, h, q => by simp only [noFV] at h; simp [fvOcc, fvOcc_of_noFV e h q]
  | .bvar _, _, _ | .sort _, _, _ | .const .., _, _ | .lit _, _, _ | .mvar _, _, _ => rfl

/-- The parameters whose arguments pass `t` (number denotations). -/
def ngOf (t : Den → Bool) (ps : List FVarId) (ds : List Den) : List FVarId :=
  ((ps.zip ds).filter fun pd => t pd.2).map (·.1)

theorem ngOf_spec {t : Den → Bool} {ps : List FVarId} {ds : List Den} {q : FVarId}
    (h : q ∈ ngOf t ps ds) :
    ∃ (j : Nat) (d : Den), ps[j]? = some q ∧ ds[j]? = some d ∧ t d = true := by
  unfold ngOf at h
  obtain ⟨⟨p, d⟩, hm, rfl⟩ := List.mem_map.mp h
  obtain ⟨hz, hd⟩ := List.mem_filter.mp hm
  obtain ⟨j, hj, hjz⟩ := List.getElem_of_mem hz
  have hl : j < ps.length := by simp at hj; omega
  have hl' : j < ds.length := by simp at hj; omega
  have hz2 : (ps.zip ds)[j] = (ps[j]'hl, ds[j]'hl') := List.getElem_zip
  rw [hjz] at hz2
  simp only [Prod.mk.injEq] at hz2
  refine ⟨j, d, ?_, ?_, hd⟩
  · rw [List.getElem?_eq_getElem hl, hz2.1]
  · rw [List.getElem?_eq_getElem hl', hz2.2]

/-! ## Strict subterms -/

/-- The arguments of the saturated spine `g us es` that call-by-value evaluates. -/
def strictArgs (σ : EvalEnv) (g : Name) (us : List Level) (es : List Expr) :
    List Expr :=
  match σ.unfold? g with
  | some _ => es
  | none =>
    match recHead? σ g with
    | some (_, pre) => if es.length = lamArity pre then es else []
    | none =>
      match findDecl σ.decls g with
      | some (.ctorInfo cv) =>
        if (σ.casesOn? g).isNone ∧ es.length = cv.numParams + cv.numFields then es else []
      | some (.defnInfo _) =>
        match σ.casesOn? g with
        | some iv =>
          if es.length = casesArity iv ∧ iv.name ≠ ``Nat ∧
              (casesSortLevel iv us).all (fun l => !EvidentZero l) = true then
            (es[casesMajor iv]?).toList
          else []
        | none => []
      | _ => []

theorem strictArgs_spec {σ : EvalEnv} {g : Name} {us : List Level} {es : List Expr} {a e' : Expr}
    (ha : a ∈ strictArgs σ g us es) (h : StrictArg σ e' a) :
    StrictArg σ e' (mkAppN (.const g us) es.toArray) := by
  unfold strictArgs at ha
  split at ha
  · rename_i ci eg hu
    exact .deltaAll hu ha h
  · split at ha
    · rename_i ci pre hr
      split at ha
      · rename_i hl
        obtain ⟨h1, h2, h3, h4, -, h6, -⟩ := recHead_sound hr
        exact .deltaRec h1 h2 h3 h4 h6 hl ha h
      · cases ha
    · split at ha
      · rename_i cv hc
        split at ha
        · rename_i hl
          exact .ctor hc (Option.isNone_iff_eq_none.mp hl.1) hl.2 ha h
        · cases ha
      · rename_i dv hd
        split at ha
        · rename_i iv hiv
          split at ha
          · rename_i hl
            obtain ⟨h1, h2, h3⟩ := hl
            cases hm : es[casesMajor iv]? with
            | none => rw [hm] at ha; cases ha
            | some m =>
              rw [hm] at ha
              simp only [Option.toList_some, List.mem_singleton] at ha
              subst ha
              refine .cases hd hiv h1 h2 (fun l hl => ?_) hm h
              rw [hl] at h3; simpa using h3
          · cases ha
        · cases ha
      · cases ha

/-- `e` and, with fuel, the strict arguments of its spine, transitively. -/
def strictSubs (σ : EvalEnv) : Nat → Expr → List Expr
  | 0, e => [e]
  | n + 1, e => e :: match e.getAppFn with
    | .const g us => (strictArgs σ g us (argsOf e)).flatMap (strictSubs σ n)
    | _ => []

theorem strictSubs_spec {σ : EvalEnv} :
    ∀ (n : Nat) (e e' : Expr), e' ∈ strictSubs σ n e → StrictArg σ e' e
  | 0, e, e', h => by
    simp only [strictSubs, List.mem_singleton] at h; subst h; exact .refl
  | n + 1, e, e', h => by
    simp only [strictSubs, List.mem_cons] at h
    rcases h with rfl | h
    · exact .refl
    · split at h
      · rename_i g us hfn
        obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp h
        have := strictArgs_spec ha (strictSubs_spec n a e' hm)
        rw [← hfn, mkAppN_argsOf] at this
        exact this
      · cases h

/-- A saturated constructor spine (of a constructor that is not a recognized `casesOn`). -/
def ctorSpineB (σ : EvalEnv) (e : Expr) : Bool :=
  match e.getAppFn with
  | .const c _ =>
    match findDecl σ.decls c with
    | some (.ctorInfo cv) => σ.casesOn? c == none && (argsOf e).length == cv.numParams + cv.numFields
    | _ => false
  | _ => false

/-- Variables, λs, atom constants. -/
def fixedBase (σ : EvalEnv) : Expr → Bool
  | .fvar _ | .lam .. => true
  | .const c _ => σ.isAtom c
  | _ => false

theorem fixedArg_of_base {σ : EvalEnv} {C : Expr → Expr → Prop} {a : Expr}
    (h : fixedBase σ a = true) : FixedArg σ C a := by
  cases a with
  | fvar p => exact fixedArg_fvar p
  | lam n A b bi => exact fixedArg_lam n A b bi
  | const c us => exact fixedArg_atom h
  | _ => simp [fixedBase] at h

/-- Fixed arguments, decided: variables, λs, atom constants, and saturated constructor spines of
fixed arguments (to depth `n`). -/
def fixedBN (σ : EvalEnv) : Nat → Expr → Bool
  | 0, e => fixedBase σ e
  | n + 1, e => fixedBase σ e || (ctorSpineB σ e && (argsOf e).all (fixedBN σ n))

/-- Fixed arguments, decided (`fixedBN` to depth 3). -/
def fixedB (σ : EvalEnv) (e : Expr) : Bool := fixedBN σ 3 e

theorem fixedArg_of_BN {σ : EvalEnv} {C : Expr → Expr → Prop} :
    ∀ (n : Nat) {a : Expr}, fixedBN σ n a = true → FixedArg σ C a
  | 0, _, h => fixedArg_of_base h
  | n + 1, a, h => by
    simp only [fixedBN, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hsp, hall⟩
    · exact fixedArg_of_base h
    · unfold ctorSpineB at hsp
      split at hsp
      · rename_i c us hfn
        split at hsp
        · rename_i cv hcv
          simp only [Bool.and_eq_true, beq_iff_eq] at hsp
          have he := mkAppN_argsOf a
          rw [hfn] at he
          rw [← he]
          exact fixedArg_ctor hcv (by simpa using hsp.1) hsp.2
            (fun x hx => fixedArg_of_BN n (List.all_eq_true.mp hall x hx))
        · cases hsp
      · cases hsp

theorem fixedArg_of_B {σ : EvalEnv} {C : Expr → Expr → Prop} {a : Expr} (h : fixedB σ a = true) :
    FixedArg σ C a := fixedArg_of_BN 3 h

/-- Applications of an atom constant that is no constructor, `casesOn` or quotient and has no
special arity, to such applications (types such as `List Nat`), decided to depth `n`. -/
def atomAppB (σ : EvalEnv) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e =>
    match e.getAppFn with
    | .const c _ =>
      σ.isAtom c && (specialArity σ c).isNone && (σ.casesOn? c).isNone &&
        (match findDecl σ.decls c with
          | some (.ctorInfo _) => false
          | some (.quotInfo _) => false
          | _ => true) &&
        (argsOf e).all (atomAppB σ n)
    | _ => false

theorem map_eq_self_of {f : Expr → Expr} : ∀ {l : List Expr}, (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | x :: l, h => by
    rw [List.map_cons, h x List.mem_cons_self,
      map_eq_self_of (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem not_blocksCong_of_head {σ : EvalEnv} {c : Name} {us : List Level}
    (hcs : σ.casesOn? c = none) (hct : ∀ cv, findDecl σ.decls c ≠ some (.ctorInfo cv))
    (hq : ∀ qv, findDecl σ.decls c ≠ some (.quotInfo qv)) :
    ∀ {e : Expr}, e.getAppFn = .const c us → ¬ BlocksCong σ e := by
  intro e hfn hb
  have key : ∀ e : Expr, e.getAppFn = .const c us →
      ((∃ c us cv, e.getAppFn = .const c us ∧ findDecl σ.decls c = some (.ctorInfo cv)) ∨
        (∃ c us iv, e.getAppFn = .const c us ∧ σ.casesOn? c = some iv) ∨
        (∃ c us qv, e.getAppFn = .const c us ∧ findDecl σ.decls c = some (.quotInfo qv) ∧
          qv.kind = .ctor)) → False := by
    intro e hfn h
    rcases h with ⟨c', us', cv, h1, h2⟩ | ⟨c', us', iv, h1, h2⟩ | ⟨c', us', qv, h1, h2, -⟩
    · rw [hfn] at h1; cases h1; exact hct cv h2
    · rw [hfn] at h1; cases h1; rw [hcs] at h2; cases h2
    · rw [hfn] at h1; cases h1; exact hq qv h2
  cases e with
  | const => exact key _ hfn hb
  | app => exact key _ hfn hb
  | _ => simp [Expr.getAppFn] at hfn

theorem atomSpine_fixed_mkAppN {σ : EvalEnv} {C : Expr → Expr → Prop} {c : Name}
    {us : List Level} (ha : σ.isAtom c = true) (hsa : specialArity σ c = none)
    (hcs : σ.casesOn? c = none) (hct : ∀ cv, findDecl σ.decls c ≠ some (.ctorInfo cv))
    (hq : ∀ qv, findDecl σ.decls c ≠ some (.quotInfo qv)) :
    ∀ (as : List Expr), (∀ a ∈ as, SimIota.Fixed σ C a) →
      AtomSpine σ (mkAppN (.const c us) as.toArray) ∧
        SimIota.Fixed σ C (mkAppN (.const c us) as.toArray) := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro _; exact ⟨.const ha, SimIota.fixed_const ha⟩
  | append_singleton as a ih =>
    intro hf
    obtain ⟨hsp, hfx⟩ := ih (fun x hx => hf x (List.mem_append_left _ hx))
    rw [LcnfProof.Keq.mkAppN_snoc]
    refine ⟨.app hsp, SimIota.fixed_app (.spine hsp) hfx (hf a (by simp))
      (not_blocksCong_of_head hcs hct hq (SrcDefeq.getAppFn_mkAppN_const c us as)) ?_⟩
    intro c' us' ar hfn har
    rw [SrcDefeq.getAppFn_mkAppN_const] at hfn
    cases hfn
    rw [hsa] at har
    cases har

theorem atomApp_spec {σ : EvalEnv} {C : Expr → Expr → Prop} :
    ∀ (n : Nat) {e : Expr}, atomAppB σ n e = true →
      (∀ θ k, substF θ k e = e) ∧ SimIota.Fixed σ C e
  | 0, _, h => by simp [atomAppB] at h
  | n + 1, e, h => by
    unfold atomAppB at h
    split at h
    · rename_i c us hfn
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨ha, hsa⟩, hcs⟩, hcq⟩, hall⟩ := h
      have hargs : ∀ x ∈ argsOf e, (∀ θ k, substF θ k x = x) ∧ SimIota.Fixed σ C x :=
        fun x hx => atomApp_spec n (hall x hx)
      have hct : ∀ cv, findDecl σ.decls c ≠ some (.ctorInfo cv) := by
        intro cv hc; rw [hc] at hcq; cases hcq
      have hq : ∀ qv, findDecl σ.decls c ≠ some (.quotInfo qv) := by
        intro qv hc; rw [hc] at hcq; cases hcq
      have he := mkAppN_argsOf e
      rw [hfn] at he
      rw [← he]
      refine ⟨fun θ k => ?_, (atomSpine_fixed_mkAppN ha hsa hcs hct hq (argsOf e)
        (fun a ha => (hargs a ha).2)).2⟩
      rw [substF_mkAppN, substF_const, map_eq_self_of (fun x hx => (hargs x hx).1 θ k)]
    · simp at h

theorem vconv_erased_atomApp {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog}
    {N : List FVarId} {R : RCtx} {e : Expr} {n : Nat} (h : atomAppB σ n e = true)
    (hb : srcErase σ e [] = .box) : VConv σ C P N R .erased e :=
  .erased fun θ v hv => by
    obtain ⟨hs, hf⟩ := atomApp_spec (C := C) n h
    rw [hs θ 0] at hv
    rw [hf v hv]
    exact hb

/-- A saturated constructor spine of an inductive in `Prop` (a proof: `Eq.refl a`, `True.intro`). -/
def propCtorB (σ : EvalEnv) (e : Expr) : Bool :=
  match e.getAppFn with
  | .const k _ =>
    match findDecl σ.decls k with
    | some (.ctorInfo cv) => σ.propInd cv.induct && k != ``Nat.zero && k != ``Nat.succ &&
        (σ.casesOn? k).isNone && (argsOf e).length == cv.numParams + cv.numFields
    | _ => false
  | _ => false

theorem srcErase_propCtor {σ : EvalEnv} {k : Name} {us : List Level} {cv : ConstructorVal}
    (hk : findDecl σ.decls k = some (.ctorInfo cv)) (hp : σ.propInd cv.induct = true)
    (h0 : k ≠ ``Nat.zero) (h1 : k ≠ ``Nat.succ) (vs : List Expr) :
    srcErase σ (mkAppN (.const k us) vs.toArray) [] = .box := by
  rw [mkAppN_toArray, srcErase_foldl, List.append_nil]
  simp only [srcErase, h0, h1, if_false, foErase, hk, hp, if_true]

/-- **A proof constructor spine is erased.** -/
theorem vconv_erased_propCtor {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog}
    {N : List FVarId} {R : RCtx} {e : Expr} (h : propCtorB σ e = true) :
    VConv σ C P N R .erased e := by
  unfold propCtorB at h
  split at h
  · rename_i k us hfn
    split at h
    · rename_i cv hk
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none,
        beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hp, h0⟩, h1⟩, hc⟩, hl⟩ := h
      refine .erased fun θ v hv => ?_
      have he := mkAppN_argsOf e
      rw [hfn] at he
      rw [← he, substF_mkAppN, show substF θ 0 (.const k us) = .const k us from rfl] at hv
      by_cases hne : (argsOf e).map (substF θ 0) = []
      · rw [hne] at hv
        have hz : cv.numParams + cv.numFields = 0 := by
          rw [← hl]; simpa using hne
        rw [EraseProof.Nest.srcEval_ctor0_inv hk hz hc hv]
        exact srcErase_propCtor hk hp h0 h1 []
      · obtain ⟨vs, rfl, -, -⟩ := EraseProof.Nest.srcEval_ctor_inv hv hk
          (by rw [List.length_map]; exact hl) hne hc
        exact srcErase_propCtor hk hp h0 h1 vs
    · cases h
  · cases h

/-! ## Conversion steps -/

/-- δ of a definition on fixed arguments, β of a λ-spine on fixed arguments, or β on an unused
variable. -/
def convStep0 (σ : EvalEnv) (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const g us =>
    match σ.unfold? g with
    | some (ci, eg) =>
      if (argsOf e).length ≤ lamArity (Pure.instLevels ci.levelParams us eg) ∧
          noFV (Pure.instLevels ci.levelParams us eg) = true ∧
          (argsOf e).all (fixedB σ) = true then
        some (betaN (Pure.instLevels ci.levelParams us eg) (argsOf e))
      else none
    | none => none
  | .lam .. =>
    if 0 < (argsOf e).length ∧ (argsOf e).length ≤ lamArity e.getAppFn ∧
        (argsOf e).all (fixedB σ) = true then
      some (betaN e.getAppFn (argsOf e))
    else match e with
      | .app (.lam _ _ b _) a => if noBV 0 b = true then some (b.instantiate1' a) else none
      | _ => none
  | _ => none

theorem convStep0_sound {σ : EvalEnv} {C : Expr → Expr → Prop} {e e' : Expr}
    (h : convStep0 σ e = some e') :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 e) v → SrcEval σ C (substF θ 0 e') v := by
  unfold convStep0 at h
  split at h
  · rename_i g us hfn
    split at h
    · rename_i ci eg hu
      split at h
      · rename_i hc
        cases h
        have he := mkAppN_argsOf e
        rw [hfn] at he
        intro θ hθ v hv
        rw [← he] at hv
        exact conv_delta hu hc.1 (fvOcc_of_noFV _ hc.2.1)
          (fun a ha => fixedArg_of_B (List.all_eq_true.mp hc.2.2 a ha)) θ hθ v hv
      · cases h
    · cases h
  · rename_i n A b bi hfn
    split at h
    · rename_i hc
      cases h
      intro θ hθ v hv
      rw [← mkAppN_argsOf e] at hv
      exact conv_beta hc.2.1 (fun a ha => fixedArg_of_B (List.all_eq_true.mp hc.2.2 a ha))
        θ hθ v hv
    · split at h
      · rename_i n' A' b' bi' a
        split at h
        · rename_i hb
          cases h
          exact conv_beta_unused hb
        · cases h
      · cases h
  · cases h

/-- The option is a variable `x`. -/
def isFVarB (x : FVarId) : Option Expr → Bool
  | some (.fvar y) => y == x
  | _ => false

theorem isFVarB_spec {x : FVarId} {o : Option Expr} (h : isFVarB x o = true) : o = some (.fvar x) := by
  match o, h with
  | some (.fvar y), h => simp only [isFVarB, beq_iff_eq] at h; rw [h]

/-- The variable standing for the discriminant in `majorStep`. -/
def majorVar : FVarId := ⟨`_chk_major⟩

/-- δ of a definition whose arguments are fixed but one, the unfolding at a variable in place of
that argument a saturated `casesOn` with the variable exactly at its major premise: the
`casesOn` with the argument as its major premise (`conv_delta_major`). -/
def majorStep (σ : EvalEnv) (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const g us =>
    match σ.unfold? g with
    | some (ci, eg) =>
      match (argsOf e)[(argsOf e).findIdx (fun a => !fixedB σ a)]? with
      | some ej =>
        if (argsOf e).length ≤ lamArity (Pure.instLevels ci.levelParams us eg) ∧
            noFV (Pure.instLevels ci.levelParams us eg) = true ∧
            ((argsOf e).set ((argsOf e).findIdx (fun a => !fixedB σ a)) (.fvar majorVar)).all
              (fixedB σ) = true ∧
            (argsOf e).all (fun a => !fvOcc majorVar a) = true then
          match (betaN (Pure.instLevels ci.levelParams us eg)
              ((argsOf e).set ((argsOf e).findIdx (fun a => !fixedB σ a)) (.fvar majorVar))).getAppFn with
          | .const c us' =>
            match findDecl σ.decls c, σ.casesOn? c with
            | some (.defnInfo _), some iv =>
              let as' := argsOf (betaN (Pure.instLevels ci.levelParams us eg)
                ((argsOf e).set ((argsOf e).findIdx (fun a => !fixedB σ a)) (.fvar majorVar)))
              if as'.length = casesArity iv ∧ isFVarB majorVar as'[casesMajor iv]? = true ∧
                  (as'.set (casesMajor iv) (.bvar 0)).all (fun a => !fvOcc majorVar a) = true then
                some (mkAppN (.const c us') (as'.set (casesMajor iv) ej).toArray)
              else none
            | _, _ => none
          | _ => none
        else none
      | none => none
    | none => none
  | _ => none

theorem majorStep_sound {σ : EvalEnv} {C : Expr → Expr → Prop} {e e' : Expr}
    (h : majorStep σ e = some e') :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 e) v → SrcEval σ C (substF θ 0 e') v := by
  unfold majorStep at h
  split at h
  · rename_i g us hfn
    split at h
    · rename_i ci eg hu
      split at h
      · rename_i ej hj
        split at h
        · rename_i hc
          split at h
          · rename_i c us' hfn'
            split at h
            · rename_i dv iv hdef hcs
              dsimp only at h
              split at h
              · rename_i hc'
                cases h
                intro θ hθ v hv
                rw [← mkAppN_argsOf e, hfn] at hv
                refine conv_delta_major hu hc.1 (fvOcc_of_noFV _ hc.2.1) hj ?_ ?_ ?_ hdef hcs hc'.1
                  (isFVarB_spec hc'.2.1) ?_ θ hθ v hv
                · intro i a hi hij
                  apply fixedArg_of_B
                  apply List.all_eq_true.mp hc.2.2.1 a
                  apply List.mem_of_getElem?
                  rw [List.getElem?_set_ne (Ne.symm hij)]
                  exact hi
                · intro a ha
                  simpa using List.all_eq_true.mp hc.2.2.2 a ha
                · rw [← hfn']; exact (mkAppN_argsOf _).symm
                · intro i a hi him
                  have := List.all_eq_true.mp hc'.2.2 a (by
                    apply List.mem_of_getElem?
                    rw [List.getElem?_set_ne (Ne.symm him)]
                    exact hi)
                  simpa using this
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- δ of a definition whose arguments are fixed but one, where the β-reduct of the unfolding at a
variable in place of that argument does not mention the variable: the β-reduct
(`conv_delta_unused`). -/
def unusedStep (σ : EvalEnv) (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const g us =>
    match σ.unfold? g with
    | some (ci, eg) =>
      match (argsOf e)[(argsOf e).findIdx (fun a => !fixedB σ a)]? with
      | some _ =>
        if (argsOf e).length ≤ lamArity (Pure.instLevels ci.levelParams us eg) ∧
            noFV (Pure.instLevels ci.levelParams us eg) = true ∧
            ((argsOf e).set ((argsOf e).findIdx (fun a => !fixedB σ a)) (.fvar majorVar)).all
              (fixedB σ) = true ∧
            (argsOf e).all (fun a => !fvOcc majorVar a) = true ∧
            fvOcc majorVar (betaN (Pure.instLevels ci.levelParams us eg)
              ((argsOf e).set ((argsOf e).findIdx (fun a => !fixedB σ a)) (.fvar majorVar))) =
              false then
          some (betaN (Pure.instLevels ci.levelParams us eg)
            ((argsOf e).set ((argsOf e).findIdx (fun a => !fixedB σ a)) (.fvar majorVar)))
        else none
      | none => none
    | none => none
  | _ => none

theorem unusedStep_sound {σ : EvalEnv} {C : Expr → Expr → Prop} {e e' : Expr}
    (h : unusedStep σ e = some e') :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 e) v → SrcEval σ C (substF θ 0 e') v := by
  unfold unusedStep at h
  split at h
  · rename_i g us hfn
    split at h
    · rename_i ci eg hu
      split at h
      · rename_i ej hj
        split at h
        · rename_i hc
          cases h
          intro θ hθ v hv
          rw [← mkAppN_argsOf e, hfn] at hv
          refine conv_delta_unused hu hc.1 (fvOcc_of_noFV _ hc.2.1) hj ?_ ?_ hc.2.2.2.2 θ hθ v hv
          · intro i a hi hij
            apply fixedArg_of_B
            apply List.all_eq_true.mp hc.2.2.1 a
            apply List.mem_of_getElem?
            rw [List.getElem?_set_ne (Ne.symm hij)]
            exact hi
          · intro a ha
            simpa using List.all_eq_true.mp hc.2.2.2.1 a ha
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## Steps under a constructor -/

/-- A recursor of an inductive with fields whose minors ignore their induction hypotheses, read as
its `casesOn` (`recCasesStepF`), also under one more argument (`recCasesStepX`, the sparse
matchers' `else`), at a term headed by a constant named `….rec` (a cheap guard before the
lookups). -/
def recStepFX (σ : EvalEnv) (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const (.str _ "rec") _ =>
    (Middle.LcnfInit.RootRecF.recCasesStepF σ e).or (Middle.LcnfInit.RootRecX.recCasesStepX σ e)
  | _ => none

theorem recStepFX_sound {σ : EvalEnv} {C : Expr → Expr → Prop} {e e' : Expr}
    (h : recStepFX σ e = some e') :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 e) v → SrcEval σ C (substF θ 0 e') v := by
  unfold recStepFX at h
  split at h
  · cases h0 : Middle.LcnfInit.RootRecF.recCasesStepF σ e with
    | some e0 =>
      rw [h0, Option.some_or] at h
      cases h
      exact Middle.LcnfInit.RootRecF.recCasesStepF_sound h0
    | none =>
      rw [h0, Option.none_or] at h
      exact Middle.LcnfInit.RootRecX.recCasesStepX_sound h
  · cases h

/-- A step at an argument (`convStep0`, `majorStep`, `recCasesStep`, `recStepFX`). -/
def argStep (σ : EvalEnv) (a : Expr) : Option Expr :=
  (((convStep0 σ a).or (majorStep σ a)).or (recCasesStep σ a)).or (recStepFX σ a)

theorem argStep_sound {σ : EvalEnv} {C : Expr → Expr → Prop} {a a' : Expr} (h : argStep σ a = some a') :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 a) v → SrcEval σ C (substF θ 0 a') v := by
  unfold argStep at h
  cases h0 : convStep0 σ a with
  | some a0 =>
    rw [h0, Option.some_or, Option.some_or] at h
    cases h
    exact convStep0_sound h0
  | none =>
    rw [h0, Option.none_or] at h
    cases h1 : majorStep σ a with
    | some a1 =>
      rw [h1, Option.some_or] at h
      cases h
      exact majorStep_sound h1
    | none =>
      rw [h1, Option.none_or] at h
      cases h2 : recCasesStep σ a with
      | some a2 =>
        rw [h2, Option.some_or] at h
        cases h
        exact recCasesStep_sound h2
      | none =>
        rw [h2, Option.none_or] at h
        exact recStepFX_sound h

/-- The step of `srcEval_ctor_arg` at the first argument of a saturated constructor spine at
which `argStep` takes one. -/
def ctorArgStep (σ : EvalEnv) (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const c us =>
    match findDecl σ.decls c with
    | some (.ctorInfo cv) =>
      if σ.casesOn? c = none ∧ (argsOf e).length = cv.numParams + cv.numFields then
        match (argsOf e)[(argsOf e).findIdx (fun a => (argStep σ a).isSome)]? with
        | some a =>
          match argStep σ a with
          | some a' =>
            some (mkAppN (.const c us)
              ((argsOf e).set ((argsOf e).findIdx (fun a => (argStep σ a).isSome)) a').toArray)
          | none => none
        | none => none
      else none
    | _ => none
  | _ => none

theorem ctorArgStep_sound {σ : EvalEnv} {C : Expr → Expr → Prop} {e e' : Expr} (h : ctorArgStep σ e = some e') :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 e) v → SrcEval σ C (substF θ 0 e') v := by
  unfold ctorArgStep at h
  split at h
  · rename_i c us hfn
    split at h
    · rename_i cv hc
      split at h
      · rename_i hcond
        split at h
        · rename_i a ha
          split at h
          · rename_i a' hs
            cases h
            intro θ hθ v hv
            have he := mkAppN_argsOf e
            rw [hfn] at he
            rw [← he, substF_mkAppN, substF_const] at hv
            rw [substF_mkAppN, substF_const, List.map_set]
            exact srcEval_ctor_arg hc hcond.1 (by rw [List.length_map]; exact hcond.2)
              (by rw [List.getElem?_map, ha]; rfl) (argStep_sound hs θ hθ) hv
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- A step at a call argument: `argStep`, or a step at or below a constructor
(`ctorCasesStep`, `ctorCasesStepF`, `ctorArgStep`). -/
def argStep2 (σ : EvalEnv) (a : Expr) : Option Expr :=
  (((argStep σ a).or (ctorCasesStep σ a)).or (ctorCasesStepF σ a)).or (ctorArgStep σ a)

theorem argStep2_sound {σ : EvalEnv} {C : Expr → Expr → Prop} {a a' : Expr}
    (h : argStep2 σ a = some a') :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 a) v → SrcEval σ C (substF θ 0 a') v := by
  unfold argStep2 at h
  cases h0 : argStep σ a with
  | some a0 =>
    rw [h0, Option.some_or, Option.some_or, Option.some_or] at h
    cases h
    exact argStep_sound h0
  | none =>
    rw [h0, Option.none_or] at h
    cases h1 : ctorCasesStep σ a with
    | some a1 =>
      rw [h1, Option.some_or, Option.some_or] at h
      cases h
      exact ctorCasesStep_sound h1
    | none =>
      rw [h1, Option.none_or] at h
      cases h2 : ctorCasesStepF σ a with
      | some a2 =>
        rw [h2, Option.some_or] at h
        cases h
        exact ctorCasesStepF_sound h2
      | none =>
        rw [h2, Option.none_or] at h
        exact ctorArgStep_sound h

/-- An application whose head is a λ. -/
def betaRedexB (e : Expr) : Bool := e.isApp && e.getAppFn.isLambda

/-- An application whose head is named as an elaborated matcher (`f.match_1`). The step at a call
argument is tried only at such arguments: it is tried wherever a conversion is searched, and it
leads to `callCasesStep` only through a matcher (a restriction of the search; the step is sound at
every argument). -/
def matcherHeadB (a : Expr) : Bool :=
  match a.getAppFn with
  | .const (.str _ s) _ => s.startsWith "match_"
  | _ => false

/-- The body of a λ-abstraction below its binders. -/
def lamBodyOf : Expr → Expr
  | .lam _ _ b _ => lamBodyOf b
  | e => e

/-- An application headed by a recursor, or by a definition whose value is a recursor application
below its binders (`Bool.not`, defined by `Bool.rec`): the arguments at which `recCasesStep` may
take a step after δ. -/
def recLikeHeadB (σ : EvalEnv) (b : Expr) : Bool :=
  match b.getAppFn with
  | .const c _ =>
    match findDecl σ.decls c with
    | some (.recInfo _) => true
    | some (.defnInfo d) =>
      match (lamBodyOf d.value).getAppFn with
      | .const r _ =>
        match findDecl σ.decls r with
        | some (.recInfo _) => true
        | _ => false
      | _ => false
    | _ => false
  | _ => false

/-- A call argument at which `callArgStep` tries a step: headed by a matcher, or with an argument
headed by a matcher, a `casesOn` or a recursor (directly or after δ: `recLikeHeadB`; a constructor
around the `match`, `x :: acc`, `(!h) :: acc`). -/
def stepArgB (σ : EvalEnv) (a : Expr) : Bool :=
  matcherHeadB a || (argsOf a).any (fun b => matcherHeadB b || LcnfProof.Keq.casesHeadB σ b ||
    recLikeHeadB σ b)

/-- The step of `ArgStrict.set` at the first argument of a call (`callHeadB`) that `stepArgB`
selects, is not fixed and at which `argStep2` takes one: below the call, towards the `casesOn` of
the `match`, which `callCasesStep` then moves above the call. -/
def callArgStep (σ : EvalEnv) (e : Expr) : Option Expr :=
  if (argsOf e).any (stepArgB σ) then
    match e.getAppFn with
    | .const g us =>
      if callHeadB σ g us (argsOf e).length then
        match (argsOf e)[(argsOf e).findIdx
            (fun a => stepArgB σ a && !fixedB σ a && (argStep2 σ a).isSome)]? with
        | some a =>
          match argStep2 σ a with
          | some a' =>
            some (mkAppN (.const g us) ((argsOf e).set ((argsOf e).findIdx
              (fun a => stepArgB σ a && !fixedB σ a && (argStep2 σ a).isSome)) a').toArray)
          | none => none
        | none => none
      else none
    | _ => none
  else none

theorem callArgStep_sound {σ : EvalEnv} {C : Expr → Expr → Prop} {e e' : Expr}
    (h : callArgStep σ e = some e') :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 e) v → SrcEval σ C (substF θ 0 e') v := by
  unfold callArgStep at h
  split at h
  · split at h
    · rename_i g us hfn
      split at h
      · rename_i hhead
        split at h
        · rename_i a ha
          split at h
          · rename_i a' hs
            cases h
            intro θ hθ v hv
            have he := mkAppN_argsOf e
            rw [hfn] at he
            rw [← he, substF_mkAppN, substF_const] at hv
            rw [substF_mkAppN, substF_const, List.map_set]
            have hst := argStrict_of_callHeadB (by rw [List.length_map]; exact hhead) hv
            exact (hst.set (by rw [List.getElem?_map, ha]; rfl) (argStep2_sound hs θ hθ)).eval
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- A conversion step: metadata removed, `convStep0`, `majorStep`, `pushStep`, `projStep`,
`unusedStep`, a `casesOn` at a constructor argument moved above it (`ctorCasesStep`), a step at
a constructor argument (`ctorArgStep`), the same two at a call argument (`callCasesStep`,
`callArgStep`), and the moves for inductives with fields (`ctorCasesStepF`, `callCasesStepF`). -/
def convStepA (σ : EvalEnv) (e : Expr) : Option Expr :=
  match e with
  | .mdata _ e' => some e'
  | _ => ((((((((((convStep0 σ e).or (majorStep σ e)).or (pushStep σ e)).or (Init.projStep σ e)).or
      (unusedStep σ e)).or (ctorCasesStep σ e)).or (ctorCasesStepF σ e)).or (ctorArgStep σ e)).or
      (callCasesStep σ e)).or (callCasesStepF σ e)).or (callArgStep σ e)

theorem convStepA_sound {σ : EvalEnv} {C : Expr → Expr → Prop} {e e' : Expr}
    (h : convStepA σ e = some e') :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 e) v → SrcEval σ C (substF θ 0 e') v := by
  unfold convStepA at h
  split at h
  · rename_i m x
    cases h
    intro θ _ v hv
    simp only [substF] at hv
    exact srcEval_mdata_inv hv
  · cases h0 : convStep0 σ e with
    | some e0 =>
      rw [h0, Option.some_or, Option.some_or, Option.some_or, Option.some_or, Option.some_or,
        Option.some_or, Option.some_or, Option.some_or, Option.some_or, Option.some_or] at h
      cases h
      exact convStep0_sound h0
    | none =>
      rw [h0, Option.none_or] at h
      cases h1 : majorStep σ e with
      | some e1 =>
        rw [h1, Option.some_or, Option.some_or, Option.some_or, Option.some_or, Option.some_or,
          Option.some_or, Option.some_or, Option.some_or, Option.some_or] at h
        cases h
        exact majorStep_sound h1
      | none =>
        rw [h1, Option.none_or] at h
        cases h2 : pushStep σ e with
        | some e2 =>
          rw [h2, Option.some_or, Option.some_or, Option.some_or, Option.some_or, Option.some_or,
            Option.some_or, Option.some_or, Option.some_or] at h
          cases h
          exact pushStep_sound h2
        | none =>
          rw [h2, Option.none_or] at h
          cases h3 : Init.projStep σ e with
          | some e3 =>
            rw [h3, Option.some_or, Option.some_or, Option.some_or, Option.some_or, Option.some_or,
              Option.some_or, Option.some_or] at h
            cases h
            intro θ _ v hv
            exact Init.projStep_sound h3 θ v hv
          | none =>
            rw [h3, Option.none_or] at h
            cases h4 : unusedStep σ e with
            | some e4 =>
              rw [h4, Option.some_or, Option.some_or, Option.some_or, Option.some_or, Option.some_or, Option.some_or] at h
              cases h
              exact unusedStep_sound h4
            | none =>
              rw [h4, Option.none_or] at h
              cases h5 : ctorCasesStep σ e with
              | some e5 =>
                rw [h5, Option.some_or, Option.some_or, Option.some_or, Option.some_or, Option.some_or] at h
                cases h
                exact ctorCasesStep_sound h5
              | none =>
                rw [h5, Option.none_or] at h
                cases h5f : ctorCasesStepF σ e with
                | some e5f =>
                  rw [h5f, Option.some_or, Option.some_or, Option.some_or, Option.some_or] at h
                  cases h
                  exact ctorCasesStepF_sound h5f
                | none =>
                  rw [h5f, Option.none_or] at h
                  cases h6 : ctorArgStep σ e with
                  | some e6 =>
                    rw [h6, Option.some_or, Option.some_or, Option.some_or] at h
                    cases h
                    exact ctorArgStep_sound h6
                  | none =>
                    rw [h6, Option.none_or] at h
                    cases h7 : callCasesStep σ e with
                    | some e7 =>
                      rw [h7, Option.some_or, Option.some_or] at h
                      cases h
                      exact callCasesStep_sound h7
                    | none =>
                      rw [h7, Option.none_or] at h
                      cases h8 : callCasesStepF σ e with
                      | some e8 =>
                        rw [h8, Option.some_or] at h
                        cases h
                        exact callCasesStepF_sound h8
                      | none =>
                        rw [h8, Option.none_or] at h
                        exact callArgStep_sound h

/-- `recCasesStep` (then `recStepFX`) at a term headed by a recursor (a constant named `….rec`; the
name is a cheap guard before the lookups): `!b` at the top of a declaration, where LCNF has
`cases b`. -/
def recTopStep (σ : EvalEnv) (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const (.str _ "rec") _ => (recCasesStep σ e).or (recStepFX σ e)
  | _ => none

/-- `convStepA`, then `recTopStep`. -/
def convStep (σ : EvalEnv) (e : Expr) : Option Expr := (convStepA σ e).or (recTopStep σ e)

theorem convStep_sound {σ : EvalEnv} {C : Expr → Expr → Prop} {e e' : Expr}
    (h : convStep σ e = some e') :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 e) v → SrcEval σ C (substF θ 0 e') v := by
  unfold convStep at h
  cases h0 : convStepA σ e with
  | some e0 =>
    rw [h0, Option.some_or] at h
    cases h
    exact convStepA_sound h0
  | none =>
    rw [h0, Option.none_or] at h
    unfold recTopStep at h
    split at h
    · cases h1 : recCasesStep σ e with
      | some e1 =>
        rw [h1, Option.some_or] at h
        cases h
        exact recCasesStep_sound h1
      | none =>
        rw [h1, Option.none_or] at h
        exact recStepFX_sound h
    · cases h

/-! ## δ at two arguments that are not fixed (`orStep`) -/

/-- The second variable of `orStep`. -/
def majorVar2 : FVarId := ⟨`_chk_major2⟩

/-- `convStep0`, at most `n` times. -/
def conv0Iter (σ : EvalEnv) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => match convStep0 σ e with
    | some e' => conv0Iter σ n e'
    | none => e

theorem conv0Iter_sound {σ : EvalEnv} {C : Expr → Expr → Prop} :
    ∀ (n : Nat) (e : Expr), ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 e) v →
      SrcEval σ C (substF θ 0 (conv0Iter σ n e)) v
  | 0, _, _, _, _, h => h
  | n + 1, e, θ, hθ, v, h => by
    unfold conv0Iter
    split
    · rename_i e' he
      exact conv0Iter_sound n e' θ hθ v (convStep0_sound he θ hθ v h)
    · exact h

/-- The constructors of the inductive have no fields. -/
def enumB (σ : EvalEnv) (iv : InductiveVal) : Bool :=
  σ.decls.all fun ci => match ci with
    | .ctorInfo cv => cv.induct != iv.name || cv.numFields == 0
    | _ => true

theorem enum_of_B {σ : EvalEnv} {iv : InductiveVal} (h : enumB σ iv = true) :
    ∀ k cv, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
      cv.numFields = 0 := by
  intro k cv hk hind
  unfold findDecl at hk
  have hmem := List.mem_of_find?_eq_some hk
  have := List.all_eq_true.mp h _ hmem
  simp only [hind, bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
  exact this

/-- The alternatives (the arguments after the major premise) normalized by `conv0Iter`. -/
def normAlts (σ : EvalEnv) (iv : InductiveVal) (as : List Expr) : List Expr :=
  (List.range as.length).zipWith (fun i a => if casesMajor iv < i then conv0Iter σ 4 a else a) as

theorem normAlts_length (σ : EvalEnv) (iv : InductiveVal) (as : List Expr) :
    (normAlts σ iv as).length = as.length := by
  simp [normAlts]

theorem normAlts_getElem? (σ : EvalEnv) (iv : InductiveVal) (as : List Expr) (i : Nat) :
    (normAlts σ iv as)[i]? =
      as[i]?.map (fun a => if casesMajor iv < i then conv0Iter σ 4 a else a) := by
  unfold normAlts
  rw [List.getElem?_zipWith]
  by_cases hi : i < as.length
  · simp [hi, List.getElem?_range]
  · simp [List.getElem?_eq_none (by omega : as.length ≤ i)]

/-- Every alternative is the variable `y` or mentions neither `x` nor `y`. -/
def altsOkB (iv : InductiveVal) (as : List Expr) (x y : FVarId) : Bool :=
  ((List.range as.length).zip as).all fun ia =>
    !(decide (casesMajor iv < ia.1)) || isFVarOf y ia.2 || (!fvOcc x ia.2 && !fvOcc y ia.2)

theorem altsOk_spec {iv : InductiveVal} {as : List Expr} {x y : FVarId}
    (h : altsOkB iv as x y = true) :
    ∀ i a, casesMajor iv < i → as[i]? = some a →
      a = .fvar y ∨ (fvOcc x a = false ∧ fvOcc y a = false) := by
  intro i a hi ha
  have hil : i < as.length := (List.getElem?_eq_some_iff.mp ha).1
  have hmem : (i, a) ∈ (List.range as.length).zip as := by
    apply List.mem_of_getElem? (i := i)
    rw [List.getElem?_zip_eq_some]
    exact ⟨by simp [List.getElem?_range, hil], ha⟩
  have := List.all_eq_true.mp h _ hmem
  simp only [hi, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true'] at this
  rcases this with h1 | h2
  · exact .inl (isFVarOf_iff.mp h1)
  · exact .inr h2

/-- δ of a definition whose arguments are fixed but two, the unfolding at variables `majorVar`,
`majorVar2` in their places, normalized by `conv0Iter` (and its alternatives too), a saturated
`casesOn` of an inductive without fields, with the first variable at its major premise and
alternatives that are the second or mention neither: the `casesOn` with the first argument at its
major premise and the second at those alternatives (`conv_delta_or`). -/
def orStep (σ : EvalEnv) (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const g us =>
    match σ.unfold? g with
    | some (ci, eg) =>
      match (argsOf e)[(argsOf e).findIdx (fun a => !fixedB σ a)]?,
          (argsOf e)[(argsOf e).findIdx (fun a => !fixedB σ a) + 1 +
            ((argsOf e).drop ((argsOf e).findIdx (fun a => !fixedB σ a) + 1)).findIdx
              (fun a => !fixedB σ a)]? with
      | some A, some B =>
        if (argsOf e).length ≤ lamArity (Pure.instLevels ci.levelParams us eg) ∧
            noFV (Pure.instLevels ci.levelParams us eg) = true ∧
            (((argsOf e).set ((argsOf e).findIdx (fun a => !fixedB σ a)) (.fvar majorVar)).set
              ((argsOf e).findIdx (fun a => !fixedB σ a) + 1 +
                ((argsOf e).drop ((argsOf e).findIdx (fun a => !fixedB σ a) + 1)).findIdx
                  (fun a => !fixedB σ a)) (.fvar majorVar2)).all (fixedB σ) = true ∧
            (argsOf e).all (fun a => !fvOcc majorVar a && !fvOcc majorVar2 a) = true then
          match (conv0Iter σ 4 (betaN (Pure.instLevels ci.levelParams us eg)
              (((argsOf e).set ((argsOf e).findIdx (fun a => !fixedB σ a)) (.fvar majorVar)).set
                ((argsOf e).findIdx (fun a => !fixedB σ a) + 1 +
                  ((argsOf e).drop ((argsOf e).findIdx (fun a => !fixedB σ a) + 1)).findIdx
                    (fun a => !fixedB σ a)) (.fvar majorVar2)))).getAppFn with
          | .const c us' =>
            match findDecl σ.decls c, σ.casesOn? c with
            | some (.defnInfo _), some iv =>
              if (normAlts σ iv (argsOf (conv0Iter σ 4 (betaN (Pure.instLevels ci.levelParams us eg)
                    (((argsOf e).set ((argsOf e).findIdx (fun a => !fixedB σ a)) (.fvar majorVar)).set
                      ((argsOf e).findIdx (fun a => !fixedB σ a) + 1 +
                        ((argsOf e).drop ((argsOf e).findIdx (fun a => !fixedB σ a) + 1)).findIdx
                          (fun a => !fixedB σ a)) (.fvar majorVar2)))))).length = casesArity iv ∧
                  iv.name ≠ ``Nat ∧ enumB σ iv = true ∧
                  isFVarB majorVar (normAlts σ iv (argsOf (conv0Iter σ 4 (betaN
                    (Pure.instLevels ci.levelParams us eg)
                    (((argsOf e).set ((argsOf e).findIdx (fun a => !fixedB σ a)) (.fvar majorVar)).set
                      ((argsOf e).findIdx (fun a => !fixedB σ a) + 1 +
                        ((argsOf e).drop ((argsOf e).findIdx (fun a => !fixedB σ a) + 1)).findIdx
                          (fun a => !fixedB σ a)) (.fvar majorVar2))))))[casesMajor iv]? = true ∧
                  altsOkB iv (normAlts σ iv (argsOf (conv0Iter σ 4 (betaN
                    (Pure.instLevels ci.levelParams us eg)
                    (((argsOf e).set ((argsOf e).findIdx (fun a => !fixedB σ a)) (.fvar majorVar)).set
                      ((argsOf e).findIdx (fun a => !fixedB σ a) + 1 +
                        ((argsOf e).drop ((argsOf e).findIdx (fun a => !fixedB σ a) + 1)).findIdx
                          (fun a => !fixedB σ a)) (.fvar majorVar2)))))) majorVar majorVar2 = true then
                some (mkAppN (.const c us') (orArgs iv (normAlts σ iv (argsOf (conv0Iter σ 4 (betaN
                  (Pure.instLevels ci.levelParams us eg)
                  (((argsOf e).set ((argsOf e).findIdx (fun a => !fixedB σ a)) (.fvar majorVar)).set
                    ((argsOf e).findIdx (fun a => !fixedB σ a) + 1 +
                      ((argsOf e).drop ((argsOf e).findIdx (fun a => !fixedB σ a) + 1)).findIdx
                        (fun a => !fixedB σ a)) (.fvar majorVar2)))))) A B majorVar2).toArray)
              else none
            | _, _ => none
          | _ => none
        else none
      | _, _ => none
    | none => none
  | _ => none

/-- The conversion of `orStep`, for given positions and normal form. -/
theorem orStep_conv {σ : EvalEnv} {C : Expr → Expr → Prop} {g : Name} {us : List Level}
    {ci : ConstantInfo} {eg : Expr} {es : List Expr} {j k : Nat} {A B : Expr}
    {c : Name} {us' : List Level} {dv : DefinitionVal} {iv : InductiveVal}
    (hu : σ.unfold? g = some (ci, eg)) (hA : es[j]? = some A) (hB : es[k]? = some B)
    (hjk : j ≠ k)
    (hc : es.length ≤ lamArity (Pure.instLevels ci.levelParams us eg) ∧
      noFV (Pure.instLevels ci.levelParams us eg) = true ∧
      ((es.set j (.fvar majorVar)).set k (.fvar majorVar2)).all (fixedB σ) = true ∧
      es.all (fun a => !fvOcc majorVar a && !fvOcc majorVar2 a) = true)
    (hfn : (conv0Iter σ 4 (betaN (Pure.instLevels ci.levelParams us eg)
      ((es.set j (.fvar majorVar)).set k (.fvar majorVar2)))).getAppFn = .const c us')
    (hdef : findDecl σ.decls c = some (.defnInfo dv)) (hcs : σ.casesOn? c = some iv)
    (hc' : (normAlts σ iv (argsOf (conv0Iter σ 4 (betaN (Pure.instLevels ci.levelParams us eg)
        ((es.set j (.fvar majorVar)).set k (.fvar majorVar2)))))).length = casesArity iv ∧
      iv.name ≠ ``Nat ∧ enumB σ iv = true ∧
      isFVarB majorVar (normAlts σ iv (argsOf (conv0Iter σ 4 (betaN
        (Pure.instLevels ci.levelParams us eg)
        ((es.set j (.fvar majorVar)).set k (.fvar majorVar2))))))[casesMajor iv]? = true ∧
      altsOkB iv (normAlts σ iv (argsOf (conv0Iter σ 4 (betaN
        (Pure.instLevels ci.levelParams us eg)
        ((es.set j (.fvar majorVar)).set k (.fvar majorVar2)))))) majorVar majorVar2 = true) :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 (mkAppN (.const g us) es.toArray)) v →
      SrcEval σ C (substF θ 0 (mkAppN (.const c us') (orArgs iv (normAlts σ iv (argsOf
        (conv0Iter σ 4 (betaN (Pure.instLevels ci.levelParams us eg)
          ((es.set j (.fvar majorVar)).set k (.fvar majorVar2)))))) A B majorVar2).toArray)) v := by
  obtain ⟨hl, hcl, hfx, hxe⟩ := hc
  obtain ⟨hlen, hnat, hen, hmaj, hok⟩ := hc'
  have hxy : majorVar ≠ majorVar2 := by
    intro h; simp [majorVar, majorVar2] at h
  refine conv_delta_or hu hl (fvOcc_of_noFV _ hcl) hA hB hjk hxy ?_ ?_ ?_ hdef hcs hlen hnat
    (enum_of_B hen) (isFVarB_spec hmaj) (altsOk_spec hok)
  · intro i a hi hij hik
    apply fixedArg_of_B
    apply List.all_eq_true.mp hfx a
    apply List.mem_of_getElem? (i := i)
    rw [List.getElem?_set_ne (Ne.symm hik), List.getElem?_set_ne (Ne.symm hij)]
    exact hi
  · intro a ha
    have := List.all_eq_true.mp hxe a ha
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this
  · intro θ hθ v hv
    have h1 := conv0Iter_sound (C := C) 4 _ θ hθ v hv
    rw [← mkAppN_argsOf (conv0Iter σ 4 _), hfn, substF_mkAppN, substF_const] at h1
    rw [substF_mkAppN, substF_const]
    have hlen0 : (argsOf (conv0Iter σ 4 (betaN (Pure.instLevels ci.levelParams us eg)
        ((es.set j (.fvar majorVar)).set k (.fvar majorVar2))))).length = casesArity iv := by
      rw [← normAlts_length σ iv]; exact hlen
    refine srcEval_cases_enum hdef hcs (by simpa using hlen0) (by simp [normAlts_length]) hnat
      (enum_of_B hen) ?_ ?_ h1
    · intro m m' w hm hm' hw
      rw [List.getElem?_map] at hm hm'
      rw [normAlts_getElem?] at hm'
      cases hai : (argsOf (conv0Iter σ 4 (betaN (Pure.instLevels ci.levelParams us eg)
          ((es.set j (.fvar majorVar)).set k (.fvar majorVar2)))))[casesMajor iv]? with
      | none => rw [hai] at hm; cases hm
      | some a0 =>
        rw [hai] at hm hm'
        simp only [Option.map_some, Option.some.injEq, lt_irrefl, if_false] at hm hm'
        subst hm hm'
        exact hw
    · intro i a a' w hi ha ha' hw
      rw [List.getElem?_map] at ha ha'
      rw [normAlts_getElem?] at ha'
      cases hai : (argsOf (conv0Iter σ 4 (betaN (Pure.instLevels ci.levelParams us eg)
          ((es.set j (.fvar majorVar)).set k (.fvar majorVar2)))))[i]? with
      | none => rw [hai] at ha; cases ha
      | some a0 =>
        rw [hai] at ha ha'
        simp only [Option.map_some, Option.some.injEq, hi, if_true] at ha ha'
        subst ha ha'
        exact conv0Iter_sound 4 a0 θ hθ w hw

theorem orStep_sound {σ : EvalEnv} {C : Expr → Expr → Prop} {e e' : Expr}
    (h : orStep σ e = some e') :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 e) v → SrcEval σ C (substF θ 0 e') v := by
  unfold orStep at h
  split at h
  · rename_i g us hfn
    split at h
    · rename_i ci eg hu
      split at h
      · rename_i A B hA hB
        split at h
        · rename_i hc
          split at h
          · rename_i c us' hfn'
            split at h
            · rename_i dv iv hdef hcs
              split at h
              · rename_i hc'
                cases h
                intro θ hθ v hv
                rw [← mkAppN_argsOf e, hfn] at hv
                exact orStep_conv hu hA hB (by omega) hc hfn' hdef hcs hc' θ hθ v hv
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- The constructors of `S` are constructors of the program (for `VConv.proj`). -/
def projCtorsB (σ : EvalEnv) (P : Prog) (S : Name) : Bool :=
  match findDecl σ.decls S with
  | some (.inductInfo iv) => Ex3.ctorsInB σ.decls S iv.ctors && iv.ctors.all fun c =>
      c != ``Nat.zero && c != ``Nat.succ && match findDecl σ.decls c with
        | some (.ctorInfo cv) => P.ctor? c == some (cv.numParams, cv.numFields)
        | _ => false
  | _ => false

theorem projCtors_of_B {σ : EvalEnv} {P : Prog} {S : Name} (h : projCtorsB σ P S = true) :
    ∀ c cv, findDecl σ.decls c = some (.ctorInfo cv) → cv.induct = S →
      c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ ∧ P.ctor? c = some (cv.numParams, cv.numFields) := by
  intro c cv hc hi
  unfold projCtorsB at h
  split at h
  · rename_i iv hiv
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hn, hall⟩ := h
    have hm := Ex3.ctor_mem hn hc hi
    have := hall c hm
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, hc, beq_iff_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · cases h

/-! ## The checker -/

/-- An obligation of the code relation (empty join-point stack). -/
inductive Q where
  | conv (N : List FVarId) (R : RCtx) (d : Den) (e : Expr)
  | code (N : List FVarId) (R : RCtx) (δ : DEnv) (e : Expr) (c : Code .pure)

/-- The obligation, as a proposition. -/
def Q.holds (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) : Q → Prop
  | .conv N R d e => VConv σ C P N R d e
  | .code N R δ e c => VCode σ C P N R [] δ e c

/-- The head constant and levels of a spine, if any. -/
def headOf (e : Expr) : Option (Name × List Level) :=
  match e.getAppFn with
  | .const c us => some (c, us)
  | _ => none

/-- The fuel of the freshness check. -/
def freshFuel : Nat := 64

/-- The erased denotation. -/
def isErasedD : Den → Bool
  | .erased => true
  | _ => false

theorem isErasedD_spec : ∀ {d : Den}, isErasedD d = true → d = .erased
  | .erased, _ => rfl

/-- Decides `NatCtors σ`: every constructor of `Nat` among the declarations of `σ` is `Nat.zero`
or `Nat.succ`. -/
def natCtorsB (σ : EvalEnv) : Bool :=
  σ.decls.all fun ci => match ci with
    | .ctorInfo cv => cv.induct != ``Nat || ci.name == ``Nat.zero || ci.name == ``Nat.succ
    | _ => true

theorem natCtors_of_B {σ : EvalEnv} (h : natCtorsB σ = true) : NatCtors σ := by
  intro K cv hK hind
  unfold findDecl at hK
  have hmem := List.mem_of_find?_eq_some hK
  have hname := List.find?_some hK
  have := List.all_eq_true.mp h _ hmem
  simp only [beq_iff_eq] at hname
  simp only [hind, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at this
  rw [← hname]
  exact this

/-- The arguments of a call at the positions of `fx` are the closed terms of `fx`, which are fixed
(`appF`, `appRecF`, `recCall`). -/
def fxChk (σ : EvalEnv) (fx : List (Nat × Expr)) (es : List Expr) : Bool :=
  fx.all fun jt => (match es[jt.1]? with
    | some e => exprEqB e jt.2
    | none => false) && noFV jt.2 && fixedB σ jt.2

theorem fxChk_sound {σ : EvalEnv} {C : Expr → Expr → Prop} {fx : List (Nat × Expr)}
    {es : List Expr} (h : fxChk σ fx es = true) :
    ∀ jt ∈ fx, es[jt.1]? = some jt.2 ∧ (∀ q, fvOcc q jt.2 = false) ∧ SimIota.Fixed σ C jt.2 := by
  intro jt hjt
  have := List.all_eq_true.mp h jt hjt
  simp only [Bool.and_eq_true] at this
  obtain ⟨⟨he, hcl⟩, hfx⟩ := this
  refine ⟨?_, fvOcc_of_noFV _ hcl, ?_⟩
  · cases hj : es[jt.1]? with
    | none => rw [hj] at he; cases he
    | some e => rw [hj] at he; rw [exprEqB_eq he]
  · have := fixedArg_of_B (C := C) hfx [] (fun p a h => by simp [sfind] at h)
    rwa [substF_nil] at this

/-- The argument of a recursive call is the constructor `k` applied to closed fixed arguments of
size `0` (the first `np`) and to the fields `ps` of the refined variable `e = (y, np, ps)`
(`VConv.recCallC`). -/
def rbArgB (σ : EvalEnv) (e : FVarId × Nat × List FVarId) (ei : Expr) : Bool :=
  match headOf ei with
  | some (k, kus) =>
    match findDecl σ.decls k with
    | some (.ctorInfo kcv) =>
      (σ.casesOn? k).isNone && ((argsOf ei).take e.2.1).length == e.2.1 &&
        e.2.1 + e.2.2.length == kcv.numParams + kcv.numFields &&
        ((argsOf ei).take e.2.1).all (fun p => noFV p && fixedB σ p && LcnfProof.Total.vsz p == 0) &&
        exprEqB ei (mkAppN (.const k kus) ((argsOf ei).take e.2.1 ++ e.2.2.map Expr.fvar).toArray)
    | _ => false
  | none => false

theorem rbArgB_sound {σ : EvalEnv} {C : Expr → Expr → Prop} {e : FVarId × Nat × List FVarId}
    {ei : Expr} (h : rbArgB σ e ei = true) :
    ∃ (k : Name) (kcv : ConstructorVal) (kus : List Level) (pars : List Expr),
      ei = mkAppN (.const k kus) (pars ++ e.2.2.map Expr.fvar).toArray ∧
      findDecl σ.decls k = some (.ctorInfo kcv) ∧ σ.casesOn? k = none ∧
      pars.length + e.2.2.length = kcv.numParams + kcv.numFields ∧ pars.length = e.2.1 ∧
      ∀ p ∈ pars, (∀ q, fvOcc q p = false) ∧ SimIota.Fixed σ C p ∧ LcnfProof.Total.vsz p = 0 := by
  unfold rbArgB at h
  split at h
  · rename_i k kus _
    split at h
    · rename_i kcv hk
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨hcs, hl⟩, hn⟩, hall⟩, hex⟩ := h
      refine ⟨k, kcv, kus, (argsOf ei).take e.2.1, exprEqB_eq hex, hk,
        Option.isNone_iff_eq_none.mp hcs, by omega, hl, ?_⟩
      intro p hp
      obtain ⟨⟨hcl, hfx⟩, hz⟩ := hall p hp
      refine ⟨fvOcc_of_noFV _ hcl, ?_, hz⟩
      have := fixedArg_of_B (C := C) hfx [] (fun p a h => by simp [sfind] at h)
      rwa [substF_nil] at this
    · cases h
  · cases h

/-- The positions of the type parameters (LCNF type a sort) whose denotations are erased and whose
arguments are closed fixed terms (type arguments at a monomorphic call site). -/
def fxOf (σ : EvalEnv) (dg : Decl .pure) (ds : List Den) (es : List Expr) : List (Nat × Expr) :=
  ((List.range es.length).zip es).filterMap fun je =>
    if (dg.params[je.1]?.map (·.type.isSort)) == some true &&
        (ds[je.1]?.map isErasedD) == some true && noFV je.2 && fixedB σ je.2 then some je
    else none

/-! ## Proved callee obligations -/

/-- A callee obligation that the decision procedure takes as proved (`CKey.Holds`): the code
relation of the body of `g` at the levels `us`, through its pre-definition with the decreasing
parameter of index `i` (`some i`, rule `appRec`) or through its unfolding (`none`, rule `app`),
with the number parameters `Ng` and the typed parameters `Tg`. A call site uses it when its own
number and typed parameters include these, so that a callee is checked once, not at every call
(the kernel evaluation of the check of a program with many calls then stays within memory). -/
structure CKey where
  g : Name
  us : List Level
  i : Option Nat
  Ng : List FVarId
  Tg : List (FVarId × RTy)

/-- The obligation of a key holds. -/
def CKey.Holds (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (k : CKey) : Prop :=
  ∀ dg body, P.decl? k.g = some dg → dg.value = .code body →
    (∀ i ci pre p, k.i = some i → recHead? σ k.g = some (ci, pre) → (declParams dg)[i]? = some p →
      VCode σ C P k.Ng ⟨some ⟨k.g, k.us, Pure.instLevels ci.levelParams k.us pre, declParams dg,
        k.Ng, i, [], k.Tg⟩, [p], [], [], k.Tg⟩ [] []
        (betaN (Pure.instLevels ci.levelParams k.us pre) ((declParams dg).map .fvar)) body) ∧
    (∀ ci eg, k.i = none → σ.unfold? k.g = some (ci, eg) →
      VCode σ C P k.Ng ⟨.none, [], [], [], k.Tg⟩ [] []
        (betaN (Pure.instLevels ci.levelParams k.us eg) ((declParams dg).map .fvar)) body)

/-- The key of `g` in the mode `i` in the table. -/
def findKey (K : List CKey) (g : Name) (i : Option Nat) : Option CKey :=
  K.find? fun k => k.g == g && k.i == i

theorem findKey_spec {K : List CKey} {g : Name} {i : Option Nat} {k : CKey}
    (h : findKey K g i = some k) : k ∈ K ∧ k.g = g ∧ k.i = i := by
  unfold findKey at h
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

/-- Inclusion of lists of variables. -/
def subB (a b : List FVarId) : Bool := a.all (b.contains ·)

theorem subB_spec {a b : List FVarId} (h : subB a b = true) : ∀ x ∈ a, x ∈ b := by
  intro x hx
  have := List.all_eq_true.mp h x hx
  simpa using this

/-- Inclusion of typing contexts. -/
def subTB (a b : List (FVarId × RTy)) : Bool := a.all (b.contains ·)

theorem subTB_spec {a b : List (FVarId × RTy)} (h : subTB a b = true) : ∀ x ∈ a, x ∈ b := by
  intro x hx
  have := List.all_eq_true.mp h x hx
  simpa using this

/-- The obligation of a key, if its declaration has code. -/
def keyQ (σ : EvalEnv) (P : Prog) (k : CKey) : Option Q :=
  match P.decl? k.g with
  | some dg =>
    match dg.value with
    | .code body =>
      match k.i with
      | some i =>
        match recHead? σ k.g, (declParams dg)[i]? with
        | some (ci, pre), some p =>
          some (.code k.Ng ⟨some ⟨k.g, k.us, Pure.instLevels ci.levelParams k.us pre, declParams dg,
            k.Ng, i, [], k.Tg⟩, [p], [], [], k.Tg⟩ []
            (betaN (Pure.instLevels ci.levelParams k.us pre) ((declParams dg).map .fvar)) body)
        | _, _ => none
      | none =>
        match σ.unfold? k.g with
        | some (ci, eg) =>
          some (.code k.Ng ⟨.none, [], [], [], k.Tg⟩ []
            (betaN (Pure.instLevels ci.levelParams k.us eg) ((declParams dg).map .fvar)) body)
        | none => none
    | _ => none
  | none => none

theorem holds_of_keyQ {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog} {k : CKey}
    (h : ∀ q, keyQ σ P k = some q → q.holds σ C P) : k.Holds σ C P := by
  intro dg body hd hb
  constructor
  · intro i ci pre p hi hr hp
    have hq : keyQ σ P k = some (.code k.Ng ⟨some ⟨k.g, k.us,
        Pure.instLevels ci.levelParams k.us pre, declParams dg, k.Ng, i, [], k.Tg⟩, [p], [], [],
        k.Tg⟩ [] (betaN (Pure.instLevels ci.levelParams k.us pre) ((declParams dg).map .fvar))
        body) := by
      simp only [keyQ, hd, hb, hi, hr, hp]
    exact h _ hq
  · intro ci eg hi hu
    have hq : keyQ σ P k = some (.code k.Ng ⟨.none, [], [], [], k.Tg⟩ []
        (betaN (Pure.instLevels ci.levelParams k.us eg) ((declParams dg).map .fvar)) body) := by
      simp only [keyQ, hd, hb, hi, hu]
    exact h _ hq

/-- A strict subterm of the value of a kernel `let` passes `t` (the value is evaluated first). -/
def letValSubs (σ : EvalEnv) (e : Expr) (t : Expr → Bool) : Bool :=
  match e with
  | .letE _ _ v _ _ => (strictSubs σ 8 v).any t
  | _ => false

theorem letValSubs_spec {σ : EvalEnv} {e : Expr} {t : Expr → Bool} (h : letValSubs σ e t = true) :
    ∃ n T v b nd e', e = .letE n T v b nd ∧ StrictArg σ e' v ∧ t e' = true := by
  unfold letValSubs at h
  split at h
  · rename_i n T v b nd
    obtain ⟨e', hm, ht⟩ := List.any_eq_true.mp h
    exact ⟨n, T, v, b, nd, e', rfl, strictSubs_spec 8 v e' hm, ht⟩
  · cases h

/-- **The premise of `VCode.let_` for a strict subterm of the value of a kernel `let`.** -/
theorem letPre_of_strict_letE {σ : EvalEnv} {C : Expr → Expr → Prop} {e' : Expr} {n : Name}
    {T v b : Expr} {nd : Bool} (h : StrictArg σ e' v) :
    ∀ θ (ρ : Env) w, SubstRel σ C θ ρ → SrcEval σ C (substF θ 0 (.letE n T v b nd)) w →
      ∃ v', SrcEval σ C (substF θ 0 e') v' := by
  intro θ ρ w _ hev
  simp only [substF] at hev
  obtain ⟨v', hv', -⟩ := srcEval_letE_inv hev
  exact (h.substF θ 0).eval hv'

/-- A number argument: `rtNatB`, or, with a typed signature, a denotation of type `nat`
(`tyDenB`). -/
def natArgB (P : Prog) (S : Sig) (T : TSig) (N : List FVarId) (Γ : List (FVarId × RTy))
    (d : Den) : Bool :=
  rtNatB S N d || (!T.isEmpty && tyDenB P T N Γ d .nat)

theorem rtNat_of_natArg {σ : EvalEnv} {P : Prog} {S : Sig} {T : TSig} {F : Nat}
    (hN : NatOK σ P) (hsig : sigOKB S P F = true) (htsig : tsigOKB P T F = true)
    {N : List FVarId} {Γ : List (FVarId × RTy)} {d : Den} (h : natArgB P S T N Γ d = true) :
    RtNat P N Γ d := by
  unfold natArgB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨-, h⟩
  · exact rtNat_of_B hN hsig h
  · exact rtNat_of_rtTy (rtTy_of_B hN htsig h)

/-- The typed parameters of a call (with a typed signature): those whose LCNF type has a
run-time type that the argument's denotation has. -/
def tgOf (P : Prog) (T : TSig) (N : List FVarId) (Γ : List (FVarId × RTy)) (dg : Decl .pure)
    (ds : List Den) : List (FVarId × RTy) :=
  if T.isEmpty then [] else
    (dg.params.toList.zip ds).filterMap fun pd => match tyOfLcnf pd.1.type with
      | some t => if tyDenB P T N Γ pd.2 t then some (pd.1.fvarId, t) else none
      | none => none

/-- `tgOf` without a typed signature: the parameters whose arguments `tyDenB`
types (literals, `Nat` constructors, variables of `N` and of the context), so that a key with a
typed parameter (`instOfNatNat`'s `n : Nat`) applies at its call sites. -/
def tgOfA (P : Prog) (T : TSig) (N : List FVarId) (Γ : List (FVarId × RTy)) (dg : Decl .pure)
    (ds : List Den) : List (FVarId × RTy) :=
  (dg.params.toList.zip ds).filterMap fun pd => match tyOfLcnf pd.1.type with
    | some t => if tyDenB P T N Γ pd.2 t then some (pd.1.fvarId, t) else none
    | none => none

theorem tgOf_spec {P : Prog} {T : TSig} {N : List FVarId} {Γ : List (FVarId × RTy)}
    {dg : Decl .pure} {ds : List Den} {qt : FVarId × RTy} (h : qt ∈ tgOf P T N Γ dg ds) :
    ∃ (j : Nat) (d : Den), (declParams dg)[j]? = some qt.1 ∧ ds[j]? = some d ∧
      tyDenB P T N Γ d qt.2 = true := by
  unfold tgOf at h
  split at h
  · cases h
  · obtain ⟨⟨p, d⟩, hm, hq⟩ := List.mem_filterMap.mp h
    have hq' : tyOfLcnf p.type = some qt.2 ∧ tyDenB P T N Γ d qt.2 = true ∧ p.fvarId = qt.1 := by
      revert hq
      cases ht : tyOfLcnf p.type with
      | none => simp
      | some t =>
        simp only
        split
        · rename_i hb
          intro hq; cases hq; exact ⟨rfl, hb, rfl⟩
        · simp
    obtain ⟨-, hb, hp⟩ := hq'
    obtain ⟨j, hj, hjz⟩ := List.getElem_of_mem hm
    have hl : j < dg.params.toList.length := by simp at hj ⊢; omega
    have hl' : j < ds.length := by simp at hj; omega
    have hz2 : (dg.params.toList.zip ds)[j] = (dg.params.toList[j]'hl, ds[j]'hl') :=
      List.getElem_zip
    rw [hjz] at hz2
    simp only [Prod.mk.injEq] at hz2
    refine ⟨j, d, ?_, ?_, hb⟩
    · simp only [declParams, List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some,
        ← hz2.1, hp]
    · rw [List.getElem?_eq_getElem hl', hz2.2]

theorem tgOfA_spec {P : Prog} {T : TSig} {N : List FVarId} {Γ : List (FVarId × RTy)}
    {dg : Decl .pure} {ds : List Den} {qt : FVarId × RTy} (h : qt ∈ tgOfA P T N Γ dg ds) :
    ∃ (j : Nat) (d : Den), (declParams dg)[j]? = some qt.1 ∧ ds[j]? = some d ∧
      tyDenB P T N Γ d qt.2 = true := by
  unfold tgOfA at h
  · obtain ⟨⟨p, d⟩, hm, hq⟩ := List.mem_filterMap.mp h
    have hq' : tyOfLcnf p.type = some qt.2 ∧ tyDenB P T N Γ d qt.2 = true ∧ p.fvarId = qt.1 := by
      revert hq
      cases ht : tyOfLcnf p.type with
      | none => simp
      | some t =>
        simp only
        split
        · rename_i hb
          intro hq; cases hq; exact ⟨rfl, hb, rfl⟩
        · simp
    obtain ⟨-, hb, hp⟩ := hq'
    obtain ⟨j, hj, hjz⟩ := List.getElem_of_mem hm
    have hl : j < dg.params.toList.length := by simp at hj ⊢; omega
    have hl' : j < ds.length := by simp at hj; omega
    have hz2 : (dg.params.toList.zip ds)[j] = (dg.params.toList[j]'hl, ds[j]'hl') :=
      List.getElem_zip
    rw [hjz] at hz2
    simp only [Prod.mk.injEq] at hz2
    refine ⟨j, d, ?_, ?_, hb⟩
    · simp only [declParams, List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some,
        ← hz2.1, hp]
    · rw [List.getElem?_eq_getElem hl', hz2.2]

/-- The extra conditions of `casesT` on the alternative of a constructor: the field types of
the discriminant's type. -/
def casesTSideB (σ : EvalEnv) (iv : InductiveVal) (cs : Cases .pure) (t : RTy) (k : Name) :
    Bool :=
  match findDecl σ.decls k with
  | some (.ctorInfo cv) =>
    match altFor cs.alts.toList k with
    | some (ps, _) => t.fields k == some (cv.numParams, t.fieldTys k) &&
        ps.length == (t.fieldTys k).length
    | none => false
  | _ => false

/-- The head of the spine is a λ. -/
def lamHead : Expr → Bool
  | .app f _ => lamHead f
  | .lam .. => true
  | _ => false

/-- The arguments of a kernel β-redex `(fun x₁ … xₙ => b) a₁ … aₖ` (the arguments of a
matcher alternative, its fields and the remaining parameters). -/
def betaArg : Expr → List Expr
  | .app f a => if lamHead f then a :: betaArg f else []
  | _ => []

/-- A constructor without parameters and fields, with the side conditions of `DataConv.ctor`. -/
def nullCtorB (σ : EvalEnv) (P : Prog) (c : Name) : Bool :=
  match findDecl σ.decls c with
  | some (.ctorInfo cv) => c != ``Nat.zero && c != ``Nat.succ && !σ.propInd cv.induct &&
      (σ.casesOn? c).isNone && P.ctor? c == some (0, 0) && cv.numParams == 0 &&
      cv.numFields == 0
  | _ => false

/-- `DataCodeT` for `let x := C; return x` against the kernel constant `C`, a constructor without
parameters and fields (the code of `Unit.unit`). -/
def dataCodeB (σ : EvalEnv) (P : Prog) (e : Expr) : Code .pure → Bool
  | .let d k =>
    (match k with | .return x => x == d.fvarId | _ => false) &&
      match d.value, e with
      | .const c _ args _, .const c' _ => args.isEmpty && c == c' && nullCtorB σ P c
      | _, _ => false
  | _ => false

/-- The conversion of a call, for a reference to a parameterless declaration whose code is
`dataCodeB`. -/
def callDataB (σ : EvalEnv) (P : Prog) (c : Name) (us : List Level) (ds : List Den)
    (args : List Expr) : Bool :=
  ds.isEmpty && args.isEmpty && (P.ctor? c).isNone &&
    match P.decl? c, σ.unfold? c with
    | some dg, some (ci, eg) => dg.params.isEmpty &&
        match dg.value with
        | .code body => Ex9.freshB freshFuel [] body &&
            dataCodeB σ P (Pure.instLevels ci.levelParams us eg) body
        | _ => false
    | _, _ => false

section
variable (σ : EvalEnv) (P : Prog) (S : Sig) (T : TSig) (K : List CKey) (rec : Q → Bool)

/-- The arguments, one by one. -/
def argsChk (N : List FVarId) (R : RCtx) (ds : List Den) (es : List Expr) : Bool :=
  ds.length == es.length && (ds.zip es).all fun de => rec (.conv N R de.1 de.2)

/-- A recursive call (rule `recCall`). -/
def recCallChk0 (N : List FVarId) (R : RCtx) (c : Name) (us : List Level)
    (ds : List Den) (es : List Expr) : Bool :=
  match R.self, recHead? σ c with
  | some s, some (ci, pre) =>
    s.g == c && levelsEqB s.us us && ds.length == s.ps.length &&
      (match ds[s.i]? with
        | some (.var y) => R.lt.contains y
        | _ => false) &&
      s.Ng.all (fun q => (List.range s.ps.length).any fun j =>
        s.ps[j]? == some q && (ds[j]?.map (natArgB P S T N R.ty)) == some true) &&
      s.Tg.all (fun qt => (List.range s.ps.length).any fun j =>
        s.ps[j]? == some qt.1 && (ds[j]?.map fun d => tyDenB P T N R.ty d qt.2) == some true) &&
      exprEqB s.E (Pure.instLevels ci.levelParams s.us pre) && ds.length == lamArity pre &&
      argsChk rec N R ds es && fxChk σ s.fx es
  | _, _ => false

/-- A recursive call on the constructor rebuilt from the fields of a refined variable (rule
`recCallC`). -/
def recCallCChk (N : List FVarId) (R : RCtx) (c : Name) (us : List Level)
    (ds : List Den) (es : List Expr) : Bool :=
  match R.self, recHead? σ c with
  | some s, some (ci, pre) =>
    s.g == c && levelsEqB s.us us && ds.length == s.ps.length &&
      (match es[s.i]? with
        | some ei => R.rb.any fun e => rbArgB σ e ei
        | none => false) &&
      s.Ng.all (fun q => (List.range s.ps.length).any fun j =>
        s.ps[j]? == some q && (ds[j]?.map (natArgB P S T N R.ty)) == some true) &&
      s.Tg.all (fun qt => (List.range s.ps.length).any fun j =>
        s.ps[j]? == some qt.1 && (ds[j]?.map fun d => tyDenB P T N R.ty d qt.2) == some true) &&
      exprEqB s.E (Pure.instLevels ci.levelParams s.us pre) && ds.length == lamArity pre &&
      argsChk rec N R ds es && fxChk σ s.fx es
  | _, _ => false

/-- A recursive call (rules `recCall` and `recCallC`; the second only when a refinement is
recorded, so that its cost arises only there). -/
def recCallChk (N : List FVarId) (R : RCtx) (c : Name) (us : List Level)
    (ds : List Den) (es : List Expr) : Bool :=
  recCallChk0 σ P S T rec N R c us ds es || (!R.rb.isEmpty && recCallCChk σ P S T rec N R c us ds es)

/-- A call of a declaration with parameters (rules `appRec` and `app`). -/
def callChkG (N : List FVarId) (R : RCtx) (nt : Den → Bool) (tg : Decl .pure → List (FVarId × RTy))
    (c : Name) (us : List Level) (ds : List Den) (es : List Expr) : Bool :=
  match P.ctor? c, P.decl? c with
  | none, some dg =>
    match dg.value with
    | .code body =>
      ds.length == dg.params.size && 0 < ds.length && decide (declParams dg).Nodup &&
      freshB freshFuel (declParams dg) body && argsChk rec N R ds es &&
      (((fxOf σ dg ds es).isEmpty && ((match recHead? σ c with
        | some (ci, pre) =>
          ds.length == lamArity pre &&
            decide (ds.length ≤ lamArity (Pure.instLevels ci.levelParams us pre)) &&
            noFV (Pure.instLevels ci.levelParams us pre) &&
            (List.range (declParams dg).length).any fun i =>
              match (declParams dg)[i]? with
              | some p =>
                match findKey K c (some i) with
                | some k => levelsEqB k.us us && subB k.Ng (ngOf nt (declParams dg) ds) &&
                    subTB k.Tg (tg dg)
                | none => !K.any (·.g == c) && rec (.code (ngOf nt (declParams dg) ds)
                  ⟨some ⟨c, us, Pure.instLevels ci.levelParams us pre, declParams dg,
                    ngOf nt (declParams dg) ds, i, [], tg dg⟩, [p], [], [],
                    tg dg⟩ []
                  (betaN (Pure.instLevels ci.levelParams us pre) ((declParams dg).map .fvar)) body)
              | none => false
        | none => false) ||
       (match σ.unfold? c with
        | some (ci, eg) =>
          decide (ds.length ≤ lamArity (Pure.instLevels ci.levelParams us eg)) &&
            noFV (Pure.instLevels ci.levelParams us eg) &&
            (match findKey K c none with
              | some k => levelsEqB k.us us && subB k.Ng (ngOf (natDenB N) (declParams dg) ds) &&
                  subTB k.Tg (tg dg)
              | none => !K.any (·.g == c) &&
                rec (.code (ngOf (natDenB N) (declParams dg) ds) ⟨.none, [], [], [], tg dg⟩ []
                  (betaN (Pure.instLevels ci.levelParams us eg) ((declParams dg).map .fvar)) body))
        | none => false))) ||
       (!(fxOf σ dg ds es).isEmpty && fxChk σ (fxOf σ dg ds es) es &&
        ((match recHead? σ c with
          | some (ci, pre) =>
            ds.length == lamArity pre &&
              decide (ds.length ≤ lamArity (Pure.instLevels ci.levelParams us pre)) &&
              noFV (Pure.instLevels ci.levelParams us pre) &&
              (List.range (declParams dg).length).any fun i =>
                match (declParams dg)[i]? with
                | some p => rec (.code (ngOf nt (declParams dg) ds)
                    ⟨some ⟨c, us, Pure.instLevels ci.levelParams us pre, declParams dg,
                      ngOf nt (declParams dg) ds, i, fxOf σ dg ds es,
                      tg dg⟩, [p], [], [], tg dg⟩ []
                    (betaN (Pure.instLevels ci.levelParams us pre)
                      (mixArgs (declParams dg) (fxOf σ dg ds es))) body)
                | none => false
          | none => false) ||
         (match σ.unfold? c with
          | some (ci, eg) =>
            decide (ds.length ≤ lamArity (Pure.instLevels ci.levelParams us eg)) &&
              noFV (Pure.instLevels ci.levelParams us eg) &&
              rec (.code (ngOf (natDenB N) (declParams dg) ds) ⟨.none, [], [], [], tg dg⟩ []
                (betaN (Pure.instLevels ci.levelParams us eg)
                  (mixArgs (declParams dg) (fxOf σ dg ds es))) body)
          | none => false))))
    | _ => false
  | _, _ => false

/-- A call of a declaration with parameters (rules `appRec` and `app`): without a typed
signature the number parameters are those of `rtNatB` and no parameter is typed (the callee's
context does not mention the caller's); with one, `natArgB` and `tgOf`. -/
def callChk (N : List FVarId) (R : RCtx) (c : Name) (us : List Level)
    (ds : List Den) (es : List Expr) : Bool :=
  -- A call of the declaration being checked goes through `recCall`/`recCallC`
  -- only; checking its body again at the call site multiplies the search at every recursive
  -- call (exponential in the fuel when `recCall` rejects the call)
  (match R.self with | some s => s.g != c | none => true) &&
  if T.isEmpty then
    callChkG σ P K rec N R (rtNatB S N)
      (fun dg => if K.any (·.g == c) then tgOfA P T N R.ty dg ds else []) c us ds es
  else callChkG σ P K rec N R (natArgB P S T N R.ty) (fun dg => tgOf P T N R.ty dg ds) c us ds es

/-- A constructor (rule `ctor`). -/
def ctorChk (N : List FVarId) (R : RCtx) (c : Name) (ds : List Den) (es : List Expr) : Bool :=
  match findDecl σ.decls c with
  | some (.ctorInfo cv) =>
    ctorOK σ P c cv.numParams cv.numFields && c != ``Nat.zero && c != ``Nat.succ &&
      es.length == cv.numParams + cv.numFields && argsChk rec N R ds es &&
      ((ds.take cv.numParams).all isErasedD || valParams σ cv.induct)
  | _ => false

/-- `VConv`. -/
def convChk (N : List FVarId) (R : RCtx) (d : Den) (e : Expr) : Bool :=
  (match e with
    | .mdata _ e' => rec (.conv N R d e')
    | _ => false) ||
  match d with
  | .var p => exprEqB e (.fvar p) ||
      -- A conversion step before the variable at a β-redex (a matcher alternative
      -- `(fun _ => x) ()`); only there, because the step is tried at every failed comparison
      (betaRedexB e && match convStep σ e with
        | some e' => rec (.conv N R (.var p) e')
        | none => false)
  | .lit (.nat k) => exprEqB e (.lit (.natVal k)) || (exprEqB e (ofNatTerm k) && ofNatEnvB σ) ||
      -- A conversion step before the literal at a β-redex
      (betaRedexB e && match convStep σ e with
        | some e' => rec (.conv N R (.lit (.nat k)) e')
        | none => false)
  | .const c ds =>
    match headOf e with
    | some (c', us) =>
      c' == c &&
      ((c == ``Nat.zero && ds.isEmpty && (argsOf e).isEmpty) ||
        (c == ``Nat.succ && (match ds, argsOf e with
          | [d'], [a] => natArgB P S T N R.ty d' && rec (.conv N R d' a)
          | _, _ => false)) ||
        ctorChk σ P rec N R c ds (argsOf e) || recCallChk σ P S T rec N R c us ds (argsOf e) ||
        callChk σ P S T K rec N R c us ds (argsOf e) || callDataB σ P c us ds (argsOf e)) ||
      (c' != c && match convStep σ e with
        | some e' => rec (.conv N R (.const c ds) e')
        | none => false)
    -- A step at a β-redex (a matcher alternative `(fun _ => c) ()`)
    | none => betaRedexB e && match convStep σ e with
        | some e' => rec (.conv N R (.const c ds) e')
        | none => false
  | .proj S i d' =>
    match e with
    | .proj S' i' e' => S' == S && i' == i && !σ.propInd S && projCtorsB σ P S &&
        rec (.conv N R d' e')
    | _ =>
      match convStep σ e with
      | some e' => rec (.conv N R (.proj S i d') e')
      | none => false
  | .erased =>
    (match e with
    | .const c us => σ.isAtom c &&
        (match srcErase σ (.const c us) [] with
          | .box => true
          | _ => false)
    | _ => false) ||
    (atomAppB σ 4 e && (match srcErase σ e [] with
          | .box => true
          | _ => false)) || propCtorB σ e ||
    (match e with
      | .fvar p => R.ty.contains (p, .erased)
      | _ => false) ||
    (match convStep σ e with
      | some e' => rec (.conv N R .erased e')
      | none => false)
  | _ => false

/-- The alternatives of `cases` (`casesD` with `discr`). -/
def altsChk (N : List FVarId) (R : RCtx) (δ : DEnv) (iv : InductiveVal) (as : List Expr)
    (m : Expr) (cs : Cases .pure) (dsc : Bool) : Bool :=
  iv.ctors.all fun k => match findDecl σ.decls k with
    | some (.ctorInfo cv) =>
      match as[casesMajor iv + 1 + cv.cidx]?, altFor cs.alts.toList k with
      | some minor, some (ps, code) =>
        rec (.code N (R.ext m ps) (if dsc then (cs.discr, .const k (ps.map .var)) :: δ else δ)
          (betaN minor (ps.map .fvar)) code)
      | _, _ => false
    | _ => false

/-- The second premise of `casesDPR`, constructor by constructor. -/
def altsChkP (N : List FVarId) (R : RCtx) (δ : DEnv) (iv : InductiveVal) (as : List Expr)
    (m : Expr) (cs : Cases .pure) : Bool :=
  iv.ctors.all fun k => match findDecl σ.decls k with
    | some (.ctorInfo cv) =>
      match as[casesMajor iv + 1 + cv.cidx]?, altFor cs.alts.toList k with
      | some minor, some (ps, code) =>
        rec (.code N (R.extR m cv.numParams ps)
          ((cs.discr, .const k (List.replicate cv.numParams .erased ++ ps.map .var)) :: δ)
          (betaN minor (ps.map .fvar)) code)
      | _, _ => false
    | _ => false

/-- The second premise of `casesT`, constructor by constructor. -/
def altsChkT (N : List FVarId) (R : RCtx) (δ : DEnv) (iv : InductiveVal) (as : List Expr)
    (m : Expr) (cs : Cases .pure) (t : RTy) : Bool :=
  iv.ctors.all fun k => match findDecl σ.decls k with
    | some (.ctorInfo cv) =>
      match as[casesMajor iv + 1 + cv.cidx]?, altFor cs.alts.toList k with
      | some minor, some (ps, code) =>
        rec (.code (natOfTy ps (t.fieldTys k) ++ N)
          ((R.extR m cv.numParams ps).withTy (ps.zip (t.fieldTys k)))
          ((cs.discr, .const k (List.replicate cv.numParams .erased ++ ps.map .var)) :: δ)
          (betaN minor (ps.map .fvar)) code)
      | _, _ => false
    | _ => false

/-- The alternative of the constructor `k` for `casesTV`, with the discriminant bound to the
constructor applied to the fields (`b`) or with the denotations of the `cases`. -/
def altQT (N : List FVarId) (R : RCtx) (δ : DEnv) (iv : InductiveVal) (as : List Expr)
    (m : Expr) (cs : Cases .pure) (t : RTy) (b : Bool) (k : Name) : Bool :=
  match findDecl σ.decls k with
  | some (.ctorInfo cv) =>
    match as[casesMajor iv + 1 + cv.cidx]?, altFor cs.alts.toList k with
    | some minor, some (ps, code) =>
      rec (.code (natOfTy ps (t.fieldTys k) ++ N)
        ((R.extR m cv.numParams ps).withTy (ps.zip (t.fieldTys k)))
        (altDen b cs.discr (.const k (List.replicate cv.numParams .erased ++ ps.map .var)) δ)
        (betaN minor (ps.map .fvar)) code)
    | _, _ => false
  | _ => false

/-- The alternatives of `casesTV`: each with either denotation of the discriminant. -/
def altsChkTV (N : List FVarId) (R : RCtx) (δ : DEnv) (iv : InductiveVal) (as : List Expr)
    (m : Expr) (cs : Cases .pure) (t : RTy) : Bool :=
  iv.ctors.all fun k => altQT σ rec N R δ iv as m cs t true k || altQT σ rec N R δ iv as m cs t false k

/-- `natCases`. -/
def natChk (N : List FVarId) (R : RCtx) (δ : DEnv) (iv : InductiveVal) (as : List Expr)
    (m : Expr) (cs : Cases .pure) : Bool :=
  (natDenB N (look δ cs.discr) || natCtorsB σ) &&
  match as[casesMajor iv + 1]?, as[casesMajor iv + 2]?,
      altFor cs.alts.toList ``Nat.zero, altFor cs.alts.toList ``Nat.succ with
    | some minor0, some minor1, some (_, code0), some ([y], code1) =>
      decide (1 ≤ lamArity minor1) && δ.all (·.1 != y) && !fvOcc y minor1 &&
        rec (.code N R ((cs.discr, .const ``Nat.zero []) :: δ) minor0 code0) &&
        (rec (.code (y :: N) (R.ext m [y]) δ (betaN minor1 [.fvar y]) code1) ||
          rec (.code (y :: N) (R.ext m [y]) ((cs.discr, .const ``Nat.succ [.var y]) :: δ)
            (betaN minor1 [.fvar y]) code1))
    | _, _, _, _ => false

/-- `cases`, `casesD`, `natCases`. -/
def casesChk (N : List FVarId) (R : RCtx) (δ : DEnv) (e : Expr) (cs : Cases .pure) :
    Bool :=
  match headOf e with
  | some (c, us) =>
    match findDecl σ.decls c, σ.casesOn? c with
    | some (.defnInfo _), some iv =>
      (argsOf e).length == casesArity iv &&
      (casesSortLevel iv us).all (fun l => !EvidentZero l) &&
      match (argsOf e)[casesMajor iv]? with
      | some m =>
        rec (.conv N R (look δ cs.discr) m) &&
        if iv.name == ``Nat then natChk σ rec N R δ iv (argsOf e) m cs
        else
          !σ.propInd iv.name && Ex3.ctorsInB σ.decls iv.name iv.ctors &&
          ((!T.isEmpty && !valParams σ iv.name && iv.ctors.all (casesSideB σ P iv (argsOf e) cs δ false) &&
              match inferTy T N R.ty 6 (look δ cs.discr) with
              | some t => tyDenB P T N R.ty (look δ cs.discr) t &&
                  iv.ctors.all (casesTSideB σ iv cs t) &&
                  (altsChkT σ rec N R δ iv (argsOf e) m cs t ||
                    altsChkTV σ rec N R δ iv (argsOf e) m cs t)
              | none => false) ||
            (iv.ctors.all (casesSideB σ P iv (argsOf e) cs δ false) &&
              altsChk σ rec N R δ iv (argsOf e) m cs false) ||
            (iv.ctors.all (casesSideB σ P iv (argsOf e) cs δ true) &&
              altsChk σ rec N R δ iv (argsOf e) m cs true) ||
            (iv.numParams != 0 && !valParams σ iv.name &&
              iv.ctors.all (casesSideB σ P iv (argsOf e) cs δ false) &&
              altsChkP σ rec N R δ iv (argsOf e) m cs))
      | none => false
    | _, _ => false
  | none => false

/-- The extra conditions of `casesX` on the alternative of a constructor. -/
def casesXSideB (iv : InductiveVal) (as : List Expr) (cs : Cases .pure) (x : FVarId) (k : Name) :
    Bool :=
  match findDecl σ.decls k with
  | some (.ctorInfo cv) =>
    match as[casesMajor iv + 1 + cv.cidx]?, altFor cs.alts.toList k with
    | some minor, some (ps, _) =>
      decide (cv.numFields + 1 ≤ lamArity minor) && !ps.contains x && minor.isLambda
    | _, _ => false
  | _ => false

/-- The alternatives of `casesX`. -/
def altsChkX (N : List FVarId) (R : RCtx) (δ : DEnv) (iv : InductiveVal) (as : List Expr)
    (m : Expr) (cs : Cases .pure) (x : FVarId) : Bool :=
  iv.ctors.all fun k => match findDecl σ.decls k with
    | some (.ctorInfo cv) =>
      match as[casesMajor iv + 1 + cv.cidx]?, altFor cs.alts.toList k with
      | some minor, some (ps, code) =>
        rec (.code N (R.ext m ps) δ (betaN minor (ps.map .fvar ++ [.fvar x])) code)
      | _, _ => false
    | _ => false

/-- `casesX`: a `casesOn` applied to one more argument, a variable. -/
def casesXChk (N : List FVarId) (R : RCtx) (δ : DEnv) (e : Expr) (cs : Cases .pure) : Bool :=
  match e with
  | .app S (.fvar x) =>
    match headOf S with
    | some (c, us) =>
      match findDecl σ.decls c, σ.casesOn? c with
      | some (.defnInfo _), some iv =>
        (argsOf S).length == casesArity iv && iv.name != ``Nat && !σ.propInd iv.name &&
        (casesSortLevel iv us).all (fun l => !EvidentZero l) &&
        Ex3.ctorsInB σ.decls iv.name iv.ctors &&
        iv.ctors.all (casesSideB σ P iv (argsOf S) cs δ false) &&
        iv.ctors.all (casesXSideB σ iv (argsOf S) cs x) &&
        match (argsOf S)[casesMajor iv]? with
        | some m => rec (.conv N R (look δ cs.discr) m) && altsChkX σ rec N R δ iv (argsOf S) m cs x
        | none => false
      | _, _ => false
    | none => false
  | _ => false

/-- A kernel `let` as LCNF's `let` (`VCode.zeta`). -/
def zetaChk (N : List FVarId) (R : RCtx) (δ : DEnv) (e : Expr) (ld : LetDecl .pure)
    (k : Code .pure) : Bool :=
  match e with
  | .letE _ Ty v b _ =>
    (match ld.value with | .fvar .. => false | _ => true) && !fvOcc ld.fvarId Ty &&
      !fvOcc ld.fvarId b && δ.all (·.1 != ld.fvarId) &&
      rec (.conv N R (letDen δ ld.value) v) &&
      (if (!T.isEmpty && natArgB P S T N R.ty (letDen δ ld.value)) = true then
        rec (.code (ld.fvarId :: N) R δ (b.instantiate1' (.fvar ld.fvarId)) k)
      else rec (.code N R δ (b.instantiate1' (.fvar ld.fvarId)) k))
  | _ => false

/-- A `let` that renames a variable (`VCode.alias`). -/
def aliasChk (N : List FVarId) (R : RCtx) (δ : DEnv) (e : Expr) (ld : LetDecl .pure)
    (k : Code .pure) : Bool :=
  match ld.value with
  | .fvar a args => args.isEmpty &&
      ((strictSubs σ 8 e).any (fun e' => rec (.conv N R (look δ a) e')) ||
        (betaArg e).any (fun e' => rec (.conv N R (look δ a) e'))) &&
      rec (.code N R ((ld.fvarId, look δ a) :: δ) e k)
  | _ => false

/-- `VCode`, with a conversion step before the rule if the rule fails. -/
def codeChk (N : List FVarId) (R : RCtx) (δ : DEnv) (e : Expr) (code : Code .pure) :
    Bool :=
  (match code with
    | .return x => rec (.conv N R (look δ x) e) || rec (.conv N R (resolveD δ (look δ x)) e)
    | .let ld k =>
      ((match ld.value with | .fvar .. => false | _ => true) &&
        ((strictSubs σ 8 e).any (fun e' => rec (.conv N R (letDen δ ld.value) e')) ||
          (betaArg e).any (fun e' => rec (.conv N R (letDen δ ld.value) e')) ||
          (!T.isEmpty && letValSubs σ e (fun e' => rec (.conv N R (letDen δ ld.value) e')))) &&
        rec (.code N R ((ld.fvarId, letDen δ ld.value) :: δ) e k)) ||
      zetaChk P S T rec N R δ e ld k || aliasChk σ rec N R δ e ld k
    | .cases cs => casesChk σ P T rec N R δ e cs || casesXChk σ P rec N R δ e cs
    | .unreach _ => noValHead σ 4 e
    | .fun .. =>
      -- The tail-called local functions inlined (`VCode.inl`)
      match Init.inl [] code with
      | some c' => rec (.code N R δ e c')
      | none => false
    | .jp .. =>
      -- A join point inlined at its jumps (`VCode.inl`); run 5: also at jumps without
      -- arguments (`Init.Inl0.inl0`)
      (match Init.inl [] code with
        | some c' => rec (.code N R δ e c')
        | none => false) ||
      (match Init.Inl0.inl0 [] code with
        | some c' => rec (.code N R δ e c')
        | none => false)
    | _ => false) ||
  (match convStep σ e with
    | some e' => rec (.code N R δ e' code)
    | none => false) ||
  (!T.isEmpty && match orStep σ e with
    | some e' => rec (.code N R δ e' code)
    | none => false)

end

/-- The decision procedure. -/
def chk (σ : EvalEnv) (P : Prog) (S : Sig) (T : TSig) (K : List CKey) : Nat → Q → Bool
  | 0, _ => false
  | n + 1, .conv N R d e => convChk σ P S T K (fun q => chk σ P S T K n q) N R d e
  | n + 1, .code N R δ e code => codeChk σ P S T (fun q => chk σ P S T K n q) N R δ e code

/-! ## Soundness -/

theorem headOf_spec {e : Expr} {c : Name} {us : List Level} (h : headOf e = some (c, us)) :
    e = mkAppN (.const c us) (argsOf e).toArray := by
  unfold headOf at h
  split at h
  · rename_i c' us' hfn
    cases h
    rw [← hfn, mkAppN_argsOf]
  · cases h

theorem sort_of {iv : InductiveVal} {us : List Level}
    (h : (casesSortLevel iv us).all (fun l => !EvidentZero l) = true) :
    ∀ l, casesSortLevel iv us = some l → EvidentZero l = false := by
  intro l hl; rw [hl] at h; simpa using h

theorem lamHead_substF {θ : List (FVarId × Expr)} {k : Nat} :
    ∀ {e : Expr}, lamHead e = true → lamHead (substF θ k e) = true
  | .app f _, h => by simp only [lamHead, substF] at h ⊢; exact lamHead_substF h
  | .lam .., _ => by simp only [substF, lamHead]
  | .bvar _, h | .fvar _, h | .mvar _, h | .sort _, h | .const .., h | .forallE .., h
  | .letE .., h | .lit _, h | .mdata .., h | .proj .., h => by simp [lamHead] at h

theorem lamHead_getAppFn : ∀ {e : Expr}, lamHead e = true → ∀ c us, e.getAppFn ≠ .const c us
  | .app f _, h => by
    simp only [lamHead] at h
    intro c us hc
    exact lamHead_getAppFn h c us (by simpa [Expr.getAppFn] using hc)
  | .lam .., _ => by intro c us; simp [Expr.getAppFn]
  | .bvar _, h | .fvar _, h | .mvar _, h | .sort _, h | .const .., h | .forallE .., h
  | .letE .., h | .lit _, h | .mdata .., h | .proj .., h => by simp [lamHead] at h

/-- `SrcEval` on an application whose spine is not headed by a constant: the function and the
argument evaluate (rules `beta` and `appCong`). -/
theorem srcEval_app_noConst_inv {σ : EvalEnv} {C : Expr → Expr → Prop} {g a v : Expr}
    (hh : ∀ c us, (Expr.app g a).getAppFn ≠ .const c us) (h : SrcEval σ C (.app g a) v) :
    (∃ g', SrcEval σ C g g') ∧ ∃ a', SrcEval σ C a a' := by
  generalize hE : Expr.app g a = E at h
  cases h with
  | beta _ hG ha _ => cases hE; exact ⟨⟨_, hG⟩, _, ha⟩
  | appCong _ hG _ ha => cases hE; exact ⟨⟨_, hG⟩, _, ha⟩
  | atom ha => subst hE; exact ha.elim
  | _ =>
    first
    | (cases hE; done)
    | exact absurd hE (mkAppN_const_ne hh)

theorem betaArg_ev {σ : EvalEnv} {C : Expr → Expr → Prop} {θ : List (FVarId × Expr)} {e' : Expr} :
    ∀ {e v : Expr}, e' ∈ betaArg e → SrcEval σ C (substF θ 0 e) v →
      ∃ v', SrcEval σ C (substF θ 0 e') v'
  | .app f a, v, h, hev => by
    simp only [betaArg] at h
    split at h
    · rename_i hf
      simp only [substF] at hev
      obtain ⟨⟨g', hg⟩, a', ha⟩ := srcEval_app_noConst_inv
        (lamHead_getAppFn (show lamHead (.app (substF θ 0 f) (substF θ 0 a)) = true by
          simp only [lamHead]; exact lamHead_substF hf)) hev
      rcases List.mem_cons.mp h with rfl | hm
      · exact ⟨a', ha⟩
      · exact betaArg_ev hm hg
    · cases h
  | .bvar _, _, h, _ | .fvar _, _, h, _ | .mvar _, _, h, _ | .sort _, _, h, _ | .const .., _, h, _
  | .lam .., _, h, _ | .forallE .., _, h, _ | .letE .., _, h, _ | .lit _, _, h, _
  | .mdata .., _, h, _ | .proj .., _, h, _ => by simp [betaArg] at h

theorem betaArg_pre {σ : EvalEnv} {C : Expr → Expr → Prop} {e e' : Expr} (h : e' ∈ betaArg e) :
    ∀ θ (ρ : Env) v, SubstRel σ C θ ρ → SrcEval σ C (substF θ 0 e) v →
      ∃ v', SrcEval σ C (substF θ 0 e') v' :=
  fun _ _ _ _ hev => betaArg_ev h hev

theorem nullCtor_conv {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog} {c : Name} {us : List Level} (h : nullCtorB σ P c = true) :
    DataConv σ C P (.const c []) (.const c us) ∧ ∃ v, SrcEval σ C (.const c us) v := by
  unfold nullCtorB at h
  split at h
  · rename_i cv hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
      beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, hp⟩, hcs⟩, hpc⟩, hnp⟩, hnf⟩ := h
    refine ⟨?_, ⟨_, SrcEval.ctor (as := []) (vs := []) hc (by simp [hnp, hnf]) rfl
      (fun i a v ha _ => by simp at ha)⟩⟩
    exact DataConv.ctor (σ := σ) (C := C) (P := P) (us := us) (ds := []) (es := []) hc h0 h1 hp hcs
      (by rw [hpc, hnp, hnf]) (by simp [hnp, hnf]) .nil (by simp)
  · cases h

theorem dataCodeB_sound {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog} {e : Expr} : ∀ {body : Code .pure}, dataCodeB σ P e body = true →
    DataCodeT σ C P [] e body
  | .let d k, h => by
    unfold dataCodeB at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hk, h⟩ := h
    split at hk
    · rename_i x
      simp only [beq_iff_eq] at hk
      subst hk
      split at h
      · rename_i c us0 args hh c' us hv
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hargs, rfl⟩, hc⟩ := h
        have ha0 : args = #[] := by simpa using hargs
        subst ha0
        obtain ⟨hdc, hev⟩ := nullCtor_conv (C := C) (us := us) hc
        have hden : letDen [] d.value = .const c [] := by rw [hv]; rfl
        refine .let_ (fun f args h' => by rw [hv] at h'; cases h') (hden ▸ hdc) hev ?_
        refine .ret ?_
        have : look ((d.fvarId, letDen [] d.value) :: []) d.fvarId = .const c [] := by
          simp [look, hden]
        rw [this]; exact hdc
      · cases h
    · cases hk
  | .return _, h | .fun .., h | .jp .., h | .jmp .., h | .cases _, h | .unreach _, h => by
    simp [dataCodeB] at h

theorem callDataB_sound {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog} {N : List FVarId} {R : RCtx} {c : Name} {us : List Level} {ds : List Den}
    {args : List Expr} (h : callDataB σ P c us ds args = true) :
    VConv σ C P N R (.const c ds) (mkAppN (.const c us) args.toArray) := by
  unfold callDataB at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨rfl, rfl⟩, hpc⟩, h⟩ := h
  split at h
  · rename_i dg ci eg hd hu
    simp only [Bool.and_eq_true] at h
    obtain ⟨hp, h⟩ := h
    split at h
    · rename_i body hb
      simp only [Bool.and_eq_true] at h
      exact .call hpc hd hp hb hu (Ex9.fresh_top h.1) (dataCodeB_sound h.2)
    · cases h
  · cases h

section
variable {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog} {S : Sig} {T : TSig} {K : List CKey}
  {F : Nat} {rec : Q → Bool} (hrec : ∀ q, rec q = true → q.holds σ C P)
include hrec

theorem argsChk_sound {N : List FVarId} {R : RCtx} :
    ∀ {ds : List Den} {es : List Expr}, argsChk rec N R ds es = true → VConvL σ C P N R ds es
  | [], [], _ => .nil
  | [], _ :: _, h => by simp [argsChk] at h
  | _ :: _, [], h => by simp [argsChk] at h
  | d :: ds, e :: es, h => by
    simp only [argsChk, List.length_cons, beq_iff_eq, Nat.add_right_cancel_iff, List.zip_cons_cons,
      List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hl, h1, h2⟩ := h
    refine .cons (hrec _ h1) (argsChk_sound (ds := ds) (es := es) ?_)
    simp only [argsChk, Bool.and_eq_true, beq_iff_eq]
    exact ⟨hl, h2⟩

theorem recCallChk0_sound (hN : NatOK σ P) (hsig : sigOKB S P F = true)
    (htsig : tsigOKB P T F = true) {N : List FVarId}
    {R : RCtx} {c : Name} {us : List Level} {ds : List Den}
    {es : List Expr} (h : recCallChk0 σ P S T rec N R c us ds es = true) :
    VConv σ C P N R (.const c ds) (mkAppN (.const c us) es.toArray) := by
  unfold recCallChk0 at h
  cases hs : R.self with
  | none => simp [hs] at h
  | some s =>
    cases hr : recHead? σ c with
    | none => simp [hs, hr] at h
    | some cp =>
      obtain ⟨ci, pre⟩ := cp
      simp only [hs, hr, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true,
        List.any_eq_true, List.mem_range] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, hsu⟩, hl⟩, hy⟩, hng⟩, htg⟩, hE⟩, hla⟩, hargs⟩, hfxc⟩ := h
      have hsu' := levelsEqB_eq hsu
      obtain ⟨h1, h2, h3, h4, -, h6, -⟩ := recHead_sound hr
      obtain ⟨y, hdy, hyl⟩ : ∃ y, ds[s.i]? = some (.var y) ∧ y ∈ R.lt := by
        revert hy
        cases hd : ds[s.i]? with
        | none => simp
        | some d => cases d <;> simp
      have hNg : ∀ q ∈ s.Ng, ∃ (j : Nat) (d : Den), s.ps[j]? = some q ∧ ds[j]? = some d ∧
          (NatDen N d ∨ (∃ e, es[j]? = some e ∧ NumE σ C N e) ∨ RtNat P N R.ty d) := by
        intro q hq
        obtain ⟨j, -, hpj, hdj⟩ := hng q hq
        cases hd : ds[j]? with
        | none => rw [hd] at hdj; cases hdj
        | some d =>
          rw [hd] at hdj
          simp only [Option.map_some, Option.some.injEq] at hdj
          exact ⟨j, d, hpj, hd, .inr (.inr (rtNat_of_natArg hN hsig htsig hdj))⟩
      have hTg : ∀ qt ∈ s.Tg, ∃ (j : Nat) (d : Den), s.ps[j]? = some qt.1 ∧ ds[j]? = some d ∧
          RtTy P N R.ty d qt.2 := by
        intro qt hqt
        obtain ⟨j, -, hpj, hdj⟩ := htg qt hqt
        cases hd : ds[j]? with
        | none => rw [hd] at hdj; cases hdj
        | some d =>
          rw [hd] at hdj
          simp only [Option.map_some, Option.some.injEq] at hdj
          exact ⟨j, d, hpj, hd, rtTy_of_B hN htsig hdj⟩
      have := VConv.recCall (s := s) (ci := ci) (pre := pre) (y := y) (es := es) hs hl hdy hyl hNg
        (hg ▸ h1) h2 (hg ▸ h3) (hg ▸ h4) h6 (exprEqB_eq hE) hla
        (argsChk_sound hrec hargs) (fxChk_sound hfxc) hTg
      rw [hg, hsu'] at this
      exact this


theorem recCallCChk_sound (hN : NatOK σ P) (hsig : sigOKB S P F = true)
    (htsig : tsigOKB P T F = true) {N : List FVarId}
    {R : RCtx} {c : Name} {us : List Level} {ds : List Den}
    {es : List Expr} (h : recCallCChk σ P S T rec N R c us ds es = true) :
    VConv σ C P N R (.const c ds) (mkAppN (.const c us) es.toArray) := by
  unfold recCallCChk at h
  cases hs : R.self with
  | none => simp [hs] at h
  | some s =>
    cases hr : recHead? σ c with
    | none => simp [hs, hr] at h
    | some cp =>
      obtain ⟨ci, pre⟩ := cp
      simp only [hs, hr, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true,
        List.any_eq_true, List.mem_range] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, hsu⟩, hl⟩, hy⟩, hng⟩, htg⟩, hE⟩, hla⟩, hargs⟩, hfxc⟩ := h
      have hsu' := levelsEqB_eq hsu
      obtain ⟨h1, h2, h3, h4, -, h6, -⟩ := recHead_sound hr
      obtain ⟨ei, hei, e, hmem, hb⟩ : ∃ ei, es[s.i]? = some ei ∧ ∃ e ∈ R.rb, rbArgB σ e ei = true := by
        revert hy
        cases he : es[s.i]? with
        | none => simp
        | some ei => intro hy; simp only [List.any_eq_true] at hy; exact ⟨ei, rfl, hy⟩
      obtain ⟨y, np, ps⟩ := e
      obtain ⟨k, kcv, kus, pars, rfl, hkc, hkcs, hklen, hpl, hpars⟩ := rbArgB_sound (C := C) hb
      have hNg : ∀ q ∈ s.Ng, ∃ (j : Nat) (d : Den), s.ps[j]? = some q ∧ ds[j]? = some d ∧
          (NatDen N d ∨ (∃ e, es[j]? = some e ∧ NumE σ C N e) ∨ RtNat P N R.ty d) := by
        intro q hq
        obtain ⟨j, -, hpj, hdj⟩ := hng q hq
        cases hd : ds[j]? with
        | none => rw [hd] at hdj; cases hdj
        | some d =>
          rw [hd] at hdj
          simp only [Option.map_some, Option.some.injEq] at hdj
          exact ⟨j, d, hpj, hd, .inr (.inr (rtNat_of_natArg hN hsig htsig hdj))⟩
      have hTg : ∀ qt ∈ s.Tg, ∃ (j : Nat) (d : Den), s.ps[j]? = some qt.1 ∧ ds[j]? = some d ∧
          RtTy P N R.ty d qt.2 := by
        intro qt hqt
        obtain ⟨j, -, hpj, hdj⟩ := htg qt hqt
        cases hd : ds[j]? with
        | none => rw [hd] at hdj; cases hdj
        | some d =>
          rw [hd] at hdj
          simp only [Option.map_some, Option.some.injEq] at hdj
          exact ⟨j, d, hpj, hd, rtTy_of_B hN htsig hdj⟩
      have := VConv.recCallC (s := s) (ci := ci) (pre := pre) (y := y) (np := np) (ps := ps)
        (es := es) hs hl hmem hei hkc hkcs hklen hpl hpars hNg
        (hg ▸ h1) h2 (hg ▸ h3) (hg ▸ h4) h6 (exprEqB_eq hE) hla
        (argsChk_sound hrec hargs) (fxChk_sound hfxc) hTg
      rw [hg, hsu'] at this
      exact this

theorem recCallChk_sound (hN : NatOK σ P) (hsig : sigOKB S P F = true)
    (htsig : tsigOKB P T F = true) {N : List FVarId}
    {R : RCtx} {c : Name} {us : List Level} {ds : List Den}
    {es : List Expr} (h : recCallChk σ P S T rec N R c us ds es = true) :
    VConv σ C P N R (.const c ds) (mkAppN (.const c us) es.toArray) := by
  unfold recCallChk at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact recCallChk0_sound hrec hN hsig htsig h
  · exact recCallCChk_sound hrec hN hsig htsig (Bool.and_eq_true_iff.mp h).2

omit hrec in
theorem ngOf_premise (hN : NatOK σ P) (hsig : sigOKB S P F = true)
    (htsig : tsigOKB P T F = true) {N : List FVarId} {Γ : List (FVarId × RTy)}
    {ps : List FVarId} {ds : List Den} {es : List Expr} :
    ∀ q ∈ ngOf (natArgB P S T N Γ) ps ds, ∃ (j : Nat) (d : Den), ps[j]? = some q ∧ ds[j]? = some d ∧
      (NatDen N d ∨ (∃ e, es[j]? = some e ∧ NumE σ C N e) ∨ RtNat P N Γ d) := by
  intro q hq
  obtain ⟨j, d, h1, h2, h3⟩ := ngOf_spec hq
  exact ⟨j, d, h1, h2, .inr (.inr (rtNat_of_natArg hN hsig htsig h3))⟩

omit hrec in
theorem tgOf_premise (hN : NatOK σ P) (htsig : tsigOKB P T F = true) {N : List FVarId}
    {Γ : List (FVarId × RTy)} {dg : Decl .pure} {ds : List Den} :
    ∀ qt ∈ tgOf P T N Γ dg ds, ∃ (j : Nat) (d : Den), (declParams dg)[j]? = some qt.1 ∧
      ds[j]? = some d ∧ RtTy P N Γ d qt.2 := by
  intro qt hqt
  obtain ⟨j, d, h1, h2, h3⟩ := tgOf_spec hqt
  exact ⟨j, d, h1, h2, rtTy_of_B hN htsig h3⟩

omit hrec in
theorem tgOfA_premise (hN : NatOK σ P) (htsig : tsigOKB P T F = true) {N : List FVarId}
    {Γ : List (FVarId × RTy)} {dg : Decl .pure} {ds : List Den} :
    ∀ qt ∈ tgOfA P T N Γ dg ds, ∃ (j : Nat) (d : Den), (declParams dg)[j]? = some qt.1 ∧
      ds[j]? = some d ∧ RtTy P N Γ d qt.2 := by
  intro qt hqt
  obtain ⟨j, d, h1, h2, h3⟩ := tgOfA_spec hqt
  exact ⟨j, d, h1, h2, rtTy_of_B hN htsig h3⟩

omit hrec in
theorem ngOf_premiseG {N : List FVarId} {Γ : List (FVarId × RTy)} {nt : Den → Bool}
    (hnt : ∀ d, nt d = true → RtNat P N Γ d) {ps : List FVarId} {ds : List Den}
    {es : List Expr} :
    ∀ q ∈ ngOf nt ps ds, ∃ (j : Nat) (d : Den), ps[j]? = some q ∧ ds[j]? = some d ∧
      (NatDen N d ∨ (∃ e, es[j]? = some e ∧ NumE σ C N e) ∨ RtNat P N Γ d) := by
  intro q hq
  obtain ⟨j, d, h1, h2, h3⟩ := ngOf_spec hq
  exact ⟨j, d, h1, h2, .inr (.inr (hnt d h3))⟩

theorem callChkG_sound (hK : ∀ k ∈ K, k.Holds σ C P) {N : List FVarId}
    {R : RCtx} {nt : Den → Bool} {tg : Decl .pure → List (FVarId × RTy)} {c : Name}
    {us : List Level} {ds : List Den} {es : List Expr}
    (hnt : ∀ d, nt d = true → RtNat P N R.ty d)
    (htg : ∀ dg, ∀ qt ∈ tg dg, ∃ (j : Nat) (d : Den), (declParams dg)[j]? = some qt.1 ∧
      ds[j]? = some d ∧ RtTy P N R.ty d qt.2)
    (h : callChkG σ P K rec N R nt tg c us ds es = true) :
    VConv σ C P N R (.const c ds) (mkAppN (.const c us) es.toArray) := by
  unfold callChkG at h
  cases hc : P.ctor? c with
  | some _ => simp [hc] at h
  | none =>
    cases hd : P.decl? c with
    | none => simp [hc, hd] at h
    | some dg =>
      simp only [hc, hd] at h
      cases hv : dg.value with
      | extern _ => simp [hv] at h
      | code body =>
        simp only [hv, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at h
        obtain ⟨⟨⟨⟨⟨hl, hpos⟩, hnd⟩, hfr⟩, hargs⟩, h⟩ := h
        have hL := argsChk_sound hrec hargs
        have hfr' := fresh_params hfr
        rcases h with ⟨-, h | h⟩ | h
        · cases hr : recHead? σ c with
          | none => simp [hr] at h
          | some cp =>
            obtain ⟨ci, pre⟩ := cp
            simp only [hr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true,
              List.mem_range] at h
            obtain ⟨⟨⟨hla, hla'⟩, hcl⟩, i, -, hi⟩ := h
            obtain ⟨h1, h2, h3, h4, -, h6, -⟩ := recHead_sound hr
            cases hp : (declParams dg)[i]? with
            | none => rw [hp] at hi; cases hi
            | some p =>
              rw [hp] at hi
              simp only at hi
              cases hk : findKey K c (some i) with
              | some k =>
                rw [hk] at hi
                simp only [Bool.and_eq_true] at hi
                obtain ⟨⟨hus, hsn⟩, hst⟩ := hi
                obtain ⟨hkm, hkg, hki⟩ := findKey_spec hk
                have hus' := levelsEqB_eq hus
                have hcode := (hK k hkm dg body (by rw [hkg]; exact hd) hv).1 i ci pre p hki
                  (by rw [hkg]; exact hr) hp
                rw [hkg, hus'] at hcode
                exact VConv.appRec (Ng := k.Ng) (Tg := k.Tg) hc hd hv h1 h2 h3 h4 h6 hl hpos hla
                  hla' hnd (fvOcc_of_noFV _ hcl) hfr'
                  (fun q hq => ngOf_premiseG (σ := σ) (C := C) hnt q (subB_spec hsn q hq)) hp
                  hcode hL (fun qt hqt => htg dg qt (subTB_spec hst qt hqt))
              | none =>
                rw [hk] at hi
                simp only [Bool.and_eq_true] at hi
                exact VConv.appRec hc hd hv h1 h2 h3 h4 h6 hl hpos hla hla' hnd
                  (fvOcc_of_noFV _ hcl) hfr' (ngOf_premiseG (σ := σ) (C := C) hnt) hp
                  (hrec _ hi.2) hL (htg dg)
        · cases hu : σ.unfold? c with
          | none => simp [hu] at h
          | some ce =>
            obtain ⟨ci, eg⟩ := ce
            simp only [hu, Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨hla, hcl⟩, hcode⟩ := h
            cases hk : findKey K c none with
            | some k =>
              rw [hk] at hcode
              simp only [Bool.and_eq_true] at hcode
              obtain ⟨⟨hus, hsn⟩, hst⟩ := hcode
              obtain ⟨hkm, hkg, hki⟩ := findKey_spec hk
              have hus' := levelsEqB_eq hus
              have hcd := (hK k hkm dg body (by rw [hkg]; exact hd) hv).2 ci eg hki
                (by rw [hkg]; exact hu)
              rw [hus'] at hcd
              refine VConv.app (Ng := k.Ng) (Tg := k.Tg) hc hd hv hu hl hpos hla hnd
                (fvOcc_of_noFV _ hcl) hfr' ?_ hcd hL (fun qt hqt => htg dg qt (subTB_spec hst qt hqt))
              intro q hq
              obtain ⟨j, d, h1, h2, h3⟩ := ngOf_spec (subB_spec hsn q hq)
              exact ⟨j, d, h1, h2, natDen_of_B h3⟩
            | none =>
              rw [hk] at hcode
              simp only [Bool.and_eq_true] at hcode
              refine VConv.app hc hd hv hu hl hpos hla hnd (fvOcc_of_noFV _ hcl) hfr' ?_
                (hrec _ hcode.2) hL (htg dg)
              intro q hq
              obtain ⟨j, d, h1, h2, h3⟩ := ngOf_spec hq
              exact ⟨j, d, h1, h2, natDen_of_B h3⟩
        · obtain ⟨⟨-, hfxc⟩, h⟩ := h
          have hfx := fxChk_sound (C := C) hfxc
          rcases h with h | h
          · cases hr : recHead? σ c with
            | none => simp [hr] at h
            | some cp =>
              obtain ⟨ci, pre⟩ := cp
              simp only [hr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true,
                List.mem_range] at h
              obtain ⟨⟨⟨hla, hla'⟩, hcl⟩, i, -, hi⟩ := h
              obtain ⟨h1, h2, h3, h4, -, h6, -⟩ := recHead_sound hr
              cases hp : (declParams dg)[i]? with
              | none => rw [hp] at hi; cases hi
              | some p =>
                rw [hp] at hi
                exact VConv.appRecF hc hd hv h1 h2 h3 h4 h6 hl hpos hla hla' hnd
                  (fvOcc_of_noFV _ hcl) hfr' (ngOf_premiseG (σ := σ) (C := C) hnt) hp hfx
                  (hrec _ hi) hL (htg dg)
          · cases hu : σ.unfold? c with
            | none => simp [hu] at h
            | some ce =>
              obtain ⟨ci, eg⟩ := ce
              simp only [hu, Bool.and_eq_true, decide_eq_true_eq] at h
              obtain ⟨⟨hla, hcl⟩, hcode⟩ := h
              refine VConv.appF hc hd hv hu hl hpos hla hnd (fvOcc_of_noFV _ hcl) hfr' ?_ hfx
                (hrec _ hcode) hL (htg dg)
              intro q hq
              obtain ⟨j, d, h1, h2, h3⟩ := ngOf_spec hq
              exact ⟨j, d, h1, h2, natDen_of_B h3⟩

theorem callChk_sound (hK : ∀ k ∈ K, k.Holds σ C P) (hN : NatOK σ P)
    (hsig : sigOKB S P F = true) (htsig : tsigOKB P T F = true) {N : List FVarId}
    {R : RCtx} {c : Name} {us : List Level} {ds : List Den}
    {es : List Expr} (h : callChk σ P S T K rec N R c us ds es = true) :
    VConv σ C P N R (.const c ds) (mkAppN (.const c us) es.toArray) := by
  unfold callChk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · exact callChkG_sound hrec hK (fun d hd => rtNat_of_B hN hsig hd)
      (fun dg => by
        split
        · exact tgOfA_premise hN htsig
        · intro qt hq; cases hq) h
  · exact callChkG_sound hrec hK (fun d hd => rtNat_of_natArg hN hsig htsig hd)
      (fun _ => tgOf_premise hN htsig) h

theorem ctorChk_sound {N : List FVarId} {R : RCtx} {c : Name} {us : List Level} {ds : List Den}
    {es : List Expr} (h : ctorChk σ P rec N R c ds es = true) :
    VConv σ C P N R (.const c ds) (mkAppN (.const c us) es.toArray) := by
  unfold ctorChk at h
  split at h
  · rename_i cv hcv
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hok, hz⟩, hs⟩, hl⟩, hargs⟩, hpe⟩ := h
    simp only [Bool.or_eq_true] at hpe
    exact vconv_ctorOKV hcv hok hz hs hl (argsChk_sound hrec hargs)
      (hpe.symm.imp id fun hpe d hd => isErasedD_spec (List.all_eq_true.mp hpe d hd))
  · cases h

theorem convChk_sound (hK : ∀ k ∈ K, k.Holds σ C P) (hS : SuccOK P) (hN : NatOK σ P)
    (hsig : sigOKB S P F = true)
    (htsig : tsigOKB P T F = true) {N : List FVarId} {R : RCtx} {d : Den} {e : Expr}
    (h : convChk σ P S T K rec N R d e = true) : VConv σ C P N R d e := by
  unfold convChk at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · split at h
    · exact .mdata (hrec _ h)
    · cases h
  split at h
  · rename_i p
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · rw [exprEqB_eq h]; exact .var
    · simp only [Bool.and_eq_true] at h
      obtain ⟨-, h⟩ := h
      split at h
      · rename_i e' hs
        exact .conv (convStep_sound hs) (hrec _ h)
      · cases h
  · rename_i k
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | ⟨h, hσ⟩) | ⟨-, h⟩
    · rw [exprEqB_eq h]; exact .nat (.lit k)
    · rw [exprEqB_eq h]; exact .conv (ofNat_conv (ofNatEnv_of_B hσ) k) (.nat (.lit k))
    · split at h
      · rename_i e' hs
        exact .conv (convStep_sound hs) (hrec _ h)
      · cases h
  · rename_i c ds
    cases hh : headOf e with
    | none =>
      simp only [hh, Bool.and_eq_true] at h
      obtain ⟨-, h⟩ := h
      split at h
      · rename_i e' hs
        exact .conv (convStep_sound hs) (hrec _ h)
      · cases h
    | some cu =>
      obtain ⟨c', us⟩ := cu
      simp only [hh, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.isEmpty_iff,
        bne_iff_ne, ne_eq] at h
      rcases h with ⟨rfl, h⟩ | ⟨-, h⟩
      · have he := headOf_spec hh
        rcases h with ((((⟨⟨rfl, rfl⟩, ha⟩ | ⟨rfl, h⟩) | h) | h) | h) | h
        · rw [he, ha]; exact .nat .zero
        · revert h he
          cases ds with
          | nil => simp
          | cons d' ds =>
            cases ds with
            | cons => simp
            | nil =>
              cases ha : argsOf e with
              | nil => simp
              | cons a as =>
                cases as with
                | cons => simp
                | nil =>
                  intro h he
                  simp only [Bool.and_eq_true] at h
                  rw [he]
                  exact .succR hS (hrec _ h.2) (rtNat_of_natArg hN hsig htsig h.1)
        · rw [he]; exact ctorChk_sound hrec h
        · rw [he]; exact recCallChk_sound hrec hN hsig htsig h
        · rw [he]; exact callChk_sound hrec hK hN hsig htsig h
        · rw [he]; exact callDataB_sound h
      · split at h
        · rename_i e' hs
          exact .conv (convStep_sound hs) (hrec _ h)
        · cases h
  · split at h
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨rfl, rfl⟩, hp⟩, hc⟩, hr⟩ := h
      exact .proj (hrec _ hr) hp (projCtors_of_B hc)
    · split at h
      · rename_i e' hs
        exact .conv (convStep_sound hs) (hrec _ h)
      · cases h
  · simp only [Bool.or_eq_true] at h
    rcases h with (((h | h) | h) | h) | h
    · cases e with
      | const c us =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨ha, hb⟩ := h
        refine vconv_erased_atom ha ?_
        revert hb
        cases srcErase σ (.const c us) [] <;> simp
      | _ => simp at h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨ha, hb⟩ := h
      refine vconv_erased_atomApp ha ?_
      revert hb
      cases srcErase σ e [] <;> simp
    · exact vconv_erased_propCtor h
    · cases e with
      | fvar p => exact .erasedTy (by simpa using h)
      | _ => simp at h
    · split at h
      · rename_i e' hs
        exact .conv (convStep_sound hs) (hrec _ h)
      · cases h
  · cases h


theorem altsChk_sound {N : List FVarId} {R : RCtx} {δ : DEnv} {iv : InductiveVal}
    {as : List Expr} {m : Expr} {cs : Cases .pure} {dsc : Bool}
    (hn : Ex3.ctorsInB σ.decls iv.name iv.ctors = true)
    (h : altsChk σ rec N R δ iv as m cs dsc = true) :
    ∀ k cv minor ps code, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
      as[casesMajor iv + 1 + cv.cidx]? = some minor → altFor cs.alts.toList k = some (ps, code) →
      VCode σ C P N (R.ext m ps) []
        (if dsc then (cs.discr, .const k (ps.map .var)) :: δ else δ)
        (betaN minor (ps.map .fvar)) code := by
  intro k cv minor ps code hk hi hm ha
  have hkm := Ex3.ctor_mem hn hk hi
  unfold altsChk at h
  have := List.all_eq_true.mp h k hkm
  simp only [hk, hm, ha] at this
  exact hrec _ this

theorem altsChkP_sound {N : List FVarId} {R : RCtx} {δ : DEnv} {iv : InductiveVal}
    {as : List Expr} {m : Expr} {cs : Cases .pure}
    (hn : Ex3.ctorsInB σ.decls iv.name iv.ctors = true)
    (h : altsChkP σ rec N R δ iv as m cs = true) :
    ∀ k cv minor ps code, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
      as[casesMajor iv + 1 + cv.cidx]? = some minor → altFor cs.alts.toList k = some (ps, code) →
      VCode σ C P N (R.extR m cv.numParams ps) []
        ((cs.discr, .const k (List.replicate cv.numParams .erased ++ ps.map .var)) :: δ)
        (betaN minor (ps.map .fvar)) code := by
  intro k cv minor ps code hk hi hm ha
  have hkm := Ex3.ctor_mem hn hk hi
  unfold altsChkP at h
  have := List.all_eq_true.mp h k hkm
  simp only [hk, hm, ha] at this
  exact hrec _ this

theorem altsChkT_sound {N : List FVarId} {R : RCtx} {δ : DEnv} {iv : InductiveVal}
    {as : List Expr} {m : Expr} {cs : Cases .pure} {t : RTy}
    (hn : Ex3.ctorsInB σ.decls iv.name iv.ctors = true)
    (h : altsChkT σ rec N R δ iv as m cs t = true) :
    ∀ k cv minor ps code, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
      as[casesMajor iv + 1 + cv.cidx]? = some minor → altFor cs.alts.toList k = some (ps, code) →
      VCode σ C P (natOfTy ps (t.fieldTys k) ++ N)
        ((R.extR m cv.numParams ps).withTy (ps.zip (t.fieldTys k))) []
        ((cs.discr, .const k (List.replicate cv.numParams .erased ++ ps.map .var)) :: δ)
        (betaN minor (ps.map .fvar)) code := by
  intro k cv minor ps code hk hi hm ha
  have hkm := Ex3.ctor_mem hn hk hi
  unfold altsChkT at h
  have := List.all_eq_true.mp h k hkm
  simp only [hk, hm, ha] at this
  exact hrec _ this

theorem altsChkTV_sound {N : List FVarId} {R : RCtx} {δ : DEnv} {iv : InductiveVal}
    {as : List Expr} {m : Expr} {cs : Cases .pure} {t : RTy}
    (hn : Ex3.ctorsInB σ.decls iv.name iv.ctors = true)
    (h : altsChkTV σ rec N R δ iv as m cs t = true) :
    ∀ k cv minor ps code, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
      as[casesMajor iv + 1 + cv.cidx]? = some minor → altFor cs.alts.toList k = some (ps, code) →
      VCode σ C P (natOfTy ps (t.fieldTys k) ++ N)
        ((R.extR m cv.numParams ps).withTy (ps.zip (t.fieldTys k))) []
        (altDen (altQT σ rec N R δ iv as m cs t true k) cs.discr
          (.const k (List.replicate cv.numParams .erased ++ ps.map .var)) δ)
        (betaN minor (ps.map .fvar)) code := by
  intro k cv minor ps code hk hi hm ha
  have hkm := Ex3.ctor_mem hn hk hi
  unfold altsChkTV at h
  have h1 := List.all_eq_true.mp h k hkm
  simp only [Bool.or_eq_true] at h1
  cases hb : altQT σ rec N R δ iv as m cs t true k with
  | true =>
    have h2 := hb
    unfold altQT at h2
    simp only [hk, hm, ha] at h2
    exact hrec _ h2
  | false =>
    rcases h1 with h1 | h1
    · rw [hb] at h1; cases h1
    · unfold altQT at h1
      simp only [hk, hm, ha] at h1
      exact hrec _ h1

omit hrec in
theorem casesTSide_of {iv : InductiveVal} {as : List Expr} {cs : Cases .pure} {δ : DEnv}
    {t : RTy} (hn : Ex3.ctorsInB σ.decls iv.name iv.ctors = true)
    (h : iv.ctors.all (casesSideB σ P iv as cs δ false) = true)
    (ht : iv.ctors.all (casesTSideB σ iv cs t) = true) :
    ∀ k cv, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
      k ≠ ``Nat.zero ∧ k ≠ ``Nat.succ ∧ P.ctor? k = some (cv.numParams, cv.numFields) ∧
      ∃ minor ps code, as[casesMajor iv + 1 + cv.cidx]? = some minor ∧
        altFor cs.alts.toList k = some (ps, code) ∧ ps.length = cv.numFields ∧ ps.Nodup ∧
        cv.numFields ≤ lamArity minor ∧ (∀ y ∈ ps, look δ y = .var y) ∧
        (∀ y ∈ ps, fvOcc y minor = false) ∧ KFresh [] ps ∧
        t.fields k = some (cv.numParams, t.fieldTys k) ∧ ps.length = (t.fieldTys k).length := by
  intro k cv hk hi
  obtain ⟨h1, h2, h3, minor, ps, code, hm, ha, hl, hnd, hla, hlk, hoc, hkf⟩ :=
    casesSide_of _ hn h k cv hk hi
  have hkm := Ex3.ctor_mem hn hk hi
  have := List.all_eq_true.mp ht k hkm
  simp only [casesTSideB, hk, ha, Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨h1, h2, h3, minor, ps, code, hm, ha, hl, hnd, hla, hlk, hoc, hkf, this.1, this.2⟩

theorem natChk_sound (hS : SuccOK P) {N : List FVarId} {R : RCtx} {δ : DEnv} {c : Name}
    {dv : DefinitionVal}
    {us : List Level} {iv : InductiveVal} {as : List Expr} {m : Expr} {cs : Cases .pure}
    (hdef : findDecl σ.decls c = some (.defnInfo dv)) (hcs : σ.casesOn? c = some iv)
    (hlen : as.length = casesArity iv) (hnat : iv.name = ``Nat)
    (hsort : ∀ l, casesSortLevel iv us = some l → EvidentZero l = false)
    (hm : as[casesMajor iv]? = some m) (hd : VConv σ C P N R (look δ cs.discr) m)
    (h : natChk σ rec N R δ iv as m cs = true) :
    VCode σ C P N R [] δ (mkAppN (.const c us) as.toArray) (.cases cs) := by
  unfold natChk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hnd, h⟩ := h
  split at h
  · rename_i minor0 minor1 ps0 code0 y code1 h0 h1 ha0 ha1
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨hla, hy⟩, hocc⟩, hc0⟩, hc1⟩ := h
    simp only [Bool.or_eq_true] at hnd
    rcases hnd with hnd | hnc
    · rcases hc1 with hc1 | hc1
      · exact VCode.natCases hdef hcs hlen hnat hsort hm hd (natDen_of_B hnd) h0 h1 ha0 ha1 hla
          (Ex9.look_of_all hy) hocc (fun _ _ _ h => by cases h) (hrec _ hc0) (hrec _ hc1)
      · exact VCode.natCasesD hS hdef hcs hlen hnat hsort hm hd (natDen_of_B hnd) h0 h1 ha0 ha1
          hla (Ex9.look_of_all hy) hocc (fun _ _ _ h => by cases h) (hrec _ hc0) (hrec _ hc1)
    · rcases hc1 with hc1 | hc1
      · exact VCode.natCasesK hdef hcs hlen hnat hsort hm hd (natCtors_of_B hnc) h0 h1 ha0 ha1
          hla (Ex9.look_of_all hy) hocc (fun _ _ _ h => by cases h) (hrec _ hc0) (hrec _ hc1)
      · exact VCode.natCasesDK hS hdef hcs hlen hnat hsort hm hd (natCtors_of_B hnc) h0 h1 ha0
          ha1 hla (Ex9.look_of_all hy) hocc (fun _ _ _ h => by cases h) (hrec _ hc0)
          (hrec _ hc1)
  · cases h

theorem casesChk_sound (hS : SuccOK P) (hN : NatOK σ P) (htsig : tsigOKB P T F = true)
    {N : List FVarId} {R : RCtx} {δ : DEnv} {e : Expr}
    {cs : Cases .pure}
    (h : casesChk σ P T rec N R δ e cs = true) : VCode σ C P N R [] δ e (.cases cs) := by
  unfold casesChk at h
  cases hh : headOf e with
  | none => simp [hh] at h
  | some cu =>
    obtain ⟨c, us⟩ := cu
    simp only [hh] at h
    rw [headOf_spec hh]
    split at h
    · rename_i dv iv hdef hcs
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hlen, hsort⟩, h⟩ := h
      split at h
      · rename_i m hm
        simp only [Bool.and_eq_true] at h
        obtain ⟨hd, h⟩ := h
        have hd' := hrec _ hd
        split at h
        · rename_i hnat
          exact natChk_sound hrec hS hdef hcs hlen (by simpa using hnat) (sort_of hsort) hm hd' h
        · rename_i hnat
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h
          obtain ⟨⟨hp, hn⟩, h⟩ := h
          have hnat' : iv.name ≠ ``Nat := by simpa using hnat
          rcases h with ((hT | ⟨hs, ha⟩) | ⟨hs, ha⟩) | ⟨hs, ha⟩
          · obtain ⟨⟨⟨-, hvp⟩, hs⟩, ht⟩ := hT
            split at ht
            · rename_i t hinf
              simp only [Bool.and_eq_true] at ht
              obtain ⟨⟨htd, hts⟩, ha⟩ := ht
              simp only [Bool.or_eq_true] at ha
              rcases ha with ha | ha
              · exact VCode.casesT hdef hcs hlen hnat' hp (sort_of hsort) hm hd'
                  (rtTy_of_B hN htsig htd) (casesTSide_of hn hs hts) (altsChkT_sound hrec hn ha) hvp
              · exact VCode.casesTV (fun k => altQT σ rec N R δ iv (argsOf e) m cs t true k)
                  hdef hcs hlen hnat' hp (sort_of hsort) hm hd'
                  (rtTy_of_B hN htsig htd) (casesTSide_of hn hs hts) (altsChkTV_sound hrec hn ha) hvp
            · cases ht
          · refine VCode.cases hdef hcs hlen hnat' hp (sort_of hsort) hm hd'
              (casesSide_of _ hn hs) ?_
            intro k cv minor ps code hk hi hmn hal
            have := altsChk_sound hrec hn ha k cv minor ps code hk hi hmn hal
            simpa using this
          · refine VCode.casesD hdef hcs hlen hnat' hp (sort_of hsort) hm hd'
              (casesDSide_of _ hn hs) ?_
            intro k cv minor ps code hk hi hmn hal
            have := altsChk_sound hrec hn ha k cv minor ps code hk hi hmn hal
            simpa using this
          · exact VCode.casesDPR hdef hcs hlen hnat' hp (sort_of hsort) hm hd'
              (casesSide_of _ hn hs.2) (altsChkP_sound hrec hn ha) hs.1.2
      · cases h
    · cases h

omit hrec in
theorem casesXSide_of {iv : InductiveVal} {as : List Expr} {cs : Cases .pure} {δ : DEnv}
    {x : FVarId} (hn : Ex3.ctorsInB σ.decls iv.name iv.ctors = true)
    (h : iv.ctors.all (casesSideB σ P iv as cs δ false) = true)
    (hx : iv.ctors.all (casesXSideB σ iv as cs x) = true) :
    ∀ k cv, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
      k ≠ ``Nat.zero ∧ k ≠ ``Nat.succ ∧ P.ctor? k = some (cv.numParams, cv.numFields) ∧
      ∃ minor ps code, as[casesMajor iv + 1 + cv.cidx]? = some minor ∧
        altFor cs.alts.toList k = some (ps, code) ∧ ps.length = cv.numFields ∧ ps.Nodup ∧
        cv.numFields + 1 ≤ lamArity minor ∧ (∀ y ∈ ps, look δ y = .var y) ∧
        (∀ y ∈ ps, fvOcc y minor = false) ∧ KFresh [] ps ∧ x ∉ ps ∧ minor.isLambda = true := by
  intro k cv hk hi
  obtain ⟨h1, h2, h3, minor, ps, code, hm, ha, hl, hnd, -, hlk, hoc, hkf⟩ :=
    casesSide_of _ hn h k cv hk hi
  have hkm := Ex3.ctor_mem hn hk hi
  have := List.all_eq_true.mp hx k hkm
  simp only [casesXSideB, hk, hm, ha, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    at this
  obtain ⟨⟨hla, hxp⟩, hml⟩ := this
  refine ⟨h1, h2, h3, minor, ps, code, hm, ha, hl, hnd, hla, hlk, hoc, hkf, ?_, hml⟩
  simpa using hxp

theorem altsChkX_sound {N : List FVarId} {R : RCtx} {δ : DEnv} {iv : InductiveVal}
    {as : List Expr} {m : Expr} {cs : Cases .pure} {x : FVarId}
    (hn : Ex3.ctorsInB σ.decls iv.name iv.ctors = true)
    (h : altsChkX σ rec N R δ iv as m cs x = true) :
    ∀ k cv minor ps code, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
      as[casesMajor iv + 1 + cv.cidx]? = some minor → altFor cs.alts.toList k = some (ps, code) →
      VCode σ C P N (R.ext m ps) [] δ (betaN minor (ps.map .fvar ++ [.fvar x])) code := by
  intro k cv minor ps code hk hi hm ha
  have hkm := Ex3.ctor_mem hn hk hi
  unfold altsChkX at h
  have := List.all_eq_true.mp h k hkm
  simp only [hk, hm, ha] at this
  exact hrec _ this

theorem casesXChk_sound {N : List FVarId} {R : RCtx} {δ : DEnv} {e : Expr} {cs : Cases .pure}
    (h : casesXChk σ P rec N R δ e cs = true) : VCode σ C P N R [] δ e (.cases cs) := by
  unfold casesXChk at h
  split at h
  · rename_i S x
    cases hh : headOf S with
    | none => simp [hh] at h
    | some cu =>
      obtain ⟨c, us⟩ := cu
      simp only [hh] at h
      rw [headOf_spec hh]
      split at h
      · rename_i dv iv hdef hcs
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨hlen, hnat⟩, hp⟩, hsort⟩, hn⟩, hs⟩, hxs⟩, h⟩ := h
        split at h
        · rename_i m hm
          simp only [Bool.and_eq_true] at h
          obtain ⟨hd, ha⟩ := h
          exact VCode.casesX hdef hcs hlen hnat hp (sort_of hsort) hm (hrec _ hd)
            (casesXSide_of hn hs hxs) (altsChkX_sound hrec hn ha)
        · cases h
      · cases h
  · cases h

theorem codeChk_sound (hS : SuccOK P) (hN : NatOK σ P) (hsig : sigOKB S P F = true)
    (htsig : tsigOKB P T F = true)
    {N : List FVarId} {R : RCtx} {δ : DEnv} {e : Expr}
    {code : Code .pure}
    (h : codeChk σ P S T rec N R δ e code = true) : VCode σ C P N R [] δ e code := by
  unfold codeChk at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · split at h
    · rename_i x
      simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · exact VCode.ret (hrec _ h)
      · exact VCode.retR (hrec _ h)
    · rename_i ld k
      simp only [Bool.or_eq_true] at h
      rcases h with (h | h) | h
      · simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at h
        obtain ⟨⟨hnf, hsub⟩, hk⟩ := h
        have hnf' : ∀ f args, ld.value ≠ .fvar f args := by
          intro f args heq
          rw [heq] at hnf
          simp at hnf
        rcases hsub with (⟨e', hmem, hv⟩ | ⟨e', hmem, hv⟩) | ⟨-, hsub⟩
        · exact VCode.let_ hnf' (hrec _ hv) (letPre_of_strict (strictSubs_spec 8 e e' hmem))
            (hrec _ hk)
        · exact VCode.let_ hnf' (hrec _ hv) (betaArg_pre hmem) (hrec _ hk)
        · obtain ⟨n, T', v, b, nd, e', rfl, hst, hv⟩ := letValSubs_spec hsub
          exact VCode.let_ hnf' (hrec _ hv) (letPre_of_strict_letE hst) (hrec _ hk)
      · unfold zetaChk at h
        split at h
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          obtain ⟨⟨⟨⟨⟨hnf, hoT⟩, hob⟩, hδ⟩, hv⟩, hk⟩ := h
          have hnf' : ∀ f args, ld.value ≠ .fvar f args := by
            intro f args heq
            rw [heq] at hnf
            simp at hnf
          split at hk
          · rename_i hna
            try simp only [Bool.and_eq_true] at hna
            exact VCode.zetaN hnf' (hrec _ hv) (rtNat_of_natArg hN hsig htsig hna.2) hoT hob
              (Ex9.look_of_all hδ) (fun _ _ _ h => by cases h) (hrec _ hk)
          · exact VCode.zeta hnf' (hrec _ hv) hoT hob (Ex9.look_of_all hδ)
              (fun _ _ _ h => by cases h) (hrec _ hk)
        · cases h
      · unfold aliasChk at h
        split at h
        · rename_i a args hva
          simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at h
          obtain ⟨⟨hemp, hsub⟩, hk⟩ := h
          have ha0 : args = #[] := by simpa using hemp
          subst ha0
          rcases hsub with ⟨e', hmem, hv⟩ | ⟨e', hmem, hv⟩
          · exact VCode.alias hva (hrec _ hv) (letPre_of_strict (strictSubs_spec 8 e e' hmem))
              (hrec _ hk)
          · exact VCode.alias hva (hrec _ hv) (betaArg_pre hmem) (hrec _ hk)
        · cases h
    · simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · exact casesChk_sound hrec hS hN htsig h
      · exact casesXChk_sound hrec h
    · exact VCode.noVal (fun θ _ v => noValHead_sound h θ v)
    · split at h
      · rename_i c' hc'
        exact VCode.inl (fun ρ hf => Init.inl_fresh hc' (fun _ h => by cases h) hf)
          (fun ρ n w hr => Init.inl_sound n hc' ⟨fun _ _ _ => rfl, fun _ h => (by cases h)⟩ hr)
          (hrec _ h)
      · cases h
    · simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · split at h
        · rename_i c' hc'
          exact VCode.inl (fun ρ hf => Init.inl_fresh hc' (fun _ h => by cases h) hf)
            (fun ρ n w hr => Init.inl_sound n hc' ⟨fun _ _ _ => rfl, fun _ h => (by cases h)⟩ hr)
            (hrec _ h)
        · cases h
      · split at h
        · rename_i c' hc'
          exact VCode.inl (fun ρ hf => Init.Inl0.inl0_fresh hc' (fun _ h => by cases h) hf)
            (fun ρ n w hr =>
              Init.Inl0.inl0_sound n hc' ⟨fun _ _ _ => rfl, fun _ h => (by cases h)⟩ hr)
            (hrec _ h)
        · cases h
    · cases h
  · split at h
    · rename_i e' hs
      exact VCode.conv (convStep_sound hs) (hrec _ h)
    · cases h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    split at h
    · rename_i e' hs
      exact VCode.conv (orStep_sound hs) (hrec _ h)
    · cases h

end

/-- **Soundness of the decision procedure**, for every conversion `C`, in a program whose
successor is the unbounded one (`SuccOK`), with the constructors of `Nat` (`NatOK`), for a valid
signature of number-returning declarations (`sigOKB`). -/
theorem chk_sound {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog} {S : Sig} {T : TSig}
    {K : List CKey} {F : Nat} (hS : SuccOK P) (hN : NatOK σ P) (hsig : sigOKB S P F = true)
    (htsig : tsigOKB P T F = true) (hK : ∀ k ∈ K, k.Holds σ C P) :
    ∀ (n : Nat) (q : Q), chk σ P S T K n q = true → q.holds σ C P
  | 0, _, h => by simp [chk] at h
  | n + 1, .conv N R d e, h =>
    convChk_sound (fun q hq => chk_sound hS hN hsig htsig hK n q hq) hK hS hN hsig htsig h
  | n + 1, .code N R δ e code, h =>
    codeChk_sound (fun q hq => chk_sound hS hN hsig htsig hK n q hq) hS hN hsig htsig h

end Front.Lcnf.Check
