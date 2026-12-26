import EraseProof.TargetFacts

/-!
# The full λ□ evaluation, restricted to the image of `LBTerm`

`LBTerm` (`LeanToLambdaBox/Basic.lean`) lacks the constructors `tVar`, `tEvar`, `tCoFix`,
`tLazy`, `tForce` and the float, string and array primitives of MetaRocq's `EAst.term`, and
`LBEval` (`EraseProof/Target.lean`) lacks the rules of MetaRocq's `EWcbvEval.eval` that mention them
(`eval_cofix_case`, `eval_cofix_proj`, `eval_force`, the non-integer cases of `eval_primitive`,
`isLazyApp` in `eval_app_cong`, `tCoFix` and `tLazy` in `atom`).

This file transcribes all of `EAst.term` (`ETerm`) and all rules of `eval` (`EEval`), embeds
`LBTerm` into `ETerm` (`emb`, with `fvar` sent to `tVar`, which has no rule in either relation)
and the environment (`embEnv`), and proves that on the image the two relations agree
(`eeval_emb_iff`): the omitted rules never apply to a term in the image.

References: `MR E/EAst.v:29 term`, `MR E/ECSubst.v:14 csubst`, `MR E/EWcbvEval.v:119 eval`
(MetaRocq as installed in the opam switch of release `pg-opam-6329e1050a5a`).
-/

open Lean

namespace EraseProof.Boundary

/-- `EAst.term` (`MR E/EAst.v:29`). `tPrim` is split by primitive tag; the float model is kept
abstract as its bit pattern. -/
inductive ETerm where
  | box
  | rel (n : Nat)
  | var (x : String)
  | evar (n : Nat) (args : List ETerm)
  | lambda (na : BinderName) (b : ETerm)
  | letIn (na : BinderName) (b b' : ETerm)
  | app (u v : ETerm)
  | const (kn : Kername)
  | construct (ind : InductiveId) (c : Nat) (args : List ETerm)
  | case (ip : InductiveId × Nat) (c : ETerm) (brs : List (List BinderName × ETerm))
  | proj (p : ProjectionInfo) (c : ETerm)
  | fix (defs : List (@FixDef ETerm)) (idx : Nat)
  | cofix (defs : List (@FixDef ETerm)) (idx : Nat)
  | primInt (i : BitVec 63)
  | primFloat (f : UInt64)
  | primString (s : String)
  | primArray (vs : List ETerm) (d : ETerm)
  | lazy (t : ETerm)
  | force (t : ETerm)
  deriving Inhabited

mutual
/-- `MR E/ECSubst.v:14 csubst`. -/
def ecsubst (t : ETerm) (k : Nat) : ETerm → ETerm
  | .box => .box
  | .rel n => if k = n then t else if k < n then .rel (n - 1) else .rel n
  | .var x => .var x
  | .evar ev args => .evar ev (ecsubstL t k args)
  | .lambda na b => .lambda na (ecsubst t (k + 1) b)
  | .letIn na b b' => .letIn na (ecsubst t k b) (ecsubst t (k + 1) b')
  | .app u v => .app (ecsubst t k u) (ecsubst t k v)
  | .const kn => .const kn
  | .construct i n args => .construct i n (ecsubstL t k args)
  | .case ip c brs => .case ip (ecsubst t k c) (ecsubstB t k brs)
  | .proj p c => .proj p (ecsubst t k c)
  | .fix defs i => .fix (ecsubstD t (k + defs.length) defs) i
  | .cofix defs i => .cofix (ecsubstD t (k + defs.length) defs) i
  | .primInt i => .primInt i
  | .primFloat f => .primFloat f
  | .primString s => .primString s
  | .primArray vs d => .primArray (ecsubstL t k vs) (ecsubst t k d)
  | .lazy u => .lazy (ecsubst t k u)
  | .force u => .force (ecsubst t k u)
/-- `ecsubst` on lists. -/
def ecsubstL (t : ETerm) (k : Nat) : List ETerm → List ETerm
  | [] => []
  | a :: as => ecsubst t k a :: ecsubstL t k as
/-- `ecsubst` on branches. -/
def ecsubstB (t : ETerm) (k : Nat) :
    List (List BinderName × ETerm) → List (List BinderName × ETerm)
  | [] => []
  | (ns, b) :: bs => (ns, ecsubst t (k + ns.length) b) :: ecsubstB t k bs
/-- `ecsubst` on fixpoint bodies. -/
def ecsubstD (t : ETerm) (k : Nat) : List (@FixDef ETerm) → List (@FixDef ETerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, ecsubst t k b, r⟩ :: ecsubstD t k ds
end

/-- `MR E/EAst.v:51 mkApps`. -/
def emkApps (t : ETerm) : List ETerm → ETerm
  | [] => t
  | a :: as => emkApps (.app t a) as

/-- `MR E/ECSubst.v:46 substl`. -/
def esubstl (ts : List ETerm) (b : ETerm) : ETerm := ts.foldl (fun b t => ecsubst t 0 b) b

/-- `MR E/EGlobalEnv.v:210 fix_subst`. -/
def efixSubst (defs : List (@FixDef ETerm)) : List ETerm :=
  (List.range defs.length).reverse.map (fun i => .fix defs i)

/-- `cofix_subst` (`MR E/EGlobalEnv.v`). -/
def ecofixSubst (defs : List (@FixDef ETerm)) : List ETerm :=
  (List.range defs.length).reverse.map (fun i => .cofix defs i)

/-- `MR E/EGlobalEnv.v:238 cunfold_fix`. -/
def ecunfoldFix (defs : List (@FixDef ETerm)) (i : Nat) : Option (Nat × ETerm) :=
  (defs[i]?).map fun d => (d.principalArgIdx, esubstl (efixSubst defs) d.body)

/-- `cunfold_cofix` (`MR E/EGlobalEnv.v`). -/
def ecunfoldCofix (defs : List (@FixDef ETerm)) (i : Nat) : Option (Nat × ETerm) :=
  (defs[i]?).map fun d => (d.principalArgIdx, esubstl (ecofixSubst defs) d.body)

/-- MetaRocq's `EAst.constant_body`. -/
structure EConstantBody where
  cst_body : Option ETerm

/-- MetaRocq's `EAst.global_decl`. -/
inductive EGlobalDecl where
  | constantDecl (cb : EConstantBody)
  | inductiveDecl (mib : MutualInductiveBody)

/-- MetaRocq's `EAst.global_declarations`. -/
abbrev EEnv := List (Kername × EGlobalDecl)

/-- `MR E/EGlobalEnv.v:54 lookup_constant`. -/
def elookupConst (S : EEnv) (kn : Kername) : Option EConstantBody :=
  match S.find? (·.1 == kn) with
  | some (_, .constantDecl cb) => some cb
  | _ => none

/-- `MR E/EGlobalEnv.v:68 lookup_inductive`. -/
def elookupInd (S : EEnv) (ind : InductiveId) :
    Option (MutualInductiveBody × OneInductiveBody) :=
  match S.find? (·.1 == ind.mutualBlockName) with
  | some (_, .inductiveDecl mib) => (mib.bodies[ind.idx]?).map (mib, ·)
  | _ => none

/-- `MR E/EGlobalEnv.v:81 lookup_constructor`. -/
def elookupCtor (S : EEnv) (ind : InductiveId) (c : Nat) :
    Option (MutualInductiveBody × OneInductiveBody × ConstructorBody) := do
  let (mib, oib) ← elookupInd S ind
  let cb ← oib.ctors[c]?
  pure (mib, oib, cb)

/-- `MR E/EGlobalEnv.v:169 constructor_isprop_pars_decl`. -/
def ectorIsPropParsDecl (S : EEnv) (ind : InductiveId) (c : Nat) :
    Option (Bool × Nat × ConstructorBody) :=
  (elookupCtor S ind c).map fun (mib, oib, cb) => (oib.propositional, mib.npars, cb)

/-- `MR E/EGlobalEnv.v:164 inductive_isprop_and_pars`. -/
def eindIsPropAndPars (S : EEnv) (ind : InductiveId) : Option (Bool × Nat) :=
  (elookupInd S ind).map fun (mib, oib) => (oib.propositional, mib.npars)

/-- `MR E/EGlobalEnv.v:281 iota_red`. -/
def eiotaRed (pars : Nat) (args : List ETerm) (br : List BinderName × ETerm) : ETerm :=
  esubstl (args.drop pars).reverse br.2

/-- `MR E/EAstUtils.v:18 head`. -/
def eheadOf : ETerm → ETerm | .app f _ => eheadOf f | t => t
/-- MetaRocq's `isLambda`. -/
def eisLambda : ETerm → Bool | .lambda .. => true | _ => false
/-- MetaRocq's `isBox`. -/
def eisBox : ETerm → Bool | .box => true | _ => false
/-- MetaRocq's `isFix`. -/
def eisFix : ETerm → Bool | .fix .. => true | _ => false
/-- MetaRocq's `isFixApp`. -/
def eisFixApp (t : ETerm) : Bool := eisFix (eheadOf t)
/-- MetaRocq's `isConstructApp`. -/
def eisConstructApp (t : ETerm) : Bool :=
  match eheadOf t with | .construct .. => true | _ => false
/-- MetaRocq's `isPrimApp`. -/
def eisPrimApp (t : ETerm) : Bool :=
  match eheadOf t with
  | .primInt .. | .primFloat .. | .primString .. | .primArray .. => true
  | _ => false
/-- MetaRocq's `isLazyApp`. -/
def eisLazyApp (t : ETerm) : Bool := match eheadOf t with | .lazy .. => true | _ => false

/-- `MR E/EWcbvEval.v:36 atom`. -/
def eatom (fl : WcbvFlags) (S : EEnv) : ETerm → Bool
  | .box | .cofix .. | .lambda .. | .lazy _ | .fix .. => true
  | .construct ind c [] => !fl.with_constructor_as_block && (elookupCtor S ind c).isSome
  | _ => false

/-- `MR E/EWcbvEval.v:119 eval`, every rule. `eval_primitive` is split into one rule per
primitive tag. -/
inductive EEval (fl : WcbvFlags) (S : EEnv) : ETerm → ETerm → Prop
  | box : EEval fl S a .box → EEval fl S t t' → EEval fl S (.app a t) .box
  | beta : EEval fl S f (.lambda na b) → EEval fl S a a' →
      EEval fl S (ecsubst a' 0 b) res → EEval fl S (.app f a) res
  | zeta : EEval fl S b0 b0' → EEval fl S (ecsubst b0' 0 b1) res →
      EEval fl S (.letIn na b0 b1) res
  | iota : fl.with_constructor_as_block = false →
      EEval fl S discr (emkApps (.construct ind c []) args) →
      ectorIsPropParsDecl S ind c = some (false, pars, cdecl) →
      brs[c]? = some br → args.length = pars + cdecl.nargs →
      (args.drop pars).length = br.1.length →
      EEval fl S (eiotaRed pars args br) res → EEval fl S (.case (ind, pars) discr brs) res
  | iotaBlock : fl.with_constructor_as_block = true →
      EEval fl S discr (.construct ind c args) →
      ectorIsPropParsDecl S ind c = some (false, pars, cdecl) →
      brs[c]? = some br → args.length = pars + cdecl.nargs →
      (args.drop pars).length = br.1.length →
      EEval fl S (eiotaRed pars args br) res → EEval fl S (.case (ind, pars) discr brs) res
  | iotaSing : fl.with_prop_case = true → EEval fl S discr .box →
      eindIsPropAndPars S ind = some (true, pars) → brs = [(n, f)] →
      EEval fl S (esubstl (List.replicate n.length .box) f) res →
      EEval fl S (.case (ind, pars) discr brs) res
  | fix : fl.with_guarded_fix = true →
      EEval fl S f (emkApps (.fix mfix idx) argsv) → EEval fl S a av →
      ecunfoldFix mfix idx = some (argsv.length, fn) →
      EEval fl S (.app (emkApps fn argsv) av) res → EEval fl S (.app f a) res
  | fixValue : fl.with_guarded_fix = true →
      EEval fl S f (emkApps (.fix mfix idx) argsv) → EEval fl S a av →
      ecunfoldFix mfix idx = some (narg, fn) → argsv.length < narg →
      EEval fl S (.app f a) (.app (emkApps (.fix mfix idx) argsv) av)
  | fix' : fl.with_guarded_fix = false → EEval fl S f (.fix mfix idx) →
      ecunfoldFix mfix idx = some (narg, fn) → EEval fl S a av →
      EEval fl S (.app fn av) res → EEval fl S (.app f a) res
  | cofixCase : EEval fl S discr (emkApps (.cofix mfix idx) args) →
      ecunfoldCofix mfix idx = some (narg, fn) →
      EEval fl S (.case ip (emkApps fn args) brs) res → EEval fl S (.case ip discr brs) res
  | cofixProj : EEval fl S discr (emkApps (.cofix mfix idx) args) →
      ecunfoldCofix mfix idx = some (narg, fn) →
      EEval fl S (.proj p (emkApps fn args)) res → EEval fl S (.proj p discr) res
  | delta : elookupConst S c = some decl → decl.cst_body = some body →
      EEval fl S body res → EEval fl S (.const c) res
  | proj : fl.with_constructor_as_block = false →
      EEval fl S discr (emkApps (.construct p.indType 0 []) args) →
      ectorIsPropParsDecl S p.indType 0 = some (false, p.paramCount, cdecl) →
      args.length = p.paramCount + cdecl.nargs → args[p.paramCount + p.fieldIdx]? = some a →
      EEval fl S a res → EEval fl S (.proj p discr) res
  | projBlock : fl.with_constructor_as_block = true →
      EEval fl S discr (.construct p.indType 0 args) →
      ectorIsPropParsDecl S p.indType 0 = some (false, p.paramCount, cdecl) →
      args.length = p.paramCount + cdecl.nargs → args[p.paramCount + p.fieldIdx]? = some a →
      EEval fl S a res → EEval fl S (.proj p discr) res
  | projProp : fl.with_prop_case = true → EEval fl S discr .box →
      eindIsPropAndPars S p.indType = some (true, p.paramCount) →
      EEval fl S (.proj p discr) .box
  | construct : fl.with_constructor_as_block = false →
      elookupCtor S ind c = some (mdecl, idecl, cdecl) →
      EEval fl S f (emkApps (.construct ind c []) args) →
      args.length < mdecl.npars + cdecl.nargs → EEval fl S a a' →
      EEval fl S (.app f a) (.app (emkApps (.construct ind c []) args) a')
  | constructBlock : fl.with_constructor_as_block = true →
      elookupCtor S ind c = some (mdecl, idecl, cdecl) →
      args.length = mdecl.npars + cdecl.nargs → List.Forall₂ (EEval fl S) args args' →
      EEval fl S (.construct ind c args) (.construct ind c args')
  | appCong : EEval fl S f f' →
      (eisLambda f' || (if fl.with_guarded_fix then eisFixApp f' else eisFix f') || eisBox f' ||
        eisConstructApp f' || eisPrimApp f' || eisLazyApp f') = false →
      EEval fl S a a' → EEval fl S (.app f a) (.app f' a')
  | primInt : EEval fl S (.primInt i) (.primInt i)
  | primFloat : EEval fl S (.primFloat x) (.primFloat x)
  | primString : EEval fl S (.primString s) (.primString s)
  | primArray : List.Forall₂ (EEval fl S) vs vs' → EEval fl S d d' →
      EEval fl S (.primArray vs d) (.primArray vs' d')
  | force : EEval fl S t (.lazy v) → EEval fl S v v' → EEval fl S (.force t) v'
  | atom : eatom fl S t = true → EEval fl S t t

/-! ## The embedding -/

mutual
/-- `LBTerm` into `ETerm`. A free variable becomes a `tVar`; neither has an evaluation rule. -/
def emb : LBTerm → ETerm
  | .box => .box
  | .bvar n => .rel n
  | .fvar x => .var x.name.toString
  | .lambda na b => .lambda na (emb b)
  | .letIn na b b' => .letIn na (emb b) (emb b')
  | .app u v => .app (emb u) (emb v)
  | .const kn => .const kn
  | .construct i c args => .construct i c (embL args)
  | .case ip c brs => .case ip (emb c) (embB brs)
  | .proj p c => .proj p (emb c)
  | .fix defs i => .fix (embD defs) i
  | .prim ⟨.primInt, i⟩ => .primInt i
/-- `emb` on lists. -/
def embL : List LBTerm → List ETerm
  | [] => []
  | a :: as => emb a :: embL as
/-- `emb` on branches. -/
def embB : List (List BinderName × LBTerm) → List (List BinderName × ETerm)
  | [] => []
  | (ns, b) :: bs => (ns, emb b) :: embB bs
/-- `emb` on fixpoint bodies. -/
def embD : List (@FixDef LBTerm) → List (@FixDef ETerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, emb b, r⟩ :: embD ds
end

/-- `emb` on a fixpoint body. -/
def embDef (d : @FixDef LBTerm) : @FixDef ETerm := ⟨d.name, emb d.body, d.principalArgIdx⟩

/-- `emb` on a declaration. -/
def embDecl : GlobalDecl → EGlobalDecl
  | .constantDecl cb => .constantDecl ⟨cb.cst_body.map emb⟩
  | .inductiveDecl mib => .inductiveDecl mib

/-- `emb` on an environment. -/
def embEnv (lenv : GlobalDeclarations) : EEnv := lenv.map fun p => (p.1, embDecl p.2)

theorem emb_app (u v : LBTerm) : emb (.app u v) = .app (emb u) (emb v) := rfl
theorem emb_fix (defs : List (@FixDef LBTerm)) (i : Nat) : emb (.fix defs i) = .fix (embD defs) i := rfl

theorem embL_eq : ∀ as : List LBTerm, embL as = as.map emb
  | [] => rfl
  | a :: as => by rw [embL, embL_eq as, List.map_cons]

theorem embB_eq : ∀ bs : List (List BinderName × LBTerm),
    embB bs = bs.map fun b => (b.1, emb b.2)
  | [] => rfl
  | (ns, b) :: bs => by rw [embB, embB_eq bs, List.map_cons]

theorem embD_eq : ∀ ds : List (@FixDef LBTerm), embD ds = ds.map embDef
  | [] => rfl
  | ⟨nm, b, r⟩ :: ds => by rw [embD, embD_eq ds, List.map_cons]; rfl

theorem length_embD (ds : List (@FixDef LBTerm)) : (embD ds).length = ds.length := by
  rw [embD_eq, List.length_map]

/-! ## Commutation with the operations of evaluation -/

mutual
theorem emb_csubst (a : LBTerm) : ∀ (b : LBTerm) (k : Nat),
    emb (csubst a k b) = ecsubst (emb a) k (emb b)
  | .box, _ => rfl
  | .bvar n, k => by
    simp only [csubst, emb, ecsubst]
    split
    · rfl
    · split <;> rfl
  | .fvar _, _ => rfl
  | .lambda na b, k => by simp only [csubst, emb, ecsubst, emb_csubst a b (k + 1)]
  | .letIn na b b', k => by
    simp only [csubst, emb, ecsubst, emb_csubst a b k, emb_csubst a b' (k + 1)]
  | .app u v, k => by simp only [csubst, emb, ecsubst, emb_csubst a u k, emb_csubst a v k]
  | .const _, _ => rfl
  | .construct i c args, k => by simp only [csubst, emb, ecsubst, emb_csubstL a args k]
  | .case ip c brs, k => by
    simp only [csubst, emb, ecsubst, emb_csubst a c k, emb_csubstB a brs k]
  | .proj p c, k => by simp only [csubst, emb, ecsubst, emb_csubst a c k]
  | .fix defs i, k => by
    simp only [csubst, emb, ecsubst, length_embD, emb_csubstD a defs (k + defs.length)]
  | .prim ⟨.primInt, _⟩, _ => rfl
theorem emb_csubstL (a : LBTerm) : ∀ (as : List LBTerm) (k : Nat),
    embL (csubstL a k as) = ecsubstL (emb a) k (embL as)
  | [], _ => rfl
  | b :: as, k => by simp only [csubstL, embL, ecsubstL, emb_csubst a b k, emb_csubstL a as k]
theorem emb_csubstB (a : LBTerm) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    embB (csubstB a k bs) = ecsubstB (emb a) k (embB bs)
  | [], _ => rfl
  | (ns, b) :: bs, k => by
    simp only [csubstB, embB, ecsubstB, emb_csubst a b (k + ns.length), emb_csubstB a bs k]
theorem emb_csubstD (a : LBTerm) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    embD (csubstD a k ds) = ecsubstD (emb a) k (embD ds)
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, k => by
    simp only [csubstD, embD, ecsubstD, emb_csubst a b k, emb_csubstD a ds k]
end

theorem emb_mkApps : ∀ (as : List LBTerm) (f : LBTerm),
    emb (mkApps f as) = emkApps (emb f) (as.map emb)
  | [], _ => rfl
  | a :: as, f => by rw [mkApps, emb_mkApps as, List.map_cons, emkApps]; rfl

theorem emb_substl : ∀ (ts : List LBTerm) (b : LBTerm),
    emb (substl ts b) = esubstl (ts.map emb) (emb b)
  | [], _ => rfl
  | t :: ts, b => by
    simp only [substl, esubstl, List.foldl_cons, List.map_cons] at *
    rw [← emb_csubst]
    exact emb_substl ts (csubst t 0 b)

theorem fixSubst_emb (defs : List (@FixDef LBTerm)) :
    efixSubst (embD defs) = (fixSubst defs).map emb := by
  simp only [efixSubst, fixSubst, length_embD, List.map_map]
  rfl

theorem cunfoldFix_emb (defs : List (@FixDef LBTerm)) (i : Nat) :
    ecunfoldFix (embD defs) i = (cunfoldFix defs i).map fun p => (p.1, emb p.2) := by
  simp only [ecunfoldFix, cunfoldFix, fixSubst_emb]
  rw [embD_eq, List.getElem?_map]
  cases defs[i]? with
  | none => rfl
  | some d => simp only [Option.map_some, embDef, emb_substl]

theorem cunfoldFix_emb_inv {defs : List (@FixDef LBTerm)} {i n : Nat} {fn : ETerm}
    (h : ecunfoldFix (embD defs) i = some (n, fn)) :
    ∃ fn0, cunfoldFix defs i = some (n, fn0) ∧ fn = emb fn0 := by
  rw [cunfoldFix_emb] at h
  cases hc : cunfoldFix defs i with
  | none => rw [hc] at h; cases h
  | some p =>
    rw [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨p.2, by rw [← h.1], h.2.symm⟩

theorem find?_embEnv (lenv : GlobalDeclarations) (kn : Kername) :
    (embEnv lenv).find? (·.1 == kn) = (lenv.find? (·.1 == kn)).map fun p => (p.1, embDecl p.2) := by
  simp only [embEnv, List.find?_map]
  rfl

theorem lookupConst_emb (lenv : GlobalDeclarations) (kn : Kername) :
    elookupConst (embEnv lenv) kn = (lookupConst lenv kn).map fun cb => ⟨cb.cst_body.map emb⟩ := by
  simp only [elookupConst, lookupConst, find?_embEnv]
  cases lenv.find? (·.1 == kn) with
  | none => rfl
  | some p =>
    obtain ⟨_, d⟩ := p
    cases d <;> rfl

theorem lookupInd_emb (lenv : GlobalDeclarations) (ind : InductiveId) :
    elookupInd (embEnv lenv) ind = lookupInd lenv ind := by
  simp only [elookupInd, lookupInd, find?_embEnv]
  cases lenv.find? (·.1 == ind.mutualBlockName) with
  | none => rfl
  | some p =>
    obtain ⟨_, d⟩ := p
    cases d <;> rfl

theorem lookupCtor_emb (lenv : GlobalDeclarations) (ind : InductiveId) (c : Nat) :
    elookupCtor (embEnv lenv) ind c = lookupCtor lenv ind c := by
  simp only [elookupCtor, lookupCtor, lookupInd_emb]

theorem ctorIsPropParsDecl_emb (lenv : GlobalDeclarations) (ind : InductiveId) (c : Nat) :
    ectorIsPropParsDecl (embEnv lenv) ind c = ctorIsPropParsDecl lenv ind c := by
  simp only [ectorIsPropParsDecl, ctorIsPropParsDecl, lookupCtor_emb]

theorem indIsPropAndPars_emb (lenv : GlobalDeclarations) (ind : InductiveId) :
    eindIsPropAndPars (embEnv lenv) ind = indIsPropAndPars lenv ind := by
  simp only [eindIsPropAndPars, indIsPropAndPars, lookupInd_emb]

theorem iotaRed_emb (pars : Nat) (args : List LBTerm) (br : List BinderName × LBTerm) :
    emb (iotaRed pars args br) = eiotaRed pars (args.map emb) (br.1, emb br.2) := by
  simp only [iotaRed, eiotaRed, emb_substl, List.map_reverse, List.map_drop]

theorem headOf_emb : ∀ t : LBTerm, eheadOf (emb t) = emb (headOf t)
  | .app f _ => by simp only [emb, eheadOf, headOf, headOf_emb f]
  | .box | .bvar _ | .fvar _ | .lambda .. | .letIn .. | .const _ | .construct .. | .case ..
  | .proj .. | .fix .. => rfl
  | .prim ⟨.primInt, _⟩ => rfl

theorem isLambda_emb (t : LBTerm) : eisLambda (emb t) = isLambdaT t := by
  cases t with
  | prim p => obtain ⟨⟨⟩, _⟩ := p; rfl
  | _ => rfl

theorem isBox_emb (t : LBTerm) : eisBox (emb t) = isBoxT t := by
  cases t with
  | prim p => obtain ⟨⟨⟩, _⟩ := p; rfl
  | _ => rfl

theorem isFix_emb (t : LBTerm) : eisFix (emb t) = isFixT t := by
  cases t with
  | prim p => obtain ⟨⟨⟩, _⟩ := p; rfl
  | _ => rfl

theorem isFixApp_emb (t : LBTerm) : eisFixApp (emb t) = isFixApp t := by
  simp only [eisFixApp, isFixApp, headOf_emb, isFix_emb]

theorem isConstructApp_emb (t : LBTerm) : eisConstructApp (emb t) = isConstructApp t := by
  simp only [eisConstructApp, isConstructApp, headOf_emb]
  cases headOf t with
  | prim p => obtain ⟨⟨⟩, _⟩ := p; rfl
  | _ => rfl

theorem isPrimApp_emb (t : LBTerm) : eisPrimApp (emb t) = isPrimApp t := by
  simp only [eisPrimApp, isPrimApp, headOf_emb]
  cases headOf t with
  | prim p => obtain ⟨⟨⟩, _⟩ := p; rfl
  | _ => rfl

theorem isLazyApp_emb (t : LBTerm) : eisLazyApp (emb t) = false := by
  simp only [eisLazyApp, headOf_emb]
  cases headOf t with
  | prim p => obtain ⟨⟨⟩, _⟩ := p; rfl
  | _ => rfl

theorem atom_emb (fl : WcbvFlags) (lenv : GlobalDeclarations) (t : LBTerm) :
    eatom fl (embEnv lenv) (emb t) = lbAtom fl lenv t := by
  cases t with
  | prim p => obtain ⟨⟨⟩, _⟩ := p; rfl
  | construct i c args =>
    cases args with
    | nil => simp only [emb, embL, eatom, lbAtom, lookupCtor_emb]
    | cons _ _ => rfl
  | _ => rfl

/-! ## Inversion of the embedding -/

theorem emb_eq_box {t : LBTerm} (h : emb t = .box) : t = .box := by
  cases t with
  | box => rfl
  | prim p => obtain ⟨⟨⟩, _⟩ := p; cases h
  | _ => cases h

theorem emb_eq_app {t : LBTerm} {u v : ETerm} (h : emb t = .app u v) :
    ∃ u0 v0, t = .app u0 v0 ∧ u = emb u0 ∧ v = emb v0 := by
  cases t with
  | app u0 v0 => cases h; exact ⟨u0, v0, rfl, rfl, rfl⟩
  | prim p => obtain ⟨⟨⟩, _⟩ := p; cases h
  | _ => cases h

theorem emb_eq_lambda {t : LBTerm} {na : BinderName} {b : ETerm} (h : emb t = .lambda na b) :
    ∃ b0, t = .lambda na b0 ∧ b = emb b0 := by
  cases t with
  | lambda na0 b0 => cases h; exact ⟨b0, rfl, rfl⟩
  | prim p => obtain ⟨⟨⟩, _⟩ := p; cases h
  | _ => cases h

theorem emb_eq_letIn {t : LBTerm} {na : BinderName} {b b' : ETerm} (h : emb t = .letIn na b b') :
    ∃ c0 c1, t = .letIn na c0 c1 ∧ b = emb c0 ∧ b' = emb c1 := by
  cases t with
  | letIn _ c0 c1 => cases h; exact ⟨c0, c1, rfl, rfl, rfl⟩
  | prim p => obtain ⟨⟨⟩, _⟩ := p; cases h
  | _ => cases h

theorem emb_eq_const {t : LBTerm} {c : Kername} (h : emb t = .const c) : t = .const c := by
  cases t with
  | const _ => cases h; rfl
  | prim p => obtain ⟨⟨⟩, _⟩ := p; cases h
  | _ => cases h

theorem emb_eq_construct {t : LBTerm} {ind : InductiveId} {c : Nat} {args : List ETerm}
    (h : emb t = .construct ind c args) :
    ∃ args0, t = .construct ind c args0 ∧ args = args0.map emb := by
  cases t with
  | construct _ _ args0 => cases h; exact ⟨args0, rfl, embL_eq args0⟩
  | prim p => obtain ⟨⟨⟩, _⟩ := p; cases h
  | _ => cases h

theorem emb_eq_case {t : LBTerm} {ip : InductiveId × Nat} {c : ETerm}
    {brs : List (List BinderName × ETerm)} (h : emb t = .case ip c brs) :
    ∃ c0 brs0, t = .case ip c0 brs0 ∧ c = emb c0 ∧ brs = brs0.map fun b => (b.1, emb b.2) := by
  cases t with
  | case _ c0 brs0 => cases h; exact ⟨c0, brs0, rfl, rfl, embB_eq brs0⟩
  | prim p => obtain ⟨⟨⟩, _⟩ := p; cases h
  | _ => cases h

theorem emb_eq_proj {t : LBTerm} {p : ProjectionInfo} {c : ETerm} (h : emb t = .proj p c) :
    ∃ c0, t = .proj p c0 ∧ c = emb c0 := by
  cases t with
  | proj _ c0 => cases h; exact ⟨c0, rfl, rfl⟩
  | prim p => obtain ⟨⟨⟩, _⟩ := p; cases h
  | _ => cases h

theorem emb_eq_fix {t : LBTerm} {defs : List (@FixDef ETerm)} {i : Nat} (h : emb t = .fix defs i) :
    ∃ defs0, t = .fix defs0 i ∧ defs = embD defs0 := by
  cases t with
  | fix defs0 _ => cases h; exact ⟨defs0, rfl, rfl⟩
  | prim p => obtain ⟨⟨⟩, _⟩ := p; cases h
  | _ => cases h

theorem emb_eq_primInt {t : LBTerm} {i : BitVec 63} (h : emb t = .primInt i) :
    t = .prim ⟨.primInt, i⟩ := by
  cases t with
  | prim p => obtain ⟨⟨⟩, _⟩ := p; cases h; rfl
  | _ => cases h

theorem emb_ne_cofix {t : LBTerm} {defs : List (@FixDef ETerm)} {i : Nat} :
    emb t ≠ .cofix defs i := by
  cases t with
  | prim p => obtain ⟨⟨⟩, _⟩ := p; nofun
  | _ => nofun

theorem emb_ne_lazy {t : LBTerm} {v : ETerm} : emb t ≠ .lazy v := by
  cases t with
  | prim p => obtain ⟨⟨⟩, _⟩ := p; nofun
  | _ => nofun

theorem emb_ne_force {t : LBTerm} {v : ETerm} : emb t ≠ .force v := by
  cases t with
  | prim p => obtain ⟨⟨⟩, _⟩ := p; nofun
  | _ => nofun

theorem emb_ne_primFloat {t : LBTerm} {x : UInt64} : emb t ≠ .primFloat x := by
  cases t with
  | prim p => obtain ⟨⟨⟩, _⟩ := p; nofun
  | _ => nofun

theorem emb_ne_primString {t : LBTerm} {s : String} : emb t ≠ .primString s := by
  cases t with
  | prim p => obtain ⟨⟨⟩, _⟩ := p; nofun
  | _ => nofun

theorem emb_ne_primArray {t : LBTerm} {vs : List ETerm} {d : ETerm} : emb t ≠ .primArray vs d := by
  cases t with
  | prim p => obtain ⟨⟨⟩, _⟩ := p; nofun
  | _ => nofun

/-- An embedded spine is the embedding of a spine. -/
theorem emb_eq_mkApps : ∀ (args : List ETerm) (h : ETerm) (t : LBTerm), emkApps h args = emb t →
    ∃ h0 args0, t = mkApps h0 args0 ∧ h = emb h0 ∧ args = args0.map emb
  | [], h, t, e => ⟨t, [], rfl, e, rfl⟩
  | a :: as, h, t, e => by
    obtain ⟨h1, args1, rfl, e1, rfl⟩ := emb_eq_mkApps as (.app h a) t e
    obtain ⟨h0, a0, rfl, rfl, rfl⟩ := emb_eq_app e1.symm
    exact ⟨h0, a0 :: args1, rfl, rfl, rfl⟩

theorem emb_eq_mkApps_construct {t : LBTerm} {ind : InductiveId} {c : Nat} {args : List ETerm}
    (e : emkApps (.construct ind c []) args = emb t) :
    ∃ args0, t = mkApps (.construct ind c []) args0 ∧ args = args0.map emb := by
  obtain ⟨h0, args0, rfl, e1, rfl⟩ := emb_eq_mkApps args _ t e
  obtain ⟨as, rfl, has⟩ := emb_eq_construct e1.symm
  cases as with
  | nil => exact ⟨args0, rfl, rfl⟩
  | cons _ _ => cases has

theorem emb_eq_mkApps_fix {t : LBTerm} {defs : List (@FixDef ETerm)} {i : Nat}
    {args : List ETerm} (e : emkApps (.fix defs i) args = emb t) :
    ∃ defs0 args0, t = mkApps (.fix defs0 i) args0 ∧ defs = embD defs0 ∧ args = args0.map emb := by
  obtain ⟨h0, args0, rfl, e1, rfl⟩ := emb_eq_mkApps args _ t e
  obtain ⟨defs0, rfl, rfl⟩ := emb_eq_fix e1.symm
  exact ⟨defs0, args0, rfl, rfl, rfl⟩

theorem emb_ne_mkApps_cofix {t : LBTerm} {defs : List (@FixDef ETerm)} {i : Nat}
    {args : List ETerm} : emkApps (.cofix defs i) args ≠ emb t := by
  intro e
  obtain ⟨h0, _, _, e1, _⟩ := emb_eq_mkApps args _ t e
  exact emb_ne_cofix e1.symm

/-! ## Agreement -/

/-- Every `LBEval` derivation is an `EEval` derivation of the embedded terms. -/
theorem eeval_of_lbeval {fl : WcbvFlags} {lenv : GlobalDeclarations} {t v : LBTerm}
    (h : LBEval fl lenv t v) : EEval fl (embEnv lenv) (emb t) (emb v) := by
  induction h using LBEval.ind with
  | box _ _ ih1 ih2 => exact .box ih1 ih2
  | beta _ _ _ ih1 ih2 ih3 => exact .beta ih1 ih2 (by rw [← emb_csubst]; exact ih3)
  | zeta _ _ ih1 ih2 => exact .zeta ih1 (by rw [← emb_csubst]; exact ih2)
  | @iota discr ind c args pars cdecl brs br res h₁ _ h₃ h₄ h₅ h₆ _ ih1 ih2 =>
    rw [emb_mkApps] at ih1
    rw [iotaRed_emb] at ih2
    refine .iota h₁ ih1 (by rw [ctorIsPropParsDecl_emb]; exact h₃) ?_ (by simp [h₅])
      (by simpa using h₆) ih2
    rw [embB_eq, List.getElem?_map, h₄]; rfl
  | @iotaBlock discr ind c args pars cdecl brs br res h₁ _ h₃ h₄ h₅ h₆ _ ih1 ih2 =>
    rw [emb, embL_eq] at ih1
    rw [iotaRed_emb] at ih2
    refine .iotaBlock h₁ ih1 (by rw [ctorIsPropParsDecl_emb]; exact h₃) ?_ (by simp [h₅])
      (by simpa using h₆) ih2
    rw [embB_eq, List.getElem?_map, h₄]; rfl
  | @iotaSing discr ind pars brs n f res h₁ _ h₃ h₄ _ ih1 ih2 =>
    subst h₄
    rw [emb_substl, List.map_replicate] at ih2
    exact .iotaSing h₁ ih1 (by rw [indIsPropAndPars_emb]; exact h₃) rfl ih2
  | @fix f mfix idx argsv a av fn res h₁ _ _ h₄ _ ih1 ih2 ih3 =>
    rw [emb_mkApps, emb] at ih1
    rw [emb, emb_mkApps] at ih3
    refine .fix h₁ ih1 ih2 ?_ ih3
    rw [cunfoldFix_emb, h₄, List.length_map]; rfl
  | @fixValue f mfix idx argsv a av narg fn h₁ _ _ h₄ h₅ ih1 ih2 =>
    rw [emb_mkApps, emb_fix] at ih1
    rw [emb_app, emb_app, emb_mkApps, emb_fix]
    refine .fixValue h₁ ih1 ih2 (fn := emb fn) ?_ (by rw [List.length_map]; exact h₅)
    rw [cunfoldFix_emb, h₄]; rfl
  | @fix' f mfix idx narg fn a av res h₁ _ h₃ _ _ ih1 ih2 ih3 =>
    rw [emb] at ih1
    refine .fix' h₁ ih1 (fn := emb fn) (narg := narg) ?_ ih2 ih3
    rw [cunfoldFix_emb, h₃]; rfl
  | @delta c decl body res h₁ h₂ _ ih =>
    refine .delta (decl := ⟨decl.cst_body.map emb⟩) ?_ (by rw [h₂]; rfl) ih
    rw [lookupConst_emb, h₁]; rfl
  | @proj discr args cdecl a res p h₁ _ h₃ h₄ h₅ _ ih1 ih2 =>
    rw [emb_mkApps] at ih1
    refine .proj h₁ ih1 (by rw [ctorIsPropParsDecl_emb]; exact h₃) (by simp [h₄]) ?_ ih2
    rw [List.getElem?_map, h₅]; rfl
  | @projBlock discr args cdecl a res p h₁ _ h₃ h₄ h₅ _ ih1 ih2 =>
    rw [emb, embL_eq] at ih1
    refine .projBlock h₁ ih1 (by rw [ctorIsPropParsDecl_emb]; exact h₃) (by simp [h₄]) ?_ ih2
    rw [List.getElem?_map, h₅]; rfl
  | projProp h₁ _ h₃ ih => exact .projProp h₁ ih (by rw [indIsPropAndPars_emb]; exact h₃)
  | construct h₁ h₂ _ h₄ _ ih1 ih2 =>
    rw [emb_mkApps] at ih1
    rw [emb_app, emb_app, emb_mkApps]
    exact .construct h₁ (by rw [lookupCtor_emb]; exact h₂) ih1 (by simp [h₄]) ih2
  | @constructBlock ind c mdecl idecl cdecl args args' h₁ h₂ h₃ h₄ ih =>
    rw [emb, emb, embL_eq, embL_eq]
    refine .constructBlock h₁ (by rw [lookupCtor_emb]; exact h₂) (by simp [h₃]) ?_
    clear h₃ h₄
    induction ih with
    | nil => exact .nil
    | cons hx _ ih' => obtain ⟨_, hx⟩ := hx; exact .cons hx ih'
  | appCong _ h₂ _ ih1 ih2 =>
    refine .appCong ih1 ?_ ih2
    simp only [isLambda_emb, isFixApp_emb, isFix_emb, isBox_emb, isConstructApp_emb,
      isPrimApp_emb, isLazyApp_emb, Bool.or_false]
    exact h₂
  | @prim p =>
    obtain ⟨⟨⟩, i⟩ := p
    exact .primInt
  | atom h => exact .atom (by rw [atom_emb]; exact h)

/-- The motive of the converse: an `EEval` derivation from an embedded term ends in an embedded
term, and is an `LBEval` derivation. -/
def Back (fl : WcbvFlags) (lenv : GlobalDeclarations) (s w : ETerm) : Prop :=
  ∀ t, emb t = s → ∃ v, w = emb v ∧ LBEval fl lenv t v

/-- `Back` on lists, for the nested premises. -/
def BackL (fl : WcbvFlags) (lenv : GlobalDeclarations) (ss ws : List ETerm) : Prop :=
  ∀ ts, ts.map emb = ss → ∃ vs, ws = vs.map emb ∧ List.Forall₂ (LBEval fl lenv) ts vs

theorem lbeval_of_eeval {fl : WcbvFlags} {lenv : GlobalDeclarations} {s w : ETerm}
    (h : EEval fl (embEnv lenv) s w) : Back fl lenv s w := by
  refine EEval.rec (motive_1 := fun s w _ => Back fl lenv s w)
    (motive_2 := fun ss ws _ => BackL fl lenv ss ws) ?box ?beta ?zeta ?iota ?iotaBlock ?iotaSing
    ?fix ?fixValue ?fix' ?cofixCase ?cofixProj ?delta ?proj ?projBlock ?projProp ?construct
    ?constructBlock ?appCong ?primInt ?primFloat ?primString ?primArray ?force ?atom ?nil ?cons h
  case box =>
    intro a t t' _ _ ih1 ih2 t0 e
    obtain ⟨a0, t1, rfl, rfl, rfl⟩ := emb_eq_app e
    obtain ⟨v1, e1, h1⟩ := ih1 a0 rfl
    obtain ⟨v2, -, h2⟩ := ih2 t1 rfl
    rw [emb_eq_box e1.symm] at h1
    exact ⟨.box, rfl, .box h1 h2⟩
  case beta =>
    intro f na b a a' res _ _ _ ih1 ih2 ih3 t0 e
    obtain ⟨f0, a0, rfl, rfl, rfl⟩ := emb_eq_app e
    obtain ⟨v1, e1, h1⟩ := ih1 f0 rfl
    obtain ⟨b0, rfl, rfl⟩ := emb_eq_lambda e1.symm
    obtain ⟨v2, rfl, h2⟩ := ih2 a0 rfl
    obtain ⟨v3, rfl, h3⟩ := ih3 (csubst v2 0 b0) (emb_csubst _ _ _)
    exact ⟨v3, rfl, .beta h1 h2 h3⟩
  case zeta =>
    intro b0 b0' b1 res na _ _ ih1 ih2 t0 e
    obtain ⟨c0, c1, rfl, rfl, rfl⟩ := emb_eq_letIn e
    obtain ⟨v1, rfl, h1⟩ := ih1 c0 rfl
    obtain ⟨v2, rfl, h2⟩ := ih2 (csubst v1 0 c1) (emb_csubst _ _ _)
    exact ⟨v2, rfl, .zeta h1 h2⟩
  case iota =>
    intro discr ind c args pars cdecl brs br res h₁ _ h₃ h₄ h₅ h₆ _ ih1 ih2 t0 e
    obtain ⟨d0, brs0, rfl, rfl, rfl⟩ := emb_eq_case e
    obtain ⟨v1, e1, h1⟩ := ih1 d0 rfl
    obtain ⟨args0, rfl, rfl⟩ := emb_eq_mkApps_construct e1
    rw [List.getElem?_map] at h₄
    cases hb : brs0[c]? with
    | none => rw [hb] at h₄; cases h₄
    | some br0 =>
      rw [hb, Option.map_some, Option.some.injEq] at h₄
      subst h₄
      obtain ⟨v2, rfl, h2⟩ := ih2 (iotaRed pars args0 br0) (iotaRed_emb _ _ _)
      rw [ctorIsPropParsDecl_emb] at h₃
      exact ⟨v2, rfl, .iota h₁ h1 h₃ hb (by simpa using h₅) (by simpa using h₆) h2⟩
  case iotaBlock =>
    intro discr ind c args pars cdecl brs br res h₁ _ h₃ h₄ h₅ h₆ _ ih1 ih2 t0 e
    obtain ⟨d0, brs0, rfl, rfl, rfl⟩ := emb_eq_case e
    obtain ⟨v1, e1, h1⟩ := ih1 d0 rfl
    obtain ⟨args0, rfl, rfl⟩ := emb_eq_construct e1.symm
    rw [List.getElem?_map] at h₄
    cases hb : brs0[c]? with
    | none => rw [hb] at h₄; cases h₄
    | some br0 =>
      rw [hb, Option.map_some, Option.some.injEq] at h₄
      subst h₄
      obtain ⟨v2, rfl, h2⟩ := ih2 (iotaRed pars args0 br0) (iotaRed_emb _ _ _)
      rw [ctorIsPropParsDecl_emb] at h₃
      exact ⟨v2, rfl, .iotaBlock h₁ h1 h₃ hb (by simpa using h₅) (by simpa using h₆) h2⟩
  case iotaSing =>
    intro discr ind pars brs n f res h₁ _ h₃ h₄ _ ih1 ih2 t0 e
    obtain ⟨d0, brs0, rfl, rfl, hbrs⟩ := emb_eq_case e
    subst h₄
    match brs0, hbrs with
    | [(n0, f0)], hbrs =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hbrs
      obtain ⟨rfl, rfl⟩ := hbrs
      obtain ⟨v1, e1, h1⟩ := ih1 d0 rfl
      rw [emb_eq_box e1.symm] at h1
      obtain ⟨v2, rfl, h2⟩ := ih2 (substl (List.replicate n.length .box) f0)
        (by rw [emb_substl, List.map_replicate]; rfl)
      rw [indIsPropAndPars_emb] at h₃
      exact ⟨v2, rfl, .iotaSing h₁ h1 h₃ rfl h2⟩
  case fix =>
    intro f mfix idx argsv a av fn res h₁ _ _ h₄ _ ih1 ih2 ih3 t0 e
    obtain ⟨f0, a0, rfl, rfl, rfl⟩ := emb_eq_app e
    obtain ⟨v1, e1, h1⟩ := ih1 f0 rfl
    obtain ⟨mfix0, argsv0, rfl, rfl, rfl⟩ := emb_eq_mkApps_fix e1
    obtain ⟨v2, rfl, h2⟩ := ih2 a0 rfl
    rw [List.length_map] at h₄
    obtain ⟨fn0, h₄', rfl⟩ := cunfoldFix_emb_inv h₄
    obtain ⟨v3, rfl, h3⟩ := ih3 (.app (mkApps fn0 argsv0) v2) (by rw [emb, emb_mkApps])
    exact ⟨v3, rfl, .fix h₁ h1 h2 h₄' h3⟩
  case fixValue =>
    intro f mfix idx argsv a av narg fn h₁ _ _ h₄ h₅ ih1 ih2 t0 e
    obtain ⟨f0, a0, rfl, rfl, rfl⟩ := emb_eq_app e
    obtain ⟨v1, e1, h1⟩ := ih1 f0 rfl
    obtain ⟨mfix0, argsv0, rfl, rfl, rfl⟩ := emb_eq_mkApps_fix e1
    obtain ⟨v2, rfl, h2⟩ := ih2 a0 rfl
    obtain ⟨fn0, h₄', rfl⟩ := cunfoldFix_emb_inv h₄
    refine ⟨.app (mkApps (.fix mfix0 idx) argsv0) v2, by rw [emb, emb_mkApps, emb], ?_⟩
    exact .fixValue h₁ h1 h2 h₄' (by simpa using h₅)
  case fix' =>
    intro f mfix idx a av fn res narg h₁ _ h₃ _ _ ih1 ih2 ih3 t0 e
    obtain ⟨f0, a0, rfl, rfl, rfl⟩ := emb_eq_app e
    obtain ⟨v1, e1, h1⟩ := ih1 f0 rfl
    obtain ⟨mfix0, rfl, rfl⟩ := emb_eq_fix e1.symm
    obtain ⟨fn0, h₃', rfl⟩ := cunfoldFix_emb_inv h₃
    obtain ⟨v2, rfl, h2⟩ := ih2 a0 rfl
    obtain ⟨v3, rfl, h3⟩ := ih3 (.app fn0 v2) rfl
    exact ⟨v3, rfl, .fix' h₁ h1 h₃' h2 h3⟩
  case cofixCase =>
    intro ip mfix idx args discr narg fn brs res _ _ _ ih1 _ t0 e
    obtain ⟨d0, _, rfl, rfl, _⟩ := emb_eq_case e
    obtain ⟨v1, e1, _⟩ := ih1 d0 rfl
    exact absurd e1 emb_ne_mkApps_cofix
  case cofixProj =>
    intro p mfix idx args discr narg fn res _ _ _ ih1 _ t0 e
    obtain ⟨d0, rfl, rfl⟩ := emb_eq_proj e
    obtain ⟨v1, e1, _⟩ := ih1 d0 rfl
    exact absurd e1 emb_ne_mkApps_cofix
  case delta =>
    intro c decl body res h₁ h₂ _ ih t0 e
    rw [emb_eq_const e]
    rw [lookupConst_emb] at h₁
    cases hc : lookupConst lenv c with
    | none => rw [hc] at h₁; cases h₁
    | some cb =>
      rw [hc, Option.map_some, Option.some.injEq] at h₁
      subst h₁
      cases hb : cb.cst_body with
      | none => rw [hb] at h₂; cases h₂
      | some b0 =>
        rw [hb, Option.map_some, Option.some.injEq] at h₂
        subst h₂
        obtain ⟨v, rfl, hv⟩ := ih b0 rfl
        exact ⟨v, rfl, .delta hc hb hv⟩
  case proj =>
    intro discr args cdecl a res p h₁ _ h₃ h₄ h₅ _ ih1 ih2 t0 e
    obtain ⟨d0, rfl, rfl⟩ := emb_eq_proj e
    obtain ⟨v1, e1, h1⟩ := ih1 d0 rfl
    obtain ⟨args0, rfl, rfl⟩ := emb_eq_mkApps_construct e1
    rw [List.getElem?_map] at h₅
    cases ha : args0[p.paramCount + p.fieldIdx]? with
    | none => rw [ha] at h₅; cases h₅
    | some a0 =>
      rw [ha, Option.map_some, Option.some.injEq] at h₅
      subst h₅
      obtain ⟨v2, rfl, h2⟩ := ih2 a0 rfl
      rw [ctorIsPropParsDecl_emb] at h₃
      exact ⟨v2, rfl, .proj h₁ h1 h₃ (by simpa using h₄) ha h2⟩
  case projBlock =>
    intro discr args cdecl a res p h₁ _ h₃ h₄ h₅ _ ih1 ih2 t0 e
    obtain ⟨d0, rfl, rfl⟩ := emb_eq_proj e
    obtain ⟨v1, e1, h1⟩ := ih1 d0 rfl
    obtain ⟨args0, rfl, rfl⟩ := emb_eq_construct e1.symm
    rw [List.getElem?_map] at h₅
    cases ha : args0[p.paramCount + p.fieldIdx]? with
    | none => rw [ha] at h₅; cases h₅
    | some a0 =>
      rw [ha, Option.map_some, Option.some.injEq] at h₅
      subst h₅
      obtain ⟨v2, rfl, h2⟩ := ih2 a0 rfl
      rw [ctorIsPropParsDecl_emb] at h₃
      exact ⟨v2, rfl, .projBlock h₁ h1 h₃ (by simpa using h₄) ha h2⟩
  case projProp =>
    intro p discr h₁ _ h₃ ih t0 e
    obtain ⟨d0, rfl, rfl⟩ := emb_eq_proj e
    obtain ⟨v1, e1, h1⟩ := ih d0 rfl
    rw [emb_eq_box e1.symm] at h1
    rw [indIsPropAndPars_emb] at h₃
    exact ⟨.box, rfl, .projProp h₁ h1 h₃⟩
  case construct =>
    intro ind c mdecl idecl cdecl f args a a' h₁ h₂ _ h₄ _ ih1 ih2 t0 e
    obtain ⟨f0, a0, rfl, rfl, rfl⟩ := emb_eq_app e
    obtain ⟨v1, e1, h1⟩ := ih1 f0 rfl
    obtain ⟨args0, rfl, rfl⟩ := emb_eq_mkApps_construct e1
    obtain ⟨v2, rfl, h2⟩ := ih2 a0 rfl
    rw [lookupCtor_emb] at h₂
    refine ⟨.app (mkApps (.construct ind c []) args0) v2, by rw [emb, emb_mkApps]; rfl, ?_⟩
    exact .construct h₁ h₂ h1 (by simpa using h₄) h2
  case constructBlock =>
    intro ind c mdecl idecl cdecl args args' h₁ h₂ h₃ _ ih t0 e
    obtain ⟨args0, rfl, rfl⟩ := emb_eq_construct e
    obtain ⟨vs, rfl, hvs⟩ := ih args0 rfl
    rw [lookupCtor_emb] at h₂
    exact ⟨.construct ind c vs, by rw [emb, embL_eq], .constructBlock h₁ h₂ (by simpa using h₃) hvs⟩
  case appCong =>
    intro f f' a a' _ h₂ _ ih1 ih2 t0 e
    obtain ⟨f0, a0, rfl, rfl, rfl⟩ := emb_eq_app e
    obtain ⟨v1, rfl, h1⟩ := ih1 f0 rfl
    obtain ⟨v2, rfl, h2⟩ := ih2 a0 rfl
    refine ⟨.app v1 v2, rfl, .appCong h1 ?_ h2⟩
    simp only [isLambda_emb, isFixApp_emb, isFix_emb, isBox_emb, isConstructApp_emb,
      isPrimApp_emb, isLazyApp_emb, Bool.or_false] at h₂
    exact h₂
  case primInt =>
    intro i t0 e
    rw [emb_eq_primInt e]
    exact ⟨.prim ⟨.primInt, i⟩, rfl, .prim⟩
  case primFloat => intro x t0 e; exact absurd e emb_ne_primFloat
  case primString => intro s t0 e; exact absurd e emb_ne_primString
  case primArray => intro vs vs' d d' _ _ _ _ t0 e; exact absurd e emb_ne_primArray
  case force => intro t v v' _ _ _ _ t0 e; exact absurd e emb_ne_force
  case atom =>
    intro t ha t0 e
    subst e
    rw [atom_emb] at ha
    exact ⟨t0, rfl, .atom ha⟩
  case nil =>
    intro ts e
    cases ts with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons _ _ => cases e
  case cons =>
    intro a a' as as' _ _ ih ihs ts e
    cases ts with
    | nil => cases e
    | cons t0 ts0 =>
      rw [List.map_cons, List.cons.injEq] at e
      obtain ⟨v, rfl, hv⟩ := ih t0 e.1
      obtain ⟨vs, rfl, hvs⟩ := ihs ts0 e.2
      exact ⟨v :: vs, rfl, .cons hv hvs⟩

/-- On the image of `LBTerm`, the full transcription of `EWcbvEval.eval` and `LBEval` agree:
the rules `LBEval` omits never apply. -/
theorem eeval_emb_iff {fl : WcbvFlags} {lenv : GlobalDeclarations} {t : LBTerm} {w : ETerm} :
    EEval fl (embEnv lenv) (emb t) w ↔ ∃ v, w = emb v ∧ LBEval fl lenv t v :=
  ⟨fun h => lbeval_of_eeval h t rfl, fun ⟨_, e, h⟩ => e ▸ eeval_of_lbeval h⟩

end EraseProof.Boundary
