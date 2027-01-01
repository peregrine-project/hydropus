import NaturalModel.EraseSim4.Compose4D

open Metalean.OldSet

/-!
# The composed theorem at the total realizability overlay

`ErasesSim4HypT`: the fields of `ErasesSim4HypD` without `rz`, `etaRz` (which hold at
`TEnv.total`) and `quot` (which follows from `ProgEnv` and `SubEnv`). `ErasesSim4HypT.toD` and
`erase_sim_general4T` (`erase_sim_general4D` at `TEnv.total sig` from `ErasesSim4HypT`).
-/

namespace NaturalModel.EraseSim4

open Erasure (casesInfo? findConst ctorAlts altFields minorArity indexFields)
open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3
  NaturalModel.SetModel.Real NaturalModel.Asm
open Metalean (Defeq TypeEq IsType)

variable {ζ : Metalean.Sigs}

section HypT
variable (fl : WcbvFlags) (lenv : GlobalDeclarations) (T : TEnv) (E : Metalean.Env ζ) (B : Binds ζ)
  (lps : List Name) (σ : EvalEnv) (Kty : Name → List Level → TyC)
  (RecOK : Name → List TyC → InductiveId → List TyC → TyC → Prop)
  (ProjOK : Name → Nat → List TyC → TyC → Prop) (CtorOK : Name → List TyC → List TyC → Prop)
  (CasesOK : Name → List TyC → TyC → List (List TyC) → Prop) (RedOK : Name → Expr → TyC → Prop)
  (LetOK : Expr → LBTerm → Prop) (EtaOK : Name → Prop) (CstOK : Name → Prop)
  (Ep₀ : ErParams ζ)
  (Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm)

/-- The hypotheses of `erases_orelTD` at the total realizability overlay, without the fields
that follow from it or from the pipeline facts (`rz`, `etaRz`, `quot`; `ErasesSim4HypT.toD`). -/
structure ErasesSim4HypT : Prop where
  /-- **`letTerm`**: the left instances of a bound value admitted by `LetOK` terminate at every
  `SDT`-related substitution (this is not implied by the relation under a λ). -/
  letTerm : ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {Γs : List TyC} {v : Expr} {v' : LBTerm} {D : TyC}, LetOK v v' →
    ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs v v' D →
    ∀ (Δ' : MLCtx ζ lps.length n), LetCtx Δ' → Δ'.length = Δ.length → closedn Δ'.length v' = true →
    ∀ k σl σr, SDT fl lenv T (recEnc Ep₀ Fr) Δ' Γs k σl σr → ∃ va, LBEval fl lenv (substl σl v') va
  /-- The constructor encoding commutes with lifting (the encoding
  `mkApps (construct …) (□… ++ ws)` has this property; `epLift_recEnc` derives `EpLift` of
  `recEnc Ep₀ Fr` from it). -/
  ctorLift : ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s c k : Nat)
    (ws : List LBTerm), lbLift 1 k (Ep₀.ctor η s c ws) = Ep₀.ctor η s c (ws.map (lbLift 1 k))
  /-- The typed environment relation at the constants that `CstOK` admits (`GoodK2` in the
  typed relation). The `const` rule of the typed derivation carries `CstOK`, so `CstOK` can be
  the set of constants that the emitted environment declares with a body. -/
  cst : ∀ (c : Name) (us : List Level) {kind : Metalean.ConstKind} {nl : Nat}
    (η : Metalean.Head ζ (.const kind nl)), B c = some (.const η) → CstOK c →
      ∀ j, CRT fl lenv T j (Kty c us) (.const (toKername c)) ((recEnc Ep₀ Fr).cst η)
  /-- **`PreDefRel`**: the compiled pre-definition of a structurally recursive constant (its
  fixpoint, left) is related at the constant's skeleton to the erasure of the constant (right, the
  erasure of the kernel value through `brecOn`). Nothing among the pipeline's hypotheses gives
  it. -/
  PreDefRel : ∀ {c : Name} {us : List Level} {ci : ConstantInfo} {pre : Expr} {x : FVarId}
    {b : LBTerm} {t₀ : Metalean.Expr ζ lps.length 0}, findDecl σ.decls c = some ci →
    σ.recPre? ci = some pre →
    Erases E B lps σ .nil ((some x, MLDecl.vfix t₀) :: List.nil) (Erasure.Pure.instLevels ci.levelParams us pre) b →
    closedn 1 (toBvar x 0 b) = true →
    ∀ {kind : Metalean.ConstKind} {nl : Nat} (η : Metalean.Head ζ (.const kind nl)),
      B c = some (.const η) → ∀ j, CRT fl lenv T j (Kty c us)
        (.fix (⟨Erasure.fixDefName c, toBvar x 0 b, 0⟩ :: List.nil) 0) ((recEnc Ep₀ Fr).cst η)
  /-- The `casesOn` constants at their admissible skeletons: the facts of
  `erase_sim_casesTop` (one sort, identity field orders, all fields kept, the branch shape of
  `recFix`), the erasure of `casesOn`'s value (`hEp` for its head), and the field skeletons. -/
  cases : ∀ {c : Name} {iv : InductiveVal} {iid : InductiveId} {ps : List TyC} {Bm : TyC}
    {ftss : List (List TyC)}, σ.casesOn? c = some iv → IndIdOf σ iv.name = some iid →
    CasesOK c ps Bm ftss →
    ∃ (decls : List ConstantInfo) (ci : Lean.CasesInfo) (d : DefinitionVal) (Tn : Name)
      (I : InductiveVal) (R : RecursorVal) (η : Metalean.Head ζ (.const .def d.levelParams.length))
      (ι : Metalean.IndSig) (ηi : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (orders : List (List (List Nat))) (nm na : BinderName) (brsF : List (List BinderName × LBTerm)),
      casesInfo? decls c = some ci ∧ findConst decls c = some (.defnInfo d) ∧ B c = some (.const η) ∧
      TrM E B d.levelParams .nil List.nil d.value (E.get η).defValue ∧
      (recEnc Ep₀ Fr).cst η = erG (recEnc Ep₀ Fr) (E.get η).defValue ∧
      findConst decls Tn = some (.inductInfo I) ∧ findConst decls (mkRecName Tn) = some (.recInfo R) ∧
      c = .str Tn "casesOn" ∧ B R.name = some (.recr ηi s orders) ∧
      (∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)) (o : List Nat),
        (orders[t.val]?.bind (·[c'.val]?)) = some o →
        Metalean.Frontend.isIdentityOrder o ((ι.ctors t c').nfields + (ι.ctors t c').nrecFields) = true) ∧
      ι.nsorts = 1 ∧ ι.nindices s = I.numIndices ∧ I.numParams = ι.nparams ∧ R.numMotives = 1 ∧
      R.numMinors = Fin.sum ι.nctors ∧ R.numParams = I.numParams ∧ R.numIndices = I.numIndices ∧
      R.all.idxOf Tn = 0 ∧ I.ctors.length = Fin.sum ι.nctors ∧
      Fr ηi s.val = caseFix nm na iid iv.numParams brsF ∧
      closedn I.ctors.length (caseFix nm na iid iv.numParams brsF) = true ∧
      (∀ alts, ctorAlts decls I.ctors = some alts → ∀ i,
        altFields alts i ≤ minorArity R.type (I.numParams + 1 + i)) ∧
      (∀ alts, ctorAlts decls I.ctors = some alts → ∀ (c' : Nat) (nsF : List BinderName)
        (bF : LBTerm), brsF[c']? = some (nsF, bF) → c' < I.ctors.length ∧ ∃ rest,
        bF = mkApps (.bvar (nsF.length + 2 + (I.ctors.length - 1 - c'))) (fieldVars nsF.length ++ rest) ∧
        (∀ t ∈ rest, BrArg nsF.length t) ∧
        minorArity R.type (I.numParams + 1 + c') = nsF.length + rest.length ∧
        altFields alts c' = nsF.length) ∧
      casesMajor iv = I.numParams + 1 + I.numIndices ∧ iv.ctors.length = I.ctors.length ∧
      brsF.length = I.ctors.length ∧
      ∀ (c' : Nat) (nsF : List BinderName) (bF : LBTerm), brsF[c']? = some (nsF, bF) →
        ∃ fts, ftss[c']? = some fts ∧ T.sig iid ps c' = some fts ∧ fts.length = nsF.length
  /-- The reduced `casesOn` constants: the facts of `cases` for one constructor, and the shape of
  the right values of the admitted majors (spines of the constructor whose fields realize the
  skeleton `.er`: a property of the assembly model's realizers of the structure). -/
  casesRed : ∀ {c : Name} {iv : InductiveVal} {cn : Name} {cv : ConstructorVal} {maj : Expr} {Bm : TyC},
    σ.casesOn? c = some iv → iv.ctors = [cn] → findDecl σ.decls cn = some (.ctorInfo cv) →
    RedOK c maj Bm →
    ∃ (decls : List ConstantInfo) (ci : Lean.CasesInfo) (d : DefinitionVal) (Tn : Name)
      (I : InductiveVal) (R : RecursorVal) (η : Metalean.Head ζ (.const .def d.levelParams.length))
      (ι : Metalean.IndSig) (ηi : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (orders : List (List (List Nat))) (nm na : BinderName) (ind : InductiveId) (pars : Nat)
      (nsF : List BinderName) (rest : List LBTerm),
      casesInfo? decls c = some ci ∧ findConst decls c = some (.defnInfo d) ∧ B c = some (.const η) ∧
      TrM E B d.levelParams .nil List.nil d.value (E.get η).defValue ∧
      (recEnc Ep₀ Fr).cst η = erG (recEnc Ep₀ Fr) (E.get η).defValue ∧
      findConst decls Tn = some (.inductInfo I) ∧ findConst decls (mkRecName Tn) = some (.recInfo R) ∧
      c = .str Tn "casesOn" ∧ B R.name = some (.recr ηi s orders) ∧
      (∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)) (o : List Nat),
        (orders[t.val]?.bind (·[c'.val]?)) = some o →
        Metalean.Frontend.isIdentityOrder o ((ι.ctors t c').nfields + (ι.ctors t c').nrecFields) = true) ∧
      ι.nsorts = 1 ∧ ι.nindices s = I.numIndices ∧ I.numParams = ι.nparams ∧ R.numMotives = 1 ∧
      R.numMinors = Fin.sum ι.nctors ∧ R.numParams = I.numParams ∧ R.numIndices = I.numIndices ∧
      R.all.idxOf Tn = 0 ∧ I.ctors.length = Fin.sum ι.nctors ∧ I.ctors.length = 1 ∧
      Fr ηi s.val = caseFix nm na ind pars ((nsF, mkApps (.bvar (nsF.length + 2)) (fieldVars nsF.length ++ rest)) :: List.nil) ∧
      closedn I.ctors.length (caseFix nm na ind pars ((nsF, mkApps (.bvar (nsF.length + 2)) (fieldVars nsF.length ++ rest)) :: List.nil)) = true ∧
      (∀ t ∈ rest, BrArg nsF.length t) ∧
      (∀ alts, ctorAlts decls I.ctors = some alts → ∀ i,
        altFields alts i ≤ minorArity R.type (I.numParams + 1 + i)) ∧
      (∀ alts, ctorAlts decls I.ctors = some alts →
        minorArity R.type (I.numParams + 1 + 0) = nsF.length + rest.length ∧
        altFields alts 0 = nsF.length) ∧
      casesMajor iv = I.numParams + 1 + I.numIndices ∧ nsF.length = cv.numFields ∧
      ∀ {n : Nat} (Γ' : Metalean.Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n) (Γs : List TyC) ta,
        LetCtx Δ → TrM E B lps Γ' Δ maj ta → ∀ k σl σr, SDT fl lenv T (recEnc Ep₀ Fr) Δ Γs k σl σr →
        ∀ i w', LBEvalN fl lenv (substl σr (erG (recEnc Ep₀ Fr) ta)) w' i → ∃ pr rs : List LBTerm,
          w' = mkApps (.construct ind 0 List.nil) (pr ++ rs) ∧ pr.length = pars ∧
          rs.length = nsF.length ∧ ∀ r ∈ rs, closedn 0 r = true ∧ LBEval fl lenv r r ∧ T.rz .er r
  /-- `Nat`'s constructors: the encoding of the literals, the skeletons of the fields and the λ□
  declaration. -/
  lit : ∀ (ηNat : Metalean.Head ζ (.inductive natSig)) (iid : InductiveId),
    B ``Nat = some (.ind ηNat 0) → IndIdOf σ ``Nat = some iid →
    (recEnc Ep₀ Fr).ctor ηNat 0 0 List.nil = .construct iid 0 List.nil ∧
    (∀ w, (recEnc Ep₀ Fr).ctor ηNat 0 1 (w :: List.nil) = .app (.construct iid 1 List.nil) w) ∧
    T.sig iid List.nil 0 = some List.nil ∧ T.sig iid List.nil 1 = some (.ind iid List.nil :: List.nil) ∧
    (∃ (mdecl : MutualInductiveBody) (idecl : OneInductiveBody) (c₀ : ConstructorBody),
      lookupCtor lenv iid 0 = some (mdecl, idecl, c₀) ∧ mdecl.npars = 0 ∧ c₀.nargs = 0) ∧
    (∃ (mdecl : MutualInductiveBody) (idecl : OneInductiveBody) (c₁ : ConstructorBody),
      lookupCtor lenv iid 1 = some (mdecl, idecl, c₁) ∧ mdecl.npars = 0 ∧ c₁.nargs = 1)
  /-- The constructor encoding puts `□` for the parameters and the fields in Lean order. -/
  ctorEnc : CtorEncP B σ (recEnc Ep₀ Fr)
  /-- The constructors at their admissible skeletons: the field skeletons, the λ□ declaration,
  and Metalean field orders that are permutations (every Lean field position is reached). -/
  ctor : ∀ {c : Name} {cv : ConstructorVal} {iid : InductiveId} {ps fts : List TyC},
    findDecl σ.decls c = some (.ctorInfo cv) → IndIdOf σ cv.induct = some iid → CtorOK c ps fts →
    T.sig iid ps cv.cidx = some fts ∧
    (∃ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (k : Fin (ι.nctors s)) (order : List Nat), B c = some (.ctor η s k order) ∧
      cv.numParams = ι.nparams ∧ cv.numFields = (ι.ctors s k).nfields + (ι.ctors s k).nrecFields ∧
      ∀ j, j < cv.numFields → ∃ o, o < cv.numFields ∧ order[o]? = some j) ∧
    ∃ (mdecl : MutualInductiveBody) (idecl : OneInductiveBody) (cdecl : ConstructorBody),
      lookupCtor lenv iid cv.cidx = some (mdecl, idecl, cdecl) ∧ mdecl.npars = cv.numParams ∧
      cdecl.nargs = cv.numFields
  /-- The structures at their admissible projection skeletons: the field skeletons, the
  encoding's fixpoint `structFix` (`recFix_struct`), and the exclusion of `TrM.projProof` (the
  clause that a one-constructor inductive type is a structure). -/
  proj : ∀ {S : Name} {i : Nat} {iid : InductiveId} {iv : InductiveVal} {ps : List TyC} {A : TyC},
    findDecl σ.decls S = some (.inductInfo iv) → IndIdOf σ S = some iid → ProjOK S i ps A →
    ∃ (nm na : BinderName) (ns : List BinderName) (fts : List TyC),
      T.sig iid ps 0 = some fts ∧ fts[i]? = some A ∧
      closedn 1 (structFix nm na iid iv.numParams ns) = true ∧
      (∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
        (c : Fin (ι.nctors s)), B S = some (.ind η s) → (∀ d, d = c) →
          (E.get η).block.IsStructure s c) ∧
      (∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
        (c : Fin (ι.nctors s)), B S = some (.ind η s) →
          Fr η s.val = structFix nm na iid iv.numParams ns ∧ (ι.ctors s c).nfields = ns.length)
  /-- Closed λ□ values that the erasure rule `recFix` substitutes evaluate only to themselves under
  the flags of the run (`LBFixed` is stated for the default flags). -/
  fixedEval : ∀ w, LBFixed w → ∀ y, LBEval fl lenv w y → y = w
  /-- The recursors at their admissible skeletons: the restrictions of
  `orelD_recLet` (one sort, no indices, identity field orders), the encoding condition
  `Fr η s = F`, and the typed fixpoint condition (`ort_caseFix` for `recFix`'s one-member
  fixpoints). -/
  recr : ∀ {c : Name} {us : List Level} {rv : RecursorVal} {minors : List Erasure.RecMinor}
    {F : LBTerm} {As : List TyC} {I : InductiveId} {pks : List TyC} {Bm : TyC},
    findDecl σ.decls c = some (.recInfo rv) → RecFixOf E B σ rv us minors F → RecOK c As I pks Bm →
    ∃ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (orders : List (List (List Nat))), B c = some (.recr η s orders) ∧
      (∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)) (o : List Nat),
        (orders[t.val]?.bind (·[c'.val]?)) = some o →
        Metalean.Frontend.isIdentityOrder o ((ι.ctors t c').nfields + (ι.ctors t c').nrecFields) = true) ∧
      ι.nsorts = 1 ∧ ι.nindices s = 0 ∧ rv.numParams = ι.nparams ∧ rv.numMotives = 1 ∧
      rv.numMinors = Fin.sum ι.nctors ∧ Fr η s.val = F ∧
      ORT fl lenv T As.reverse (.pi (.ind I pks) Bm) F F


variable {fl lenv E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Ep₀ Fr}

/-- `ErasesSim4HypT` gives `ErasesSim4HypD` at `TEnv.total`. -/
theorem ErasesSim4HypT.toD {sig : InductiveId → List TyC → Nat → Option (List TyC)}
    {P : List ConstantInfo} (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (H : ErasesSim4HypT fl lenv (TEnv.total sig) E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK
      LetOK EtaOK CstOK Ep₀ Fr) :
    ErasesSim4HypD fl lenv (TEnv.total sig) E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK
      LetOK EtaOK CstOK Ep₀ Fr where
  rz := fun _ Δ' _ _ _ _ _ => rzD_total Δ' _ _ _
  letTerm := H.letTerm
  etaRz := fun _ _ _ _ => trivial
  ctorLift := H.ctorLift
  cst := H.cst
  PreDefRel := H.PreDefRel
  cases := H.cases
  casesRed := H.casesRed
  quot := fun h => quot_of_progEnv henv hsub h
  lit := H.lit
  ctorEnc := H.ctorEnc
  ctor := H.ctor
  proj := H.proj
  fixedEval := H.fixedEval
  recr := H.recr

end HypT

universe u

open Erasure Metalean NaturalModel.ZSem in
/-- **The composed theorem at the total realizability overlay**: `erase_sim_general4D` at
`TEnv.total sig`, from `ErasesSim4HypT`. -/
theorem erase_sim_general4T {E : Metalean.Env ζ} {P decls : List ConstantInfo} {B : Binds ζ}
    {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr} {t A : Metalean.Expr ζ 0 0}
    {p : Program} {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsB E B view cfg P)
    (he : TrM0 E B e t) (hty : E[.nil] ⊢ t : A)
    (hfrag : collectDeps view cfg e = .ok decls) (hrun : eraseEntry view cfg e = pure (p, inl))
    (sig : InductiveId → List TyC → Nat → Option (List TyC)) (Kty : Name → List Level → TyC)
    (RecOK : Name → List TyC → InductiveId → List TyC → TyC → Prop)
    (ProjOK : Name → Nat → List TyC → TyC → Prop)
    (CtorOK : Name → List TyC → List TyC → Prop)
    (CasesOK : Name → List TyC → TyC → List (List TyC) → Prop)
    (RedOK : Name → Lean.Expr → TyC → Prop) (LetOK : Lean.Expr → LBTerm → Prop)
    (EtaOK : Name → Prop) (CstOK : Name → Prop) (Ask : TyC)
    (hmainT : ∀ lenv tb, p = .untyped lenv (some tb) →
      ErasesTD E B List.nil (evalEnvOf view cfg decls) Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK
        .nil List.nil List.nil e tb Ask) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ∀ (ρ : RParams) (ε : Atom ζ 0 → ZFSet.{u}) (Ep₀ : ErParams ζ)
        (Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm),
        ρ.lenv = lenv → NaturalModel.SetModel.Real.Plain ρ → ρ.fl.with_constructor_as_block = false →
        ZRules (asmZ ρ) E ε ![] → Ep₀.Closed → AClosed ρ ε (recEnc Ep₀ Fr) E →
        ErasesSim4HypT ρ.fl lenv (TEnv.total sig) E B List.nil (evalEnvOf view cfg decls) Kty RecOK
          ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Ep₀ Fr →
        (∀ k, CRT ρ.fl lenv (TEnv.total sig) k Ask tb (er (recEnc Ep₀ Fr) t)) ∧
        ∃ v w, LBEval ρ.fl lenv tb v ∧ VRT ρ.fl lenv (TEnv.total sig) 0 Ask v w ∧
          Ev ρ (er (recEnc Ep₀ Fr) t) w ∧ Final ρ w ∧ closedn 0 w = true ∧
          RelZ (aden ρ ε ![] A) (aden ρ ε ![] t) w := by
  have hsub := collectDeps_sub henv hview hpre he hfrag
  obtain ⟨lenv, tb, hp, hall⟩ := erase_sim_general4D.{u} henv hwf hview hpre he hty hfrag hrun
    (TEnv.total sig) Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Ask hmainT
  exact ⟨lenv, tb, hp, fun ρ ε Ep₀ Fr hρ hpl hfl hrule hc₀ AO H =>
    hall ρ ε Ep₀ Fr hρ hpl hfl hrule hc₀ AO (H.toD henv hsub)⟩

end NaturalModel.EraseSim4
