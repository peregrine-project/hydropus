import EraseProof.Machine.SimMACases2
import EraseProof.Machine.ResMA
import EraseProof.Machine.Beta
import EraseProof.Machine.TableOKEnv

/-!
# The values of `SrcEvalMA` with a special head

A special spine is an application headed by a constructor, a `casesOn`, a quotient constant with an
arity or a recursor. `valueSpecialA`: a value of `SrcEvalMA` that is a special spine has the shape of
a constructor or `Quot.mk` value (from `resMA_of_eval`). `spine_not_lamA`: a spine headed by a
constructor with at least its arity of arguments, by an inductive type or by `Quot` does not
evaluate to a λ.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)
open EraseProof.SrcDefeq

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- Every value of `SrcEvalMA` that is a special spine has the shape `ShapeM` of a constructor or
`Quot.mk` value. -/
def ValueSpecialA (σ : EvalEnv) (C : Lean.Expr → Lean.Expr → Prop) : Prop :=
  ∀ {e v : Lean.Expr}, SrcEvalMA σ C e v → SpecialSpine σ v → ShapeM σ v

/-- A constant that heads a special spine has an arity. -/
theorem specialArity_of_specialSpine {σ : EvalEnv} {c : Name}
    (hs : (∃ cv, findDecl σ.decls c = some (.ctorInfo cv)) ∨ (σ.casesOn? c).isSome ∨
      (∃ qv, findDecl σ.decls c = some (.quotInfo qv) ∧ (quotEvalArity qv.kind).isSome) ∨
      ∃ rv, findDecl σ.decls c = some (.recInfo rv)) :
    specialArity σ c ≠ none := by
  intro h
  rcases hs with ⟨cv, hcv⟩ | hco | ⟨qv, hqv, hqa⟩ | ⟨rv, hrv⟩
  · simp [specialArity, hcv] at h
  · obtain ⟨iv, hiv⟩ := Option.isSome_iff_exists.1 hco
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hiv
    simp [specialArity, hd, hiv] at h
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hqa
    simp [specialArity, hqv, ha] at h
  · simp [specialArity, hrv] at h

/-- **The values of `SrcEvalMA` that are special spines are constructor or `Quot.mk` values.** -/
theorem valueSpecialA {C : Lean.Expr → Lean.Expr → Prop} (hT : TableOK σ) : ValueSpecialA σ C := by
  intro e v hev hs
  obtain ⟨hv, -, -, -⟩ := resMA_of_eval hT hev
  obtain ⟨c, us, hc, hsp⟩ := hs
  have hna := specialArity_of_specialSpine hsp
  cases hv with
  | ctor hC _ hlen => exact .inl ⟨_, _, _, _, rfl, hC, hlen⟩
  | quotMk hC hk => exact .inr ⟨_, _, _, _, _, _, rfl, hC, hk⟩
  | spine hsp' =>
    obtain ⟨c', us', hc', hat⟩ := RelInst.atomSpine_head hsp'
    rw [hc] at hc'; cases hc'
    exact absurd (SimIota.isAtom_spec hat).2 hna
  | propProj hp =>
    obtain ⟨S, i, e₀, he⟩ := RelInst.propProj_head hp
    rw [hc] at he; cases he
  | decPf hp =>
    obtain ⟨S, i, e₀, he⟩ := hp.head
    rw [hc] at he; cases he
  | table hk _ =>
    rw [SrcDefeq.getAppFn_mkAppN_const] at hc; cases hc
    exact absurd (hT.noArity _ _ hk) hna
  | lam | sort | forallE | lit => simp [Lean.Expr.getAppFn] at hc

/-- **`let`** (`SrcEvalMA.zeta`). -/
theorem simM_zetaA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (hV : ValueSpecialA σ (SrcConv E B lps)) (hR : ResDeps E B σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {x : Name} {Ty val val' b v : Lean.Expr} {nd : Bool}
    (hv : SrcEvalMA σ (SrcConv E B lps) val val')
    (hb : SrcEvalMA σ (SrcConv E B lps) (b.instantiate1' val') v)
    (ihv : SimM E B lps σ lenv val val') (ihb : SimM E B lps σ lenv (b.instantiate1' val') v) :
    SimM E B lps σ lenv (.letE x Ty val b nd) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hord := henv.metaOrderOK
  have hev : SrcEvalMA σ (SrcConv E B lps) (.letE x Ty val b nd) v := .zeta hv hb
  obtain ⟨tv, htv, ⟨V, htvV⟩, tb₁, htb₁, hTb₁, b₂, hb₂, ⟨U₂, hb₂T⟩⟩ :
      ∃ tv, TrM E B lps .nil List.nil val' tv ∧ (∃ V, E[.nil] ⊢ tv : V) ∧
        ∃ tb₁, TrM E B lps .nil List.nil (b.instantiate1' val') tb₁ ∧
        (∃ U, E[.nil] ⊢ tb₁ : U) ∧ ∃ b₂, TrM E B lps .nil ([(none, .vlet tv)] : MLCtx ζ lps.length 0) b b₂ ∧
          ∃ U, E[.nil] ⊢ b₂ : U := by
    generalize hx : Lean.Expr.letE x Ty val b nd = y at he
    cases he with
    | letE _ hv' hb' =>
      cases hx
      obtain ⟨r, -, hvT, hbr, -⟩ := ht.letE_inv
      rw [Metalean.Expr.inst_wk] at hbr
      obtain ⟨tv, htv, hdv⟩ := sr hv' hvT hv
      have hL := SrcDefeq.LocRel.cons (Γ₁ := .nil) (Γ₂ := .nil) SrcDefeq.LocRel.nil (.leaf hdv)
      obtain ⟨b₂, hb₂, hcb⟩ := SrcDefeq.PreTr.replace (InstPre.PreTr.ofTrM hb') hL
      have hd1 := DCong.defeq hE not_false hcb hok (DCong.CtxConv.refl hok) hbr
      have hb₂' := InstPre.PreTr.recover hord hb₂ (InstPre.Thin.id _) hok
        ⟨r, by rw [Metalean.Expr.rename_id]; exact hd1.right⟩
      obtain ⟨tb₁, htb₁, hdb⟩ := TrM.inst_let hE hok hord hb₂' htv hd1.right
      exact ⟨tv, htv, ⟨_, hdv.right⟩, tb₁, htb₁, ⟨_, hdb.left⟩, b₂, hb₂', ⟨_, hd1.right⟩⟩
    | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | _ => cases hx
  generalize hx : Lean.Expr.letE x Ty val b nd = y at her
  cases her with
  | box hbx => subst hx; exact simM_boxA H sr hev hbx
  | letE hv₀ hv₀T herv herb =>
    cases hx
    obtain ⟨T₀, hT₀⟩ := hv₀T
    cases hdeps with
    | letIn hdv hdb =>
    obtain ⟨vv, hvv, hevv, -⟩ := ihv hv₀ ⟨T₀, hT₀⟩ herv hdv
    obtain ⟨tv', htv', hdv'⟩ := sr hv₀ hT₀ hv
    have hv₀tv :=
      SrcDefeq.dtrans hE hdv' (SimCases.trM_defeq hE htv' htv hdv'.right htvV)
    have hsubst := inst_letM henv hE hsub (fun hs => hV hv hs) herb hb₂ hb₂T hv₀tv htv hvv
    obtain ⟨res, hres, hevres, hnum⟩ := ihb htb₁ hTb₁ hsubst
      (ErasesDepsM.csubst (ErasesDepsM.eval hR hdv hevv) hdb)
    exact ⟨res, hres, .zeta hevv hevres, hnum⟩
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | bvar | fvar | lam | app | const | fixVar | constFix | proj | litSmall | litBig | litVal
    | natZero | natSucc | mdata => cases hx

/-- A table operation's result is no λ. -/
theorem resExprA_ne_lam {c : Name} {us : List Level} {xs : List Nat} (r : NatRes) {n : Name}
    {A b : Lean.Expr} {bi : BinderInfo} : resExprA σ c us xs r ≠ some (.lam n A b bi) := by
  intro h
  rcases resExprA_cases h with h | ⟨_, o, x, y, -, -, -, -, -, h⟩
  · cases r <;> simp [resExpr] at h
  · have h' : Lean.Expr.lam n A b bi = .const ``Decidable.intro List.nil :=
      congrArg Lean.Expr.getAppFn h
    cases h'

/-- **A spine with a saturating head that is not an eliminator does not evaluate to a λ**: a
constructor with at least its arity of arguments, an inductive type or `Quot` (the conclusion of
`SrcDefeq.SpineOK` used by the β case, for `SrcEvalMA`). -/
theorem spine_not_lamA (H : MachineEnv E B lps σ lenv) (henv : ProgEnv P ζ E B)
    (hsub : SubEnv σ.decls P) {e v : Lean.Expr} (hev : SrcEvalMA σ C e v) :
    ∀ {c : Name} {us : List Level} {bs : List Lean.Expr} {bb : MBinding ζ} {n : Name}
      {A b : Lean.Expr} {bi : BinderInfo},
      v = .lam n A b bi → e = mkAppN (.const c us) bs.toArray → B c = some bb →
      bb.isSpecial = true → (∀ η k, bb = .quot η k → k = .type) →
      (∀ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts) os,
        bb ≠ .recr η s os) →
      (∀ cv, findDecl σ.decls c = some (.ctorInfo cv) → cv.numParams + cv.numFields ≤ bs.length) →
      False := by
  have head : ∀ {c c' : Name} {us us' : List Level} {as bs : List Lean.Expr},
      mkAppN (.const c' us') as.toArray = mkAppN (.const c us) bs.toArray → c' = c := by
    intro c c' us us' as bs hx
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    exact (foldl_app_const_inj hx).1
  have notLam : ∀ {c : Name} {us : List Level} {as : List Lean.Expr} {n : Name} {A b : Lean.Expr}
      {bi : BinderInfo}, mkAppN (.const c us) as.toArray ≠ .lam n A b bi := fun h =>
    CasesWhred.ne_mkAppN_const (fun _ _ h => by cases h) h.symm
  have defn : ∀ {c : Name} {d : DefinitionVal} {bb : MBinding ζ},
      findDecl σ.decls c = some (.defnInfo d) → B c = some bb → bb.isSpecial = true → False :=
    fun hd hb hs => SrcDefeq.defn_not_special henv hsub hd hb hs
  induction hev with
  | beta hns _ _ _ ihf =>
    intro c us bs bb n A b bi _ hx hb hs hq hr _
    obtain ⟨bs', -, rfl⟩ := SrcDefeq.spine_app hx.symm
    exact ihf rfl rfl hb hs hq hr fun cv hcv => SrcDefeq.spine_cond hns cv hcv
  | appCong =>
    intro c us bs bb n A b bi hv
    cases hv
  | delta _ hu =>
    intro c us bs bb n A b bi _ hx hb hs
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    obtain ⟨d, hd⟩ := SrcDefeq.unfold?_defn hu
    exact (defn hd hb hs).elim
  | deltaRec _ hc hdef =>
    intro c us bs bb n A b bi _ hx hb hs
    cases head hx
    obtain ⟨d, hd⟩ := defn_of_isDefinition hc hdef
    exact (defn hd hb hs).elim
  | constAtom => intro c us bs bb n A b bi hv; cases hv
  | eta he =>
    intro c us bs bb n A b bi _ hx hb hs hq hr hctor
    cases head hx
    obtain ⟨ar, har, hlt⟩ := SimCases.etaSpine?_lt he
    rcases SrcDefeq.specialArity_some har with ⟨cv, hcv, rfl⟩ | ⟨iv, hiv⟩ | ⟨qv, hqv, hqa⟩ |
      ⟨rv, hrv, -⟩
    · have := hctor cv hcv
      obtain ⟨-, -, rfl⟩ := (by rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx; exact foldl_app_const_inj hx :
        _ ∧ _ ∧ _)
      omega
    · obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hiv
      exact (defn hd hb hs).elim
    · obtain ⟨η, hB⟩ := henv.lookup_quot (SrcDefeq.findDecl_sub hsub hqv)
      rw [hB] at hb; cases hb
      have := hq η _ rfl
      cases hk : qv.kind <;> rw [hk] at this hqa <;> simp [quotKindOf, quotEvalArity] at this hqa
    · obtain ⟨ι, η, s, os, hB, -⟩ := henv.lookup_recr (SrcDefeq.findDecl_sub hsub hrv)
      rw [hB] at hb; cases hb
      exact hr ι η s os rfl
  | ctor => intro c us bs bb n A b bi hv; exact (notLam hv).elim
  | casesIota hcs | casesLitZero hcs | casesLitSucc hcs | casesProof hcs =>
    intro c us bs bb n A b bi _ hx hb hs
    cases head hx
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hcs
    exact (defn hd hb hs).elim
  | quotMk => intro c us bs bb n A b bi hv; exact (notLam hv).elim
  | quotLift hc hk =>
    intro c us bs bb n A b bi _ hx hb hs hq
    cases head hx
    obtain ⟨η, hB⟩ := henv.lookup_quot (SrcDefeq.findDecl_sub hsub hc)
    rw [hB] at hb; cases hb
    have := hq η _ rfl
    rw [hk] at this
    cases this
  | recIota hc | recIotaMut hc | recIotaNested hc | recProof hc =>
    intro c us bs bb n A b bi _ hx hb _ _ hr
    cases head hx
    obtain ⟨ι, η, s, os, hB, -⟩ := henv.lookup_recr (SrcDefeq.findDecl_sub hsub hc)
    rw [hB] at hb; cases hb
    exact (hr ι η s os rfl).elim
  | kernelConst => intro c us bs bb n A b bi hv; cases hv
  | kernelOp hk =>
    intro c us bs bb n A b bi _ hx hb hs
    cases head hx
    rw [H.tableNS _ _ _ hk hb] at hs
    cases hs
  | kernelOpApp _ _ _ _ _ hres =>
    intro c us bs bb n A b bi hv
    subst hv
    exact absurd hres (resExprA_ne_lam _)
  | natZero | natSucc | lit => intro c us bs bb n A b bi hv; cases hv
  | zeta | proj | projProp | mdata =>
    intro c us bs bb n A b bi _ hx
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | atom ha =>
    rename_i e
    intro c us bs bb n A b bi _ hx
    refine absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => ?_)
    cases e <;> simp [SrcAtom, Lean.Expr.getAppFn] at ha h

/-- **β** (`SrcEvalMA.beta`) for a λ whose binder is not named `limbs`. -/
theorem simM_betaA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    {f a a' b v A : Lean.Expr} {x : Name} {bi : BinderInfo} (hns : ¬ ShortSpine σ (.app f a))
    (hlimbs : binderNameOf x ≠ .named "limbs")
    (hf : SrcEvalMA σ (SrcConv E B lps) f (.lam x A b bi))
    (ha : SrcEvalMA σ (SrcConv E B lps) a a')
    (hb : SrcEvalMA σ (SrcConv E B lps) (b.instantiate1' a') v)
    (ihf : SimM E B lps σ lenv f (.lam x A b bi)) (iha : SimM E B lps σ lenv a a')
    (ihb : SimM E B lps σ lenv (b.instantiate1' a') v) :
    SimM E B lps σ lenv (.app f a) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hord := henv.metaOrderOK
  have hev : SrcEvalMA σ (SrcConv E B lps) (.app f a) v := .beta hns hf ha hb
  have hnq : ∀ c us (bs : List Lean.Expr) (bb : MBinding ζ), f = mkAppN (.const c us) bs.toArray →
      B c = some bb → bb.isSpecial = true → (∀ η k, bb = .quot η k → k = .type) →
      (∀ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts) os,
        bb ≠ .recr η s os) → False := by
    intro c us bs bb hfe hbb hs hq hr
    subst hfe
    exact spine_not_lamA H henv hsub hf rfl rfl hbb hs hq hr (SrcDefeq.spine_cond hns)
  have hnc : ∀ c us cv, f.getAppFn = .const c us → findDecl σ.decls c ≠ some (.ctorInfo cv) := by
    intro c us cv hfn hc
    obtain ⟨ι, η, s, k, o, hB, -⟩ := henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hc)
    obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
    exact hnq c us bs _ rfl hB rfl (fun _ _ h => by cases h) fun _ _ _ _ h => by cases h
  rcases app_invM H hns hnc her with
    ⟨rfl, hbx⟩ | ⟨tf, ta, rfl, herf, hera⟩
  · exact simM_boxA H sr hev hbx
  obtain ⟨f₀, a₀, hf₀, ha₀, rfl, ⟨F, hF⟩, ⟨A₁, hA₁⟩⟩ : ∃ f₀ a₀, TrM E B lps .nil List.nil f f₀ ∧
      TrM E B lps .nil List.nil a a₀ ∧ t = .app f₀ a₀ ∧ (∃ F, E[.nil] ⊢ f₀ : F) ∧
      ∃ A, E[.nil] ⊢ a₀ : A := by
    by_cases hsp : SpecialHead B f
    · obtain ⟨c, us, bb, hfn, hb, hs⟩ := hsp
      obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
      by_cases hq : ∃ η k, bb = .quot η k ∧ k ≠ .type
      · obtain ⟨η, k, rfl, hk⟩ := hq
        exact quot_app_trMA H henv hsub hb hk hf hns he ht
      · by_cases hr : ∃ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι))
            (s : Fin ι.nsorts) (os : List (List (List Nat))), bb = .recr η s os
        · obtain ⟨ι, η, s, os, rfl⟩ := hr
          exact rec_app_trMA H henv hsub hb hf hns he ht
        · exact (hnq c us bs bb rfl hb hs
            (fun η k h => Classical.byContradiction fun hk => hq ⟨η, k, h, hk⟩)
            fun ι η s os h => hr ⟨ι, η, s, os, h⟩).elim
    · exact TrM.wf_app hE hok hsp he ht
  cases hdeps with
  | app hdf hda =>
  obtain ⟨vf, hvf, hevf, -⟩ := ihf hf₀ ⟨F, hF⟩ herf hdf
  obtain ⟨va, hva, heva, -⟩ := iha ha₀ ⟨A₁, hA₁⟩ hera hda
  -- the typed translations of the λ and of the argument's value
  obtain ⟨tl, htl, hdl⟩ := sr hf₀ hF hf
  obtain ⟨ta', hta', hda'⟩ := sr ha₀ hA₁ ha
  obtain ⟨A₀, b₀, rfl, hA₀, hb₀⟩ := SimCases.trM_lam_inv htl
  have h1 : E[.nil] ⊢ .app f₀ a₀ ≡ .app (.lam A₀ b₀) ta' : T :=
    DCong.defeq hE not_false (.app (.leaf hdl) (.leaf hda')) hok (DCong.CtxConv.refl hok) ht
  obtain ⟨X, Y, hl, hta'', -⟩ := h1.right.app_inv
  obtain ⟨T₀, -, hb₀T, hπ⟩ := hl.lam_inv
  have htaA : E[.nil] ⊢ ta' : A₀ := (TypeEq.forallE_inj hE hok hπ).1.conv hta''
  obtain ⟨u, hA₀u⟩ := htaA.regular
  obtain ⟨tb', htb', hdb'⟩ := TrM.inst hE hok hord hb₀ hta' htaA hb₀T
  have hval : SpecialSpine σ a' → ShapeM σ a' := fun hs => valueSpecialA (tableOK_of H.table H.natDecl hB) ha hs
  generalize hlv : Lean.Expr.lam x A b bi = lv at hvf
  cases hvf with
  | lam hA'' hAt hbody =>
    cases hlv
    obtain ⟨l, hl''⟩ := hAt
    have hAA : E[.nil] ⊢ A₀ ≡ _ : .sort u := SimCases.trM_defeq hE hA₀ hA'' hA₀u hl''
    have hb₀T'' := Defeq.snocConv hAA hb₀T
    have hokA : E[Metalean.Ctx.nil.snoc _] ⊢ ok := .snoc hok ⟨l, hl''⟩
    have htb'' := InstPre.PreTr.recover hord (InstPre.PreTr.ofTrM hb₀) (InstPre.Thin.id _) hokA
      ⟨T₀, by rw [Metalean.Expr.rename_id]; exact hb₀T''⟩
    have hsubst := ErasesM.instS henv hE hok hsub hval hbody htb'' hb₀T'' hva hta'
      (Defeq.defeqDF hAA htaA) (closed0M hta' hva) fun _ => rfl
    have hdl' := ErasesDepsM.eval H.resDeps hdf hevf
    cases hdl' with
    | lambda hdb =>
    obtain ⟨res, hres, hevres, hnum⟩ := ihb htb' ⟨_, hdb'.left⟩ hsubst
      (ErasesDepsM.csubst (ErasesDepsM.eval H.resDeps hda heva) hdb)
    exact ⟨res, hres, .beta hevf (encLit_none_of hlimbs) heva hevres, hnum⟩
  | box hbx =>
    subst hlv
    obtain ⟨t₁, htr₁, U, ht₁, hU⟩ := hbx
    have hlam : IsErasable E .nil (.lam A₀ b₀) :=
      RelInst.IsErasable.of_defeq (SimCases.trM_defeq hE htr₁ htl ht₁ hl) hU
    obtain ⟨W, hW, hWe⟩ := IsErasable.inst hE htaA (IsErasable.lam_inv hE hok hlam)
    have hEb : IsErasable E .nil tb' :=
      RelInst.IsErasable.of_defeq (Defeq.retype hE hok hdb'.symm hW) hWe
    have hEv := ErasableS.evalMA sr hb ⟨tb', htb', hEb⟩
    refine ⟨.box, .box hEv, .box hevf heva, fun k hk => ?_⟩
    subst hk
    exact absurd hEv (H.natNE _ (.lit k))
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
    exact absurd hlv (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | bvar | fvar | letE | app | const | fixVar | constFix | proj | litSmall | litBig | litVal
    | natZero | natSucc | mdata => cases hlv

end EraseProof.Machine
