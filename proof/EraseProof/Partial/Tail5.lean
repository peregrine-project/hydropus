import EraseProof.Partial.Deep5
import MetaleanExt.Compat.Typing.Inversion
import EraseProof.Simulation.Main

/-!
# The head rule in tail position, and its simulation

`SrcEvalT Rule σ C`: the source evaluation (`base`), the instances of a rule set `Rule` with runs
of `SrcEvalT` as premises (`head`), and the rules `beta`, `casesIota`, `casesLitZero`,
`casesLitSucc`, `casesProof`, `delta`, `deltaRec`, `quotLift`, `zeta` and `mdata` whose continuation
(the premise whose value is the conclusion's: the β-reduct, the alternative applied to the fields
or to the predecessor literal, the alternative of a `casesOn` on a proof, the unfolded definition,
the compiled pre-definition applied to the arguments' values, the lifted function's body at the
class's element, the `let` body at the value, the term under the metadata) is a run of
`SrcEvalT`, their other premises plain source runs. A rule instance thus applies at the head of
the main term, at the arguments of its own instances, and after any sequence of β-, ι-, δ-
(including the unfolding of a structurally recursive definition), quotient-, ζ- and metadata
steps: a `partial def` whose implementation calls itself under a branch (the call in the
alternative of a `casesOn`, under the alternative's λ) has a run.

* `SrcEvalT.toD`: a `SrcEvalT` run is a `SrcEvalD` run (`Deep5.lean`).
* `erases_correct_betaT`, `erases_correct_casesIotaT`, `erases_correct_casesLitZeroT`,
  `erases_correct_casesLitSuccT`, `erases_correct_casesProofT`, `erases_correct_deltaT`,
  `erases_correct_deltaRecT`, `erases_correct_quotLiftT`,
  `erases_correct_zetaT`, `erases_correct_mdataT`: the simulation cases of the tail rules (the
  unfolding of the fixpoint by `unfold_sim2`, with the head's and the result's λ□ runs in
  `lenvI`); for an erasure to `□` they use the definitional equality of the term and its
  continuation
  (the β case of `SrcDefeq`, `case_casesIota`, `case_casesLit`, `SrcProof.proofSound`, `case_delta`,
  `case_deltaRec`, `case_quotLift`, `case_zeta`, `case_mdata` at the continuation's reflexive
  soundness) and the continuation's
  simulation (`tail_box`).
* `erases_correctT`: the simulation of `SrcEvalT` with the λ□ run in a second environment `lenvI`
  (the implementations as bodies), relative to the simulation of the rule's instances (`hhead`).

Why not every depth (`SrcEvalD`): the simulation of MetaRocq's `erases_correct` types every
intermediate term by subject reduction; a value computed by a rule instance is
not definitionally equal to the call (the constant is opaque), so a β-step that substitutes such a
value into a body whose type depends on the bound variable leaves the body without a typed
translation (`(fun x (h : x = f 3) => x) (f 3) rfl`: after `f 3 ⇓ 5` the λ's value is typed at
`5 = f 3 → Nat`, not at the type `f 3 = f 3 → Nat` of the λ). In tail position the rule's value
is the conclusion's value and is substituted nowhere. Counterpart: MetaRocq's `erases_correct`
(`MR E/ErasureCorrectness.v:51`), the cases `eval_beta`, `eval_iota`; CompCert's
`exec_function_external` in tail position (CompCert's `Itailcall`).
-/

open Lean Erasure
open Metalean (Defeq EnvWF TypeEq WHRed)

namespace EraseProof.Partial

open SimCases SimIota SimMain

/-- **The source semantics with the head rule in tail position.** The tail rule `casesIota` asks,
when the constructor has fields, an alternative whose head is not a constant (a λ, as Lean
compiles the alternatives of `match` and of if-then-else): the reduced erasure of the `casesOn` is
then the alternative applied to `□`, whose λ□ evaluation does not depend on the environment
(`appBoxN`). -/
inductive SrcEvalT (Rule : Expr → Expr → List (Expr × Expr) → Prop) (σ : EvalEnv)
    (C : Expr → Expr → Prop) : Expr → Expr → Prop
  | base {e v : Expr} : SrcEval σ C e v → SrcEvalT Rule σ C e v
  | head {e v : Expr} {prems : List (Expr × Expr)} : Rule e v prems →
      (∀ p ∈ prems, SrcEvalT Rule σ C p.1 p.2) → SrcEvalT Rule σ C e v
  | beta {f a a' b v A : Expr} {n : Name} {bi : BinderInfo} : ¬ ShortSpine σ (.app f a) →
      SrcEval σ C f (.lam n A b bi) → SrcEval σ C a a' →
      SrcEvalT Rule σ C (b.instantiate1' a') v → SrcEvalT Rule σ C (.app f a) v
  | casesIota {c : Name} {us : List Level} {iv : InductiveVal} {as fs : List Expr}
      {m mv alt v : Expr} {i : Nat} : σ.casesOn? c = some iv → as.length = casesArity iv →
      as[casesMajor iv]? = some m → SrcEval σ C m mv → CtorValue σ iv.name mv i fs →
      as[casesMajor iv + 1 + i]? = some alt → (fs ≠ [] → ∀ c us, alt.getAppFn ≠ .const c us) →
      SrcEvalT Rule σ C (mkAppN alt fs.toArray) v →
      SrcEvalT Rule σ C (mkAppN (.const c us) as.toArray) v
  | casesLitZero {c : Name} {us : List Level} {iv : InductiveVal} {as : List Expr}
      {m alt v : Expr} : σ.casesOn? c = some iv → iv.name = ``Nat →
      as.length = casesArity iv → as[casesMajor iv]? = some m →
      SrcEval σ C m (.lit (.natVal 0)) → as[casesMajor iv + 1]? = some alt →
      SrcEvalT Rule σ C alt v → SrcEvalT Rule σ C (mkAppN (.const c us) as.toArray) v
  | casesLitSucc {c : Name} {us : List Level} {iv : InductiveVal} {as : List Expr}
      {m alt v : Expr} {k : Nat} : σ.casesOn? c = some iv → iv.name = ``Nat →
      as.length = casesArity iv → as[casesMajor iv]? = some m →
      SrcEval σ C m (.lit (.natVal (k + 1))) → as[casesMajor iv + 2]? = some alt →
      SrcEvalT Rule σ C (.app alt (.lit (.natVal k))) v →
      SrcEvalT Rule σ C (mkAppN (.const c us) as.toArray) v
  | casesProof {c : Name} {us vs : List Level} {iv : InductiveVal} {as ps : List Expr}
      {m mv st alt v : Expr} {l : Level} {cn : Name} {cv : ConstructorVal} :
      σ.casesOn? c = some iv → as.length = casesArity iv →
      as[casesMajor iv]? = some m → SrcEval σ C m mv → AtomSpine σ mv →
      casesSortLevel iv us = some l → EvidentZero l = true → iv.ctors = [cn] →
      findDecl σ.decls cn = some (.ctorInfo cv) → cv.numFields = 0 →
      σ.spineType? mv = some st → ps.length = cv.numParams →
      piInst ps (Pure.instLevels cv.levelParams vs cv.type) = some st →
      as[casesMajor iv + 1]? = some alt → SrcEvalT Rule σ C alt v →
      SrcEvalT Rule σ C (mkAppN (.const c us) as.toArray) v
  | delta {c : Name} {us : List Level} {ci : ConstantInfo} {body v : Expr} :
      σ.unfold? c = some (ci, body) →
      SrcEvalT Rule σ C (Pure.instLevels ci.levelParams us body) v →
      SrcEvalT Rule σ C (.const c us) v
  | deltaRec {c : Name} {us : List Level} {ci : ConstantInfo} {pre v : Expr} {as vs : List Expr} :
      findDecl σ.decls c = some ci → ci.isDefinition = true →
      σ.casesOn? c = none → σ.isAtom c = false → σ.axiomatized ci = false →
      σ.recPre? ci = some pre → 0 < lamArity pre → as.length = lamArity pre →
      as.length = vs.length →
      (∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → SrcEval σ C a w) →
      C (mkAppN (.const c us) vs.toArray)
        (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) →
      SrcEvalT Rule σ C (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v →
      SrcEvalT Rule σ C (mkAppN (.const c us) as.toArray) v
  | quotLift {c c' : Name} {us us' : List Level} {qv qv' : QuotVal}
      {α r β f h q α' r' a b v A : Expr} {x : Name} {bi : BinderInfo} :
      findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .lift →
      SrcEval σ C f (.lam x A b bi) → SrcEval σ C q (mkAppN (.const c' us') [α', r', a].toArray) →
      findDecl σ.decls c' = some (.quotInfo qv') → qv'.kind = .ctor →
      SrcEvalT Rule σ C (b.instantiate1' a) v →
      SrcEvalT Rule σ C (mkAppN (.const c us) [α, r, β, f, h, q].toArray) v
  | zeta {n : Name} {T val val' b v : Expr} {nd : Bool} : SrcEval σ C val val' →
      SrcEvalT Rule σ C (b.instantiate1' val') v → SrcEvalT Rule σ C (.letE n T val b nd) v
  | mdata {d : MData} {e v : Expr} : SrcEvalT Rule σ C e v → SrcEvalT Rule σ C (.mdata d e) v

/-- **A `SrcEvalT` run is a `SrcEvalD` run.** -/
theorem SrcEvalT.toD {Rule : Expr → Expr → List (Expr × Expr) → Prop} {σ : EvalEnv}
    {C : Expr → Expr → Prop} {e v : Expr} (h : SrcEvalT Rule σ C e v) : SrcEvalD Rule σ C e v := by
  induction h with
  | base h => exact SrcEval.toD h
  | head hr _ ih => exact .head hr ih
  | beta hns hf ha _ ih => exact .beta hns (SrcEval.toD hf) (SrcEval.toD ha) ih
  | casesIota hcs hlen hm hmv hcv halt _ _ ih =>
    exact .casesIota hcs hlen hm (SrcEval.toD hmv) hcv halt ih
  | casesLitZero hcs hnat hlen hm hmv halt _ ih =>
    exact .casesLitZero hcs hnat hlen hm (SrcEval.toD hmv) halt ih
  | casesLitSucc hcs hnat hlen hm hmv halt _ ih =>
    exact .casesLitSucc hcs hnat hlen hm (SrcEval.toD hmv) halt ih
  | casesProof hcs hlen hm hmv hat hl hz hcn hcv hnf hst hps hpi halt _ ih =>
    exact .casesProof hcs hlen hm (SrcEval.toD hmv) hat hl hz hcn hcv hnf hst hps hpi halt ih
  | delta hu _ ih => exact .delta hu ih
  | deltaRec hc hdef hco hat hax hrp hpos hlen hlen' hev hconv _ ih =>
    exact .deltaRec hc hdef hco hat hax hrp hpos hlen hlen'
      (fun i a w h1 h2 => SrcEval.toD (hev i a w h1 h2)) hconv ih
  | quotLift hc hk hf hq hc' hk' _ ih =>
    exact .quotLift hc hk (SrcEval.toD hf) (SrcEval.toD hq) hc' hk' ih
  | zeta hv _ ih => exact .zeta (SrcEval.toD hv) ih
  | mdata _ ih => exact .mdata ih

/-- **The simulation relation with a second λ□ environment**: every erasure of a typed
translation of `e` whose dependencies are in `lenv` evaluates in `lenvI` to an erasure of `v` whose
dependencies are in `lenv`. `ErasesDeps.eval` gives the result's dependencies for a run in `lenv`;
a run in `lenvI` must carry them. -/
def ErasesSim2 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) (lenv lenvI : GlobalDeclarations) (e v : Expr) : Prop :=
  ∀ {t : Metalean.Expr ζ lps.length 0} {tb : LBTerm}, TrM E B lps .nil [] e t →
    (∃ T, E[.nil] ⊢ t : T) → Erases E B lps σ .nil [] e tb → ErasesDeps E B σ lenv tb →
    ∃ vb, Erases E B lps σ .nil [] v vb ∧ ErasesDeps E B σ lenv vb ∧
      LBEval defaultFlags lenvI tb vb

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lps : List Name} {lenv lenvI : GlobalDeclarations}

/-- Every term is sound with respect to itself. -/
theorem sound_refl {e : Expr} : SrcDefeq.Sound E B lps e e :=
  fun he ht => ⟨_, he, ht⟩

/-- **The erasure to `□` in tail position**: an erasable term whose translation is
definitionally equal to its continuation's has an erasable continuation, whose simulation gives
the value's erasure that `□` evaluates to. -/
theorem tail_box {e X v : Expr} (hcont : SrcDefeq.Sound E B lps e X)
    (hbx : ErasableS E B lps .nil [] e) (ih : ErasesSim2 E B lps σ lenv lenvI X v) :
    ∃ vb, Erases E B lps σ .nil [] v vb ∧ ErasesDeps E B σ lenv vb ∧
      LBEval defaultFlags lenvI .box vb := by
  obtain ⟨t₀, htr, T₀, ht₀, hT₀⟩ := hbx
  obtain ⟨t', htr', hd⟩ := hcont htr ht₀
  exact ih htr' ⟨T₀, hd.right⟩ (.box ⟨t', htr', T₀, hd.right, hT₀⟩) .box

/-- `□` evaluates only to itself. -/
theorem lbEval_box_inv {fl : WcbvFlags} {L : GlobalDeclarations} {vb : LBTerm}
    (h : LBEval fl L .box vb) : vb = .box := by
  cases h; rfl

/-- **The case of the tail rule `beta`**, with the continuation's simulation in `lenvI`. -/
theorem erases_correct_betaT (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hmono : ∀ tb vb, LBEval defaultFlags lenv tb vb → LBEval defaultFlags lenvI tb vb)
    {f a a' b v A : Expr} {x : Name} {bi : BinderInfo} (hns : ¬ ShortSpine σ (.app f a))
    (hf : SrcEval σ (SrcConv E B lps) f (.lam x A b bi)) (ha : SrcEval σ (SrcConv E B lps) a a')
    (ihf : ErasesSim E B lps σ lenv f (.lam x A b bi)) (iha : ErasesSim E B lps σ lenv a a')
    (ihb : ErasesSim2 E B lps σ lenv lenvI (b.instantiate1' a') v) :
    ErasesSim2 E B lps σ lenv lenvI (.app f a) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hord := henv.metaOrderOK
  have hspine := (SrcDefeq.sound_of (lps := lps) henv hE hsub
    (SrcProof.proofSound henv hE hsub) hf).2
  have hnq : ∀ c us (bs : List Expr) (bb : MBinding ζ), f = mkAppN (.const c us) bs.toArray →
      B c = some bb → bb.isSpecial = true → (∀ η k, bb = .quot η k → k = .type) →
      (∀ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts) os,
        bb ≠ .recr η s os) → False := by
    intro c us bs bb hfe hbb hs hq hr
    subst hfe
    obtain ⟨-, vs, hv, -⟩ := hspine c us bs bb rfl hbb hs hq hr (SrcDefeq.spine_cond hns)
    have := congrArg Expr.getAppFn hv
    rw [SrcDefeq.getAppFn_mkAppN_const] at this
    cases this
  have hnc : ∀ c us cv, f.getAppFn = .const c us → findDecl σ.decls c ≠ some (.ctorInfo cv) := by
    intro c us cv hfn hc
    obtain ⟨ι, η, s, k, o, hB, -⟩ := henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hc)
    obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
    exact hnq c us bs _ rfl hB rfl (fun _ _ h => by cases h) fun _ _ _ _ h => by cases h
  rcases app_inv hns hnc her with
    ⟨rfl, hbx⟩ | ⟨tf, ta, rfl, herf, hera⟩
  · exact tail_box (SrcDefeq.case_beta henv hE hsub hns hf
      (SrcDefeq.sound_of henv hE hsub (SrcProof.proofSound henv hE hsub) hf)
      (SrcDefeq.sound_of henv hE hsub (SrcProof.proofSound henv hE hsub) ha).1 sound_refl).1 hbx ihb
  obtain ⟨f₀, a₀, hf₀, ha₀, rfl, ⟨F, hF⟩, ⟨A₁, hA₁⟩⟩ : ∃ f₀ a₀, TrM E B lps .nil [] f f₀ ∧
      TrM E B lps .nil [] a a₀ ∧ t = .app f₀ a₀ ∧ (∃ F, E[.nil] ⊢ f₀ : F) ∧
      ∃ A, E[.nil] ⊢ a₀ : A := by
    by_cases hsp : SpecialHead B f
    · obtain ⟨c, us, bb, hfn, hb, hs⟩ := hsp
      obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
      by_cases hq : ∃ η k, bb = .quot η k ∧ k ≠ .type
      · obtain ⟨η, k, rfl, hk⟩ := hq
        exact SrcDefeq.quot_app_tr henv hsub hb hk hf hns he ht
      · by_cases hr : ∃ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι))
            (s : Fin ι.nsorts) (os : List (List (List Nat))), bb = .recr η s os
        · obtain ⟨ι, η, s, os, rfl⟩ := hr
          exact SrcDefeq.rec_app_tr henv hsub hb hf hns he ht
        · exact (hnq c us bs bb rfl hb hs
            (fun η k h => Classical.byContradiction fun hk => hq ⟨η, k, h, hk⟩)
            fun ι η s os h => hr ⟨ι, η, s, os, h⟩).elim
    · exact TrM.wf_app hE hok hsp he ht
  cases hdeps with
  | app hdf hda =>
  obtain ⟨vf, hvf, hevf⟩ := ihf hf₀ ⟨F, hF⟩ herf hdf
  obtain ⟨va, hva, heva⟩ := iha ha₀ ⟨A₁, hA₁⟩ hera hda
  -- the typed translations of the λ and of the argument's value
  obtain ⟨tl, htl, hdl⟩ := SrcEval.defeq henv hE hsub hf₀ hF hf
  obtain ⟨ta', hta', hda'⟩ := SrcEval.defeq henv hE hsub ha₀ hA₁ ha
  obtain ⟨A₀, b₀, rfl, hA₀, hb₀⟩ := trM_lam_inv htl
  have h1 : E[.nil] ⊢ .app f₀ a₀ ≡ .app (.lam A₀ b₀) ta' : T :=
    DCong.defeq hE not_false (.app (.leaf hdl) (.leaf hda')) hok (DCong.CtxConv.refl hok) ht
  obtain ⟨X, Y, hl, hta'', -⟩ := h1.right.app_inv
  obtain ⟨T₀, -, hb₀T, hπ⟩ := hl.lam_inv
  have htaA : E[.nil] ⊢ ta' : A₀ := (TypeEq.forallE_inj hE hok hπ).1.conv hta''
  obtain ⟨u, hA₀u⟩ := htaA.regular
  obtain ⟨tb', htb', hdb'⟩ := TrM.inst hE hok hord hb₀ hta' htaA hb₀T
  have hval := SrcEval.value ha
  generalize hlv : Expr.lam x A b bi = lv at hvf
  cases hvf with
  | lam hA'' hAt hbody =>
    cases hlv
    obtain ⟨l, hl''⟩ := hAt
    have hAA : E[.nil] ⊢ A₀ ≡ _ : .sort u := trM_defeq hE hA₀ hA'' hA₀u hl''
    have hb₀T'' := Defeq.snocConv hAA hb₀T
    have hokA : E[Metalean.Ctx.nil.snoc _] ⊢ ok := .snoc hok ⟨l, hl''⟩
    have htb'' := InstPre.PreTr.recover hord (InstPre.PreTr.ofTrM hb₀) (InstPre.Thin.id _) hokA
      ⟨T₀, by rw [Metalean.Expr.rename_id]; exact hb₀T''⟩
    have hsubst := Erases.inst henv hE hok hsub hval hbody htb'' hb₀T'' hva hta'
      (Defeq.defeqDF hAA htaA) (closed0 hta' hva) fun _ => rfl
    have hdl' := ErasesDeps.eval hdf hevf
    cases hdl' with
    | lambda hdb =>
    obtain ⟨res, hres, hdres, hevres⟩ := ihb htb' ⟨_, hdb'.left⟩ hsubst
      (ErasesDeps.csubst (ErasesDeps.eval hda heva) hdb)
    exact ⟨res, hres, hdres, .beta (hmono _ _ hevf) (hmono _ _ heva) hevres⟩
  | box hbx =>
    subst hlv
    obtain ⟨t₁, htr₁, U, ht₁, hU⟩ := hbx
    have hlam : IsErasable E .nil (.lam A₀ b₀) :=
      RelInst.IsErasable.of_defeq (trM_defeq hE htr₁ htl ht₁ hl) hU
    obtain ⟨W, hW, hWe⟩ := IsErasable.inst hE htaA (IsErasable.lam_inv hE hok hlam)
    have hEb : IsErasable E .nil tb' :=
      RelInst.IsErasable.of_defeq (Defeq.retype hE hok hdb'.symm hW) hWe
    obtain ⟨vb, hvb, hdvb, hevb⟩ := ihb htb' ⟨_, hdb'.left⟩ (.box ⟨tb', htb', hEb⟩) .box
    obtain rfl : vb = .box := lbEval_box_inv hevb
    exact ⟨.box, hvb, hdvb, .box (hmono _ _ hevf) (hmono _ _ heva)⟩
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix =>
    exact absurd hlv (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | bvar | fvar | letE | app | const | fixVar | constFix | proj | litZero | litSucc | mdata =>
    cases hlv

/-- **Erasable fields applied to an alternative whose head is not a constant**: the erasure applies
the erased alternative to `□` for each field. The erasure is the application itself and evaluates
in every λ□ environment. -/
theorem appBoxN : ∀ {fs : List Lean.Expr} {fs₀ : List (Metalean.Expr ζ lps.length 0)},
    List.Forall₂ (TrM E B lps .nil []) fs fs₀ →
    (∀ f ∈ fs, SrcValue σ f ∧ ErasableS E B lps .nil [] f) →
    ∀ {F : Lean.Expr} {F' : LBTerm}, (fs ≠ [] → ∀ c us, F.getAppFn ≠ .const c us) →
    Erases E B lps σ .nil [] F F' → ErasesDeps E B σ lenv F' →
    Erases E B lps σ .nil [] (mkAppN F fs.toArray) (mkApps F' (List.replicate fs.length .box)) ∧
      ErasesDeps E B σ lenv (mkApps F' (List.replicate fs.length .box)) := by
  intro fs fs₀ hfs
  induction hfs with
  | nil =>
    intro _ F F' _ hF hdF
    exact ⟨by rw [mkAppN_eq_foldl]; exact hF, hdF⟩
  | @cons f f₀ fs fs₀ _ _ ih =>
    intro hfv F F' hnc hF hdF
    have hnc' : ∀ c us, F.getAppFn ≠ .const c us := hnc (List.cons_ne_nil _ _)
    have hsp : ¬ SpecialSpine σ (.app F f) := by
      rintro ⟨c, us, hfn, -⟩
      exact hnc' c us (by simpa [Expr.getAppFn] using hfn)
    obtain ⟨-, herf⟩ := hfv f (List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := ih (fun g hg => hfv g (List.mem_cons_of_mem _ hg))
      (F := .app F f) (F' := .app F' .box)
      (fun _ c us h => hnc' c us (by simpa [Expr.getAppFn] using h))
      (.app hsp hF (.box herf)) (.app hdF .box)
    exact ⟨by rw [mkAppN_cons]; exact h1, h2⟩

open Metalean in
/-- **The case of the tail rule `casesIota`**, with the continuation's simulation in `lenvI`. The
reduced erasure of a `casesOn`
is the alternative applied to `□`, which evaluates in every λ□ environment when the alternative's
head is not a constant (`hnc`; `appBoxN`). -/
theorem erases_correct_casesIotaT (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    (hmono : ∀ tb vb, LBEval defaultFlags lenv tb vb → LBEval defaultFlags lenvI tb vb)
    (hctor : ∀ iid i r, lookupCtor lenv iid i = some r → lookupCtor lenvI iid i = some r)
    {c : Name} {us : List Level} {iv : InductiveVal} {as fs : List Lean.Expr}
    {m mv alt v : Lean.Expr} {i : Nat}
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m) (hmv : SrcEval σ (SrcConv E B lps) m mv)
    (hcv : CtorValue σ iv.name mv i fs) (halt : as[casesMajor iv + 1 + i]? = some alt)
    (hnc : fs ≠ [] → ∀ c us, alt.getAppFn ≠ .const c us)
    (ihm : ErasesSim E B lps σ lenv m mv)
    (ihb : ∀ X, HeadBeta σ (SrcConv E B lps) (mkAppN alt fs.toArray) X →
      ErasesSim2 E B lps σ lenv lenvI X v) :
    ErasesSim2 E B lps σ lenv lenvI (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hivD := SimInd.casesOn?_ind hcs
  have hcont : SrcDefeq.Sound E B lps (mkAppN (.const c us) as.toArray) (mkAppN alt fs.toArray) :=
    (SrcDefeq.case_casesIota (us := us) henv hE hsub hcs hlen hm hcv halt
      (SrcDefeq.sound_of henv hE hsub (SrcProof.proofSound henv hE hsub) hmv).1 sound_refl).1
  -- the spine with the major's value: recursor form and ι form
  have hsnd : SrcDefeq.Sound E B lps m mv := fun he ht => SrcEval.defeq henv hE hsub he ht hmv
  obtain ⟨t₂, ht₂, hd2⟩ := SrcDefeq.major_congr henv hE hsub hcs hm hsnd he ht
  have hjlt : casesMajor iv < as.length := (List.getElem?_eq_some_iff.mp hm).1
  obtain ⟨ι, η, s, L, l', ps₀, ms, mins, is₀, m', hBT, hm', hredR, hlev, -, -⟩ :=
    SrcProof.casesOn_recr henv hE hsub hcs (by simp [hlen]) (List.getElem?_set_self hjlt) ht₂
  have hR := (WHRedS.defeq hE hok hredR hd2.right).right
  obtain ⟨-, hps₀, -, -, his₀, hmaj⟩ := Defeq.recr_typed hE hR
  have hj : casesMajor iv + 1 < as.length := by
    have := (List.getElem?_eq_some_iff.mp halt).1; omega
  obtain ⟨args, a, hsplit, hlen₂, hm₂, hrest⟩ := SrcDefeq.split_set mv hj
  have ht₂' := ht₂
  rw [hsplit] at ht₂'
  obtain ⟨alt₀, fs₀, halt₀, hfs₀, hredI⟩ := CasesWhred.casesOn_whred_spine henv hsub hcs (by omega)
    hm₂ hcv (by rw [hrest _ (by omega)]; exact halt) ht₂'
  have hI : ∃ T, E[.nil] ⊢ alt₀.appList fs₀ : T := ⟨T, (WHRedS.defeq hE hok hredI hd2.right).right⟩
  have hfields := fields_of_eval hmv hcv
  obtain ⟨cn, us', cv, ps, hC, hind, hcidx, hps, hfs, rfl⟩ := hcv
  have hlenC : (ps ++ fs).length = cv.numParams + cv.numFields := by simp [hps, hfs]
  obtain ⟨ι', η', s', c', ls, ps', fds, rfs, hBC, rfl⟩ := SimInd.ctorNode_tr henv hsub hC hlenC hm'
  rw [hind, hBT] at hBC
  cases hBC
  obtain ⟨hCi, hnpI⟩ := SimInd.ctor_block henv hsub hC (by rw [hind]; exact hivD)
  obtain ⟨ι₂, η₂, s₂, hB₂, -, -, hnc⟩ := henv.lookup_ind (SrcDefeq.findDecl_sub hsub hivD)
  rw [hBT] at hB₂
  cases hB₂
  have hnc' : iv.ctors.length = ι.nctors s := hnc
  have hipos : cv.cidx < iv.ctors.length := (List.getElem?_eq_some_iff.mp hCi).1
  rcases Erases.cases_inv hcs (by omega) her with ⟨rfl, hbx⟩ |
    ⟨pre, maj, alts, extra, iid, maj', brs, extra', rfl, hnr, hss, hid, hpre, halts, hmaj', hbrs,
      hcf, halt', hlex, -, rfl⟩ |
    ⟨pre, maj, alt₁, extra, cn, cv', alt', extra', rfl, hfe, hcn, hcv', -, hpre, halt₁, hlex, -,
      rfl⟩
  · exact tail_box hcont hbx (ihb _ .refl)
  · -- a λ□ `case`
    have hex : extra = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_append, List.length_singleton, hpre, casesArity, halts] at hlen
      omega
    subst hex
    obtain rfl : extra' = [] := List.eq_nil_of_length_eq_zero hlex.symm
    have hmaj'' : maj = m := by
      rw [← hpre, List.append_assoc, SimInd.get_major] at hm
      simpa using hm
    subst hmaj''
    cases hdeps with
    | case hidT hindT hdmaj hdbrs =>
    rw [SimInd.indIdOf_inj hbinj hidT hid] at hindT
    -- the major's erasure evaluates to an erasure of the constructor value
    obtain ⟨m₀, M, hm₀, hM⟩ := SimInd.casesOn_arg henv hsub hcs hm he ht
    obtain ⟨mb, hmb, hevmb⟩ := ihm hm₀ ⟨M, hM⟩ hmaj' hdmaj
    -- the inductive is not at level `0`
    have hnz : (E.get η).block.level{L} ≠ .zero := by
      intro hz
      by_cases h1 : iv.ctors.length = 1
      · have harS := harity iv ⟨_, (findDecl_eq_some hivD).1, rfl⟩
        obtain ⟨⟨n, u⟩, hau⟩ := Option.isSome_iff_exists.mp harS
        have hl₀ : casesSortLevel iv us = some (Pure.instLevel iv.levelParams
            (us.drop (us.length - iv.levelParams.length)) u) := by
          simp [casesSortLevel, hau]
        have hnz₀ : (Pure.instLevel iv.levelParams
            (us.drop (us.length - iv.levelParams.length)) u).isNeverZero = true := by
          cases hz' : (Pure.instLevel iv.levelParams
              (us.drop (us.length - iv.levelParams.length)) u).isNeverZero
          · exact absurd ⟨h1, _, hl₀, hz'⟩ hnr
          · rfl
        have := SimInd.isNeverZero_tr hnz₀ (hlev _ hl₀) (fun _ => 0)
        rw [hz, Metalean.Level.eval_zero] at this
        omega
      · have hind' := Defeq.indDF hps₀ his₀
        rw [hz] at hind'
        have hprf : IsProof E .nil (.ctor η s c' ls ps' fds rfs) := ⟨_, hmaj, hind'⟩
        have := (hss ι η s hBT .nil c' ls ps' fds rfs hE hok hprf).1
        omega
    rcases Erases.ctor_inv hC (by omega) (fun _ => rfl) hmb with ⟨rfl, hbx⟩ | ⟨iid', as', hid', rfl, hlen', hall⟩
    · exfalso
      obtain ⟨w, hw, Tw, hwT, hwA⟩ := hbx
      exact ind_not_erasable hE hmaj hnz
        (RelInst.IsErasable.of_defeq (SimCases.trM_defeq hE hw hm' hwT hmaj) hwA)
    rw [hind, hid] at hid'
    cases hid'
    have hnp : ¬ PropInductive E B cv.induct := fun hp =>
      SimInd.mkApps_construct_ne_box (Erases.ctorProp_box hC hp (by omega) (fun _ => rfl) hmb)
    obtain ⟨mib, ob, cb, hlk, hnpars, hnargs, hprop⟩ :=
      SimInd.lookupCtor_of henv hsub hC (by rw [hind]; exact hid) (by rw [hind]; exact hindT)
    have hpf : ob.propositional = false := by
      cases h : ob.propositional
      · rfl
      · exact absurd (hprop.mp h) hnp
    -- the alternative and its branch
    have halti : alts[cv.cidx]? = some alt := by
      have := SimInd.get_alt pre alts [] maj (j := cv.cidx) (by omega)
      rw [hpre, hcidx] at this
      rw [hcidx, ← this]
      simpa using halt
    obtain ⟨br, hbr⟩ : ∃ br, brs[cv.cidx]? = some br :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hk : ctorFields σ cn = some cv.numFields := by unfold ctorFields; rw [hC]
    obtain ⟨ns, tbr⟩ := br
    have halt'' := halt' _ cn alt _ _ hCi halti hbr hk
    -- the fields
    have hfs' : (as'.drop cv.numParams).length = fs.length := by simp; omega
    have hok' : List.Forall₂ (FieldOK E B lps σ (SrcConv E B lps)) fs (as'.drop cv.numParams) := by
      refine CasesWhred.forall₂_of_getElem? hfs'.symm fun j f f' hf hf' => ?_
      obtain ⟨hsv, hfx⟩ := hfields f (List.mem_of_getElem? hf)
      have hf'' : as'[cv.numParams + j]? = some f' := by
        rw [List.getElem?_drop] at hf'; exact hf'
      have hpf' : (ps ++ fs)[cv.numParams + j]? = some f := by
        rw [List.getElem?_append_right (by omega), hps, Nat.add_sub_cancel_left]; exact hf
      have herf := hall _ _ _ hpf' hf''
      obtain ⟨f₀, hf₀, hff₀⟩ := CasesWhred.forall₂_getElem? hfs₀ hf
      exact ⟨hsv, hfx, herf, SimCases.closed0 hff₀ herf⟩
    rw [← hfs] at halt''
    obtain ⟨X, tX, hXb, hXe, hXt, hXT⟩ := drive henv hE hsub hok' halt'' halt₀ hfs₀ hI
    have hdmb := ErasesDeps.eval hdmaj hevmb
    obtain ⟨-, hdargs⟩ := SimInd.deps_mkApps hdmb
    have hdX : ErasesDeps E B σ lenv (substl (as'.drop cv.numParams).reverse tbr) :=
      deps_substl (fun x hx => hdargs x (List.mem_of_mem_drop (List.mem_reverse.mp hx)))
        (hdbrs _ (List.mem_of_getElem? hbr))
    obtain ⟨vb, hvb, hdvb, hevb⟩ := ihb X hXb hXt hXT hXe hdX
    refine ⟨vb, hvb, hdvb, .iota (args := as') (cdecl := cb) rfl (hmono _ _ hevmb) ?_ hbr ?_ ?_ ?_⟩
    · show (lookupCtor lenvI iid cv.cidx).map _ = _
      rw [hctor _ _ _ hlk]
      simp [hpf, hnpars, hnpI]
    · rw [← hlen', hlenC, hnpI, hnargs]
    · rw [hnpI, hfs', erasesAlt_length halt'']
    · rw [hnpI]; exact hevb
  · -- the reduced form: the alternative applied to `□` for each field
    have hcn1 : iv.ctors.length = 1 := by rw [hcn]; rfl
    have hex : extra = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_append, List.length_singleton, hpre, casesArity, hcn1] at hlen
      omega
    subst hex
    obtain rfl : extra' = [] := List.eq_nil_of_length_eq_zero hlex.symm
    have hi0 : cv.cidx = 0 := by omega
    rw [hcn, hi0] at hCi
    cases hCi
    rw [hC] at hcv'
    cases hcv'
    have halt₁' : alt₁ = alt := by
      rw [hcidx.symm.trans hi0, Nat.add_zero, ← hpre] at halt
      simpa using halt
    subst halt₁'
    have hdalt : ErasesDeps E B σ lenv alt' := (SimInd.deps_mkApps hdeps).1
    have hfv : ∀ f ∈ fs, SrcValue σ f ∧ ErasableS E B lps .nil [] f := fun f hf =>
      ⟨(hfields f hf).1, fields_erasable henv hE hsub hC hps hfs hm' hmaj (hind ▸ hfe) f hf⟩
    obtain ⟨hG', hdG'⟩ := appBoxN hfs₀ hfv hnc halt₁ hdalt
    obtain ⟨tA, htA, hredA⟩ := TrM.apps halt₀ hfs₀
    obtain ⟨TI, hTI⟩ := hI
    have htAT := (WHRedS.defeq hE hok hredA hTI).right
    obtain ⟨vb, hvb, hdvb, hevb⟩ := ihb _ .refl htA ⟨_, htAT⟩ hG' hdG'
    refine ⟨vb, hvb, hdvb, ?_⟩
    rw [List.append_nil, ← hfs]
    exact hevb

open SimInd Metalean in
/-- **The case of the tail rule `casesLitZero`**, with the continuation's simulation in
`lenvI`. -/
theorem erases_correct_casesLitZeroT (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (hbinj : BlockNamesInj σ.decls)
    (hmono : ∀ tb vb, LBEval defaultFlags lenv tb vb → LBEval defaultFlags lenvI tb vb)
    (hctor : ∀ iid i r, lookupCtor lenv iid i = some r → lookupCtor lenvI iid i = some r)
    {c : Name} {us : List Level}
    {iv : InductiveVal} {as : List Expr} {m alt v : Expr}
    (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m) (hmv : SrcEval σ (SrcConv E B lps) m (.lit (.natVal 0)))
    (halt : as[casesMajor iv + 1]? = some alt)
    (ihm : ErasesSim E B lps σ lenv m (.lit (.natVal 0)))
    (ihalt : ErasesSim2 E B lps σ lenv lenvI alt v) :
    ErasesSim2 E B lps σ lenv lenvI (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hcont : SrcDefeq.Sound E B lps (mkAppN (.const c us) as.toArray) alt :=
    (SrcDefeq.case_casesLit (k := 0) (us := us) henv hE hsub hcs hnat hlen hm halt
      (SrcDefeq.sound_of henv hE hsub (SrcProof.proofSound henv hE hsub) hmv).1 sound_refl).1
  -- the Metalean `Nat`
  obtain ⟨m₀, M, hm₀, hM⟩ := casesOn_arg henv hsub hcs hm he ht
  obtain ⟨z₀, hz₀, hdz⟩ := SrcEval.defeq henv hE hsub hm₀ hM hmv
  obtain ⟨ηNat, hB, rfl⟩ := CasesWhred.trM_lit_inv hz₀
  have hivN := casesOn?_ind hcs
  rw [hnat] at hivN
  have hivP := SrcDefeq.findDecl_sub hsub hivN
  obtain ⟨ι', η', s', hB', hpI, -, hnc⟩ := henv.lookup_ind hivP
  rw [hB] at hB'
  cases hB'
  have hnc2 : iv.ctors.length = 2 := hnc
  have hnp0 : iv.numParams = 0 := hpI
  -- `Nat` is not a subsingleton in `Prop`
  have hnotProp : ∀ (hss : Subsingleton E B iv.name), PropInductive E B iv.name → False := by
    intro hss hP
    obtain ⟨ι', η', s', hB', hl⟩ := hP
    rw [hnat, hB] at hB'
    cases hB'
    have hz := hdz.right
    have hpr : IsProof E .nil (natLitM ηNat 0 : Metalean.Expr ζ lps.length 0) := by
      obtain ⟨_, _, _, -, -, -, hind, hT'⟩ := Defeq.ctor_inv hz
      have := hind.left
      rw [hl, Metalean.Level.inst_zero] at this
      exact ⟨_, hT'.conv hz, this⟩
    have := (hss natSig ηNat 0 (by rw [hnat]; exact hB) .nil 0 _ _ _ _ hE hok hpr).1
    exact absurd this (by decide)
  rcases Erases.cases_inv hcs (by omega) her with ⟨rfl, hbx⟩ |
    ⟨pre, maj, alts, extra, iid, maj', brs, extra', rfl, -, hss, hid, hpre, halts, hmaj, hbrs, hcf,
      halt', hlex, -, rfl⟩ |
    ⟨-, -, -, -, cn', -, -, -, -, -, hcn', -⟩
  · exact tail_box hcont hbx ihalt
  rotate_left
  · rw [hcn'] at hnc2; simp at hnc2
  have hex : extra = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp only [List.length_append, List.length_singleton, hpre, casesArity, halts] at hlen
    omega
  subst hex
  obtain rfl : extra' = [] := List.eq_nil_of_length_eq_zero hlex.symm
  have hmaj' : maj = m := by
    rw [← hpre, List.append_assoc, get_major] at hm
    simpa using hm
  subst hmaj'
  cases hdeps with
  | case hidT hindT hdmaj hdbrs =>
  rw [indIdOf_inj hbinj hidT hid] at hindT
  rw [hnat] at hid hindT hss
  -- the major
  obtain ⟨mb, hmb, hevmb⟩ := ihm hm₀ ⟨M, hM⟩ hmaj hdmaj
  obtain ⟨mib, ob, cb, hlk, hnpars, hnargs, hprop⟩ := lookupCtor_ind henv hsub hB hid hindT 0
  have hpf : ob.propositional = false := by
    cases h : ob.propositional
    · rfl
    · exact (hnotProp (by rw [hnat]; exact hss) (by rw [hnat]; exact hprop.mp h)).elim
  have hmbz : mb = .construct iid 0 [] := by
    generalize hx : Expr.lit (.natVal 0) = x at hmb
    cases hmb with
    | litZero hid' => rw [hid] at hid'; cases hid'; rfl
    | box hb =>
      subst hx
      obtain ⟨w, hw, hwE⟩ := hb
      obtain ⟨ηN, hBN, rfl⟩ := CasesWhred.trM_lit_inv hw
      rw [hB] at hBN
      cases hBN
      obtain ⟨hpr, hl⟩ := ctor_isProof hE hok hwE
      have := (hss natSig ηNat 0 hB .nil 0 _ _ _ _ hE hok hpr).1
      exact absurd this (by decide)
    | litSucc => cases hx
    | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix =>
      exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | bvar | fvar | lam | letE | app | const | fixVar | constFix | proj | mdata => cases hx
  subst hmbz
  -- the first alternative, under no field binder
  have halt0 : alts[0]? = some alt := by
    have := get_alt pre alts [] maj (j := 0) (by omega)
    rw [hpre, Nat.add_zero] at this
    rw [← this]
    exact halt
  obtain ⟨cn0, hcn0⟩ : ∃ cn0, iv.ctors[0]? = some cn0 :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨cv0, hcn0', hcP0, hnf0, -⟩ := ind_ctor henv hB hivP (0 : Fin 2)
  change iv.ctors[0]? = _ at hcn0'
  rw [hcn0] at hcn0'
  cases hcn0'
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (hcf 0 _ hcn0)
  have hk0 : k = 0 := by
    unfold ctorFields at hk
    split at hk
    · rename_i cv' hcv'
      rw [SrcDefeq.findDecl_sub hsub hcv', Option.some.injEq] at hcP0
      cases hcP0
      cases hk
      exact hnf0
    · cases hk
  subst hk0
  obtain ⟨br, hbr⟩ : ∃ br, brs[0]? = some br := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨ns, tbr⟩ := br
  obtain ⟨rfl, herb⟩ := ErasesAlt.zero_inv (halt' 0 _ _ _ _ hcn0 halt0 hbr hk)
  obtain ⟨a₀, A, ha₀, hA⟩ := casesOn_arg henv hsub hcs halt he ht
  obtain ⟨vb, hvb, hdvb, hevb⟩ := ihalt ha₀ ⟨A, hA⟩ herb (hdbrs _ (List.mem_of_getElem? hbr))
  change lookupCtor lenv _ 0 = _ at hlk
  refine ⟨vb, hvb, hdvb, .iota (args := []) (cdecl := cb) rfl (hmono _ _ hevmb) ?_ hbr ?_ (by simp)
    (by simpa [iotaRed, substl] using hevb)⟩
  · show (lookupCtor lenvI iid 0).map _ = _
    rw [hctor _ _ _ hlk]
    simp [hpf, hnpars, hnp0]
  · simp [hnargs, hnp0]

open SimInd SimIota Metalean in
/-- **The case of the tail rule `casesLitSucc`**, with the continuation's simulation in
`lenvI`. -/
theorem erases_correct_casesLitSuccT (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (hbinj : BlockNamesInj σ.decls)
    (hmono : ∀ tb vb, LBEval defaultFlags lenv tb vb → LBEval defaultFlags lenvI tb vb)
    (hctor : ∀ iid i r, lookupCtor lenv iid i = some r → lookupCtor lenvI iid i = some r)
    {c : Name} {us : List Level}
    {iv : InductiveVal} {as : List Lean.Expr} {m alt v : Lean.Expr} {k : Nat}
    (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m)
    (hmv : SrcEval σ (SrcConv E B lps) m (.lit (.natVal (k + 1))))
    (halt : as[casesMajor iv + 2]? = some alt)
    (ihm : ErasesSim E B lps σ lenv m (.lit (.natVal (k + 1))))
    (ihb : ∀ X, HeadBeta σ (SrcConv E B lps) (.app alt (.lit (.natVal k))) X →
      ErasesSim2 E B lps σ lenv lenvI X v) :
    ErasesSim2 E B lps σ lenv lenvI (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hcont : SrcDefeq.Sound E B lps (mkAppN (.const c us) as.toArray)
      (.app alt (.lit (.natVal k))) :=
    (SrcDefeq.case_casesLit (k := k + 1) (us := us) henv hE hsub hcs hnat hlen hm
      (by rw [show casesMajor iv + 1 + min (k + 1) 1 = casesMajor iv + 2 by omega]; exact halt)
      (SrcDefeq.sound_of henv hE hsub (SrcProof.proofSound henv hE hsub) hmv).1 sound_refl).1
  -- the Metalean `Nat`
  obtain ⟨m₀, M, hm₀, hM⟩ := SimInd.casesOn_arg henv hsub hcs hm he ht
  obtain ⟨z₀, hz₀, hdz⟩ := SrcEval.defeq henv hE hsub hm₀ hM hmv
  obtain ⟨ηNat, hB, rfl⟩ := CasesWhred.trM_lit_inv hz₀
  have hivN := SimInd.casesOn?_ind hcs
  rw [hnat] at hivN
  have hivP := SrcDefeq.findDecl_sub hsub hivN
  obtain ⟨ι', η', s', hB', hpI, -, hnc⟩ := henv.lookup_ind hivP
  rw [hB] at hB'
  cases hB'
  have hnc2 : iv.ctors.length = 2 := hnc
  have hnp0 : iv.numParams = 0 := hpI
  -- a successor literal is no proof of a subsingleton `Nat`
  have hnotProof : Subsingleton E B iv.name →
      ¬ IsProof E .nil (natLitM ηNat (k + 1) : Metalean.Expr ζ lps.length 0) := by
    intro hss hpr
    exact absurd (hss natSig ηNat 0 (by rw [hnat]; exact hB) .nil 1 _ _ _ _ hE hok hpr).1
      (by decide)
  -- the ι form with the major's value
  have hsnd : SrcDefeq.Sound E B lps m (.lit (.natVal (k + 1))) :=
    fun he ht => SrcEval.defeq henv hE hsub he ht hmv
  obtain ⟨t₂, ht₂, hd2⟩ := SrcDefeq.major_congr henv hE hsub hcs hm hsnd he ht
  have hj : casesMajor iv + 1 < as.length := by
    have := (List.getElem?_eq_some_iff.mp halt).1; omega
  obtain ⟨args, a, hsplit, hlen₂, hm₂, hrest⟩ := SrcDefeq.split_set (.lit (.natVal (k + 1))) hj
  rw [hsplit] at ht₂
  obtain ⟨alt₁, alt₀, fs₀, halt₁, halt₀, hfs₀, hredI⟩ :=
    CasesWhred.casesOnLit_whred_spine henv hsub hcs hnat (by omega) hm₂ ht₂
  rw [hrest _ (by omega), show casesMajor iv + 1 + min (k + 1) 1 = casesMajor iv + 2 by omega,
    halt, Option.some.injEq] at halt₁
  subst halt₁
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hfs₀
  have hI : ∃ T, E[.nil] ⊢ alt₀.appList fs₀ : T := ⟨T, (WHRedS.defeq hE hok hredI hd2.right).right⟩
  rcases Erases.cases_inv hcs (by omega) her with ⟨rfl, hbx⟩ |
    ⟨pre, maj, alts, extra, iid, maj', brs, extra', rfl, -, hss, hid, hpre, halts, hmaj, hbrs, hcf,
      halt', hlex, -, rfl⟩ |
    ⟨-, -, -, -, cn', -, -, -, -, -, hcn', -⟩
  · exact tail_box hcont hbx (ihb _ .refl)
  rotate_left
  · rw [hcn'] at hnc2; simp at hnc2
  have hex : extra = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp only [List.length_append, List.length_singleton, hpre, casesArity, halts] at hlen
    omega
  subst hex
  obtain rfl : extra' = [] := List.eq_nil_of_length_eq_zero hlex.symm
  have hmaj' : maj = m := by
    rw [← hpre, List.append_assoc, SimInd.get_major] at hm
    simpa using hm
  subst hmaj'
  cases hdeps with
  | case hidT hindT hdmaj hdbrs =>
  rw [SimInd.indIdOf_inj hbinj hidT hid] at hindT
  rw [hnat] at hid hindT
  -- the major
  obtain ⟨mb, hmb, hevmb⟩ := ihm hm₀ ⟨M, hM⟩ hmaj hdmaj
  obtain ⟨mib, ob, cb, hlk, hnpars, hnargs, hprop⟩ :=
    SimInd.lookupCtor_ind henv hsub hB hid hindT 1
  have hpf : ob.propositional = false := by
    cases h : ob.propositional
    · rfl
    · obtain ⟨ι', η', s', hB', hl⟩ := hprop.mp h
      rw [hB] at hB'
      cases hB'
      have hz := hdz.right
      simp only [natLitM] at hz
      obtain ⟨_, _, _, -, -, -, hind, hT'⟩ := Defeq.ctor_inv hz
      have := hind.left
      rw [hl, Metalean.Level.inst_zero] at this
      exact (hnotProof hss ⟨_, hT'.conv hz, this⟩).elim
  obtain ⟨tk, rfl, hetk⟩ : ∃ tk, mb = .app (.construct iid 1 []) tk ∧
      Erases E B lps σ .nil [] (.lit (.natVal k)) tk := by
    generalize hx : Expr.lit (.natVal (k + 1)) = x at hmb
    cases hmb with
    | litSucc hid' h' => cases hx; rw [hid] at hid'; cases hid'; exact ⟨_, rfl, h'⟩
    | box hb =>
      subst hx
      obtain ⟨w, hw, hwE⟩ := hb
      obtain ⟨ηN, hBN, rfl⟩ := CasesWhred.trM_lit_inv hw
      rw [hB] at hBN
      cases hBN
      exact (hnotProof hss (SimInd.ctor_isProof hE hok hwE).1).elim
    | litZero => cases hx
    | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix =>
      exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | bvar | fvar | lam | letE | app | const | fixVar | constFix | proj | mdata => cases hx
  -- the second alternative, under one field binder
  have halt1 : alts[1]? = some alt := by
    have := SimInd.get_alt pre alts [] maj (j := 1) (by omega)
    rw [hpre, show casesMajor iv + 1 + 1 = casesMajor iv + 2 by omega] at this
    rw [← this]
    simpa using halt
  obtain ⟨cv1, hcn1, hcP1, hnf1, -⟩ := SimInd.ind_ctor henv hB hivP (1 : Fin 2)
  change iv.ctors[1]? = _ at hcn1
  obtain ⟨n1, hn1⟩ := Option.isSome_iff_exists.mp (hcf 1 _ hcn1)
  have hn1' : n1 = 1 := by
    unfold ctorFields at hn1
    split at hn1
    · rename_i cv' hcv'
      rw [SrcDefeq.findDecl_sub hsub hcv', Option.some.injEq] at hcP1
      cases hcP1
      cases hn1
      exact hnf1
    · cases hn1
  subst hn1'
  obtain ⟨br, hbr⟩ : ∃ br, brs[1]? = some br := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨ns, tbr⟩ := br
  have halt'' := halt' 1 _ _ _ _ hcn1 halt1 hbr hn1
  obtain ⟨f₀, -, hf₀⟩ := CasesWhred.forall₂_getElem? hfs₀ (i := 0) rfl
  have hcl := SimCases.closed0 hf₀ hetk
  have hok' : List.Forall₂ (FieldOK E B lps σ (SrcConv E B lps)) [.lit (.natVal k)] [tk] :=
    .cons ⟨.lit, fixed_lit, hetk, hcl⟩ .nil
  obtain ⟨X, tX, hXb, hXe, hXt, hXT⟩ := drive henv hE hsub hok' halt'' halt₀ hfs₀ hI
  rw [mkAppN_single] at hXb
  have hdmb := ErasesDeps.eval hdmaj hevmb
  cases hdmb with
  | app _ hdtk =>
  obtain ⟨vb, hvb, hdvb, hevb⟩ := ihb X hXb hXt hXT hXe
    (deps_substl (by simpa using hdtk) (hdbrs _ (List.mem_of_getElem? hbr)))
  change lookupCtor lenv _ 1 = _ at hlk
  refine ⟨vb, hvb, hdvb, .iota (args := [tk]) (cdecl := cb) rfl (hmono _ _ hevmb) ?_ hbr ?_ ?_
    (by simpa [iotaRed, hnp0] using hevb)⟩
  · show (lookupCtor lenvI iid 1).map _ = _
    rw [hctor _ _ _ hlk]
    simp [hpf, hnpars, hnp0]
  · simp [hnargs, hnp0]
  · simp [hnp0, erasesAlt_length halt'']

/-- **The case of the tail rule `zeta`**, with the continuation's simulation in `lenvI`. -/
theorem erases_correct_zetaT (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hmono : ∀ tb vb, LBEval defaultFlags lenv tb vb → LBEval defaultFlags lenvI tb vb)
    {x : Name} {Ty val val' b v : Expr} {nd : Bool} (hv : SrcEval σ (SrcConv E B lps) val val')
    (ihv : ErasesSim E B lps σ lenv val val')
    (ihb : ErasesSim2 E B lps σ lenv lenvI (b.instantiate1' val') v) :
    ErasesSim2 E B lps σ lenv lenvI (.letE x Ty val b nd) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hord := henv.metaOrderOK
  have hcont : SrcDefeq.Sound E B lps (.letE x Ty val b nd) (b.instantiate1' val') :=
    (SrcDefeq.case_zeta (σ := σ) henv hE
      (SrcDefeq.sound_of henv hE hsub (SrcProof.proofSound henv hE hsub) hv).1 sound_refl).1
  -- the translation of the substituted body (as `SrcDefeq.case_zeta`)
  obtain ⟨tv, htv, ⟨V, htvV⟩, tb₁, htb₁, hTb₁, b₂, hb₂, ⟨U₂, hb₂T⟩⟩ :
      ∃ tv, TrM E B lps .nil [] val' tv ∧ (∃ V, E[.nil] ⊢ tv : V) ∧
        ∃ tb₁, TrM E B lps .nil [] (b.instantiate1' val') tb₁ ∧
        (∃ U, E[.nil] ⊢ tb₁ : U) ∧ ∃ b₂, TrM E B lps .nil [(none, .vlet tv)] b b₂ ∧
          ∃ U, E[.nil] ⊢ b₂ : U := by
    generalize hx : Expr.letE x Ty val b nd = y at he
    cases he with
    | letE _ hv' hb' =>
      cases hx
      obtain ⟨r, -, hvT, hbr, -⟩ := ht.letE_inv
      rw [Metalean.Expr.inst_wk] at hbr
      obtain ⟨tv, htv, hdv⟩ := SrcEval.defeq henv hE hsub hv' hvT hv
      have hL := SrcDefeq.LocRel.cons (Γ₁ := .nil) (Γ₂ := .nil) SrcDefeq.LocRel.nil (.leaf hdv)
      obtain ⟨b₂, hb₂, hcb⟩ := SrcDefeq.PreTr.replace (InstPre.PreTr.ofTrM hb') hL
      have hd1 := DCong.defeq hE not_false hcb hok (DCong.CtxConv.refl hok) hbr
      have hb₂' := InstPre.PreTr.recover hord hb₂ (InstPre.Thin.id _) hok
        ⟨r, by rw [Metalean.Expr.rename_id]; exact hd1.right⟩
      obtain ⟨tb₁, htb₁, hdb⟩ := TrM.inst_let hE hok hord hb₂' htv hd1.right
      exact ⟨tv, htv, ⟨_, hdv.right⟩, tb₁, htb₁, ⟨_, hdb.left⟩, b₂, hb₂', ⟨_, hd1.right⟩⟩
    | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | _ => cases hx
  generalize hx : Expr.letE x Ty val b nd = y at her
  cases her with
  | box hbx => subst hx; exact tail_box hcont hbx ihb
  | letE hv₀ hv₀T herv herb =>
    cases hx
    obtain ⟨T₀, hT₀⟩ := hv₀T
    cases hdeps with
    | letIn hdv hdb =>
    obtain ⟨vv, hvv, hevv⟩ := ihv hv₀ ⟨T₀, hT₀⟩ herv hdv
    obtain ⟨tv', htv', hdv'⟩ := SrcEval.defeq henv hE hsub hv₀ hT₀ hv
    have hv₀tv :=
      SrcDefeq.dtrans hE hdv' (trM_defeq hE htv' htv hdv'.right htvV)
    have hsubst := SimCases.inst_let henv hE hsub (SrcEval.value hv) herb hb₂ hb₂T hv₀tv htv hvv
    obtain ⟨res, hres, hdres, hevres⟩ := ihb htb₁ hTb₁ hsubst
      (ErasesDeps.csubst (ErasesDeps.eval hdv hevv) hdb)
    exact ⟨res, hres, hdres, .zeta (hmono _ _ hevv) hevres⟩
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix =>
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | bvar | fvar | lam | app | const | fixVar | constFix | proj | litZero | litSucc | mdata =>
    cases hx

open SimCases Metalean in
/-- **The case of the tail rule `delta`**, with the continuation's simulation in `lenvI` (the
constant's λ□ declaration, a body, is in `lenvI` by `hmonoC`). -/
theorem erases_correct_deltaT (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hinj : KernameInj σ.decls)
    (hmonoC : ∀ c d, lookupConst lenv c = some d → d.cst_body.isSome → lookupConst lenvI c = some d)
    {c : Name} {us : List Level} {ci : ConstantInfo} {body v : Expr}
    (hu : σ.unfold? c = some (ci, body))
    (ih : ErasesSim2 E B lps σ lenv lenvI (Pure.instLevels ci.levelParams us body) v) :
    ErasesSim2 E B lps σ lenv lenvI (.const c us) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hcont : SrcDefeq.Sound E B lps (.const c us) (Pure.instLevels ci.levelParams us body) :=
    (SrcDefeq.case_delta (σ := σ) henv hE hsub hu sound_refl).1
  obtain ⟨b', hb', hred⟩ := ProgEnv.unfold henv hsub hu he
  have hd := WHRed.defeq hE hred hok ht
  obtain ⟨hfd, hax, -, hrp⟩ := unfold?_spec hu
  obtain ⟨dv, η, ls, rfl, rfl, -, hls, hval, -⟩ := henv.unfold_delta hsub hu he
  rcases const_inv (fun _ => rfl) hu her with rfl | ⟨rfl, hbx⟩
  · generalize hk : toKername c = kn at hdeps
    cases hdeps with
    | @const c' ci' cb hfd₂ hl hdecl hbody =>
      cases hinj c c' (by rw [hfd]; rfl) (by rw [hfd₂]; rfl) hk
      rw [hfd] at hfd₂
      cases hfd₂
      simp only [ErasesDecl, ConstantInfo.value?] at hdecl
      rcases hdecl with ⟨hax', -⟩ | ⟨-, -, b'', hcb, herb⟩ | ⟨-, pre, -, -, -, hpre, -⟩
      · rw [hax] at hax'; cases hax'
      · obtain ⟨res, hres, hdres, hevres⟩ := ih hb' ⟨_, hd.right⟩
          (Erases.instLevels henv hE hsub hls hval herb) (hbody b'' hcb)
        exact ⟨res, hres, hdres, .delta (hmonoC _ _ hl (by rw [hcb]; rfl)) hcb hevres⟩
      · rw [hrp] at hpre; cases hpre
  · exact tail_box hcont hbx ih

open SimRecPre TrApps in
/-- **The simulation of the fixpoint's unfolding with the λ□ run in a second environment**: the
head's and the
result's runs in `lenvI`, the arguments' runs in `lenv` (carried to `lenvI` by `hmono`), the
continuation's simulation `ErasesSim2`. -/
theorem unfold_sim2 (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hmono : ∀ tb vb, LBEval defaultFlags lenv tb vb → LBEval defaultFlags lenvI tb vb)
    {c : Name} {d : DefinitionVal} {us : List Level} {pre v : Expr} {as vs : List Expr}
    {as'' : List LBTerm} {x : FVarId} {b : LBTerm} {t₁ : Metalean.Expr ζ lps.length 0}
    {hd : LBTerm}
    (hc : findDecl σ.decls c = some (.defnInfo d)) (hco : σ.casesOn? c = none)
    (hat : σ.isAtom c = false) (hax : σ.axiomatized (.defnInfo d) = false)
    (hrp : σ.recPre? (.defnInfo d) = some pre) (hpos : 0 < lamArity pre)
    (hca : ConstAt c (d.levelParams.map .param) pre)
    (hp : ∃ p : Metalean.Expr ζ d.levelParams.length 0, TrM E B d.levelParams .nil [] pre p)
    (ht₁ : TrM E B lps .nil [] (.const c us) t₁)
    (hbody : Erases E B lps σ .nil [(some x, .vfix t₁)] (Pure.instLevels d.levelParams us pre) b)
    (hcl : closedn 1 (toBvar x 0 b) = true) (hfv : ∀ y, hasFVar y (toBvar x 0 b) = false)
    (hhd : LBEval defaultFlags lenvI hd (.fix [⟨fixDefName c, toBvar x 0 b, 0⟩] 0))
    (hdF : ErasesDeps E B σ lenv (.fix [⟨fixDefName c, toBvar x 0 b, 0⟩] 0))
    (hne : as ≠ []) (hlen' : as.length = vs.length) (hlen'' : as.length = as''.length)
    (harg : ∀ (i : Nat) a w a', as[i]? = some a → vs[i]? = some w → as''[i]? = some a' →
      ∃ z, Erases E B lps σ .nil [] w z ∧ LBEval defaultFlags lenv a' z)
    (hdas : ∀ a' ∈ as'', ErasesDeps E B σ lenv a')
    {t₃ T₃ : Metalean.Expr ζ lps.length 0}
    (ht₃ : TrM E B lps .nil [] (mkAppN (Pure.instLevels d.levelParams us pre) vs.toArray) t₃)
    (hT₃ : E[.nil] ⊢ t₃ : T₃)
    (ihb : ErasesSim2 E B lps σ lenv lenvI
      (mkAppN (Pure.instLevels d.levelParams us pre) vs.toArray) v) :
    ∃ vb, Erases E B lps σ .nil [] v vb ∧ ErasesDeps E B σ lenv vb ∧
      LBEval defaultFlags lenvI (mkApps hd as'') vb := by
  obtain ⟨η, hB, -⟩ := henv.lookup_def (SrcDefeq.findDecl_sub hsub hc)
  obtain ⟨ls₁, rfl, hls⟩ := SrcDefeq.trM_const_inv' hB ht₁
  obtain ⟨p, hpT⟩ := hp
  have hmem := (findDecl_eq_some (SrcDefeq.findDecl_sub hsub hc)).1
  have hnd : d.levelParams.Nodup := henv.levelParams_nodup hmem
  have hlu : us.length = d.levelParams.length :=
    RelLevels.TrM.lvlOK henv hE hsub ht₁ _ hc (.inr (.inl ⟨_, rfl⟩))
  -- the body with the fixpoint substituted for the fix variable
  set F : LBTerm := .fix [⟨fixDefName c, toBvar x 0 b, 0⟩] 0 with hFdef
  have hcF : ∀ {n : Nat} (Γ : Metalean.Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n),
      Erases E B lps σ Γ Δ (.const c us) F := fun _ _ =>
    .constFix hc rfl hco hat hax hrp hca ⟨p, hpT⟩ (.const hB hls) hbody hcl hfv
  have hfvpre : FVarsIn (fun _ => False) pre :=
    AbsFV.FVarsIn.mono (fun _ h => by simp [MLCtx.findF] at h) hpT.fvarsIn
  have he' : FVarsIn (· ≠ x) (Pure.instLevels d.levelParams us pre) :=
    AbsFV.FVarsIn_instLevels _ _ (AbsFV.FVarsIn.mono (fun _ h => h.elim) hfvpre)
  have htp : TrM E B lps .nil [(some x, .vfix (.const η ls₁))]
      (Pure.instLevels d.levelParams us pre) (p{ls₁}) := by
    have := TrM.instL hls hpT
    exact TrM.dropF (by simpa [MLCtx.instL] using this) (drop_nil x _) he'
  have hcl0 : closedn 0 b = true := by simpa using Erases.closed htp hbody
  have hFcl : closedn 0 F = true := by simp [hFdef, closedn, closednD, hcl]
  have hx : MLCtx.findFix ([(some x, .vfix (.const η ls₁))] : MLCtx ζ lps.length 0) x =
      some (.const η ls₁) := by
    simp [MLCtx.findFix, MLDecl.fixVal?, (fvarId_beq_iff x x).mpr rfl]
  have hsubst := Erases.fixSubst hFcl (fun c ci h => (AbsFV.closed_types henv hsub c ci h).2)
    (fun Γ Δ c' us' h => TrM.const_head henv hB h) hcF hbody hx (drop_single x _)
    he' (ConstAt_instLevels hnd hlu hca) hcl0
  -- the arguments' values
  have hstep : ∀ i, i < as.length → ∃ z, ∀ a w a', as[i]? = some a → vs[i]? = some w →
      as''[i]? = some a' → Erases E B lps σ .nil [] w z ∧ LBEval defaultFlags lenv a' z := by
    intro i hi
    have ha : as[i]? = some as[i] := List.getElem?_eq_getElem hi
    have hw : vs[i]? = some vs[i] := List.getElem?_eq_getElem (by omega)
    have ha' : as''[i]? = some as''[i] := List.getElem?_eq_getElem (by omega)
    obtain ⟨z, hz⟩ := harg i _ _ _ ha hw ha'
    refine ⟨z, fun a w a' h1 h2 h3 => ?_⟩
    rw [ha] at h1; rw [hw] at h2; rw [ha'] at h3
    cases h1; cases h2; cases h3
    exact hz
  obtain ⟨avs, havs, havsR⟩ := SimInd.choose_list hstep
  have hget : ∀ (i : Nat) z, avs[i]? = some z → ∃ w a', vs[i]? = some w ∧ as''[i]? = some a' ∧
      Erases E B lps σ .nil [] w z ∧ LBEval defaultFlags lenv a' z := by
    intro i z hz
    have hi : i < as.length := by rw [← havs]; exact (List.getElem?_eq_some_iff.mp hz).1
    exact ⟨vs[i], as''[i], List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega),
      havsR i z hz _ _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (by omega))
        (List.getElem?_eq_getElem (by omega))⟩
  have hvs : List.Forall₂ (Erases E B lps σ .nil []) vs avs :=
    CasesWhred.forall₂_of_getElem? (by omega) fun i w z hw hz => by
      obtain ⟨w', a', hw', -, he, -⟩ := hget i z hz
      rw [hw] at hw'; cases hw'; exact he
  have hev : List.Forall₂ (fun a' z => LBEval defaultFlags lenv a' z ∧ LBFixed z) as'' avs :=
    CasesWhred.forall₂_of_getElem? (by omega) fun i a' z ha' hz => by
      obtain ⟨-, a'', -, ha'', -, hev⟩ := hget i z hz
      rw [ha'] at ha''; cases ha''; exact ⟨hev, RecEval.LBEval.fixed hev⟩
  -- the erasure of the unfolded spine and its dependencies
  obtain ⟨nm, A, bd, bi, hlam⟩ := lam_of_lamArity hpos
  have hfn : ∀ c' us', (Pure.instLevels d.levelParams us pre).getAppFn ≠ .const c' us' := by
    intro c' us' h
    rw [hlam] at h
    cases h
  have herb := erases_apps hvs hfn hsubst
  have hdbody : ErasesDeps E B σ lenv (toBvar x 0 b) := by
    have hdF' : ErasesDeps E B σ lenv (.fix [⟨fixDefName c, toBvar x 0 b, 0⟩] 0) := hdF
    cases hdF' with
    | fix h => exact h _ (List.mem_singleton_self _)
  have hdeps : ErasesDeps E B σ lenv (mkApps (csubst F 0 (toBvar x 0 b)) avs) := by
    refine ErasesDeps.mkApps_iff.2 ⟨ErasesDeps.csubst hdF hdbody, fun z hz => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    obtain ⟨-, a', -, ha', -, hev⟩ := hget i _ (List.getElem?_eq_getElem hi)
    exact ErasesDeps.eval (hdas a' (List.mem_of_getElem? ha')) hev
  obtain ⟨vb, hvb, hdvb, hevb⟩ := ihb ht₃ ⟨T₃, hT₃⟩ herb hdeps
  refine ⟨vb, hvb, hdvb, ?_⟩
  -- λ□: `eval_fix` at the first argument, then the arguments replaced by their values
  obtain ⟨av₁, rest, rfl⟩ : ∃ av₁ rest, avs = av₁ :: rest := by
    cases avs with
    | nil => cases as with
      | nil => exact absurd rfl hne
      | cons => simp at havs
    | cons av₁ rest => exact ⟨av₁, rest, rfl⟩
  obtain ⟨a₁, rest'', rfl, -⟩ : ∃ a₁ rest'', as'' = a₁ :: rest'' ∧ True := by
    cases as'' with
    | nil => cases hev
    | cons a₁ rest'' => exact ⟨a₁, rest'', rfl, trivial⟩
  have hevI : List.Forall₂ (fun a' z => LBEval defaultFlags lenvI a' z ∧ LBFixed z)
      (a₁ :: rest'') (av₁ :: rest) := List.Forall₂.imp (fun _ _ h => ⟨hmono _ _ h.1, h.2⟩) hev
  obtain ⟨⟨hev₁, -⟩, -⟩ := List.forall₂_cons.1 hevI
  have hfix : ∀ f', LBEval defaultFlags lenvI (.app (csubst F 0 (toBvar x 0 b)) av₁) f' →
      LBEval defaultFlags lenvI (.app hd av₁) f' := fun f' h =>
    LBEval.fix (argsv := []) rfl hhd (RecEval.LBEval.self hev₁) rfl h
  have h1 := RecEval.eval_mkApps_head hfix rest vb hevb
  exact RecEval.eval_args_replace hevI [] vb h1

open SimRecPre TrApps in
/-- **The case of the tail rule `deltaRec`**, with the continuation's simulation in `lenvI` (the unfolding by `unfold_sim2`, and for an erasure to `□` the continuation's
simulation through `tail_box`, the term being definitionally equal to the pre-definition's
application by the conversion premise, `SrcDefeq.case_deltaRec`). -/
theorem erases_correct_deltaRecT (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (hinj : KernameInj σ.decls)
    (hmono : ∀ tb vb, LBEval defaultFlags lenv tb vb → LBEval defaultFlags lenvI tb vb)
    {c : Name} {ci : ConstantInfo} {us : List Level} {pre v : Expr} {as vs : List Expr}
    (hc : findDecl σ.decls c = some ci) (hdef : ci.isDefinition = true)
    (hco : σ.casesOn? c = none) (hat : σ.isAtom c = false) (hax : σ.axiomatized ci = false)
    (hrp : σ.recPre? ci = some pre) (hpos : 0 < lamArity pre) (hlen : as.length = lamArity pre)
    (hlen' : as.length = vs.length)
    (hev : ∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → SrcEval σ (SrcConv E B lps) a w)
    (hconv : SrcConv E B lps (mkAppN (.const c us) vs.toArray)
      (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray))
    (ih : ∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → ErasesSim E B lps σ lenv a w)
    (ihb : ErasesSim2 E B lps σ lenv lenvI
      (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v) :
    ErasesSim2 E B lps σ lenv lenvI (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hcont : SrcDefeq.Sound E B lps (mkAppN (.const c us) as.toArray)
      (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) :=
    (SrcDefeq.case_deltaRec henv hE hsub hc hdef hlen'
      (fun i a w h1 h2 {_ _} he ht => SrcEval.defeq henv hE hsub he ht (hev i a w h1 h2)) hconv
      sound_refl).1
  obtain ⟨d, rfl⟩ : ∃ d, ci = .defnInfo d := by
    cases ci <;> first | exact ⟨_, rfl⟩ | cases hdef
  obtain ⟨η, hB, -⟩ := henv.lookup_def (SrcDefeq.findDecl_sub hsub hc)
  have hns : ¬ SpecialHead B (.const c us) := fun ⟨_, _, _, hfn, hb', hs⟩ => by
    cases hfn; rw [hB] at hb'; cases hb'; cases hs
  have hne : as ≠ [] := fun h => by subst h; simp at hlen; omega
  obtain ⟨⟨th, hth⟩, hargs⟩ := spine_tr hE hns as he ht
  -- every erasure of an argument evaluates to an erasure of its value
  have harg : ∀ (i : Nat) a w a', as[i]? = some a → vs[i]? = some w →
      Erases E B lps σ .nil [] a a' → ErasesDeps E B σ lenv a' →
      ∃ z, Erases E B lps σ .nil [] w z ∧ LBEval defaultFlags lenv a' z := by
    intro i a w a' ha hw hea hda
    obtain ⟨a₀, A, ha₀, hA⟩ := hargs i a ha
    exact ih i a w ha hw ha₀ ⟨A, hA⟩ hea hda
  rcases spine_inv hc hco hrp as her with ⟨hd, as'', rfl, hnb, hhd, hall⟩ |
    ⟨k, as'', hk, rfl, hpe, hall⟩
  · obtain ⟨hdh, hdas⟩ := ErasesDeps.mkApps_iff.1 hdeps
    -- the typed translation of the pre-definition's application
    have hS : List.Forall₂ (SrcDefeq.Sound E B lps) as vs :=
      CasesWhred.forall₂_of_getElem? hlen' fun i a w h1 h2 => by
        intro t T he ht
        exact SrcEval.defeq henv hE hsub he ht (hev i a w h1 h2)
    obtain ⟨t₂, ht₂, hd₂⟩ := SrcDefeq.apps_sound hE hS hns (fun he ht => ⟨_, he, ht⟩) he ht
    obtain ⟨t₃, ht₃, hd₃⟩ := hconv ht₂ hd₂.right
    have hlen'' : as.length = as''.length := hall.length_eq
    have harg' : ∀ (i : Nat) a w a', as[i]? = some a → vs[i]? = some w → as''[i]? = some a' →
        ∃ z, Erases E B lps σ .nil [] w z ∧ LBEval defaultFlags lenv a' z :=
      fun i a w a' ha hw ha' => harg i a w a' ha hw (forall₂_getElem? hall i a a' ha ha')
        (hdas a' (List.mem_of_getElem? ha'))
    rcases head_inv hc hco hrp hhd with ⟨rfl, -⟩ | rfl | ⟨x, b, t₁, rfl, hca, hp, ht₁, hbody, hcl, hfv⟩
    · exact absurd rfl hnb
    · -- the λ□ constant: its declaration is the fixpoint, at the definition's level parameters
      generalize hk : toKername c = kn at hdh
      cases hdh with
      | @const c' ci' cb hfd₂ hl hdecl hbody =>
      cases hinj c c' (by rw [hc]; rfl) (by rw [hfd₂]; rfl) hk
      rw [hc] at hfd₂
      cases hfd₂
      simp only [ErasesDecl, ConstantInfo.value?] at hdecl
      rcases hdecl with ⟨hax', -⟩ | ⟨-, hrp', -⟩ |
        ⟨-, pre', x, b₀, t₀, hrp', hcb, hca, hp, ht₀, hb₀, hcl, hfv⟩
      · rw [hax] at hax'; cases hax'
      · rw [hrp] at hrp'; cases hrp'
      rw [hrp] at hrp'; cases hrp'
      obtain ⟨ls, rfl, hls⟩ := SrcDefeq.trM_const_inv' hB hth
      obtain ⟨p, hpT⟩ := hp
      have hnd : d.levelParams.Nodup :=
        henv.levelParams_nodup (findDecl_eq_some (SrcDefeq.findDecl_sub hsub hc)).1
      have hlu : us.length = d.levelParams.length :=
        RelLevels.TrM.lvlOK henv hE hsub hth _ hc (.inr (.inl ⟨_, rfl⟩))
      have hname : (ConstantInfo.defnInfo d).name = c := (findDecl_eq_some hc).2
      rw [hname] at hca ht₀ hcb
      obtain ⟨t₀', rfl⟩ : ∃ t₀' : Metalean.Expr ζ d.levelParams.length 0, t₀' = t₀ := ⟨t₀, rfl⟩
      have ht₁ : TrM E B lps .nil [] (.const c us) (t₀'{ls}) := by
        have := TrM.instL hls ht₀
        simpa [MLCtx.instL, Pure.instLevels, ConstantInfo.levelParams, ConstantInfo.toConstantVal,
          map_param_instLevel hnd hlu] using this
      have hb₁ := RelLevels.Erases.instL_gen henv hE hsub hls hb₀
        (RelLevels.TrM.lvlOK henv hE hsub hpT)
      have hb₁' : Erases E B lps σ .nil [(some x, .vfix (t₀'{ls}))]
          (Pure.instLevels d.levelParams us pre) b₀ := hb₁
      exact unfold_sim2 henv hE hsub hmono hc hco hat hax hrp hpos hca ⟨p, hpT⟩ ht₁ hb₁'
        hcl hfv (hmono _ _ (.delta hl hcb (.atom rfl))) (hbody _ hcb) hne hlen' hlen'' harg' hdas
        ht₃ hd₃.right ihb
    · exact unfold_sim2 henv hE hsub hmono hc hco hat hax hrp hpos hca hp ht₁ hbody hcl hfv
        (.atom rfl) hdh hne hlen' hlen'' harg' hdas ht₃ hd₃.right ihb
  · -- `□` after an erasable prefix: the spine is erasable, and so is its value
    have hwhole : ErasableS E B lps .nil [] (mkAppN (.const c us) as.toArray) := by
      have h := erasable_spine hE (f := mkAppN (.const c us) (as.take k).toArray)
        (fun l => by rw [mkAppN_mkAppN]; exact spine_not_special hns _) hpe (as.drop k)
        (t := t) (T := T) (by rw [mkAppN_mkAppN, List.take_append_drop]; exact he) ht
      rwa [mkAppN_mkAppN, List.take_append_drop] at h
    have hdas := (ErasesDeps.mkApps_iff.1 hdeps).2
    obtain ⟨vb, hvb, -, hevb⟩ := tail_box hcont hwhole ihb
    obtain rfl := lbEval_box_inv hevb
    refine ⟨.box, hvb, .box, eval_box_spine _ ?_⟩
    intro a' ha'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha'
    have hj' : j < (as.drop k).length := by rw [hall.length_eq]; exact hj
    have ha : as[k + j]? = some (as.drop k)[j] := by
      rw [← List.getElem?_drop]; exact List.getElem?_eq_getElem hj'
    have hkj : k + j < vs.length := by simp at hj'; omega
    have hw : vs[k + j]? = some vs[k + j] := List.getElem?_eq_getElem hkj
    obtain ⟨z, -, hz⟩ := harg (k + j) _ _ _ ha hw
      (forall₂_getElem? hall j _ _ (List.getElem?_eq_getElem hj') (List.getElem?_eq_getElem hj))
      (hdas _ ha')
    exact ⟨z, hmono _ _ hz⟩

open SimInd in
/-- **The case of the tail rule `casesProof`**, with the alternative's simulation in `lenvI`
(for an erasure to `□`, the term is definitionally equal to the alternative
by proof irrelevance, `SrcProof.proofSound`, and `tail_box`). -/
theorem erases_correct_casesProofT (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) {c : Name} {us vs : List Level} {iv : InductiveVal}
    {as ps : List Expr} {m mv alt v st : Expr} {l : Level} {cn : Name} {cv : ConstructorVal}
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m) (hmv : SrcEval σ (SrcConv E B lps) m mv) (hat : AtomSpine σ mv)
    (hl : casesSortLevel iv us = some l) (hz : EvidentZero l = true) (hcn : iv.ctors = [cn])
    (hcv : findDecl σ.decls cn = some (.ctorInfo cv)) (hnf : cv.numFields = 0)
    (hst : σ.spineType? mv = some st) (hps : ps.length = cv.numParams)
    (hpi : piInst ps (Pure.instLevels cv.levelParams vs cv.type) = some st)
    (halt : as[casesMajor iv + 1]? = some alt)
    (ihalt : ErasesSim2 E B lps σ lenv lenvI alt v) :
    ErasesSim2 E B lps σ lenv lenvI (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hcont : SrcDefeq.Sound E B lps (mkAppN (.const c us) as.toArray) alt :=
    SrcProof.proofSound henv hE hsub hcs hlen hm hat hl hz hcn hcv hnf hst hps hpi halt
      (fun he ht => SrcEval.defeq henv hE hsub he ht hmv) sound_refl
  rcases Erases.cases_inv hcs (by omega) her with ⟨rfl, hbx⟩ | ⟨-, -, -, -, -, -, -, -, -, hnr, -⟩ |
    ⟨pre, maj, alt', extra, cn', cv', altb, extra', rfl, -, hcn', hcv', -, hpre, haltb, hlex, -, rfl⟩
  · exact tail_box hcont hbx ihalt
  · exact absurd (CasesReduced.of_evidentZero hl hz hcn) hnr
  rw [hcn] at hcn'
  cases hcn'
  rw [hcv] at hcv'
  cases hcv'
  have hex : extra = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp only [List.length_append, hpre, casesArity, hcn, List.length_cons,
      List.length_nil] at hlen
    omega
  subst hex
  obtain rfl : extra' = [] := List.eq_nil_of_length_eq_zero hlex.symm
  have halt' : alt' = alt := by
    have := get_alt pre [alt'] [] maj (j := 0) (by simp)
    rw [hpre, Nat.add_zero] at this
    rw [this] at halt
    simpa using halt
  subst halt'
  obtain ⟨a₀, A, ha₀, hA⟩ := casesOn_arg henv hsub hcs halt he ht
  rw [hnf] at hdeps ⊢
  exact ihalt ha₀ ⟨A, hA⟩ haltb hdeps

/-- **The case of the tail rule `quotLift`** (`erases_correct_quotLift` with the body's simulation
in `lenvI`; the λ□ runs of the head and of the quotient argument carried to `lenvI` by `hmono`;
for an erasure to `□`, the term is definitionally equal to the body at the element,
`SrcDefeq.case_quotLift`, and `tail_box`). -/
theorem erases_correct_quotLiftT (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P)
    (hmono : ∀ tb vb, LBEval defaultFlags lenv tb vb → LBEval defaultFlags lenvI tb vb)
    {c c' : Name} {us us' : List Level} {qv qv' : QuotVal}
    {α r β f h q α' r' a b v A : Expr} {x : Name} {bi : BinderInfo}
    (hc : findDecl σ.decls c = some (.quotInfo qv)) (hk : qv.kind = .lift)
    (hf : SrcEval σ (SrcConv E B lps) f (.lam x A b bi))
    (hq : SrcEval σ (SrcConv E B lps) q (mkAppN (.const c' us') [α', r', a].toArray))
    (hc' : findDecl σ.decls c' = some (.quotInfo qv')) (hk' : qv'.kind = .ctor)
    (ihf : ErasesSim E B lps σ lenv f (.lam x A b bi))
    (ihq : ErasesSim E B lps σ lenv q (mkAppN (.const c' us') [α', r', a].toArray))
    (ihb : ErasesSim2 E B lps σ lenv lenvI (b.instantiate1' a) v) :
    ErasesSim2 E B lps σ lenv lenvI (mkAppN (.const c us) [α, r, β, f, h, q].toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hord := henv.metaOrderOK
  have hcont : SrcDefeq.Sound E B lps (mkAppN (.const c us) [α, r, β, f, h, q].toArray)
      (b.instantiate1' a) :=
    (SrcDefeq.case_quotLift henv hE hsub hc hk hc' hk'
      (fun he ht => SrcEval.defeq henv hE hsub he ht hf)
      (fun he ht => SrcEval.defeq henv hE hsub he ht hq) sound_refl).1
  obtain ⟨η, hB⟩ := henv.lookup_quot (SrcDefeq.findDecl_sub hsub hc)
  obtain ⟨η', hB'⟩ := henv.lookup_quot (SrcDefeq.findDecl_sub hsub hc')
  rw [hk] at hB
  rw [hk'] at hB'
  simp only [quotKindOf] at hB hB'
  obtain rfl := henv.quot_head_unique hB hB'
  rcases Erases.quot_inv hc (by rw [hk]; rfl) (by simp) her with ⟨rfl, hbx⟩ |
    ⟨_, _, _, _, _, _, hk₂, -⟩ |
    ⟨_, _, _, f₁, _, q₁, extra, f', q', extra', -, hl₁, herf, herq, hlex, -, rfl⟩
  · exact tail_box hcont hbx ihb
  · rw [hk] at hk₂; cases hk₂
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl₁
  obtain ⟨-, -, -, rfl, -, rfl, rfl⟩ := hl₁
  obtain rfl : extra' = [] := List.eq_nil_of_length_eq_zero (by simpa using hlex.symm)
  have hdeps' : ErasesDeps E B σ lenv (.app f' q') := hdeps
  -- the translation of the spine
  obtain ⟨as', hlen, hargs, hsat⟩ := TrM.special_inv hB rfl he
  cases hsat with
  | quotEta _ hlt => simp [quotArity] at hlen hlt; omega
  | @quotLift _ α₀ r₀ β₀ f₀ h₀ q₀ rest _ u w hu =>
  obtain rfl : rest = [] := by simpa using hlen
  have hf₀ : TrM E B lps .nil [] f f₀ := hargs 3 f f₀ rfl rfl
  have hq₀ : TrM E B lps .nil [] q q₀ := hargs 5 q q₀ rfl rfl
  have ht' : E[.nil] ⊢ Metalean.Expr.quotLift η u w α₀ r₀ β₀ f₀ h₀ q₀ : T := ht
  obtain ⟨_, _, _, _, _, _, -, -, -, hfT, -, hqT, -⟩ := ht'.quotLift_prem
  cases hdeps' with
  | app hdf hdq =>
  -- the λ□ values of the head and of the quotient argument
  obtain ⟨vf, hvf, hevf⟩ := ihf hf₀ ⟨_, hfT.right⟩ herf hdf
  obtain ⟨vq, hvq, hevq⟩ := ihq hq₀ ⟨_, hqT.right⟩ herq hdq
  -- the typed translations of the values: the λ, and `Quot.mk` of the element
  obtain ⟨tl, htl, hdl⟩ := SrcEval.defeq henv hE hsub hf₀ hfT.right hf
  obtain ⟨tq, htq, hdq'⟩ := SrcEval.defeq henv hE hsub hq₀ hqT.right hq
  obtain ⟨bs', hlen', hargs', hsat'⟩ := TrM.special_inv hB' rfl htq
  cases hsat' with
  | quotEta _ hlt => simp [quotArity] at hlen' hlt; omega
  | @quotMk _ α₁ r₁ a₀ rest' _ u' hu' =>
  obtain rfl : rest' = [] := by simpa using hlen'
  have ha₀ : TrM E B lps .nil [] a a₀ := hargs' 2 a a₀ rfl rfl
  have h1 : E[.nil] ⊢ Metalean.Expr.quotLift η u w α₀ r₀ β₀ f₀ h₀ q₀ ≡
      .quotLift η u w α₀ r₀ β₀ tl h₀ (.quotMk η u' α₁ r₁ a₀) : T :=
    DCong.defeq hE not_false (.quotLift .refl .refl .refl (.leaf hdl) .refl (.leaf hdq')) hok
      (DCong.CtxConv.refl hok) ht'
  have h2 := WHRed.quotIota_defeq hE hok h1.right
  obtain ⟨A₀, b₀, rfl, hA₀, hb₀⟩ := SimCases.trM_lam_inv htl
  obtain ⟨X, Y, hl, hta', -⟩ := h2.right.app_inv
  obtain ⟨T₀, -, hb₀T, hπ⟩ := hl.lam_inv
  have htaA : E[.nil] ⊢ a₀ : A₀ := (TypeEq.forallE_inj hE hok hπ).1.conv hta'
  obtain ⟨u₀, hA₀u⟩ := htaA.regular
  obtain ⟨tb', htb', hdb'⟩ := TrM.inst hE hok hord hb₀ ha₀ htaA hb₀T
  -- the element's erasure, which `q'` evaluates to
  have hval : SrcValue σ a := srcValue_quotMk_arg hc' hk' (SrcEval.value hq)
  obtain ⟨va, hva, rfl⟩ : ∃ va, Erases E B lps σ .nil [] a va ∧ vq = va := by
    rcases Erases.quot_inv hc' (by rw [hk']; rfl) (by simp) hvq with ⟨rfl, hbx⟩ |
      ⟨_, _, a₁, extra₁, a', extra₁', -, hl₂, ha', hlex₂, -, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, hk₂, -⟩
    · refine ⟨.box, .box ?_, rfl⟩
      obtain ⟨w₀, hw, hwE⟩ := hbx
      obtain ⟨bs₂, hl₂, hargs₂, hsat₂⟩ := TrM.special_inv hB' rfl hw
      cases hsat₂ with
      | quotEta _ hlt => simp [quotArity] at hl₂ hlt; omega
      | @quotMk _ _ _ a₂ rest₂ _ _ _ =>
        obtain rfl : rest₂ = [] := by simpa using hl₂
        exact ⟨a₂, hargs₂ 2 a a₂ rfl rfl, IsErasable.quotMk_inv hE hok hwE⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl₂
      obtain ⟨-, -, rfl, rfl⟩ := hl₂
      obtain rfl : extra₁' = [] := List.eq_nil_of_length_eq_zero (by simpa using hlex₂.symm)
      exact ⟨_, ha', rfl⟩
    · rw [hk'] at hk₂; cases hk₂
  generalize hlv : Expr.lam x A b bi = lv at hvf
  cases hvf with
  | lam hA'' hAt hbody =>
    cases hlv
    obtain ⟨l, hl''⟩ := hAt
    have hAA : E[.nil] ⊢ A₀ ≡ _ : .sort u₀ := SimCases.trM_defeq hE hA₀ hA'' hA₀u hl''
    have hb₀T'' := Defeq.snocConv hAA hb₀T
    have hokA : E[Metalean.Ctx.nil.snoc _] ⊢ ok := .snoc hok ⟨l, hl''⟩
    have htb'' := InstPre.PreTr.recover hord (InstPre.PreTr.ofTrM hb₀) (InstPre.Thin.id _) hokA
      ⟨T₀, by rw [Metalean.Expr.rename_id]; exact hb₀T''⟩
    have hsubst := Erases.inst henv hE hok hsub hval hbody htb'' hb₀T'' hva ha₀
      (Defeq.defeqDF hAA htaA) (SimCases.closed0 ha₀ hva) fun _ => rfl
    have hdl' := ErasesDeps.eval hdf hevf
    cases hdl' with
    | lambda hdb =>
    obtain ⟨res, hres, hdres, hevres⟩ := ihb htb' ⟨_, hdb'.left⟩ hsubst
      (ErasesDeps.csubst (ErasesDeps.eval hdq hevq) hdb)
    exact ⟨res, hres, hdres, .beta (hmono _ _ hevf) (hmono _ _ hevq) hevres⟩
  | box hbx =>
    subst hlv
    obtain ⟨t₁, htr₁, U, ht₁, hU⟩ := hbx
    have hlam : IsErasable E .nil (.lam A₀ b₀) :=
      RelInst.IsErasable.of_defeq (SimCases.trM_defeq hE htr₁ htl ht₁ hl) hU
    obtain ⟨W, hW, hWe⟩ := IsErasable.inst hE htaA (IsErasable.lam_inv hE hok hlam)
    have hEb : IsErasable E .nil tb' :=
      RelInst.IsErasable.of_defeq (Defeq.retype hE hok hdb'.symm hW) hWe
    obtain ⟨vb, hvb, -, hevb⟩ := ihb htb' ⟨_, hdb'.left⟩ (.box ⟨tb', htb', hEb⟩) .box
    obtain rfl := lbEval_box_inv hevb
    exact ⟨.box, hvb, .box, .box (hmono _ _ hevf) (hmono _ _ hevq)⟩
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix =>
    exact absurd hlv (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | bvar | fvar | letE | app | const | fixVar | constFix | proj | litZero | litSucc | mdata =>
    cases hlv

/-- **The case of the tail rule `mdata`.** -/
theorem erases_correct_mdataT {d : MData} {e v : Expr}
    (ih : ErasesSim2 E B lps σ lenv lenvI e v) :
    ErasesSim2 E B lps σ lenv lenvI (.mdata d e) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have he' : TrM E B lps .nil [] e t := by
    generalize hx : Expr.mdata d e = x at he
    cases he with
    | mdata h => cases hx; exact h
    | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | _ => cases hx
  generalize hx : Expr.mdata d e = x at her
  cases her with
  | mdata h => cases hx; exact ih he' ⟨T, ht⟩ h hdeps
  | box hb =>
    subst hx
    exact tail_box (SrcDefeq.case_mdata (σ := σ) sound_refl).1 hb ih
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix =>
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | bvar | fvar | lam | letE | app | const | fixVar | constFix | proj | litZero | litSucc =>
    cases hx

/-- An atom (a λ, a sort, a Π) evaluates only to itself, when the rule's conclusions are
constant spines. -/
theorem SrcEvalT.atom_inv {Rule : Expr → Expr → List (Expr × Expr) → Prop} {C : Expr → Expr → Prop}
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us) {e v : Expr}
    (ha : SrcAtom e) (h : SrcEvalT Rule σ C e v) : v = e := by
  have hfn : ∀ {x : Expr}, SrcAtom x → ∀ c us, x.getAppFn ≠ .const c us := by
    intro x hx c us h'; cases x <;> simp [SrcAtom, Expr.getAppFn] at hx h'
  induction h with
  | base h => exact fixed_atom ha _ h
  | head hr _ _ =>
    obtain ⟨c, us, hc⟩ := hhc _ _ _ hr
    exact absurd hc (hfn ha c us)
  | beta => simp [SrcAtom] at ha
  | casesIota | casesLitZero | casesLitSucc | casesProof | deltaRec | quotLift =>
    exact absurd (SrcDefeq.getAppFn_mkAppN_const _ _ _) (hfn ha _ _)
  | delta | zeta | mdata => simp [SrcAtom] at ha

/-- **The simulation of `SrcEvalT`**, for every head-β-reduct of the evaluated term (the motive
of `SimMain.sim`), relative to the simulation of the rule's instances (`hhead`: from the runs and
simulations of the premises, the simulation of the conclusion); the conclusions of instances are
constant spines (`hhc`). The base runs are `SimMain.sim`'s, carried to `lenvI` (`hmono`).
-/
theorem erases_correctT {Rule : Expr → Expr → List (Expr × Expr) → Prop}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hinj : KernameInj σ.decls) (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    (hmono : ∀ tb vb, LBEval defaultFlags lenv tb vb → LBEval defaultFlags lenvI tb vb)
    (hmonoC : ∀ c d, lookupConst lenv c = some d → d.cst_body.isSome → lookupConst lenvI c = some d)
    (hctor : ∀ iid i r, lookupCtor lenv iid i = some r → lookupCtor lenvI iid i = some r)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hhead : ∀ e v prems, Rule e v prems →
      (∀ p ∈ prems, SrcEvalT Rule σ (SrcConv E B lps) p.1 p.2 ∧
        ErasesSim2 E B lps σ lenv lenvI p.1 p.2) →
      ErasesSim2 E B lps σ lenv lenvI e v)
    {e v : Expr} (h : SrcEvalT Rule σ (SrcConv E B lps) e v) :
    ∀ X, HeadBeta σ (SrcConv E B lps) e X →
      SrcEvalT Rule σ (SrcConv E B lps) X v ∧ ErasesSim2 E B lps σ lenv lenvI X v := by
  have toS2 : ∀ {e v : Expr}, ErasesSim E B lps σ lenv e v → ErasesSim2 E B lps σ lenv lenvI e v :=
    fun h _ _ he hty her hdeps =>
      let ⟨vb, h1, h2⟩ := h he hty her hdeps
      ⟨vb, h1, ErasesDeps.eval hdeps h2, hmono _ _ h2⟩
  have sim : ∀ {e v : Expr}, SrcEval σ (SrcConv E B lps) e v →
      ∀ X, HeadBeta σ (SrcConv E B lps) e X → SrcEval σ (SrcConv E B lps) X v ∧
        ErasesSim E B lps σ lenv X v :=
    fun hev => SimMain.sim henv hE hsub hinj hbinj harity hev
  have spine : ∀ {c us} {as : List Expr} {X},
      HeadBeta σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) X →
      X = mkAppN (.const c us) as.toArray := fun hX => hX.eq_of_head fun _ _ _ n A b bi h => by
    rw [SrcDefeq.getAppFn_mkAppN_const] at h; cases h
  induction h with
  | base hev =>
    intro X hX
    obtain ⟨h1, h2⟩ := sim hev X hX
    exact ⟨.base h1, toS2 h2⟩
  | head hr hprems ih =>
    intro X hX
    obtain ⟨c, us, hfn⟩ := hhc _ _ _ hr
    obtain ⟨as, rfl⟩ := eq_mkAppN_of_getAppFn hfn
    obtain rfl := spine hX
    exact ⟨.head hr hprems, hhead _ _ _ hr fun p hp => ih p hp p.1 .refl⟩
  | @beta f a a' b v A n bi hns hf ha hb ihb =>
    intro X hX
    rcases hX.app_inv with rfl | ⟨hfix, ⟨XF, hXF, rfl⟩ | ⟨n', A', b', bi', hFl, hX'⟩⟩
    · exact ⟨.beta hns hf ha hb, erases_correct_betaT henv hE hsub hmono hns hf ha
        (sim hf _ .refl).2 (sim ha _ .refl).2 (ihb _ .refl).2⟩
    · have haa : a' = a := hfix _ ha
      subst haa
      obtain ⟨hXFe, hXFs⟩ := sim hf XF hXF
      by_cases hsh : ShortSpine σ (.app XF a')
      · obtain ⟨c, us, ar, as, rfl, har, hle⟩ := short_head hsh
        have heta := eval_short hXFe har (by omega)
        obtain ⟨ar', har', -, hstep1, hstep2⟩ := etaSpine?_snoc a' heta
        rw [har] at har'
        cases har'
        rw [app_mkAppN]
        rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · have he' := hstep1 hlt
          obtain ⟨_, _, _, _, hlam⟩ := SimInd.etaSpine?_lam he'
          have hvv : v = b.instantiate1' a' :=
            SrcEvalT.atom_inv hhc (by rw [hlam]; trivial) hb
          subst hvv
          exact ⟨.base (.eta he'), toS2 (erases_correct_eta henv hE hsub he')⟩
        · rw [← hstep2 heq]
          exact ihb _ .refl
      · exact ⟨.beta hsh hXFe ha hb, erases_correct_betaT henv hE hsub hmono hsh hXFe ha hXFs
          (sim ha _ .refl).2 (ihb _ .refl).2⟩
    · obtain ⟨hl, -⟩ := sim hf _ hFl
      have hll := fixed_atom (show SrcAtom (.lam n' A' b' bi') from trivial) _ hl
      cases hll
      have haa : a' = a := hfix _ ha
      subst haa
      exact ihb X hX'
  | casesIota hcs hlen hm hmv hcv halt hnc hb ihb =>
    intro X hX
    obtain rfl := spine hX
    exact ⟨.casesIota hcs hlen hm hmv hcv halt hnc hb, erases_correct_casesIotaT henv hE hsub
      hbinj harity hmono hctor hcs hlen hm hmv hcv halt hnc (sim hmv _ .refl).2
      fun X hX => (ihb X hX).2⟩
  | casesLitZero hcs hnat hlen hm hmv halt hb ihb =>
    intro X hX
    obtain rfl := spine hX
    exact ⟨.casesLitZero hcs hnat hlen hm hmv halt hb, erases_correct_casesLitZeroT henv hE hsub
      hbinj hmono hctor hcs hnat hlen hm hmv halt (sim hmv _ .refl).2 (ihb _ .refl).2⟩
  | casesLitSucc hcs hnat hlen hm hmv halt hb ihb =>
    intro X hX
    obtain rfl := spine hX
    exact ⟨.casesLitSucc hcs hnat hlen hm hmv halt hb, erases_correct_casesLitSuccT henv hE hsub
      hbinj hmono hctor hcs hnat hlen hm hmv halt (sim hmv _ .refl).2 fun X hX => (ihb X hX).2⟩
  | casesProof hcs hlen hm hmv hat hl hz hcn hcv hnf hst hps hpi halt hb ihb =>
    intro X hX
    obtain rfl := spine hX
    exact ⟨.casesProof hcs hlen hm hmv hat hl hz hcn hcv hnf hst hps hpi halt hb,
      erases_correct_casesProofT henv hE hsub hcs hlen hm hmv hat hl hz hcn hcv hnf hst hps hpi
        halt (ihb _ .refl).2⟩
  | delta hu hb ihb =>
    intro X hX
    obtain rfl := hX.eq_of_head fun _ _ h => by cases h
    exact ⟨.delta hu hb, erases_correct_deltaT henv hE hsub hinj hmonoC hu (ihb _ .refl).2⟩
  | deltaRec hc hdef hco hat hax hrp hpos hlen hlen' hev hconv hb ihb =>
    intro X hX
    obtain rfl := spine hX
    exact ⟨.deltaRec hc hdef hco hat hax hrp hpos hlen hlen' hev hconv hb,
      erases_correct_deltaRecT henv hE hsub hinj hmono hc hdef hco hat hax hrp hpos hlen hlen' hev
        hconv (fun i a w h1 h2 => (sim (hev i a w h1 h2) _ .refl).2) (ihb _ .refl).2⟩
  | quotLift hc hk hf hq hc' hk' hb ihb =>
    intro X hX
    obtain rfl := spine hX
    exact ⟨.quotLift hc hk hf hq hc' hk' hb, erases_correct_quotLiftT henv hE hsub hmono hc hk hf
      hq hc' hk' (sim hf _ .refl).2 (sim hq _ .refl).2 (ihb _ .refl).2⟩
  | zeta hv hb ihb =>
    intro X hX
    obtain rfl := hX.eq_of_head fun _ _ h => by cases h
    exact ⟨.zeta hv hb, erases_correct_zetaT henv hE hsub hmono hv (sim hv _ .refl).2
      (ihb _ .refl).2⟩
  | mdata hb ihb =>
    intro X hX
    obtain rfl := hX.eq_of_head fun _ _ h => by cases h
    exact ⟨.mdata hb, erases_correct_mdataT (ihb _ .refl).2⟩

/-- **Type preservation of an evaluation**: every typed
translation of `e` has a translation of `v` of the same type. -/
def SoundT2 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (e v : Expr) : Prop :=
  ∀ {t T : Metalean.Expr ζ lps.length 0}, TrM E B lps .nil [] e t → E[.nil] ⊢ t : T →
    ∃ tv, TrM E B lps .nil [] v tv ∧ E[.nil] ⊢ tv : T

/-- **Type preservation of `SrcEvalT`**, relative to that of the rule's instances (`hhead`): a base
run preserves the translation up to definitional equality (`SrcEval.defeq`), a tail rule's term is
definitionally equal to its continuation (the β case of `SrcDefeq`, `case_casesIota`,
`case_casesLit`,
`SrcProof.proofSound`, `case_delta`, `case_deltaRec`, `case_quotLift`, `case_zeta`, `case_mdata`). -/
theorem srcEvalT_soundT {Rule : Expr → Expr → List (Expr × Expr) → Prop}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hhead : ∀ e v prems, Rule e v prems →
      (∀ p ∈ prems, SrcEvalT Rule σ (SrcConv E B lps) p.1 p.2 ∧ SoundT2 E B lps p.1 p.2) →
      SoundT2 E B lps e v)
    {e v : Expr} (h : SrcEvalT Rule σ (SrcConv E B lps) e v) : SoundT2 E B lps e v := by
  have hso := fun {e v : Expr} (h : SrcEval σ (SrcConv E B lps) e v) =>
    SrcDefeq.sound_of henv hE hsub (SrcProof.proofSound henv hE hsub) h
  induction h with
  | base hev =>
    intro t T he ht
    obtain ⟨t', h1, h2⟩ := SrcEval.defeq henv hE hsub he ht hev
    exact ⟨t', h1, h2.right⟩
  | head hr hprems ih => exact hhead _ _ _ hr fun p hp => ⟨hprems p hp, ih p hp⟩
  | beta hns hf ha _ ih =>
    intro t T he ht
    obtain ⟨tX, hX, hd⟩ := (SrcDefeq.case_beta henv hE hsub hns hf (hso hf) (hso ha).1
      sound_refl).1 he ht
    exact ih hX hd.right
  | @casesIota c us iv as fs m mv alt v i hcs hlen hm hmv hcv halt _ _ ih =>
    intro t T he ht
    obtain ⟨tX, hX, hd⟩ := (SrcDefeq.case_casesIota (us := us) henv hE hsub hcs hlen hm hcv halt
      (hso hmv).1 sound_refl).1 he ht
    exact ih hX hd.right
  | @casesLitZero c us iv as m alt v hcs hnat hlen hm hmv halt _ ih =>
    intro t T he ht
    obtain ⟨tX, hX, hd⟩ := (SrcDefeq.case_casesLit (k := 0) (us := us) henv hE hsub hcs hnat hlen
      hm halt (hso hmv).1 sound_refl).1 he ht
    exact ih hX hd.right
  | @casesLitSucc c us iv as m alt v k hcs hnat hlen hm hmv halt _ ih =>
    intro t T he ht
    have halt' : as[casesMajor iv + 1 + min (k + 1) 1]? = some alt := by
      rw [show casesMajor iv + 1 + min (k + 1) 1 = casesMajor iv + 2 by omega]; exact halt
    obtain ⟨tX, hX, hd⟩ := (SrcDefeq.case_casesLit (k := k + 1) (us := us) henv hE hsub hcs hnat
      hlen hm halt' (hso hmv).1 sound_refl).1 he ht
    exact ih hX hd.right
  | casesProof hcs hlen hm hmv hat hl hz hcn hcv hnf hst hps hpi halt _ ih =>
    intro t T he ht
    obtain ⟨tX, hX, hd⟩ := SrcProof.proofSound henv hE hsub hcs hlen hm hat hl hz hcn hcv hnf hst
      hps hpi halt (hso hmv).1 sound_refl he ht
    exact ih hX hd.right
  | delta hu _ ih =>
    intro t T he ht
    obtain ⟨tX, hX, hd⟩ := (SrcDefeq.case_delta (σ := σ) henv hE hsub hu sound_refl).1 he ht
    exact ih hX hd.right
  | deltaRec hc hdef _ _ _ _ _ _ hlen' hev hconv _ ih =>
    intro t T he ht
    obtain ⟨tX, hX, hd⟩ := (SrcDefeq.case_deltaRec henv hE hsub hc hdef hlen'
      (fun i a w h1 h2 => (hso (hev i a w h1 h2)).1) hconv sound_refl).1 he ht
    exact ih hX hd.right
  | quotLift hc hk hf hq hc' hk' _ ih =>
    intro t T he ht
    obtain ⟨tX, hX, hd⟩ := (SrcDefeq.case_quotLift henv hE hsub hc hk hc' hk' (hso hf).1
      (hso hq).1 sound_refl).1 he ht
    exact ih hX hd.right
  | zeta hv _ ih =>
    intro t T he ht
    obtain ⟨tX, hX, hd⟩ := (SrcDefeq.case_zeta (σ := σ) henv hE (hso hv).1 sound_refl).1 he ht
    exact ih hX hd.right
  | mdata _ ih =>
    intro t T he ht
    obtain ⟨tX, hX, hd⟩ := (SrcDefeq.case_mdata (σ := σ) sound_refl).1 he ht
    exact ih hX hd.right

end

end EraseProof.Partial
