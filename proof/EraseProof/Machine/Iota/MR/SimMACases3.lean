import EraseProof.Machine.SimMACases2
import EraseProof.Machine.ResMA
import EraseProof.Machine.Beta
import EraseProof.Machine.TableOKEnv
import EraseProof.Machine.SimMACases3
import EraseProof.Machine.Iota.MR.Base
import EraseProof.Machine.Iota.MR.SpecRiskInv
import EraseProof.Machine.Iota.MR.SpecRiskCases
import EraseProof.Machine.Iota.MR.SpecRiskCasesNat
import EraseProof.Machine.Iota.MR.Hyp
import EraseProof.Machine.Iota.MR.Cases
import EraseProof.Machine.Iota.MR.CasesNat
import EraseProof.Machine.Iota.MR.Deps
import EraseProof.Machine.Iota.MR.Inst
import EraseProof.Machine.Iota.MR.DepsEval
import EraseProof.Machine.Iota.MR.Closed
import EraseProof.Machine.Iota.MR.Zeta
import EraseProof.Machine.Iota.MR.CasesSpine
import EraseProof.Machine.Iota.MR.CasesCtor
import EraseProof.Machine.Iota.MR.CasesQuot
import EraseProof.Machine.Iota.MR.CasesProj
import EraseProof.Machine.Iota.MR.CasesProjProp
import EraseProof.Machine.Iota.MR.CasesProof
import EraseProof.Machine.Iota.MR.App
import EraseProof.Machine.Iota.MR.Beta
import EraseProof.Machine.Iota.MR.AppCong
import EraseProof.Machine.Iota.MR.AppCongTable
import EraseProof.Machine.Iota.MR.CasesIota0
import EraseProof.Machine.Iota.MR.CasesSucc
import EraseProof.Machine.Iota.MR.Levels
import EraseProof.Machine.Iota.MR.Delta
import EraseProof.Machine.Iota.MR.FixSubstM
import EraseProof.Machine.Iota.MR.DeltaRec
import EraseProof.Machine.Iota.MR.EtaAlt
import EraseProof.Machine.Iota.MR.SimKernelOpApp
import EraseProof.Machine.Iota.MR.SimMACases
import EraseProof.Machine.Iota.MR.SimMACases2

/-!
# The `let` and β cases of the simulation over `SrcEvalMA`

`simM_zetaA` is the case of a `let`, `simM_betaA` the case of a β-step for a λ whose binder is not
named `limbs` (λ□'s β-rule does not apply a λ that encodes a number). Both substitute the erasure
of a value into an erased body. The premise `ValueSpecialA` says that a value that is a special
spine has the shape of a constructor or `Quot.mk` value; `valueSpecialA` proves it. In the β case,
`spine_not_lamA` excludes heads that are saturated special spines and evaluate to a λ.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)
open EraseProof.SrcDefeq

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}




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
      (ErasesDepsMR.csubst (ErasesDepsMR.eval hR hdv hevv) hdb)
    exact ⟨res, hres, .zeta hevv hevres, hnum⟩
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | bvar | fvar | lam | app | const | fixVar | constFix | proj | litSmall | litBig | litVal
    | natZero | natSucc | mdata => cases hx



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
    have hsubst := ErasesMR.instS henv hE hok hsub hval hbody htb'' hb₀T'' hva hta'
      (Defeq.defeqDF hAA htaA) (closed0M hta' hva) fun _ => rfl
    have hdl' := ErasesDepsMR.eval H.resDeps hdf hevf
    cases hdl' with
    | lambda hdb =>
    obtain ⟨res, hres, hevres, hnum⟩ := ihb htb' ⟨_, hdb'.left⟩ hsubst
      (ErasesDepsMR.csubst (ErasesDepsMR.eval H.resDeps hda heva) hdb)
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

end EraseProof.MachineMR
