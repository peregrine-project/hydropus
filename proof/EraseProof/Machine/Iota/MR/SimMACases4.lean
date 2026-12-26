import EraseProof.Machine.SimMACases3
import EraseProof.Machine.DeepMA
import EraseProof.Machine.AppCong
import EraseProof.Machine.CasesProj
import EraseProof.Machine.SimMACases4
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
import EraseProof.Machine.Iota.MR.SimMACases3

/-!
# The cases `proj` and `appCong` of the simulation over `SrcEvalMA`

`simM_projA` is the case of a projection of a constructor value. `simM_appCongA` is the congruence
case of an application whose head evaluates to a neutral value; it has the premise `¬ KernelFull`
of the rule `SrcEvalMA.appCong` on the value, and `appCong_split` gives the typed translations of
head and argument. A saturated constructor spine in head position is excluded by
`ctor_spine_blocksA`.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF WHRed)
open EraseProof.SrcDefeq

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {C : Lean.Expr → Lean.Expr → Prop}
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}


/-- **A projection** (`SrcEvalMA.proj`). -/
theorem simM_projA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hbinj : BlockNamesInj σ.decls) {S : Name} {i : Nat} {e m a : Lean.Expr}
    {fs : List Lean.Expr}
    (hm : SrcEvalMA σ (SrcConv E B lps) e m) (hcv : CtorValue σ S m 0 fs) (ha : fs[i]? = some a)
    (ih : SimM E B lps σ lenv e m) : SimM E B lps σ lenv (.proj S i e) a := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hsrc : SrcEvalMA σ (SrcConv E B lps) (.proj S i e) a := .proj hm hcv ha
  rcases ErasesMR.proj_inv her with ⟨rfl, hbx⟩ | ⟨iid, iv, e', -, hid, hiv, hdisj, he', rfl⟩
  · exact simM_boxA H sr hsrc hbx
  obtain ⟨e₀, M, he₀, hM⟩ := SimInd.trM_proj_major he ht
  cases hdeps with
  | proj hidT hindT hde =>
  have hindS : ErasesInd E B σ lenv S := by
    rw [SimInd.indIdOf_inj hbinj hidT hid] at hindT; exact hindT
  obtain ⟨mb, hmb, hevmb, -⟩ := ih he₀ ⟨M, hM⟩ he' hde
  have hdeep := ValueM.deepMA H.table hB hm
  obtain ⟨C, us', cv, ps, hC, hind, hcidx, hps, hfs, rfl⟩ := hcv
  have hnN := ValueM.DeepM.ctor_notNat H.table hC hdeep
  have hlen : (ps ++ fs).length = cv.numParams + cv.numFields := by simp [hps, hfs]
  rcases ErasesMR.ctor_inv H hC hnN (by omega) (fun _ => rfl) hmb with ⟨rfl, hbx⟩ |
    ⟨iid', as', hnp, hid', rfl, hlen', hall⟩
  · -- the major's value is `□`: the inductive is in `Prop`
    have hP : PropInductive E B S := by
      rcases hdisj with hP | ⟨n, u, har, hnz⟩
      · exact hP
      · rw [← hind] at hiv
        exact absurd hbx (SimInd.ctor_not_erasable henv hE hsub hiv har hnz hC hlen)
    obtain ⟨b, hb, hbP⟩ := SimInd.indIsPropAndPars_of hid hindS hiv
    obtain rfl : b = true := hbP.mpr hP
    have hEr := ErasableS.evalMA sr hsrc ⟨t, he, SimInd.projOfProp_isErasable hP he ht⟩
    refine ⟨.box, .box hEr, .projProp (p := ⟨iid, iv.numParams, i⟩) rfl hevmb hb, ?_⟩
    intro x hx
    subst hx
    exact absurd hEr (H.natNE _ (.lit x))
  · rw [hind] at hid'
    rw [hid] at hid'
    cases hid'
    rw [hind] at hnp
    obtain ⟨mib, ob, cb, hlk, hnpars, hnargs, hprop⟩ :=
      SimInd.lookupCtor_of henv hsub hC (by rw [hind]; exact hid) (by rw [hind]; exact hindS)
    rw [hind] at hprop
    have hpf : ob.propositional = false := by
      cases h : ob.propositional
      · rfl
      · exact absurd (hprop.mp h) hnp
    rw [← hind] at hiv
    obtain ⟨-, hnpI⟩ := SimInd.ctor_block henv hsub hC hiv
    have hai : (ps ++ fs)[cv.numParams + i]? = some a := by
      rw [List.getElem?_append_right (by omega), hps, Nat.add_sub_cancel_left]; exact ha
    have hlt : cv.numParams + i < as'.length := by
      have := (List.getElem?_eq_some_iff.mp hai).1; omega
    have ha' := List.getElem?_eq_getElem hlt
    have hera := hall _ _ _ hai ha'
    have hval := construct_argsS H.rgood H.cases hevmb _ _ _ rfl _ (List.getElem_mem hlt)
    refine ⟨_, hera, .proj (p := ⟨iid, iv.numParams, i⟩) (cdecl := cb) rfl (hcidx ▸ hevmb) ?_ ?_
      ?_ hval, fun x hx => ?_⟩
    · show (lookupCtor lenv iid 0).map _ = _
      rw [← hcidx, hlk]
      simp [hpf, hnpars, hnpI]
    · show as'.length = iv.numParams + cb.nargs
      rw [← hlen', hlen, hnpI, hnargs]
    · show as'[iv.numParams + i]? = _
      rw [hnpI]; exact ha'
    · subst hx
      exact enc_of_value H hera hval

/-- **Application congruence** (`SrcEvalMA.appCong`) when the head's value is not a spine of a
table constant. -/
theorem simM_appCongA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    {f a f' a' : Lean.Expr} (hns : ¬ ShortSpine σ (.app f a)) (hnk : ¬ KernelFull (.app f' a'))
    (hf : SrcEvalMA σ (SrcConv E B lps) f f') (hnb : ¬ BlocksCong σ f')
    (ha : SrcEvalMA σ (SrcConv E B lps) a a')
    (htab : ¬ ∃ c us op, f'.getAppFn = .const c us ∧ kernelOp? c = some op)
    (ihf : SimM E B lps σ lenv f f') (iha : SimM E B lps σ lenv a a') :
    SimM E B lps σ lenv (.app f a) (.app f' a') := by
  have hsat : ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      {us : List Level} {as₁ as₂ : List (Metalean.Expr ζ lps.length 0)}
      {t₁ t T : Metalean.Expr ζ lps.length 0},
      SatTr E lps (.ind η s) us as₁ t₁ → SatTr E lps (.ind η s) us (as₁ ++ as₂) t →
      E[.nil] ⊢ t : T → ∃ T₁, E[.nil] ⊢ t₁ : T₁ :=
    fun η s _ _ _ _ _ _ h₁ h ht => SatTr.typed (b := .ind η s) hE SrcDefeq.nil_ok
      (fun _ _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) h₁ h ht
  have hsatq : ∀ (η : Metalean.Head ζ .quot) {us : List Level}
      {as₁ as₂ : List (Metalean.Expr ζ lps.length 0)} {t₁ t T : Metalean.Expr ζ lps.length 0},
      SatTr E lps (.quot η .type) us as₁ t₁ → SatTr E lps (.quot η .type) us (as₁ ++ as₂) t →
      E[.nil] ⊢ t : T → ∃ T₁, E[.nil] ⊢ t₁ : T₁ :=
    fun η _ _ _ _ _ _ h₁ h ht => SatTr.typed (b := .quot η .type) hE SrcDefeq.nil_ok
      (fun _ _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) h₁ h ht
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hev : SrcEvalMA σ (SrcConv E B lps) (.app f a) (.app f' a') := .appCong hns hnk hf hnb ha
  have hfv : AtomSpine σ f' ∨ PropProj σ f' ∨ DecPfSpine f' := by
    cases ValueM.deepMA H.table hB hf with
    | spine h => exact .inl h
    | propProj h => exact .inr (.inl h)
    | decPf h => exact .inr (.inr h)
    | ctor hc _ _ _ =>
      exact absurd (SrcDefeq.blocksCong_ctor (SrcDefeq.getAppFn_mkAppN_const _ _ _) hc) hnb
    | quotMk hc hk _ =>
      exact absurd (SrcDefeq.blocksCong_quot (SrcDefeq.getAppFn_mkAppN_const _ _ _) hc hk) hnb
    | table ht =>
      obtain ⟨c, us, op, h1, h2⟩ := ht.head
      exact absurd ⟨c, us, op, h1, h2⟩ htab
    | lam | sort | forallE | lit => exact absurd trivial hnb
  have hnc : ∀ c us cv, f.getAppFn = .const c us → findDecl σ.decls c ≠ some (.ctorInfo cv) := by
    intro c us cv hfn hc
    obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
    obtain ⟨ι, η, s, k, o, hB', -⟩ := henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hc)
    exact hnb (ctor_spine_blocksA H henv hsub hf rfl hB' (SrcDefeq.spine_cond hns))
  obtain ⟨f₀, a₀, hf₀, ha₀, ⟨F, hF⟩, ⟨A₁, hA₁⟩⟩ : ∃ f₀ a₀, TrM E B lps .nil List.nil f f₀ ∧
      TrM E B lps .nil List.nil a a₀ ∧ (∃ F, E[.nil] ⊢ f₀ : F) ∧ ∃ A, E[.nil] ⊢ a₀ : A := by
    by_cases hsp : SpecialHead B f
    · obtain ⟨c, us, bb, hfn, hbb, hs⟩ := hsp
      obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
      cases bb with
      | const η => cases hs
      | ctor η s k o =>
        exact absurd (ctor_spine_blocksA H henv hsub hf rfl hbb (SrcDefeq.spine_cond hns)) hnb
      | recr η s os =>
        obtain ⟨f₀, a₀, hf₀, ha₀, -, hF, hA⟩ := rec_app_trMA H henv hsub hbb hf hns he ht
        exact ⟨f₀, a₀, hf₀, ha₀, hF, hA⟩
      | ind η s =>
        have hB := hbb
        rw [← SrcDefeq.mkAppN_snoc] at he
        obtain ⟨as', hlen, hargs, hsat'⟩ := TrM.special_inv hB rfl he
        obtain ⟨bs', a₀, rfl⟩ : ∃ bs' a₀, as' = bs' ++ [a₀] := by
          rcases SimCases.eq_nil_or_snoc as' with rfl | h
          · simp at hlen
          · exact h
        simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
        obtain ⟨hargs', ha₀⟩ := SimCases.forall_snoc hlen hargs
        obtain ⟨t₁, hsat₁⟩ := SimCases.satTr_ind_init hsat'
        obtain ⟨T₁, ht₁⟩ := hsat η s hsat₁ hsat' ht
        exact ⟨t₁, a₀, .special hB rfl hlen hargs' hsat₁, ha₀, ⟨T₁, ht₁⟩,
          SrcDefeq.satTr_ind_typed hsat' ht a₀ (by simp)⟩
      | quot η k =>
        cases hk : k with
        | type =>
          subst hk
          have hB := hbb
          rw [← SrcDefeq.mkAppN_snoc] at he
          obtain ⟨as', hlen, hargs, hsat'⟩ := TrM.special_inv hB rfl he
          obtain ⟨bs', a₀, rfl⟩ : ∃ bs' a₀, as' = bs' ++ [a₀] := by
            rcases SimCases.eq_nil_or_snoc as' with rfl | h
            · simp at hlen
            · exact h
          simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
          obtain ⟨hargs', ha₀⟩ := SimCases.forall_snoc hlen hargs
          obtain ⟨t₁, hsat₁⟩ := SimCases.satTr_quotType_init hsat'
          obtain ⟨T₁, ht₁⟩ := hsatq η hsat₁ hsat' ht
          exact ⟨t₁, a₀, .special hB rfl hlen hargs' hsat₁, ha₀, ⟨T₁, ht₁⟩,
            SrcDefeq.satTr_quotType_typed hsat' ht a₀ (by simp)⟩
        | _ =>
          subst hk
          obtain ⟨f₀, a₀, hf₀, ha₀, -, hF, hA⟩ :=
            quot_app_trMA H henv hsub hbb (by decide) hf hns he ht
          exact ⟨f₀, a₀, hf₀, ha₀, hF, hA⟩
    · obtain ⟨f₀, a₀, hf₀, ha₀, -, hF, hA⟩ := TrM.wf_app hE hok hsp he ht
      exact ⟨f₀, a₀, hf₀, ha₀, hF, hA⟩
  rcases app_invM H hns hnc her with
    ⟨rfl, hbx⟩ | ⟨tf, ta, rfl, herf, hera⟩
  · exact simM_boxA H sr hev hbx
  cases hdeps with
  | app hdf hda =>
  obtain ⟨vf, hvf, hevf, -⟩ := ihf hf₀ ⟨F, hF⟩ herf hdf
  obtain ⟨va, -, heva, -⟩ := iha ha₀ ⟨A₁, hA₁⟩ hera hda
  have hvf0 : vf = .box := hfv.elim (fun h => atomSpine_boxM H h hvf hevf)
    (fun h => projSpine_boxM h hvf hevf)
  subst hvf0
  obtain ⟨w, hw, hdw⟩ := sr he ht hev
  refine ⟨.box, .box ?_, .box hevf heva, fun k hk => by cases hk⟩
  rcases hfv with hsp | hpp
  · exact ErasableS.atom henv hE hsub (.app hsp) hw hdw.right
  · obtain ⟨S, i, e₀, hfn⟩ := projSpine_head hpp
    have hnsp : ¬ SpecialHead B f' := fun ⟨c, us, _, hfn', _⟩ => by rw [hfn] at hfn'; cases hfn'
    obtain ⟨wf, wa, hwf, -, rfl, ⟨F', hF'⟩, -⟩ := TrM.wf_app hE hok hnsp hw hdw.right
    obtain ⟨t₀, htr₀, U, ht₀, hU⟩ := box_of_projHeadM hfn hvf
    have hEwf : IsErasable E .nil wf :=
      RelInst.IsErasable.of_defeq (SimCases.trM_defeq hE htr₀ hwf ht₀ hF') hU
    exact ⟨_, hw, IsErasable.app hE hok hEwf hdw.right⟩

end EraseProof.MachineMR
