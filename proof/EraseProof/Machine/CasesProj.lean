import EraseProof.Machine.CasesQuot
import MetaleanExt.Compat.Typing.Inversion

/-!
# The arguments of a λ□ constructor value in the setting `nat := .machine`

`LBEvalS` is the λ□ evaluation with a realizer for axioms, here the realizer `RNatS` of the `Nat`
operations. `construct_argsS`: if a term evaluates to a constructor applied to arguments, each of
the arguments evaluates to itself. A projection of such a value is therefore a value. The
hypotheses `RGoodS` and `CasesEnvS` are on the λ□ environment.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- An erasure of a projection is `□` or the λ□ projection of an erasure of the major
(`proj_inv`). -/
theorem ErasesM.proj_inv {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {S : Name} {i : Nat} {e : Lean.Expr} {tb : LBTerm}
    (h : ErasesM E B lps σ Γ Δ (.proj S i e) tb) :
    (tb = .box ∧ ErasableS E B lps Γ Δ (.proj S i e)) ∨
    ∃ iid iv e', Subsingleton E B S ∧ IndIdOf σ S = some iid ∧
      findDecl σ.decls S = some (.inductInfo iv) ∧
      (PropInductive E B S ∨ ∃ n u, arityShape iv.type = some (n, u) ∧ u.isNeverZero = true) ∧
      ErasesM E B lps σ Γ Δ e e' ∧ tb = .proj ⟨iid, iv.numParams, i⟩ e' := by
  generalize hx : Lean.Expr.proj S i e = x at h
  cases h with
  | proj hss hid hfd hdisj he' => cases hx; exact .inr ⟨_, _, _, hss, hid, hfd, hdisj, he', rfl⟩
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | bvar | fvar | lam | letE | app | const | fixVar | constFix | litSmall | litBig | litVal
    | natZero | natSucc | mdata => cases hx

/-- The arguments of a λ□ constructor value are values of `LBEvalS`: the
realizer's constructor results are `Bool` and `Decidable` values (`rNatS_res`), whose arguments
are `□` and `Bool` constructors of `lenv` (`CasesEnvS`). -/
theorem construct_argsS (hR : Middle.LBoxNat.RGoodS lenv) (hC : CasesEnvS defaultFlags lenv)
    {s t : LBTerm} (h : LBEvalS RNatS defaultFlags lenv s t) : ∀ (ind : InductiveId) (c : Nat)
      (args : List LBTerm), t = mkApps (.construct ind c List.nil) args →
      ∀ a ∈ args, LBEvalS RNatS defaultFlags lenv a a := by
  have hbool : ∀ b : Bool, LBEvalS RNatS defaultFlags lenv (boolT b) (boolT b) := by
    intro b
    obtain ⟨cdecl, hcd, -⟩ := hC.bool b
    refine .atom ?_
    simp only [boolT, lbAtom, defaultFlags, Bool.not_false, Bool.true_and, Option.isSome_iff_exists]
    unfold ctorIsPropParsDecl at hcd
    revert hcd
    cases hl : lookupCtor lenv boolInd (if b then 1 else 0) with
    | none => simp
    | some x => intro _; exact ⟨x, by cases b <;> simp_all⟩
  induction h with
  | box =>
    intro ind c args h
    exact absurd h.symm SimInd.mkApps_construct_ne_box
  | beta _ _ _ _ _ _ ih | zeta _ _ _ ih | iota _ _ _ _ _ _ _ _ ih
  | iotaSing _ _ _ _ _ _ ih | fix _ _ _ _ _ _ _ ih | fix' _ _ _ _ _ _ _ ih | delta _ _ _ ih
  | proj _ _ _ _ _ _ _ ih => exact ih
  | projProp =>
    intro ind c args h
    exact absurd h.symm SimInd.mkApps_construct_ne_box
  | fixValue =>
    intro ind c args h
    have := congrArg headOf h
    simp only [headOf, headOf_mkApps] at this
    cases this
  | construct _ _ h₃ _ h₅ ih₃ _ =>
    intro ind c args h
    obtain ⟨init, rfl, hf⟩ := SimInd.mkApps_construct_app h.symm
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact ih₃ _ _ init (by rw [SimInd.mkApps_construct_inj hf]) a ha
    · rw [List.mem_singleton.mp ha]; exact Middle.LBoxNat.evalS_idem hR h₅
  | appCong _ h₂ =>
    intro ind c args h
    obtain ⟨init, -, rfl⟩ := SimInd.mkApps_construct_app h.symm
    simp [isConstructApp, headOf_mkApps, headOf] at h₂
  | prim =>
    intro ind c args h
    have := congrArg headOf h
    simp only [headOf, headOf_mkApps] at this
    cases this
  | atom ha =>
    intro ind c args h
    subst h
    rcases SimCases.eq_nil_or_snoc args with rfl | ⟨init, y, rfl⟩
    · simp
    · rw [SimCases.mkApps_snoc] at ha; simp [lbAtom] at ha
  | axConst =>
    intro ind c args h
    have := congrArg headOf h
    simp only [headOf, headOf_mkApps] at this
    cases this
  | axPartial =>
    intro ind c args h
    have := congrArg headOf h
    simp only [headOf_mkApps] at this
    cases this
  | axFull _ _ hRc _ _ hg =>
    intro ind c args h
    obtain ⟨op, xs, -, rfl⟩ := Middle.LBoxNat.rNatS_res hRc hg
    cases hr : op.f xs with
    | nat n =>
      rw [hr] at h
      simp only [NatRes.toLB] at h
      exfalso
      have := congrArg headOf h
      simp only [headOf_mkApps] at this
      unfold enc at this
      split at this
      · simp [primN, headOf] at this
      · simp [limbVal, headOf] at this
    | bool b =>
      rw [hr] at h
      simp only [NatRes.toLB, boolT] at h
      have h' : mkApps (.construct boolInd (if b then 1 else 0) List.nil) List.nil =
          mkApps (.construct ind c List.nil) args := h
      have := SimInd.mkApps_construct_inj h'
      subst this
      intro a ha; cases ha
    | dec b =>
      rw [hr] at h
      simp only [NatRes.toLB, decT] at h
      have := SimInd.mkApps_construct_inj h
      subst this
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact .atom rfl
      · exact hbool b
      · exact .atom rfl

/-- An erasure of a literal that is a λ□ value is its encoding (`isNum_erasesM'`; `□` is
excluded since literals are not erasable). -/
theorem enc_of_value (H : MachineEnv E B lps σ lenv) {x : Nat} {vb : LBTerm}
    (h : ErasesM E B lps σ .nil List.nil (.lit (.natVal x)) vb)
    (hv : LBEvalS RNatS defaultFlags lenv vb vb) : vb = enc x := by
  refine isNum_erasesM' H.table H.natNE H.add H.shl rfl h hv ?_
  rintro rfl
  rcases ErasesM.lit_inv h with ⟨-, hb⟩ | ⟨-, h1⟩ | ⟨-, h2⟩ | h3
  · exact H.natNE _ (.lit x) hb
  · cases h1
  · exact H.natNE _ (.lit x) (by
      rcases ErasesM.plain_inv (H.table _ _ kernelOp_add) rfl (findFix_nil (ζ := ζ) (lps := lps)) h2
        with ⟨-, hb⟩ | ⟨_, _, _, _, -, h, -⟩ | ⟨_, -, h⟩
      · exact absurd hb (H.natNE _ (.app (.app (.const List.nil kernelOp_add)
          (.app (.app (.const List.nil kernelOp_shiftLeft) (.lit _)) (.lit _))) (.lit _)))
      · cases h
      · cases h)
  · unfold enc at h3; split at h3 <;> simp [primN, limbVal] at h3

/-- **A projection** (`SrcEvalM.proj`). -/
theorem simM_proj (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hbinj : BlockNamesInj σ.decls) {S : Name} {i : Nat} {e m a : Lean.Expr}
    {fs : List Lean.Expr}
    (hm : SrcEvalM σ (SrcConv E B lps) e m) (hcv : CtorValue σ S m 0 fs) (ha : fs[i]? = some a)
    (ih : SimM E B lps σ lenv e m) : SimM E B lps σ lenv (.proj S i e) a := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hsrc : SrcEvalM σ (SrcConv E B lps) (.proj S i e) a := .proj hm hcv ha
  rcases ErasesM.proj_inv her with ⟨rfl, hbx⟩ | ⟨iid, iv, e', -, hid, hiv, hdisj, he', rfl⟩
  · exact simM_box H sr hsrc hbx
  obtain ⟨e₀, M, he₀, hM⟩ := SimInd.trM_proj_major he ht
  cases hdeps with
  | proj hidT hindT hde =>
  have hindS : ErasesInd E B σ lenv S := by
    rw [SimInd.indIdOf_inj hbinj hidT hid] at hindT; exact hindT
  obtain ⟨mb, hmb, hevmb, -⟩ := ih he₀ ⟨M, hM⟩ he' hde
  have hdeep := ValueM.deepM H.table hB hm
  obtain ⟨C, us', cv, ps, hC, hind, hcidx, hps, hfs, rfl⟩ := hcv
  have hnN := ValueM.DeepM.ctor_notNat H.table hC hdeep
  have hlen : (ps ++ fs).length = cv.numParams + cv.numFields := by simp [hps, hfs]
  rcases ErasesM.ctor_inv H hC hnN (by omega) (fun _ => rfl) hmb with ⟨rfl, hbx⟩ |
    ⟨iid', as', hnp, hid', rfl, hlen', hall⟩
  · -- the major's value is `□`: the inductive is in `Prop`
    have hP : PropInductive E B S := by
      rcases hdisj with hP | ⟨n, u, har, hnz⟩
      · exact hP
      · rw [← hind] at hiv
        exact absurd hbx (SimInd.ctor_not_erasable henv hE hsub hiv har hnz hC hlen)
    obtain ⟨b, hb, hbP⟩ := SimInd.indIsPropAndPars_of hid hindS hiv
    obtain rfl : b = true := hbP.mpr hP
    have hEr := ErasableS.evalM sr hsrc ⟨t, he, SimInd.projOfProp_isErasable hP he ht⟩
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

end EraseProof.Machine
