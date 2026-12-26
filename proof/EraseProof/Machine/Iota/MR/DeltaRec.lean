import EraseProof.Machine.FixSubstM
import EraseProof.Machine.App
import EraseProof.Machine.Closed
import EraseProof.Machine.Levels
import EraseProof.Simulation.RecPre
import EraseProof.Machine.DeltaRec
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
import EraseProof.Machine.Iota.MR.Levels
import EraseProof.Machine.Iota.MR.FixSubstM

/-!
# A definition erased through its compiled pre-definition

The eraser turns the compiled pre-definition of a recursive definition into a λ□ fixpoint.

* `head_invM`, `spine_invM`: such a constant erases to `□`, its λ□ constant or its fixpoint; a spine
  of it erases to that head applied to erasures of the arguments, or to `□` after an erasable
  prefix.
* `unfold_simM`: the fixpoint applied to erasures of the arguments evaluates to an erasure of the
  value of the unfolded source spine (`ErasesMR.fixSubst`).

The constant has no kernel operation, so it is neither `Nat.add` nor `Nat.shiftLeft`, the
constants of the limb split of a large literal.

Counterpart: the `eval_fix` case of MetaRocq's `erases_correct` (`MR E/ErasureCorrectness.v:579`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open EraseProof.SimRecPre
open Metalean (Defeq EnvWF TypeEq WHRed)

namespace EraseProof.MachineMR
open EraseProof.Machine

/-! ## λ□ evaluation (`LBEvalS`) -/

section
variable {R : LcnfProof.Sim.Realizer} {fl : WcbvFlags} {L : GlobalDeclarations}





end

/-! ## The spine of a definition -/

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations}

/-- An erasure of a definition that is not a recognized `casesOn`, at the closed level: `□`, the λ□
constant, or its fixpoint (`ErasesMR.constFix`) with the fixpoint's data. -/
theorem head_invM (H : MachineEnv E B lps σ lenv) {c : Name} {us : List Level} {d : DefinitionVal} {pre : Lean.Expr}
    (hc : findDecl σ.decls c = some (.defnInfo d)) (hco : σ.casesOn? c = none)
    (hrp : σ.recPre? (.defnInfo d) = some pre) {hd : LBTerm}
    (h : ErasesMR E B lps σ .nil List.nil (.const c us) hd) :
    (hd = .box ∧ ErasableS E B lps .nil List.nil (.const c us)) ∨ hd = .const (toKername c) ∨
    ∃ (x : FVarId) (b : LBTerm) (t : Metalean.Expr ζ lps.length 0),
      hd = .fix [⟨fixDefName c, toBvar x 0 b, 0⟩] 0 ∧
      ConstAt c (d.levelParams.map .param) pre ∧
      (∃ p : Metalean.Expr ζ d.levelParams.length 0, TrM E B d.levelParams .nil List.nil pre p) ∧
      TrM E B lps .nil List.nil (.const c us) t ∧
      ErasesMR E B lps σ .nil ([(some x, .vfix t)] : MLCtx ζ lps.length 0) (Pure.instLevels d.levelParams us pre) b ∧
      closedn 1 (toBvar x 0 b) = true ∧ ∀ y, hasFVar y (toBvar x 0 b) = false := by
  generalize hx : Expr.const c us = e at h
  cases h with
  | const => cases hx; exact .inr (.inl rfl)
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | fixVar _ _ hF => simp [MLCtx.findFix] at hF
  | constFix hci _ _ _ _ hrp' hca hp ht hb hcl hfv =>
    cases hx
    rw [hc] at hci; cases hci
    rw [hrp] at hrp'; cases hrp'
    exact .inr (.inr ⟨_, _, _, rfl, hca, hp, ht, hb, hcl, hfv⟩)
  | ctor hc' | quotMk hc' | quotLift hc' | recLet hc' | recFix hc' | natRec hc' =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    rw [hc] at hc'; cases hc'
  | cases hc' | casesReduced hc' | casesNat hc' =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    rw [hco] at hc'; cases hc'
  | eta heta =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    obtain ⟨ar, har, -⟩ := SimCases.etaSpine?_lt heta
    rw [SimCases.specialArity_defn hc rfl hco] at har; cases har
  | natZero =>
    cases hx
    obtain ⟨⟨cv, hcv, -⟩, -⟩ := H.natDecl
    rw [hc] at hcv; cases hcv
  | bvar | fvar | lam | letE | app | proj | litSmall | litBig | litVal | natSucc | mdata => cases hx

/-- An erasure of a spine of a definition that is not a recognized `casesOn`, at the closed level:
an erasure of the constant, other than `□`, applied to erasures of the arguments, or `□` applied
to erasures of the arguments after an erasable prefix. Reference: MetaRocq's `erases_mkApps_inv`
(`MR E/ErasureProperties.v:105`). -/
theorem spine_invM (H : MachineEnv E B lps σ lenv) {c : Name} {us : List Level} {d : DefinitionVal} {pre : Lean.Expr}
    (hc : findDecl σ.decls c = some (.defnInfo d)) (hco : σ.casesOn? c = none)
    (hrp : σ.recPre? (.defnInfo d) = some pre) :
    ∀ (as : List Lean.Expr) {tb : LBTerm}, ErasesMR E B lps σ .nil List.nil (mkAppN (.const c us) as.toArray) tb →
      (∃ hd as'', tb = mkApps hd as'' ∧ hd ≠ .box ∧ ErasesMR E B lps σ .nil List.nil (.const c us) hd ∧
        List.Forall₂ (ErasesMR E B lps σ .nil List.nil) as as'') ∨
      (∃ k as'', k ≤ as.length ∧ tb = mkApps .box as'' ∧
        ErasableS E B lps .nil List.nil (mkAppN (.const c us) (as.take k).toArray) ∧
        List.Forall₂ (ErasesMR E B lps σ .nil List.nil) (as.drop k) as'') := by
  have hsa := SimCases.specialArity_defn hc rfl hco
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro tb h
    rcases head_invM H hc hco hrp h with ⟨rfl, hb⟩ | rfl | ⟨x, b, t, rfl, -⟩
    · exact .inr ⟨0, [], Nat.le_refl _, rfl, hb, .nil⟩
    · exact .inl ⟨_, [], rfl, (fun h => by cases h), h, .nil⟩
    · exact .inl ⟨_, [], rfl, (fun h => by cases h), h, .nil⟩
  | append_singleton as a ih =>
    intro tb h
    rw [mkAppN_snoc'] at h
    have hns : ¬ ShortSpine σ (.app (mkAppN (.const c us) as.toArray) a) := by
      rintro ⟨c', us', ar, hfn, har, -⟩
      rw [show (Expr.app (mkAppN (.const c us) as.toArray) a).getAppFn = .const c us from
        SrcDefeq.getAppFn_mkAppN_const c us as] at hfn
      cases hfn
      rw [hsa] at har; cases har
    have hnc : ∀ c' us' cv, (mkAppN (.const c us) as.toArray).getAppFn = .const c' us' →
        findDecl σ.decls c' ≠ some (.ctorInfo cv) := by
      intro c' us' cv hfn hcv
      rw [SrcDefeq.getAppFn_mkAppN_const] at hfn
      cases hfn
      rw [hc] at hcv; cases hcv
    rcases app_invM H hns hnc h with ⟨rfl, hb⟩ | ⟨tf, ta, rfl, hf, ha⟩
    · refine .inr ⟨as.length + 1, [], by simp, rfl, ?_, by simp⟩
      rw [List.take_of_length_le (by simp), mkAppN_snoc']
      exact hb
    rcases ih hf with ⟨hd, as'', rfl, hnb, hhd, hall⟩ | ⟨k, as'', hk, rfl, hpe, hall⟩
    · exact .inl ⟨hd, as'' ++ [ta], (SimCases.mkApps_snoc _ _ _).symm, hnb, hhd,
        List.rel_append hall (.cons ha .nil)⟩
    · refine .inr ⟨k, as'' ++ [ta], by simp; omega, (SimCases.mkApps_snoc _ _ _).symm, ?_, ?_⟩
      · rwa [List.take_append_of_le_length hk]
      · rw [List.drop_append_of_le_length hk]
        exact List.rel_append hall (.cons ha .nil)




/-- An erasure of a term headed by no constant, applied to erasures of arguments, erases the
application. -/
theorem erasesM_apps {ws : List Lean.Expr} {avs : List LBTerm}
    (hall : List.Forall₂ (ErasesMR E B lps σ .nil List.nil) ws avs) :
    ∀ {f : Lean.Expr} {f' : LBTerm}, (∀ c us, f.getAppFn ≠ .const c us) →
      ErasesMR E B lps σ .nil List.nil f f' →
      ErasesMR E B lps σ .nil List.nil (mkAppN f ws.toArray) (mkApps f' avs) := by
  induction hall with
  | nil => intro _ _ _ h; exact h
  | @cons w a ws avs hw _ ih =>
    intro f f' hfn h
    rw [mkAppN_cons']
    exact ih (f := .app f w) (fun c us h' => hfn c us (by simpa [Expr.getAppFn] using h'))
      (.app (by rintro ⟨c, us, h', -⟩; exact hfn c us h') h hw)

/-- The unfolding of the fixpoint `F` of a definition with a compiled pre-definition: the head
applied to erasures of the arguments evaluates to an erasure of
the value of the pre-definition applied to the arguments' values; the λ□ fixpoint rule at the first
argument substitutes `F` for the fix variable (`ErasesMR.fixSubst`), and the induction hypothesis of
the pre-definition's evaluation concludes. Reference: the `eval_fix` case of MetaRocq's
`erases_correct` (`MR E/ErasureCorrectness.v:579`). -/
theorem unfold_simM (H : MachineEnv E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {c : Name} {d : DefinitionVal} {us : List Level} {pre v : Lean.Expr} {as vs : List Lean.Expr}
    {as'' : List LBTerm} {x : FVarId} {b : LBTerm} {t₁ : Metalean.Expr ζ lps.length 0}
    {hd : LBTerm}
    (hc : findDecl σ.decls c = some (.defnInfo d)) (hk0 : c ≠ ``Nat.add ∧ c ≠ ``Nat.shiftLeft)
    (hco : σ.casesOn? c = none)
    (hat : σ.isAtom c = false) (hax : σ.axiomatized (.defnInfo d) = false)
    (hrp : σ.recPre? (.defnInfo d) = some pre) (hpos : 0 < lamArity pre)
    (hca : ConstAt c (d.levelParams.map .param) pre)
    (hp : ∃ p : Metalean.Expr ζ d.levelParams.length 0, TrM E B d.levelParams .nil List.nil pre p)
    (ht₁ : TrM E B lps .nil List.nil (.const c us) t₁)
    (hbody : ErasesMR E B lps σ .nil ([(some x, .vfix t₁)] : MLCtx ζ lps.length 0) (Pure.instLevels d.levelParams us pre) b)
    (hcl : closedn 1 (toBvar x 0 b) = true) (hfv : ∀ y, hasFVar y (toBvar x 0 b) = false)
    (hhd : LBEvalS RNatS defaultFlags lenv hd (.fix [⟨fixDefName c, toBvar x 0 b, 0⟩] 0))
    (hdF : ErasesDepsMR E B σ lenv (.fix [⟨fixDefName c, toBvar x 0 b, 0⟩] 0))
    (hne : as ≠ []) (hlen' : as.length = vs.length) (hlen'' : as.length = as''.length)
    (harg : ∀ (i : Nat) a w a', as[i]? = some a → vs[i]? = some w → as''[i]? = some a' →
      ∃ z, ErasesMR E B lps σ .nil List.nil w z ∧ LBEvalS RNatS defaultFlags lenv a' z)
    (hdas : ∀ a' ∈ as'', ErasesDepsMR E B σ lenv a')
    {t₃ T₃ : Metalean.Expr ζ lps.length 0}
    (ht₃ : TrM E B lps .nil List.nil (mkAppN (Pure.instLevels d.levelParams us pre) vs.toArray) t₃)
    (hT₃ : E[.nil] ⊢ t₃ : T₃)
    (ihb : SimM E B lps σ lenv (mkAppN (Pure.instLevels d.levelParams us pre) vs.toArray) v) :
    ∃ vb, ErasesMR E B lps σ .nil List.nil v vb ∧ LBEvalS RNatS defaultFlags lenv (mkApps hd as'') vb ∧
      ∀ m, v = .lit (.natVal m) → vb = enc m := by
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
      ErasesMR E B lps σ Γ Δ (.const c us) F := fun _ _ =>
    .constFix hc rfl hco hat hax hrp hca ⟨p, hpT⟩ (.const hB hls) hbody hcl hfv
  have hfvpre : FVarsIn (fun _ => False) pre :=
    AbsFV.FVarsIn.mono (fun _ h => by simp [MLCtx.findF] at h) hpT.fvarsIn
  have he' : FVarsIn (· ≠ x) (Pure.instLevels d.levelParams us pre) :=
    AbsFV.FVarsIn_instLevels _ _ (AbsFV.FVarsIn.mono (fun _ h => h.elim) hfvpre)
  have htp : TrM E B lps .nil ([(some x, .vfix (.const η ls₁))] : MLCtx ζ lps.length 0)
      (Pure.instLevels d.levelParams us pre) (p{ls₁}) := by
    have := TrM.instL hls hpT
    exact TrM.dropF (by simpa [MLCtx.instL] using this) (drop_nil x _) he'
  have hcl0 : closedn 0 b = true := by simpa using ErasesMR.closed htp hbody
  have hFcl : closedn 0 F = true := by simp [hFdef, closedn, closednD, hcl]
  have hx : MLCtx.findFix ([(some x, .vfix (.const η ls₁))] : MLCtx ζ lps.length 0) x =
      some (.const η ls₁) := by
    simp [MLCtx.findFix, MLDecl.fixVal?]
  have hsubst := ErasesMR.fixSubst hFcl (fun c ci h => (AbsFV.closed_types henv hsub c ci h).2)
    (fun Γ Δ c' us' h => TrM.const_head henv hB h) hcF hk0 hbody hx (drop_single x _)
    he' (ConstAt_instLevels hnd hlu hca) hcl0
  -- the arguments' values
  have hstep : ∀ i, i < as.length → ∃ z, ∀ a w a', as[i]? = some a → vs[i]? = some w →
      as''[i]? = some a' → ErasesMR E B lps σ .nil List.nil w z ∧ LBEvalS RNatS defaultFlags lenv a' z := by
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
      ErasesMR E B lps σ .nil List.nil w z ∧ LBEvalS RNatS defaultFlags lenv a' z := by
    intro i z hz
    have hi : i < as.length := by rw [← havs]; exact (List.getElem?_eq_some_iff.mp hz).1
    exact ⟨vs[i], as''[i], List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega),
      havsR i z hz _ _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (by omega))
        (List.getElem?_eq_getElem (by omega))⟩
  have hvs : List.Forall₂ (ErasesMR E B lps σ .nil List.nil) vs avs :=
    CasesWhred.forall₂_of_getElem? (by omega) fun i w z hw hz => by
      obtain ⟨w', a', hw', -, he, -⟩ := hget i z hz
      rw [hw] at hw'; cases hw'; exact he
  have hev : List.Forall₂ (fun a' z => LBEvalS RNatS defaultFlags lenv a' z ∧ LBEvalS RNatS defaultFlags lenv z z) as'' avs :=
    CasesWhred.forall₂_of_getElem? (by omega) fun i a' z ha' hz => by
      obtain ⟨-, a'', -, ha'', -, hev⟩ := hget i z hz
      rw [ha'] at ha''; cases ha''; exact ⟨hev, Middle.LBoxNat.evalS_idem H.rgood hev⟩
  -- the erasure of the unfolded spine and its dependencies
  obtain ⟨nm, A, bd, bi, hlam⟩ := lam_of_lamArity hpos
  have hfn : ∀ c' us', (Pure.instLevels d.levelParams us pre).getAppFn ≠ .const c' us' := by
    intro c' us' h
    rw [hlam] at h
    cases h
  have herb := erasesM_apps hvs hfn hsubst
  have hdbody : ErasesDepsMR E B σ lenv (toBvar x 0 b) := by
    have hdF' : ErasesDepsMR E B σ lenv (.fix [⟨fixDefName c, toBvar x 0 b, 0⟩] 0) := hdF
    cases hdF' with
    | fix h => exact h _ (List.mem_singleton_self _)
  have hdeps : ErasesDepsMR E B σ lenv (mkApps (csubst F 0 (toBvar x 0 b)) avs) := by
    refine ErasesDepsMR.mkApps_iff.2 ⟨ErasesDepsMR.csubst hdF hdbody, fun z hz => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    obtain ⟨-, a', -, ha', -, hev⟩ := hget i _ (List.getElem?_eq_getElem hi)
    exact ErasesDepsMR.eval H.resDeps (hdas a' (List.mem_of_getElem? ha')) hev
  obtain ⟨vb, hvb, hevb, hnumb⟩ := ihb ht₃ ⟨T₃, hT₃⟩ herb hdeps
  refine ⟨vb, hvb, ?_⟩
  -- λ□: the fixpoint rule at the first argument, then the arguments replaced by their values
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
  obtain ⟨⟨hev₁, -⟩, -⟩ := List.forall₂_cons.1 hev
  have hfix : ∀ f', LBEvalS RNatS defaultFlags lenv (.app (csubst F 0 (toBvar x 0 b)) av₁) f' →
      LBEvalS RNatS defaultFlags lenv (.app hd av₁) f' := fun f' h =>
    LBEvalS.fix (argsv := []) rfl hhd (Middle.LBoxNat.evalS_idem H.rgood hev₁) rfl h
  have h1 := evalS_mkApps_head hfix rest vb hevb
  exact ⟨evalS_args_replace hev List.nil vb h1, hnumb⟩




end

end EraseProof.MachineMR
