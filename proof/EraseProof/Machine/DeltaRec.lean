import EraseProof.Machine.FixSubstM
import EraseProof.Machine.App
import EraseProof.Machine.Closed
import EraseProof.Machine.Levels
import EraseProof.Simulation.RecPre

/-!
# λ□ evaluation of spines (`LBEvalS`)

In an application spine that evaluates to `r`, the head may be replaced by a term with at least its
values (`evalS_mkApps_head`), and arguments that evaluate to themselves may be replaced by terms that
evaluate to them (`evalS_args_replace`); the result is again `r`. `□` applied to arguments that
evaluate is evaluated to `□` (`evalS_box_spine`, at the realizer `RNatS`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open EraseProof.SimRecPre
open Metalean (Defeq EnvWF TypeEq WHRed)

namespace EraseProof.Machine

/-! ## λ□ evaluation (`LBEvalS`) -/

section
variable {R : LcnfProof.Sim.Realizer} {fl : WcbvFlags} {L : GlobalDeclarations}

/-- An argument that evaluates to itself may be replaced by a term evaluating to it. -/
theorem evalS_app_argM {f a e r : LBTerm} (h : LBEvalS R fl L (.app f a) r)
    (hself : LBEvalS R fl L a a) (he : LBEvalS R fl L e a) : LBEvalS R fl L (.app f e) r := by
  have det : ∀ {a'}, LBEvalS R fl L a a' → a' = a := fun h' =>
    AsmNat.LBEvalD.deterministic h'.toD hself.toD
  cases h with
  | box h1 h2 => cases det h2; exact .box h1 he
  | beta h1 h2 h3 h4 => cases det h3; exact .beta h1 h2 he h4
  | fix h1 h2 h3 h4 h5 => cases det h3; exact .fix h1 h2 he h4 h5
  | fixValue h1 h2 h3 h4 h5 => cases det h3; exact .fixValue h1 h2 he h4 h5
  | fix' h1 h2 h3 h4 h5 => cases det h4; exact .fix' h1 h2 h3 he h5
  | construct h1 h2 h3 h4 h5 => cases det h5; exact .construct h1 h2 h3 h4 he
  | appCong h1 h2 h3 => cases det h3; exact .appCong h1 h2 he
  | atom h1 => simp [lbAtom] at h1
  | axPartial h1 h2 h3 h4 h5 => cases det h5; exact .axPartial h1 h2 h3 h4 he
  | axFull h1 h2 h3 h4 h5 h6 => cases det h5; exact .axFull h1 h2 h3 h4 he h6

/-- The function of an application may be replaced by a term with at least its values. -/
theorem evalS_app_funM {f f' a r : LBTerm} (h : LBEvalS R fl L (.app f a) r)
    (hf : ∀ v, LBEvalS R fl L f v → LBEvalS R fl L f' v) : LBEvalS R fl L (.app f' a) r := by
  cases h with
  | box h1 h2 => exact .box (hf _ h1) h2
  | beta h1 h2 h3 h4 => exact .beta (hf _ h1) h2 h3 h4
  | fix h1 h2 h3 h4 h5 => exact .fix h1 (hf _ h2) h3 h4 h5
  | fixValue h1 h2 h3 h4 h5 => exact .fixValue h1 (hf _ h2) h3 h4 h5
  | fix' h1 h2 h3 h4 h5 => exact .fix' h1 (hf _ h2) h3 h4 h5
  | construct h1 h2 h3 h4 h5 => exact .construct h1 h2 (hf _ h3) h4 h5
  | appCong h1 h2 h3 => exact .appCong (hf _ h1) h2 h3
  | atom h1 => simp [lbAtom] at h1
  | axPartial h1 h2 h3 h4 h5 => exact .axPartial (hf _ h1) h2 h3 h4 h5
  | axFull h1 h2 h3 h4 h5 h6 => exact .axFull (hf _ h1) h2 h3 h4 h5 h6

/-- The head of a spine may be replaced by a term with at least its values. -/
theorem evalS_mkApps_head {X Y : LBTerm} (hXY : ∀ f', LBEvalS R fl L X f' → LBEvalS R fl L Y f') :
    ∀ (rest : List LBTerm) (r : LBTerm), LBEvalS R fl L (mkApps X rest) r →
      LBEvalS R fl L (mkApps Y rest) r := by
  intro rest
  induction rest using List.reverseRecOn with
  | nil => exact hXY
  | append_singleton rest y ih =>
    intro r h
    rw [RecEval.mkApps_snoc] at h ⊢
    exact evalS_app_funM h (ih)

/-- Arguments of a spine may be replaced by terms that
evaluate to them, if they evaluate to themselves. -/
theorem evalS_args_replace {Hd : LBTerm} :
    ∀ {bs cs : List LBTerm}, List.Forall₂ (fun b c => LBEvalS R fl L b c ∧ LBEvalS R fl L c c) bs cs →
      ∀ (pre : List LBTerm) (r : LBTerm), LBEvalS R fl L (mkApps Hd (pre ++ cs)) r →
        LBEvalS R fl L (mkApps Hd (pre ++ bs)) r := by
  intro bs cs h
  induction h with
  | nil => exact fun _ _ h => h
  | @cons b c bs cs hbc _ ih =>
    intro pre r hr
    have h1 := ih (pre ++ [c]) r (by simpa using hr)
    rw [show pre ++ [c] ++ bs = (pre ++ [c]) ++ bs from rfl, RecEval.mkApps_append,
      RecEval.mkApps_snoc] at h1
    rw [show pre ++ b :: bs = (pre ++ [b]) ++ bs by simp, RecEval.mkApps_append, RecEval.mkApps_snoc]
    exact evalS_mkApps_head (fun f' hf' => evalS_app_argM hf' hbc.2 hbc.1) bs r h1

end

/-! ## The spine of a definition -/

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations}

/-- `ms` is the block of `c`, whose members have the level parameters `lvls`, at the levels `us`: `c` is its member `i`, and the
bodies are erasures of the pre-definitions (the premises of the rule `ErasesM.constFix`). -/
structure BlockErasesM (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) (σ : EvalEnv) (lvls : List Name) (us : List Level)
    (c : Name) (ms : List (FixMember ζ lps.length)) (i : Nat) : Prop where
  block : FixBlock E B lps σ lvls us ms
  at_ : ∃ m, ms[i]? = some m ∧ m.name = c
  bodies : ∀ m ∈ ms, ErasesM E B lps σ .nil (fixCtx ms) (Pure.instLevels lvls us m.pre) m.b
  closed : closedn 0 (.fix (fixDefs ms) i) = true
  noFVar : ∀ y, hasFVar y (.fix (fixDefs ms) i) = false

/-- The block of a declaration of the λ□ environment, at the levels of a use of the constant. -/
theorem BlockErasesM.instL (H : MachineEnv E B lps σ lenv) (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) {c : Name} {d : DefinitionVal} {us : List Level} {ms : List (FixMember ζ d.levelParams.length)}
    {i : Nat} {m : FixMember ζ d.levelParams.length} {ls : Fin d.levelParams.length → Metalean.Level lps.length}
    (hls : TrLevels lps us d.levelParams.length = some ls)
    (hB : FixBlock E B d.levelParams σ d.levelParams (d.levelParams.map .param) ms) (hi : ms[i]? = some m) (hm : m.name = c)
    (hb : ∀ m' ∈ ms, ErasesM E B d.levelParams σ .nil (fixCtx ms) m'.pre m'.b)
    (hcl : closedn 0 (.fix (fixDefs ms) i) = true) (hfv : ∀ y, hasFVar y (.fix (fixDefs ms) i) = false)
    (hnd : d.levelParams.Nodup) (hlu : us.length = d.levelParams.length) :
    BlockErasesM E B lps σ d.levelParams us c (ms.map (·.instL ls)) i where
  block := by
    have h := hB.instL hls
    rwa [map_param_instLevel hnd hlu] at h
  at_ := ⟨m.instL ls, by rw [List.getElem?_map, hi]; rfl, hm⟩
  bodies m' hm' := by
    obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.1 hm'
    obtain ⟨p, hpT⟩ := hB.tr m₀ hm₀
    have h := ErasesM.instL_gen H henv hE hsub hls (hb m₀ hm₀) (RelLevels.TrM.lvlOK henv hE hsub hpT)
    rwa [← fixCtx_instL] at h
  closed := by rw [fixDefs_instL]; exact hcl
  noFVar := by rw [fixDefs_instL]; exact hfv

/-- The body of a member with the fixpoints of the block substituted for the fix variables is an erasure of the member's
pre-definition: each step is `ErasesM.fixSubst`. Reference: `erases_subst0` (`MR E/ESubstitution.v:612`). -/
theorem BlockErasesM.unfold (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) {lvls : List Name}
    {us : List Level} {c : Name} {ms : List (FixMember ζ lps.length)} {i : Nat} (h : BlockErasesM E B lps σ lvls us c ms i)
    (hok : ∀ m ∈ ms, FixMemberOK σ m) {m : FixMember ζ lps.length} (hm : m ∈ ms) :
    ErasesM E B lps σ .nil List.nil (Pure.instLevels lvls us m.pre)
      (substl (fixSubst (fixDefs ms)) (absFix (ms.map (·.x)) m.b)) := by
  have hF : ∀ (k : Nat) (m' : FixMember ζ lps.length), ms[k]? = some m' → ∀ {n : Nat} (Γ : Metalean.Ctx ζ lps.length 0 n)
      (Δ : MLCtx ζ lps.length n), ErasesM E B lps σ Γ Δ (.const m'.name us) (.fix (fixDefs ms) k) := by
    intro k m' hk n Γ Δ
    have hk' := hok m' (List.mem_of_getElem? hk)
    obtain ⟨d, h1, h5, h6, h7⟩ := h.block.defn (List.mem_of_getElem? hk) hk'.toC
    subst h7
    exact .constFix h1 rfl hk'.2.1 hk'.2.2.1 h5 h6 h.block hk rfl h.bodies h.closed h.noFVar
  have hcl0 : closedn 0 m.b = true := by
    obtain ⟨p, hp⟩ := h.block.tr_inst henv hsub hm (hok m hm).toC
    have := ErasesM.closed (trM_fixCtx hp (h.block.pre_noFVar hm) ms) (h.bodies m hm)
    rwa [show (fixCtx ms).countP (·.1.isNone) = 0 by simp [fixCtx, List.countP_eq_zero]] at this
  have key := substFix_induct (F := fun k => .fix (fixDefs ms) k) (ms := ms)
    (Q := fun Δ r => ErasesM E B lps σ .nil Δ (Pure.instLevels lvls us m.pre) r ∧ closedn 0 r = true)
    (fun k m' r hk ⟨h1, h2⟩ => by
      have hm' := List.mem_of_getElem? hk
      obtain ⟨kind, nl, η, ls, ht, hinj⟩ := h.block.const_t henv hsub hm' (hok m' hm').toC
      refine ⟨ErasesM.fixSubst (show closedn 0 (.fix (fixDefs ms) k) = true from h.closed) (fun c ci h => (AbsFV.closed_types henv hsub c ci h).2) hinj (hF k m' hk)
        (hok m' hm').2.2.2 h1 (by rw [findFix_fixCtx_take h.block.vars hk, ht])
        (by rw [fixCtx_take_succ hk]; exact drop_last _ _ _) (h.block.pre_noFVar hm _)
        (h.block.constAt_inst henv hE hsub hm (hok m hm).toC hm') h2, ?_⟩
      exact TargetLift.closedn_csubst (show closedn 0 (.fix (fixDefs ms) k) = true from h.closed) _ 0 0 (Steps.closedn_toBvar _ _ 0 h2) (Nat.le_refl _))
    ms.length (Nat.le_refl _) m.b (by rw [List.take_length]; exact ⟨h.bodies m hm, hcl0⟩)
  rw [substl_absFix _ _ _ (by simp [fixSubst, length_fixDefs])]
  · simpa [fixSubst, length_fixDefs] using key.1
  · intro F hF' y
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hF'
    exact h.noFVar y

/-- An erasure of a definition that is not a recognized `casesOn`, at the closed level: `□`, the λ□
constant, or the fixpoint of its block (`ErasesM.constFix`). -/
theorem head_invM (H : MachineEnv E B lps σ lenv) {c : Name} {us : List Level} {d : DefinitionVal}
    (hc : findDecl σ.decls c = some (.defnInfo d)) (hco : σ.casesOn? c = none)
    {hd : LBTerm}
    (h : ErasesM E B lps σ .nil List.nil (.const c us) hd) :
    (hd = .box ∧ ErasableS E B lps .nil List.nil (.const c us)) ∨ hd = .const (toKername c) ∨
    ∃ ms i, hd = .fix (fixDefs ms) i ∧ BlockErasesM E B lps σ d.levelParams us c ms i := by
  generalize hx : Expr.const c us = e at h
  cases h with
  | const => cases hx; exact .inr (.inl rfl)
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | fixVar _ _ hF => simp [MLCtx.findFix] at hF
  | constFix hci _ _ _ _ _ hB hi hn hb hcl hfv =>
    cases hx
    rw [hc] at hci; cases hci
    exact .inr (.inr ⟨_, _, rfl, hB, ⟨_, hi, hn⟩, hb, hcl, hfv⟩)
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
to erasures of the arguments after an erasable prefix. Reference: `erases_mkApps_inv`
(`MR E/ErasureProperties.v:105`). -/
theorem spine_invM (H : MachineEnv E B lps σ lenv) {c : Name} {us : List Level} {d : DefinitionVal} {pre : Lean.Expr}
    (hc : findDecl σ.decls c = some (.defnInfo d)) (hco : σ.casesOn? c = none)
    (hrp : σ.recPre? (.defnInfo d) = some pre) :
    ∀ (as : List Lean.Expr) {tb : LBTerm}, ErasesM E B lps σ .nil List.nil (mkAppN (.const c us) as.toArray) tb →
      (∃ hd as'', tb = mkApps hd as'' ∧ hd ≠ .box ∧ ErasesM E B lps σ .nil List.nil (.const c us) hd ∧
        List.Forall₂ (ErasesM E B lps σ .nil List.nil) as as'') ∨
      (∃ k as'', k ≤ as.length ∧ tb = mkApps .box as'' ∧
        ErasableS E B lps .nil List.nil (mkAppN (.const c us) (as.take k).toArray) ∧
        List.Forall₂ (ErasesM E B lps σ .nil List.nil) (as.drop k) as'') := by
  have hsa := SimCases.specialArity_defn hc rfl hco
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro tb h
    rcases head_invM H hc hco h with ⟨rfl, hb⟩ | rfl | ⟨ms, i, rfl, -⟩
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



/-- `□` applied to evaluating arguments evaluates to `□`. -/
theorem evalS_box_spine :
    ∀ (l : List LBTerm), (∀ a ∈ l, ∃ r, LBEvalS RNatS defaultFlags lenv a r) →
      LBEvalS RNatS defaultFlags lenv (mkApps .box l) .box := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _; exact .atom rfl
  | append_singleton l x ih =>
    intro h
    rw [SimCases.mkApps_snoc]
    obtain ⟨r, hr⟩ := h x (by simp)
    exact .box (ih fun a ha => h a (by simp [ha])) hr

/-- An erasure of a term headed by no constant, applied to erasures of arguments, erases the
application. -/
theorem erasesM_apps {ws : List Lean.Expr} {avs : List LBTerm}
    (hall : List.Forall₂ (ErasesM E B lps σ .nil List.nil) ws avs) :
    ∀ {f : Lean.Expr} {f' : LBTerm}, (∀ c us, f.getAppFn ≠ .const c us) →
      ErasesM E B lps σ .nil List.nil f f' →
      ErasesM E B lps σ .nil List.nil (mkAppN f ws.toArray) (mkApps f' avs) := by
  induction hall with
  | nil => intro _ _ _ h; exact h
  | @cons w a ws avs hw _ ih =>
    intro f f' hfn h
    rw [mkAppN_cons']
    exact ih (f := .app f w) (fun c us h' => hfn c us (by simpa [Expr.getAppFn] using h'))
      (.app (by rintro ⟨c, us, h', -⟩; exact hfn c us h') h hw)


/-- The unfolding of the fixpoint `F` of a definition with a compiled pre-definition (the port of
`SimRecPre.unfold_sim`): the head applied to erasures of the arguments evaluates to an erasure of
the value of the pre-definition applied to the arguments' values; `eval_fix` at the first argument
substitutes `F` for the fix variable (`ErasesM.fixSubst`), and the induction hypothesis of the
pre-definition's evaluation concludes. Reference: the `eval_fix` case of `erases_correct`
(`MR E/ErasureCorrectness.v:579`). -/
theorem unfold_simM (H : MachineEnv E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {c : Name} {d : DefinitionVal} {us : List Level} {pre v : Lean.Expr} {as vs : List Lean.Expr}
    {as'' : List LBTerm} {ms : List (FixMember ζ lps.length)} {i : Nat}
    {hd : LBTerm}
    (hc : findDecl σ.decls c = some (.defnInfo d)) (hk0 : c ≠ ``Nat.add ∧ c ≠ ``Nat.shiftLeft)
    (hco : σ.casesOn? c = none)
    (hat : σ.isAtom c = false) (hax : σ.axiomatized (.defnInfo d) = false)
    (hrp : σ.recPre? (.defnInfo d) = some pre) (hpos : 0 < lamArity pre)
    (hBk : BlockErasesM E B lps σ d.levelParams us c ms i)
    (hhd : LBEvalS RNatS defaultFlags lenv hd (.fix (fixDefs ms) i))
    (hdF : ErasesDepsM E B σ lenv (.fix (fixDefs ms) i))
    (hne : as ≠ []) (hlen' : as.length = vs.length) (hlen'' : as.length = as''.length)
    (harg : ∀ (i : Nat) a w a', as[i]? = some a → vs[i]? = some w → as''[i]? = some a' →
      ∃ z, ErasesM E B lps σ .nil List.nil w z ∧ LBEvalS RNatS defaultFlags lenv a' z)
    (hdas : ∀ a' ∈ as'', ErasesDepsM E B σ lenv a')
    {t₃ T₃ : Metalean.Expr ζ lps.length 0}
    (ht₃ : TrM E B lps .nil List.nil (mkAppN (Pure.instLevels d.levelParams us pre) vs.toArray) t₃)
    (hT₃ : E[.nil] ⊢ t₃ : T₃)
    (ihb : SimM E B lps σ lenv (mkAppN (Pure.instLevels d.levelParams us pre) vs.toArray) v) :
    ∃ vb, ErasesM E B lps σ .nil List.nil v vb ∧ LBEvalS RNatS defaultFlags lenv (mkApps hd as'') vb ∧
      ∀ m, v = .lit (.natVal m) → vb = enc m := by
  -- the body with the fixpoints of the block substituted for the fix variables
  obtain ⟨m, hi, hmc⟩ := hBk.at_
  have hmm := List.mem_of_getElem? hi
  obtain rfl : m.pre = pre := by
    obtain ⟨ci, h1, h6, -⟩ := hBk.block.decl m hmm
    rw [hmc, hc] at h1
    cases h1
    rw [hrp] at h6
    cases h6
    rfl
  have hok : FixMemberOK σ m := by
    unfold FixMemberOK
    rw [hmc]
    refine ⟨fun ci h1 => ?_, hco, hat, hk0⟩
    rw [hc] at h1
    cases h1
    exact ⟨rfl, hax⟩
  have hsubst := hBk.unfold henv hE hsub (hBk.block.ok hmm hok) hmm
  set G : LBTerm := substl (fixSubst (fixDefs ms)) (absFix (ms.map (·.x)) m.b) with hG
  -- the arguments' values
  have hstep : ∀ i, i < as.length → ∃ z, ∀ a w a', as[i]? = some a → vs[i]? = some w →
      as''[i]? = some a' → ErasesM E B lps σ .nil List.nil w z ∧ LBEvalS RNatS defaultFlags lenv a' z := by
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
      ErasesM E B lps σ .nil List.nil w z ∧ LBEvalS RNatS defaultFlags lenv a' z := by
    intro i z hz
    have hi : i < as.length := by rw [← havs]; exact (List.getElem?_eq_some_iff.mp hz).1
    exact ⟨vs[i], as''[i], List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega),
      havsR i z hz _ _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (by omega))
        (List.getElem?_eq_getElem (by omega))⟩
  have hvs : List.Forall₂ (ErasesM E B lps σ .nil List.nil) vs avs :=
    CasesWhred.forall₂_of_getElem? (by omega) fun i w z hw hz => by
      obtain ⟨w', a', hw', -, he, -⟩ := hget i z hz
      rw [hw] at hw'; cases hw'; exact he
  have hev : List.Forall₂ (fun a' z => LBEvalS RNatS defaultFlags lenv a' z ∧ LBEvalS RNatS defaultFlags lenv z z) as'' avs :=
    CasesWhred.forall₂_of_getElem? (by omega) fun i a' z ha' hz => by
      obtain ⟨-, a'', -, ha'', -, hev⟩ := hget i z hz
      rw [ha'] at ha''; cases ha''; exact ⟨hev, Middle.LBoxNat.evalS_idem H.rgood hev⟩
  -- the erasure of the unfolded spine and its dependencies
  obtain ⟨nm, A, bd, bi, hlam⟩ := lam_of_lamArity hpos
  have hfn : ∀ c' us', (Pure.instLevels d.levelParams us m.pre).getAppFn ≠ .const c' us' := by
    intro c' us' h
    rw [hlam] at h
    cases h
  have herb := erasesM_apps hvs hfn hsubst
  have hdG : ErasesDepsM E B σ lenv G := by
    cases hdF with
    | fix h =>
      refine ErasesDepsM.substl (fun F hF => ?_) (h _ (List.mem_of_getElem? (getElem?_fixDefs hi)))
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hF
      exact .fix h
  have hdeps : ErasesDepsM E B σ lenv (mkApps G avs) := by
    refine ErasesDepsM.mkApps_iff.2 ⟨hdG, fun z hz => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    obtain ⟨-, a', -, ha', -, hev⟩ := hget i _ (List.getElem?_eq_getElem hi)
    exact ErasesDepsM.eval H.resDeps (hdas a' (List.mem_of_getElem? ha')) hev
  obtain ⟨vb, hvb, hevb, hnumb⟩ := ihb ht₃ ⟨T₃, hT₃⟩ herb hdeps
  refine ⟨vb, hvb, ?_⟩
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
  obtain ⟨⟨hev₁, -⟩, -⟩ := List.forall₂_cons.1 hev
  have hcu : cunfoldFix (fixDefs ms) i = some (0, G) := by
    simp only [cunfoldFix, getElem?_fixDefs hi, Option.map_some, hG]
  have hfix : ∀ f', LBEvalS RNatS defaultFlags lenv (.app G av₁) f' →
      LBEvalS RNatS defaultFlags lenv (.app hd av₁) f' := fun f' h =>
    LBEvalS.fix (argsv := []) rfl hhd (Middle.LBoxNat.evalS_idem H.rgood hev₁) hcu h
  have h1 := evalS_mkApps_head hfix rest vb hevb
  exact ⟨evalS_args_replace hev List.nil vb h1, hnumb⟩


/-- The `deltaRec` case of `erases_correct`: a definition erased through its compiled
pre-definition, applied to as many arguments as the pre-definition has leading λs. The spine
erases to `□` after an erasable prefix (then the spine and its value are erasable), or to the
erasure of the constant applied to erasures of the arguments: the λ□ constant, whose declaration
is the fixpoint of `ErasesDecl`, instantiated at the constant's levels (`Erases.instL_gen`), or
the fixpoint itself (`Erases.constFix`); `SimRecPre.unfold_sim` unfolds it. The pre-definition's
application has a typed translation by the conversion premise. Reference: the `eval_fix` case of
`erases_correct` (`MR E/ErasureCorrectness.v:579`). -/
theorem simM_deltaRec (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (hinj : KernameInj σ.decls) {c : Name} {ci : ConstantInfo}
    {us : List Level} {pre v : Lean.Expr} {as vs : List Lean.Expr}
    (hk : kernelOp? c = none) (hc : findDecl σ.decls c = some ci) (hdef : ci.isDefinition = true)
    (hco : σ.casesOn? c = none) (hat : σ.isAtom c = false) (hax : σ.axiomatized ci = false)
    (hrp : σ.recPre? ci = some pre) (hpos : 0 < lamArity pre) (hlen : as.length = lamArity pre)
    (hlen' : as.length = vs.length)
    (hev : ∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → SrcEvalM σ (SrcConv E B lps) a w)
    (hconv : SrcConv E B lps (mkAppN (.const c us) vs.toArray)
      (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray))
    (hb : SrcEvalM σ (SrcConv E B lps)
      (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v)
    (ih : ∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → SimM E B lps σ lenv a w)
    (ihb : SimM E B lps σ lenv (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hk0 : c ≠ ``Nat.add ∧ c ≠ ``Nat.shiftLeft :=
    ⟨(by rintro rfl; rw [kernelOp_add] at hk; cases hk),
      (by rintro rfl; rw [kernelOp_shiftLeft] at hk; cases hk)⟩
  obtain ⟨d, rfl⟩ : ∃ d, ci = .defnInfo d := by
    cases ci <;> first | exact ⟨_, rfl⟩ | cases hdef
  obtain ⟨η, hB, -⟩ := henv.lookup_def (SrcDefeq.findDecl_sub hsub hc)
  have hns : ¬ SpecialHead B (.const c us) := fun ⟨_, _, _, hfn, hb', hs⟩ => by
    cases hfn; rw [hB] at hb'; cases hb'; cases hs
  have hsrc : SrcEvalM σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
    .deltaRec hk hc hdef hco hat hax hrp hpos hlen hlen' hev hconv hb
  have hne : as ≠ [] := fun h => by subst h; simp at hlen; omega
  obtain ⟨⟨th, hth⟩, hargs⟩ := spine_tr hE hns as he ht
  -- every erasure of an argument evaluates to an erasure of its value
  have harg : ∀ (i : Nat) a w a', as[i]? = some a → vs[i]? = some w →
      ErasesM E B lps σ .nil List.nil a a' → ErasesDepsM E B σ lenv a' →
      ∃ z, ErasesM E B lps σ .nil List.nil w z ∧ LBEvalS RNatS defaultFlags lenv a' z := by
    intro i a w a' ha hw hea hda
    obtain ⟨a₀, A, ha₀, hA⟩ := hargs i a ha
    obtain ⟨z, hz, hevz, -⟩ := ih i a w ha hw ha₀ ⟨A, hA⟩ hea hda
    exact ⟨z, hz, hevz⟩
  rcases spine_invM H hc hco hrp as her with ⟨hd, as'', rfl, hnb, hhd, hall⟩ |
    ⟨k, as'', hk, rfl, hpe, hall⟩
  · obtain ⟨hdh, hdas⟩ := ErasesDepsM.mkApps_iff.1 hdeps
    -- the typed translation of the pre-definition's application
    have hS : List.Forall₂ (SrcDefeq.Sound E B lps) as vs :=
      CasesWhred.forall₂_of_getElem? hlen' fun i a w h1 h2 => by
        intro t T he ht
        exact sr he ht (hev i a w h1 h2)
    obtain ⟨t₂, ht₂, hd₂⟩ := SrcDefeq.apps_sound hE hS hns (fun he ht => ⟨_, he, ht⟩) he ht
    obtain ⟨t₃, ht₃, hd₃⟩ := hconv ht₂ hd₂.right
    have hlen'' : as.length = as''.length := hall.length_eq
    have harg' : ∀ (i : Nat) a w a', as[i]? = some a → vs[i]? = some w → as''[i]? = some a' →
        ∃ z, ErasesM E B lps σ .nil List.nil w z ∧ LBEvalS RNatS defaultFlags lenv a' z :=
      fun i a w a' ha hw ha' => harg i a w a' ha hw (forall₂_getElem? hall i a a' ha ha')
        (hdas a' (List.mem_of_getElem? ha'))
    rcases head_invM H hc hco hhd with ⟨rfl, -⟩ | rfl | ⟨ms, i, rfl, hBk⟩
    · exact absurd rfl hnb
    · -- the λ□ constant: its declaration is the fixpoint, at the definition's level parameters
      generalize hk : toKername c = kn at hdh
      cases hdh with
      | natRec =>
        obtain ⟨rv, hrv⟩ := H.natRecKn c _ hc hk
        cases hrv
      | @const c' ci' cb hfd₂ hl hdecl hbody =>
      cases hinj c c' (by rw [hc]; rfl) (by rw [hfd₂]; rfl) hk
      rw [hc] at hfd₂
      cases hfd₂
      simp only [ErasesDeclM, ConstantInfo.value?] at hdecl
      rcases hdecl with ⟨hax', -⟩ | ⟨-, hrp', -⟩ |
        ⟨-, pre', ms, i, m, -, hcb, hFB, hi, hm, hb₀, hcl, hfv⟩
      · rw [hax] at hax'; cases hax'
      · rw [hrp] at hrp'; cases hrp'
      obtain ⟨ls, rfl, hls⟩ := SrcDefeq.trM_const_inv' hB hth
      have hlu : us.length = d.levelParams.length :=
        RelLevels.TrM.lvlOK henv hE hsub hth _ hc (.inr (.inl ⟨_, rfl⟩))
      have hname : (ConstantInfo.defnInfo d).name = c := (findDecl_eq_some hc).2
      have hBk := BlockErasesM.instL H henv hE hsub hls hFB hi (hm.trans hname) hb₀ hcl hfv
        (henv.levelParams_nodup (findDecl_eq_some (SrcDefeq.findDecl_sub hsub hc)).1) hlu
      refine unfold_simM H henv hE hsub hc hk0 hco hat hax hrp hpos hBk ?_ ?_ hne hlen' hlen'' harg' hdas ht₃ hd₃.right ihb
      · erw [fixDefs_instL]; exact .delta hl hcb (.atom rfl)
      · erw [fixDefs_instL]; exact hbody _ hcb
    · exact unfold_simM H henv hE hsub hc hk0 hco hat hax hrp hpos hBk (.atom rfl)
        hdh hne hlen' hlen'' harg' hdas ht₃ hd₃.right ihb
  · -- `□` after an erasable prefix: the spine is erasable, and so is its value
    have hwhole : ErasableS E B lps .nil List.nil (mkAppN (.const c us) as.toArray) := by
      have h := erasable_spine hE (f := mkAppN (.const c us) (as.take k).toArray)
        (fun l => by rw [mkAppN_mkAppN]; exact spine_not_special hns _) hpe (as.drop k)
        (t := t) (T := T) (by rw [mkAppN_mkAppN, List.take_append_drop]; exact he) ht
      rwa [mkAppN_mkAppN, List.take_append_drop] at h
    have hdas := (ErasesDepsM.mkApps_iff.1 hdeps).2
    have hEv := ErasableS.evalM sr hsrc hwhole
    refine ⟨.box, .box hEv, evalS_box_spine _ ?_, fun k hk => ?_⟩
    swap
    · subst hk; exact absurd hEv (H.natNE _ (.lit k))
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
    exact ⟨z, hz⟩


end

end EraseProof.Machine
