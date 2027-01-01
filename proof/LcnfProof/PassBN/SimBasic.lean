import LcnfProof.PassBN.Steps

/-!
#Simulation lemmas of pass B: variables, `□`, constructors, `let`, application

`TermSim lenv P O R ρ t v`: if `compileTerm Γ t` succeeds from the state `st`, the free indices of
`t` are live variables of `Γ`, `σ` is related to `ρ` along `Γ`, binds no variable numbered from
`st.nextVar` on and not `deadVar`, the constants of `t` are in `R`, and the program `P` and the
origins `O` contain those produced (`StIn`), then the context and the atom simulate `v`
(`TermOut`). One lemma per rule of `EvalEnv`, from the statements for the premises.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

variable {lenv : GlobalDeclarations} {P : IProg} {O : Name → Option Origin}

/-- The simulation statement for the derivation `EvalEnv lenv ρ t v`. -/
def TermSim (lenv : GlobalDeclarations) (P : IProg) (O : Name → Option Origin)
    (R : List Kername) (ρ : List EVal) (t : LBTerm) (v : EVal) : Prop :=
  ∀ (Γ : List FVarId) (σ : IEnv) (st st' : St) (ctx : Ctx) (a : Atom),
    (∀ kn ∈ constsOf t, kn ∈ R) → ScopedIn Γ t → EnvRel lenv O ρ Γ σ →
    FreshFrom st.nextVar σ → IEnv.find? σ deadVar = none →
    runM (compileTerm Γ t) lenv st = .ok ((ctx, a), st') → StIn P O st' →
    TermOut lenv P O v σ st.nextVar st'.nextVar ctx a

theorem StIn.mono {st st' : St} (h : StIn P O st') (hle : St.Le st st') : StIn P O st := by
  obtain ⟨⟨ds, hds⟩, ⟨os, hos⟩, _⟩ := hle
  refine ⟨fun d hd => h.1 d ?_, fun f o hf => h.2 f o ?_⟩
  · rw [hds]; exact List.mem_append_left _ hd
  · rw [hos]; exact List.mem_append_right _ hf

theorem EnvRel.cons {ρ : List EVal} {Γ : List FVarId} {σ : IEnv} {x : FVarId} {v : EVal}
    {w : IVal} (h : EnvRel lenv O ρ Γ σ) (hx : IEnv.find? σ x = some w) (hw : W lenv O v w) :
    EnvRel lenv O (v :: ρ) (x :: Γ) σ := by
  refine ⟨by simp [h.1], fun i y hi hy => ?_⟩
  cases i with
  | zero => simp at hi; subst hi; exact ⟨v, w, rfl, hx, hw⟩
  | succ i => simpa using h.2 i y (by simpa using hi) hy

theorem TermOut.mono {v : EVal} {σ : IEnv} {n n' n'' : Nat} {ctx : Ctx} {a : Atom}
    (h : TermOut lenv P O v σ n n' ctx a) (hn : n' ≤ n'') : TermOut lenv P O v σ n n'' ctx a := by
  intro k Q hk
  exact h k Q fun δ hd ha => hk δ (hd.mono (Nat.le_refl _) hn) ha

theorem find?_ne_deadVar {σ : IEnv} {x : FVarId} {w : IVal} (h : IEnv.find? σ x = some w)
    (hd : IEnv.find? σ deadVar = none) : x ≠ deadVar := by
  rintro rfl; rw [h] at hd; cases hd

/-! ## Variables, `□`, constructors -/

theorem sim_bvar {R : List Kername} {ρ : List EVal} {i : Nat} {v : EVal} (hv : ρ[i]? = some v) :
    TermSim lenv P O R ρ (.bvar i) v := by
  intro Γ σ st st' ctx a _ hsc hρ _ _ hc _
  simp only [compileTerm] at hc
  split at hc
  · rename_i x hx
    simp only [runM_pure_ok, Prod.mk.injEq] at hc
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
    obtain ⟨x', hx', hxd⟩ := hsc i (by simp [occ])
    rw [hx] at hx'; cases hx'
    obtain ⟨v', w, hv', hw, hW⟩ := hρ.2 i x hx hxd
    rw [hv] at hv'; cases hv'
    intro k Q hk
    exact hk [] DomIn.nil ⟨w, hw, hW⟩
  · cases hc

theorem sim_box (H : CodeHyp lenv P) {R : List Kername} {ρ : List EVal} :
    TermSim lenv P O R ρ .box .box := by
  intro Γ σ st st' ctx a _ _ _ _ _ hc _
  simp only [compileTerm, boxV, bindV] at hc
  obtain ⟨⟨c, y⟩, st1, h1, h2⟩ := runM_bind_ok.mp hc
  obtain ⟨y', st2, h3, h4⟩ := runM_bind_ok.mp h1
  obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h3
  simp only [runM_pure_ok, Prod.mk.injEq] at h4 h2
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h4
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
  intro k Q hk
  obtain ⟨m, R, hm, hQ⟩ := hk [(pbVar st.nextVar, .pap boxName [])]
    (DomIn.cons (Nat.le_refl _) (by simp) DomIn.nil) ⟨_, IEnv.find?_cons_self, W.box⟩
  have hlet : Impure.evalLet P 1 σ (.pap boxName #[]) = .ok (.pap boxName []) := by
    simp [Impure.evalLet, Impure.argVals, H.box_arity, bind, Res.bind, pure]
  obtain ⟨m1, hm1⟩ := evalCode_letV hlet hm
  exact ⟨m1, R, hm1, hQ⟩

/-- A term compiled to a literal `num n`: its value encodes `n`. -/
theorem sim_lit {R : List Kername} {ρ : List EVal} {t : LBTerm} {v : EVal} {n : Nat}
    (hv : decV v = some n)
    (ht : ∀ Γ, compileTerm Γ t =
      (do let (c, x) ← bindV (.lit (.nat n)); return (c, Atom.var x))) :
    TermSim lenv P O R ρ t v := by
  intro Γ σ st st' ctx a _ _ _ _ _ hc _
  rw [ht] at hc
  simp only [bindV] at hc
  obtain ⟨⟨c, y⟩, st1, h1, h2⟩ := runM_bind_ok.mp hc
  obtain ⟨y', st2, h3, h4⟩ := runM_bind_ok.mp h1
  obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h3
  simp only [runM_pure_ok, Prod.mk.injEq] at h4 h2
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h4
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
  intro k Q hk
  obtain ⟨m, R, hm, hQ⟩ := hk [(pbVar st.nextVar, .num n)]
    (DomIn.cons (Nat.le_refl _) (by simp) DomIn.nil) ⟨_, IEnv.find?_cons_self, W.num hv⟩
  have hlet : Impure.evalLet P 1 σ (.lit (.nat n)) = .ok (.num n) := by
    simp [Impure.evalLet, litVal]
  obtain ⟨m1, hm1⟩ := evalCode_letV hlet hm
  exact ⟨m1, R, hm1, hQ⟩

/-- A primitive integer: the literal of its value. -/
theorem sim_primLit {R : List Kername} {ρ : List EVal} {p : PrimVal} :
    TermSim lenv P O R ρ (.prim p) (.prim p) := by
  obtain ⟨tg, b⟩ := p
  cases tg
  exact sim_lit (n := b.toNat) rfl (fun Γ => by simp only [compileTerm])

theorem sim_construct {R : List Kername} {ρ : List EVal} {ind : InductiveId} {c : Nat}
    (hl : (lookupCtor lenv ind c).isSome = true) :
    TermSim lenv P O R ρ (.construct ind c []) (.con ind c []) := by
  intro Γ σ st st' ctx a _ _ _ _ _ hc _
  simp only [compileTerm, ctorArity] at hc
  obtain ⟨ar, st1, h1, h2⟩ := runM_bind_ok.mp hc
  obtain ⟨lenv', st2, h3, h4⟩ := runM_bind_ok.mp h1
  cases h3
  obtain ⟨⟨mib, oib, cb⟩, hl'⟩ := Option.isSome_iff_exists.mp hl
  simp only [hl', runM_pure_ok] at h4
  obtain ⟨rfl, rfl⟩ := h4
  simp only [runM_pure_ok, Prod.mk.injEq] at h2
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
  intro k Q hk
  refine hk [] DomIn.nil ⟨[], [], mib, oib, cb, rfl, rfl, .nil, hl', rfl, ?_⟩
  by_cases h0 : mib.npars + cb.nargs = 0
  · exact Or.inr ⟨rfl, h0⟩
  · exact Or.inl (by simp; omega)

/-! ## `let` -/

theorem sim_letIn (H : CodeHyp lenv P) {R : List Kername} {ρ : List EVal} {na : BinderName}
    {b0 b1 : LBTerm} {v0 v : EVal} (ih0 : TermSim lenv P O R ρ b0 v0)
    (ih1 : TermSim lenv P O R (v0 :: ρ) b1 v) : TermSim lenv P O R ρ (.letIn na b0 b1) v := by
  intro Γ σ st st' ctx a hR hsc hρ hfr hdead hc hst
  simp only [compileTerm] at hc
  obtain ⟨⟨c0, a0⟩, st1, h1, h2⟩ := runM_bind_ok.mp hc
  obtain ⟨⟨c0', x⟩, st2, h3, h4⟩ := runM_bind_ok.mp h2
  obtain ⟨⟨c1, a1⟩, st3, h5, h6⟩ := runM_bind_ok.mp h4
  simp only [runM_pure_ok, Prod.mk.injEq] at h6
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h6
  have le1 := (compileTerm_mono Γ b0).le _ _ _ _ h1
  have le2 := (Mono.mat _).le _ _ _ _ h3
  have le3 := (compileTerm_mono _ b1).le _ _ _ _ h5
  have hst2 : StIn P O st2 := hst.mono le3
  have out0 := ih0 Γ σ st st1 c0 a0 (fun kn hk => hR kn (by simp [constsOf, hk]))
    (fun i hi => hsc i (by simp [occ, hi])) hρ hfr hdead h1 (hst2.mono le2)
  have out0' := sim_mat H le1.nextVar out0 h3
  intro k Q hk
  refine out0' _ Q fun δ0 hd0 ⟨w0, hw0, hW0⟩ => ?_
  have hfr2 : FreshFrom st2.nextVar (δ0 ++ σ) := hfr.append hd0 (le1.trans le2).nextVar
  have hdead2 : IEnv.find? (δ0 ++ σ) deadVar = none := find?_deadVar_append hd0 hdead
  have hρ2 : EnvRel lenv O (v0 :: ρ) (x :: Γ) (δ0 ++ σ) := (hρ.append hd0 hfr).cons hw0 hW0
  have hsc2 : ScopedIn (x :: Γ) b1 := by
    intro i hi
    cases i with
    | zero => exact ⟨x, rfl, find?_ne_deadVar hw0 hdead2⟩
    | succ i => simpa using hsc i (by simp [occ, hi])
  have out1 := ih1 (x :: Γ) (δ0 ++ σ) st2 st3 c1 a1
    (fun kn hk => hR kn (by simp [constsOf, hk])) hsc2 hρ2 hfr2 hdead2 h5 hst
  refine out1 k Q fun δ1 hd1 ha1 => ?_
  have := hk (δ1 ++ δ0) ((hd1.mono (le1.trans le2).nextVar (Nat.le_refl _)).append
      (hd0.mono (Nat.le_refl _) le3.nextVar)) (by rwa [List.append_assoc])
  rwa [List.append_assoc] at this

/-! ## Application -/

theorem applyV_con_inv {ind : InductiveId} {c : Nat} {vs : List EVal} {va v : EVal}
    (h : ApplyV lenv (.con ind c vs) va v) :
    ∃ mib oib cb, lookupCtor lenv ind c = some (mib, oib, cb) ∧
      vs.length < mib.npars + cb.nargs ∧ v = .con ind c (vs ++ [va]) := by
  cases h with
  | con hl hlt => exact ⟨_, _, _, hl, hlt, rfl⟩

theorem natDirect?_of_body {kn : Kername} {decl : ConstantBody} {body : LBTerm} {n : Nat}
    (hl : lookupConst lenv kn = some decl) (hb : decl.cst_body = some body) :
    natDirect? lenv kn n = none := by
  obtain ⟨cb⟩ := decl
  simp only at hb
  subst hb
  simp [natDirect?, hl]

/-- The operation of a spine of a realised axiom whose arguments evaluate to numbers `xs`, applied
to `n` further arguments: a direct call if and only if the arity is `xs.length + n`. -/
theorem spineOp_of_natArgs {ρ : List EVal} :
    ∀ {f : LBTerm} {op : AsmNat.NatOp} {xs : List Nat} {n : Nat},
    NatArgs lenv ρ f op xs →
      spineOp lenv f n = if op.ar = xs.length + n then some op else none
  | _, _, _, n, .head hl hop => by simp [spineOp, natDirect?, hl, hop]
  | _, _, _, n, .arg hs _ _ => by
    rw [spineOp, spineOp_of_natArgs hs]
    simp only [List.length_append, List.length_cons, List.length_nil]
    congr 2
    omega

/-- The operation of a spine is one of the table. -/
theorem NatArgs.natOpOf {ρ : List EVal} : ∀ {f : LBTerm} {op : AsmNat.NatOp} {xs : List Nat},
    NatArgs lenv ρ f op xs → ∃ c, natOpOf c = some op
  | _, _, _, .head _ hop => ⟨_, hop⟩
  | _, _, _, .arg hs _ _ => hs.natOpOf

/-- The operation of a saturated spine. -/
theorem natHead_of_natArgs {ρ : List EVal} {f : LBTerm} {op : AsmNat.NatOp} {xs : List Nat}
    (hs : NatArgs lenv ρ f op xs) (har : op.ar = xs.length + 1) : natHead lenv f = some op := by
  rw [natHead, spineOp_of_natArgs hs, if_pos har]

/-- A term that evaluates, applied to further arguments, is not a direct call. -/
theorem spineOp_none_of_eval {ρ : List EVal} : ∀ {f : LBTerm} {vf : EVal} {n : Nat}, 1 ≤ n →
    EvalEnv lenv ρ f vf → spineOp lenv f n = none
  | .const _, _, _, _, .const hl hb _ => natDirect?_of_body hl hb
  | .app _ _, _, n, _, .app hf _ _ => by
    rw [spineOp]; exact spineOp_none_of_eval (by omega) hf
  | .app _ _, _, n, hn, .natOp hs _ _ har _ => by
    rw [spineOp, spineOp_of_natArgs hs, if_neg (by omega)]
  | .box, _, _, _, _ | .bvar _, _, _, _, _ | .fvar _, _, _, _, _ | .prim _, _, _, _, _
  | .lambda _ _, _, _, _, _ | .letIn _ _ _, _, _, _, _ | .construct _ _ _, _, _, _, _
  | .case _ _ _, _, _, _, _ | .proj _ _, _, _, _, _ | .fix _ _, _, _, _, _ => rfl

/-- The head of an application that evaluates is not a direct call. -/
theorem natHead_none_of_eval {ρ : List EVal} {f : LBTerm} {vf : EVal}
    (h : EvalEnv lenv ρ f vf) : natHead lenv f = none :=
  spineOp_none_of_eval (Nat.le_refl 1) h

theorem sim_app (H : CodeHyp lenv P) {R : List Kername} {ρ : List EVal} {f a : LBTerm}
    {vf va v : EVal} (hn : natHead lenv f = none) (ihf : TermSim lenv P O R ρ f vf)
    (iha : TermSim lenv P O R ρ a va)
    (hap : ApplyV lenv vf va v) (happ : AppOut lenv P O vf va v) :
    TermSim lenv P O R ρ (.app f a) v := by
  intro Γ σ st st' ctx at' hR hsc hρ hfr hdead hc hst
  rw [runM_compileTerm_app_gen hn] at hc
  simp only [N.appGenK] at hc
  obtain ⟨⟨cf, af⟩, st1, h1, h2⟩ := runM_bind_ok.mp hc
  obtain ⟨⟨ca0, aa⟩, st2, h3, h4⟩ := runM_bind_ok.mp h2
  obtain ⟨⟨ca, xa⟩, st3, h5, h6⟩ := runM_bind_ok.mp h4
  have le1 := (compileTerm_mono Γ f).le _ _ _ _ h1
  have le2 := (compileTerm_mono Γ a).le _ _ _ _ h3
  have le3 := (Mono.mat _).le _ _ _ _ h5
  have le4 : St.Le st3 st' := by
    cases af with
    | var xf => dsimp only at h6; exact (Mono.bind (Mono.bindV _) fun _ => Mono.pure _).le _ _ _ _ h6
    | pctor ind c ar xs =>
      dsimp only at h6
      split at h6
      · exact (Mono.bind (Mono.bindV _) fun _ => Mono.pure _).le _ _ _ _ h6
      · split at h6
        · exact (Mono.pure _).le _ _ _ _ h6
        · cases h6
  have hst3 : StIn P O st3 := hst.mono le4
  have outf := ihf Γ σ st st1 cf af (fun kn hk => hR kn (by simp [constsOf, hk]))
    (fun i hi => hsc i (by simp [occ, hi])) hρ hfr hdead h1 ((hst3.mono le3).mono le2)
  -- the argument, run after the head
  have hargs : ∀ δf, DomIn st.nextVar st1.nextVar δf →
      VarOut lenv P O va (δf ++ σ) st1.nextVar st3.nextVar ca xa ∧
      FreshFrom st1.nextVar (δf ++ σ) := fun δf hdf =>
    have hfr1 : FreshFrom st1.nextVar (δf ++ σ) := hfr.append hdf le1.nextVar
    ⟨sim_mat H le2.nextVar (iha Γ (δf ++ σ) st1 st2 ca0 aa
      (fun kn hk => hR kn (by simp [constsOf, hk])) (fun i hi => hsc i (by simp [occ, hi]))
      (hρ.append hdf hfr) hfr1 (find?_deadVar_append hdf hdead) h3 (hst3.mono le3)) h5, hfr1⟩
  have hd13 : ∀ δf δa, DomIn st.nextVar st1.nextVar δf → DomIn st1.nextVar st3.nextVar δa →
      DomIn st.nextVar st3.nextVar (δa ++ δf) := fun δf δa hdf hda =>
    (hda.mono le1.nextVar (Nat.le_refl _)).append (hdf.mono (Nat.le_refl _) (le2.trans le3).nextVar)
  cases af with
  | var xf =>
    dsimp only at h6
    simp only [bindV] at h6
    obtain ⟨y, st4, h7, h8⟩ := runM_bind_ok.mp h6
    obtain ⟨y', st5, h9, h10⟩ := runM_bind_ok.mp h7
    obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h9
    simp only [runM_pure_ok, Prod.mk.injEq] at h10 h8
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h10
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h8
    intro k Q hk
    refine outf _ Q fun δf hdf ⟨wf, hwf, hWf⟩ => ?_
    obtain ⟨outa, hfr1⟩ := hargs δf hdf
    refine outa _ Q fun δa hda ⟨wa, hwa, hWa⟩ => ?_
    obtain ⟨n0, w, hn0, hW⟩ := happ wf wa hWf hWa
    have hwf' : IEnv.find? (δa ++ (δf ++ σ)) xf = some wf := find?_append_of_fresh hda hfr1 hwf
    have hlet : Impure.evalLet P (n0 + 1) (δa ++ (δf ++ σ)) (.fvar xf (args [xa])) = .ok w := by
      have hx : [xa].mapM (IEnv.find? (δa ++ (δf ++ σ))) = some [wa] := by simp [hwa]
      simp only [Impure.evalLet, argVals_args hx, hwf']
      simpa [bind, Res.bind] using hn0
    obtain ⟨m, R, hm, hQ⟩ := hk ((pbVar st3.nextVar, w) :: (δa ++ δf))
      (DomIn.cons (le1.trans (le2.trans le3)).nextVar (by simp)
        ((hd13 δf δa hdf hda).mono (Nat.le_refl _) (by simp)))
      ⟨w, IEnv.find?_cons_self, hW⟩
    rw [List.cons_append, List.append_assoc] at hm
    obtain ⟨m1, hm1⟩ := evalCode_letV hlet hm
    exact ⟨m1, R, hm1, hQ⟩
  | pctor ind c ar xs =>
    dsimp only at h6
    split at h6
    · rename_i hsat
      simp only [beq_iff_eq] at hsat
      simp only [bindV] at h6
      obtain ⟨y, st4, h7, h8⟩ := runM_bind_ok.mp h6
      obtain ⟨y', st5, h9, h10⟩ := runM_bind_ok.mp h7
      obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h9
      simp only [runM_pure_ok, Prod.mk.injEq] at h10 h8
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h10
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h8
      intro k Q hk
      refine outf _ Q fun δf hdf haf => ?_
      obtain ⟨vs, ws, mib, oib, cb, rfl, hxs, hf, hl, rfl, hlt⟩ := haf
      obtain ⟨mib', oib', cb', hl', hlt', rfl⟩ := applyV_con_inv hap
      rw [hl] at hl'; cases hl'
      obtain ⟨outa, hfr1⟩ := hargs δf hdf
      refine outa _ Q fun δa hda ⟨wa, hwa, hWa⟩ => ?_
      have hxs' : xs.mapM (IEnv.find? (δa ++ (δf ++ σ))) = some ws :=
        mapM_find?_append hda hfr1 hxs
      have hxl : xs.length = vs.length := by
        rw [← mapM_find?_length hxs, forall2_length hf]
      have hall : (xs ++ [xa]).mapM (IEnv.find? (δa ++ (δf ++ σ))) = some (ws ++ [wa]) :=
        mapM_find?_append_list hxs' (by simp [hwa])
      let val := IVal.ctor (ctorInfo ind c (mib.npars + cb.nargs)) (ws ++ [wa]) []
      have hlen : (vs ++ [va]).length = mib.npars + cb.nargs := by simp; omega
      have hW : W lenv O (.con ind c (vs ++ [va])) val := by
        have := W.con (O := O) hl hlen (forall2_append hf hWa)
        rwa [hlen] at this
      have hlet : Impure.evalLet P 1 (δa ++ (δf ++ σ))
          (.ctor (ctorInfo ind c (mib.npars + cb.nargs)) (args (xs ++ [xa]))) = .ok val := by
        have hwl : ws.length = vs.length := (forall2_length hf).symm
        simp only [Impure.evalLet, argVals_args hall]
        simp [bind, Res.bind, val, ctorInfo, hwl]
        omega
      obtain ⟨m, R, hm, hQ⟩ := hk ((pbVar st3.nextVar, val) :: (δa ++ δf))
        (DomIn.cons (le1.trans (le2.trans le3)).nextVar (by simp)
          ((hd13 δf δa hdf hda).mono (Nat.le_refl _) (by simp)))
        ⟨val, IEnv.find?_cons_self, hW⟩
      rw [List.cons_append, List.append_assoc] at hm
      obtain ⟨m1, hm1⟩ := evalCode_letV hlet hm
      exact ⟨m1, R, hm1, hQ⟩
    · rename_i hsat
      split at h6
      · rename_i hpart
        simp only [runM_pure_ok, Prod.mk.injEq] at h6
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h6
        intro k Q hk
        refine outf _ Q fun δf hdf haf => ?_
        obtain ⟨vs, ws, mib, oib, cb, rfl, hxs, hf, hl, rfl, hlt⟩ := haf
        obtain ⟨mib', oib', cb', hl', hlt', rfl⟩ := applyV_con_inv hap
        rw [hl] at hl'; cases hl'
        obtain ⟨outa, hfr1⟩ := hargs δf hdf
        refine outa _ Q fun δa hda ⟨wa, hwa, hWa⟩ => ?_
        have hxs' : xs.mapM (IEnv.find? (δa ++ (δf ++ σ))) = some ws :=
          mapM_find?_append hda hfr1 hxs
        have hxl : xs.length = vs.length := by
          rw [← mapM_find?_length hxs, forall2_length hf]
        have hall : (xs ++ [xa]).mapM (IEnv.find? (δa ++ (δf ++ σ))) = some (ws ++ [wa]) :=
          mapM_find?_append_list hxs' (by simp [hwa])
        have := hk (δa ++ δf) (hd13 δf δa hdf hda) ⟨vs ++ [va], ws ++ [wa], mib, oib, cb, rfl,
          by rw [List.append_assoc]; exact hall, forall2_append hf hWa, hl, rfl,
          Or.inl (by simp at hpart ⊢; omega)⟩
        rwa [List.append_assoc] at this
      · cases h6

end LcnfProof.PassB.N
