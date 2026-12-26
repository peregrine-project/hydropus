import EraseProof.Machine.Beta

/-!
# The simulation for machine naturals: application congruence

`simM_appCong`: the case `SrcEvalM.appCong` for a head whose value is not a spine of a table
constant (a constant with a kernel operation on `Nat` literals):
the head's value is then a neutral atom spine or proof projection (`ValueM.deepM`), whose erasure
that λ□ reaches is `□`, and λ□ applies `□`. A saturated constructor spine evaluates to a value
that blocks congruence (`ctor_spine_blocks`; a constructor of `Nat` to a literal). A head whose
value is a spine of a table constant is not covered: the source stops at a saturated table
application that λ□ computes. Counterpart: MetaRocq's `eval_app_cong` case of
`erases_correct` (`erasure/theories/ErasureCorrectness.v:1150`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

variable {C : Lean.Expr → Lean.Expr → Prop}
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- **A saturated constructor spine evaluates to a value that blocks congruence** (a constructor
value, or a literal for the constructors of `Nat`). -/
theorem ctor_spine_blocks (H : MachineEnv E B lps σ lenv) (henv : ProgEnv P ζ E B)
    (hsub : SubEnv σ.decls P) {e v : Lean.Expr} (hev : SrcEvalM σ C e v) :
    ∀ {c : Name} {us : List Level} {bs : List Lean.Expr} {ι : Metalean.IndSig}
      {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts} {k : Fin (ι.nctors s)}
      {o : List Nat},
      e = mkAppN (.const c us) bs.toArray → B c = some (.ctor η s k o) →
      (∀ cv, findDecl σ.decls c = some (.ctorInfo cv) → cv.numParams + cv.numFields ≤ bs.length) →
      BlocksCong σ v := by
  have head : ∀ {c c' : Name} {us us' : List Level} {as bs : List Lean.Expr},
      mkAppN (.const c' us') as.toArray = mkAppN (.const c us) bs.toArray → c' = c := by
    intro c c' us us' as bs hx
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    exact (foldl_app_const_inj hx).1
  have defn : ∀ {c : Name} {d : DefinitionVal} {ι : Metalean.IndSig}
      {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts} {k : Fin (ι.nctors s)} {o : List Nat},
      findDecl σ.decls c = some (.defnInfo d) → B c = some (.ctor η s k o) → False :=
    fun hd hb => SrcDefeq.defn_not_special henv hsub hd hb rfl
  induction hev with
  | beta hns hf =>
    intro c us bs ι η s k o hx hb hctor
    obtain ⟨bs', -, rfl⟩ := SrcDefeq.spine_app hx.symm
    exact (spine_not_lam H henv hsub hf rfl rfl hb rfl (fun _ _ h => by cases h)
      (fun _ _ _ _ h => by cases h) fun cv hcv => SrcDefeq.spine_cond hns cv hcv).elim
  | appCong hns _ _ hnb _ ihf =>
    intro c us bs ι η s k o hx hb hctor
    obtain ⟨bs', -, rfl⟩ := SrcDefeq.spine_app hx.symm
    exact absurd (ihf rfl hb fun cv hcv => SrcDefeq.spine_cond hns cv hcv) hnb
  | delta _ hu =>
    intro c us bs ι η s k o hx hb
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    obtain ⟨d, hd⟩ := SrcDefeq.unfold?_defn hu
    exact (defn hd hb).elim
  | deltaRec _ hc hdef =>
    intro c us bs ι η s k o hx hb
    cases head hx
    obtain ⟨d, hd⟩ := defn_of_isDefinition hc hdef
    exact (defn hd hb).elim
  | constAtom ha =>
    intro c us bs ι η s k o hx hb
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    rcases SrcDefeq.isAtom_ind henv hsub ha hb rfl with ⟨iv, hiv⟩ | ⟨q, hq, -⟩
    · obtain ⟨_, _, _, hB, -⟩ := henv.lookup_ind (SrcDefeq.findDecl_sub hsub hiv)
      rw [hB] at hb; cases hb
    · obtain ⟨_, hB⟩ := henv.lookup_quot (SrcDefeq.findDecl_sub hsub hq)
      rw [hB] at hb; cases hb
  | eta he =>
    intro c us bs ι η s k o hx hb hctor
    cases head hx
    obtain ⟨ar, har, hlt⟩ := SimCases.etaSpine?_lt he
    obtain ⟨-, -, rfl⟩ := (by rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx; exact foldl_app_const_inj hx :
      _ ∧ _ ∧ _)
    rcases SrcDefeq.specialArity_some har with ⟨cv, hcv, rfl⟩ | ⟨iv, hiv⟩ | ⟨qv, hqv, -⟩ |
      ⟨rv, hrv, -⟩
    · have := hctor cv hcv; omega
    · obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hiv
      exact (defn hd hb).elim
    · obtain ⟨_, hB⟩ := henv.lookup_quot (SrcDefeq.findDecl_sub hsub hqv)
      rw [hB] at hb; cases hb
    · obtain ⟨_, _, _, _, hB, -⟩ := henv.lookup_recr (SrcDefeq.findDecl_sub hsub hrv)
      rw [hB] at hb; cases hb
  | ctor hc => intros; exact SrcDefeq.blocksCong_ctor (SrcDefeq.getAppFn_mkAppN_const _ _ _) hc
  | casesIota hcs | casesLitZero hcs | casesLitSucc hcs | casesProof hcs =>
    intro c us bs ι η s k o hx hb
    cases head hx
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hcs
    exact (defn hd hb).elim
  | quotMk hc | quotLift hc =>
    intro c us bs ι η s k o hx hb
    cases head hx
    obtain ⟨_, hB⟩ := henv.lookup_quot (SrcDefeq.findDecl_sub hsub hc)
    rw [hB] at hb; cases hb
  | recIota hc | recIotaMut hc | recIotaNested hc =>
    intro c us bs ι η s k o hx hb
    cases head hx
    obtain ⟨_, _, _, _, hB, -⟩ := henv.lookup_recr (SrcDefeq.findDecl_sub hsub hc)
    rw [hB] at hb; cases hb
  | kernelConst hk =>
    intro c us bs ι η s k o hx hb
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    have := H.tableNS _ _ _ hk hb
    cases this
  | kernelOp hk =>
    intro c us bs ι η s k o hx hb
    cases head hx
    have := H.tableNS _ _ _ hk hb
    cases this
  | natZero | natSucc | lit => intros; trivial
  | zeta | proj | projProp | mdata =>
    intro c us bs ι η s k o hx
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | atom ha =>
    rename_i e
    intro c us bs ι η s k o hx
    refine absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => ?_)
    cases e <;> simp [SrcAtom, Lean.Expr.getAppFn] at ha h

/-- An erasure to `□` of a spine headed by a projection is by `ErasesM.box`. -/
theorem box_of_projHeadM {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {e e₀ : Lean.Expr} {S : Name} {i : Nat}
    (hfn : e.getAppFn = .proj S i e₀)
    (h : ErasesM E B lps σ Γ Δ e .box) : ErasableS E B lps Γ Δ e := by
  generalize hx : LBTerm.box = x at h
  cases h with
  | box hb => exact hb
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
    rw [SrcDefeq.getAppFn_mkAppN_const] at hfn; cases hfn
  | bvar | fvar | lam | letE | app | const | fixVar | constFix | proj => cases hx
  | litSmall | litBig | litVal | natZero | natSucc | mdata => simp [Lean.Expr.getAppFn] at hfn

/-- **Application congruence** (`SrcEvalM.appCong`) when the head's value is not a spine of a
table constant. -/
theorem simM_appCong (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    {f a f' a' : Lean.Expr} (hns : ¬ ShortSpine σ (.app f a)) (hnk : ¬ KernelFull (.app f a))
    (hf : SrcEvalM σ (SrcConv E B lps) f f') (hnb : ¬ BlocksCong σ f')
    (ha : SrcEvalM σ (SrcConv E B lps) a a')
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
  have hev : SrcEvalM σ (SrcConv E B lps) (.app f a) (.app f' a') := .appCong hns hnk hf hnb ha
  have hfv : AtomSpine σ f' ∨ PropProj σ f' ∨ DecPfSpine f' := by
    cases ValueM.deepM H.table hB hf with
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
    exact hnb (ctor_spine_blocks H henv hsub hf rfl hB' (SrcDefeq.spine_cond hns))
  obtain ⟨f₀, a₀, hf₀, ha₀, ⟨F, hF⟩, ⟨A₁, hA₁⟩⟩ : ∃ f₀ a₀, TrM E B lps .nil List.nil f f₀ ∧
      TrM E B lps .nil List.nil a a₀ ∧ (∃ F, E[.nil] ⊢ f₀ : F) ∧ ∃ A, E[.nil] ⊢ a₀ : A := by
    by_cases hsp : SpecialHead B f
    · obtain ⟨c, us, bb, hfn, hbb, hs⟩ := hsp
      obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
      cases bb with
      | const η => cases hs
      | ctor η s k o =>
        exact absurd (ctor_spine_blocks H henv hsub hf rfl hbb (SrcDefeq.spine_cond hns)) hnb
      | recr η s os =>
        obtain ⟨f₀, a₀, hf₀, ha₀, -, hF, hA⟩ := rec_app_trM H henv hsub hbb hf hns he ht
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
            quot_app_trM H henv hsub hbb (by decide) hf hns he ht
          exact ⟨f₀, a₀, hf₀, ha₀, hF, hA⟩
    · obtain ⟨f₀, a₀, hf₀, ha₀, -, hF, hA⟩ := TrM.wf_app hE hok hsp he ht
      exact ⟨f₀, a₀, hf₀, ha₀, hF, hA⟩
  rcases app_invM H hns hnc her with
    ⟨rfl, hbx⟩ | ⟨tf, ta, rfl, herf, hera⟩
  · exact simM_box H sr hev hbx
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

end EraseProof.Machine
