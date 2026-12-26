import EraseProof.Machine.AppCongSat
import EraseProof.Machine.SubjRed

/-!
# Heads of spines that evaluate under `SrcEvalMA`

The statements of `HeadEval.lean` for `SrcEvalMA` (`quot_head_evalMA`, `quot_app_trMA`, `rec_head_evalMA`,
`rec_app_trMA`): a spine headed by a quotient constant (other than `Quot`) or a recursor evaluates
only if its head has its evaluation arity. The rule `kernelOpApp` has a table constant at the head
of its value, which translates to a Metalean constant (`tableNS`), so it has no such head either.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

variable {C : Lean.Expr → Lean.Expr → Prop}
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- A spine headed by a quotient constant of the program other than the type former `Quot`
evaluates only if its head is a constant of the evaluation environment with an arity (`Quot.mk`,
`Quot.lift`): `Quot.ind` has no rule. -/
theorem quot_head_evalMA (H : MachineEnv E B lps σ lenv) (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) {e w : Lean.Expr} (hev : SrcEvalMA σ C e w) :
    ∀ {c : Name} {us : List Level} {bs : List Lean.Expr} {q : QuotVal},
      e = mkAppN (.const c us) bs.toArray → findDecl P c = some (.quotInfo q) → q.kind ≠ .type →
      findDecl σ.decls c = some (.quotInfo q) ∧ (quotEvalArity q.kind).isSome := by
  have agree : ∀ {c : Name} {q : QuotVal} {ci : ConstantInfo}, findDecl P c = some (.quotInfo q) →
      findDecl σ.decls c = some ci → ci = .quotInfo q := fun hP hσ => by
    rw [SrcDefeq.findDecl_sub hsub hσ] at hP; exact Option.some.inj hP
  have head : ∀ {c c' : Name} {us us' : List Level} {as bs : List Lean.Expr},
      mkAppN (.const c' us') as.toArray = mkAppN (.const c us) bs.toArray → c' = c := by
    intro c c' us us' as bs hx
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    exact (foldl_app_const_inj hx).1
  induction hev with
  | beta _ _ _ _ ihf =>
    intro c us bs q hx hq hk
    obtain ⟨bs', -, rfl⟩ := SrcDefeq.spine_app hx.symm
    exact ihf rfl hq hk
  | appCong _ _ _ _ _ ihf =>
    intro c us bs q hx hq hk
    obtain ⟨bs', -, rfl⟩ := SrcDefeq.spine_app hx.symm
    exact ihf rfl hq hk
  | kernelOpApp _ _ _ _ _ _ ihf =>
    intro c us bs q hx hq hk
    obtain ⟨bs', -, rfl⟩ := SrcDefeq.spine_app hx.symm
    exact ihf rfl hq hk
  | delta _ hu =>
    intro c us bs q hx hq _
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    obtain ⟨d, hd⟩ := SrcDefeq.unfold?_defn hu
    cases agree hq hd
  | constAtom ha =>
    intro c us bs q hx hq hk
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    unfold EvalEnv.isAtom at ha
    split at ha
    · rename_i ci hci
      cases agree hq hci
      cases hk' : q.kind <;> simp [OwnRules, hk'] at ha hk
    · cases ha
  | eta he =>
    intro c us bs q hx hq _
    cases head hx
    unfold EvalEnv.etaSpine? at he
    split at he
    · rename_i ar _ har
      unfold specialArity at har
      split at har
      · rename_i cv hcv; cases agree hq hcv
      · rename_i qv hqv; cases agree hq hqv; exact ⟨hqv, by rw [har]; rfl⟩
      · rename_i rv hrv; cases agree hq hrv
      · obtain ⟨iv, hiv, -⟩ := Option.map_eq_some_iff.1 har
        obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hiv
        cases agree hq hd
    · cases he
  | ctor hc =>
    intro c us bs q hx hq _
    cases head hx
    cases agree hq hc
  | deltaRec _ hc hdef =>
    intro c us bs q hx hq _
    cases head hx
    cases agree hq hc
    cases hdef
  | casesIota hcs | casesLitZero hcs | casesLitSucc hcs | casesProof hcs =>
    intro c us bs q hx hq _
    cases head hx
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hcs
    cases agree hq hd
  | quotMk hc hk | quotLift hc hk =>
    intro c us bs q hx hq _
    cases head hx
    cases agree hq hc
    exact ⟨hc, by rw [hk]; rfl⟩
  | recIota hc =>
    intro c us bs q hx hq _
    cases head hx
    cases agree hq hc
  | recIotaMut hc =>
    intro c us bs q hx hq _
    cases head hx
    cases agree hq hc
  | recIotaNested hc | recProof hc =>
    intro c us bs q hx hq _
    cases head hx
    cases agree hq hc
  | kernelConst hk =>
    intro c us bs q hx hq _
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    obtain ⟨η, hB⟩ := henv.lookup_quot hq
    have := H.tableNS _ _ _ hk hB
    simp [MBinding.isSpecial] at this
  | kernelOp hk =>
    intro c us bs q hx hq _
    cases head hx
    obtain ⟨η, hB⟩ := henv.lookup_quot hq
    have := H.tableNS _ _ _ hk hB
    simp [MBinding.isSpecial] at this
  | natZero =>
    intro c us bs q hx hq _
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    obtain ⟨⟨cv, hcv, -⟩, -⟩ := H.natDecl
    cases agree hq hcv
  | natSucc =>
    intro c us bs q hx hq _
    obtain ⟨bs', -, hf⟩ := SrcDefeq.spine_app hx.symm
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hf.symm
    obtain ⟨-, ⟨cv, hcv, -⟩⟩ := H.natDecl
    cases agree hq hcv
  | zeta | proj | projProp | lit | mdata =>
    intro c us bs q hx
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | atom ha =>
    rename_i e
    intro c us bs q hx
    refine absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => ?_)
    cases e <;> simp [SrcAtom, Lean.Expr.getAppFn] at ha h

/-- An application with no short spine whose head is an evaluated spine of a quotient constant
other than `Quot`: the spine has at least its arity of arguments, so the application translates to
the application of the translations. -/
theorem quot_app_trMA (H : MachineEnv E B lps σ lenv) (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) {c : Name}
    {us : List Level} {bs : List Lean.Expr} {a w : Lean.Expr} {η : Metalean.Head ζ .quot}
    {k : Metalean.Export.QuotKind} {t T : Metalean.Expr ζ lps.length 0}
    (hb : B c = some (.quot η k)) (hkt : k ≠ .type)
    (hf : SrcEvalMA σ C (mkAppN (.const c us) bs.toArray) w)
    (hns : ¬ ShortSpine σ (.app (mkAppN (.const c us) bs.toArray) a))
    (he : TrM E B lps .nil List.nil (.app (mkAppN (.const c us) bs.toArray) a) t)
    (ht : E[.nil] ⊢ t : T) :
    ∃ f' a', TrM E B lps .nil List.nil (mkAppN (.const c us) bs.toArray) f' ∧
      TrM E B lps .nil List.nil a a' ∧ t = .app f' a' ∧ (∃ F, E[.nil] ⊢ f' : F) ∧
      ∃ A, E[.nil] ⊢ a' : A := by
  obtain ⟨q, hq, rfl, -⟩ := henv.quot_bound hb
  obtain ⟨hqσ, har⟩ := quot_head_evalMA H henv hsub hf rfl hq fun h => hkt (by rw [h]; rfl)
  obtain ⟨ar, har⟩ := Option.isSome_iff_exists.mp har
  have hsa : specialArity σ c = some ar := by simp [specialArity, hqσ, har]
  have hle : ar ≤ bs.length := Nat.le_of_not_lt fun hlt => hns ⟨c, us, ar, by
      change (mkAppN (.const c us) bs.toArray).getAppFn = _; exact SrcDefeq.getAppFn_mkAppN_const c us _,
    hsa, by rw [SrcDefeq.getAppNumArgs_app, SrcDefeq.getAppNumArgs_mkAppN_const]; omega⟩
  have hk : quotArity (quotKindOf q.kind) = ar := by
    cases hqk : q.kind <;> rw [hqk] at har <;> simp [quotEvalArity] at har <;> subst har <;> rfl
  exact TrM.wf_app_quot hb (hk ▸ hle) he ht

/-- A spine headed by a constant with a recursor binding evaluates only if the constant is a
recursor of the evaluation environment, whose arity is Metalean's `recrEnd`: by η-expansion, by
a recursor rule, or as the head of an application. -/
theorem rec_head_evalMA (H : MachineEnv E B lps σ lenv) (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) {e w : Lean.Expr}
    (hev : SrcEvalMA σ C e w) :
    ∀ {c : Name} {us : List Level} {bs : List Lean.Expr} {ι : Metalean.IndSig}
      {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts} {os : List (List (List Nat))},
      e = mkAppN (.const c us) bs.toArray → B c = some (.recr η s os) →
      specialArity σ c = some (ι.recrEnd s) := by
  have head : ∀ {c c' : Name} {us us' : List Level} {as bs : List Lean.Expr},
      mkAppN (.const c' us') as.toArray = mkAppN (.const c us) bs.toArray → c' = c := by
    intro c c' us us' as bs hx
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    exact (foldl_app_const_inj hx).1
  have recr : ∀ {c : Name} {ci : ConstantInfo} {ι : Metalean.IndSig}
      {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts} {os : List (List (List Nat))},
      findDecl σ.decls c = some ci → B c = some (.recr η s os) →
      specialArity σ c = some (ι.recrEnd s) := by
    intro c ci ι η s os hc hb
    obtain ⟨rv, rfl, har⟩ := henv.recr_arity (SrcDefeq.findDecl_sub hsub hc) hb
    simp [specialArity, hc, ← har]
  induction hev with
  | beta _ _ _ _ ihf =>
    intro c us bs ι η s os hx hb
    obtain ⟨bs', -, rfl⟩ := SrcDefeq.spine_app hx.symm
    exact ihf rfl hb
  | appCong _ _ _ _ _ ihf =>
    intro c us bs ι η s os hx hb
    obtain ⟨bs', -, rfl⟩ := SrcDefeq.spine_app hx.symm
    exact ihf rfl hb
  | kernelOpApp _ _ _ _ _ _ ihf =>
    intro c us bs ι η s os hx hb
    obtain ⟨bs', -, rfl⟩ := SrcDefeq.spine_app hx.symm
    exact ihf rfl hb
  | delta _ hu =>
    intro c us bs ι η s os hx hb
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    obtain ⟨d, hd⟩ := SrcDefeq.unfold?_defn hu
    exact (SrcDefeq.defn_not_special henv hsub hd hb rfl).elim
  | constAtom ha =>
    intro c us bs ι η s os hx hb
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    rcases SrcDefeq.isAtom_ind henv hsub ha hb rfl with ⟨iv, hiv⟩ | ⟨q, hq, -⟩
    · obtain ⟨_, _, _, hB, -⟩ := henv.lookup_ind (SrcDefeq.findDecl_sub hsub hiv)
      rw [hB] at hb; cases hb
    · obtain ⟨_, hB⟩ := henv.lookup_quot (SrcDefeq.findDecl_sub hsub hq)
      rw [hB] at hb; cases hb
  | eta he =>
    intro c us bs ι η s os hx hb
    cases head hx
    unfold EvalEnv.etaSpine? at he
    split at he
    · exact recr ‹_› hb
    · cases he
  | ctor hc =>
    intro c us bs ι η s os hx hb
    cases head hx
    obtain ⟨_, _, _, _, _, hB, -⟩ := henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hc)
    rw [hB] at hb; cases hb
  | deltaRec _ hc =>
    intro c us bs ι η s os hx hb
    cases head hx
    exact recr hc hb
  | casesIota hcs | casesLitZero hcs | casesLitSucc hcs | casesProof hcs =>
    intro c us bs ι η s os hx hb
    cases head hx
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hcs
    exact (SrcDefeq.defn_not_special henv hsub hd hb rfl).elim
  | quotMk hc | quotLift hc =>
    intro c us bs ι η s os hx hb
    cases head hx
    obtain ⟨_, hB⟩ := henv.lookup_quot (SrcDefeq.findDecl_sub hsub hc)
    rw [hB] at hb; cases hb
  | recIota hcr =>
    intro c us bs ι η s os hx hb
    cases head hx
    exact recr hcr hb
  | recIotaMut hcr =>
    intro c us bs ι η s os hx hb
    cases head hx
    exact recr hcr hb
  | recIotaNested hcr | recProof hcr =>
    intro c us bs ι η s os hx hb
    cases head hx
    exact recr hcr hb
  | kernelConst hk =>
    intro c us bs ι η s os hx hb
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    have := H.tableNS _ _ _ hk hb
    simp [MBinding.isSpecial] at this
  | kernelOp hk =>
    intro c us bs ι η s os hx hb
    cases head hx
    have := H.tableNS _ _ _ hk hb
    simp [MBinding.isSpecial] at this
  | natZero =>
    intro c us bs ι η s os hx hb
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    obtain ⟨⟨cv, hcv, -⟩, -⟩ := H.natDecl
    obtain ⟨_, _, _, _, _, hB, -⟩ := henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hcv)
    rw [hB] at hb; cases hb
  | natSucc =>
    intro c us bs ι η s os hx hb
    obtain ⟨bs', -, hf⟩ := SrcDefeq.spine_app hx.symm
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hf.symm
    obtain ⟨-, ⟨cv, hcv, -⟩⟩ := H.natDecl
    obtain ⟨_, _, _, _, _, hB, -⟩ := henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hcv)
    rw [hB] at hb; cases hb
  | zeta | proj | projProp | lit | mdata =>
    intro c us bs ι η s os hx
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | atom ha =>
    rename_i e
    intro c us bs ι η s os hx
    refine absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => ?_)
    cases e <;> simp [SrcAtom, Lean.Expr.getAppFn] at ha h

/-- An application with no short spine whose head is an evaluated recursor spine: the spine has at
least its arity of arguments, so the application translates to the application of the
translations. -/
theorem rec_app_trMA (H : MachineEnv E B lps σ lenv) (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) {c : Name}
    {us : List Level} {bs : List Lean.Expr} {a w : Lean.Expr} {ι : Metalean.IndSig}
    {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts} {os : List (List (List Nat))}
    {t T : Metalean.Expr ζ lps.length 0}
    (hb : B c = some (.recr η s os)) (hf : SrcEvalMA σ C (mkAppN (.const c us) bs.toArray) w)
    (hns : ¬ ShortSpine σ (.app (mkAppN (.const c us) bs.toArray) a))
    (he : TrM E B lps .nil List.nil (.app (mkAppN (.const c us) bs.toArray) a) t)
    (ht : E[.nil] ⊢ t : T) :
    ∃ f' a', TrM E B lps .nil List.nil (mkAppN (.const c us) bs.toArray) f' ∧
      TrM E B lps .nil List.nil a a' ∧ t = .app f' a' ∧ (∃ F, E[.nil] ⊢ f' : F) ∧
      ∃ A, E[.nil] ⊢ a' : A := by
  have hsa := rec_head_evalMA H henv hsub hf rfl hb
  have hle : ι.recrEnd s ≤ bs.length := Nat.le_of_not_lt fun hlt => hns ⟨c, us, _, by
      change (mkAppN (.const c us) bs.toArray).getAppFn = _; exact SrcDefeq.getAppFn_mkAppN_const c us _,
    hsa, by rw [SrcDefeq.getAppNumArgs_app, SrcDefeq.getAppNumArgs_mkAppN_const]; omega⟩
  exact RecWhred.TrM.wf_app_recr hb hle he ht

end EraseProof.Machine
