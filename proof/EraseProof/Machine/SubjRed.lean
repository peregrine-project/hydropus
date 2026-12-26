import EraseProof.Machine.HeadEval
import EraseProof.Source.ProofSound

/-!
# Subject reduction for `SrcEvalM`

`soundM_of`: an evaluation in `SrcEvalM` preserves typed translations up to Metalean's definitional
equality (`SrcDefeq.Sound`). The case lemmas of `EraseProof/Source/Defeq.lean` take the conclusions
for the premises (`Sound`, and `SpineOK` for the function of `beta` and `appCong`) and are used
here; `beta` and `appCong` are stated with `SrcEvalM` premises (`quot_app_trM`, `rec_app_trM`). The
rules for the kernel's `Nat` operations:

* `kernelConst`: reflexivity; `kernelOp`: the arguments are replaced by their literals
  (`SrcDefeq.apps_sound`; a table constant has no special binding, `MachineEnv.tableNS`), then the
  kernel's literal rule, which is the hypothesis `KernelOpsDefeq` (`MachineEnv.defeq`);
* `natZero`, `natSucc`: `Nat.zero` and `Nat.succ` on a literal are definitionally equal to the
  literal, the hypothesis `NatLitSound` (Metalean translates a literal as its unary constructor
  chain, `TrM.lit`).

`SpineOK` does not hold at `Nat.zero` and `Nat.succ`, whose values are literals; the invariant is
`SpineOK` or a saturated `Nat` constructor spine (`NatSat`), and a saturated `Nat` constructor
spine evaluates only to a literal (`natSat_eval`), which is no λ and blocks `appCong`.

Counterpart: MetaRocq's `subject_reduction_eval` (`MR P/PCUICWcbvEval.v`); the kernel's `Nat`
literal rules have none (PCUIC has no `Nat` literals).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF WHRed)
open EraseProof.SrcDefeq

namespace EraseProof.Machine

variable {C : Lean.Expr → Lean.Expr → Prop}
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- A saturated (or over-applied) spine of `Nat.zero` or `Nat.succ`. -/
def NatSat (σ : EvalEnv) (e : Lean.Expr) : Prop :=
  ∃ (c : Name) (us : List Level) (bs : List Lean.Expr) (cv : ConstructorVal), e = mkAppN (.const c us) bs.toArray ∧
    (c = ``Nat.zero ∨ c = ``Nat.succ) ∧ findDecl σ.decls c = some (.ctorInfo cv) ∧
    cv.numParams + cv.numFields ≤ bs.length

/-- **A saturated `Nat` constructor spine evaluates only to a literal.** -/
theorem natSat_eval (hN : NatDecl σ) {e w : Lean.Expr} (hev : SrcEvalM σ C e w) :
    ∀ {c us} {bs : List Lean.Expr} {cv : ConstructorVal}, e = mkAppN (.const c us) bs.toArray →
      (c = ``Nat.zero ∨ c = ``Nat.succ) → findDecl σ.decls c = some (.ctorInfo cv) →
      cv.numParams + cv.numFields ≤ bs.length → ∃ k, w = .lit (.natVal k) := by
  have head : ∀ {c c' : Name} {us us' : List Level} {as bs : List Lean.Expr},
      mkAppN (.const c' us') as.toArray = mkAppN (.const c us) bs.toArray → c' = c := by
    intro c c' us us' as bs hx
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    exact (foldl_app_const_inj hx).1
  have hind : ∀ {c : Name} {cv : ConstructorVal}, (c = ``Nat.zero ∨ c = ``Nat.succ) →
      findDecl σ.decls c = some (.ctorInfo cv) → cv.induct = ``Nat := by
    intro c cv hc hcv
    obtain ⟨⟨cz, hz, -, hzN, -⟩, ⟨cs, hs, -, hsN, -⟩⟩ := hN
    rcases hc with rfl | rfl
    · rw [hz] at hcv; cases hcv; exact hzN
    · rw [hs] at hcv; cases hcv; exact hsN
  induction hev with
  | beta hns _ _ _ ihf =>
    intro c us bs cv hx hc hcv _
    obtain ⟨bs', -, rfl⟩ := SrcDefeq.spine_app hx.symm
    obtain ⟨k, hk⟩ := ihf rfl hc hcv (spine_cond hns cv hcv)
    cases hk
  | appCong hns _ _ hnb _ ihf =>
    intro c us bs cv hx hc hcv _
    obtain ⟨bs', -, rfl⟩ := SrcDefeq.spine_app hx.symm
    obtain ⟨k, rfl⟩ := ihf rfl hc hcv (spine_cond hns cv hcv)
    exact absurd trivial hnb
  | delta _ hu =>
    intro c us bs cv hx _ hcv _
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    obtain ⟨d, hd⟩ := SrcDefeq.unfold?_defn hu
    rw [hcv] at hd; cases hd
  | constAtom ha =>
    intro c us bs cv hx _ hcv _
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    have har : specialArity σ c = some (cv.numParams + cv.numFields) := by simp [specialArity, hcv]
    rw [SimIota.special_not_atom har] at ha; cases ha
  | eta he =>
    intro c us bs cv hx _ hcv _
    have hcc := head hx
    subst hcc
    obtain ⟨ar, har, hlt⟩ := SimCases.etaSpine?_lt he
    simp only [specialArity, hcv] at har
    cases har
    rw [mkAppN_args hx, spineArgs_mkAppN] at hlt
    omega
  | ctor hc' hnN =>
    intro c us bs cv hx hc hcv _
    cases head hx
    rw [hcv] at hc'; cases hc'
    exact absurd (hind hc hcv) hnN
  | deltaRec _ hc' hdef =>
    intro c us bs cv hx _ hcv _
    cases head hx
    rw [hcv] at hc'; cases hc'
    cases hdef
  | casesIota hcs | casesLitZero hcs | casesLitSucc hcs | casesProof hcs =>
    intro c us bs cv hx _ hcv _
    cases head hx
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hcs
    rw [hcv] at hd; cases hd
  | quotMk hc' | quotLift hc' | recIota hc' | recIotaMut hc' | recIotaNested hc' =>
    intro c us bs cv hx _ hcv _
    cases head hx
    rw [hcv] at hc'; cases hc'
  | kernelConst hk =>
    intro c us bs cv hx hc _ _
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    rcases hc with rfl | rfl <;> cases hk
  | kernelOp hk =>
    intro c us bs cv hx hc _ _
    cases head hx
    rcases hc with rfl | rfl <;> cases hk
  | natZero => intro _ _ _ _ _ _ _ _; exact ⟨0, rfl⟩
  | natSucc => intro _ _ _ _ _ _ _ _; exact ⟨_, rfl⟩
  | zeta | proj | projProp | lit | mdata =>
    intro c us bs cv hx
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | atom ha =>
    rename_i e
    intro c us bs cv hx
    refine absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => ?_)
    cases e <;> simp [SrcAtom, Lean.Expr.getAppFn] at ha h

/-- The invariant of the induction: `Sound`, and `SpineOK` unless the term is a saturated `Nat`
constructor spine. -/
def SoundM (σ : EvalEnv) (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) (e v : Lean.Expr) :
    Prop :=
  Sound E B lps e v ∧ (NatSat σ e ∨ SpineOK σ E B lps e v)

/-- `Nat.zero` and `Nat.succ` on a literal are definitionally equal to the literal, at every
typed translation: the kernel's `Nat` literal extension, which Metalean models by translating a
literal as its constructor chain (`TrM.lit`). -/
def NatLitSound (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) : Prop :=
  (∀ us, Sound E B lps (.const ``Nat.zero us) (.lit (.natVal 0))) ∧
    ∀ us k, Sound E B lps (.app (.const ``Nat.succ us) (.lit (.natVal k))) (.lit (.natVal (k + 1)))

/-- A spine of a constant of the kernel table satisfies `SpineOK`: its head has no special
binding (`MachineEnv.tableNS`). -/
theorem spineOK_table (H : MachineEnv E B lps σ lenv) {c : Name} {us : List Level} {op : NatOp}
    (hk : kernelOp? c = some op) (as : List Lean.Expr) (v : Lean.Expr) :
    SpineOK σ E B lps (mkAppN (.const c us) as.toArray) v := by
  intro c' us' bs bb hx hb hs _ _ _
  have hcc : c = c' := by
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    exact (foldl_app_const_inj hx).1
  subst hcc
  rw [H.tableNS _ _ _ hk hb] at hs; cases hs

/-- The case of `SrcEvalM.kernelOp`: the arguments by their literals, then the kernel's literal
rule (`KernelOpsDefeq`). -/
theorem sound_kernelOp (H : MachineEnv E B lps σ lenv) (hE : EnvWF E) {c : Name}
    {us : List Level} {op : NatOp} {as : List Lean.Expr} {xs : List Nat} {v : Lean.Expr}
    (hk : kernelOp? c = some op) (hlen : as.length = op.ar) (hlen' : as.length = xs.length)
    (ih : ∀ (i : Nat) a x, as[i]? = some a → xs[i]? = some x → Sound E B lps a (.lit (.natVal x)))
    (hv : resExprA σ c us xs (op.f xs) = some v) :
    Sound E B lps (mkAppN (.const c us) as.toArray) v := by
  have hall : List.Forall₂ (Sound E B lps) as (xs.map fun x => Lean.Expr.lit (.natVal x)) :=
    CasesWhred.forall₂_of_getElem? (by simp [hlen']) fun i a w h1 h2 => by
      rw [List.getElem?_map, Option.map_eq_some_iff] at h2
      obtain ⟨x, hx, rfl⟩ := h2
      exact ih i a x h1 hx
  have hns : ¬ SpecialHead B (.const c us) := fun ⟨c', us', b, hfn, hb, hs⟩ => by
    cases hfn
    rw [H.tableNS _ _ _ hk hb] at hs; cases hs
  have hlx : xs.length = op.ar := by omega
  have h1 : Sound E B lps (mkAppN (.const c us) as.toArray)
      (mkAppN (.const c us) (xs.map fun x => Lean.Expr.lit (.natVal x)).toArray) :=
    apps_sound hE hall hns fun he ht => ⟨_, he, ht⟩
  have h2 : Sound E B lps (mkAppN (.const c us) (xs.map fun x => Lean.Expr.lit (.natVal x)).toArray)
      v := fun he ht => by
    rcases resExprA_cases hv with h | ⟨b, o, x, y, hr, ho, rfl, rfl, hd, rfl⟩
    · exact H.defeq hk hlx h he ht
    · exact H.dec.defeq ho hd hk hr he ht
  intro t T he ht
  exact sound_trans hE h1 h2 he ht

/-- Under `SrcEvalM`, a λ, a sort or a Π evaluates only to itself. -/
theorem atom_eval_eqM {e v : Lean.Expr} (ha : SrcAtom e) (h : SrcEvalM σ C e v) : v = e := by
  have hfn : ∀ c us, e.getAppFn ≠ .const c us := by
    intro c us h'; cases e <;> simp [SrcAtom, Lean.Expr.getAppFn] at ha h'
  generalize hx : e = x at h
  cases h with
  | atom => rfl
  | eta | ctor | casesIota | casesLitZero | casesLitSucc | casesProof | quotMk | quotLift | recIota
  | recIotaMut | recIotaNested | deltaRec | kernelOp =>
    exact absurd hx (CasesWhred.ne_mkAppN_const hfn)
  | beta | zeta | delta | constAtom | proj | projProp | lit | appCong | mdata | kernelConst
  | natZero | natSucc =>
    subst hx; simp [SrcAtom] at ha

theorem case_betaM (H : MachineEnv E B lps σ lenv) (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {f a a' b v : Lean.Expr} {x : Name}
    {A : Lean.Expr} {bi : BinderInfo} (hns : ¬ ShortSpine σ (.app f a))
    (hfev : SrcEvalM σ C f (.lam x A b bi))
    (ihf : SoundM σ E B lps f (.lam x A b bi))
    (iha : Sound E B lps a a') (ihb : Sound E B lps (b.instantiate1' a') v) :
    SoundM σ E B lps (.app f a) v := by
  have hsp : SpineOK σ E B lps f (.lam x A b bi) := ihf.2.resolve_left
    fun ⟨_, _, _, _, hx, hc, hcv, hle⟩ => by
      obtain ⟨k, hk⟩ := natSat_eval H.natDecl hfev hx hc hcv hle; cases hk
  have hlam : ∀ c us (bs : List Lean.Expr) (bb : MBinding ζ), f = mkAppN (.const c us) bs.toArray → B c = some bb →
      bb.isSpecial = true → (∀ η k, bb = .quot η k → k = .type) →
      (∀ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts) os,
        bb ≠ .recr η s os) → False := by
    intro c us bs bb hf hb hs hq hr
    subst hf
    obtain ⟨-, vs, hv, -⟩ := hsp c us bs bb rfl hb hs hq hr (spine_cond hns)
    have := congrArg Expr.getAppFn hv
    rw [getAppFn_mkAppN_const] at this
    cases this
  refine ⟨fun {t T} he ht => ?_, .inr ?_⟩
  · obtain ⟨f', a'', hf', ha'', rfl, ⟨F, hF⟩, ⟨A₁, hA₁⟩⟩ : ∃ f' a'', TrM E B lps .nil List.nil f f' ∧
        TrM E B lps .nil List.nil a a'' ∧ t = .app f' a'' ∧ (∃ F, E[.nil] ⊢ f' : F) ∧
        ∃ A, E[.nil] ⊢ a'' : A := by
      by_cases hsp : SpecialHead B f
      · obtain ⟨c, us, bb, hfn, hb, hs⟩ := hsp
        obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
        by_cases hq : ∃ η k, bb = .quot η k ∧ k ≠ .type
        · obtain ⟨η, k, rfl, hk⟩ := hq
          exact quot_app_trM H henv hsub hb hk hfev hns he ht
        · by_cases hr : ∃ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι))
              (s : Fin ι.nsorts) (os : List (List (List Nat))), bb = .recr η s os
          · obtain ⟨ι, η, s, os, rfl⟩ := hr
            exact rec_app_trM H henv hsub hb hfev hns he ht
          · exact (hlam c us bs bb rfl hb hs
              (fun η k h => Classical.byContradiction fun hk => hq ⟨η, k, h, hk⟩)
              fun ι η s os h => hr ⟨ι, η, s, os, h⟩).elim
      · exact TrM.wf_app hE nil_ok hsp he ht
    obtain ⟨tl, htl, hdl⟩ := ihf.1 hf' hF
    obtain ⟨ta, hta, hda⟩ := iha ha'' hA₁
    obtain ⟨A₀, b₀, rfl, hb₀⟩ := CasesWhred.trM_lam_inv htl
    have h1 : E[.nil] ⊢ .app f' a'' ≡ .app (.lam A₀ b₀) ta : T :=
      DCong.defeq hE not_false (.app (.leaf hdl) (.leaf hda)) nil_ok (DCong.CtxConv.refl nil_ok) ht
    have h2 := WHRed.beta_defeq hE nil_ok h1.right
    obtain ⟨X, Y, hl, hta', -⟩ := h1.right.app_inv
    obtain ⟨T₀, -, hb₀T, hπ⟩ := hl.lam_inv
    have htaA : E[.nil] ⊢ ta : A₀ := (TypeEq.forallE_inj hE nil_ok hπ).1.conv hta'
    obtain ⟨tb, htb, hdb⟩ := TrM.inst hE nil_ok henv.metaOrderOK hb₀ hta htaA hb₀T
    obtain ⟨t', ht', hd'⟩ := ihb htb hdb.left
    exact ⟨t', ht', dtrans hE (dtrans hE (dtrans hE h1 h2) hdb.symm) hd'⟩
  · intro c us bs bb h hb hs hq hr _
    obtain ⟨bs', rfl, rfl⟩ := spine_app h.symm
    exact (hlam c us bs' bb rfl hb hs hq hr).elim

/-- Typed translations of arguments, each with an evaluation, give translations of the values that
are definitionally equal, argument by argument. -/

theorem case_appCongM (H : MachineEnv E B lps σ lenv) (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {f a f' a' : Lean.Expr} (hns : ¬ ShortSpine σ (.app f a)) (hfev : SrcEvalM σ C f f')
    (hnb : ¬ BlocksCong σ f')
    (ihf : SoundM σ E B lps f f') (iha : Sound E B lps a a') :
    SoundM σ E B lps (.app f a) (.app f' a') := by
  have hsp : SpineOK σ E B lps f f' := ihf.2.resolve_left
    fun ⟨_, _, _, _, hx, hc, hcv, hle⟩ => by
      obtain ⟨k, rfl⟩ := natSat_eval H.natDecl hfev hx hc hcv hle; exact hnb trivial
  refine ⟨fun {t T} he ht => ?_, .inr ?_⟩
  · have general := app_tr_sound hE ihf.1 iha ht
    by_cases hsp : SpecialHead B f
    · obtain ⟨c, us, bb, hfn, hb, hs⟩ := hsp
      obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
      by_cases hq : ∃ η k, bb = .quot η k ∧ k ≠ .type
      · obtain ⟨η, k, rfl, hk⟩ := hq
        obtain ⟨f'', a'', hf', ha'', h₁, h₂, h₃⟩ := quot_app_trM H henv hsub hb hk hfev hns he ht
        exact general f'' a'' hf' ha'' h₁ h₂ h₃
      by_cases hr : ∃ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι))
          (s : Fin ι.nsorts) (os : List (List (List Nat))), bb = .recr η s os
      · obtain ⟨ι, η, s, os, rfl⟩ := hr
        obtain ⟨f'', a'', hf', ha'', h₁, h₂, h₃⟩ := rec_app_trM H henv hsub hb hfev hns he ht
        exact general f'' a'' hf' ha'' h₁ h₂ h₃
      obtain ⟨hk, vs, rfl, hall⟩ := hsp c us bs bb rfl hb hs
        (fun η k h => Classical.byContradiction fun hk => hq ⟨η, k, h, hk⟩)
        (fun ι η s os h => hr ⟨ι, η, s, os, h⟩) (spine_cond hns)
      rcases hk with ⟨iv, hiv⟩ | ⟨cv, hcv⟩ | ⟨q, hqd, hqk⟩
      · obtain ⟨ι, η, s, hB, -⟩ := henv.lookup_ind (findDecl_sub hsub hiv)
        rw [← mkAppN_snoc] at he
        obtain ⟨t', ht', hd⟩ := special_congr hE hB rfl he ht
          (fun hsat => satTr_ind_typed hsat ht) (CasesWhred.forall₂_snoc hall iha)
        exact ⟨t', by rwa [mkAppN_snoc] at ht', hd⟩
      · exact absurd (blocksCong_ctor (getAppFn_mkAppN_const c us vs) hcv) hnb
      · obtain ⟨η, hB⟩ := henv.lookup_quot (findDecl_sub hsub hqd)
        rw [hqk] at hB
        rw [← mkAppN_snoc] at he
        obtain ⟨t', ht', hd⟩ := special_congr hE hB rfl he ht
          (fun hsat => satTr_quotType_typed hsat ht) (CasesWhred.forall₂_snoc hall iha)
        exact ⟨t', by rwa [mkAppN_snoc] at ht', hd⟩
    · obtain ⟨f'', a'', hf', ha'', h₁, h₂, h₃⟩ := TrM.wf_app hE nil_ok hsp he ht
      exact general f'' a'' hf' ha'' h₁ h₂ h₃
  · intro c us bs bb h hb hs hq hr _
    obtain ⟨bs', rfl, rfl⟩ := spine_app h.symm
    obtain ⟨hk, vs, rfl, hall⟩ := hsp c us bs' bb rfl hb hs hq hr (spine_cond hns)
    exact ⟨hk, vs ++ [a'], (mkAppN_snoc c us vs a').symm, CasesWhred.forall₂_snoc hall iha⟩


/-- The case of `SrcEvalM.natSucc`: congruence at the constructor (`case_ctor`), then
`NatLitSound`. -/
theorem soundM_natSucc (H : MachineEnv E B lps σ lenv) (hN : NatLitSound E B lps)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) {us : List Level}
    {a : Lean.Expr} {k : Nat} (ih : Sound E B lps a (.lit (.natVal k))) :
    SoundM σ E B lps (.app (.const ``Nat.succ us) a) (.lit (.natVal (k + 1))) := by
  obtain ⟨-, ⟨cv, hcv, -, -, hp, hf⟩⟩ := H.natDecl
  have hc := case_ctor (lps := lps) (us := us) (as := [a]) (vs := [.lit (.natVal k)]) henv hE hsub
    hcv rfl fun i x y h₁ h₂ => by
      match i, h₁, h₂ with
      | 0, h₁, h₂ => cases h₁; cases h₂; exact @ih
  have h1 : Sound E B lps (.app (.const ``Nat.succ us) a) (.app (.const ``Nat.succ us) (.lit (.natVal k))) :=
    fun he ht => hc.1 he ht
  refine ⟨fun he ht => sound_trans hE h1 (hN.2 us k) he ht,
    .inl ⟨_, us, [a], cv, rfl, .inr rfl, hcv, by simp [hp, hf]⟩⟩

/-- **Subject reduction for `SrcEvalM`**, with the kernel's
literal rules as hypotheses (`KernelOpsDefeq` in `MachineEnv`, and `NatLitSound`). -/
theorem soundM_of (H : MachineEnv E B lps σ lenv) (hN : NatLitSound E B lps)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {e v : Lean.Expr} (hev : SrcEvalM σ (SrcConv E B lps) e v) : SoundM σ E B lps e v := by
  have hproof : ProofSound σ E B lps := SrcProof.proofSound henv hE hsub
  have lift : ∀ {e v : Lean.Expr}, Sound E B lps e v ∧ SpineOK σ E B lps e v → SoundM σ E B lps e v :=
    fun h => ⟨h.1, .inr h.2⟩
  induction hev with
  | beta hns hf _ _ ihf iha ihb => exact case_betaM H henv hE hsub hns hf ihf iha.1 ihb.1
  | zeta _ _ ihv ihb => exact lift (case_zeta henv hE ihv.1 ihb.1)
  | delta _ hu _ ih => exact lift (case_delta henv hE hsub hu ih.1)
  | deltaRec _ hc hdef _ _ _ _ _ _ hlen _ hconv _ ih ihb =>
    exact lift (case_deltaRec henv hE hsub hc hdef hlen (fun i a v h₁ h₂ => (ih i a v h₁ h₂).1)
      hconv ihb.1)
  | constAtom ha => exact lift (case_constAtom henv hsub ha)
  | eta he =>
    refine ⟨?_, .inr (spineOK_eta henv hsub he)⟩
    obtain ⟨ar, har⟩ := etaSpine?_special he
    rcases specialArity_some har with ⟨cv, hcv, -⟩ | ⟨iv, hiv⟩ | ⟨qv, hqv, -⟩ | ⟨rv, hrv, -⟩
    · exact eta_ctor henv hE hsub hcv
        (henv.levelParams_nodup (findDecl_eq_some (findDecl_sub hsub hcv)).1) he
    · exact eta_casesOn henv hE hsub hiv he
    · exact eta_quot henv hE hsub hqv he
    · exact eta_recr henv hE hsub hrv he
  | ctor hc _ _ hlen' _ ih =>
    exact lift (case_ctor henv hE hsub hc hlen' fun i a v h₁ h₂ => (ih i a v h₁ h₂).1)
  | casesIota hcs hlen hm _ hcv halt _ ihm ihb =>
    exact lift (case_casesIota henv hE hsub hcs hlen hm hcv halt ihm.1 ihb.1)
  | casesLitZero hcs hnat hlen hm _ halt _ ihm ihb =>
    exact lift (case_casesLit (k := 0) henv hE hsub hcs hnat hlen hm (by simpa using halt) ihm.1
      ihb.1)
  | casesLitSucc hcs hnat hlen hm _ halt _ ihm ihb =>
    exact lift (case_casesLit henv hE hsub hcs hnat hlen hm (by simpa using halt) ihm.1
      (by simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; exact ihb.1))
  | casesProof hcs hlen hm _ hsp hl hz hcn hcv hnf hst hps hpi halt _ ihm ihb =>
    obtain ⟨d, hd⟩ := casesOn?_defn hcs
    exact ⟨hproof hcs hlen hm hsp hl hz hcn hcv hnf hst hps hpi halt ihm.1 ihb.1,
      .inr (spineOK_defn henv hsub hd)⟩
  | quotMk hc hk _ ih => exact lift (case_quotMk henv hE hsub hc hk ih.1)
  | quotLift hc hk _ _ hc' hk' _ ihf ihq ihb =>
    exact lift (case_quotLift henv hE hsub hc hk hc' hk' ihf.1 ihq.1 ihb.1)
  | recIota hcr hall hcT hblk hni hshape hihs hps hms hmins hlm hmv hatom _ hcv hmi hmk hrfs hrl _ _
      ihmin ihmaj ihih ihb =>
    exact lift (case_recIota henv hE hsub hcr hall hcT hblk hni hshape hihs hps hms hmins hlm
      (fun i m mv h1 h2 => (ihmin i m mv h1 h2).1)
      (fun i m mv mi h1 h2 h3 hne => Classical.byContradiction fun htr =>
        hne (atom_eval_eqM (hatom i m mi h1 h3 htr) (hmv i m mv h1 h2)).symm)
      (sound_trans hE ihmaj.1 (sound_natLitCtor henv hsub hcv)) hcv hmi hmk hrfs hrl
      (fun i f w h1 h2 => (ihih i f w h1 h2).1) ihb.1)
  | recIotaMut hcr hT hcT hblk _ hniv hj hshape hihs _ hsib hsort hps hms hmins hlm _ _ hcv hmi hmk
      hrfs hrl _ _ ihmin ihmaj ihih ihb =>
    exact lift (case_recIota_mut henv hE hsub hcr hT hcT hblk hniv hj hshape hihs hps hms hmins hlm
      (fun i m mv h1 h2 => (ihmin i m mv h1 h2).1)
      (sound_trans hE ihmaj.1 (sound_natLitCtor henv hsub hcv)) hcv hmi hmk hrfs hrl
      (fun i h f w h1 h2 h3 => (ihih i h f w h1 h2 h3).1) ihb.1)
  | recIotaNested _ _ hind hnn => exact absurd (numNested_eq_zero henv hsub hind) hnn
  | proj _ hcv ha ih => exact lift (case_proj henv hE hsub hcv ha ih.1)
  | projProp _ _ _ ih => exact lift (case_projProp henv hE ih.1)
  | lit => exact lift (case_refl fun _ _ h => by cases h)
  | appCong hns _ hf hnb _ ihf iha => exact case_appCongM H henv hE hsub hns hf hnb ihf iha.1
  | mdata _ ih => exact lift (case_mdata ih.1)
  | atom h =>
    rename_i e
    cases e <;> simp only [SrcAtom] at h <;> exact lift (case_refl fun _ _ h => by cases h)
  | kernelConst hk =>
    exact ⟨fun he ht => ⟨_, he, ht⟩, .inr (spineOK_table H hk List.nil _)⟩
  | kernelOp hk hlen hlen' _ hv ih =>
    exact ⟨sound_kernelOp H hE hk hlen hlen' (fun i a x h1 h2 => (ih i a x h1 h2).1)
        (resExprA_of hv),
      .inr (spineOK_table H hk _ _)⟩
  | natZero =>
    rename_i us
    obtain ⟨⟨cv, hcv, -, -, hp, hf⟩, -⟩ := H.natDecl
    exact ⟨hN.1 us, .inl ⟨_, us, List.nil, cv, rfl, .inl rfl, hcv, by simp [hp, hf]⟩⟩
  | natSucc _ ih => exact soundM_natSucc H hN henv hE hsub ih.1

/-- `SubjRedM` from `soundM_of`. -/
theorem subjRedM_of (H : MachineEnv E B lps σ lenv) (hN : NatLitSound E B lps)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) : SubjRedM E B lps σ :=
  fun he ht hev => (soundM_of H hN henv hE hsub hev).1 he ht

end EraseProof.Machine
