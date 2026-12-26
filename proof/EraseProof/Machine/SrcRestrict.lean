import EraseProof.Machine.FrontM
import EraseProof.Machine.Iface18.DecRestrict

/-!
# The source hypotheses at the closure, for `nat := .machine`

`MachineSrc.restrictA`: the environment hypotheses `MachineSrc` at the program's evaluation
environment give them at a sub-environment that is dependency-closed up to axiomatized values
(`DepClosedA`) and contains `Nat.zero`, `Nat.succ`, `Bool` and its constructors. The facts about
`σ` either do not read `σ` (the Metalean and kernel-table conjuncts), or read the declarations of
names of the sub-environment, on which the two agree (`ExtA.casesOn?_agreeA`,
`ExtA.specialArity_agreeA`), or hold vacuously for names outside it (a table constant outside
the closure has no arity). `res_in`: the constants of a kernel operation's result, a literal or a
constructor of `Bool`, are in such a sub-environment.

Counterpart: none (MetaRocq's environments are closed by MetaRocq's `wf_ext`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open EraseProof.Extend EraseProof.Restrict
open Metalean (Defeq EnvWF)

namespace EraseProof.Machine

/-- A name outside the declarations is no recognized `casesOn`. -/
theorem casesOn?_none_of {X : List ConstantInfo} {a : ConstantInfo → Bool}
    {rp : ConstantInfo → Option Lean.Expr} {c : Name} (h : findDecl X c = none) :
    EvalEnv.casesOn? ⟨X, a, rp⟩ c = none := by
  unfold EvalEnv.casesOn?
  dsimp only
  cases hci : casesInfo? X c with
  | none => rfl
  | some ci =>
    obtain ⟨T, d, I, R, -, -, hd, -⟩ := casesInfo?_reads hci
    rw [h] at hd; cases hd

/-- A name outside the declarations has no arity. -/
theorem specialArity_none_of {X : List ConstantInfo} {a : ConstantInfo → Bool}
    {rp : ConstantInfo → Option Lean.Expr} {c : Name} (h : findDecl X c = none) :
    specialArity ⟨X, a, rp⟩ c = none := by
  unfold specialArity
  dsimp only
  rw [h, casesOn?_none_of h]
  rfl

/-- **`MachineSrc` at the closure.** -/
theorem MachineSrc.restrictA {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {lps : List Name} {D P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    (hsub : SubEnv D P) (hcl : DepClosedA D (axiomatized view cfg))
    (hin : ∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true], (findDecl D n).isSome)
    (h : MachineSrc E B lps (evalEnvOf view cfg P)) : MachineSrc E B lps (evalEnvOf view cfg D) := by
  have agree : ∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
      findDecl D n = findDecl P n := fun n hn => findDecl_agree hsub (hin n hn)
  have hcD : ∀ {c : Name} {iv : InductiveVal},
      EvalEnv.casesOn? (evalEnvOf view cfg D) c = some iv → (findDecl D c).isSome := by
    intro c iv hcs
    cases hD : findDecl D c with
    | none =>
      have hn : EvalEnv.casesOn? (evalEnvOf view cfg D) c = none := casesOn?_none_of hD
      rw [hn] at hcs; cases hcs
    | some _ => rfl
  refine ⟨fun c op hk => ?_, h.natNE, h.spineNE, h.tableNS, ?_, h.tableKn,
    fun c op ci hk hci => h.tableLvl c op ci hk (findDecl_sub hsub hci),
    fun c ci hci hkn => h.natRecKn c ci (findDecl_sub hsub hci) hkn,
    fun c iv hcs hn => h.natCases c iv
      ((ExtA.casesOn?_agreeA hsub hcl (hcD hcs) _ _).symm.trans hcs) hn,
    h.boolNP, h.defeq,
    { np := fun c o ho hd => h.dec.np c o ho (decDeclB_up hsub hcl hd)
      defeq := fun ho hd => h.dec.defeq ho (decDeclB_up hsub hcl hd)
      prop := fun x y ho hd => h.dec.prop x y ho (decDeclB_up hsub hcl hd)
      pf := fun x y ho hd => h.dec.pf x y ho (decDeclB_up hsub hcl hd) }, ?_, h.natBinds⟩
  · have hp := h.table c op hk
    refine ⟨?_, hp.zero, hp.succ, fun ci hci => hp.ax ci (findDecl_sub hsub hci)⟩
    cases hD : findDecl D c with
    | none => exact specialArity_none_of hD
    | some _ =>
      exact (ExtA.specialArity_agreeA hsub hcl (by rw [hD]; rfl)).trans hp.arity
  · obtain ⟨⟨cv, hcv, h1⟩, ⟨cv', hcv', h2⟩⟩ := h.natDecl
    exact ⟨⟨cv, (agree _ (by simp)).trans hcv, h1⟩, ⟨cv', (agree _ (by simp)).trans hcv', h2⟩⟩
  · obtain ⟨hid, ⟨cv, hcv, h1⟩, ⟨cv', hcv', h2⟩⟩ := h.boolDecl
    refine ⟨?_, ⟨cv, (agree _ (by simp)).trans hcv, h1⟩, ⟨cv', (agree _ (by simp)).trans hcv', h2⟩⟩
    unfold IndIdOf at hid ⊢
    dsimp only [evalEnvOf] at hid ⊢
    rw [agree _ (by simp)]
    exact hid

/-- The results of the kernel table are in a closure that contains `Bool`'s constructors. -/
theorem res_in {D P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    (hsub : SubEnv D P)
    (hin : ∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true], (findDecl D n).isSome)
    (hB : BoolDecl (evalEnvOf view cfg P)) :
    ∀ (r : AsmNat.NatRes) (w : Lean.Expr), resExpr r = some w → ConstsIn (SibIn D) w := by
  obtain ⟨-, ⟨cf, hcf, -⟩, ⟨ct, hct, -⟩⟩ := hB
  have sib : ∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true], ∀ cv,
      findDecl P n = some (.ctorInfo cv) → SibIn D n := fun n hn cv hP =>
    ⟨hin n hn, fun rv hrv => by
      rw [findDecl_agree hsub (hin n hn), hP] at hrv; cases hrv⟩
  intro r w hr
  cases r with
  | nat n => simp only [resExpr, Option.some.injEq] at hr; subst hr; trivial
  | bool b =>
    simp only [resExpr, Option.some.injEq] at hr
    subst hr
    cases b
    · exact sib _ (by simp) cf hcf
    · exact sib _ (by simp) ct hct
  | dec _ => simp [resExpr] at hr

/-- **`CollectMSpec` with the five names in place of `MachineSrc` at the closure.** -/
def CollectMSpec' : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
    {lps : List Name} {e : Lean.Expr} {view : EnvView} {cfg : ErasureConfig}
    {t : Metalean.Expr ζ lps.length 0},
    ProgEnv P ζ E B → Metalean.EnvWF E → ViewAgrees view P → PreDefsOK E B view cfg P →
    TrM E B lps .nil List.nil e t → (∃ T, E[.nil] ⊢ t : T) → cfg.nat = .machine →
    MachineSrc E B lps (evalEnvOf view cfg P) → collectDepsMachine view cfg e = .ok decls →
    SubEnv decls P ∧ DepClosedA decls (axiomatized view cfg) ∧
    (∀ ci ∈ decls, ∀ pre, preDef? view cfg ci = some pre →
      (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone →
      axiomatized view cfg ci = false → ConstsIn (SibIn decls) pre) ∧
    (∀ ci ∈ decls, ∀ x, ReadExpr decls ci x → (axiomatized view cfg ci = false ∨ x = ci.type) →
      ConstsIn (SibIn decls) x) ∧
    ConstsIn (SibIn decls) e ∧ KernameInj decls ∧ BlockNamesInj decls ∧ ArityTypes decls ∧
    (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true], (findDecl decls n).isSome)

/-- `CollectMSpec'` gives `CollectMSpec`. -/
theorem CollectMSpec'.spec (h : CollectMSpec') : CollectMSpec := by
  intro ζ E B P decls lps e view cfg t henv hwf hview hpre he hty hnat hS hcd
  obtain ⟨hsub, hcl, hpcl, hscl, hc, hinj, hbinj, harity, hin⟩ :=
    h henv hwf hview hpre he hty hnat hS hcd
  exact ⟨hsub, hcl, hpcl, hscl, hc, hinj, hbinj, harity, res_in hsub hin hS.boolDecl,
    MachineSrc.restrictA hsub hcl hin hS⟩

/-- **K1, the front form, from the corrected statements** and `CollectMSpec'`. -/
theorem K1_front_of' (h1 : erases_correct_M_statement') (h2 : erasePure_erasesM_statement')
    (hC : CollectMSpec') : K1_front_statement' :=
  K1_front_of h1 h2 hC.spec

end EraseProof.Machine
