import Middle.Inline.Hyd.Front

/-!
# The user's term is provably equal to the program of the theorem

Lean's kernel does not compute a function by recursion on a relation, or a `partial_fixpoint`. In the source of the end theorem the driver
gives such a function another value, `N` unfoldings of its body (`Middle/Inline/Hyd/Unfold.lean`). The source also holds the user's own
definitions under other names, and a *definition* `userEqName` of the type `e₀ = e`: the user's term `e₀` is the program's term `e`.

* `defn_typed`: the type of a definition of the program has a typed proof in the program's environment, the definition itself. This needs no check
  besides those of today: the generator of the environment types the value of a definition. (It takes a theorem by its statement.)
* `eval_conv`: a program that evaluates to the number `n` converts to the literal `n`, in the source semantics `SrcEvalMA` of the end theorem.
* `userTerm_eq`: so `e₀ = n` has a typed proof.

A proof here uses the theorems of the program by their statements, as everything in the typed environment. Among them are the unfolding theorems
that the driver adds, and Lean's kernel has checked their proofs.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK Middle.ComposeK.Iface5 Middle.ComposeK.Iface9 Middle.ComposeK.Iface15
open EraseProof.ProgModel.Gen (exprEqL exprEqL_sound)
open Metalean (Defeq)

namespace Middle.Inline.Hyd

local notation "[]" => List.nil

/-! ## Provable equations -/

/-- The equation `a = b` between two terms of the type `T : Sort u`. -/
def eqTerm (u : Level) (T a b : Lean.Expr) : Lean.Expr :=
  mkAppN (.const ``Eq (List.cons u [])) (List.cons T (List.cons a (List.cons b []))).toArray

/-- **The equation `a = b` has a proof that is typed in the environment `E`.** -/
def EqProvable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) (u : Level) (T a b : Lean.Expr) : Prop :=
  ∃ (pr : Lean.Expr) (Q q : Metalean.Expr ζ lps.length 0),
    TrM E B lps .nil [] (eqTerm u T a b) Q ∧ TrM E B lps .nil [] pr q ∧ E[.nil] ⊢ q : Q

/-- **The type of a definition has a typed proof**: the definition. -/
theorem defn_typed {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo} (henv : ProgEnv P ζ E B)
    (hE : Metalean.EnvWF E) {c : Name} {d : DefinitionVal} (hc : findDecl P c = some (.defnInfo d)) {u : Level} {T a b : Lean.Expr}
    (ht : d.type = eqTerm u T a b) : EqProvable E B d.levelParams u T a b := by
  obtain ⟨-, -, Q, q, hQ, hq, hty⟩ := henv.lookup hE hc
  exact ⟨_, Q, q, ht ▸ hQ, hq, hty⟩

/-- The right side of a provable equation can be replaced by a term to which it converts. -/
theorem EqProvable.conv {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo} (henv : ProgEnv P ζ E B)
    (hE : Metalean.EnvWF E) {iv : InductiveVal} (hEq : findDecl P ``Eq = some (.inductInfo iv)) {lps : List Name} {u : Level}
    {T a b b' : Lean.Expr} (h : EqProvable E B lps u T a b) (hb : SrcConv E B lps b b') : EqProvable E B lps u T a b' := by
  obtain ⟨pr, Q, q, hQ, hq, hty⟩ := h
  obtain ⟨l, hl⟩ := hty.regular
  obtain ⟨ι, η, s, hB, -⟩ := henv.lookup_ind hEq
  have rfl' : ∀ x : Lean.Expr, SrcConv E B lps x x := fun _ _ _ hx ht => ⟨_, hx, ht⟩
  obtain ⟨Q', hQ', hd⟩ := SrcDefeq.special_congr hE hB rfl hQ hl (fun hs => SrcDefeq.satTr_ind_typed hs hl)
    (.cons (rfl' T) (.cons (rfl' a) (.cons hb .nil)))
  exact ⟨pr, Q', q, hQ', hq, .defeqDF hd hty⟩

/-! ## A program converts to its value -/

/-- **A program that evaluates to `n` converts to the literal `n`**, at a front program of a source that passes the checks. `q` is its λ□
program: the rules for the operations on numbers are proved for the program that the front gives (`MachineLenv`). -/
theorem eval_conv {s : FrontSrc} {p : FrontProg} (hcfg : s.cfg = cfgK) (hP : p.P = s.P)
    (hv : p.view = s.view) (hcf : p.cfg = s.cfg) (he : p.e = s.e) (hF : FrontHyp p)
    (hM : MachineSrc p.E p.B p.lps p.σ) (hOp : OpTypes p.E p.B) (hf : frontEndB s = true)
    (hc : frontChecksCB s = true) {q : LProg} (hq : frontM p = .ok q) {n : Nat} (hn : LeanMN.Eval p n) :
    SrcConv p.E p.B p.lps p.e (.lit (.natVal n)) := by
  simp only [frontEndB, Bool.and_eq_true] at hf
  obtain ⟨⟨g1, g2⟩, g4⟩ := hf
  have hS : SatSideFR p := satSideFR_of_B (by rw [hv, hcf, he]; exact g4)
  have hC : CasesShapeOK p.P := by rw [hP]; exact casesShapeOK_of_B g2
  have hH : CollectMHyp p.P p.view p.cfg := by rw [hP, hv, hcf]; exact collectMHyp_iff.1 g1
  have H : TravMRStatementFNAt p := travMRStatementFNAt_of_checksC p hOp fun D hD => by
    rw [hv, hcf, he] at hD
    unfold frontChecksCB at hc
    rw [hD] at hc
    rw [hP, hv, hcf, he]
    exact hc
  unfold frontM at hq
  split at hq
  · cases hq
  rename_i decls hcd
  split at hq
  · cases hq
  rename_i lenv tb inl hep
  · obtain ⟨lenv', tb', -, -, -, -, hL, -⟩ :=
      H hF (by rw [hcf, hcfg]; rfl) (by rw [hcf, hcfg]; rfl) hM hH hC decls _ inl hcd (hS decls hcd) hep
    obtain ⟨hsub, hcl, hpcl, hscl, hce, -, -, -, hS'⟩ := collectMSpec'_of hF.henv hF.hview hF.hpre hF.he hH hM hcd
    obtain ⟨v, hev, hnum⟩ := hn
    obtain ⟨hev', -⟩ := SrcEvalMA.restrictA hsub hcl hpcl hscl
      (fun _ _ h => SimInd.ctor_listed hF.henv h) (res_in hsub
        (collectDepsMachine_spec hF.henv hF.hview hF.hpre hF.he hH hM hcd).2.2.2.2.2.2.2.2
        hM.boolDecl) hce hev
    have hnum' : v = .lit (.natVal n) := hnum
    subst hnum'
    have HE := MachineEnv.of hS' hL
    exact fun {_ _} h ht => (soundMA_of HE (natLitSound_of HE.natBinds) hF.henv hF.hwf hsub hev').1 h ht
  · cases hq

/-! ## The user's term -/

/-- The name of the definition that states the equation of the user's term and the program's term. -/
def userEqName : Name := `_hydropus_user_eq

/-- **The user's term `e₀`** of a source: the source has a definition `userEqName` of the type `e₀ = s.e`, in `Nat`. `none` if there is no such
definition. -/
def userTerm? (s : FrontSrc) : Option Lean.Expr :=
  match findDecl s.P userEqName, findDecl s.P ``Eq with
  | some (.defnInfo d), some (.inductInfo _) => match d.type with
    | .app (.app (.app (.const ``Eq (List.cons (.succ .zero) [])) (.const ``Nat [])) e₀) e =>
      if d.levelParams.isEmpty && exprEqL e s.e then some e₀ else none
    | _ => none
  | _, _ => none

/-- `userTerm?` finds a typed proof of the equation. -/
theorem userTerm_provable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {s : FrontSrc} (henv : ProgEnv s.P ζ E B)
    (hE : Metalean.EnvWF E) {e₀ : Lean.Expr} (h : userTerm? s = some e₀) :
    (∃ iv, findDecl s.P ``Eq = some (.inductInfo iv)) ∧ EqProvable E B [] (.succ .zero) (.const ``Nat []) e₀ s.e := by
  unfold userTerm? at h
  split at h
  · rename_i d iv hd hi
    split at h
    · rename_i e₁ e ht
      split at h
      · rename_i hb
        cases h
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hb
        obtain ⟨hl, hb⟩ := hb
        cases exprEqL_sound hb
        have H := defn_typed henv hE hd (u := .succ .zero) (T := .const ``Nat []) (a := e₀) (b := s.e) ht
        rw [hl] at H
        exact ⟨⟨iv, hi⟩, H⟩
      · cases h
    · cases h
  · cases h

/-- **`e₀ = n` has a typed proof** in the environment of the program, for the user's term `e₀` and the value `n` of the program. -/
theorem userTerm_eq {s : FrontSrc} {p : FrontProg} (hcfg : s.cfg = cfgK) (hP : p.P = s.P)
    (hv : p.view = s.view) (hcf : p.cfg = s.cfg) (hl : p.lps = []) (he : p.e = s.e) (hF : FrontHyp p)
    (hM : MachineSrc p.E p.B p.lps p.σ) (hOp : OpTypes p.E p.B) (hf : frontEndB s = true)
    (hc : frontChecksCB s = true) {q : LProg} (hq : frontM p = .ok q) {e₀ : Lean.Expr} (hu : userTerm? s = some e₀) {n : Nat}
    (hn : LeanMN.Eval p n) : EqProvable p.E p.B [] (.succ .zero) (.const ``Nat []) e₀ (.lit (.natVal n)) := by
  have hcv : SrcConv p.E p.B p.lps p.e (.lit (.natVal n)) := eval_conv hcfg hP hv hcf he hF hM hOp hf hc hq hn
  have henv := hF.henv
  rw [hP] at henv
  obtain ⟨⟨iv, hi⟩, H⟩ := userTerm_provable henv hF.hwf hu
  rw [hl, he] at hcv
  exact H.conv henv hF.hwf hi hcv

/-- **`leanVeirHyd_text` with the user's term**: besides, if the source has the user's term `e₀`, then `e₀ = n` has a proof that is typed in the
environment of the program, for the value `n` of each program that compiles. -/
theorem leanVeirHyd_text_user {s : FrontSrc} (hcfg : s.cfg = cfgK)
    (h : k1EnvCheck 300 300 300 s = true)
    (ho : k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR 300 r) 300 300 s = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧
      (∀ (n₀ : Nat) (ds : Array (Decl .impure)) (txt : String),
        compileK4E n₀ p {} = .ok ds → Route.text {} ds = .ok txt →
        ∀ n, LeanMN.Eval p n → ∃ q : Middle.RouteRR.RcM.VBuilt, txt = q.C.module.print ∧ Route.Correct {} ds q n) ∧
      ∀ e₀, userTerm? s = some e₀ → ∀ (n₀ : Nat) (o : Middle.Red.BoxOpts) (ds : Array (Decl .impure)), compileK4E n₀ p o = .ok ds →
        ∀ n, LeanMN.Eval p n → EqProvable p.E p.B [] (.succ .zero) (.const ``Nat []) e₀ (.lit (.natVal n)) := by
  obtain ⟨⟨p, hP, hv, hcf, hl, he, hH⟩, _, h, ho⟩ := Middle.RouteRR.RcB.gen_of_front h ho
  have hM := machineSrc_of_checks ⟨p, hP, hv, hcf, hl, he, hH⟩ h
  have hOp := EraseProof.Machine.Iface2.opTypes_of_B ho
  refine ⟨p, hP, hv, hcf, hl, he, hH, fun n₀ ds txt hcp ht n hev => ?_, fun e₀ hu n₀ o ds hcp n hev => ?_⟩
  · obtain ⟨h1, h2⟩ := Middle.RouteRR.RcB.leanPure_at hcfg hP hv hcf he hH hM hOp hf hc n₀ ds hcp n hev
    exact Route.text_correct h1 h2.wcheck ht
  · obtain ⟨L, hL, -⟩ := compileK4E_ok hcp
    exact userTerm_eq hcfg hP hv hcf hl he hH hM hOp hf hc hL hu hev

end Middle.Inline.Hyd
