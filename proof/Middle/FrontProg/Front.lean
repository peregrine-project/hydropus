import Middle.FrontProg.Weaken
import Pipeline.Front
import LBBoundary.FoSat
import EraseProof.Test.LBEval

/-!
# The front for whole programs under binary numbers

**The program form** `NatProgG`: a constant `c` of the program `P` applied to an input literal
`N` (`c N`), with the
context of the erasure theorems (the Metalean environment `E`, its name table `B`, the Metalean
form `t` of `c N`), the view and configuration of `#erase`. Two erasures of the same term:

* `frontGCompile`: the `.machine` front (`collectDepsMachine`, `erasePure` at `nat := .machine`),
  the program given to the composites;
* `p.unary`: the program at `nat := .peano`, whose front is the pipeline's front (the pure path
  of `#erase`, `collectDeps`, `erasePure`), covered by `erase_correct`.

**The source semantics** `SrcNatG p n`: `c N` evaluates under `SrcEval` (the source evaluation of
`erase_correct`, at the unary configuration, which reads literals as numerals) to a first-order value
whose structural erasure (`foErase`, MetaRocq's `compile_value_erase`) is the unary numeral of `n`.

**The hypotheses** `NatHypG p`: `front`, the six hypotheses of `erase_correct` that are not
decidable (`Pipeline.FrontHyp`: `ProgEnv`, `EnvWF`, `ViewAgrees`, `PreDefsOK`, `TrM`, typing; open
per program); `rel`, the two erasures are related (`EnvR`, `NR`, closed main terms; decided by
`relCheckG`; the unary environment extended by the inductive blocks that only the binary one
declares, `extInds`); `strict`, the binary program has a value under `LBEvalS RNatS` (decided by `evalS`).

**`frontG_eval`**: under `NatHypG p`, if `frontGCompile p = .ok (lenv, tb)` and the source value is
`n`, then `LBEvalS RNatS defaultFlags lenv tb (enc n)`.
The proof: the binary run (`strict`) gives a unary run of the unary program to a related value
(`sim_run`); `erase_correct_firstorder_sat` gives the unary run to `foErase v = numP n`; `LBEval` is
deterministic, and the binary value related to `numP n` is `enc n` (`NR.numP_res`).
-/

open Lean Erasure EraseProof EraseProof.TargetSubst AsmNat LcnfProof.PassB.N

namespace Middle.FrontProg

open Middle (BodiesClosed)

/-! ## Binary results related to a numeral -/

theorem numP_inj : ∀ {n k : Nat}, numP n = numP k → n = k
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by simp [numP] at h
  | _ + 1, 0, h => by simp [numP] at h
  | n + 1, k + 1, h => by
    simp only [numP, LBTerm.app.injEq, true_and] at h
    rw [numP_inj h]

theorem NR.not_ctorSucc {w : LBTerm} (h : NR (.construct natIndP 1 List.nil) w) : False := by
  generalize hp : LBTerm.construct natIndP 1 List.nil = p at h
  cases h with
  | construct hi => cases hp; exact hi rfl
  | num n => cases n <;> simp [numP] at hp
  | _ => cases hp

/-- **The binary value related to a numeral is its encoding**, if it is not `Nat.add m x`. -/
theorem NR.numP_res {n : Nat} {w : LBTerm} (h : NR (numP n) w)
    (hw : ∀ m x, w ≠ .app (.app (.const addK) m) x) : w = enc n := by
  generalize hp : numP n = p at h
  cases h with
  | num k => rw [numP_inj hp]
  | succ hm => exact absurd rfl (hw _ _)
  | app hf ha =>
    cases n with
    | zero => simp [numP] at hp
    | succ n =>
      simp only [numP, LBTerm.app.injEq] at hp
      obtain ⟨rfl, -⟩ := hp
      exact (NR.not_ctorSucc hf).elim
  | construct hi =>
    cases n with
    | zero => simp only [numP, LBTerm.construct.injEq] at hp; obtain ⟨rfl, -⟩ := hp; exact absurd rfl hi
    | succ n => simp [numP] at hp
  | _ => cases n <;> simp [numP] at hp

/-- **A binary result is not `Nat.add m x`** (the realised `Nat.add` of arity two is applied by
`axFull`). -/
theorem evalS_not_add2 {L : GlobalDeclarations}
    {t w : LBTerm} (h : LBEvalS RNatS defaultFlags L t w) :
    ∀ m x, w ≠ .app (.app (.const addK) m) x := by
  induction h with
  | box => intro m x e; cases e
  | beta _ _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | iota _ _ _ _ _ _ _ _ ih => exact ih
  | iotaSing _ _ _ _ _ _ ih => exact ih
  | fix _ _ _ _ _ _ _ ih => exact ih
  | fixValue =>
    intro m x e
    simp only [LBTerm.app.injEq] at e
    have := congrArg headOf e.1
    rw [headOf_mkApps] at this
    cases this
  | fix' _ _ _ _ _ _ _ ih => exact ih
  | delta _ _ _ ih => exact ih
  | proj _ _ _ _ _ _ _ ih => exact ih
  | projProp => intro m x e; cases e
  | construct =>
    intro m x e
    simp only [LBTerm.app.injEq] at e
    have := congrArg headOf e.1
    rw [headOf_mkApps] at this
    cases this
  | appCong hf hs _ _ _ =>
    intro m x e
    simp only [LBTerm.app.injEq] at e
    obtain ⟨rfl, -⟩ := e
    have hax := evalS_constHead hf addK (by simp [headOf])
    simp [isRAxApp, headOf, hax, rnatS_add] at hs
  | prim => intro m x e; cases e
  | atom ha => intro m x e; subst e; simp [lbAtom] at ha
  | axConst => intro m x e; cases e
  | axPartial _ _ hR hlt _ _ _ =>
    intro m x e
    rw [mkApps_snoc'] at e
    simp only [LBTerm.app.injEq] at e
    obtain ⟨rfl, rfl⟩ := mkApps_const_inj (vs' := List.cons m List.nil) e.1
    rw [rnatS_add] at hR
    cases hR
    simp at hlt
  | axFull _ _ hR _ _ hg _ _ =>
    intro m x e
    obtain ⟨op, xs, -, rfl⟩ := Middle.LBoxNat.rNatS_res hR hg
    cases hres : op.f xs with
    | nat n => rw [hres] at e; exact enc_ne_app _ _ _ e
    | bool b => rw [hres] at e; simp [NatRes.toLB, boolT] at e
    | dec b => rw [hres] at e; simp [NatRes.toLB, decT, mkApps] at e

/-! ## The program form -/

/-- **A program of the binary front**: the constant `c` of `P` applied to the literal `N`, with the
context of the erasure theorems (the Metalean form `t` of `c N` at no level parameters). -/
structure NatProgG where
  P : List ConstantInfo
  ζ : Metalean.Sigs
  E : Metalean.Env ζ
  B : Binds ζ
  view : EnvView
  cfg : ErasureConfig
  c : Name
  N : Nat
  t : Metalean.Expr ζ 0 0

/-- The source term `c N`. -/
def NatProgG.e (p : NatProgG) : Expr := .app (.const p.c List.nil) (.lit (.natVal p.N))

/-- The configuration of the binary front. -/
def NatProgG.cfgM (p : NatProgG) : ErasureConfig := { p.cfg with nat := .machine }

/-- The configuration of the unary program. -/
def NatProgG.cfgP (p : NatProgG) : ErasureConfig := { p.cfg with nat := .peano }

/-- The program at the unary configuration, as a `Pipeline.FrontProg`. -/
def NatProgG.unary (p : NatProgG) : Pipeline.FrontProg :=
  ⟨p.P, p.ζ, p.E, p.B, p.view, p.cfgP, List.nil, p.e, p.t⟩

/-- The binary front on the computational part of a program (view, configuration, constant,
input). -/
def frontGC (view : EnvView) (cfg : ErasureConfig) (c : Name) (N : Nat) :
    Except EraseError (GlobalDeclarations × LBTerm) :=
  let e : Expr := .app (.const c List.nil) (.lit (.natVal N))
  let cfgM : ErasureConfig := { cfg with nat := .machine }
  match collectDepsMachine view cfgM e with
  | .error err => .error err
  | .ok decls => match erasePure view cfgM decls e with
    | .error err => .error err
    | .ok (.untyped lenv (some tb), _) => .ok (lenv, tb)
    | .ok (.untyped _ none, _) => .error (.failed "no main term")

/-- The unary program's front (the pipeline's front at `p.unary`) on the computational part. -/
def frontPC (view : EnvView) (cfg : ErasureConfig) (c : Name) (N : Nat) :
    Except EraseError (GlobalDeclarations × LBTerm) :=
  let e : Expr := .app (.const c List.nil) (.lit (.natVal N))
  let cfgP : ErasureConfig := { cfg with nat := .peano }
  match collectDeps view cfgP e with
  | .error err => .error err
  | .ok decls => match erasePure view cfgP decls e with
    | .error err => .error err
    | .ok (.untyped lenv (some tb), _) => .ok (lenv, tb)
    | .ok (.untyped _ none, _) => .error (.failed "no main term")

/-- **The binary front**: the `.machine` fragment test and the pure eraser. -/
def frontGCompile (p : NatProgG) : Except EraseError (GlobalDeclarations × LBTerm) :=
  frontGC p.view p.cfg p.c p.N

theorem frontCompile_unary (p : NatProgG) :
    Pipeline.frontCompile p.unary = frontPC p.view p.cfg p.c p.N := rfl

/-- **The source semantics**: `c N` evaluates to a first-order value whose structural erasure is
the unary numeral of `n`. -/
def SrcNatG (p : NatProgG) (n : Nat) : Prop :=
  ∃ v, SrcEval p.unary.σ (SrcConv p.E p.B List.nil) p.e v ∧ FirstOrderValue p.unary.σ v ∧
    foErase p.unary.σ v List.nil = numP n

/-- **The hypotheses of the binary front**, as one structure. -/
structure NatHypG (p : NatProgG) : Prop where
  /-- The hypotheses of `erase_correct` that are not decidable, at the unary configuration
  (open per program). -/
  front : Pipeline.FrontHypS p.unary
  /-- The two erasures are related (decided by `relCheckG`, `rel_of_check`). -/
  rel : ∀ lenv tb, frontGCompile p = .ok (lenv, tb) →
    ∃ lenvP tbP, Pipeline.frontCompile p.unary = .ok (lenvP, tbP) ∧
      EnvR (lenvP ++ extInds lenvP lenv) lenv ∧ NR tbP tb ∧ closedn 0 tbP = true ∧
      closedn 0 tb = true
  /-- The binary program has a value under `LBEvalS RNatS` (decided by `evalS`, `strict_of_check`). -/
  strict : ∀ lenv tb, frontGCompile p = .ok (lenv, tb) →
    ∃ w, LBEvalS RNatS defaultFlags lenv tb w

/-! ## The checks -/

/-- The check of `NatHypG.rel` on the computational part: both erasures succeed and are related. -/
def relCheckC (k : Nat) (view : EnvView) (cfg : ErasureConfig) (c : Name) (N : Nat) : Bool :=
  match frontGC view cfg c N, frontPC view cfg c N with
  | .ok (lenv, tb), .ok (lenvP, tbP) =>
    envRB k (lenvP ++ extInds lenvP lenv) lenv && nrB k tbP tb && closedn 0 tbP && closedn 0 tb
  | _, _ => false

/-- The check of `NatHypG.rel`. -/
def relCheckG (k : Nat) (p : NatProgG) : Bool := relCheckC k p.view p.cfg p.c p.N

theorem rel_of_check {k : Nat} {p : NatProgG} (h : relCheckG k p = true) :
    ∀ lenv tb, frontGCompile p = .ok (lenv, tb) →
      ∃ lenvP tbP, Pipeline.frontCompile p.unary = .ok (lenvP, tbP) ∧
        EnvR (lenvP ++ extInds lenvP lenv) lenv ∧ NR tbP tb ∧ closedn 0 tbP = true ∧
        closedn 0 tb = true := by
  intro lenv tb hf
  unfold relCheckG relCheckC at h
  unfold frontGCompile at hf
  rw [hf] at h
  rw [frontCompile_unary]
  split at h
  · rename_i lenv' tb' lenvP tbP e1 e2
    cases e1
    simp only [Bool.and_eq_true] at h
    exact ⟨lenvP, tbP, e2, envRB_sound h.1.1.1, nrB_sound h.1.1.2, h.1.2, h.2⟩
  · cases h

/-- The check of `NatHypG.strict` on the computational part: the fuel evaluator `evalS` returns a
value. -/
def strictCheckC (k : Nat) (view : EnvView) (cfg : ErasureConfig) (c : Name) (N : Nat) : Bool :=
  match frontGC view cfg c N with
  | .ok (lenv, tb) => (evalS RNatS k lenv tb).isSome
  | .error _ => false

/-- The check of `NatHypG.strict`. -/
def strictCheckG (k : Nat) (p : NatProgG) : Bool := strictCheckC k p.view p.cfg p.c p.N

theorem strict_of_check {k : Nat} {p : NatProgG} (h : strictCheckG k p = true) :
    ∀ lenv tb, frontGCompile p = .ok (lenv, tb) → ∃ w, LBEvalS RNatS defaultFlags lenv tb w := by
  intro lenv tb hf
  unfold strictCheckG strictCheckC at h
  unfold frontGCompile at hf
  rw [hf] at h
  simp only at h
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  exact ⟨w, evalS_sound hw⟩

/-- `NatHypG` from the open hypotheses and the two checks. -/
theorem natHypG_of {k k' : Nat} {p : NatProgG} (hF : Pipeline.FrontHypS p.unary)
    (hr : relCheckG k p = true) (hs : strictCheckG k' p = true) : NatHypG p :=
  ⟨hF, rel_of_check hr, strict_of_check hs⟩

/-! ## The front theorem -/

/-- **The front for whole programs under binary numbers.** For a program `c N` under `NatHypG`,
compiled by the `.machine` front to `(lenv, tb)`, whose source value is `n`: the binary program
evaluates under the strict semantics `LBEvalS RNatS` to `enc n`. -/
theorem frontG_eval {p : NatProgG} (H : NatHypG p) {lenv : GlobalDeclarations} {tb : LBTerm}
    (hf : frontGCompile p = .ok (lenv, tb)) {n : Nat} (hev : SrcNatG p n) :
    LBEvalS RNatS defaultFlags lenv tb (enc n) := by
  obtain ⟨lenvP, tbP, hfP, E, hN, hcp, hcm⟩ := H.rel lenv tb hf
  obtain ⟨w, hw⟩ := H.strict lenv tb hf
  obtain ⟨v, hv, hNv⟩ := sim_run E hN hcp hcm hw
  obtain ⟨vs, hvs, hfo, hnum⟩ := hev
  obtain ⟨decls, inl, hfrag, hrun⟩ := Pipeline.eraseEntry_of_frontCompile hfP
  obtain ⟨lenv', tb', hp, hlb, -⟩ := Boundary.erase_correct_firstorder_sat H.front.henv
    H.front.hwf H.front.hview (H.front.hpre.toB H.front.henv) H.front.he H.front.hty hfrag hrun hvs hfo
  cases hp
  rw [hnum] at hlb
  have e := EraseProof.Test.LBEval.deterministic hv (LBEval.append hlb)
  subst e
  rw [NR.numP_res hNv (evalS_not_add2 hw)] at hw
  exact hw

end Middle.FrontProg
