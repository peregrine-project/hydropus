import Middle.Inline.Hyd.LazyFront
import EraseProof.MachineEnv.EnvCheckD

/-!
# The step of the source, checked by computation

`ValsConv` (`LazyEnv.lean`) speaks about every environment of the older declarations, and a run of the checker about the one that it built.
What the theorems need of `ValsConv` is its consequence `Good`: the program with the new values has a well-formed environment that agrees with
the user's up to definitionally equal values. `buildC` builds the environment of the user's program as `Lazy.buildEnvD` does, and at each
definition with a new value it translates the new value and compares it with the old one, over the older declarations. Its result carries
`Good`.

* `slotsCheckC`: the bodies that the compiler reads for recursive functions, each new one equal by definition to the old one.
* `frontGenC`: the front of the user's program (`FrontOK`), with `Good`, the comparison of the main terms and of the compiled bodies.
* A failure names the declaration.

The new program is given by `new : Name → Option Expr`, the new values, for definitions and for the slots `f._unsafe_rec`.
-/

open Lean Erasure EraseProof Metalean
open EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.ProgModel.SlowF
open EraseProof.ProgModel.QEnv
open Middle.FrontProg.Closed EraseProof.MachineEnv.Lit
open EraseProof.MachineEnv.Lazy
open Middle.ComposeK.Iface13
open Middle.Inline.Hyd.LazyArgs (setVal findDecl_setVal_none setVal_indDecls entryWF_envRepl')

namespace Middle.Inline.Hyd.Prep

/-- The value of a definition after the step. -/
def valOf (new : Name → Option Lean.Expr) (v : DefinitionVal) : Lean.Expr := (new v.name).getD v.value

/-- **The program with the new values has a well-formed environment** over the same names that agrees with `g.E`, in both directions, up to
definitionally equal values. -/
def Good (F : DefinitionVal → Lean.Expr) {P : List ConstantInfo} (g : GEnv P) : Prop :=
  ∃ E' : Env g.ζ, ProgEnv (P.map (setVal F)) g.ζ E' g.B ∧ EnvWF E' ∧ EnvRepl g.E E' ∧ EnvRepl E' g.E

variable {F : DefinitionVal → Lean.Expr} {P : List ConstantInfo}

theorem Good.cast {Q : List ConstantInfo} (h : P = Q) {g : GEnv P} (H : Good F g) :
    Good F (⟨g.ζ, g.E, g.B, h ▸ g.henv, g.hwf⟩ : GEnv Q) := by
  subst h; exact H

theorem firstOk_ok {α : Type} {step : Nat → Except String α} {fs : List Nat} {a : α} (h : firstOk step fs = .ok a) :
    ∃ f, step f = .ok a := by
  induction fs with
  | nil => cases h
  | cons f fs ih =>
    cases fs with
    | nil => exact ⟨f, h⟩
    | cons f' fs =>
      rw [firstOk] at h
      split at h
      · rename_i a' ha; cases h; exact ⟨f, ha⟩
      · exact ih h
      · simp

/-! ## The steps that change no value -/

/-- A definition whose new value is equal by definition to the old one. -/
theorem good_defn {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {hP : ProgEnv P ζ E B} {hE : EnvWF E} (H : Good F ⟨ζ, E, B, hP, hE⟩) {v : DefinitionVal}
    {t e e' : Metalean.Expr ζ v.levelParams.length 0} (hn : findDecl P v.name = none) (hl : v.levelParams.Nodup) (hs : v.safety = .safe)
    (ha : v.name ∈ v.all) (ht : TrM E B v.levelParams .nil List.nil v.type t)
    (he : TrM E B v.levelParams .nil List.nil v.value e) (he' : TrM E B v.levelParams .nil List.nil (F v) e') (hty : ∃ l, E[.nil] ⊢ t : .sort l) (hq : E[.nil] ⊢ e ≡ e' : t) (hwf) :
    Good F (⟨_, _, _, .defn hP hn hl hs ha ht he, hwf⟩ : GEnv (.defnInfo v :: P)) := by
  obtain ⟨E', hP', hE', hR, hL⟩ := H
  have hent' : Metalean.EntryWF E (.def t e') := .def hty hq.right
  exact ⟨E'.snoc (.def t e'), .defn (v := { v with value := F v }) hP' (findDecl_setVal_none F hn) hl hs ha (trM_envRepl hR ht)
    (trM_envRepl hR he'), .snoc hE' (entryWF_envRepl' hR hent'), (envRepl_snoc_def hq).trans (envRepl_snoc hR _),
    (envRepl_snoc hL _).trans (envRepl_snoc_def hq.symm)⟩

theorem good_stepDecl {g : GEnv P} {K : EraseProof.MachineEnv.Arith.OpsK g.E g.B} (H : Good F g) {ci : ConstantInfo}
    (hci : ∀ v, ci = .defnInfo v → F v = v.value) {f : Nat} {g' : GEnv (ci :: P)} (h : stepDeclK g K ci f = .ok g') : Good F g' := by
  obtain ⟨E', hP', hE', hR, hL⟩ := id H
  unfold stepDeclK at h
  cases ci with
  | axiomInfo v =>
    simp only at h
    repeat' split at h
    all_goals cases h
    rename_i hf hn hu _ _ ht hty _
    exact ⟨_, .axiom hP' (findDecl_setVal_none F (Option.isNone_iff_eq_none.mp hf)) hn hu (trM_envRepl hR ht),
      .snoc hE' (entryWF_envRepl' hR (.axiom ⟨_, hty⟩)), envRepl_snoc hR _, envRepl_snoc hL _⟩
  | defnInfo v =>
    simp only at h
    repeat' split at h
    all_goals cases h
    rename_i hf hn hs ha _ _ ht he hty hvt _
    exact good_defn (P := P) (hP := g.henv) (hE := g.hwf) H (Option.isNone_iff_eq_none.mp hf) hn (safe_of_B hs) ha ht he
      (by rw [hci v rfl]; exact he) ⟨_, hty⟩ hvt _
  | thmInfo v =>
    simp only at h
    repeat' split at h
    all_goals cases h
    rename_i hf hn ha hc _ _ _ _ ht _ hty hvt _ hl
    subst hl
    exact ⟨_, .thm hP' (findDecl_setVal_none F (Option.isNone_iff_eq_none.mp hf)) hn ha
        (constsIn_of_B (fun c h => by simpa using h) hc) (trM_envRepl hR ht) (defeq_envRepl hR hty),
      .snoc hE' (entryWF_envRepl' hR (.opaque hvt ⟨_, hty⟩)), envRepl_snoc hR _, envRepl_snoc hL _⟩
  | opaqueInfo v =>
    simp only at h
    repeat' split at h
    all_goals cases h
    rename_i hf hn hu ha _ _ ht he hty hvt _
    exact ⟨_, .opaque hP' (findDecl_setVal_none F (Option.isNone_iff_eq_none.mp hf)) hn hu ha (trM_envRepl hR ht) (trM_envRepl hR he)
        (defeq_envRepl hR hvt),
      .snoc hE' (entryWF_envRepl' hR (.opaque hvt ⟨_, hty⟩)), envRepl_snoc hR _, envRepl_snoc hL _⟩
  | quotInfo v => cases h
  | inductInfo v => cases h
  | ctorInfo v => cases h
  | recInfo v => cases h

theorem good_stepBlockW {k : Nat} {g : GEnv P} (H : Good F g) {name : Name} {ι : IndSig} {I : Inductive g.ζ ι} {lps : List Name}
    {Is : Fin ι.nsorts → InductiveVal} {Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal} {Rs : Fin ι.nsorts → RecursorVal}
    {orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat} {B' : Binds (g.ζ.snoc (.inductive ι))}
    {hB' : BindsExt g.B B' ((IndBlock.decls Is Cs Rs).map (·.name))} {g' : GEnv (IndBlock.decls Is Cs Rs ++ P)}
    (h : stepBlockW k g name I lps Is Cs Rs orders B' hB' = .ok g') : Good F g' := by
  obtain ⟨E', hP', hE', hR, hL⟩ := id H
  unfold stepBlockW at h
  simp only at h
  repeat' split at h
  all_goals cases h
  rename_i _ hI _ hnd hfr hlp hib _ hct _
  have hR' := envRepl_snoc hR (.inductive I)
  refine ⟨E'.snoc (.inductive I), ?_, .snoc hE' (entryWF_envRepl' hR (.inductive hI)), hR', envRepl_snoc hL _⟩
  rw [List.map_append, setVal_indDecls]
  exact .induct hP' hnd (fun ci h => findDecl_setVal_none F (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hfr ci h)))
    (fun ci hci => of_decide_eq_true (List.all_eq_true.mp hlp ci hci)) hB' (indBlock_envRepl hR' (indBlock_of_D hib))
    (fun ci h => constTyped_envRepl hR' (hct ci h))

/-- A block of several inductive types. -/
theorem good_stepBlockM {k : Nat} {g : GEnv P} (H : Good F g) {ds : List BlockData} {g' : GEnv (declsM ds ++ P)}
    (h : stepBlockM k g ds = .ok g') : Good F g' := by
  unfold stepBlockM at h
  split at h
  · rename_i g₁ hg
    cases h
    exact Good.cast (congrArg (· ++ P) (declsM_eq ds)) (good_stepBlockW H hg)
  · cases h

theorem good_stepQuot {k : Nat} {g : GEnv P} (H : Good F g) {qi ql qm qt : QuotVal} {g'} (h : stepQuot k g qi ql qm qt = .ok g') :
    Good F g' := by
  obtain ⟨E', hP', hE', hR, hL⟩ := id H
  have hinv := g'.henv
  unfold stepQuot at h
  simp only at h
  repeat' split at h
  all_goals cases h
  rename_i _ η hB hb _ hn hs hf hl _ hct _
  have hR' := envRepl_snoc hR (.quot η)
  refine ⟨E'.snoc (.quot η), ?_, .snoc hE' (entryWF_envRepl' hR (.quot hb)), hR', envRepl_snoc hL _⟩
  refine ProgEnv.quot (qs := [qt, qm, ql, qi]) (B' := quotBinds g.B) hP' hB hn
    (fun q hq => findDecl_setVal_none F (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hf q hq)))
    (fun q hq => of_decide_eq_true (List.all_eq_true.mp hl q hq)) ?_ fun q hq => ?_
  · intro n hnot
    rw [hn] at hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    obtain ⟨h1, h2, h3, h4⟩ := hnot
    simp [quotBinds, h1, h2, h3, h4]
  · have h := quotShape_of_B (List.all_eq_true.mp hs q hq)
    exact ⟨quotBinds_of_shape g.B h, constTyped_envRepl hR' (hct _ (List.mem_map_of_mem hq)), h⟩

/-! ## The comparison of two values -/

section
variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {lps : List Name}

/-- A translated type with its sort, and two translated terms of this type that are equal by definition. -/
abbrev ConvIn (E : Env ζ) (B : Binds ζ) (lps : List Name) {n : Nat} (Γ : Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n)
    (ty e e' : Lean.Expr) : Type :=
  {r : Metalean.Expr ζ lps.length n × Metalean.Expr ζ lps.length n × Metalean.Expr ζ lps.length n × Metalean.Level lps.length //
    TrM E B lps Γ Δ ty r.1 ∧ TrM E B lps Γ Δ e r.2.1 ∧ TrM E B lps Γ Δ e' r.2.2.1 ∧ E[Γ] ⊢ r.1 : .sort r.2.2.2 ∧
      E[Γ] ⊢ r.2.1 ≡ r.2.2.1 : r.1}

/-- The comparison in a context, with the built-in functions `F`. -/
def convBase (hE : EnvWF E) (F : EraseProof.ProgModel.SlowC.Fast E) (f : Nat) {n : Nat} (Γ : Ctx ζ lps.length 0 n) (hΓ : E[Γ] ⊢ ok) (Δ : MLCtx ζ lps.length n)
    (ty e e' : Lean.Expr) : Option (ConvIn E B lps Γ Δ ty e e') :=
  match trR (B := B) (chkA F f) hE f Γ hΓ Δ ty, trR (B := B) (chkA F f) hE f Γ hΓ Δ e, trR (B := B) (chkA F f) hE f Γ hΓ Δ e' with
  | some ⟨t, ht⟩, some ⟨v, hv⟩, some ⟨v', hv'⟩ =>
    match (chkA F f).checkIsType hE hΓ t with
    | .ok ⟨l, h⟩ =>
      match (chkA F f).checkAgainst hE hΓ v t ⟨l, h⟩, (chkA F f).checkAgainst hE hΓ v' t ⟨l, h⟩ with
      | .ok ⟨hvt⟩, .ok ⟨hvt'⟩ =>
        match (chkA F f).isDefEq hE hΓ t v v' hvt hvt' with
        | .ok ⟨hq⟩ => some ⟨(t, v, v', l), ht, hv, hv', h, hq⟩
        | .error _ => none
      | _, _ => none
    | .error _ => none
  | _, _, _ => none

/-- **The comparison, with the literals `ks` as variables in all three terms** (`Lazy.declLits`). -/
def convLits (hE : EnvWF E) (hord : OrdOK B) {ηN : Metalean.Head ζ (.inductive natSig)} (hN : NatHead B ηN) (F : EraseProof.ProgModel.SlowC.Fast E)
    (f : Nat) :
    (ks : List Nat) → {n : Nat} → (Γ : Ctx ζ lps.length 0 n) → E[Γ] ⊢ ok → (Δ : MLCtx ζ lps.length n) →
      (ty e e' : Lean.Expr) → Option (ConvIn E B lps Γ Δ ty e e')
  | [], _, Γ, hΓ, Δ, ty, e, e' => convBase hE F f Γ hΓ Δ ty e e'
  | j :: ks, _, Γ, hΓ, Δ, ty, e, e' =>
    match convLits hE hord hN F f ks (Γ.snoc (natTyM ηN)) (.snoc hΓ (natTyM_typ ηN Γ)) (Δ.pushLam none) (absLit j ty 0)
        (absLit j e 0) (absLit j e' 0) with
    | some ⟨(t, v, v', l), ht, hv, hv', htl, hq⟩ =>
      some ⟨(t.inst (natLitM ηN j), v.inst (natLitM ηN j), v'.inst (natLitM ηN j), l), by
        have h := trM_instLit hord hN hΓ ht (SlowW.natLitM_typedL ηN j) htl
        rwa [absLit_inst] at h, by
        have h := trM_instLit hord hN hΓ hv (SlowW.natLitM_typedL ηN j) hq.left
        rwa [absLit_inst] at h, by
        have h := trM_instLit hord hN hΓ hv' (SlowW.natLitM_typedL ηN j) hq.right
        rwa [absLit_inst] at h, (Defeq.inst_congr htl (SlowW.natLitM_typedL ηN j)).left,
        Defeq.inst_congr hq (SlowW.natLitM_typedL ηN j)⟩
    | none => none

/-- `convLits` with compact numerals (`Lazy.declTwo`). -/
def convTwo (henv : ProgEnv P ζ E B) (hE : EnvWF E) {ηN : Metalean.Head ζ (.inductive natSig)} (hN : NatHead B ηN) (f : Nat) (ks : List Nat)
    {n : Nat} (Γ : Ctx ζ lps.length 0 n) (hΓ : E[Γ] ⊢ ok) (Δ : MLCtx ζ lps.length n) (ty e e' : Lean.Expr)
    (K : EraseProof.MachineEnv.Arith.OpsK E B := .new opsPar hE) : Option (ConvIn E B lps Γ Δ ty e e') :=
  have hord := henv.metaOrderOK
  match EraseProof.MachineEnv.Arith.ar? opsPar hE hN.1 K with
  | none => none
  | some A =>
    let F := fastD henv hE hN A f
    let tr := fun x => twoLits (natHead_ar hN A) (trR (B := B) (chkA F f) hE f) ks Γ hΓ Δ x
    match tr ty, tr e, tr e' with
    | some ⟨(a, b), hb, h⟩, some ⟨(v, w), hw, h1⟩, some ⟨(v', w'), hw', h2⟩ =>
      match (chkA F f).checkIsType hE hΓ a with
      | .ok ⟨l, ha⟩ =>
        match (chkA F f).checkAgainst hE hΓ v a ⟨l, ha⟩, (chkA F f).checkAgainst hE hΓ v' a ⟨l, ha⟩ with
        | .ok ⟨hv⟩, .ok ⟨hv'⟩ =>
          match (chkA F f).isDefEq hE hΓ a v v' hv hv' with
          | .ok ⟨hq⟩ =>
            have ht := h.cv hE hΓ ha
            have hww := Defeq.defeqDF ht (((h1.cv hE hΓ hv).symm.trans hq).trans (h2.cv hE hΓ hv'))
            some ⟨(b, w, w', l), trM_of_two hord hΓ hb ht.right, trM_of_two hord hΓ hw hww.left, trM_of_two hord hΓ hw' hww.right, ht.right, hww⟩
          | .error _ => none
        | _, _ => none
      | .error _ => none
    | _, _, _ => none

/-- **Two closed terms of a closed type, equal by definition.** `K`: the equations of the operations on `Nat`, here and below. -/
def convAt (henv : ProgEnv P ζ E B) (hE : EnvWF E) (f : Nat) (lps : List Name) (ty e e' : Lean.Expr)
    (K : EraseProof.MachineEnv.Arith.OpsK E B := .new opsPar hE) : Option (ConvIn E B lps .nil List.nil ty e e') :=
  match natHead? B with
  | some ⟨_, hN⟩ => orForms f (bigLits litSmall e' (bigLits litSmall e (bigLits litSmall ty List.nil)))
      (fun f ks => convLits hE henv.metaOrderOK hN (fastL henv hE hN f K) f ks .nil ctxWF_nil List.nil ty e e')
      fun f ks => convTwo henv hE hN f ks .nil ctxWF_nil List.nil ty e e' K
  | none => convBase hE .none f .nil ctxWF_nil List.nil ty e e'

/-- Two translated terms of one type that are equal by definition. -/
abbrev TermsIn (E : Env ζ) (B : Binds ζ) (lps : List Name) {n : Nat} (Γ : Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n)
    (e e' : Lean.Expr) : Type :=
  {r : Metalean.Expr ζ lps.length n × Metalean.Expr ζ lps.length n //
    TrM E B lps Γ Δ e r.1 ∧ TrM E B lps Γ Δ e' r.2 ∧ ∃ T, E[Γ] ⊢ r.1 ≡ r.2 : T}

/-- The comparison of two terms without a given type. -/
def termsBase (hE : EnvWF E) (F : EraseProof.ProgModel.SlowC.Fast E) (f : Nat) {n : Nat} (Γ : Ctx ζ lps.length 0 n) (hΓ : E[Γ] ⊢ ok) (Δ : MLCtx ζ lps.length n)
    (e e' : Lean.Expr) : Option (TermsIn E B lps Γ Δ e e') :=
  match trR (B := B) (chkA F f) hE f Γ hΓ Δ e, trR (B := B) (chkA F f) hE f Γ hΓ Δ e' with
  | some ⟨v, hv⟩, some ⟨v', hv'⟩ =>
    match (chkA F f).infer hE hΓ v with
    | .ok ⟨T, h⟩ =>
      match (chkA F f).checkAgainst hE hΓ v' T h.regular with
      | .ok ⟨h'⟩ =>
        match (chkA F f).isDefEq hE hΓ T v v' h h' with
        | .ok ⟨hq⟩ => some ⟨(v, v'), hv, hv', T, hq⟩
        | .error _ => none
      | .error _ => none
    | .error _ => none
  | _, _ => none

/-- The same with the literals `ks` as variables. -/
def termsLits (hE : EnvWF E) (hord : OrdOK B) {ηN : Metalean.Head ζ (.inductive natSig)} (hN : NatHead B ηN) (F : EraseProof.ProgModel.SlowC.Fast E)
    (f : Nat) :
    (ks : List Nat) → {n : Nat} → (Γ : Ctx ζ lps.length 0 n) → E[Γ] ⊢ ok → (Δ : MLCtx ζ lps.length n) →
      (e e' : Lean.Expr) → Option (TermsIn E B lps Γ Δ e e')
  | [], _, Γ, hΓ, Δ, e, e' => termsBase hE F f Γ hΓ Δ e e'
  | j :: ks, _, Γ, hΓ, Δ, e, e' =>
    match termsLits hE hord hN F f ks (Γ.snoc (natTyM ηN)) (.snoc hΓ (natTyM_typ ηN Γ)) (Δ.pushLam none) (absLit j e 0)
        (absLit j e' 0) with
    | some ⟨(v, v'), hv, hv', hq⟩ =>
      some ⟨(v.inst (natLitM ηN j), v'.inst (natLitM ηN j)), by
        obtain ⟨T, hq⟩ := hq
        have h := trM_instLit hord hN hΓ hv (SlowW.natLitM_typedL ηN j) hq.left
        rwa [absLit_inst] at h, by
        obtain ⟨T, hq⟩ := hq
        have h := trM_instLit hord hN hΓ hv' (SlowW.natLitM_typedL ηN j) hq.right
        rwa [absLit_inst] at h, by
        obtain ⟨T, hq⟩ := hq
        exact ⟨_, Defeq.inst_congr hq (SlowW.natLitM_typedL ηN j)⟩⟩
    | none => none

/-- `termsLits` with compact numerals. -/
def termsTwo (henv : ProgEnv P ζ E B) (hE : EnvWF E) {ηN : Metalean.Head ζ (.inductive natSig)} (hN : NatHead B ηN) (f : Nat) (ks : List Nat)
    {n : Nat} (Γ : Ctx ζ lps.length 0 n) (hΓ : E[Γ] ⊢ ok) (Δ : MLCtx ζ lps.length n) (e e' : Lean.Expr)
    (K : EraseProof.MachineEnv.Arith.OpsK E B := .new opsPar hE) : Option (TermsIn E B lps Γ Δ e e') :=
  have hord := henv.metaOrderOK
  match EraseProof.MachineEnv.Arith.ar? opsPar hE hN.1 K with
  | none => none
  | some A =>
    let F := fastD henv hE hN A f
    let tr := fun x => twoLits (natHead_ar hN A) (trR (B := B) (chkA F f) hE f) ks Γ hΓ Δ x
    match tr e, tr e' with
    | some ⟨(v, w), hw, h1⟩, some ⟨(v', w'), hw', h2⟩ =>
      match (chkA F f).infer hE hΓ v with
      | .ok ⟨T, hv⟩ =>
        match (chkA F f).checkAgainst hE hΓ v' T hv.regular with
        | .ok ⟨hv'⟩ =>
          match (chkA F f).isDefEq hE hΓ T v v' hv hv' with
          | .ok ⟨hq⟩ =>
            have hww := ((h1.cv hE hΓ hv).symm.trans hq).trans (h2.cv hE hΓ hv')
            some ⟨(w, w'), trM_of_two hord hΓ hw hww.left, trM_of_two hord hΓ hw' hww.right, T, hww⟩
          | .error _ => none
        | .error _ => none
      | .error _ => none
    | _, _ => none

/-- **Two closed terms that are equal by definition.** -/
def termsAt (henv : ProgEnv P ζ E B) (hE : EnvWF E) (f : Nat) (lps : List Name) (e e' : Lean.Expr)
    (K : EraseProof.MachineEnv.Arith.OpsK E B := .new opsPar hE) : Option (TermsIn E B lps .nil List.nil e e') :=
  match natHead? B with
  | some ⟨_, hN⟩ => orForms f (bigLits litSmall e' (bigLits litSmall e List.nil))
      (fun f ks => termsLits hE henv.metaOrderOK hN (fastL henv hE hN f K) f ks .nil ctxWF_nil List.nil e e')
      fun f ks => termsTwo henv hE hN f ks .nil ctxWF_nil List.nil e e' K
  | none => termsBase hE .none f .nil ctxWF_nil List.nil e e'

end

/-! ## The fold -/

/-- **A definition with the new value `F v`.** -/
def stepDefC (F : DefinitionVal → Lean.Expr) (g : GEnv P) (K : EraseProof.MachineEnv.Arith.OpsK g.E g.B) (v : DefinitionVal) (f : Nat) :
    Except String {g' : GEnv (.defnInfo v :: P) // (Good F g → Good F g') ∧ EraseProof.MachineEnv.Arith.Ext g.E g.B g'.E g'.B} :=
  if hf : (findDecl P v.name).isNone = true then
  if hn : v.levelParams.Nodup then
  if hs : safeB v.safety = true then
  if ha : v.name ∈ v.all then
    match convAt g.henv g.hwf f v.levelParams v.type v.value (F v) K with
    | some ⟨_, ht, he, he', hty, hq⟩ =>
      .ok ⟨⟨_, _, _, .defn g.henv (Option.isNone_iff_eq_none.mp hf) hn (safe_of_B hs) ha ht he, .snoc g.hwf (.def ⟨_, hty⟩ hq.left)⟩,
        fun H => good_defn (hP := g.henv) (hE := g.hwf) H (Option.isNone_iff_eq_none.mp hf) hn (safe_of_B hs) ha ht he he'
          ⟨_, hty⟩ hq _, .mk _ _ (g.henv.set_ext (Option.isNone_iff_eq_none.mp hf) _)⟩
    | none => .error s!"definition {v.name}: the new value is not equal by definition to the old one, or not typed"
  else .error s!"definition {v.name}: not in its block"
  else .error s!"definition {v.name}: not safe"
  else .error s!"definition {v.name}: level parameters"
  else .error s!"definition {v.name}: name not fresh"

/-- The result of a step with a proof about it. -/
def withProof {α : Type} (x : Except String α) : Except String {a : α // x = .ok a} :=
  match x with
  | .ok a => .ok ⟨a, rfl⟩
  | .error e => .error e

/-- The equations of the operations after a step that gave `g'`, with the proof about `g'`. -/
def keepOps {F : DefinitionVal → Lean.Expr} {Q : List ConstantInfo} {g : GEnvK P} (g' : GEnv Q) (h : EraseProof.MachineEnv.Arith.Ext g.1.E g.1.B g'.E g'.B)
    (H : Good F g') : {g : GEnvK Q // Good F g.1} := ⟨⟨g', g.2.next opsPar h g'.hwf⟩, H⟩

/-- **The environment of the user's program, and that the new values keep it**: `Lazy.buildEnvK` with a comparison at each definition that has
a new value. -/
def buildC (new : Name → Option Lean.Expr) (fs : List Nat) :
    (fuel : Nat) → (P : List ConstantInfo) → Except String {g : GEnvK P // Good (valOf new) g.1}
  | _, [] => .ok ⟨⟨⟨_, _, _, .nil, .nil⟩, .new opsPar .nil⟩, .nil, .nil, .nil, EnvRepl.refl _, EnvRepl.refl _⟩
  | 0, _ :: _ => .error "fuel"
  | fuel + 1, .recInfo rv :: rest =>
    match splitCtors rest with
    | ⟨(cvs, .inductInfo iv :: P'), hr⟩ =>
      match buildC new fs fuel P' with
      | .ok ⟨g, H⟩ =>
        if hN : iv.name = ``Nat ∧ cvs.length = 2 then
          match withProof (firstOk (fun f => stepNat (SlowW.wOff + f) g.1 ⟨iv, cvs, rv⟩ hN.2) fs) with
          | .ok ⟨g', hg⟩ =>
            have heq : IndBlock.decls (ι := natSig) (fun _ => iv)
                (fun _ c => ctorAt ⟨iv, cvs, rv⟩ c.val) (fun _ => rv) ++ P' = .recInfo rv :: rest := by
              rw [natDecls_eq ⟨iv, cvs, rv⟩ hN.2, hr]; simp
            .ok (keepOps (g := g) ⟨g'.ζ, g'.E, g'.B, heq ▸ g'.henv, g'.hwf⟩ (have ⟨_, h⟩ := firstOk_ok hg; ext_stepBlockW h)
              (Good.cast heq (have ⟨_, h⟩ := firstOk_ok hg; good_stepBlockW H h)))
          | .error e => .error e
        else
        match withProof (firstOk (fun f => stepBlock (SlowW.wOff + f) g.1 ⟨iv, cvs, rv⟩) fs) with
        | .ok ⟨g', hg⟩ =>
          have heq : IndBlock.decls (IsOf ⟨iv, cvs, rv⟩) (CsOf ⟨iv, cvs, rv⟩) (RsOf ⟨iv, cvs, rv⟩) ++ P' =
              .recInfo rv :: rest := by rw [decls_eq, hr]; simp
          .ok (keepOps (g := g) ⟨g'.ζ, g'.E, g'.B, heq ▸ g'.henv, g'.hwf⟩ (have ⟨_, h⟩ := firstOk_ok hg; ext_stepBlockW h)
            (Good.cast heq (have ⟨_, h⟩ := firstOk_ok hg; good_stepBlockW H h)))
        | .error e => .error e
      | .error e => .error e
    | _ =>
      match splitBlock (.recInfo rv :: rest) with
      | some ⟨(ds, P'), hr⟩ =>
        match buildC new fs fuel P' with
        | .ok ⟨g, H⟩ =>
          match withProof (firstOk (fun f => stepBlockM (SlowW.wOff + f) g.1 ds) fs) with
          | .ok ⟨g', hg⟩ => .ok (keepOps (g := g) ⟨g'.ζ, g'.E, g'.B, hr ▸ g'.henv, g'.hwf⟩ (have ⟨_, h⟩ := firstOk_ok hg; ext_stepBlockM h)
              (Good.cast hr (have ⟨_, h⟩ := firstOk_ok hg; good_stepBlockM H h)))
          | .error e => .error e
        | .error e => .error e
      | none => .error s!"recursor {rv.name}: not at the head of a block of inductive types"
  | fuel + 1, .quotInfo qi :: .quotInfo ql :: .quotInfo qm :: .quotInfo qt :: P' =>
    match buildC new fs fuel P' with
    | .ok ⟨g, H⟩ =>
      match withProof (firstOk (fun f => stepQuot (SlowW.wOff + f) g.1 qi ql qm qt) fs) with
      | .ok ⟨g', hg⟩ => .ok (keepOps (g := g) g' (have ⟨_, h⟩ := firstOk_ok hg; ext_stepQuot h)
          (have ⟨_, h⟩ := firstOk_ok hg; good_stepQuot H h))
      | .error e => .error e
    | .error e => .error e
  | fuel + 1, .defnInfo v :: P' =>
    match buildC new fs fuel P' with
    | .ok ⟨g, H⟩ =>
      match hv : new v.name with
      | some _ => match firstOk (stepDefC (valOf new) g.1 g.2 v) fs with
        | .ok g' => .ok (keepOps (g := g) g'.1 g'.2.2 (g'.2.1 H))
        | .error e => .error e
      | none => match withProof (firstOk (stepDeclK g.1 g.2 (.defnInfo v)) fs) with
        | .ok ⟨g', hg⟩ => .ok (keepOps (g := g) g' (have ⟨_, h⟩ := firstOk_ok hg; ext_stepDecl h) (have ⟨_, h⟩ := firstOk_ok hg
            good_stepDecl H (fun v' he => by cases he; simp [valOf, hv]) h))
        | .error e => .error e
    | .error e => .error e
  | fuel + 1, ci :: P' =>
    match buildC new fs fuel P' with
    | .ok ⟨g, H⟩ =>
      if hci : ci.isDefinition = true then .error s!"{ci.name}: a definition" else
      match withProof (firstOk (stepDeclK g.1 g.2 ci) fs) with
      | .ok ⟨g', hg⟩ => .ok (keepOps (g := g) g' (have ⟨_, h⟩ := firstOk_ok hg; ext_stepDecl h) (have ⟨_, h⟩ := firstOk_ok hg
          good_stepDecl H (fun v he => by subst he; exact absurd rfl hci) h))
      | .error e => .error e
    | .error e => .error e

/-! ## The compiled bodies of recursive functions

The compiler reads the body of a recursive function `f` from the slot `f._unsafe_rec` (`Erasure.preDef?`), and `Good` says nothing about it:
the value of `f` in the typed environment is the one that Lean's kernel has. So the body in the slot is compared by itself. -/

section
variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ}

/-- **The compiled body of `ci` before and after the step**: there is none in both programs, or the two are equal by definition at the type
of `ci`. A recursive call is the constant `ci` itself. -/
def SlotEq (E : Env ζ) (B : Binds ζ) (ci : ConstantInfo) (x y : Option Lean.Expr) : Prop :=
  (x = none ∧ y = none) ∨ ∃ a b, x = some a ∧ y = some b ∧ ∃ t v v' : Metalean.Expr ζ ci.levelParams.length 0,
    TrM E B ci.levelParams .nil List.nil ci.type t ∧ TrM E B ci.levelParams .nil List.nil a v ∧
      TrM E B ci.levelParams .nil List.nil b v' ∧ E[.nil] ⊢ v ≡ v' : t

/-- The compiled bodies of the program `P` in the views `view` and `view'`. -/
def SlotsOK (E : Env ζ) (B : Binds ζ) (view view' : EnvView) (cfg : ErasureConfig) (P : List ConstantInfo) : Prop :=
  ∀ ci ∈ P, SlotEq E B ci (preDef? view cfg ci) (preDef? view' cfg ci)

/-- The condition of `PreDefsOK` for the declarations of `Q`. -/
abbrev PreConds (E : Env ζ) (B : Binds ζ) (view : EnvView) (cfg : ErasureConfig) (Q : List ConstantInfo) : Prop :=
  ∀ P₁ ci P₀ pre, Q = P₁ ++ ci :: P₀ → preDef? view cfg ci = some pre → PreCond E B ci P₀ pre

theorem preConds_cons {view : EnvView} {cfg : ErasureConfig} {ci : ConstantInfo} {Q : List ConstantInfo} (hQ : PreConds E B view cfg Q)
    (here : ∀ pre, preDef? view cfg ci = some pre → PreCond E B ci Q pre) : PreConds E B view cfg (ci :: Q) := by
  intro P₁ ci' P₀ pre heq hpre
  cases P₁ with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact here pre hpre
  | cons x P₁ =>
    simp only [List.cons_append, List.cons.injEq] at heq
    exact hQ P₁ ci' P₀ pre heq.2 hpre

/-- The constants of a compiled body: `ci` at its own levels, and older declarations. -/
def slotConstsB (ci : ConstantInfo) (Q : List ConstantInfo) (pre : Lean.Expr) : Bool :=
  constsInB (fun c => c == ci.name || (findDecl Q c).isSome) pre && constAtB ci.name (ci.levelParams.map .param) pre

theorem preCond_of_slot {ci : ConstantInfo} {Q : List ConstantInfo} {pre : Lean.Expr} (h : slotConstsB ci Q pre = true)
    {t v : Metalean.Expr ζ ci.levelParams.length 0} (ht : TrM E B ci.levelParams .nil List.nil ci.type t)
    (hv : TrM E B ci.levelParams .nil List.nil pre v) (hvt : E[.nil] ⊢ v : t) : PreCond E B ci Q pre := by
  rw [slotConstsB, Bool.and_eq_true] at h
  exact ⟨constsIn_of_B (fun c h => by simpa using h) h.1, constAt_of_B h.2, _, _, hv, ht, hvt⟩

variable {P : List ConstantInfo}

/-- **The check of the compiled bodies**: those of both programs are typed (`Lazy.preDefsCheckD`), and each new one is equal by definition to
the old one. -/
def slotsCheckC (henv : ProgEnv P ζ E B) (hE : EnvWF E) (fs : List Nat) (view view' : EnvView) (cfg : ErasureConfig) :
    (Q : List ConstantInfo) → Except String (PLift (PreConds E B view cfg Q ∧ PreConds E B view' cfg Q ∧ SlotsOK E B view view' cfg Q))
  | [] => .ok ⟨⟨fun P₁ _ _ _ h => (by cases P₁ <;> cases h), fun P₁ _ _ _ h => (by cases P₁ <;> cases h), fun _ h => nomatch h⟩⟩
  | ci :: Q =>
    match slotsCheckC henv hE fs view view' cfg Q with
    | .error e => .error e
    | .ok ⟨⟨hQ, hQ', hS⟩⟩ =>
      match hp : preDef? view cfg ci, hp' : preDef? view' cfg ci with
      | none, none => .ok ⟨⟨preConds_cons hQ fun pre h => (by rw [hp] at h; cases h),
          preConds_cons hQ' fun pre h => (by rw [hp'] at h; cases h), List.forall_mem_cons.mpr ⟨.inl ⟨hp, hp'⟩, hS⟩⟩⟩
      | none, some _ => .error s!"compiled body of {ci.name}: only the new program has one"
      | some _, none => .error s!"compiled body of {ci.name}: the new program has none"
      | some a, some b =>
        if ha : slotConstsB ci Q a = true then
        if hb : slotConstsB ci Q b = true then
          match firstOk (fun f => orErr "" (convAt henv hE f ci.levelParams ci.type a b)) fs with
          | .ok ⟨(t, v, v', _), ht, hv, hv', _, hq⟩ =>
            .ok ⟨⟨preConds_cons hQ fun pre h => (by rw [hp] at h; cases h; exact preCond_of_slot ha ht hv hq.left),
              preConds_cons hQ' fun pre h => (by rw [hp'] at h; cases h; exact preCond_of_slot hb ht hv' hq.right),
              List.forall_mem_cons.mpr ⟨.inr ⟨a, b, hp, hp', t, v, v', ht, hv, hv', hq⟩, hS⟩⟩⟩
          | .error _ =>
            -- which of the two is wrong
            match firstOk (fun f => orErr "not translated or not typed" (declAt henv hE f ci.levelParams ci.type a)) fs with
            | .error e => .error s!"pre-definition of {ci.name}: {e}"
            | .ok _ => .error s!"compiled body of {ci.name}: the new body is not equal by definition to the old one, or not typed"
        else .error s!"the new program: pre-definition of {ci.name}: constants or levels"
        else .error s!"pre-definition of {ci.name}: constants or levels"

/-- The conditions of `PreDefsB.pre` on the compiled body `pre` of `ci` that type no term: `ci` is in its block, whose members are definitions of
the program with a compiled body each, and the body has the members at their own levels and declarations older than the block. -/
def blockConstsB (view : EnvView) (cfg : ErasureConfig) (P : List ConstantInfo) (ci : ConstantInfo) (pre : Lean.Expr) : Bool :=
  decide (ci.name ∈ ci.all ∧ ci.all.Nodup) && (ci.all.all fun g => memberB view cfg (cutAfter ci.all P).1 ci g) &&
    constsInB (fun c => ci.all.contains c || (findDecl (cutAfter ci.all P).2 c).isSome) pre &&
      ci.all.all fun g => constAtB g (ci.levelParams.map .param) pre

theorem preCondB_of_slot {view : EnvView} {cfg : ErasureConfig} {ci : ConstantInfo} {pre : Lean.Expr} (hp : preDef? view cfg ci = some pre)
    (h : blockConstsB view cfg P ci pre = true) {t v : Metalean.Expr ζ ci.levelParams.length 0}
    (ht : TrM E B ci.levelParams .nil List.nil ci.type t) (hv : TrM E B ci.levelParams .nil List.nil pre v) (hvt : E[.nil] ⊢ v : t) :
    PreCondB E B view cfg P ci := by
  intro pre' h'
  rw [hp] at h'
  cases h'
  simp only [blockConstsB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs, hm⟩, hc⟩, ha⟩ := h
  exact ⟨hs.1, hs.2, _, _, cutAfter_eq ci.all P, fun g hg => memberB_sound (List.all_eq_true.1 hm g hg),
    constsIn_of_B (fun c h => by simp only [Bool.or_eq_true, List.contains_iff_mem] at h; exact h) hc,
    fun g hg => constAt_of_B (List.all_eq_true.1 ha g hg), _, _, hv, ht, hvt⟩

/-- `slotsCheckC` for a program with blocks of several functions (`Lazy.preDefsCheckB`). -/
def slotsCheckB (henv : ProgEnv P ζ E B) (hE : EnvWF E) (fs : List Nat) (view view' : EnvView) (cfg : ErasureConfig) :
    (Q : List ConstantInfo) → Except String (PLift ((∀ ci ∈ Q, PreCondB E B view cfg P ci) ∧ (∀ ci ∈ Q, PreCondB E B view' cfg P ci) ∧
      SlotsOK E B view view' cfg Q))
  | [] => .ok ⟨⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩⟩
  | ci :: Q =>
    match slotsCheckB henv hE fs view view' cfg Q with
    | .error e => .error e
    | .ok ⟨⟨hQ, hQ', hS⟩⟩ =>
      match hp : preDef? view cfg ci, hp' : preDef? view' cfg ci with
      | none, none => .ok ⟨⟨List.forall_mem_cons.mpr ⟨fun pre h => (by rw [hp] at h; cases h), hQ⟩,
          List.forall_mem_cons.mpr ⟨fun pre h => (by rw [hp'] at h; cases h), hQ'⟩, List.forall_mem_cons.mpr ⟨.inl ⟨hp, hp'⟩, hS⟩⟩⟩
      | none, some _ => .error s!"compiled body of {ci.name}: only the new program has one"
      | some _, none => .error s!"compiled body of {ci.name}: the new program has none"
      | some a, some b =>
        if ha : blockConstsB view cfg P ci a = true then
        if hb : blockConstsB view' cfg P ci b = true then
          match firstOk (fun f => orErr "" (convAt henv hE f ci.levelParams ci.type a b)) fs with
          | .ok ⟨(t, v, v', _), ht, hv, hv', _, hq⟩ =>
            .ok ⟨⟨List.forall_mem_cons.mpr ⟨preCondB_of_slot hp ha ht hv hq.left, hQ⟩,
              List.forall_mem_cons.mpr ⟨preCondB_of_slot hp' hb ht hv' hq.right, hQ'⟩,
              List.forall_mem_cons.mpr ⟨.inr ⟨a, b, hp, hp', t, v, v', ht, hv, hv', hq⟩, hS⟩⟩⟩
          | .error _ =>
            match firstOk (fun f => orErr "not translated or not typed" (declAt henv hE f ci.levelParams ci.type a)) fs with
            | .error e => .error s!"pre-definition of {ci.name}: {e}"
            | .ok _ => .error s!"compiled body of {ci.name}: the new body is not equal by definition to the old one, or not typed"
        else .error s!"the new program: pre-definition of {ci.name}: its block, constants or levels"
        else .error s!"pre-definition of {ci.name}: its block, constants or levels"

theorem preDefsB_of_blocks {view : EnvView} {cfg : ErasureConfig} (hb : blockDefsB view cfg P = true)
    (h : ∀ ci ∈ P, PreCondB E B view cfg P ci) : PreDefsB E B view cfg P :=
  ⟨fun _ hd => (blockDefsB_sound hb hd).imp id (·.1), fun _ hd => (blockDefsB_sound hb hd).imp (fun h => by rw [h]; rfl) (·.2), h⟩

theorem preDefsB_of_single {view : EnvView} {cfg : ErasureConfig} (henv : ProgEnv P ζ E B) (hs : singleBlocksC P = true)
    (h : PreConds E B view cfg P) : PreDefsB E B view cfg P :=
  PreDefsOK.toB ⟨singleBlocks_of_C hs, fun P₁ ci P₀ pre h' hp => h P₁ ci P₀ pre h' hp⟩ henv

/-- **The check of the compiled bodies of a program**: `slotsCheckC` if every function is alone in its block, else `slotsCheckB`. -/
def slotsCheckD (henv : ProgEnv P ζ E B) (hE : EnvWF E) (fs : List Nat) (view view' : EnvView) (cfg : ErasureConfig) :
    Except String (PLift (PreDefsB E B view cfg P ∧ PreDefsB E B view' cfg P ∧ SlotsOK E B view view' cfg P)) :=
  if hs : singleBlocksC P = true then
    match slotsCheckC henv hE fs view view' cfg P with
    | .error e => .error e
    | .ok ⟨⟨h, h', hS⟩⟩ => .ok ⟨⟨preDefsB_of_single henv hs h, preDefsB_of_single henv hs h', hS⟩⟩
  else if hb : blockDefsB view cfg P = true then
    if hb' : blockDefsB view' cfg P = true then
      match slotsCheckB henv hE fs view view' cfg P with
      | .error e => .error e
      | .ok ⟨⟨h, h', hS⟩⟩ => .ok ⟨⟨preDefsB_of_blocks hb h, preDefsB_of_blocks hb' h', hS⟩⟩
    else .error "the new program: a member of a block of several functions has no compiled pre-definition, is a `casesOn`, or is a type or a proof"
  else .error "a block of several functions: a member has no compiled pre-definition, is a `casesOn`, or is a type or a proof"

end

/-! ## The front -/

/-- **The step from the program `p` to the values `F` and the main term `e'`**: the new program has a good environment, and `e'` is equal by
definition to the main term of `p`. -/
structure StepOK (p : Pipeline.FrontProg) (F : DefinitionVal → Lean.Expr) (e' : Lean.Expr) : Prop where
  env : ∃ E' : Env p.ζ, ProgEnv (p.P.map (setVal F)) p.ζ E' p.B ∧ EnvWF E' ∧ EnvRepl p.E E' ∧ EnvRepl E' p.E
  main : ∃ t' T, TrM p.E p.B p.lps .nil List.nil e' t' ∧ p.E[.nil] ⊢ p.t ≡ t' : T

/-- **The front of the user's program with the check of the step.** `view'` and `e'` are the view and the main term of the new program. -/
def frontGenC (fs : List Nat) (u : FrontSrc) (new : Name → Option Lean.Expr) (view' : EnvView) (e' : Lean.Expr) :
    Except String {r : FrontOK u // StepOK r.1 (valOf new) e' ∧ PreDefsB r.1.E r.1.B view' r.1.cfg r.1.P ∧
      SlotsOK r.1.E r.1.B r.1.view view' r.1.cfg r.1.P} :=
  match buildC new fs u.P.length u.P with
  | .error e => .error e
  | .ok ⟨⟨g, K⟩, H⟩ =>
    if hv : viewNamesB u.view u.names = true then
      match slotsCheckD g.henv g.hwf fs u.view view' u.cfg with
      | .error e => .error e
      | .ok ⟨⟨hpre, hpre', hS⟩⟩ =>
        match firstOk (fun f => orErr "main term: not typed, or the new one is not equal by definition"
            (termsAt g.henv g.hwf f List.nil u.e e' K)) fs with
        | .error e => .error e
        | .ok ⟨(t, t'), ht, ht', hq⟩ =>
          .ok ⟨⟨⟨u.P, g.ζ, g.E, g.B, u.view, u.cfg, [], u.e, t⟩, rfl, rfl, rfl, rfl, rfl,
            ⟨g.henv, g.hwf, viewAgrees_of_B hv, hpre, ht, hq.imp fun _ h => h.left⟩⟩,
            ⟨H, t', hq.choose, ht', hq.choose_spec⟩, hpre', hS⟩
    else .error "view: names"

end Middle.Inline.Hyd.Prep
