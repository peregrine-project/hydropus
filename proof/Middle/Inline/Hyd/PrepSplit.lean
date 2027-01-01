import Middle.ComposeK.Word.OpAlt
import Middle.FrontProg.EnvLit.Basic
import Middle.Inline.Hyd.PrepEq
import EraseProof.MachineEnv.SlowG

/-!
# The check of the preparation, one declaration at a time

`prepCheckD` builds the typed environment of a program and checks it in one evaluation. In Lean's kernel the caches of this evaluation live
until its end, and the environment is a nest of unevaluated terms: more than 12 GB at a program of 65 declarations. Here the same check is
cut into theorems, each with one evaluation over data in normal form:

* `EnvAt F P E B`: `E` with the name table `B` is a well-formed environment of the declarations `P`, and the new values `F` keep it. There is one
  theorem for each kind of declaration (`EnvAt.defn`, `EnvAt.block`, …), from `EnvAt` at the older declarations. Its data, the
  translated type and value, are given, and its check compares them with what the translation computes.
* `SlotsAt`: the bodies that the compiler reads for recursive functions, by the declaration.
* `PrepParts`: the checks on the last environment, each by itself. `prepared_of_parts`: they give what `prepD` gives (`Prepared`).
* `prep_value_parts`, `repl_value_parts`: the conclusions of `prep_value_all` and `repl_value_all`.

Counterpart: none.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Metalean
open EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.ProgModel.SlowF
open EraseProof.ProgModel.QEnv
open Pipeline Pipeline.Spec
open EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.Lit EraseProof.MachineEnv.Lazy
open Middle.FrontProg.Closed Middle.FrontProg.EnvLit
open Middle.ComposeK.Iface13

namespace Middle.Inline.Hyd.Prep

/-! ## The environment -/

/-- **`E` with the name table `B` is a well-formed environment of the declarations `P`**, and so it is with the new values `F` (`Good`). -/
structure EnvAt (F : DefinitionVal → Lean.Expr) (P : List ConstantInfo) {ζ : Sigs} (E : Env ζ) (B : Binds ζ) : Prop where
  env : ProgEnv P ζ E B
  wf : EnvWF E
  good : Good F (⟨ζ, E, B, env, wf⟩ : GEnv P)

variable {F : DefinitionVal → Lean.Expr} {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ}

theorem EnvAt.nil : EnvAt F List.nil Env.nil (fun _ => none) := ⟨.nil, .nil, .nil, .nil, .nil, EnvRepl.refl _, EnvRepl.refl _⟩

/-- A name that is not declared, and distinct universe parameters. -/
def freshB (P : List ConstantInfo) (n : Name) (lps : List Name) : Bool := (findDecl P n).isNone && decide lps.Nodup

theorem fresh_of_B {n : Name} {lps : List Name} (h : freshB P n lps = true) : findDecl P n = none ∧ lps.Nodup := by
  simpa [freshB] using h

/-! ### The typing of the data

`tyG` and `declG` compare the data with the translation first, and then type the data, which are in normal form, with a checker `R`. In Lean's
kernel `R` is `SlowG.recG`, whose repeated calls the kernel shares. It has no rule for large literals and no lazy unfolding, so there is a second way:
at a fuel `f ≥ wOff` the checks are those of the driver (`tyAt`, `declAt`, at `f - wOff`), which type the translation. -/

section
variable {lps : List Name}

/-- A translation to `t`. -/
def trG (R : SlowF.Rec E lps.length) (hE : EnvWF E) (f : Nat) (e : Lean.Expr) (t : Metalean.Expr ζ lps.length 0) : Bool :=
  match trR (B := B) R hE f .nil ctxWF_nil List.nil e with
  | some ⟨t', _⟩ => eqE t' t
  | none => false

theorem trM_of_G {R : SlowF.Rec E lps.length} {hE : EnvWF E} {f : Nat} {e : Lean.Expr} {t : Metalean.Expr ζ lps.length 0}
    (hb : trG (B := B) R hE f e t = true) : TrM E B lps .nil List.nil e t := by
  unfold trG at hb
  split at hb
  · rename_i t' ht _
    cases eqE_sound hb
    exact ht
  · cases hb

/-- The type `ty` is translated to `t`, and typed. -/
def tyG (R : SlowF.Rec E lps.length) (hE : EnvWF E) (f : Nat) (ty : Lean.Expr) (t : Metalean.Expr ζ lps.length 0) : Bool :=
  trG (B := B) R hE f ty t && (R.checkIsType hE ctxWF_nil t).toBool

/-- The type `ty` and the value `e` are translated to `t` and `v`, and typed; the sort of `t` satisfies `q`. -/
def declG (R : SlowF.Rec E lps.length) (hE : EnvWF E) (f : Nat) (q : Metalean.Level lps.length → Bool) (ty e : Lean.Expr)
    (t v : Metalean.Expr ζ lps.length 0) : Bool :=
  trG (B := B) R hE f ty t && trG (B := B) R hE f e v &&
    match R.checkIsType hE ctxWF_nil t with
    | .ok ⟨l, h⟩ => q l && (R.checkAgainst hE ctxWF_nil v t ⟨l, h⟩).toBool
    | .error _ => false

theorem ty_of_G {R : SlowF.Rec E lps.length} {hE : EnvWF E} {f : Nat} {ty : Lean.Expr} {t : Metalean.Expr ζ lps.length 0}
    (hb : tyG (B := B) R hE f ty t = true) : TrM E B lps .nil List.nil ty t ∧ ∃ l, E[.nil] ⊢ t : .sort l := by
  rw [tyG, Bool.and_eq_true] at hb
  obtain ⟨ht, hb⟩ := hb
  match hc : R.checkIsType hE ctxWF_nil t with
  | .ok a => exact ⟨trM_of_G ht, a.1, a.2⟩
  | .error _ => rw [hc] at hb; cases hb

theorem decl_of_G {R : SlowF.Rec E lps.length} {hE : EnvWF E} {f : Nat} {q : Metalean.Level lps.length → Bool} {ty e : Lean.Expr}
    {t v : Metalean.Expr ζ lps.length 0} (hb : declG (B := B) R hE f q ty e t v = true) :
    TrM E B lps .nil List.nil ty t ∧ TrM E B lps .nil List.nil e v ∧ ∃ l, q l = true ∧ E[.nil] ⊢ t : .sort l ∧ E[.nil] ⊢ v : t := by
  rw [declG, Bool.and_eq_true, Bool.and_eq_true] at hb
  obtain ⟨⟨ht, hv⟩, hb⟩ := hb
  split at hb
  · rename_i l h _
    rw [Bool.and_eq_true] at hb
    exact ⟨trM_of_G ht, trM_of_G hv, l, hb.1, h, holds_of_toBool hb.2⟩
  · cases hb

end

/-- The type `ty` is translated to `t`, and typed. -/
def tyB (h : EnvAt F P E B) (f : Nat) (lps : List Name) (ty : Lean.Expr) (t : Metalean.Expr ζ lps.length 0) : Bool :=
  if f < SlowW.wOff then tyG (B := B) (SlowG.recG f) h.wf f ty t else
  match tyAt h.env h.wf (f - SlowW.wOff) lps ty with
  | some ⟨(t', _), _⟩ => eqE t' t
  | none => false

theorem ty_of_B {h : EnvAt F P E B} {f : Nat} {lps : List Name} {ty : Lean.Expr} {t : Metalean.Expr ζ lps.length 0}
    (hb : tyB h f lps ty t = true) : TrM E B lps .nil List.nil ty t ∧ ∃ l, E[.nil] ⊢ t : .sort l := by
  unfold tyB at hb
  split at hb
  · exact ty_of_G hb
  split at hb
  · rename_i t' l hr _
    cases eqE_sound hb
    exact ⟨hr.1, l, hr.2⟩
  · cases hb

/-- The type `ty` and the value `e` are translated to `t` and `v`, and typed. -/
def declB (h : EnvAt F P E B) (f : Nat) (lps : List Name) (ty e : Lean.Expr) (t v : Metalean.Expr ζ lps.length 0) : Bool :=
  if f < SlowW.wOff then declG (B := B) (SlowG.recG f) h.wf f (fun _ => true) ty e t v else
  match declAt h.env h.wf (f - SlowW.wOff) lps ty e with
  | some ⟨(t', v', _), _⟩ => eqE t' t && eqE v' v
  | none => false

theorem decl_of_B {h : EnvAt F P E B} {f : Nat} {lps : List Name} {ty e : Lean.Expr} {t v : Metalean.Expr ζ lps.length 0}
    (hb : declB h f lps ty e t v = true) :
    TrM E B lps .nil List.nil ty t ∧ TrM E B lps .nil List.nil e v ∧ (∃ l, E[.nil] ⊢ t : .sort l) ∧ E[.nil] ⊢ v : t := by
  unfold declB at hb
  split at hb
  · obtain ⟨ht, hv, l, -, h, h'⟩ := decl_of_G hb
    exact ⟨ht, hv, ⟨l, h⟩, h'⟩
  split at hb
  · rename_i t' v' l hr _
    rw [Bool.and_eq_true] at hb
    cases eqE_sound hb.1
    cases eqE_sound hb.2
    exact ⟨hr.1, hr.2.1, ⟨l, hr.2.2.1⟩, hr.2.2.2⟩
  · cases hb

/-- The statement `ty` is translated to the proposition `t`, and the proof `e` is translated to `v` and typed. The proof is no part of the
environment, so `v` is data for this check only. -/
def proofB (h : EnvAt F P E B) (f : Nat) (lps : List Name) (ty e : Lean.Expr) (t v : Metalean.Expr ζ lps.length 0) : Bool :=
  if f < SlowW.wOff then declG (B := B) (SlowG.recG f) h.wf f (fun l => decide (l = .zero)) ty e t v else
  match declAt h.env h.wf (f - SlowW.wOff) lps ty e with
  | some ⟨(t', _, l), _⟩ => eqE t' t && decide (l = .zero)
  | none => false

theorem proof_of_B {h : EnvAt F P E B} {f : Nat} {lps : List Name} {ty e : Lean.Expr} {t v : Metalean.Expr ζ lps.length 0}
    (hb : proofB h f lps ty e t v = true) : TrM E B lps .nil List.nil ty t ∧ E[.nil] ⊢ t : .prop ∧ ∃ v, E[.nil] ⊢ v : t := by
  unfold proofB at hb
  split at hb
  · obtain ⟨ht, -, l, hl, h, h'⟩ := decl_of_G hb
    cases of_decide_eq_true hl
    exact ⟨ht, h, v, h'⟩
  split at hb
  · rename_i t' v' l hr _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    cases eqE_sound hb.1
    cases hb.2
    exact ⟨hr.1, hr.2.2.1, v', hr.2.2.2⟩
  · cases hb

/-- The type `ty` and the values `e` and `e'` are translated to `t`, `v` and `v'`, typed, and the values are equal by definition. -/
def convB (h : EnvAt F P E B) (f : Nat) (lps : List Name) (ty e e' : Lean.Expr) (t v : Metalean.Expr ζ lps.length 0) : Bool :=
  match convAt h.env h.wf f lps ty e e' with
  | some ⟨(t', v', _, _), _⟩ => eqE t' t && eqE v' v
  | none => false

theorem conv_of_B {h : EnvAt F P E B} {f : Nat} {lps : List Name} {ty e e' : Lean.Expr} {t v : Metalean.Expr ζ lps.length 0}
    (hb : convB h f lps ty e e' t v = true) : TrM E B lps .nil List.nil ty t ∧ TrM E B lps .nil List.nil e v ∧
      (∃ l, E[.nil] ⊢ t : .sort l) ∧ ∃ v', TrM E B lps .nil List.nil e' v' ∧ E[.nil] ⊢ v ≡ v' : t := by
  unfold convB at hb
  split at hb
  · rename_i t' v₁ v₂ l hr _
    rw [Bool.and_eq_true] at hb
    cases eqE_sound hb.1
    cases eqE_sound hb.2
    exact ⟨hr.1, hr.2.1, ⟨l, hr.2.2.2.1⟩, v₂, hr.2.2.1, hr.2.2.2.2⟩
  · cases hb

/-! ## One declaration -/

/-- The name table after a constant. -/
abbrev setC (B : Binds ζ) (n : Name) (kind : ConstKind) (nl : Nat) : Binds (ζ.snoc (.const kind nl)) :=
  B.wk.set n (.const .here)

/-- An axiom, from its typing. -/
theorem EnvAt.axiomT (h : EnvAt F P E B) {v : AxiomVal} {t : Metalean.Expr ζ v.levelParams.length 0}
    (hb : (freshB P v.name v.levelParams && !v.isUnsafe) = true) (ht : TrM E B v.levelParams .nil List.nil v.type t) (hty : E[.nil] ⊢ t typ) :
    EnvAt F (.axiomInfo v :: P) (E.snoc (.axiom t)) (setC B v.name .axiom v.levelParams.length) := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
  obtain ⟨hf, hu⟩ := hb
  obtain ⟨hf, hn⟩ := fresh_of_B hf
  obtain ⟨E', hP', hE', hR, hL⟩ := h.good
  exact ⟨.axiom h.env hf hn hu ht, .snoc h.wf (.axiom hty), _, .axiom hP' (LazyArgs.findDecl_setVal_none F hf) hn hu (trM_envRepl hR ht),
    .snoc hE' (LazyArgs.entryWF_envRepl' hR (.axiom hty)), envRepl_snoc hR _, envRepl_snoc hL _⟩

theorem EnvAt.axiom (h : EnvAt F P E B) (f : Nat) {v : AxiomVal} (t : Metalean.Expr ζ v.levelParams.length 0)
    (hb : (freshB P v.name v.levelParams && !v.isUnsafe && tyB h f v.levelParams v.type t) = true) :
    EnvAt F (.axiomInfo v :: P) (E.snoc (.axiom t)) (setC B v.name .axiom v.levelParams.length) := by
  rw [Bool.and_eq_true] at hb
  obtain ⟨ht, hty⟩ := ty_of_B hb.2
  exact h.axiomT hb.1 ht hty

/-- A safe definition that is alone in its block. -/
def defB (P : List ConstantInfo) (v : DefinitionVal) : Bool := freshB P v.name v.levelParams && safeB v.safety && decide (v.all = List.cons v.name List.nil)

/-- A definition, from its typing. `e'` is the translation of the value that `F` gives it. -/
theorem EnvAt.defnT (h : EnvAt F P E B) {v : DefinitionVal} {t e e' : Metalean.Expr ζ v.levelParams.length 0} (hb : defB P v = true)
    (ht : TrM E B v.levelParams .nil List.nil v.type t) (he : TrM E B v.levelParams .nil List.nil v.value e) (hty : E[.nil] ⊢ t typ)
    (he' : TrM E B v.levelParams .nil List.nil (F v) e') (hq : E[.nil] ⊢ e ≡ e' : t) :
    EnvAt F (.defnInfo v :: P) (E.snoc (.def t e)) (setC B v.name .def v.levelParams.length) := by
  simp only [Bool.and_eq_true, defB, decide_eq_true_eq] at hb
  obtain ⟨⟨hf, hs⟩, ha⟩ := hb
  obtain ⟨hf, hn⟩ := fresh_of_B hf
  have ha : v.name ∈ v.all := ha ▸ List.mem_singleton.2 rfl
  exact ⟨.defn h.env hf hn (safe_of_B hs) ha ht he, .snoc h.wf (.def hty hq.left),
    good_defn (hP := h.env) (hE := h.wf) h.good hf hn (safe_of_B hs) ha ht he he' hty hq _⟩

/-- A definition without a new value keeps its value. -/
theorem valOf_none {new : Name → Option Lean.Expr} {v : DefinitionVal} (h : (new v.name).isNone = true) : valOf new v = v.value := by
  simp [valOf, Option.isNone_iff_eq_none.mp h]

theorem EnvAt.defn {new : Name → Option Lean.Expr} (h : EnvAt (valOf new) P E B) (f : Nat) {v : DefinitionVal}
    (t e : Metalean.Expr ζ v.levelParams.length 0)
    (hb : ((new v.name).isNone && defB P v && declB h f v.levelParams v.type v.value t e) = true) :
    EnvAt (valOf new) (.defnInfo v :: P) (E.snoc (.def t e)) (setC B v.name .def v.levelParams.length) := by
  rw [Bool.and_eq_true, Bool.and_eq_true] at hb
  obtain ⟨ht, he, hty, hvt⟩ := decl_of_B hb.2
  exact h.defnT hb.1.2 ht he hty (valOf_none hb.1.1 ▸ he) hvt

/-- A definition with a new value. -/
theorem EnvAt.defnNew (h : EnvAt F P E B) (f : Nat) {v : DefinitionVal} (t e : Metalean.Expr ζ v.levelParams.length 0)
    (hb : (defB P v && convB h f v.levelParams v.type v.value (F v) t e) = true) :
    EnvAt F (.defnInfo v :: P) (E.snoc (.def t e)) (setC B v.name .def v.levelParams.length) := by
  rw [Bool.and_eq_true] at hb
  obtain ⟨ht, he, hty, v', he', hq⟩ := conv_of_B hb.2
  exact h.defnT hb.1 ht he hty he' hq

/-- The checks of a theorem that type no term. -/
def thmB (P : List ConstantInfo) (v : TheoremVal) : Bool :=
  freshB P v.name v.levelParams && decide (v.all = List.cons v.name List.nil) && constsInB (fun c => c != v.name) v.value

/-- A theorem, from its typing. -/
theorem EnvAt.thmT (h : EnvAt F P E B) {v : TheoremVal} {t e : Metalean.Expr ζ v.levelParams.length 0} (hb : thmB P v = true)
    (ht : TrM E B v.levelParams .nil List.nil v.type t) (hp : E[.nil] ⊢ t : .prop) (hvt : E[.nil] ⊢ e : t) :
    EnvAt F (.thmInfo v :: P) (E.snoc (.opaque t)) (setC B v.name .opaque v.levelParams.length) := by
  simp only [thmB, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨hf, ha⟩, hc⟩ := hb
  obtain ⟨hf, hn⟩ := fresh_of_B hf
  have hc : ConstsIn (· ≠ v.name) v.value := constsIn_of_B (fun c h => by simpa using h) hc
  obtain ⟨E', hP', hE', hR, hL⟩ := h.good
  exact ⟨.thm h.env hf hn ha hc ht hp, .snoc h.wf (.opaque hvt ⟨_, hp⟩), _,
    .thm hP' (LazyArgs.findDecl_setVal_none F hf) hn ha hc (trM_envRepl hR ht) (defeq_envRepl hR hp),
    .snoc hE' (LazyArgs.entryWF_envRepl' hR (.opaque hvt ⟨_, hp⟩)), envRepl_snoc hR _, envRepl_snoc hL _⟩

theorem EnvAt.thm (h : EnvAt F P E B) (f : Nat) {v : TheoremVal} (t e : Metalean.Expr ζ v.levelParams.length 0)
    (hb : (thmB P v && proofB h f v.levelParams v.type v.value t e) = true) :
    EnvAt F (.thmInfo v :: P) (E.snoc (.opaque t)) (setC B v.name .opaque v.levelParams.length) := by
  rw [Bool.and_eq_true] at hb
  obtain ⟨ht, hp, e, hvt⟩ := proof_of_B hb.2
  exact h.thmT hb.1 ht hp hvt

/-! ### Declarations with a large literal

The translation of a literal `k` is a numeral of `k` constructors, so a comparison with it needs `k` nested steps. With a literal above some
bound the data of the environment are what the driver's check gives (`tyLit`, `declLit`, `convLit`), and nothing is compared. -/

/-- The type that `tyAt` gives. -/
def tyLit (h : ProgEnv P ζ E B) (hE : EnvWF E) (f : Nat) (lps : List Name) (ty : Lean.Expr) : Metalean.Expr ζ lps.length 0 :=
  match tyAt h hE f lps ty with
  | some r => r.1.1
  | none => .sort .zero

/-- The type and the value that `declAt` gives. -/
def declLit (h : ProgEnv P ζ E B) (hE : EnvWF E) (f : Nat) (lps : List Name) (ty e : Lean.Expr) :
    Metalean.Expr ζ lps.length 0 × Metalean.Expr ζ lps.length 0 :=
  match declAt h hE f lps ty e with
  | some r => (r.1.1, r.1.2.1)
  | none => (.sort .zero, .sort .zero)

/-- The type and the first value that `convAt` gives. -/
def convLit (h : ProgEnv P ζ E B) (hE : EnvWF E) (f : Nat) (lps : List Name) (ty e e' : Lean.Expr) :
    Metalean.Expr ζ lps.length 0 × Metalean.Expr ζ lps.length 0 :=
  match convAt h hE f lps ty e e' with
  | some r => (r.1.1, r.1.2.1)
  | none => (.sort .zero, .sort .zero)

theorem EnvAt.axiomL (h : EnvAt F P E B) (f : Nat) {v : AxiomVal}
    (hb : (freshB P v.name v.levelParams && !v.isUnsafe && (tyAt h.env h.wf f v.levelParams v.type).isSome) = true) :
    EnvAt F (.axiomInfo v :: P) (E.snoc (.axiom (tyLit h.env h.wf f v.levelParams v.type))) (setC B v.name .axiom v.levelParams.length) := by
  rw [Bool.and_eq_true] at hb
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hb.2
  have heq : tyLit h.env h.wf f v.levelParams v.type = r.1.1 := by rw [tyLit, hr]
  rw [heq]
  exact h.axiomT hb.1 r.2.1 ⟨_, r.2.2⟩

theorem EnvAt.defnL {new : Name → Option Lean.Expr} (h : EnvAt (valOf new) P E B) (f : Nat) {v : DefinitionVal}
    (hb : ((new v.name).isNone && defB P v && (declAt h.env h.wf f v.levelParams v.type v.value).isSome) = true) :
    EnvAt (valOf new) (.defnInfo v :: P) (E.snoc (.def (declLit h.env h.wf f v.levelParams v.type v.value).1
      (declLit h.env h.wf f v.levelParams v.type v.value).2)) (setC B v.name .def v.levelParams.length) := by
  rw [Bool.and_eq_true, Bool.and_eq_true] at hb
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hb.2
  have heq : declLit h.env h.wf f v.levelParams v.type v.value = (r.1.1, r.1.2.1) := by rw [declLit, hr]
  rw [heq]
  exact h.defnT hb.1.2 r.2.1 r.2.2.1 ⟨_, r.2.2.2.1⟩ (by rw [valOf_none hb.1.1]; exact r.2.2.1) r.2.2.2.2

theorem EnvAt.defnNewL (h : EnvAt F P E B) (f : Nat) {v : DefinitionVal}
    (hb : (defB P v && (convAt h.env h.wf f v.levelParams v.type v.value (F v)).isSome) = true) :
    EnvAt F (.defnInfo v :: P) (E.snoc (.def (convLit h.env h.wf f v.levelParams v.type v.value (F v)).1
      (convLit h.env h.wf f v.levelParams v.type v.value (F v)).2)) (setC B v.name .def v.levelParams.length) := by
  rw [Bool.and_eq_true] at hb
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hb.2
  have heq : convLit h.env h.wf f v.levelParams v.type v.value (F v) = (r.1.1, r.1.2.1) := by rw [convLit, hr]
  rw [heq]
  exact h.defnT hb.1 r.2.1 r.2.2.1 ⟨_, r.2.2.2.2.1⟩ r.2.2.2.1 r.2.2.2.2.2

theorem EnvAt.thmL (h : EnvAt F P E B) (f : Nat) {v : TheoremVal}
    (hb : (thmB P v && match declAt h.env h.wf f v.levelParams v.type v.value with
      | some r => decide (r.1.2.2 = .zero)
      | none => false) = true) :
    EnvAt F (.thmInfo v :: P) (E.snoc (.opaque (declLit h.env h.wf f v.levelParams v.type v.value).1))
      (setC B v.name .opaque v.levelParams.length) := by
  rw [Bool.and_eq_true] at hb
  obtain ⟨hb, hd⟩ := hb
  split at hd
  · rename_i r hr
    have heq : declLit h.env h.wf f v.levelParams v.type v.value = (r.1.1, r.1.2.1) := by rw [declLit, hr]
    rw [heq]
    have hp := r.2.2.2.1
    rw [of_decide_eq_true hd] at hp
    exact h.thmT hb r.2.1 hp r.2.2.2.2
  · cases hd

/-- The value of an opaque constant is no part of the environment, so it is not among the data. -/
def opaqueB (h : EnvAt F P E B) (f : Nat) (lps : List Name) (ty e : Lean.Expr) (t : Metalean.Expr ζ lps.length 0) : Bool :=
  match declAt h.env h.wf f lps ty e with
  | some ⟨(t', _, _), _⟩ => eqE t' t
  | none => false

theorem EnvAt.opaque (h : EnvAt F P E B) (f : Nat) {v : OpaqueVal} (t : Metalean.Expr ζ v.levelParams.length 0)
    (hb : (freshB P v.name v.levelParams && !v.isUnsafe && decide (v.all = List.cons v.name List.nil) &&
      opaqueB h f v.levelParams v.type v.value t) = true) :
    EnvAt F (.opaqueInfo v :: P) (E.snoc (.opaque t)) (setC B v.name .opaque v.levelParams.length) := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hb
  obtain ⟨⟨⟨hf, hu⟩, ha⟩, hd⟩ := hb
  obtain ⟨hf, hn⟩ := fresh_of_B hf
  obtain ⟨e, ht, he, hty, hvt⟩ : ∃ e, TrM E B v.levelParams .nil List.nil v.type t ∧ TrM E B v.levelParams .nil List.nil v.value e ∧
      (∃ l, E[.nil] ⊢ t : .sort l) ∧ E[.nil] ⊢ e : t := by
    unfold opaqueB at hd
    split at hd
    · rename_i t' e l hr _
      cases eqE_sound hd
      exact ⟨e, hr.1, hr.2.1, ⟨l, hr.2.2.1⟩, hr.2.2.2⟩
    · cases hd
  obtain ⟨E', hP', hE', hR, hL⟩ := h.good
  exact ⟨.opaque h.env hf hn hu ha ht he hvt, .snoc h.wf (.opaque hvt hty), _,
    .opaque hP' (LazyArgs.findDecl_setVal_none F hf) hn hu ha (trM_envRepl hR ht) (trM_envRepl hR he) (defeq_envRepl hR hvt),
    .snoc hE' (LazyArgs.entryWF_envRepl' hR (.opaque hvt hty)), envRepl_snoc hR _, envRepl_snoc hL _⟩

/-! ## One inductive type -/

/-- The data of the environment after a block. -/
theorem stepBlockW_data {k : Nat} {g : GEnv P} {name : Name} {ι : IndSig} {I : Inductive g.ζ ι} {lps : List Name}
    {Is : Fin ι.nsorts → InductiveVal} {Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal} {Rs : Fin ι.nsorts → RecursorVal}
    {orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat} {B' : Binds (g.ζ.snoc (.inductive ι))}
    {hB' : BindsExt g.B B' ((IndBlock.decls Is Cs Rs).map (·.name))} {g' : GEnv (IndBlock.decls Is Cs Rs ++ P)}
    (h : stepBlockW k g name I lps Is Cs Rs orders B' hB' = .ok g') :
    ∃ h₁ h₂, g' = ⟨_, g.E.snoc (.inductive I), B', h₁, h₂⟩ := by
  unfold stepBlockW at h
  simp only at h
  repeat' split at h
  all_goals cases h
  exact ⟨_, _, rfl⟩

/-- The declarations of the block `d` over `P`, newest first. -/
def blockOn (d : BlockData) (P : List ConstantInfo) : List ConstantInfo :=
  .recInfo d.rv :: (d.cvs.map .ctorInfo ++ .inductInfo d.iv :: P)

/-- The step for the block `I`. -/
def blockB (h : EnvAt F P E B) (k : Nat) (d : BlockData) (I : Inductive ζ (sigOf d)) : Bool :=
  (stepBlockW k (⟨ζ, E, B, h.env, h.wf⟩ : GEnv P) d.iv.name I d.iv.levelParams (IsOf d) (CsOf d) (RsOf d) (ordersAt d) (bindsOf B d)
    (bindsExt_of B d)).toBool

/-- **An inductive type with one sort**, translated to `I`. The check does not compare `I` with a computed block: it checks that `I` is the form of
the declarations. -/
theorem EnvAt.block (h : EnvAt F P E B) (k : Nat) {d : BlockData} (I : Inductive ζ (sigOf d)) (hb : blockB h k d I = true) :
    EnvAt F (blockOn d P) (E.snoc (.inductive I)) (bindsOf B d) := by
  obtain ⟨g', hg⟩ := holds_of_ok hb
  obtain ⟨h₁, h₂, rfl⟩ := stepBlockW_data hg
  have hG := good_stepBlockW h.good hg
  have heq : IndBlock.decls (IsOf d) (CsOf d) (RsOf d) ++ P = blockOn d P := by rw [decls_eq]; simp [blockOn]
  exact ⟨heq ▸ h₁, h₂, hG.cast heq⟩

/-- The step for `Nat`. -/
def natB (h : EnvAt F P E B) (k : Nat) (d : BlockData) : Bool :=
  if hl : d.cvs.length = 2 then (stepNat k (⟨ζ, E, B, h.env, h.wf⟩ : GEnv P) d hl).toBool else false

/-- The type `Nat`, with Metalean's own block. -/
theorem EnvAt.nat (h : EnvAt F P E B) (k : Nat) {d : BlockData} (hb : natB h k d = true) :
    EnvAt F (blockOn d P) (E.snoc (.inductive natBlockM)) (natBinds B d) := by
  unfold natB at hb
  split at hb
  · rename_i hl
    obtain ⟨g', hg⟩ := holds_of_ok hb
    obtain ⟨h₁, h₂, rfl⟩ := stepBlockW_data hg
    have hG := good_stepBlockW h.good hg
    have heq : IndBlock.decls (ι := natSig) (fun _ => d.iv) (fun _ c => ctorAt d c.val) (fun _ => d.rv) ++ P = blockOn d P := by
      rw [natDecls_eq d hl]; simp [blockOn]
    exact ⟨heq ▸ h₁, h₂, hG.cast heq⟩
  · cases hb

/-! ### `Eq` at Metalean's block

The rule for a proof of an equation needs `Eq` with the block `Eq.block`. Lean's kernel does not decide that a generated signature is `Eq.sig`, as
for `Nat` (`ProgModel/EnvBuild.lean`), and it does not evaluate Metalean's comparison of blocks (`eqHead?`), which recurses by a well-founded
relation. So `Eq` is added at `Eq.sig`, and `eqHeadG` is the test that the kernel evaluates. -/

/-- **`ι = Eq.sig`**, decided by the fields. -/
def eqSig? (ι : IndSig) : Option (PLift (ι = Metalean.Eq.sig)) :=
  match ι with
  | ⟨1, 2, 1, ni, nc, cs⟩ =>
    if hi : ni 0 = 1 then
      if hc : nc 0 = 1 then
        match ctor00? (cs 0 (Fin.cast hc.symm 0)) with
        | some ⟨h0⟩ => some ⟨by
            have e1 : ni = fun _ => 1 := funext fun s => by
              obtain rfl : s = 0 := Subsingleton.elim _ _
              exact hi
            have e2 : nc = fun _ => 1 := funext fun s => by
              obtain rfl : s = 0 := Subsingleton.elim _ _
              exact hc
            subst e1 e2
            refine congrArg (IndSig.mk 1 2 1 (fun _ => 1) (fun _ => 1)) (funext fun s => funext fun c => ?_)
            obtain rfl : s = 0 := Subsingleton.elim _ _
            obtain rfl : c = 0 := Subsingleton.elim _ _
            exact h0⟩
        | none => none
      else none
    else none
  | _ => none

/-- The head of `Eq`, if its block is Metalean's. -/
def eqHeadG (E : Env ζ) (B : Binds ζ) :
    Option {η : Metalean.Head ζ (.inductive Metalean.Eq.sig) // B ``Eq = some (.ind η 0) ∧ (E.get η).block = Metalean.Eq.block} :=
  match h : B ``Eq with
  | some (.ind (ι := ι) η s) =>
    match eqSig? ι with
    | some ⟨hι⟩ => by
      subst hι
      exact
        if hs : s = 0 then
          if hb : indEqB (E.get η).block Metalean.Eq.block = true then some ⟨η, by rw [hs], indEqB_sound hb⟩ else none
        else none
    | none => none
  | _ => none

/-- The name table after `Eq`'s block. -/
def eqBinds (B : Binds ζ) (d : BlockData) : Binds (ζ.snoc (.inductive Metalean.Eq.sig)) := fun n =>
  if n = d.iv.name then some (.ind .here 0)
  else if n = d.rv.name then some (.recr .here 0 (List.cons (List.cons List.nil List.nil) List.nil))
  else if n = (ctorAt d 0).name then some (.ctor .here 0 0 List.nil)
  else B.wk n

theorem eqDecls_eq (d : BlockData) (hl : d.cvs.length = 1) :
    IndBlock.decls (ι := Metalean.Eq.sig) (fun _ => d.iv) (fun _ c => ctorAt d c.val) (fun _ => d.rv) =
      .recInfo d.rv :: (d.cvs.map .ctorInfo ++ List.cons (.inductInfo d.iv) List.nil) := by
  match d, hl with
  | ⟨iv, .cons c0 .nil, rv⟩, _ => rfl

theorem eqBindsExt (B : Binds ζ) (d : BlockData) (hl : d.cvs.length = 1) :
    BindsExt B (eqBinds B d) ((IndBlock.decls (ι := Metalean.Eq.sig) (fun _ => d.iv) (fun _ c => ctorAt d c.val) (fun _ => d.rv)).map (·.name)) := by
  intro n hn
  match d, hl with
  | ⟨iv, .cons c0 .nil, rv⟩, _ =>
    rw [eqDecls_eq _ rfl] at hn
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨h1, h2, h3⟩ := hn
    have e1 : n ≠ rv.name := h1
    have e2 : n ≠ c0.name := h2
    have e3 : n ≠ iv.name := h3
    simp [eqBinds, ctorAt, e1, e2, e3]

/-- The step for `Eq`, with Metalean's own block. -/
def eqStepB (h : EnvAt F P E B) (k : Nat) (d : BlockData) : Bool :=
  if hl : d.cvs.length = 1 then
    (stepBlockW k (⟨ζ, E, B, h.env, h.wf⟩ : GEnv P) d.iv.name Metalean.Eq.block d.iv.levelParams (fun _ => d.iv) (fun _ c => ctorAt d c.val)
      (fun _ => d.rv) (fun _ _ => List.nil) (eqBinds B d) (eqBindsExt B d hl)).toBool
  else false

theorem EnvAt.eq (h : EnvAt F P E B) (k : Nat) {d : BlockData} (hb : eqStepB h k d = true) :
    EnvAt F (blockOn d P) (E.snoc (.inductive Metalean.Eq.block)) (eqBinds B d) := by
  unfold eqStepB at hb
  split at hb
  · rename_i hl
    obtain ⟨g', hg⟩ := holds_of_ok hb
    obtain ⟨h₁, h₂, rfl⟩ := stepBlockW_data hg
    have hG := good_stepBlockW h.good hg
    have heq : IndBlock.decls (ι := Metalean.Eq.sig) (fun _ => d.iv) (fun _ c => ctorAt d c.val) (fun _ => d.rv) ++ P = blockOn d P := by
      rw [eqDecls_eq d hl]; simp [blockOn]
    exact ⟨heq ▸ h₁, h₂, hG.cast heq⟩
  · cases hb

/-! ## The compiled bodies of recursive functions -/

/-- **The bodies that the compiler reads for the declarations `Q`**, in the views `view` and `view'` (`slotsCheckC`). -/
def SlotsAt (E : Env ζ) (B : Binds ζ) (view view' : EnvView) (cfg : ErasureConfig) (Q : List ConstantInfo) : Prop :=
  PreConds E B view cfg Q ∧ PreConds E B view' cfg Q ∧ SlotsOK E B view view' cfg Q

variable {view view' : EnvView} {cfg : ErasureConfig}

theorem SlotsAt.nil : SlotsAt E B view view' cfg List.nil :=
  ⟨fun P₁ _ _ _ h => (by cases P₁ <;> cases h), fun P₁ _ _ _ h => (by cases P₁ <;> cases h), fun _ h => nomatch h⟩

/-- A closed type and a closed term of this type, by the checker `SlowG.recG f`, or at `f ≥ wOff` by the driver's check at `f - wOff`. -/
def bodyAt (h : ProgEnv P ζ E B) (hE : EnvWF E) (f : Nat) (lps : List Name) (ty e : Lean.Expr) : Option (DeclIn E B lps .nil List.nil ty e) :=
  if f < SlowW.wOff then
    match trR (B := B) (lps := lps) (SlowG.recG f) hE f .nil ctxWF_nil List.nil ty,
        trR (B := B) (lps := lps) (SlowG.recG f) hE f .nil ctxWF_nil List.nil e with
    | some ⟨t, ht⟩, some ⟨v, hv⟩ =>
      match (SlowG.recG f).checkIsType hE ctxWF_nil t with
      | .ok ⟨l, h⟩ =>
        match (SlowG.recG f).checkAgainst hE ctxWF_nil v t ⟨l, h⟩ with
        | .ok ⟨hvt⟩ => some ⟨(t, v, l), ht, hv, h, hvt⟩
        | .error _ => none
      | .error _ => none
    | _, _ => none
  else declAt h hE (f - SlowW.wOff) lps ty e

/-- The body of `ci` is typed in both programs, and equal by definition. Two bodies that are the same term are typed once. -/
def slotB (h : ProgEnv P ζ E B) (hE : EnvWF E) (f : Nat) (view view' : EnvView) (cfg : ErasureConfig) (ci : ConstantInfo) (Q : List ConstantInfo) : Bool :=
  match preDef? view cfg ci, preDef? view' cfg ci with
  | none, none => true
  | some a, some b =>
    if exprEqL a b then slotConstsB ci Q a && (bodyAt h hE f ci.levelParams ci.type a).isSome
    else slotConstsB ci Q a && slotConstsB ci Q b && (convAt h hE (if f < SlowW.wOff then f else f - SlowW.wOff) ci.levelParams ci.type a b).isSome
  | none, some _ => false
  | some _, none => false

theorem SlotsAt.cons {h : ProgEnv P ζ E B} {hE : EnvWF E} {f : Nat} {ci : ConstantInfo} {Q : List ConstantInfo} (hQ : SlotsAt E B view view' cfg Q)
    (hb : slotB h hE f view view' cfg ci Q = true) : SlotsAt E B view view' cfg (ci :: Q) := by
  obtain ⟨hQ, hQ', hS⟩ := hQ
  unfold slotB at hb
  split at hb
  · rename_i hp hp'
    exact ⟨preConds_cons hQ fun pre h => (by rw [hp] at h; cases h), preConds_cons hQ' fun pre h => (by rw [hp'] at h; cases h),
      List.forall_mem_cons.mpr ⟨.inl ⟨hp, hp'⟩, hS⟩⟩
  · rename_i a b hp hp'
    split at hb
    · rename_i hab
      cases exprEqL_sound hab
      rw [Bool.and_eq_true, Option.isSome_iff_exists] at hb
      obtain ⟨ha, ⟨⟨t, v, _⟩, ht, hv, _, hvt⟩, -⟩ := hb
      exact ⟨preConds_cons hQ fun pre h => (by rw [hp] at h; cases h; exact preCond_of_slot ha ht hv hvt),
        preConds_cons hQ' fun pre h => (by rw [hp'] at h; cases h; exact preCond_of_slot ha ht hv hvt),
        List.forall_mem_cons.mpr ⟨.inr ⟨a, a, hp, hp', t, v, v, ht, hv, hv, hvt⟩, hS⟩⟩
    · rw [Bool.and_eq_true, Bool.and_eq_true, Option.isSome_iff_exists] at hb
      obtain ⟨⟨ha, hb⟩, ⟨⟨t, v, v', _⟩, ht, hv, hv', _, hq⟩, -⟩ := hb
      exact ⟨preConds_cons hQ fun pre h => (by rw [hp] at h; cases h; exact preCond_of_slot ha ht hv hq.left),
        preConds_cons hQ' fun pre h => (by rw [hp'] at h; cases h; exact preCond_of_slot hb ht hv' hq.right),
        List.forall_mem_cons.mpr ⟨.inr ⟨a, b, hp, hp', t, v, v', ht, hv, hv', hq⟩, hS⟩⟩
  · cases hb
  · cases hb

/-- `slotB` for the newest `n` declarations of `Q`. -/
def slotsB (h : ProgEnv P ζ E B) (hE : EnvWF E) (f : Nat) (view view' : EnvView) (cfg : ErasureConfig) : Nat → List ConstantInfo → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | n + 1, ci :: Q => slotB h hE f view view' cfg ci Q && slotsB h hE f view view' cfg n Q

theorem SlotsAt.run {h : ProgEnv P ζ E B} {hE : EnvWF E} {f n : Nat} {Q : List ConstantInfo} (hQ : SlotsAt E B view view' cfg (Q.drop n))
    (hb : slotsB h hE f view view' cfg n Q = true) : SlotsAt E B view view' cfg Q := by
  induction n generalizing Q with
  | zero => exact hQ
  | succ n ih =>
    cases Q with
    | nil => exact hQ
    | cons ci Q =>
      rw [slotsB, Bool.and_eq_true] at hb
      exact (ih hQ hb.2).cons hb.1

/-! ## The checks on the last environment -/

/-- **The check of the table of the operations, by the operation**, at one parameter. The entries whose equations `OpsSplit.lean` proves one at a time are
given by their check; it is true where the program does not declare the operation. -/
theorem opsTab_of_parts {k : Nat} {hE : EnvWF E}
    (hsubShift : Middle.Word.subShiftC.run (k :: List.nil) E hE B = true) (hsubMul : Middle.Word.subMulAddShiftC.run (k :: List.nil) E hE B = true)
    (hsha : Middle.Word.shaC.run (k :: List.nil) E hE B = true) (hlog : Middle.Word.log2C.run (k :: List.nil) E hE B = true)
    (hble : bleEqB k E hE B = true) (hadd : addEqB k E hE B = true) (hbeq : beqEqB k E hE B = true) (hsub : subEqB k E hE B = true)
    (hmul : mulEqB k E hE B = true) (hshl : shlEqB k E hE B = true) (hpow : powEqB k E hE B = true) (hdiv : DivGo.divEqB k E hE B = true)
    (hshr : shrEqB k E hE B = true) (hmod : ModGo.modEqB k E hE B = true) (hgcd : GcdFix.gcdEqB k E hE B = true)
    (hland : (Middle.Word.bitC AsmNat.opLand and rfl fun _ _ => rfl).run (k :: List.nil) E hE B = true)
    (hlor : (Middle.Word.bitC AsmNat.opLor or rfl fun _ _ => rfl).run (k :: List.nil) E hE B = true)
    (hxor : (Middle.Word.bitC AsmNat.opXor bne rfl fun _ _ => rfl).run (k :: List.nil) E hE B = true) (hdec : decOpB k k E hE B = true) :
    Middle.Word.opsTabB Middle.Word.opTable (k :: List.nil) E hE B = true := by
  have hk : k ∈ k :: List.nil := List.mem_cons_self
  refine Bool.and_eq_true_iff.2 ⟨List.all_eq_true.2 ?_, List.any_eq_true.2 ⟨k, hk, hdec⟩⟩
  simp only [Middle.Word.opTable, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨hsubShift, hsubMul, hsha, hlog, hxor, hlor, hland, Middle.Word.run_of_chk hk hgcd, Middle.Word.run_of_chk hk hmod,
    Middle.Word.run_of_chk hk hshr, Middle.Word.run_of_chk hk hdiv, Middle.Word.run_of_chk hk hpow, Middle.Word.run_of_chk hk hshl,
    Middle.Word.run_of_chk hk hmul, Middle.Word.run_of_chk hk hsub, Middle.Word.run_of_chk hk hbeq, Middle.Word.run_of_chk hk hadd,
    Middle.Word.run_of_chk hk hble⟩

/-- **The checks of `prepD` that do not read the main terms**, at the environment `E` with the name table `B`. `k` and `k'` are the parameters of
the checks of the operations. -/
structure PrepParts (u : FrontSrc) (new : Name → Option Lean.Expr) (e' : Lean.Expr) {ζ : Sigs} (E : Env ζ) (B : Binds ζ) (k k' : Nat) : Prop where
  env : EnvAt (valOf new) u.P E B
  slots : SlotsAt E B u.view (prepView u.view new) u.cfg u.P
  /-- The checks that type no term. -/
  data : (viewNamesB u.view u.names && Iface2.boolIndB u.P Middle.Typed.lenvS &&
    keptB (evalEnvOf u.view u.cfg u.P) (evalEnvOf (prepView u.view new) u.cfg (prepSrc u new e').P) &&
    machineSigmaB u.view u.cfg u.P && natBindsB B && boolBindsB B && boolNPB E B && singleBlocksC u.P) = true
  /-- The operations by the table `opTable`, as in `prepD` (`machAny`). -/
  ops : Middle.Word.opsTabB Middle.Word.opTable (k :: List.nil) E env.wf B = true
  fo : foChecksB k E env.wf B = true
  types : Iface2.opTypesB k' E env.wf B = true

/-- The two main terms are translated and equal by definition. -/
def termsB (h : ProgEnv P ζ E B) (hE : EnvWF E) (f : Nat) (e e' : Lean.Expr) : Bool := (termsAt h hE f List.nil e e').isSome

/-- The program `u` with the environment `E` and the translated main term `t`. -/
abbrev progAt (u : FrontSrc) (E : Env ζ) (B : Binds ζ) (t : Metalean.Expr ζ 0 0) : FrontProg := ⟨u.P, ζ, E, B, u.view, u.cfg, List.nil, u.e, t⟩

variable {u : FrontSrc} {new : Name → Option Lean.Expr} {e' : Lean.Expr} {k k' : Nat}

/-- **What `prepD` gives, from the parts**, for the program `progAt u E B t`. -/
theorem prepared_of_parts (H : PrepParts u new e' E B k k') (r : TermsIn E B List.nil .nil List.nil u.e e') :
    ∃ r₀ : Prepared u new e', r₀.1.1 = progAt u E B r.1.1 := by
  obtain ⟨hE, ⟨hpre, hpre', hS⟩, hd, hops, hfo, hty⟩ := H
  obtain ⟨⟨t, t'⟩, ht, ht', hq⟩ := r
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨⟨⟨⟨⟨⟨hv, hb⟩, hK⟩, hσ⟩, hN⟩, hB⟩, hNP⟩, hs⟩ := hd
  have hF : FrontHyp (progAt u E B t) :=
    ⟨hE.env, hE.wf, viewAgrees_of_B hv, preDefsB_of_single hE.env hs hpre, ht, hq.imp fun _ h => h.left⟩
  refine ⟨⟨⟨progAt u E B t, rfl, rfl, rfl, rfl, rfl, hF⟩, ⟨⟨hE.good, t', hq.choose, ht', hq.choose_spec⟩,
    preDefsB_of_single hE.env hs hpre', hS⟩, Middle.Word.machineSrc_of_tab (ks := k :: List.nil) _ ?_, ⟨k', hty⟩, hb, hK⟩, rfl⟩
  simp only [Middle.Word.k1EnvT, hσ, hN, hB, hNP, hops, Bool.and_self, Bool.true_and]
  exact List.any_eq_true.2 ⟨k, List.mem_cons_self, hfo⟩

/-- **`prep_pure_all` from the parts.** -/
theorem prep_pure_parts (hcfg : u.cfg = Middle.FrontProg.Inst.cfgK) (H : PrepParts u new e' E B k k') {f : Nat}
    (ht : termsB H.env.env H.env.wf f u.e e' = true) :
    ∃ p p' : FrontProg, (p.P = u.P ∧ p.view = u.view ∧ p.cfg = u.cfg ∧ p.lps = List.nil ∧ p.e = u.e ∧ FrontHyp p) ∧
      (p'.P = (prepSrc u new e').P ∧ p'.view = (prepSrc u new e').view ∧ p'.cfg = u.cfg ∧ p'.e = e' ∧ FrontHyp p') ∧
        SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ (∀ n, LeanMN.Eval p n → EqNum p n) ∧
          ∀ m, LeanMN.Eval p' m → (EqNum p m ∧ ∀ n, EqNum p n → n = m) ∧ PureVal (prepSrc u new e') m := by
  obtain ⟨r, -⟩ := Option.isSome_iff_exists.1 ht
  obtain ⟨r₀, -⟩ := prepared_of_parts H r
  obtain ⟨p', hp'⟩ := prep_pure_at hcfg r₀
  exact ⟨r₀.1.1, p', r₀.1.2, hp'⟩

/-- **`prep_value_all` from the parts.** -/
theorem prep_value_parts (hcfg : u.cfg = Middle.FrontProg.Inst.cfgK) (H : PrepParts u new e' E B k k') {f : Nat}
    (ht : termsB H.env.env H.env.wf f u.e e' = true) :
    ∃ p p' : FrontProg, (p.P = u.P ∧ p.view = u.view ∧ p.cfg = u.cfg ∧ p.lps = List.nil ∧ p.e = u.e ∧ FrontHyp p) ∧
      (p'.P = (prepSrc u new e').P ∧ p'.view = (prepSrc u new e').view ∧ p'.cfg = u.cfg ∧ p'.e = e' ∧ FrontHyp p') ∧
        SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ (∀ n, LeanMN.Eval p n → EqNum p n) ∧
          ∀ m, LeanMN.Eval p' m → (EqNum p m ∧ ∀ n, EqNum p n → n = m) ∧
            ∀ (r : Route) (ds : Array (Decl .impure)) (txt : String), r.frontText (prepSrc u new e') = .ok (ds, txt) →
              ∃ q : Middle.RouteRR.RcM.VBuilt, txt = q.C.module.print ∧ r.Correct ds q m := by
  obtain ⟨p, p', hp, hp', hS, hE, H⟩ := prep_pure_parts hcfg H ht
  exact ⟨p, p', hp, hp', hS, hE, fun m hm => ⟨(H m hm).1, (H m hm).2.text⟩⟩

/-- `replAt` with the test `eqHeadG` in place of `eqHead?`. -/
def replG (p : FrontProg) (hwf : EnvWF p.E) (e₀ pf : Lean.Expr) (f : Nat) :
    Option {t₀ : Metalean.Expr p.ζ p.lps.length 0 // TrM p.E p.B p.lps .nil List.nil e₀ t₀ ∧ ReplOK p t₀} :=
  match eqHeadG p.E p.B, natHead? p.B with
  | some ⟨ηE, hE, hb⟩, some ⟨ηN, hN⟩ =>
    match trR (B := p.B) (SlowG.recG f) hwf f .nil ctxWF_nil List.nil e₀, trR (B := p.B) (SlowG.recG f) hwf f .nil ctxWF_nil List.nil pf with
    | some ⟨t₀, ht₀⟩, some ⟨pr, _⟩ =>
      match (SlowG.recG f).checkAgainst hwf ctxWF_nil (natTyM ηN) (.sort (.succ .zero)) ⟨_, .sortDF⟩ with
      | .ok ⟨hs⟩ =>
        match (SlowG.recG f).checkAgainst hwf ctxWF_nil t₀ (natTyM ηN) ⟨_, hs⟩, (SlowG.recG f).checkAgainst hwf ctxWF_nil p.t (natTyM ηN) ⟨_, hs⟩ with
        | .ok ⟨h₀⟩, .ok ⟨h₁⟩ =>
          match (SlowG.recG f).checkAgainst hwf ctxWF_nil pr (eqNatM ηE ηN t₀ p.t) ⟨_, Metalean.Quot.eqApp_congr hb hs h₀ h₁⟩ with
          | .ok ⟨hpr⟩ => some ⟨t₀, ht₀, ηE, ηN, pr, hE, hb, hN.1, hs, h₀, h₁, hpr⟩
          | .error _ => none
        | _, _ => none
      | .error _ => none
    | _, _ => none
  | _, _ => none

/-- The main terms, and the proof `pf` that the user's main term `e₀` is equal to that of `u`. -/
def replPartB (h : ProgEnv u.P ζ E B) (hE : EnvWF E) (f : Nat) (e' e₀ pf : Lean.Expr) : Bool :=
  match termsAt h hE f List.nil u.e e' with
  | some r => (replG (progAt u E B r.1.1) hE e₀ pf f).isSome
  | none => false

/-- **`repl_pure_all` from the parts.** -/
theorem repl_pure_parts (hcfg : u.cfg = Middle.FrontProg.Inst.cfgK) (H : PrepParts u new e' E B k k') {f : Nat} {e₀ pf : Lean.Expr}
    (ht : replPartB H.env.env H.env.wf f e' e₀ pf = true) :
    ∃ p p' : FrontProg, (p.P = u.P ∧ p.view = u.view ∧ p.cfg = u.cfg ∧ p.lps = List.nil ∧ p.e = u.e ∧ FrontHyp p) ∧
      (p'.P = (prepSrc u new e').P ∧ p'.view = (prepSrc u new e').view ∧ p'.cfg = u.cfg ∧ p'.e = e' ∧ FrontHyp p') ∧
        SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ ∃ t₀, TrM p.E p.B p.lps .nil List.nil e₀ t₀ ∧ ReplOK p t₀ ∧
          ∀ m, LeanMN.Eval p' m →
            (EqProvable p t₀ m ∧ (∀ n, IsNum p t₀ n → LitsProvable p n m) ∧ EqNum p m ∧ ∀ n, EqNum p n → n = m) ∧
            PureVal (prepSrc u new e') m := by
  unfold replPartB at ht
  split at ht
  · rename_i r _
    obtain ⟨r₀, hr₀⟩ := prepared_of_parts H r
    obtain ⟨⟨t₀, ht₀, hR⟩, -⟩ := Option.isSome_iff_exists.1 ht
    obtain ⟨p', hp', hS, -, Hv⟩ := prep_pure_at hcfg r₀
    have hp := r₀.1.2
    rw [hr₀] at hp hS Hv
    exact ⟨_, p', hp, hp', hS, t₀, ht₀, hR, fun m hm =>
      have hm := Hv m hm
      ⟨⟨hR.provable H.env.wf hm.1.1, fun _ hn => hR.unique H.env.wf hn hm.1.1, hm.1⟩, hm.2⟩⟩
  · cases ht

/-- **`repl_value_all` from the parts.** -/
theorem repl_value_parts (hcfg : u.cfg = Middle.FrontProg.Inst.cfgK) (H : PrepParts u new e' E B k k') {f : Nat} {e₀ pf : Lean.Expr}
    (ht : replPartB H.env.env H.env.wf f e' e₀ pf = true) :
    ∃ p p' : FrontProg, (p.P = u.P ∧ p.view = u.view ∧ p.cfg = u.cfg ∧ p.lps = List.nil ∧ p.e = u.e ∧ FrontHyp p) ∧
      (p'.P = (prepSrc u new e').P ∧ p'.view = (prepSrc u new e').view ∧ p'.cfg = u.cfg ∧ p'.e = e' ∧ FrontHyp p') ∧
        SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ ∃ t₀, TrM p.E p.B p.lps .nil List.nil e₀ t₀ ∧ ReplOK p t₀ ∧
          ∀ m, LeanMN.Eval p' m →
            (EqProvable p t₀ m ∧ (∀ n, IsNum p t₀ n → LitsProvable p n m) ∧ EqNum p m ∧ ∀ n, EqNum p n → n = m) ∧
            ∀ (r : Route) (ds : Array (Decl .impure)) (txt : String), r.frontText (prepSrc u new e') = .ok (ds, txt) →
              ∃ q : Middle.RouteRR.RcM.VBuilt, txt = q.C.module.print ∧ r.Correct ds q m := by
  obtain ⟨p, p', hp, hp', hS, t₀, ht₀, hR, H⟩ := repl_pure_parts hcfg H ht
  exact ⟨p, p', hp, hp', hS, t₀, ht₀, hR, fun m hm => ⟨(H m hm).1, (H m hm).2.text⟩⟩

end Middle.Inline.Hyd.Prep
