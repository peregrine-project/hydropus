import LcnfProof.ProgModel.SlowW
import LcnfProof.ProgModel.SrcEvalConv
import Pipeline.Front

/-!
# `Pipeline.FrontHyp` by a checker

A front program is given by its computational part `FrontSrc`: the names of the declarations of
its Lean program, newest first, the view and configuration of `#erase`, and the main term (closed,
without level parameters). The program `P` is the view's declarations at these names
(`FrontSrc.P`). `frontGen k tk s` computes the Metalean model of `P` and checks every hypothesis
of `FrontHyp`:

* `henv`, `hwf`: `buildEnv` (`LcnfProof/ProgModel/EnvBuild.lean`);
* `hview`: every name's declaration in the view has that name (`viewNamesB`);
* `hpre`: every compiled pre-definition (`preDef?`) of a declaration of `P` mentions only the
  declaration and older ones, at the declaration's own level parameters, and translates to a term
  of the declaration's type (`preDefsCheck`, `SlowF`);
* `he`, `hty`: the main term's translation (`trAny`) and its type (`SlowF`, with the fuel raised
  by the largest literal of the term, `litBound`).

When `frontGen k tk s` succeeds, it returns an element of `FrontOK s`: a `FrontProg` with the
computational part `s` and without level parameters, together with a proof of its `FrontHyp`. The
classes of declarations the checker rejects are those of `EnvBuild.lean`
(quotients, mutual and nested blocks, unsafe or partial declarations, recursive `all`, theorems
whose proof `SlowF` does not type) and pre-definitions that `SlowF` does not type.
-/

open Lean Erasure EraseProof Metalean
open EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.ProgModel.SlowF
open EraseProof.ProgModel.QEnv

namespace Middle.FrontProg.Closed

/-- The computational part of a front program. -/
structure FrontSrc where
  names : List Name
  view : EnvView
  cfg : ErasureConfig
  e : Lean.Expr

/-- The program: the view's declarations at the names. -/
def FrontSrc.P (s : FrontSrc) : List ConstantInfo := s.names.filterMap s.view.find?

/-- Every declaration the view returns for a name has that name. -/
def viewNamesB (view : EnvView) (names : List Name) : Bool :=
  names.all fun n => match view.find? n with
    | some ci => ci.name == n
    | none => true

theorem viewAgrees_of_B {view : EnvView} {names : List Name} (h : viewNamesB view names = true) :
    ViewAgrees view (names.filterMap view.find?) := by
  intro ci hci
  obtain ⟨n, hn, hf⟩ := List.mem_filterMap.mp hci
  have := List.all_eq_true.mp h n hn
  rw [hf] at this
  simp only [beq_iff_eq] at this
  rw [this]
  exact hf

/-- The condition of `PreDefsOK` on one declaration. -/
def PreCond {ζ : Sigs} (E : Env ζ) (B : Binds ζ) (ci : ConstantInfo) (P₀ : List ConstantInfo)
    (pre : Lean.Expr) : Prop :=
  ConstsIn (fun c => c = ci.name ∨ (findDecl P₀ c).isSome) pre ∧
    ConstAt ci.name (ci.levelParams.map .param) pre ∧
    ∃ p T : Metalean.Expr ζ ci.levelParams.length 0,
      TrM E B ci.levelParams .nil [] pre p ∧ TrM E B ci.levelParams .nil [] ci.type T ∧
      E[.nil] ⊢ p : T

/-- The pre-definitions of `PreDefsOK` over the suffixes of a list. -/
def preDefsCheckR (k tk : Nat) {ζ : Sigs} (E : Env ζ) (B : Binds ζ) (hE : EnvWF E)
    (view : EnvView) (cfg : ErasureConfig) :
    (Q : List ConstantInfo) → Except String (PLift (∀ P₁ ci P₀ pre, Q = P₁ ++ ci :: P₀ →
      preDef? view cfg ci = some pre → PreCond E B ci P₀ pre))
  | [] => .ok ⟨fun P₁ _ _ _ h => by cases P₁ <;> cases h⟩
  | ci :: Q =>
    match preDefsCheckR k tk E B hE view cfg Q with
    | .error e => .error e
    | .ok ⟨hQ⟩ =>
      have tail : ∀ P₁ ci' P₀ pre, ci :: Q = P₁ ++ ci' :: P₀ → P₁ ≠ [] →
          preDef? view cfg ci' = some pre → PreCond E B ci' P₀ pre := by
        intro P₁ ci' P₀ pre heq hne hpre
        cases P₁ with
        | nil => exact absurd rfl hne
        | cons x P₁ =>
          simp only [List.cons_append, List.cons.injEq] at heq
          exact hQ P₁ ci' P₀ pre heq.2 hpre
      match hp : preDef? view cfg ci with
      | none => .ok ⟨fun P₁ ci' P₀ pre heq hpre => by
          cases P₁ with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            rw [hp] at hpre; cases hpre
          | cons x P₁ => exact tail (x :: P₁) ci' P₀ pre heq (by simp) hpre⟩
      | some pre =>
        if hc : constsInB (fun c => c == ci.name || (findDecl Q c).isSome) pre = true then
        if ha : constAtB ci.name (ci.levelParams.map .param) pre = true then
          match trAny E B hE k tk ci.levelParams pre, trAny E B hE k tk ci.levelParams ci.type with
          | some ⟨p, hp'⟩, some ⟨T, hT⟩ =>
            match checkTypedP (EraseProof.ProgModel.SlowW.recSel k) hE ctxWF_nil p T with
            | .ok ⟨hty⟩ =>
              have here : PreCond E B ci Q pre :=
                ⟨constsIn_of_B (fun c h => by simpa using h) hc, constAt_of_B ha, p, T, hp', hT, hty⟩
              .ok ⟨fun P₁ ci' P₀ pre' heq hpre => by
                cases P₁ with
                | nil =>
                  simp only [List.nil_append, List.cons.injEq] at heq
                  obtain ⟨rfl, rfl⟩ := heq
                  rw [hp] at hpre; cases hpre
                  exact here
                | cons x P₁ => exact tail (x :: P₁) ci' P₀ pre' heq (by simp) hpre⟩
            | .error _ => .error s!"pre-definition of {ci.name}: not typed"
          | _, _ => .error s!"pre-definition of {ci.name}: not translated"
        else .error s!"pre-definition of {ci.name}: levels"
        else .error s!"pre-definition of {ci.name}: constants"

/-- `PreDefsOK` over a list: every definition is alone in its block, and the pre-definitions are well formed. -/
def preDefsCheck (k tk : Nat) {ζ : Sigs} (E : Env ζ) (B : Binds ζ) (hE : EnvWF E)
    (view : EnvView) (cfg : ErasureConfig) (Q : List ConstantInfo) :
    Except String (PLift (SingleBlocks Q ∧ ∀ P₁ ci P₀ pre, Q = P₁ ++ ci :: P₀ →
      preDef? view cfg ci = some pre → PreCond E B ci P₀ pre)) :=
  if hs : singleBlocksC Q = true then
    match preDefsCheckR k tk E B hE view cfg Q with
    | .error e => .error e
    | .ok ⟨h⟩ => .ok ⟨singleBlocks_of_C hs, h⟩
  else .error "a block of several functions"

/-- The largest `Nat` literal of a term: its unary translation `natLitM` is that deep, and the
fuel of `SlowF`'s typing of the main term is raised by five times it (the typing of `natLitM k`
spends several units of fuel per constructor). -/
def litBound : Lean.Expr → Nat
  | .lit (.natVal n) => n
  | .app f a => max (litBound f) (litBound a)
  | .lam _ t b _ | .forallE _ t b _ => max (litBound t) (litBound b)
  | .letE _ t v b _ => max (litBound t) (max (litBound v) (litBound b))
  | .mdata _ e | .proj _ _ e => litBound e
  | _ => 0

/-- A `FrontProg` with the computational part `s` and its `FrontHyp`. -/
def FrontOK (s : FrontSrc) : Type :=
  {p : Pipeline.FrontProg // p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
    Pipeline.FrontHyp p}

/-- **The front's model, generated and checked.** -/
def frontGen (k tk : Nat) (s : FrontSrc) : Except String (FrontOK s) :=
  match buildEnv k tk s.P.length s.P with
  | .error e => .error e
  | .ok g =>
    if hv : viewNamesB s.view s.names = true then
      match preDefsCheck k tk g.E g.B g.hwf s.view s.cfg s.P with
      | .error e => .error e
      | .ok ⟨hpre⟩ =>
        match trAny g.E g.B g.hwf k tk [] s.e with
        | none => .error "main term: not translated"
        | some ⟨t, ht⟩ =>
          match inferClosed (EraseProof.ProgModel.SlowW.recSel (k + 5 * litBound s.e)) g.hwf t with
          | .error _ => .error "main term: not typed"
          | .ok ⟨hty⟩ =>
            .ok ⟨⟨s.P, g.ζ, g.E, g.B, s.view, s.cfg, [], s.e, t⟩, rfl, rfl, rfl, rfl, rfl,
              ⟨g.henv, g.hwf, viewAgrees_of_B hv,
                PreDefsOK.toB ⟨hpre.1, fun P₁ ci P₀ pre h hp => hpre.2 P₁ ci P₀ pre h hp⟩ g.henv, ht, hty⟩⟩
    else .error "view: names"

/-- The generator `frontGen` accepts only programs in which every function is alone in its block. -/
theorem frontGen_single {k tk : Nat} {s : FrontSrc} {r : FrontOK s} (h : frontGen k tk s = .ok r) : SingleBlocks s.P := by
  unfold frontGen at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · rename_i hpre _
        exact hpre.1
    · cases h

/-- What `frontGen` returns has `FrontHypS`. -/
theorem frontGen_hypS {k tk : Nat} {s : FrontSrc} {r : FrontOK s} (h : frontGen k tk s = .ok r) : Pipeline.FrontHypS r.1 :=
  r.2.2.2.2.2.2.toS (by rw [r.2.1]; exact frontGen_single h)

/-- The Boolean check of `FrontHyp`. -/
def frontHypCheck (k tk : Nat) (s : FrontSrc) : Bool := (frontGen k tk s).toBool

/-- The check gives `FrontHyp` for a program with the data of `s`. -/
theorem frontHyp_of_check {k tk : Nat} {s : FrontSrc} (h : frontHypCheck k tk s = true) :
    ∃ p : Pipeline.FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧
      p.e = s.e ∧ Pipeline.FrontHyp p := by
  obtain ⟨⟨p, hp⟩, -⟩ := holds_of_ok h
  exact ⟨p, hp⟩

end Middle.FrontProg.Closed
