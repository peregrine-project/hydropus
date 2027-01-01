import EraseProof.MachineEnv.Assembly
import EraseProof.MachineEnv.LitAbs

/-!
# The front's model with large literals typed as variables

`frontGen` (`Middle/FrontProg/Closed/FrontCheck.lean`) types the unary numeral of every literal, so its
fuel grows with the literals. `frontGenL` is the same fold with `checkLits` and `inferLits` (`LitAbs.lean`)
at the values of definitions, at compiled pre-definitions and at the main term, wherever these have a
literal above `litSmall`. Where that typing fails, and at terms without a large literal, each step is the
one of `frontGen`. The result has the type `FrontOK s`, which contains `FrontHyp`, so the theorems about a
generated program apply to both generators.

Theorem proofs and the types of declarations keep the unary numeral.

Counterpart: none (MetaRocq's `wf_ext Σ` is not checked per program).
-/

open Lean Erasure EraseProof Metalean
open EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.ProgModel.SlowF
open EraseProof.ProgModel.QEnv
open Middle.FrontProg.Closed

namespace EraseProof.MachineEnv.Lit

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {P : List ConstantInfo}

/-- A translated and typed definition: type and value. -/
abbrev TypedDef (E : Env ζ) (B : Binds ζ) (lps : List Name) (ty e : Lean.Expr) : Type :=
  {p : Metalean.Expr ζ lps.length 0 × Metalean.Expr ζ lps.length 0 //
    TrM E B lps .nil List.nil ty p.1 ∧ TrM E B lps .nil List.nil e p.2 ∧ E[.nil] ⊢ p.1 typ ∧ E[.nil] ⊢ p.2 : p.1}

/-- The value `e` at the type `ty`, with the large literals of `e` typed as variables; `none` also when
`e` has no large literal. -/
def litDef (henv : ProgEnv P ζ E B) (hE : EnvWF E) (k tk : Nat) (lps : List Name)
    (ty e : Lean.Expr) : Option (TypedDef E B lps ty e) :=
  match bigLits litSmall e List.nil with
  | [] => none
  | j :: ks =>
    match natHead? B, trAny E B hE k tk lps ty with
    | some ⟨_, hN⟩, some ⟨t, ht⟩ =>
      match checkTy (SlowW.recSel k) hE t with
      | .ok ⟨hty⟩ =>
        match checkLits hE henv.metaOrderOK hN k tk (j :: ks) .nil ctxWF_nil List.nil e t hty with
        | some ⟨v, hv, hvt⟩ => some ⟨(t, v), ht, hv, hty, hvt⟩
        | none => none
      | .error _ => none
    | _, _ => none

/-- `stepDecl` with the large literals of a definition's value typed as variables. -/
def stepDeclL (k tk : Nat) (g : GEnv P) (ci : ConstantInfo) : Except String (GEnv (ci :: P)) :=
  match ci with
  | .defnInfo v =>
    match litDef g.henv g.hwf k tk v.levelParams v.type v.value with
    | some ⟨_, ht, he, hty, hvt⟩ =>
      if hf : (findDecl P v.name).isNone = true then
      if hn : v.levelParams.Nodup then
      if hs : safeB v.safety = true then
      if ha : v.all = [v.name] then
        .ok ⟨_, _, _, .defn1 g.henv (Option.isNone_iff_eq_none.mp hf) hn (safe_of_B hs) ha ht he,
          .snoc g.hwf (.def hty hvt)⟩
      else .error s!"definition {v.name}: recursive (all)"
      else .error s!"definition {v.name}: not safe"
      else .error s!"definition {v.name}: level parameters"
      else .error s!"definition {v.name}: name not fresh"
    | none => stepDecl k tk g (.defnInfo v)
  | ci => stepDecl k tk g ci

/-- `buildEnv` with `stepDeclL` in place of `stepDecl`. -/
def buildEnvL (k tk : Nat) : (fuel : Nat) → (P : List ConstantInfo) → Except String (GEnv P)
  | _, [] => .ok ⟨_, _, _, .nil, .nil⟩
  | 0, _ :: _ => .error "fuel"
  | fuel + 1, .recInfo rv :: rest =>
    match hs : splitCtors rest with
    | ⟨(cvs, .inductInfo iv :: P'), hr⟩ =>
      match buildEnvL k tk fuel P' with
      | .ok g =>
        if hN : iv.name = ``Nat ∧ cvs.length = 2 then
          match stepNat k g ⟨iv, cvs, rv⟩ hN.2 with
          | .ok g' =>
            have heq : IndBlock.decls (ι := natSig) (fun _ => iv)
                (fun _ c => ctorAt ⟨iv, cvs, rv⟩ c.val) (fun _ => rv) ++ P' = .recInfo rv :: rest := by
              rw [natDecls_eq ⟨iv, cvs, rv⟩ hN.2, hr]; simp
            .ok ⟨g'.ζ, g'.E, g'.B, heq ▸ g'.henv, g'.hwf⟩
          | .error e => .error e
        else
        match stepBlock k g ⟨iv, cvs, rv⟩ with
        | .ok g' =>
          have heq : IndBlock.decls (IsOf ⟨iv, cvs, rv⟩) (CsOf ⟨iv, cvs, rv⟩) (RsOf ⟨iv, cvs, rv⟩) ++ P' =
              .recInfo rv :: rest := by rw [decls_eq, hr]; simp
          .ok ⟨g'.ζ, g'.E, g'.B, heq ▸ g'.henv, g'.hwf⟩
        | .error e => .error e
      | .error e => .error e
    | _ => .error s!"recursor {rv.name}: not a single-sort block"
  | fuel + 1, ci :: P' =>
    match buildEnvL k tk fuel P' with
    | .ok g => stepDeclL k tk g ci
    | .error e => .error e

/-- A typed pre-definition, through `litDef` or as in `preDefsCheck`. -/
def preTyped (henv : ProgEnv P ζ E B) (hE : EnvWF E) (k tk : Nat) (lps : List Name)
    (ty pre : Lean.Expr) :
    Option (PLift (∃ p T, TrM E B lps .nil List.nil pre p ∧ TrM E B lps .nil List.nil ty T ∧ E[.nil] ⊢ p : T)) :=
  match litDef henv hE k tk lps ty pre with
  | some ⟨_, ht, he, _, hvt⟩ => some ⟨_, _, he, ht, hvt⟩
  | none =>
    match trAny E B hE k tk lps pre, trAny E B hE k tk lps ty with
    | some ⟨p, hp⟩, some ⟨T, hT⟩ =>
      match checkTypedP (SlowW.recSel k) hE ctxWF_nil p T with
      | .ok ⟨h⟩ => some ⟨p, T, hp, hT, h⟩
      | .error _ => none
    | _, _ => none

/-- `preDefsCheck` with `preTyped`. -/
def preDefsCheckL (henv : ProgEnv P ζ E B) (hE : EnvWF E) (k tk : Nat) (view : EnvView)
    (cfg : ErasureConfig) :
    (Q : List ConstantInfo) → Except String (PLift (∀ P₁ ci P₀ pre, Q = P₁ ++ ci :: P₀ →
      preDef? view cfg ci = some pre → PreCond E B ci P₀ pre))
  | [] => .ok ⟨fun P₁ _ _ _ h => by cases P₁ <;> cases h⟩
  | ci :: Q =>
    match preDefsCheckL henv hE k tk view cfg Q with
    | .error e => .error e
    | .ok ⟨hQ⟩ =>
      have step (here : ∀ pre, preDef? view cfg ci = some pre → PreCond E B ci Q pre) :
          ∀ P₁ ci' P₀ pre, ci :: Q = P₁ ++ ci' :: P₀ →
            preDef? view cfg ci' = some pre → PreCond E B ci' P₀ pre := by
        intro P₁ ci' P₀ pre heq hpre
        cases P₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact here pre hpre
        | cons x P₁ =>
          simp only [List.cons_append, List.cons.injEq] at heq
          exact hQ P₁ ci' P₀ pre heq.2 hpre
      match hp : preDef? view cfg ci with
      | none => .ok ⟨step fun pre h => by rw [hp] at h; cases h⟩
      | some pre =>
        if hc : constsInB (fun c => c == ci.name || (findDecl Q c).isSome) pre = true then
        if ha : constAtB ci.name (ci.levelParams.map .param) pre = true then
          match preTyped henv hE k tk ci.levelParams ci.type pre with
          | some ⟨hty⟩ => .ok ⟨step fun pre' h => by
              rw [hp] at h; cases h
              exact ⟨constsIn_of_B (fun c h => by simpa using h) hc, constAt_of_B ha, hty⟩⟩
          | none => .error s!"pre-definition of {ci.name}: not translated or not typed"
        else .error s!"pre-definition of {ci.name}: levels"
        else .error s!"pre-definition of {ci.name}: constants"

/-- The main term with a typing: through `inferLits` when it has a large literal, else as in
`frontGen`. -/
def mainTyped (henv : ProgEnv P ζ E B) (hE : EnvWF E) (k tk : Nat) (e : Lean.Expr) :
    Option {t : Metalean.Expr ζ 0 0 // TrM E B List.nil .nil List.nil e t ∧ ∃ T, E[.nil] ⊢ t : T} :=
  let lit : Option {t : Metalean.Expr ζ 0 0 // TrM E B List.nil .nil List.nil e t ∧ ∃ T, E[.nil] ⊢ t : T} :=
    match bigLits litSmall e List.nil with
    | [] => none
    | j :: ks =>
      match natHead? B with
      | some ⟨_, hN⟩ =>
        inferLits (lps := []) hE henv.metaOrderOK hN k tk (j :: ks) .nil ctxWF_nil List.nil e
      | none => none
  match lit with
  | some r => some r
  | none =>
    match trAny E B hE k tk List.nil e with
    | none => none
    | some ⟨t, ht⟩ =>
      match inferClosed (SlowW.recSel (k + 5 * litBound e)) hE t with
      | .error _ => none
      | .ok ⟨hty⟩ => some ⟨t, ht, hty⟩

/-- **The front's model, generated and checked, with large literals typed as variables.** -/
def frontGenL (k tk : Nat) (s : FrontSrc) : Except String (FrontOK s) :=
  match buildEnvL k tk s.P.length s.P with
  | .error e => .error e
  | .ok g =>
    if hv : viewNamesB s.view s.names = true then
    if hs : singleBlocksC s.P = true then
      match preDefsCheckL g.henv g.hwf k tk s.view s.cfg s.P with
      | .error e => .error e
      | .ok ⟨hpre⟩ =>
        match mainTyped g.henv g.hwf k tk s.e with
        | none => .error "main term: not translated or not typed"
        | some ⟨t, ht, hty⟩ =>
          .ok ⟨⟨s.P, g.ζ, g.E, g.B, s.view, s.cfg, [], s.e, t⟩, rfl, rfl, rfl, rfl, rfl,
            ⟨g.henv, g.hwf, viewAgrees_of_B hv,
              PreDefsOK.toB ⟨singleBlocks_of_C hs, fun P₁ ci P₀ pre h hp => hpre P₁ ci P₀ pre h hp⟩ g.henv, ht, hty⟩⟩
    else .error "a block of several functions"
    else .error "view: names"

/-- `frontGenL` and a check on its result (`k1EnvRun` for `frontGen`). -/
def k1EnvRunL (f : ∀ {s : FrontSrc}, FrontOK s → Bool) (k tk : Nat) (s : FrontSrc) : Bool :=
  match frontGenL k tk s with
  | .ok r => f r
  | .error _ => false

end EraseProof.MachineEnv.Lit
