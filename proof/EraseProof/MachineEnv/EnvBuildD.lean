import EraseProof.MachineEnv.EnvBuildLit
import EraseProof.MachineEnv.SlowD
import EraseProof.MachineEnv.EnvQuot

/-!
# The front's model for ordinary programs

`frontGen` rejects a definition of every benchmark program. `frontGenD fs` is the same fold over the declarations, with three
rules changed, for all terms:

* **Literals.** The literals of a declaration above `litSmall` are variables of type `Nat` while the type and the value are
  translated and typed together (`declLits`), and are instantiated afterwards (`trM_instLit`). `frontGenL` does this for the
  value of a definition only; here it is done for each kind of declaration and also in types. A declaration whose typing needs
  the value of a literal (`decide (17 < 20) = true` by `rfl`) is typed with unary numerals, if the fuel is at least the literal:
  the typing of a unary numeral is as deep as the number. There is no other bound (`EnvBuild.litMax` is not used).
* **Conversion.** The checker is `SlowD.recD` (lazy unfolding).
* **Fuel.** `fs` is a list of fuels; each declaration is tried at each of them in turn (`firstOk`). The result has the type
  `FrontOK s`, which contains `FrontHyp`, for every list `fs`, so the caller may raise the fuel until the check decides.

Counterpart: none (MetaRocq's `wf_ext Σ` is not checked per program).
-/

open Lean Erasure EraseProof Metalean
open EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.ProgModel.SlowF
open EraseProof.ProgModel.QEnv
open Middle.FrontProg.Closed EraseProof.MachineEnv.Lit

namespace EraseProof.MachineEnv.Lazy

/-- The checker at the fuel `f`: `f` levels of calls, and `30 * f` calls per top-level call (`SlowW.workOf`). -/
abbrev chkD {ζ : Sigs} {E : Env ζ} {ℓ : Nat} (f : Nat) : SlowF.Rec E ℓ := SlowD.recD (SlowW.workOf f) f

/-- The first success over a list of fuels, or the last error. -/
def firstOk {α : Type} (step : Nat → Except String α) : List Nat → Except String α
  | [] => .error "no fuel"
  | [f] => step f
  | f :: fs => match step f with
    | .ok a => .ok a
    | .error _ => firstOk step fs

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {P : List ConstantInfo}

/-! ## Typed translations with the literals as variables -/

section
variable {lps : List Name}

/-- A translation in a context, with a given checker (`trGen`, or `trTL` at projections). -/
def trR (R : SlowF.Rec E lps.length) (hE : EnvWF E) (tk : Nat) {n : Nat} (Γ : Ctx ζ lps.length 0 n) (hΓ : E[Γ] ⊢ ok)
    (Δ : MLCtx ζ lps.length n) (e : Lean.Expr) : Option {t : Metalean.Expr ζ lps.length n // TrM E B lps Γ Δ e t} :=
  match h : trGen E B lps (largeOf E B) Δ e with
  | some t => some ⟨t, trGen_sound E B lps (largeOf E B) (largeOf_ok E B) h⟩
  | none => trTL E B lps R hE tk Γ hΓ Δ e

/-- The condition on the name table under which `TrM` is stable under instantiation (`ProgEnv.metaOrderOK`). -/
abbrev OrdOK (B : Binds ζ) : Prop :=
  ∀ c {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (k : Fin (ι.nctors s)) (o : List Nat),
    B c = some (.ctor η s k o) → MetaOrderOK o (ι.ctors s k).nfields (ι.ctors s k).nrecFields

/-- A translated type with its sort. -/
abbrev TyIn (E : Env ζ) (B : Binds ζ) (lps : List Name) {n : Nat} (Γ : Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n)
    (ty : Lean.Expr) : Type :=
  {r : Metalean.Expr ζ lps.length n × Metalean.Level lps.length // TrM E B lps Γ Δ ty r.1 ∧ E[Γ] ⊢ r.1 : .sort r.2}

/-- A translated type with its sort, and a translated term of this type. -/
abbrev DeclIn (E : Env ζ) (B : Binds ζ) (lps : List Name) {n : Nat} (Γ : Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n)
    (ty e : Lean.Expr) : Type :=
  {r : Metalean.Expr ζ lps.length n × Metalean.Expr ζ lps.length n × Metalean.Level lps.length //
    TrM E B lps Γ Δ ty r.1 ∧ TrM E B lps Γ Δ e r.2.1 ∧ E[Γ] ⊢ r.1 : .sort r.2.2 ∧ E[Γ] ⊢ r.2.1 : r.1}

/-- **A type, with the literals `ks` as variables.** -/
def tyLits (hE : EnvWF E) (hord : OrdOK B) {ηN : Metalean.Head ζ (.inductive natSig)} (hN : Lit.NatHead B ηN) (f : Nat) :
    (ks : List Nat) → {n : Nat} → (Γ : Ctx ζ lps.length 0 n) → E[Γ] ⊢ ok → (Δ : MLCtx ζ lps.length n) →
      (ty : Lean.Expr) → Option (TyIn E B lps Γ Δ ty)
  | [], _, Γ, hΓ, Δ, ty =>
    match trR (B := B) (chkD f) hE f Γ hΓ Δ ty with
    | some ⟨t, ht⟩ =>
      match (chkD f).checkIsType hE hΓ t with
      | .ok ⟨l, h⟩ => some ⟨(t, l), ht, h⟩
      | .error _ => none
    | none => none
  | j :: ks, _, Γ, hΓ, Δ, ty =>
    match tyLits hE hord hN f ks (Γ.snoc (natTyM ηN)) (.snoc hΓ (natTyM_typ ηN Γ)) (Δ.pushLam none) (absLit j ty 0) with
    | some ⟨(t, l), ht, htl⟩ =>
      some ⟨(t.inst (natLitM ηN j), l), by
        have h := trM_instLit hord hN hΓ ht (SlowW.natLitM_typedL ηN j) htl
        rwa [absLit_inst] at h, (Defeq.inst_congr htl (SlowW.natLitM_typedL ηN j)).left⟩
    | none => none

/-- **A type and a term of this type, with the literals `ks` as variables in both.** -/
def declLits (hE : EnvWF E) (hord : OrdOK B) {ηN : Metalean.Head ζ (.inductive natSig)} (hN : Lit.NatHead B ηN) (f : Nat) :
    (ks : List Nat) → {n : Nat} → (Γ : Ctx ζ lps.length 0 n) → E[Γ] ⊢ ok → (Δ : MLCtx ζ lps.length n) →
      (ty e : Lean.Expr) → Option (DeclIn E B lps Γ Δ ty e)
  | [], _, Γ, hΓ, Δ, ty, e =>
    match trR (B := B) (chkD f) hE f Γ hΓ Δ ty, trR (B := B) (chkD f) hE f Γ hΓ Δ e with
    | some ⟨t, ht⟩, some ⟨v, hv⟩ =>
      match (chkD f).checkIsType hE hΓ t with
      | .ok ⟨l, h⟩ =>
        match (chkD f).checkAgainst hE hΓ v t ⟨l, h⟩ with
        | .ok ⟨hvt⟩ => some ⟨(t, v, l), ht, hv, h, hvt⟩
        | .error _ => none
      | .error _ => none
    | _, _ => none
  | j :: ks, _, Γ, hΓ, Δ, ty, e =>
    match declLits hE hord hN f ks (Γ.snoc (natTyM ηN)) (.snoc hΓ (natTyM_typ ηN Γ)) (Δ.pushLam none) (absLit j ty 0)
        (absLit j e 0) with
    | some ⟨(t, v, l), ht, hv, htl, hvt⟩ =>
      some ⟨(t.inst (natLitM ηN j), v.inst (natLitM ηN j), l), by
        have h := trM_instLit hord hN hΓ ht (SlowW.natLitM_typedL ηN j) htl
        rwa [absLit_inst] at h, by
        have h := trM_instLit hord hN hΓ hv (SlowW.natLitM_typedL ηN j) hvt
        rwa [absLit_inst] at h, (Defeq.inst_congr htl (SlowW.natLitM_typedL ηN j)).left,
        (Defeq.inst_congr hvt (SlowW.natLitM_typedL ηN j)).left⟩
    | none => none

/-- **A term with some type, with the literals `ks` as variables.** -/
def termLits (hE : EnvWF E) (hord : OrdOK B) {ηN : Metalean.Head ζ (.inductive natSig)} (hN : Lit.NatHead B ηN) (f : Nat) :
    (ks : List Nat) → {n : Nat} → (Γ : Ctx ζ lps.length 0 n) → E[Γ] ⊢ ok → (Δ : MLCtx ζ lps.length n) →
      (e : Lean.Expr) → Option {t : Metalean.Expr ζ lps.length n // TrM E B lps Γ Δ e t ∧ ∃ T, E[Γ] ⊢ t : T}
  | [], _, Γ, hΓ, Δ, e =>
    match trR (B := B) (chkD f) hE f Γ hΓ Δ e with
    | some ⟨t, ht⟩ =>
      match (chkD f).infer hE hΓ t with
      | .ok ⟨T, h⟩ => some ⟨t, ht, T, h⟩
      | .error _ => none
    | none => none
  | j :: ks, _, Γ, hΓ, Δ, e =>
    match termLits hE hord hN f ks (Γ.snoc (natTyM ηN)) (.snoc hΓ (natTyM_typ ηN Γ)) (Δ.pushLam none) (absLit j e 0) with
    | some ⟨b, hb, hbT⟩ =>
      some ⟨b.inst (natLitM ηN j), by
        obtain ⟨T, hbT⟩ := hbT
        have h := trM_instLit hord hN hΓ hb (SlowW.natLitM_typedL ηN j) hbT
        rwa [absLit_inst] at h, by
        obtain ⟨T, hbT⟩ := hbT
        exact ⟨_, (Defeq.inst_congr hbT (SlowW.natLitM_typedL ηN j)).left⟩⟩
    | none => none

end

/-! ## The choice between variables and unary numerals -/

/-- `lit` is tried on the literals `ks`; then `lit []`, the unary numerals. They are needed where a definition that is unfolded
has the same literal as the declaration. A unary numeral is built on demand and read in a loop (`SlowD.litRead`), so the work
is linear in the literal (about 0.1 ms for each unit in the interpreter); it is done for literals up to `100 * f` at the
fuel `f`. -/
def orUnary {α : Type} (f : Nat) (ks : List Nat) (lit : List Nat → Option α) : Option α :=
  match ks with
  | [] => lit []
  | k :: ks => match lit (k :: ks) with
    | some a => some a
    | none => if (k :: ks).all (· ≤ 100 * f) then lit [] else none

/-- A closed type. Before `Nat` is declared there is no literal. -/
def tyAt (henv : ProgEnv P ζ E B) (hE : EnvWF E) (f : Nat) (lps : List Name) (ty : Lean.Expr) :
    Option (TyIn E B lps .nil List.nil ty) :=
  match natHead? B with
  | some ⟨_, hN⟩ => orUnary f (bigLits litSmall ty List.nil) fun ks =>
      tyLits hE henv.metaOrderOK hN f ks .nil ctxWF_nil List.nil ty
  | none =>
    match trR (B := B) (lps := lps) (chkD f) hE f .nil ctxWF_nil List.nil ty with
    | some ⟨t, ht⟩ =>
      match (chkD f).checkIsType hE ctxWF_nil t with
      | .ok ⟨l, h⟩ => some ⟨(t, l), ht, h⟩
      | .error _ => none
    | none => none

/-- A closed type and a closed term of this type. -/
def declAt (henv : ProgEnv P ζ E B) (hE : EnvWF E) (f : Nat) (lps : List Name) (ty e : Lean.Expr) :
    Option (DeclIn E B lps .nil List.nil ty e) :=
  match natHead? B with
  | some ⟨_, hN⟩ => orUnary f (bigLits litSmall e (bigLits litSmall ty List.nil)) fun ks =>
      declLits hE henv.metaOrderOK hN f ks .nil ctxWF_nil List.nil ty e
  | none =>
    match trR (B := B) (lps := lps) (chkD f) hE f .nil ctxWF_nil List.nil ty,
        trR (B := B) (lps := lps) (chkD f) hE f .nil ctxWF_nil List.nil e with
    | some ⟨t, ht⟩, some ⟨v, hv⟩ =>
      match (chkD f).checkIsType hE ctxWF_nil t with
      | .ok ⟨l, h⟩ =>
        match (chkD f).checkAgainst hE ctxWF_nil v t ⟨l, h⟩ with
        | .ok ⟨hvt⟩ => some ⟨(t, v, l), ht, hv, h, hvt⟩
        | .error _ => none
      | .error _ => none
    | _, _ => none

/-- A closed term with some type. -/
def termAt (henv : ProgEnv P ζ E B) (hE : EnvWF E) (f : Nat) (e : Lean.Expr) :
    Option {t : Metalean.Expr ζ 0 0 // TrM E B List.nil .nil List.nil e t ∧ ∃ T, E[.nil] ⊢ t : T} :=
  match natHead? B with
  | some ⟨_, hN⟩ => orUnary f (bigLits litSmall e List.nil) fun ks =>
      termLits (lps := List.nil) hE henv.metaOrderOK hN f ks .nil ctxWF_nil List.nil e
  | none =>
    match trR (B := B) (lps := List.nil) (chkD f) hE f .nil ctxWF_nil List.nil e with
    | some ⟨t, ht⟩ =>
      match (chkD f).infer hE ctxWF_nil t with
      | .ok ⟨T, h⟩ => some ⟨t, ht, T, h⟩
      | .error _ => none
    | none => none

/-! ## The steps -/

/-- An axiom, definition, theorem or opaque at the fuel `f` (`EnvBuild.stepDecl` with `tyAt` and `declAt`). -/
def stepDeclD (g : GEnv P) (ci : ConstantInfo) (f : Nat) : Except String (GEnv (ci :: P)) :=
  match ci with
  | .axiomInfo v =>
    if hf : (findDecl P v.name).isNone = true then
    if hn : v.levelParams.Nodup then
    if hu : v.isUnsafe = false then
      match tyAt g.henv g.hwf f v.levelParams v.type with
      | some ⟨_, ht, hty⟩ =>
        .ok ⟨_, _, _, .«axiom» g.henv (Option.isNone_iff_eq_none.mp hf) hn hu ht, .snoc g.hwf (.«axiom» ⟨_, hty⟩)⟩
      | none => .error s!"axiom {v.name}: type not translated or not typed"
    else .error s!"axiom {v.name}: unsafe"
    else .error s!"axiom {v.name}: level parameters"
    else .error s!"axiom {v.name}: name not fresh"
  | .defnInfo v =>
    if hf : (findDecl P v.name).isNone = true then
    if hn : v.levelParams.Nodup then
    if hs : safeB v.safety = true then
    if ha : v.all = [v.name] then
      match declAt g.henv g.hwf f v.levelParams v.type v.value with
      | some ⟨_, ht, he, hty, hvt⟩ =>
        .ok ⟨_, _, _, .defn g.henv (Option.isNone_iff_eq_none.mp hf) hn (safe_of_B hs) ha ht he,
          .snoc g.hwf (.def ⟨_, hty⟩ hvt)⟩
      | none => .error s!"definition {v.name}: not translated or not typed"
    else .error s!"definition {v.name}: recursive (all)"
    else .error s!"definition {v.name}: not safe"
    else .error s!"definition {v.name}: level parameters"
    else .error s!"definition {v.name}: name not fresh"
  | .thmInfo v =>
    if hf : (findDecl P v.name).isNone = true then
    if hn : v.levelParams.Nodup then
    if ha : v.all = [v.name] then
    if hc : constsInB (fun c => c != v.name) v.value = true then
      match declAt g.henv g.hwf f v.levelParams v.type v.value with
      | some ⟨(_, _, l), ht, _, hty, hvt⟩ =>
        if hl : l = .zero then
          have hp := (hl ▸ hty : _)
          .ok ⟨_, _, _, .thm g.henv (Option.isNone_iff_eq_none.mp hf) hn ha
              (constsIn_of_B (fun c h => by simpa using h) hc) ht hp,
            .snoc g.hwf (.«opaque» hvt ⟨_, hty⟩)⟩
        else .error s!"theorem {v.name}: statement not a proposition"
      | none => .error s!"theorem {v.name}: not translated or not typed"
    else .error s!"theorem {v.name}: proof names the theorem"
    else .error s!"theorem {v.name}: all"
    else .error s!"theorem {v.name}: level parameters"
    else .error s!"theorem {v.name}: name not fresh"
  | .opaqueInfo v =>
    if hf : (findDecl P v.name).isNone = true then
    if hn : v.levelParams.Nodup then
    if hu : v.isUnsafe = false then
    if ha : v.all = [v.name] then
      match declAt g.henv g.hwf f v.levelParams v.type v.value with
      | some ⟨_, ht, he, hty, hvt⟩ =>
        .ok ⟨_, _, _, .«opaque» g.henv (Option.isNone_iff_eq_none.mp hf) hn hu ha ht he hvt,
          .snoc g.hwf (.«opaque» hvt ⟨_, hty⟩)⟩
      | none => .error s!"opaque {v.name}: not translated or not typed"
    else .error s!"opaque {v.name}: all"
    else .error s!"opaque {v.name}: unsafe"
    else .error s!"opaque {v.name}: level parameters"
    else .error s!"opaque {v.name}: name not fresh"
  | .quotInfo v => .error s!"quotient {v.name}: not covered"
  | .inductInfo v => .error s!"inductive {v.name}: outside a block"
  | .ctorInfo v => .error s!"constructor {v.name}: outside a block"
  | .recInfo v => .error s!"recursor {v.name}: outside a block"

/-- **The fold over a program** (`EnvBuild.buildEnv` with `stepDeclD`), each step at the fuels `fs`. The blocks are checked by
`stepBlock` with the work-bounded checker. -/
def buildEnvD (fs : List Nat) : (fuel : Nat) → (P : List ConstantInfo) → Except String (GEnv P)
  | _, [] => .ok ⟨_, _, _, .nil, .nil⟩
  | 0, _ :: _ => .error "fuel"
  | fuel + 1, .recInfo rv :: rest =>
    match hs : splitCtors rest with
    | ⟨(cvs, .inductInfo iv :: P'), hr⟩ =>
      match buildEnvD fs fuel P' with
      | .ok g =>
        if hN : iv.name = ``Nat ∧ cvs.length = 2 then
          match firstOk (fun f => stepNat (SlowW.wOff + f) g ⟨iv, cvs, rv⟩ hN.2) fs with
          | .ok g' =>
            have heq : IndBlock.decls (ι := natSig) (fun _ => iv)
                (fun _ c => ctorAt ⟨iv, cvs, rv⟩ c.val) (fun _ => rv) ++ P' = .recInfo rv :: rest := by
              rw [natDecls_eq ⟨iv, cvs, rv⟩ hN.2, hr]; simp
            .ok ⟨g'.ζ, g'.E, g'.B, heq ▸ g'.henv, g'.hwf⟩
          | .error e => .error e
        else
        match firstOk (fun f => stepBlock (SlowW.wOff + f) g ⟨iv, cvs, rv⟩) fs with
        | .ok g' =>
          have heq : IndBlock.decls (IsOf ⟨iv, cvs, rv⟩) (CsOf ⟨iv, cvs, rv⟩) (RsOf ⟨iv, cvs, rv⟩) ++ P' =
              .recInfo rv :: rest := by rw [decls_eq, hr]; simp
          .ok ⟨g'.ζ, g'.E, g'.B, heq ▸ g'.henv, g'.hwf⟩
        | .error e => .error e
      | .error e => .error e
    | _ => .error s!"recursor {rv.name}: not a single-sort block"
  | fuel + 1, .quotInfo qi :: .quotInfo ql :: .quotInfo qm :: .quotInfo qt :: P' =>
    match buildEnvD fs fuel P' with
    | .ok g => firstOk (fun f => stepQuot (SlowW.wOff + f) g qi ql qm qt) fs
    | .error e => .error e
  | fuel + 1, ci :: P' =>
    match buildEnvD fs fuel P' with
    | .ok g => firstOk (stepDeclD g ci) fs
    | .error e => .error e

/-- `preDefsCheck` with `declAt`, each pre-definition at the fuels `fs`. -/
def preDefsCheckD (henv : ProgEnv P ζ E B) (hE : EnvWF E) (fs : List Nat) (view : EnvView) (cfg : ErasureConfig) :
    (Q : List ConstantInfo) → Except String (PLift (∀ P₁ ci P₀ pre, Q = P₁ ++ ci :: P₀ →
      preDef? view cfg ci = some pre → PreCond E B ci P₀ pre))
  | [] => .ok ⟨fun P₁ _ _ _ h => by cases P₁ <;> cases h⟩
  | ci :: Q =>
    match preDefsCheckD henv hE fs view cfg Q with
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
          match firstOk (fun f => orErr "not translated or not typed" (declAt henv hE f ci.levelParams ci.type pre)) fs with
          | .ok ⟨_, ht, hv, _, hvt⟩ => .ok ⟨step fun pre' h => by
              rw [hp] at h; cases h
              exact ⟨constsIn_of_B (fun c h => by simpa using h) hc, constAt_of_B ha, _, _, hv, ht, hvt⟩⟩
          | .error e => .error s!"pre-definition of {ci.name}: {e}"
        else .error s!"pre-definition of {ci.name}: levels"
        else .error s!"pre-definition of {ci.name}: constants"

/-- **The front's model, generated and checked**, for every list of fuels. -/
def frontGenD (fs : List Nat) (s : FrontSrc) : Except String (FrontOK s) :=
  match buildEnvD fs s.P.length s.P with
  | .error e => .error e
  | .ok g =>
    if hv : viewNamesB s.view s.names = true then
      match preDefsCheckD g.henv g.hwf fs s.view s.cfg s.P with
      | .error e => .error e
      | .ok ⟨hpre⟩ =>
        match firstOk (fun f => orErr "main term: not translated or not typed" (termAt g.henv g.hwf f s.e)) fs with
        | .error e => .error e
        | .ok ⟨t, ht, hty⟩ =>
          .ok ⟨⟨s.P, g.ζ, g.E, g.B, s.view, s.cfg, [], s.e, t⟩, rfl, rfl, rfl, rfl, rfl,
            ⟨g.henv, g.hwf, viewAgrees_of_B hv, fun P₁ ci P₀ pre h hp => hpre P₁ ci P₀ pre h hp, ht, hty⟩⟩
    else .error "view: names"

end EraseProof.MachineEnv.Lazy
