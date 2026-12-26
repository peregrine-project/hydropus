import Middle.Typed.OpFrag
import Middle.Typed.InferC
import EraseProof.MachineEnv.NECheck
import Middle.SrcVal.ConstEq

/-!
# The checker of the fragment with operations

`inferO fb σ E B ηs n Θ e`: the simple type of `e` in the fragment `OTyped`; `inferO_sound`. The rules for the
closed heads read the Metalean environment `E` and the bindings `B`, so the check runs on the environment that
the front's generator builds (`fragRunB` in `FullO.lean`).

Counterpart: none.
-/

open Lean Erasure EraseProof EraseProof.Partial EraseProof.Machine EraseProof.Nest EraseProof.MachineEnv
open Middle.ComposeK.Iface15 Pipeline Pipeline.Spec AsmNat
open EraseProof.Machine.Iface15 (natM)
open Metalean (Head)
open Middle.SrcVal.WitT (exprEqM exprEqM_sound)

namespace Middle.Typed

variable {ζ : Metalean.Sigs} {fb : Bool} {σ : EvalEnv} {E : Metalean.Env ζ} {B : Binds ζ}

/-- The blocks of `Nat` and `Bool` as the environment has them, with the equalities of their signatures. The
checks compute on these: the equalities use `funext`, and the kernel does not reduce a cast along them. -/
structure RHeads (ζ : Metalean.Sigs) where
  {ιN : Metalean.IndSig}
  N : Head ζ (.inductive ιN)
  hN : ιN = natSig
  {ιB : Metalean.IndSig}
  B : Head ζ (.inductive ιB)
  hB : ιB = Metalean.Bool.sig

/-- A block at an equal signature. -/
def castHead {ι ι' : Metalean.IndSig} (h : ι = ι') (η : Head ζ (.inductive ι)) : Head ζ (.inductive ι') :=
  h ▸ η

/-- The blocks at the signatures of `Nat` and `Bool`; used in the statements, not in the checks. -/
def RHeads.heads (R : RHeads ζ) : Heads ζ := ⟨castHead R.hN R.N, castHead R.hB R.B⟩

instance : Coe (RHeads ζ) (Heads ζ) := ⟨RHeads.heads⟩

variable {ηs : RHeads ζ}

/-- `trH` with the type `Nat` and the literals as arguments. -/
def trG (B : Binds ζ) (N : Metalean.Expr ζ 0 0) (L : Nat → Metalean.Expr ζ 0 0) :
    Lean.Expr → Option (Metalean.Expr ζ 0 0)
  | .const c us =>
    if c = ``Nat ∧ us = List.nil then some N else
      match B c with
      | some (.const (nl := nl) η) => (TrLevels (List.nil : List Name) us nl).map fun ls => .const η ls
      | _ => none
  | .lit (.natVal k) => some (L k)
  | .app f a =>
    if constHeadB B f then (trG B N L f).bind fun f' => (trG B N L a).map fun a' => .app f' a' else none
  | _ => none

theorem trG_eq (ηN : Head ζ (.inductive natSig)) :
    ∀ e, trG B (natG ηN rfl) (natLitM ηN) e = trH B ηN e := by
  intro e
  induction e with
  | const c us => simp only [trG, trH]; rw [natG_eq]; rfl
  | lit l => cases l <;> rfl
  | app f a ih1 ih2 => simp only [trG, trH, ih1, ih2]
  | _ => rfl

/-- `trH` at the raw blocks. -/
def RHeads.tr (R : RHeads ζ) (B : Binds ζ) : Lean.Expr → Option (Metalean.Expr ζ 0 0) :=
  trG B (natG R.N R.hN) (natLitM (castHead R.hN R.N))

/-- `npH` at the raw blocks. -/
def npR (E : Metalean.Env ζ) (B : Binds ζ) (R : RHeads ζ) : Lean.Expr → Bool
  | .app f a => npR E B R f && (exemptB a ||
      ((match R.tr B a with | some a' => npT E a' | none => false) && npR E B R a))
  | _ => true

theorem RHeads.tr_eq (R : RHeads ζ) (e : Lean.Expr) : R.tr B e = trH B R.heads.N e := by
  obtain ⟨N, rfl, _, _⟩ := R
  exact trG_eq N e

theorem npR_eq (R : RHeads ζ) : ∀ e, npR E B R e = npH E B R.heads.N e := by
  intro e
  induction e with
  | app f a ih1 ih2 => simp only [npR, npH, ih1, ih2, R.tr_eq]; rfl
  | _ => rfl

/-- The Metalean term is the type `A`. -/
def eqTyB (ηs : RHeads ζ) : STy → {n : Nat} → Metalean.Expr ζ 0 n → Bool
  | .nat, _, T => isIndB ηs.N T
  | .bool, _, T => isIndB ηs.B T
  | .arr A A', _, .forallE T T' => eqTyB ηs A T && eqTyB ηs A' T'
  | .arr _ _, _, _ => false

theorem eqTyB_sound : ∀ {A : STy} {n : Nat} {T : Metalean.Expr ζ 0 n}, eqTyB ηs A T = true → T = tyM ηs A
  | .nat, _, _, h => by
    obtain ⟨N, rfl, _, _⟩ := ηs
    exact nat_of_isIndB (ηN := N) h
  | .bool, _, _, h => by
    obtain ⟨_, _, B, rfl⟩ := ηs
    exact bool_of_isIndB (ηB := B) h
  | .arr A A', _, T, h => by
    cases T with
    | forallE T T' =>
      simp only [eqTyB, Bool.and_eq_true] at h
      rw [eqTyB_sound h.1, eqTyB_sound h.2]
      rfl
    | _ => simp [eqTyB] at h

/-- `HeadTy` as a test. -/
def headTyB (E : Metalean.Env ζ) (B : Binds ζ) (ηs : RHeads ζ) (h : Lean.Expr) (A : STy) : Bool :=
  match ηs.tr B h with
  | some t => match synT E t with
    | some T => eqTyB ηs A T && npR E B ηs h
    | none => false
  | none => false

theorem headTy_of_B {h : Lean.Expr} {A : STy} (hh : headTyB E B ηs h A = true) : HeadTy E B ηs h A := by
  unfold headTyB at hh
  split at hh
  · rename_i t ht
    split at hh
    · rename_i T hT
      rw [Bool.and_eq_true] at hh
      exact ⟨t, by rw [← ηs.tr_eq, ht], by rw [hT, eqTyB_sound hh.1], by rw [← npR_eq, hh.2]⟩
    · cases hh
  · cases hh

/-- **The check of a head that computes an operation**: the kind of the result. -/
def opHeadB (fb : Bool) (σ : EvalEnv) (E : Metalean.Env ζ) (B : Binds ζ) (ηs : RHeads ζ) (h : Lean.Expr) :
    Option OpRes :=
  match evH h with
  | some (.op c) => match opPR c with
    | some (_, r) =>
      if lbndB 0 h = true ∧ (r = .bool → fb = true) ∧ constHeadB B h = true ∧
          headTyB E B ηs h (.arr .nat (.arr .nat r.ty)) = true ∧ srcH σ h = some c then some r else none
    | none => none
  | _ => none

theorem opHead_of_B {h : Lean.Expr} {r : OpRes} (hh : opHeadB fb σ E B ηs h = some r) :
    ∃ t, OpHead fb σ E B ηs h t r := by
  unfold opHeadB at hh
  split at hh
  · rename_i c hc
    split at hh
    · rename_i t r' hp
      split at hh
      · rename_i hg
        cases hh
        exact ⟨t, lbnd_of_B hg.1, hg.2.1, hg.2.2.1, headTy_of_B hg.2.2.2.1, c, hg.2.2.2.2, hp, hc⟩
      · cases hh
    · cases hh
  · cases hh

/-- **The check of a numeral.** -/
def numHeadB (σ : EvalEnv) (E : Metalean.Env ζ) (B : Binds ζ) (ηs : RHeads ζ) (h : Lean.Expr) : Bool :=
  match evH h with
  | some (.num k) => lbndB 0 h && headTyB E B ηs h .nat && runsTo (evalMA σ noOrc 40 h) k
  | _ => false

theorem numHead_of_B {h : Lean.Expr} (hh : numHeadB σ E B ηs h = true) : ∃ k, NumHead σ E B ηs h k := by
  unfold numHeadB at hh
  split at hh
  · rename_i k hk
    simp only [Bool.and_eq_true] at hh
    exact ⟨k, lbnd_of_B hh.1.1, headTy_of_B hh.1.2, runsTo_some hh.2, hk⟩
  · cases hh

/-- An operation applied to its first argument. -/
def opAt (fb : Bool) (σ : EvalEnv) (E : Metalean.Env ζ) (B : Binds ζ) (ηs : RHeads ζ) :
    Lean.Expr → Option (OpRes × Lean.Expr)
  | .app h x => (opHeadB fb σ E B ηs h).map (·, x)
  | _ => none

/-! ### The comparisons -/

/-- The comparison that a closed instance computes in λ□. -/
def cmpOf (d : Lean.Expr) : Option Cmp :=
  match evH d with
  | some .lt => some .lt
  | some (.op c) => if c = ``Nat.ble then some .le else none
  | _ => none

theorem cmpOf_sound {d : Lean.Expr} {c : Cmp} (h : cmpOf d = some c) : evH d = some c.hv := by
  unfold cmpOf at h
  split at h
  · rename_i he; cases h; exact he
  · rename_i c' he
    split at h
    · rename_i hc; cases h; subst hc; exact he
    · cases h
  · cases h

/-- The test of `CmpHead`. -/
def cmpHeadB (σ : EvalEnv) (E : Metalean.Env ζ) (B : Binds ζ) (ηs : RHeads ζ) (q d : Lean.Expr) : Bool :=
  match cmpOf d with
  | some c => lbndB 0 q && lbndB 0 d && constHeadB B q && constHeadB B d &&
      (ηs.tr B q).isSome && npR E B ηs q &&
      (match ηs.tr B d with | some t => npT2 E t | none => false) && npR E B ηs d &&
      decide (evH q = some .box) && propOKB σ q c && decide (srcOp σ d = some c.nm) && decDeclB σ c.o
  | none => false

theorem cmpHead_of_B {q d : Lean.Expr} (h : cmpHeadB σ E B ηs q d = true) :
    ∃ c, CmpHead σ E B ηs q d c := by
  unfold cmpHeadB at h
  split at h
  · rename_i c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
    obtain ⟨tq, htq⟩ := Option.isSome_iff_exists.1 h5
    split at h7
    · rename_i td htd
      exact ⟨c, lbnd_of_B h1, lbnd_of_B h2, h3, h4, ⟨tq, by rw [← ηs.tr_eq, htq], by rw [← npR_eq, h6]⟩,
        ⟨td, by rw [← ηs.tr_eq, htd], by rw [← npR_eq, h8], h7⟩, h9, cmpOf_sound hc, h10, h11, h12⟩
    · cases h7
  · cases h

/-- The test of `DecideHead`. -/
def decideHeadB (σ : EvalEnv) (E : Metalean.Env ζ) (B : Binds ζ) (ηs : RHeads ζ) (us : List Level) : Bool :=
  constHeadB B (.const ``Decidable.decide us) && decHeadB σ us &&
    match ηs.tr B (.const ``Decidable.decide us) with
    | some t => match synT E t with
      | some (.forallE _ (.forallE _ Z)) => eqTyB ηs .bool Z
      | _ => false
    | none => false

theorem decideHead_of_B {us : List Level} (h : decideHeadB σ E B ηs us = true) :
    DecideHead σ E B ηs us := by
  simp only [decideHeadB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  split at h3
  · rename_i t ht
    split at h3
    · rename_i P Q Z hT
      refine ⟨h1, ⟨t, by rw [← ηs.tr_eq, ht], P, Q, ?_⟩, h2⟩
      rw [hT, eqTyB_sound h3]
    · cases h3
  · cases h3

/-- The test of `IteHead`. -/
def iteHeadB (σ : EvalEnv) (E : Metalean.Env ζ) (B : Binds ζ) (ηs : RHeads ζ) (us : List Level) : Bool :=
  constHeadB B (.const ``ite us) && iteOKB σ us && (σ.unfold? ``ite).isSome && σ.isAtom ``Nat &&
    σ.isAtom ``Bool && match ηs.tr B (.const ``ite us) with
    | some t => iteTyB E t
    | none => false

theorem iteHead_of_B {us : List Level} (h : iteHeadB σ E B ηs us = true) : IteHead σ E B ηs us := by
  simp only [iteHeadB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  split at h6
  · rename_i t ht
    obtain ⟨⟨ci, b⟩, hu⟩ := Option.isSome_iff_exists.1 h3
    exact ⟨h1, ⟨t, by rw [← ηs.tr_eq, ht], h6⟩, h2, ⟨ci, b, hu⟩, h4, h5⟩
  · cases h6

/-- An application of `decide` or `ite`. -/
inductive CmpTm where
  | dec (us : List Level) (p i : Lean.Expr)
  | ite (us : List Level) (T p i t e : Lean.Expr)

/-- The term of an application of `decide` or `ite`. -/
def CmpTm.tm : CmpTm → Lean.Expr
  | .dec us p i => .app (.app (.const ``Decidable.decide us) p) i
  | .ite us T p i t e => .app (.app (.app (.app (.app (.const ``_root_.ite us) T) p) i) t) e

/-- Reads an application of `decide` or `ite`. -/
def cmpTm : Lean.Expr → Option CmpTm
  | .app (.app (.const c us) p) i => if c = ``Decidable.decide then some (.dec us p i) else none
  | .app (.app (.app (.app (.app (.const c us) T) p) i) t) e =>
    if c = ``_root_.ite then some (.ite us T p i t e) else none
  | _ => none

theorem cmpTm_sound {x : Lean.Expr} {m : CmpTm} (h : cmpTm x = some m) : x = m.tm := by
  unfold cmpTm at h
  split at h
  · split at h
    · rename_i hc; cases h; subst hc; rfl
    · cases h
  · split at h
    · rename_i hc; cases h; subst hc; rfl
    · cases h
  · cases h

/-- The two numbers of a comparison, from the proposition and the instance. -/
def cmpArgs (σ : EvalEnv) (E : Metalean.Env ζ) (B : Binds ζ) (ηs : RHeads ζ) :
    Lean.Expr → Lean.Expr → Option (Lean.Expr × Lean.Expr)
  | .app (.app q a) b, .app (.app d a') b' =>
    if exprEqM a a' && exprEqM b b' && cmpHeadB σ E B ηs q d then some (a, b) else none
  | _, _ => none

theorem cmpArgs_sound {p i a b : Lean.Expr} (h : cmpArgs σ E B ηs p i = some (a, b)) :
    ∃ q d c, p = .app (.app q a) b ∧ i = .app (.app d a) b ∧ CmpHead σ E B ηs q d c := by
  unfold cmpArgs at h
  split at h
  · rename_i q a₀ b₀ d a' b'
    split at h
    · rename_i hh
      cases h
      simp only [Bool.and_eq_true] at hh
      obtain ⟨⟨h1, h2⟩, h3⟩ := hh
      obtain rfl := exprEqM_sound h1
      obtain rfl := exprEqM_sound h2
      obtain ⟨c, hc⟩ := cmpHead_of_B h3
      exact ⟨q, d, c, rfl, rfl, hc⟩
    · cases h
  · cases h

/-- **The checker of `OTyped`.** -/
def inferO (fb : Bool) (σ : EvalEnv) (E : Metalean.Env ζ) (B : Binds ζ) (ηs : RHeads ζ) :
    Nat → List STy → Lean.Expr → Option STy
  | 0, _, _ => none
  | n + 1, Θ, e =>
    match e with
    | .bvar i => Θ[i]?
    | .lam _ T b _ =>
      (rdTy T).bind fun A => (inferO fb σ E B ηs n (A :: Θ) b).map fun A' => .arr A A'
    | .lit (.natVal _) => some .nat
    | .const c us =>
      if c = ``Nat.zero then some .nat
      else if fb = true ∧ c = bName false then some .bool
      else if fb = true ∧ c = bName true then some .bool
      else if (kernelOp? c).isNone ∧ (ovS c).isNone then
        match σ.unfold? c with
        | some (ci, body) =>
          if ci.levelParams.isEmpty then
            inferO fb σ E B ηs n List.nil (Pure.instLevels ci.levelParams us body)
          else none
        | none => none
      else none
    | .app f a =>
      match cmpTm (.app f a) with
      | some (.dec us p i) =>
        match cmpArgs σ E B ηs p i with
        | some (x, y) =>
          if fb = true ∧ decideHeadB σ E B ηs us = true ∧ inferO fb σ E B ηs n Θ x = some .nat ∧
              inferO fb σ E B ηs n Θ y = some .nat then some .bool else none
        | none => none
      | some (.ite us T p i t e') =>
        match cmpArgs σ E B ηs p i with
        | some (x, y) =>
          (rdTy T).bind fun A =>
            if fb = true ∧ iteHeadB σ E B ηs us = true ∧ inferO fb σ E B ηs n Θ x = some .nat ∧
                inferO fb σ E B ηs n Θ y = some .nat ∧ inferO fb σ E B ηs n Θ t = some A ∧
                inferO fb σ E B ηs n Θ e' = some A then some A else none
        | none => none
      | none =>
      if numHeadB σ E B ηs (.app f a) then some .nat else
      match opAt fb σ E B ηs f with
      | some (r, x) =>
        if inferO fb σ E B ηs n Θ x = some .nat ∧ inferO fb σ E B ηs n Θ a = some .nat then some r.ty
        else none
      | none =>
        match f with
        | .const c _ =>
          if c = ``Nat.succ then
            if inferO fb σ E B ηs n Θ a = some .nat then some .nat else none
          else inferApp σ (.app f a) (inferO fb σ E B ηs n Θ f) (inferO fb σ E B ηs n Θ a)
        | .app (.app (.app (.const c _) (.lam _ T D _)) z) s =>
          if c = ``Nat.rec then
            (rdTy D).bind fun A =>
              if rdTy T = some .nat ∧ inferO fb σ E B ηs n Θ z = some A ∧
                  inferO fb σ E B ηs n Θ s = some (.arr .nat (.arr A A)) ∧
                  inferO fb σ E B ηs n Θ a = some .nat then some A
              else none
          else if fb = true ∧ c = ``Bool.rec then
            (rdTy D).bind fun A =>
              if boolRecOKB σ = true ∧ rdTy T = some .bool ∧ inferO fb σ E B ηs n Θ z = some A ∧
                  inferO fb σ E B ηs n Θ s = some A ∧ inferO fb σ E B ηs n Θ a = some .bool then some A
              else none
          else inferApp σ (.app f a) (inferO fb σ E B ηs n Θ f) (inferO fb σ E B ηs n Θ a)
        | _ => inferApp σ (.app f a) (inferO fb σ E B ηs n Θ f) (inferO fb σ E B ηs n Θ a)
    | _ => none

theorem inferApp_soundO {Θ : List STy} {f a : Lean.Expr} {F A : Option STy} {A' : STy}
    (hF : ∀ F', F = some F' → OTyped fb σ E B ηs Θ f F')
    (hA : ∀ A', A = some A' → OTyped fb σ E B ηs Θ a A')
    (h : inferApp σ (.app f a) F A = some A') : OTyped fb σ E B ηs Θ (.app f a) A' := by
  unfold inferApp at h
  split at h
  · rename_i A₁ B' A₂ hs
    split at h
    · rename_i he
      cases h
      subst he
      exact .app (not_short_of hs) (hF _ rfl) (hA _ rfl)
    · cases h
  · cases h

/-- **The checker is sound.** -/
theorem inferO_sound : ∀ (n : Nat) {Θ : List STy} {e : Lean.Expr} {A : STy},
    inferO fb σ E B ηs n Θ e = some A → OTyped fb σ E B ηs Θ e A := by
  intro n
  induction n with
  | zero => intro Θ e A h; cases h
  | succ n ih =>
    intro Θ e A h
    cases e with
    | bvar i => exact .bvar h
    | lam x T b bi =>
      obtain ⟨A', h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨B', h2, h3⟩ := Option.map_eq_some_iff.1 h
      cases h3
      exact .lam h1 (ih h2)
    | lit l =>
      cases l with
      | natVal k => cases h; exact .lit
      | strVal s => simp [inferO] at h
    | const c us =>
      simp only [inferO] at h
      split at h
      · rename_i hc; cases h; subst hc; exact .zero
      · split at h
        · rename_i hc; cases h; obtain ⟨hc, rfl⟩ := hc; exact .bool false hc
        · split at h
          · rename_i hc; cases h; obtain ⟨hc, rfl⟩ := hc; exact .bool true hc
          · split at h
            · rename_i hk
              split at h
              · rename_i ci body hu
                split at h
                · rename_i hl
                  exact .delta (by simpa using hk.1) (by simpa using hk.2) hu (List.isEmpty_iff.1 hl)
                    (ih h)
                · cases h
              · cases h
            · cases h
    | app f a =>
      simp only [inferO] at h
      split at h
      · rename_i us p i hm
        rw [cmpTm_sound hm]
        split at h
        · rename_i x y hxy
          split at h
          · rename_i hh
            cases h
            obtain ⟨q, d, c, rfl, rfl, hc⟩ := cmpArgs_sound hxy
            exact .dec hh.1 hc (decideHead_of_B hh.2.1) (ih hh.2.2.1) (ih hh.2.2.2)
          · cases h
        · cases h
      · rename_i us T p i t e' hm
        rw [cmpTm_sound hm]
        split at h
        · rename_i x y hxy
          obtain ⟨A', h1, h⟩ := Option.bind_eq_some_iff.1 h
          split at h
          · rename_i hh
            cases h
            obtain ⟨q, d, c, rfl, rfl, hc⟩ := cmpArgs_sound hxy
            exact .ite hh.1 hc (iteHead_of_B hh.2.1) h1 (ih hh.2.2.1) (ih hh.2.2.2.1) (ih hh.2.2.2.2.1)
              (ih hh.2.2.2.2.2)
          · cases h
        · cases h
      split at h
      · rename_i hn
        cases h
        obtain ⟨k, hk⟩ := numHead_of_B hn
        exact .num hk
      · split at h
        · rename_i r x hop
          split at h
          · rename_i hh
            cases h
            unfold opAt at hop
            split at hop
            · obtain ⟨r', hr, he⟩ := Option.map_eq_some_iff.1 hop
              cases he
              obtain ⟨t, ht⟩ := opHead_of_B hr
              exact .op ht (ih hh.1) (ih hh.2)
            · cases hop
          · cases h
        · split at h
          · rename_i c us _ _
            split at h
            · rename_i hc
              subst hc
              split at h
              · rename_i ha; cases h; exact .succ (ih ha)
              · cases h
            · exact inferApp_soundO (fun _ => ih) (fun _ => ih) h
          · rename_i c us x T D bi z s _ _
            split at h
            · rename_i hc
              subst hc
              obtain ⟨A', h1, h⟩ := Option.bind_eq_some_iff.1 h
              split at h
              · rename_i hh
                cases h
                exact .natRec hh.1 h1 (ih hh.2.1) (ih hh.2.2.1) (ih hh.2.2.2)
              · cases h
            · split at h
              · rename_i hc
                obtain ⟨hc, rfl⟩ := hc
                obtain ⟨A', h1, h⟩ := Option.bind_eq_some_iff.1 h
                split at h
                · rename_i hh
                  cases h
                  exact .boolRec hc (boolRecOK_of_B hh.1) hh.2.1 h1 (ih hh.2.2.1) (ih hh.2.2.2.1)
                    (ih hh.2.2.2.2)
                · cases h
              · exact inferApp_soundO (fun _ => ih) (fun _ => ih) h
          · exact inferApp_soundO (fun _ => ih) (fun _ => ih) h
    | _ => simp [inferO] at h

/-- The blocks of `Nat` and `Bool`, read from the bindings. -/
def headsOf (B : Binds ζ) : Option (RHeads ζ) :=
  match B ``Nat, B ``Bool with
  | some (.ind (ι := ι) ηN _), some (.ind (ι := ι') ηB _) =>
    match natSig? ι, boolSig? ι' with
    | some h, some h' => some ⟨ηN, h.down, ηB, h'.down⟩
    | _, _ => none
  | _, _ => none

theorem headsOf_eq {ηs : Heads ζ} (hB : NatB B ηs) {R : RHeads ζ} (h : headsOf B = some R) : R.heads = ηs := by
  unfold headsOf at h
  rw [hB.ind, hB.bind] at h
  simp only at h
  split at h
  · cases h
    rfl
  · cases h

end Middle.Typed
