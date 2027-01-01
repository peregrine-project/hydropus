import Middle.LcnfCert.Lit.Deps
import EraseProof.Final

/-!
# Several closed terms in one term

One run of the eraser gives one λ□ environment. `packT l` is a closed term of type `Nat` that has the terms of `l` as its arguments:
`(fun (_ : T₁) … (_ : Tₘ) => Nat.zero) a₁ … aₘ`. From its translation, its erasure and its erased dependencies follow those of every `aᵢ`.
-/

open Lean Erasure EraseProof EraseProof.FixSubst
open Metalean (Defeq EnvWF)

namespace LcnfGen.Lit

local notation "[]" => List.nil

/-- `fun (_ : T₁) … (_ : Tₘ) => Nat.zero`. -/
def packHead : List Expr → Expr
  | [] => .const ``Nat.zero []
  | T :: Ts => .lam `x T (packHead Ts) .default

/-- `h` applied to the terms, the last one first. -/
def packR (h : Expr) : List Expr → Expr
  | [] => h
  | a :: as => .app (packR h as) a

/-- The terms of `l`, each with its type, as the arguments of one term; the first of `l` is the last argument. -/
def packT (l : List (Expr × Expr)) : Expr := packR (packHead (l.map (·.1)).reverse) (l.map (·.2))

/-- The head and the `n` last arguments, the last one first. -/
def splitR : Nat → LBTerm → Option (LBTerm × List LBTerm)
  | 0, t => some (t, [])
  | n + 1, .app f a => (splitR n f).map fun r => (r.1, a :: r.2)
  | _ + 1, _ => none

/-- The constructor under the λs, if it is one without fields and the first of its type. -/
def zeroUnder : LBTerm → Option InductiveId
  | .lambda _ b => zeroUnder b
  | .construct i 0 [] => some i
  | _ => none

theorem packR_getAppFn (h : Expr) : ∀ as : List Expr, (packR h as).getAppFn = h.getAppFn
  | [] => rfl
  | _ :: as => packR_getAppFn h as

theorem packHead_getAppFn {Ts : List Expr} (hT : Ts ≠ []) (c : Name) (us : List Level) : (packHead Ts).getAppFn ≠ .const c us := by
  cases Ts with
  | nil => exact absurd rfl hT
  | cons T Ts => intro h; cases h

theorem packR_consts {p : Name → Prop} {h : Expr} : ∀ {as : List Expr}, ConstsIn p (packR h as) → ∀ a ∈ as, ConstsIn p a
  | _ :: _, hc, _, .head _ => hc.2
  | _ :: _, hc, _, .tail _ hb => packR_consts hc.1 _ hb

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} {lps : List Name}

theorem packR_typed {h : Expr} (hh : ∀ c us, h.getAppFn ≠ .const c us) : ∀ {as : List Expr} {t T : Metalean.Expr ζ lps.length 0},
    TrM E B lps .nil [] (packR h as) t → E[.nil] ⊢ t : T → ∀ a ∈ as, ∃ ta Ta, TrM E B lps .nil [] a ta ∧ E[.nil] ⊢ ta : Ta
  | [], _, _, _, _, _, hb => nomatch hb
  | a :: as, t, T, he, ht, b, hb => by
    have hne : ∀ c us, (Expr.app (packR h as) a).getAppFn ≠ .const c us := fun c us => by
      show (packR h as).getAppFn ≠ _
      rw [packR_getAppFn]; exact hh c us
    generalize hx : packR h (a :: as) = y at he
    cases he with
    | app _ hf ha =>
      cases hx
      obtain ⟨X, Y, hfT, haT, -⟩ := ht.app_inv
      cases hb with
      | head => exact ⟨_, _, ha, haT⟩
      | tail _ hb => exact packR_typed hh hf hfT b hb
    | special => exact absurd hx (CasesWhred.ne_mkAppN_const hne)
    | _ => cases hx

theorem packR_erases {h : Expr} (hh : ∀ c us, h.getAppFn ≠ .const c us) : ∀ {as : List Expr} {tb hd : LBTerm} {bs : List LBTerm},
    Erases E B lps σ .nil [] (packR h as) tb → splitR as.length tb = some (hd, bs) →
      List.Forall₂ (Erases E B lps σ .nil []) as bs
  | [], tb, hd, bs, _, hs => by cases hs; exact .nil
  | a :: as, tb, hd, bs, her, hs => by
    have hne : ∀ c us, (Expr.app (packR h as) a).getAppFn ≠ .const c us := fun c us => by
      show (packR h as).getAppFn ≠ _
      rw [packR_getAppFn]; exact hh c us
    cases tb with
    | app tf ta =>
      simp only [List.length_cons, splitR, Option.map_eq_some_iff] at hs
      obtain ⟨⟨hd', bs'⟩, hs', e⟩ := hs
      cases e
      have hns : ¬ ShortSpine σ (.app (packR h as) a) := fun ⟨c, us, _, h1, _⟩ => hne c us h1
      have hh' : ∀ c us, (packR h as).getAppFn ≠ .const c us := fun c us => by rw [packR_getAppFn]; exact hh c us
      rcases SimCases.app_inv hns (fun c us _ h1 => absurd h1 (hh' c us)) her with ⟨h1, _⟩ | ⟨tf', ta', h1, hf, ha⟩
      · cases h1
      · cases h1
        exact .cons ha (packR_erases hh hf hs')
    | _ => cases hs

theorem splitR_deps {L : GlobalDeclarations} : ∀ {n : Nat} {tb hd : LBTerm} {bs : List LBTerm}, ErasesDeps E B σ L tb →
    splitR n tb = some (hd, bs) → ErasesDeps E B σ L hd ∧ ∀ b ∈ bs, ErasesDeps E B σ L b
  | 0, _, _, _, h, hs => by cases hs; exact ⟨h, fun _ hb => nomatch hb⟩
  | n + 1, tb, hd, bs, h, hs => by
    cases tb with
    | app tf ta =>
      simp only [splitR, Option.map_eq_some_iff] at hs
      obtain ⟨⟨hd', bs'⟩, hs', e⟩ := hs
      cases e
      cases h with
      | app hf ha =>
        obtain ⟨h1, h2⟩ := splitR_deps hf hs'
        exact ⟨h1, fun b hb => by
          cases hb with
          | head => exact ha
          | tail _ hb => exact h2 b hb⟩
    | _ => cases hs

theorem zeroUnder_deps {L : GlobalDeclarations} {i : InductiveId} : ∀ {t : LBTerm}, ErasesDeps E B σ L t → zeroUnder t = some i →
    ErasesDeps E B σ L (.construct i 0 [])
  | .lambda _ b, h, hz => by cases h with | lambda h => exact zeroUnder_deps h hz
  | .construct j 0 [], h, hz => by cases hz; exact h
  | .construct _ 0 (_ :: _), _, hz | .construct _ (_ + 1) _, _, hz => by cases hz
  | .box, _, hz | .bvar _, _, hz | .fvar _, _, hz | .letIn _ _ _, _, hz | .app _ _, _, hz | .const _, _, hz | .case _ _ _, _, hz
  | .proj _ _, _, hz | .fix _ _, _, hz | .prim _, _, hz => by cases hz

end

/-! ## Small facts for the assembly -/

theorem unwrapL_some (s : Nat → LBTerm) : ∀ (Ks : List Nat) {r : LBTerm}, letDepth Ks.length r = true → ∃ u, unwrapL s Ks r = some u
  | [], r, _ => ⟨r, rfl⟩
  | K :: Ks, r, h => by
    cases r with
    | letIn na v b => exact unwrapL_some s Ks (letDepth_csubst (s K) Ks.length b 0 h)
    | _ => cases h

theorem constAtE_of_not {p : Name → Prop} {c : Name} {us : List Level} (hc : ¬ p c) : ∀ {e : Expr}, ConstsIn p e → ConstAtE c us e
  | .const _ _, h => fun hh => absurd (hh ▸ h) hc
  | .app f a, h => ⟨constAtE_of_not hc (e := f) h.1, constAtE_of_not hc (e := a) h.2⟩
  | .lam _ _ b _, h => constAtE_of_not hc (e := b) h.2
  | .letE _ _ v b _, h => ⟨constAtE_of_not hc (e := v) h.2.1, constAtE_of_not hc (e := b) h.2.2⟩
  | .mdata _ e, h => constAtE_of_not hc (e := e) h
  | .proj _ _ e, h => constAtE_of_not hc (e := e) h.2
  | .bvar _, _ | .fvar _, _ | .sort _, _ | .forallE .., _ | .lit _, _ | .mvar _, _ => trivial

/-- The view with other `@[extern]` marks. -/
def viewX (view : EnvView) (ext : List Name) : EnvView := { view with isExtern := fun n => ext.contains n }

/-- The configuration in which a definition with an `@[extern]` mark has no body. -/
def cfgX (cfg : ErasureConfig) : ErasureConfig := { cfg with extern := .preferAxiom }

theorem mapSub_congr {f g : Expr → Expr} (h : ∀ e, f e = g e) (e : Expr) : mapSub f e = mapSub g e := by
  rw [show f = g from funext h]

theorem inlineMacros_viewX (view : EnvView) (ext : List Name) : ∀ (n : Nat) (e : Expr),
    inlineMacros (viewX view ext) n e = inlineMacros view n e
  | 0, _ => rfl
  | n + 1, e => by
    simp only [inlineMacros, mapSub_congr (inlineMacros_viewX view ext n)]
    split
    · rename_i c us _
      have : macroBody? (viewX view ext) c us = macroBody? view c us := rfl
      rw [this]
      split <;> simp only [inlineMacros_viewX view ext n]
    · rfl

/-- The pre-definitions do not depend on the marks. -/
theorem preDef?_viewX (view : EnvView) (cfg : ErasureConfig) (ext : List Name) : preDef? (viewX view ext) (cfgX cfg) = preDef? view cfg := by
  funext ci
  cases ci with
  | defnInfo d =>
    have hi : inlineMacros (viewX view ext) = inlineMacros view := funext fun n => funext fun e => inlineMacros_viewX view ext n e
    simp only [preDef?, hi]
    rfl
  | _ => rfl

end LcnfGen.Lit
