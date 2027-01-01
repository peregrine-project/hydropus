import EraseProof.MachineEnv.SlowC
import EraseProof.Bridge.Cong
import EraseProof.Bridge.Levels

/-!
# Terms with a common reduct

`J E a b`: the terms `a` and `b` have a common reduct, by weak head steps on either side and argument by argument. No typing occurs in it.

* `J.subst`, `J.instL`: it is stable under substitution and under universe instantiation, of any terms and levels.
* `J.sound`: **two typed terms with a common reduct are equal** in the typed environment. The steps are those of `SlowC.congr`.
* `join`: the search, which returns the derivation.

So one check of open terms gives the equality of all their typed instances, and no instance has to be typed by hand.
-/

open Metalean Metalean.Checker.Slow
open EraseProof.ProgModel.SlowC
open EraseProof.ProgModel.SlowF (deqR? lsEq?)

namespace Middle.NestFront

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

/-- The two terms have a common reduct. -/
inductive J (E : Env ζ) : {n : Nat} → Expr ζ ℓ n → Expr ζ ℓ n → Prop
  | refl {n : Nat} (a : Expr ζ ℓ n) : J E a a
  | redl {n : Nat} {a a' b : Expr ζ ℓ n} : E ⊢ a ⤳* a' → J E a' b → J E a b
  | redr {n : Nat} {a b b' : Expr ζ ℓ n} : E ⊢ b ⤳* b' → J E a b' → J E a b
  | app {n : Nat} {f f' a a' : Expr ζ ℓ n} : J E f f' → J E a a' → J E (.app f a) (.app f' a')
  | lam {n : Nat} {t t' : Expr ζ ℓ n} {b b' : Expr ζ ℓ (n + 1)} : J E t t' → J E b b' → J E (.lam t b) (.lam t' b')
  | forallE {n : Nat} {t t' : Expr ζ ℓ n} {b b' : Expr ζ ℓ (n + 1)} : J E t t' → J E b b' → J E (.forallE t b) (.forallE t' b')
  | ind {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ) {ps ps' : Fin ι.nparams → Expr ζ ℓ n}
      {is is' : Fin (ι.nindices s) → Expr ζ ℓ n} : (∀ p, J E (ps p) (ps' p)) → (∀ i, J E (is i) (is' i)) →
      J E (.ind η s ls ps is) (.ind η s ls ps' is')
  | ctor {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ)
      {ps ps' : Fin ι.nparams → Expr ζ ℓ n} {fds fds' : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
      {rs rs' : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n} : (∀ p, J E (ps p) (ps' p)) → (∀ f, J E (fds f) (fds' f)) →
      (∀ f, J E (rs f) (rs' f)) → J E (.ctor η s c ls ps fds rs) (.ctor η s c ls ps' fds' rs')
  | recr {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
      {ps ps' : Fin ι.nparams → Expr ζ ℓ n} {ms ms' : Fin ι.nsorts → Expr ζ ℓ n}
      {mins mins' : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n} {is is' : Fin (ι.nindices s) → Expr ζ ℓ n} {maj maj' : Expr ζ ℓ n} :
      (∀ p, J E (ps p) (ps' p)) → (∀ t, J E (ms t) (ms' t)) → (∀ t c, J E (mins t c) (mins' t c)) → (∀ i, J E (is i) (is' i)) →
      J E maj maj' → J E (.recr η s ls l ps ms mins is maj) (.recr η s ls l ps' ms' mins' is' maj')

section congr
variable {n : Nat} {Γ : Ctx ζ ℓ 0 n}

/-- **Typed terms with a common reduct are equal.** -/
theorem J.sound (hE : EnvWF E) {a b : Expr ζ ℓ n} (h : J E a b) (hΓ : E[Γ] ⊢ ok) (ha : ∃ t, E[Γ] ⊢ a : t) (hb : ∃ t, E[Γ] ⊢ b : t) :
    Cv E Γ a b := by
  induction h with
  | refl a => exact ha
  | redl hr _ ih =>
    have c := cv_of_red hE hΓ ha hr
    exact c.trans hE hΓ (ih hΓ c.right hb)
  | redr hr _ ih =>
    have c := cv_of_red hE hΓ hb hr
    exact (ih hΓ ha c.right).trans hE hΓ c.symm
  | app _ _ ihf iha =>
    have hf : Cv E Γ _ _ := ihf hΓ (have ⟨_, h⟩ := ha; have ⟨_, _, hf, _⟩ := h.app_inv; ⟨_, hf⟩)
      (have ⟨_, h⟩ := hb; have ⟨_, _, hf, _⟩ := h.app_inv; ⟨_, hf⟩)
    have hx : Cv E Γ _ _ := iha hΓ (have ⟨_, h⟩ := ha; have ⟨_, _, _, ha, _⟩ := h.app_inv; ⟨_, ha⟩)
      (have ⟨_, h⟩ := hb; have ⟨_, _, _, ha, _⟩ := h.app_inv; ⟨_, ha⟩)
    exact cv_app hE hΓ ha hf hx
  | @lam _ t₂ t₃ b b₁ _ _ iht ihb =>
    have ht₂ : E[Γ] ⊢ t₂ typ :=
      have ⟨_, he⟩ := ha
      have ⟨_, _, _, hchain⟩ := Defeq.lam_inv he
      have ⟨_, hpi⟩ := hchain.right
      hpi.forallE_inv.1
    have ht₃ : E[Γ] ⊢ t₃ typ :=
      have ⟨_, he₁⟩ := hb
      have ⟨_, _, _, hchain⟩ := Defeq.lam_inv he₁
      have ⟨_, hpi⟩ := hchain.right
      hpi.forallE_inv.1
    have hd : Cv E Γ t₂ t₃ := iht hΓ (have ⟨_, h⟩ := ht₂; ⟨_, h⟩) (have ⟨_, h⟩ := ht₃; ⟨_, h⟩)
    have hdom : E[Γ] ⊢ t₂ ≡ t₃ typ := have ⟨_, h⟩ := ht₂; .ofDefEq (hd.at hE hΓ h)
    have ⟨_, hbEq⟩ : Cv E (Γ.snoc t₂) b b₁ := ihb (hΓ.snoc ht₂)
      (have ⟨_, he⟩ := ha; have ⟨_, _, hb, _⟩ := Defeq.lam_inv he; ⟨_, hb⟩)
      (have ⟨_, he₁⟩ := hb; have ⟨_, _, hb₁, _⟩ := Defeq.lam_inv he₁; ⟨_, Defeq.snocConvTy hdom.symm hb₁⟩)
    have ⟨_, hdom_sort⟩ := hdom.sort_uniq hE hΓ
    have ⟨_, htb⟩ := hbEq.regular
    exact ⟨_, .lamDF hdom_sort htb (hdom_sort.snocConv htb) hbEq (hdom_sort.snocConv hbEq)⟩
  | @forallE _ t₂ t₃ b b₁ _ _ iht ihb =>
    have i₂ : E[Γ] ⊢ t₂ typ ∧ E[Γ.snoc t₂] ⊢ b typ := have ⟨_, h⟩ := ha; h.forallE_inv
    have i₃ : E[Γ] ⊢ t₃ typ ∧ E[Γ.snoc t₃] ⊢ b₁ typ := have ⟨_, h⟩ := hb; h.forallE_inv
    have hd : Cv E Γ t₂ t₃ := iht hΓ (have ⟨_, h⟩ := i₂.1; ⟨_, h⟩) (have ⟨_, h⟩ := i₃.1; ⟨_, h⟩)
    have hdom : E[Γ] ⊢ t₂ ≡ t₃ typ := have ⟨_, h⟩ := i₂.1; .ofDefEq (hd.at hE hΓ h)
    have hc : Cv E (Γ.snoc t₂) b b₁ := ihb (hΓ.snoc i₂.1) (have ⟨_, h⟩ := i₂.2; ⟨_, h⟩)
      (have ⟨_, h⟩ := i₃.2; ⟨_, Defeq.snocConvTy hdom.symm h⟩)
    have ⟨_, h⟩ := i₂.2
    have ⟨_, hpi⟩ := (TypeEq.forallE_congr hdom (.ofDefEq (hc.at hE (hΓ.snoc i₂.1) h))).sort_uniq hE hΓ
    exact ⟨_, hpi⟩
  | ind η s ls _ _ ihp ihi =>
    have hl := have ⟨_, h⟩ := ha; Defeq.ind_typed hE h
    have hr := have ⟨_, h⟩ := hb; Defeq.ind_typed hE h
    exact ⟨_, .indDF (fun p => (ihp p hΓ ⟨_, hl.1 p⟩ ⟨_, hr.1 p⟩).at hE hΓ (hl.1 p))
      (fun i => (ihi i hΓ ⟨_, hl.2 i⟩ ⟨_, hr.2 i⟩).at hE hΓ (hl.2 i))⟩
  | ctor η s c ls _ _ _ ihp ihf ihr =>
    have hl := have ⟨_, h⟩ := ha; Defeq.ctor_typed hE h
    have hr := have ⟨_, h⟩ := hb; Defeq.ctor_typed hE h
    have hi := (hE.entryWF η).block
    have hps := fun p => (ihp p hΓ ⟨_, hl.1 p⟩ ⟨_, hr.1 p⟩).at hE hΓ (hl.1 p)
    have hfds := fun f => (ihf f hΓ ⟨_, hl.2.1 f⟩ ⟨_, hr.2.1 f⟩).at hE hΓ (hl.2.1 f)
    have hrecFds := fun f => (ihr f hΓ ⟨_, hl.2.2 f⟩ ⟨_, hr.2.2 f⟩).at hE hΓ (hl.2.2 f)
    exact ⟨_, .ctorDF hps hfds hrecFds
      (fun f => (hi.ctors s c).ordinaryFieldExpr_congr hi.params f hps (fun g _ => hfds g))
      (fun f => ((hi.ctors s c).recursiveFieldExpr_congr hi.params rfl f hps hfds).choose_spec)
      ((hE.entryWF η).ctorType s c hps hfds)⟩
  | recr η s ls l _ _ _ _ _ ihp ihm ihc ihi ihj =>
    have il := have ⟨_, h⟩ := ha; Defeq.recr_typed hE h
    have ir := have ⟨_, h⟩ := hb; Defeq.recr_typed hE h
    have hps := fun p => (ihp p hΓ ⟨_, il.2.1 p⟩ ⟨_, ir.2.1 p⟩).at hE hΓ (il.2.1 p)
    have hms := fun t => (ihm t hΓ ⟨_, il.2.2.1 t⟩ ⟨_, ir.2.2.1 t⟩).at hE hΓ (il.2.2.1 t)
    have hmins := fun t c => (ihc t c hΓ ⟨_, il.2.2.2.1 t c⟩ ⟨_, ir.2.2.2.1 t c⟩).at hE hΓ (il.2.2.2.1 t c)
    have his := fun i => (ihi i hΓ ⟨_, il.2.2.2.2.1 i⟩ ⟨_, ir.2.2.2.2.1 i⟩).at hE hΓ (il.2.2.2.2.1 i)
    have hmaj := (ihj hΓ ⟨_, il.2.2.2.2.2⟩ ⟨_, ir.2.2.2.2.2⟩).at hE hΓ il.2.2.2.2.2
    exact ⟨_, .recrDF il.1 hps hms hmins his hmaj ((hE.entryWF η).block.motiveResult_congr hΓ hps hms his hmaj)⟩

end congr

/-! ## Substitution and levels -/

theorem J.subst {n m : Nat} {a b : Expr ζ ℓ n} (h : J E a b) (σ : Subst ζ ℓ n m) : J E (a.subst σ) (b.subst σ) := by
  induction h generalizing m with
  | refl a => exact .refl _
  | redl hr _ ih => exact .redl (EraseProof.CongRed.WHRedS.subst hr σ) (ih σ)
  | redr hr _ ih => exact .redr (EraseProof.CongRed.WHRedS.subst hr σ) (ih σ)
  | app _ _ ihf iha => exact .app (ihf σ) (iha σ)
  | lam _ _ iht ihb => exact .lam (iht σ) (ihb σ.lift)
  | forallE _ _ iht ihb => exact .forallE (iht σ) (ihb σ.lift)
  | ind η s ls _ _ ihp ihi => exact .ind η s ls (fun p => ihp p σ) (fun i => ihi i σ)
  | ctor η s c ls _ _ _ ihp ihf ihr => exact .ctor η s c ls (fun p => ihp p σ) (fun f => ihf f σ) (fun f => ihr f σ)
  | recr η s ls l _ _ _ _ _ ihp ihm ihc ihi ihj =>
    exact .recr η s ls l (fun p => ihp p σ) (fun t => ihm t σ) (fun t c => ihc t c σ) (fun i => ihi i σ) (ihj σ)

/-- A frame at other levels. -/
def frameInstL {ℓ' n : Nat} (ls' : Param ℓ → Level ℓ') : Frame ζ ℓ n → Frame ζ ℓ' n
  | .app a => .app a{ls'}
  | .recr η s ls l ps ms mins is =>
    .recr η s ls{ls'} l{ls'} (fun p => (ps p){ls'}) (fun t => (ms t){ls'}) (fun t c => (mins t c){ls'}) (fun i => (is i){ls'})
  | .quotLift η l₁ l₂ α r β f h => .quotLift η l₁{ls'} l₂{ls'} α{ls'} r{ls'} β{ls'} f{ls'} h{ls'}
  | .quotInd η l α r β f => .quotInd η l{ls'} α{ls'} r{ls'} β{ls'} f{ls'}

theorem plug_instL {ℓ' n : Nat} (ls' : Param ℓ → Level ℓ') (K : Frame ζ ℓ n) (e : Expr ζ ℓ n) :
    (K.plug e){ls'} = (frameInstL ls' K).plug e{ls'} := by
  cases K <;> rfl

theorem whred_instL {ℓ' n : Nat} (ls' : Param ℓ → Level ℓ') {a b : Expr ζ ℓ n} (h : WHRed E a b) : WHRed E a{ls'} b{ls'} := by
  induction h with
  | frame _ ih => rw [plug_instL, plug_instL]; exact .frame ih
  | beta => rw [Expr.instL_inst]; exact .beta
  | zeta => rw [Expr.instL_inst]; exact .zeta
  | @delta _ η ls =>
    rw [Expr.instL_wkClosed]
    have : ((E.get η).defValue{ls}){ls'} = (E.get η).defValue{ls{ls'}} := by simp
    rw [this]
    exact .delta
  | iota => rw [Inductive.iotaRhs_instL]; exact .iota
  | quotIota => exact .quotIota
  | quotIndIota => exact .quotIndIota

theorem whredS_instL {ℓ' n : Nat} (ls' : Param ℓ → Level ℓ') {a b : Expr ζ ℓ n} (h : E ⊢ a ⤳* b) : E ⊢ a{ls'} ⤳* b{ls'} := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (whred_instL ls' h)

theorem J.instL {ℓ' n : Nat} (ls' : Param ℓ → Level ℓ') {a b : Expr ζ ℓ n} (h : J E a b) : J E a{ls'} b{ls'} := by
  induction h with
  | refl a => exact .refl _
  | redl hr _ ih => exact .redl (whredS_instL ls' hr) ih
  | redr hr _ ih => exact .redr (whredS_instL ls' hr) ih
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ iht ihb => exact .lam iht ihb
  | forallE _ _ iht ihb => exact .forallE iht ihb
  | ind η s ls _ _ ihp ihi => exact .ind η s ls{ls'} ihp ihi
  | ctor η s c ls _ _ _ ihp ihf ihr => exact .ctor η s c ls{ls'} ihp ihf ihr
  | recr η s ls l _ _ _ _ _ ihp ihm ihc ihi ihj => exact .recr η s ls{ls'} l{ls'} ihp ihm ihc ihi ihj

/-! ## The search -/

/-- The search has a budget of calls. What a failure used up stays used up. -/
abbrev JM := EStateM Unit Nat

def failure {α : Type} : JM α := throw ()

/-- The result of a call, or `none` if it fails. -/
def attemptJ {α : Type} (x : JM α) : JM (Option α) := fun s =>
  match x s with
  | .ok a s => .ok (some a) s
  | .error _ s => .ok none s

def seqP {k : Nat} {P : Fin k → Prop} (f : (i : Fin k) → JM (PLift (P i))) : JM (PLift (∀ i, P i)) :=
  EraseProof.ProgModel.SlowF.seqM f

def liftO {α : Type} : Except Metalean.Frontend.Failure α → JM α
  | .ok a => pure a
  | .error _ => failure

/-- Argument by argument, for two terms with the same head. -/
def joinCongr (C : {n : Nat} → (a b : Expr ζ ℓ n) → JM (PLift (J E a b))) {n : Nat} : (a b : Expr ζ ℓ n) → JM (PLift (J E a b))
  | .app f a, .app f' a' => do
    -- the function part by its arguments only: a part `c a` of `c a b` is not unfolded by itself
    let ⟨hf⟩ ← joinCongr C f f'
    let ⟨ha⟩ ← C a a'
    return ⟨.app hf ha⟩
  | .lam t b, .lam t' b' => do
    let ⟨ht⟩ ← C t t'
    let ⟨hb⟩ ← C b b'
    return ⟨.lam ht hb⟩
  | .forallE t b, .forallE t' b' => do
    let ⟨ht⟩ ← C t t'
    let ⟨hb⟩ ← C b b'
    return ⟨.forallE ht hb⟩
  | .ind η s ls ps is, .ind η₁ s₁ ls₁ ps₁ is₁ => do
    let ⟨rfl, rfl⟩ ← liftO (η.indDecEq? η₁)
    let ⟨rfl⟩ ← liftO (guardProofOr (s = s₁) (.reject .notDefEq))
    let ⟨rfl⟩ ← liftO (lsEq? ls ls₁)
    let ⟨hp⟩ ← seqP fun p => C (ps p) (ps₁ p)
    let ⟨hi⟩ ← seqP fun i => C (is i) (is₁ i)
    return ⟨.ind η s ls hp hi⟩
  | .ctor η s c ls ps fds rs, .ctor η₁ s₁ c₁ ls₁ ps₁ fds₁ rs₁ => do
    let ⟨rfl, rfl⟩ ← liftO (η.indDecEq? η₁)
    let ⟨rfl⟩ ← liftO (guardProofOr (s = s₁) (.reject .notDefEq))
    let ⟨rfl⟩ ← liftO (guardProofOr (c = c₁) (.reject .notDefEq))
    let ⟨rfl⟩ ← liftO (lsEq? ls ls₁)
    let ⟨hp⟩ ← seqP fun p => C (ps p) (ps₁ p)
    let ⟨hf⟩ ← seqP fun f => C (fds f) (fds₁ f)
    let ⟨hr⟩ ← seqP fun f => C (rs f) (rs₁ f)
    return ⟨.ctor η s c ls hp hf hr⟩
  | .recr η s ls l ps ms mins is maj, .recr η₁ s₁ ls₁ l₁ ps₁ ms₁ mins₁ is₁ maj₁ => do
    let ⟨rfl, rfl⟩ ← liftO (η.indDecEq? η₁)
    let ⟨rfl⟩ ← liftO (guardProofOr (s = s₁) (.reject .notDefEq))
    let ⟨rfl⟩ ← liftO (guardProofOr (l = l₁) (.reject .notDefEq))
    let ⟨rfl⟩ ← liftO (lsEq? ls ls₁)
    let ⟨hj⟩ ← C maj maj₁
    let ⟨hc⟩ ← seqP fun t => seqP fun c => C (mins t c) (mins₁ t c)
    let ⟨hp⟩ ← seqP fun p => C (ps p) (ps₁ p)
    let ⟨hm⟩ ← seqP fun t => C (ms t) (ms₁ t)
    let ⟨hi⟩ ← seqP fun i => C (is i) (is₁ i)
    return ⟨.recr η s ls l hp hm hc hi hj⟩
  | a, b => do
    let ⟨rfl⟩ ← liftO (deqR? a b)
    return ⟨.refl _⟩

/-- **The search for a common reduct**: equal terms; the same head, argument by argument; steps without unfolding; the newer definition unfolded. -/
def join (E : Env ζ) {ℓ : Nat} : Nat → {n : Nat} → (a b : Expr ζ ℓ n) → JM (PLift (J E a b))
  | 0, _, _, _ => failure
  | k + 1, _, a, b => do
    let w ← get
    if w == 0 then failure
    set (w - 1)
    if let .ok ⟨h⟩ := deqR? a b then return ⟨h ▸ .refl _⟩
    if sameTop a b then
      if let some h ← attemptJ (joinCongr (join E k) a b) then return h
    if sameBinder a b then failure
    let (p₁, ⟨u₁, r₁⟩) := whnfC (E := E) stepDepth a
    let (p₂, ⟨u₂, r₂⟩) := whnfC (E := E) stepDepth b
    if p₁ || p₂ then
      let ⟨h⟩ ← join E k u₁ u₂
      return ⟨.redl r₁ (.redr r₂ h)⟩
    let i := blockHead? (E := E) a
    let j := blockHead? (E := E) b
    if i.isNone && j.isNone then failure
    let ⟨u₁, r₁⟩ := if i.any fun x => j.all (x ≤ ·) then unfoldC (E := E) a else ⟨a, .refl⟩
    let ⟨u₂, r₂⟩ := if j.any fun x => i.all (x ≤ ·) then unfoldC (E := E) b else ⟨b, .refl⟩
    let ⟨h⟩ ← join E k u₁ u₂
    return ⟨.redl r₁ (.redr r₂ h)⟩

end Middle.NestFront
