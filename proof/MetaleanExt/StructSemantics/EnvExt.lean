module

public import MetaleanExt.StructSemantics.LevelInst
public import Metalean.Typing.Map

/-!
# Extension of the environment

For a one-step extension `E.snoc entry` and a head semantics `H₂` of `ζ.snoc sig` that agrees with
`H₁` on the old heads (`HeadSem.Extends`), the value of a term typed in `E` does not change when the
term is read in the extended environment (`den_snoc`). The levels on binders agree because typing
is stable under extension of the environment (`Defeq.map`, `CtxWF.map`) and levels are unique.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

variable {ζ : Sigs} {sig : Sig} {M : StructModel.{w}}

/-- The prefix map of a one-step extension of a signature. -/
abbrev stepP : ζ ⟶ ζ.snoc sig := .step .refl

/-- `H₂` agrees with `H₁` on the heads of `ζ`. -/
structure HeadSem.Extends (H₁ : HeadSem ζ M) (H₂ : HeadSem (ζ.snoc sig) M) : Prop where
  const : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)), H₂.const η.there = H₁.const η
  ind : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), H₂.ind η.there = H₁.ind η
  ctor : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), H₂.ctor η.there = H₁.ctor η
  recr : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), H₂.recr η.there = H₁.recr η
  quot : ∀ η : Head ζ .quot, H₂.quot η.there = H₁.quot η
  quotMk : ∀ η : Head ζ .quot, H₂.quotMk η.there = H₁.quotMk η
  quotLift : ∀ η : Head ζ .quot, H₂.quotLift η.there = H₁.quotLift η
  quotInd : ∀ η : Head ζ .quot, H₂.quotInd η.there = H₁.quotInd η

/-! ## The value of one entry -/

/-- The values of the heads of an inductive block. -/
structure IndSem (M : StructModel.{w}) (ι : IndSig) : Type w where
  ind : (s : Fin ι.nsorts) → (Fin ι.nlevels → Nat) → (Fin ι.nparams → M.Obj) →
    (Fin (ι.nindices s) → M.Obj) → M.Obj
  ctor : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (Fin ι.nlevels → Nat) →
    (Fin ι.nparams → M.Obj) → (Fin (ι.ctors s c).nfields → M.Obj) →
    (Fin (ι.ctors s c).nrecFields → M.Obj) → M.Obj
  recr : (s : Fin ι.nsorts) → (Fin ι.nlevels → Nat) → Nat → (Fin ι.nparams → M.Obj) →
    (Fin ι.nsorts → M.Obj) → ((s : Fin ι.nsorts) → Fin (ι.nctors s) → M.Obj) →
    (Fin (ι.nindices s) → M.Obj) → M.Obj → M.Obj

/-- The values of the quotient heads. -/
structure QuotSem (M : StructModel.{w}) : Type w where
  quot : Nat → M.Obj → M.Obj → M.Obj
  quotMk : Nat → M.Obj → M.Obj → M.Obj → M.Obj
  quotLift : Nat → Nat → M.Obj → M.Obj → M.Obj → M.Obj → M.Obj → M.Obj → M.Obj
  quotInd : Nat → M.Obj → M.Obj → M.Obj → M.Obj → M.Obj → M.Obj

/-- The value of an entry of signature `sig`. -/
def SigSem (M : StructModel.{w}) : Sig → Type w
  | .const _ nl => (Fin nl → Nat) → M.Obj
  | .inductive ι => IndSem M ι
  | .quot => QuotSem M

namespace HeadSem

variable (H : HeadSem ζ M)

def snocConst : {sig : Sig} → SigSem M sig → {kind : ConstKind} → {nl : Nat} →
    Head (ζ.snoc sig) (.const kind nl) → (Fin nl → Nat) → M.Obj
  | _, x, _, _, .here => x
  | _, _, _, _, .there η => H.const η

def snocInd : {sig : Sig} → SigSem M sig → {ι : IndSig} → Head (ζ.snoc sig) (.inductive ι) →
    IndSem M ι
  | _, x, _, .here => x
  | _, _, _, .there η => ⟨H.ind η, H.ctor η, H.recr η⟩

def snocQuot : {sig : Sig} → SigSem M sig → Head (ζ.snoc sig) .quot → QuotSem M
  | _, x, .here => x
  | _, _, .there η => ⟨H.quot η, H.quotMk η, H.quotLift η, H.quotInd η⟩

/-- The head semantics of `ζ.snoc sig` that extends `H` by the value `x` of the new head. -/
def snoc {sig : Sig} (x : SigSem M sig) : HeadSem (ζ.snoc sig) M where
  const η := H.snocConst x η
  ind η := (H.snocInd x η).ind
  ctor η := (H.snocInd x η).ctor
  recr η := (H.snocInd x η).recr
  quot η := (H.snocQuot x η).quot
  quotMk η := (H.snocQuot x η).quotMk
  quotLift η := (H.snocQuot x η).quotLift
  quotInd η := (H.snocQuot x η).quotInd

theorem extends_snoc {sig : Sig} (x : SigSem M sig) : H.Extends (H.snoc x) where
  const _ := rfl
  ind _ := rfl
  ctor _ := rfl
  recr _ := rfl
  quot _ := rfl
  quotMk _ := rfl
  quotLift _ := rfl
  quotInd _ := rfl

end HeadSem

section maps

variable {ℓ n : Nat}

@[simp] theorem map_var (v : Var n) : (Expr.var v : Expr ζ ℓ n).map (stepP (sig := sig)) = .var v :=
  rfl
@[simp] theorem map_sort (l : Level ℓ) :
    (Expr.sort l : Expr ζ ℓ n).map (stepP (sig := sig)) = .sort l := rfl
@[simp] theorem map_app (f a : Expr ζ ℓ n) :
    (Expr.app f a).map (stepP (sig := sig)) = .app (f.map stepP) (a.map stepP) := rfl
@[simp] theorem map_lam (t : Expr ζ ℓ n) (e : Expr ζ ℓ (n + 1)) :
    (Expr.lam t e).map (stepP (sig := sig)) = .lam (t.map stepP) (e.map stepP) := rfl
@[simp] theorem map_forallE (t : Expr ζ ℓ n) (e : Expr ζ ℓ (n + 1)) :
    (Expr.forallE t e).map (stepP (sig := sig)) = .forallE (t.map stepP) (e.map stepP) := rfl
@[simp] theorem map_letE (t v : Expr ζ ℓ n) (e : Expr ζ ℓ (n + 1)) :
    (Expr.letE t v e).map (stepP (sig := sig)) = .letE (t.map stepP) (v.map stepP) (e.map stepP) :=
  rfl
@[simp] theorem map_const {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl))
    (ls : Fin nl → Level ℓ) :
    (Expr.const η ls : Expr ζ ℓ n).map (stepP (sig := sig)) = .const η.there ls := rfl
@[simp] theorem map_ind {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) :
    (Expr.ind η s ls ps is).map (stepP (sig := sig)) =
      .ind η.there s ls (fun p => (ps p).map stepP) (fun i => (is i).map stepP) := rfl
@[simp] theorem map_ctor {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n) :
    (Expr.ctor η s c ls ps fds recFds).map (stepP (sig := sig)) =
      .ctor η.there s c ls (fun p => (ps p).map stepP) (fun f => (fds f).map stepP)
        (fun f => (recFds f).map stepP) := rfl
@[simp] theorem map_recr {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Expr ζ ℓ n) (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) (maj : Expr ζ ℓ n) :
    (Expr.recr η s ls l ps ms mins is maj).map (stepP (sig := sig)) =
      .recr η.there s ls l (fun p => (ps p).map stepP) (fun t => (ms t).map stepP)
        (fun t c => (mins t c).map stepP) (fun i => (is i).map stepP) (maj.map stepP) := rfl
@[simp] theorem map_quot (η : Head ζ .quot) (l : Level ℓ) (α r : Expr ζ ℓ n) :
    (Expr.quot η l α r).map (stepP (sig := sig)) = .quot η.there l (α.map stepP) (r.map stepP) :=
  rfl
@[simp] theorem map_quotMk (η : Head ζ .quot) (l : Level ℓ) (α r a : Expr ζ ℓ n) :
    (Expr.quotMk η l α r a).map (stepP (sig := sig)) =
      .quotMk η.there l (α.map stepP) (r.map stepP) (a.map stepP) := rfl
@[simp] theorem map_quotLift (η : Head ζ .quot) (l₁ l₂ : Level ℓ) (α r β f h a : Expr ζ ℓ n) :
    (Expr.quotLift η l₁ l₂ α r β f h a).map (stepP (sig := sig)) =
      .quotLift η.there l₁ l₂ (α.map stepP) (r.map stepP) (β.map stepP) (f.map stepP)
        (h.map stepP) (a.map stepP) := rfl
@[simp] theorem map_quotInd (η : Head ζ .quot) (l : Level ℓ) (α r β f a : Expr ζ ℓ n) :
    (Expr.quotInd η l α r β f a).map (stepP (sig := sig)) =
      .quotInd η.there l (α.map stepP) (r.map stepP) (β.map stepP) (f.map stepP) (a.map stepP) :=
  rfl
@[simp] theorem map_ctx_snoc {m : Nat} (Γ : Ctx ζ ℓ 0 m) (t : Expr ζ ℓ m) :
    (Γ.snoc t).map (stepP (sig := sig)) = (Γ.map stepP).snoc (t.map stepP) := rfl

end maps

variable {E : Env ζ} {entry : Entry ζ sig} {ℓ : Nat} {H₁ : HeadSem ζ M}
  {H₂ : HeadSem (ζ.snoc sig) M} {ν : Param ℓ → Nat}

/-- The prefix of a one-step extension of an environment. -/
abbrev stepE (E : Env ζ) (entry : Entry ζ sig) : E.as ⟶ (E.snoc entry).as := Env.Prefix.refl.step

variable (E entry H₁ H₂ ν) in
/-- The value of `e` is the same in `E` and, read through `stepP`, in `E.snoc entry`. -/
def MapOK {n : Nat} (Γ : Ctx ζ ℓ 0 n) (e : Expr ζ ℓ n) : Prop :=
  ∀ γ, den (E.snoc entry) M H₂ ν (Γ.map stepP) (e.map stepP) γ = den E M H₁ ν Γ e γ

variable (hE₂ : EnvWF (E.snoc entry))
include hE₂

theorem snoc_lam {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ ℓ n}
    {e' t' : Expr ζ ℓ (n + 1)} {l₁ l₂ : Level ℓ}
    (ht : E[Γ] ⊢ t : .sort l₁) (he' : E[Γ.snoc t] ⊢ e' : t') (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂)
    (iht : MapOK E entry H₁ H₂ ν Γ t) (ihe' : MapOK E entry H₁ H₂ ν (Γ.snoc t) e') :
    MapOK E entry H₁ H₂ ν Γ (.lam t e') := by
  intro γ
  have hE : EnvWF E := by cases hE₂; assumption
  have hΓt : E[Γ.snoc t] ⊢ ok := hΓ.snoc ⟨l₁, ht⟩
  have hl : bodyLevel (E.snoc entry) ((Γ.map stepP).snoc (t.map stepP)) (e'.map stepP) = l₂ :=
    bodyLevel_eq hE₂ (CtxWF.map (stepE E entry) hΓt) (Defeq.map (stepE E entry) he')
      (Defeq.map (stepE E entry) ht')
  have hl' : bodyLevel E (Γ.snoc t) e' = l₂ := bodyLevel_eq hE hΓt he' ht'
  rw [map_lam, den_lam, den_lam, hl, hl', iht γ]
  congr 1
  funext x
  exact ihe' _

theorem snoc_forallE {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ ℓ n}
    {t' : Expr ζ ℓ (n + 1)} {l₁ l₂ : Level ℓ}
    (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂)
    (iht : MapOK E entry H₁ H₂ ν Γ t) (iht' : MapOK E entry H₁ H₂ ν (Γ.snoc t) t') :
    MapOK E entry H₁ H₂ ν Γ (.forallE t t') := by
  intro γ
  have hE : EnvWF E := by cases hE₂; assumption
  have hΓt : E[Γ.snoc t] ⊢ ok := hΓ.snoc ⟨l₁, ht⟩
  have hl : tyLevel (E.snoc entry) ((Γ.map stepP).snoc (t.map stepP)) (t'.map stepP) = l₂ :=
    tyLevel_eq hE₂ (CtxWF.map (stepE E entry) hΓt) (Defeq.map (stepE E entry) ht')
  have hl' : tyLevel E (Γ.snoc t) t' = l₂ := tyLevel_eq hE hΓt ht'
  rw [map_forallE, den_forallE, den_forallE, hl, hl']
  have hA := iht γ
  congr 2
  · rw [hA]
  · rw [hA]
    apply heq_of_eq
    funext x
    exact congrArg _ (iht' _)

theorem den_snoc_aux (hX : H₁.Extends H₂) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n}
    (h : E[Γ] ⊢ e₁ ≡ e₂ : t) :
    E[Γ] ⊢ ok → MapOK E entry H₁ H₂ ν Γ e₁ ∧ MapOK E entry H₁ H₂ ν Γ e₂ := by
  have hvar : ∀ {n} {Γ : Ctx ζ ℓ 0 n} (v : Var n), MapOK E entry H₁ H₂ ν Γ (.var v) :=
    fun v γ => by simp
  have hsort : ∀ {n} {Γ : Ctx ζ ℓ 0 n} (l : Level ℓ), MapOK E entry H₁ H₂ ν Γ (.sort l) :=
    fun l γ => by simp
  have happ : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {f a : Expr ζ ℓ n}, MapOK E entry H₁ H₂ ν Γ f →
      MapOK E entry H₁ H₂ ν Γ a → MapOK E entry H₁ H₂ ν Γ (.app f a) :=
    fun hf ha γ => by rw [map_app, den_app, den_app, hf γ, ha γ]
  have hlet : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {t v : Expr ζ ℓ n} {e' : Expr ζ ℓ (n + 1)},
      MapOK E entry H₁ H₂ ν Γ (e'.inst v) → MapOK E entry H₁ H₂ ν Γ (.letE t v e') :=
    fun hb γ => by rw [map_letE, den_letE, den_letE, ← Expr.map_inst]; exact hb γ
  have hconst : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {kind nl} {η : Head ζ (.const kind nl)} {us},
      MapOK E entry H₁ H₂ ν Γ (.const η us) := by
    intro n Γ kind nl η us γ
    rw [map_const, den_const, den_const, hX.const]
  have hind : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)} {s us}
      {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n},
      (∀ p, MapOK E entry H₁ H₂ ν Γ (ps p)) → (∀ i, MapOK E entry H₁ H₂ ν Γ (is i)) →
      MapOK E entry H₁ H₂ ν Γ (.ind η s us ps is) := by
    intro n Γ ι η s us ps is hps his γ
    simp only [MapOK] at hps his
    simp only [map_ind, den_ind, hX.ind, hps, his]
  have hctor : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)} {s c us}
      {ps : Fin ι.nparams → Expr ζ ℓ n} {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
      {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n},
      (∀ p, MapOK E entry H₁ H₂ ν Γ (ps p)) → (∀ f, MapOK E entry H₁ H₂ ν Γ (fds f)) →
      (∀ f, MapOK E entry H₁ H₂ ν Γ (recFds f)) →
      MapOK E entry H₁ H₂ ν Γ (.ctor η s c us ps fds recFds) := by
    intro n Γ ι η s c us ps fds recFds hps hfds hrec γ
    simp only [MapOK] at hps hfds hrec
    simp only [map_ctor, den_ctor, hX.ctor, hps, hfds, hrec]
  have hrecr : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)} {s us u}
      {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
      {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
      {is : Fin (ι.nindices s) → Expr ζ ℓ n} {maj : Expr ζ ℓ n},
      (∀ p, MapOK E entry H₁ H₂ ν Γ (ps p)) → (∀ t, MapOK E entry H₁ H₂ ν Γ (ms t)) →
      (∀ t c, MapOK E entry H₁ H₂ ν Γ (mins t c)) → (∀ i, MapOK E entry H₁ H₂ ν Γ (is i)) →
      MapOK E entry H₁ H₂ ν Γ maj → MapOK E entry H₁ H₂ ν Γ (.recr η s us u ps ms mins is maj) := by
    intro n Γ ι η s us u ps ms mins is maj hps hms hmins his hmaj γ
    simp only [MapOK] at hps hms hmins his hmaj
    simp only [map_recr, den_recr, hX.recr, hps, hms, hmins, his, hmaj]
  have hquot : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l} {α r : Expr ζ ℓ n},
      MapOK E entry H₁ H₂ ν Γ α → MapOK E entry H₁ H₂ ν Γ r →
      MapOK E entry H₁ H₂ ν Γ (.quot η l α r) := by
    intro n Γ η l α r hα hr γ
    simp only [map_quot, den_quot, hX.quot, hα γ, hr γ]
  have hquotMk : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l} {α r a : Expr ζ ℓ n},
      MapOK E entry H₁ H₂ ν Γ α → MapOK E entry H₁ H₂ ν Γ r → MapOK E entry H₁ H₂ ν Γ a →
      MapOK E entry H₁ H₂ ν Γ (.quotMk η l α r a) := by
    intro n Γ η l α r a hα hr ha γ
    simp only [map_quotMk, den_quotMk, hX.quotMk, hα γ, hr γ, ha γ]
  have hquotLift : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l₁ l₂}
      {α r β f h a : Expr ζ ℓ n},
      MapOK E entry H₁ H₂ ν Γ α → MapOK E entry H₁ H₂ ν Γ r → MapOK E entry H₁ H₂ ν Γ β →
      MapOK E entry H₁ H₂ ν Γ f → MapOK E entry H₁ H₂ ν Γ h → MapOK E entry H₁ H₂ ν Γ a →
      MapOK E entry H₁ H₂ ν Γ (.quotLift η l₁ l₂ α r β f h a) := by
    intro n Γ η l₁ l₂ α r β f h a hα hr hβ hf hh ha γ
    simp only [map_quotLift, den_quotLift, hX.quotLift, hα γ, hr γ, hβ γ, hf γ, hh γ, ha γ]
  have hquotInd : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l} {α r β f a : Expr ζ ℓ n},
      MapOK E entry H₁ H₂ ν Γ α → MapOK E entry H₁ H₂ ν Γ r → MapOK E entry H₁ H₂ ν Γ β →
      MapOK E entry H₁ H₂ ν Γ f → MapOK E entry H₁ H₂ ν Γ a →
      MapOK E entry H₁ H₂ ν Γ (.quotInd η l α r β f a) := by
    intro n Γ η l α r β f a hα hr hβ hf ha γ
    simp only [map_quotInd, den_quotInd, hX.quotInd, hα γ, hr γ, hβ γ, hf γ, ha γ]
  induction h with
  | var => exact fun _ => ⟨hvar _, hvar _⟩
  | symm _ ih => exact fun hΓ => (ih hΓ).symm
  | trans _ _ ih₁ ih₂ => exact fun hΓ => ⟨(ih₁ hΓ).1, (ih₂ hΓ).2⟩
  | sortDF => exact fun _ => ⟨hsort _, hsort _⟩
  | constDF => exact fun _ => ⟨hconst, hconst⟩
  | indDF _ _ ihps ihis =>
    exact fun hΓ => ⟨hind (fun p => (ihps p hΓ).1) (fun i => (ihis i hΓ).1),
      hind (fun p => (ihps p hΓ).2) (fun i => (ihis i hΓ).2)⟩
  | ctorDF _ _ _ _ _ _ ihps ihfds ihrecFds _ _ _ =>
    exact fun hΓ => ⟨hctor (fun p => (ihps p hΓ).1) (fun f => (ihfds f hΓ).1)
        (fun f => (ihrecFds f hΓ).1),
      hctor (fun p => (ihps p hΓ).2) (fun f => (ihfds f hΓ).2) (fun f => (ihrecFds f hΓ).2)⟩
  | recrDF _ _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj _ =>
    exact fun hΓ => ⟨hrecr (fun p => (ihps p hΓ).1) (fun t => (ihms t hΓ).1)
        (fun t c => (ihmins t c hΓ).1) (fun i => (ihis i hΓ).1) (ihmaj hΓ).1,
      hrecr (fun p => (ihps p hΓ).2) (fun t => (ihms t hΓ).2)
        (fun t c => (ihmins t c hΓ).2) (fun i => (ihis i hΓ).2) (ihmaj hΓ).2⟩
  | appDF _ _ _ _ _ _ _ ihf iha _ =>
    exact fun hΓ => ⟨happ (ihf hΓ).1 (iha hΓ).1, happ (ihf hΓ).2 (iha hΓ).2⟩
  | lamDF ht ht₁ ht₂ he₁ he₂ iht _ _ ihe₁ ihe₂ =>
    intro hΓ
    have hΓ₁ := hΓ.snoc ⟨_, ht.left⟩
    have hΓ₂ := hΓ.snoc ⟨_, ht.right⟩
    exact ⟨snoc_lam hE₂ hΓ ht.left he₁.left ht₁ (iht hΓ).1 (ihe₁ hΓ₁).1,
      snoc_lam hE₂ hΓ ht.right he₂.right ht₂ (iht hΓ).2 (ihe₂ hΓ₂).2⟩
  | forallEDF ht h₁ h₂ iht ih₁ ih₂ =>
    intro hΓ
    have hΓ₁ := hΓ.snoc ⟨_, ht.left⟩
    have hΓ₂ := hΓ.snoc ⟨_, ht.right⟩
    exact ⟨snoc_forallE hE₂ hΓ ht.left h₁.left (iht hΓ).1 (ih₁ hΓ₁).1,
      snoc_forallE hE₂ hΓ ht.right h₂.right (iht hΓ).2 (ih₂ hΓ₂).2⟩
  | defeqDF _ _ _ ih => exact ih
  | beta ht ht' he' _ _ _ iht _ ihe' ihe _ ihb =>
    intro hΓ
    have hΓt := hΓ.snoc ⟨_, ht⟩
    exact ⟨happ (snoc_lam hE₂ hΓ ht he' ht' (iht hΓ).1 (ihe' hΓt).1) (ihe hΓ).1, (ihb hΓ).1⟩
  | zeta _ _ _ _ _ _ _ ihb => exact fun hΓ => ⟨hlet (ihb hΓ).1, (ihb hΓ).1⟩
  | @eta n Γ _ _ e t t' ht ht' htw hew _ iht _ _ ihew ihe =>
    intro hΓ
    have hΓt : E[Γ.snoc t] ⊢ ok := hΓ.snoc ⟨_, ht⟩
    have hv : E[Γ.snoc t] ⊢ .var (Fin.last n) : t.wk := by
      have hv := hΓt.var (Fin.last n)
      rwa [Ctx.get_last] at hv
    have htwk' := ht'.wkFrom Γ #t[t] t
    have hbody : E[Γ.snoc t] ⊢ .app e.wk (.var (Fin.last n)) : t' := by
      have hb := Defeq.appDF htw htwk' hew hv (by rw [Expr.inst_wkFrom_last]; exact ht')
      rwa [Expr.inst_wkFrom_last] at hb
    exact ⟨snoc_lam hE₂ hΓ ht hbody ht' (iht hΓ).1 (happ (ihew hΓt).1 (hvar _)), (ihe hΓ).1⟩
  | etaStruct _ _ _ _ _ ihmaj ihr => exact fun hΓ => ⟨(ihr hΓ).1, (ihmaj hΓ).1⟩
  | proofIrrel _ _ _ _ ih₁ ih₂ => exact fun hΓ => ⟨(ih₁ hΓ).1, (ih₂ hΓ).1⟩
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihl ihr => exact fun hΓ => ⟨(ihl hΓ).1, (ihr hΓ).1⟩
  | quotDF _ _ ihα ihr =>
    exact fun hΓ => ⟨hquot (ihα hΓ).1 (ihr hΓ).1, hquot (ihα hΓ).2 (ihr hΓ).2⟩
  | quotMkDF _ _ _ ihα ihr iha =>
    exact fun hΓ => ⟨hquotMk (ihα hΓ).1 (ihr hΓ).1 (iha hΓ).1,
      hquotMk (ihα hΓ).2 (ihr hΓ).2 (iha hΓ).2⟩
  | quotLiftDF _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact fun hΓ => ⟨hquotLift (ihα hΓ).1 (ihr hΓ).1 (ihβ hΓ).1 (ihf hΓ).1 (ihh hΓ).1 (iha hΓ).1,
      hquotLift (ihα hΓ).2 (ihr hΓ).2 (ihβ hΓ).2 (ihf hΓ).2 (ihh hΓ).2 (iha hΓ).2⟩
  | quotIndDF _ _ _ _ _ _ ihα ihr ihβ ihf iha _ =>
    exact fun hΓ => ⟨hquotInd (ihα hΓ).1 (ihr hΓ).1 (ihβ hΓ).1 (ihf hΓ).1 (iha hΓ).1,
      hquotInd (ihα hΓ).2 (ihr hΓ).2 (ihβ hΓ).2 (ihf hΓ).2 (iha hΓ).2⟩
  | quotIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihl ihr => exact fun hΓ => ⟨(ihl hΓ).1, (ihr hΓ).1⟩
  | delta _ _ _ ihv => exact fun hΓ => ⟨hconst, (ihv hΓ).1⟩

/-- **Extension of the environment**: a term typed in `E` has the same value in `E.snoc entry`. -/
theorem den_snoc (hX : H₁.Extends H₂) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {e t : Expr ζ ℓ n} (he : E[Γ] ⊢ e : t) (γ : Fin n → M.Obj) :
    den (E.snoc entry) M H₂ ν (Γ.map stepP) (e.map stepP) γ = den E M H₁ ν Γ e γ :=
  (den_snoc_aux hE₂ hX he hΓ).1 γ

end Metalean.StructSemantics
