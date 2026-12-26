import EraseProof.MachineEnv.Assembly

/-!
# Literals of a generated Metalean environment: equality checks and the literal form

The definitions for writing the data of a generated environment as a term and comparing it in the
kernel:

* `eqE`, `teleEqB`, `entEqB`, `envEqB`: Boolean equality of expressions, telescopes, entries and
  environments, with soundness theorems (`eqE_sound`, …, `envEqB_sound`);
* `sigsOf`, `dropSigs`: the signature of a list of declarations and its prefixes;
* `Lit`: a signature `ζ`, a Metalean environment `E : Env ζ` and a name table given as an
  association list. `Gen.lean` prints terms of this type.

Counterpart: none.
-/

open Lean Metalean
open EraseProof EraseProof.Machine EraseProof.MachineEnv
open Middle.FrontProg.Closed

namespace Middle.FrontProg.EnvLit

/-! ## Comparisons the kernel evaluates

Metalean's `DecidableEq (Level ℓ)` decides `≈` through `RawLevel.normalize`, defined by
well-founded recursion, which the kernel does not reduce; `levelDecEqFast` first compares the
representatives structurally (the literal prints the computed representative, so this branch
decides every comparison of two printed levels) and falls back to `≈`. `finFunDecEq`
compares functions on `Fin k` by a structural loop (`allFin`). The instances of the syntax are
derived again with these two. -/

/-- `∀ i : Fin k, p i` by recursion on `k`. -/
def allFin : (k : Nat) → (Fin k → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p 0 && allFin k fun i => p i.succ

theorem allFin_iff : ∀ {k : Nat} {p : Fin k → Bool}, allFin k p = true ↔ ∀ i, p i = true
  | 0, p => by simp [allFin]
  | k + 1, p => by
    simp only [allFin, Bool.and_eq_true, allFin_iff]
    exact ⟨fun ⟨h0, hs⟩ i => Fin.cases h0 hs i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

/-- Equality of (dependent) functions on `Fin k`, pointwise by `allFin`. -/
@[instance_reducible]
def finFunDecEq {k : Nat} {α : Fin k → Type} [∀ i, DecidableEq (α i)] :
    DecidableEq ((i : Fin k) → α i) := fun f g =>
  decidable_of_iff (allFin k fun i => decide (f i = g i)) <| by
    rw [allFin_iff]
    exact ⟨fun h => funext fun i => of_decide_eq_true (h i), fun h i => by simp [h]⟩

/-- Equality of levels: equal representatives, else `≈`. -/
@[instance_reducible]
def levelDecEqFast {ℓ : Nat} : DecidableEq (Metalean.Level ℓ) := fun u v =>
  Quotient.recOnSubsingleton₂ u v fun a b =>
    if h : a = b then isTrue (congrArg _ h)
    else decidable_of_iff (a ≈ b) ⟨Quotient.sound, Quotient.exact⟩

/-- Two tables of levels of possibly different lengths, pointwise. -/
def lvTab {ℓ k k' : Nat} (f : Fin k → Metalean.Level ℓ) (g : Fin k' → Metalean.Level ℓ) : Bool :=
  if h : k = k' then allFin k fun i => @decide (f i = g (Fin.cast h i)) (levelDecEqFast _ _)
  else false

theorem lvTab_sound {ℓ k : Nat} {f g : Fin k → Metalean.Level ℓ} (h : lvTab f g = true) :
    f = g := by
  simp only [lvTab, dite_true, allFin_iff] at h
  exact funext fun i => by
    have := @of_decide_eq_true _ (levelDecEqFast _ _) (h i)
    simpa using this

/-- A table compared by `eqE`-like recursion at equal lengths. -/
theorem tab_of {k : Nat} {α : Type} {f g : Fin k → α} (r : α → α → Bool)
    (ih : ∀ i y, r (f i) y = true → f i = y)
    (h : (if h : k = k then allFin k fun i => r (f i) (g (Fin.cast h i)) else false) = true) :
    f = g := by
  simp only [dite_true, allFin_iff, Fin.cast_eq_self] at h
  exact funext fun i => ih i _ (h i)

theorem head_eq_of_position {ζ : Sigs} {σ₁ σ₂ : Sig} {η₁ : Head ζ σ₁} {η₂ : Head ζ σ₂}
    (h : η₁.position = η₂.position) : (⟨σ₁, η₁⟩ : Σ σ, Head ζ σ) = ⟨σ₂, η₂⟩ := by
  have h1 := Sigs.lookup_position η₁
  have h2 := Sigs.lookup_position η₂
  rw [h] at h1
  rw [h1] at h2
  exact Option.some.inj h2

/-- **Equality of terms of one type**, by a structural comparison that casts only along `Nat`
equalities: heads by position, tables pointwise. The derived comparison casts along equalities of
the inductive signatures at every `ind`, `ctor`, `recr`, which the kernel reduces by comparing
`buildEnv`'s block data at every node. -/
def eqE {ζ : Sigs} {ℓ : Nat} : {n : Nat} → Metalean.Expr ζ ℓ n → Metalean.Expr ζ ℓ n → Bool
  | _, .var x, .var y => x.val == y.val
  | _, .sort l, .sort l' => @decide (l = l') (levelDecEqFast l l')
  | _, .const η ls, .const η' ls' => η.position == η'.position && lvTab ls ls'
  | _, @Metalean.Expr.ind _ _ _ ι η s ls ps is, @Metalean.Expr.ind _ _ _ ι' η' s' ls' ps' is' =>
    η.position == η'.position && s.val == s'.val && lvTab ls ls' &&
      (if h : ι.nparams = ι'.nparams then allFin _ fun i => eqE (ps i) (ps' (Fin.cast h i))
        else false) &&
      (if h : ι.nindices s = ι'.nindices s' then allFin _ fun i => eqE (is i) (is' (Fin.cast h i))
        else false)
  | _, @Metalean.Expr.ctor _ _ _ ι η s c ls ps fds rfs,
      @Metalean.Expr.ctor _ _ _ ι' η' s' c' ls' ps' fds' rfs' =>
    η.position == η'.position && s.val == s'.val && c.val == c'.val && lvTab ls ls' &&
      (if h : ι.nparams = ι'.nparams then allFin _ fun i => eqE (ps i) (ps' (Fin.cast h i))
        else false) &&
      (if h : (ι.ctors s c).nfields = (ι'.ctors s' c').nfields then
        allFin _ fun i => eqE (fds i) (fds' (Fin.cast h i)) else false) &&
      (if h : (ι.ctors s c).nrecFields = (ι'.ctors s' c').nrecFields then
        allFin _ fun i => eqE (rfs i) (rfs' (Fin.cast h i)) else false)
  | _, @Metalean.Expr.recr _ _ _ ι η s ls l ps ms mins is maj,
      @Metalean.Expr.recr _ _ _ ι' η' s' ls' l' ps' ms' mins' is' maj' =>
    η.position == η'.position && s.val == s'.val && lvTab ls ls' &&
      @decide (l = l') (levelDecEqFast l l') &&
      (if h : ι.nparams = ι'.nparams then allFin _ fun i => eqE (ps i) (ps' (Fin.cast h i))
        else false) &&
      (if h : ι.nsorts = ι'.nsorts then
        (allFin _ fun i => eqE (ms i) (ms' (Fin.cast h i))) &&
          allFin _ fun t =>
            if h₂ : ι.nctors t = ι'.nctors (Fin.cast h t) then
              allFin _ fun c => eqE (mins t c) (mins' (Fin.cast h t) (Fin.cast h₂ c))
            else false
        else false) &&
      (if h : ι.nindices s = ι'.nindices s' then allFin _ fun i => eqE (is i) (is' (Fin.cast h i))
        else false) &&
      eqE maj maj'
  | _, .quot η l a r, .quot η' l' a' r' =>
    η.position == η'.position && @decide (l = l') (levelDecEqFast l l') && eqE a a' && eqE r r'
  | _, .quotMk η l a r x, .quotMk η' l' a' r' x' =>
    η.position == η'.position && @decide (l = l') (levelDecEqFast l l') && eqE a a' &&
      eqE r r' && eqE x x'
  | _, .quotLift η l₁ l₂ a r β f h x, .quotLift η' l₁' l₂' a' r' β' f' h' x' =>
    η.position == η'.position && @decide (l₁ = l₁') (levelDecEqFast l₁ l₁') &&
      @decide (l₂ = l₂') (levelDecEqFast l₂ l₂') && eqE a a' && eqE r r' && eqE β β' &&
      eqE f f' && eqE h h' && eqE x x'
  | _, .quotInd η l a r β f x, .quotInd η' l' a' r' β' f' x' =>
    η.position == η'.position && @decide (l = l') (levelDecEqFast l l') && eqE a a' &&
      eqE r r' && eqE β β' && eqE f f' && eqE x x'
  | _, .app a b, .app a' b' => eqE a a' && eqE b b'
  | _, .lam a b, .lam a' b' => eqE a a' && eqE b b'
  | _, .forallE a b, .forallE a' b' => eqE a a' && eqE b b'
  | _, .letE a b c, .letE a' b' c' => eqE a a' && eqE b b' && eqE c c'
  | _, _, _ => false

theorem eqE_sound' {ζ : Sigs} {ℓ : Nat} {n : Nat} (e : Metalean.Expr ζ ℓ n) :
    ∀ e' : Metalean.Expr ζ ℓ n, eqE e e' = true → e = e' := by
  induction e with
  | var x =>
    intro e' h
    cases e' <;> simp only [eqE, beq_iff_eq, Bool.false_eq_true] at h
    exact congrArg _ (Fin.ext h)
  | sort l =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    exact congrArg _ (@of_decide_eq_true _ (levelDecEqFast _ _) h)
  | const η ls =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    rename_i η' ls'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hη, hls⟩ := h
    cases head_eq_of_position hη
    cases lvTab_sound hls
    rfl
  | ind η s ls ps is ihps ihis =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    rename_i η' s' ls' ps' is'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hη, hs⟩, hls⟩, hps⟩, his⟩ := h
    cases head_eq_of_position hη
    cases Fin.ext hs
    cases lvTab_sound hls
    cases tab_of eqE ihps hps
    cases tab_of eqE ihis his
    rfl
  | ctor η s c ls ps fds rfs ihps ihfds ihrfs =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    rename_i η' s' c' ls' ps' fds' rfs'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hη, hs⟩, hc⟩, hls⟩, hps⟩, hfds⟩, hrfs⟩ := h
    cases head_eq_of_position hη
    cases Fin.ext hs
    cases Fin.ext hc
    cases lvTab_sound hls
    cases tab_of eqE ihps hps
    cases tab_of eqE ihfds hfds
    cases tab_of eqE ihrfs hrfs
    rfl
  | recr η s ls l ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    rename_i η' s' ls' l' ps' ms' mins' is' maj'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hη, hs⟩, hls⟩, hl⟩, hps⟩, hsorts⟩, his⟩, hmaj⟩ := h
    cases head_eq_of_position hη
    cases Fin.ext hs
    cases lvTab_sound hls
    cases @of_decide_eq_true _ (levelDecEqFast _ _) hl
    cases tab_of eqE ihps hps
    cases tab_of eqE ihis his
    cases ihmaj _ hmaj
    simp only [dite_true, Bool.and_eq_true, allFin_iff, Fin.cast_eq_self] at hsorts
    obtain ⟨hms, hmins⟩ := hsorts
    have e1 : ms = ms' := funext fun i => ihms i _ (hms i)
    have e2 : mins = mins' := funext fun t => funext fun c => ihmins t c _ (hmins t c)
    cases e1
    cases e2
    rfl
  | quot η l a r iha ihr =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    rename_i η' l' a' r'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hη, hl⟩, ha⟩, hr⟩ := h
    cases head_eq_of_position hη
    cases @of_decide_eq_true _ (levelDecEqFast _ _) hl
    cases iha _ ha
    cases ihr _ hr
    rfl
  | quotMk η l a r x iha ihr ihx =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    rename_i η' l' a' r' x'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hη, hl⟩, ha⟩, hr⟩, hx⟩ := h
    cases head_eq_of_position hη
    cases @of_decide_eq_true _ (levelDecEqFast _ _) hl
    cases iha _ ha
    cases ihr _ hr
    cases ihx _ hx
    rfl
  | quotLift η l₁ l₂ a r β f hh x iha ihr ihβ ihf ihh ihx =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    rename_i η' l₁' l₂' a' r' β' f' hh' x'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hη, hl₁⟩, hl₂⟩, ha⟩, hr⟩, hβ⟩, hf⟩, hhh⟩, hx⟩ := h
    cases head_eq_of_position hη
    cases @of_decide_eq_true _ (levelDecEqFast _ _) hl₁
    cases @of_decide_eq_true _ (levelDecEqFast _ _) hl₂
    cases iha _ ha
    cases ihr _ hr
    cases ihβ _ hβ
    cases ihf _ hf
    cases ihh _ hhh
    cases ihx _ hx
    rfl
  | quotInd η l a r β f x iha ihr ihβ ihf ihx =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    rename_i η' l' a' r' β' f' x'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hη, hl⟩, ha⟩, hr⟩, hβ⟩, hf⟩, hx⟩ := h
    cases head_eq_of_position hη
    cases @of_decide_eq_true _ (levelDecEqFast _ _) hl
    cases iha _ ha
    cases ihr _ hr
    cases ihβ _ hβ
    cases ihf _ hf
    cases ihx _ hx
    rfl
  | app a b iha ihb =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true] at h
    cases iha _ h.1
    cases ihb _ h.2
    rfl
  | lam a b iha ihb =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true] at h
    cases iha _ h.1
    cases ihb _ h.2
    rfl
  | forallE a b iha ihb =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true] at h
    cases iha _ h.1
    cases ihb _ h.2
    rfl
  | letE a b c iha ihb ihc =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true] at h
    cases iha _ h.1.1
    cases ihb _ h.1.2
    cases ihc _ h.2
    rfl

theorem eqE_sound {ζ : Sigs} {ℓ : Nat} {n : Nat} {e e' : Metalean.Expr ζ ℓ n}
    (h : eqE e e' = true) : e = e' :=
  eqE_sound' e e' h

/-! ## Blocks, entries, environments -/

/-- Equality of telescopes, by `eqE`. -/
def teleEqB {ζ : Sigs} {ℓ a : Nat} : {b : Nat} →
    Tele (Metalean.Expr ζ ℓ) a b → Tele (Metalean.Expr ζ ℓ) a b → Bool
  | _, .nil, .nil => true
  | _, .snoc t x, .snoc t' x' => teleEqB t t' && eqE x x'
  | _, _, _ => false

theorem teleEqB_sound {ζ : Sigs} {ℓ a b : Nat} (t : Tele (Metalean.Expr ζ ℓ) a b) :
    ∀ t', teleEqB t t' = true → t = t' := by
  induction t with
  | nil =>
    intro t' h
    cases t' with
    | nil => rfl
    | snoc => simp [teleEqB] at h
  | snoc t x ih =>
    intro t' h
    cases t' with
    | nil => simp [teleEqB] at h
    | snoc t' x' =>
      simp only [teleEqB, Bool.and_eq_true] at h
      cases ih _ h.1
      cases eqE_sound h.2
      rfl

def fieldEqB {ζ : Sigs} {ι : IndSig} {nf : Nat} (F F' : Field ζ ι nf) : Bool :=
  eqE F.type F'.type && @decide (F.level = F'.level) (levelDecEqFast _ _)

theorem fieldEqB_sound {ζ : Sigs} {ι : IndSig} {nf : Nat} {F F' : Field ζ ι nf}
    (h : fieldEqB F F' = true) : F = F' := by
  obtain ⟨t, l⟩ := F
  obtain ⟨t', l'⟩ := F'
  simp only [fieldEqB, Bool.and_eq_true] at h
  cases eqE_sound h.1
  cases @of_decide_eq_true _ (levelDecEqFast _ _) h.2
  rfl

def recFieldEqB {ζ : Sigs} {ι : IndSig} {nf ar : Nat} {tg : Fin ι.nsorts}
    (R R' : RecField ζ ι nf ar tg) : Bool :=
  teleEqB R.tele R'.tele && allFin _ fun i => eqE (R.indices i) (R'.indices i)

theorem recFieldEqB_sound {ζ : Sigs} {ι : IndSig} {nf ar : Nat} {tg : Fin ι.nsorts}
    {R R' : RecField ζ ι nf ar tg} (h : recFieldEqB R R' = true) : R = R' := by
  obtain ⟨t, is⟩ := R
  obtain ⟨t', is'⟩ := R'
  simp only [recFieldEqB, Bool.and_eq_true, allFin_iff] at h
  cases teleEqB_sound _ _ h.1
  cases (funext fun i => eqE_sound (h.2 i) : is = is')
  rfl

def ctorEqB {ζ : Sigs} {ι : IndSig} {s : Fin ι.nsorts} {cs : CtorSig ι.nsorts}
    (C C' : Ctor ζ ι s cs) : Bool :=
  (allFin _ fun f => fieldEqB (C.ordinary f) (C'.ordinary f)) &&
    (allFin _ fun f => recFieldEqB (C.recursive f) (C'.recursive f)) &&
    allFin _ fun i => eqE (C.targetIndices i) (C'.targetIndices i)

theorem ctorEqB_sound {ζ : Sigs} {ι : IndSig} {s : Fin ι.nsorts} {cs : CtorSig ι.nsorts}
    {C C' : Ctor ζ ι s cs} (h : ctorEqB C C' = true) : C = C' := by
  obtain ⟨o, r, t⟩ := C
  obtain ⟨o', r', t'⟩ := C'
  simp only [ctorEqB, Bool.and_eq_true, allFin_iff] at h
  obtain ⟨⟨ho, hr⟩, ht⟩ := h
  cases (funext fun f => fieldEqB_sound (ho f) : o = o')
  cases (funext fun f => recFieldEqB_sound (hr f) : r = r')
  cases (funext fun i => eqE_sound (ht i) : t = t')
  rfl

def indEqB {ζ : Sigs} {ι : IndSig} (I I' : Inductive ζ ι) : Bool :=
  teleEqB I.params I'.params && (allFin _ fun s => teleEqB (I.indices s) (I'.indices s)) &&
    @decide (I.level = I'.level) (levelDecEqFast _ _) &&
    allFin _ fun s => allFin _ fun c => ctorEqB (I.ctors s c) (I'.ctors s c)

theorem indEqB_sound {ζ : Sigs} {ι : IndSig} {I I' : Inductive ζ ι} (h : indEqB I I' = true) :
    I = I' := by
  obtain ⟨p, ix, l, c⟩ := I
  obtain ⟨p', ix', l', c'⟩ := I'
  simp only [indEqB, Bool.and_eq_true, allFin_iff] at h
  obtain ⟨⟨⟨hp, hix⟩, hl⟩, hc⟩ := h
  cases teleEqB_sound _ _ hp
  cases (funext fun s => teleEqB_sound _ _ (hix s) : ix = ix')
  cases @of_decide_eq_true _ (levelDecEqFast _ _) hl
  cases (funext fun s => funext fun k => ctorEqB_sound (hc s k) : c = c')
  rfl

def entEqB {ζ : Sigs} : {σ : Sig} → Entry ζ σ → Entry ζ σ → Bool
  | _, .axiom t, .axiom t' => eqE t t'
  | _, .opaque t, .opaque t' => eqE t t'
  | _, .def t e, .def t' e' => eqE t t' && eqE e e'
  | _, .inductive I, .inductive I' => indEqB I I'
  | _, .quot η, .quot η' => decide (η = η')
  | _, _, _ => false

theorem entEqB_sound {ζ : Sigs} {σ : Sig} {en en' : Entry ζ σ} (h : entEqB en en' = true) :
    en = en' := by
  cases en <;> cases en' <;> simp only [entEqB, Bool.and_eq_true, decide_eq_true_eq] at h
  · cases eqE_sound h; rfl
  · cases eqE_sound h; rfl
  · cases eqE_sound h.1; cases eqE_sound h.2; rfl
  · cases indEqB_sound h; rfl
  · cases h; rfl

def envEqB : {ζ : Sigs} → Env ζ → Env ζ → Bool
  | _, .nil, .nil => true
  | _, .snoc E en, .snoc E' en' => envEqB E E' && entEqB en en'

theorem envEqB_sound {ζ : Sigs} (E : Env ζ) : ∀ E', envEqB E E' = true → E = E' := by
  induction E with
  | nil => intro E' _; cases E'; rfl
  | snoc E en ih =>
    intro E' h
    cases E' with
    | snoc E' en' =>
      simp only [envEqB, Bool.and_eq_true] at h
      cases ih _ h.1
      cases entEqB_sound h.2
      rfl

section Derive

attribute [local instance 20000] finFunDecEq

deriving instance DecidableEq for Metalean.CtorSig
deriving instance DecidableEq for Metalean.IndSig
deriving instance DecidableEq for Metalean.Sig
deriving instance DecidableEq for Metalean.Sigs
deriving instance DecidableEq for EraseProof.MBinding

end Derive

/-! ## The signature of a program

The literal's signature is not printed as a table: it is `sigsOf P.length P`, the fold of
`buildEnv` (`LcnfProof/ProgModel/EnvBuild.lean`) without its checks, which evaluates to the same
closures as the signature `buildEnv` computes (`sigOf d`, `natSig`, `.const kind ℓ`). The derived
comparisons cast along equalities of the signatures' functions (`IndSig.nctors`, …); the kernel
reduces those casts only when the two signatures are definitionally equal. -/

/-- The signature of one declaration, as `stepDecl` extends it. -/
def sigOfDecl : ConstantInfo → Sig
  | .axiomInfo v => .const .axiom v.levelParams.length
  | .defnInfo v => .const .def v.levelParams.length
  | .thmInfo v => .const .opaque v.levelParams.length
  | .opaqueInfo v => .const .opaque v.levelParams.length
  | _ => .quot

open EraseProof.ProgModel.Gen in
/-- The signature `buildEnv` builds for a program (`.nil` where it fails). -/
def sigsOf : (fuel : Nat) → List ConstantInfo → Sigs
  | _, [] => .nil
  | 0, _ :: _ => .nil
  | fuel + 1, .recInfo rv :: rest =>
    match splitCtors rest with
    | ⟨(cvs, .inductInfo iv :: P'), _⟩ =>
      if iv.name = ``Nat ∧ cvs.length = 2 then (sigsOf fuel P').snoc (.inductive natSig)
      else (sigsOf fuel P').snoc (.inductive (sigOf ⟨iv, cvs, rv⟩))
    | _ => .nil
  | fuel + 1, ci :: P' => (sigsOf fuel P').snoc (sigOfDecl ci)

/-- The signature without its `k` newest entries. -/
def dropSigs : Sigs → Nat → Sigs
  | ζ, 0 => ζ
  | .nil, _ + 1 => .nil
  | .snoc ζ _, k + 1 => dropSigs ζ k

/-- The newest entry of a signature. -/
def lastSig : Sigs → Sig
  | .snoc _ σ => σ
  | .nil => .quot

/-- The inductive signature of an entry. -/
def indOfSig : Sig → IndSig
  | .inductive ι => ι
  | _ => ⟨0, 0, 0, fun s => Fin.elim0 s, fun s => Fin.elim0 s, fun s => Fin.elim0 s⟩

/-- The names at which the checks of `k1EnvB` read the name table. -/
def qNames : List Name :=
  [``Nat, ``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true, ``Nat.add, ``Nat.sub,
    ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.pow, ``Nat.gcd, ``Nat.land, ``Nat.lor, ``Nat.xor,
    ``Nat.shiftLeft, ``Nat.shiftRight, ``Nat.log2, ``Nat.beq, ``Nat.ble, ``Nat.pred,
    ``Nat.div.go, ``Nat.modCore, ``Nat.modCore.go, ``Nat.div_rec_fuel_lemma, ``Nat.lt_succ_self,
    ``Bool.Reflects, ``Bool.casesOn, ``Decidable.decide, ``Decidable.reflects_decide, ``Eq,
    ``LE.le, ``LT.lt, ``PSigma, ``WellFounded.Nat.eager, ``WellFounded.Nat.fix.go,
    ``instDecidableEqBool, ``instDecidableEqNat, ``instLENat, ``instLTNat]

/-- The data of a generated front program as a literal: the signature, the Metalean environment
and a name table as an association list. -/
structure Lit where
  ζ : Sigs
  E : Env ζ
  tab : List (Name × Option (MBinding ζ))

/-- The comparison of a computed literal `L'` with a printed one `L`: the signatures by
`DecidableEq` (definitionally equal when `L` is printed over `sigsOf`), then the environments by
`envEqB` and the tables by `DecidableEq`. -/
def litMatch (L' L : Lit) : Bool :=
  if h : L.ζ = L'.ζ then envEqB L'.E (h ▸ L.E) && decide (L'.tab = h ▸ L.tab) else false

theorem litMatch_sound {L' L : Lit} (h : litMatch L' L = true) : L' = L := by
  obtain ⟨ζ', E', t'⟩ := L'
  obtain ⟨ζ, E, t⟩ := L
  simp only [litMatch] at h
  split at h
  · rename_i hz
    subst hz
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases envEqB_sound _ _ h.1
    cases h.2
    rfl
  · cases h

/-- The literal data of a generated front program. -/
def litOf {s : FrontSrc} (r : FrontOK s) : Lit :=
  ⟨r.1.ζ, r.1.E, qNames.map fun c => (c, r.1.B c)⟩

/-- `frontGen` followed by `litOf`. -/
def litGen (k tk : Nat) (s : FrontSrc) : Option Lit :=
  match frontGen k tk s with
  | .ok r => some (litOf r)
  | .error _ => none

/-- `frontGen`'s name table, transported to the signature of `L` (none on a mismatch). -/
def fbB (k tk : Nat) (s : FrontSrc) (L : Lit) : Binds L.ζ := fun n =>
  match frontGen k tk s with
  | .ok r => if h : r.1.ζ = L.ζ then (h ▸ r.1.B) n else none
  | .error _ => none

/-- The name table of a literal: the association list, else `fbB`. -/
def Lit.B (k tk : Nat) (s : FrontSrc) (L : Lit) : Binds L.ζ := fun n =>
  match L.tab.lookup n with
  | some b => b
  | none => fbB k tk s L n

/-- **`k1EnvB` on a literal.** -/
def k1EnvL (k : Nat) (s : FrontSrc) (L : Lit) (B : Binds L.ζ) (hwf : EnvWF L.E) : Bool :=
  machineSigmaB s.view s.cfg s.P && natBindsB B && boolBindsB B && boolNPB L.E B &&
    kernelOpsB k L.E hwf B && foChecksB k L.E hwf B

/-- **Run 1**: `litGen k tk s = some L` from the kernel's run of `litMatch` on `litGen`. -/
theorem litGen_of_match {k tk : Nat} {s : FrontSrc} {L : Lit}
    (h : (litGen k tk s).map (litMatch · L) = some true) : litGen k tk s = some L := by
  obtain ⟨L', hL', hm⟩ := Option.map_eq_some_iff.mp h
  rw [hL', litMatch_sound hm]

theorem litGen_ok {k tk : Nat} {s : FrontSrc} {L : Lit} (h : litGen k tk s = some L) :
    ∃ r : FrontOK s, frontGen k tk s = .ok r ∧ litOf r = L := by
  unfold litGen at h
  split at h
  · rename_i r hr
    exact ⟨r, hr, Option.some.inj h⟩
  · cases h

/-- The well-formedness of a literal's environment, from the run `litGen k tk s = some L`. -/
theorem hwfOf {k tk : Nat} {s : FrontSrc} {L : Lit} (h : litGen k tk s = some L) : EnvWF L.E := by
  obtain ⟨r, -, rfl⟩ := litGen_ok h
  exact r.2.2.2.2.2.2.hwf

theorem lookup_map_pair {ζ : Sigs} (B : Binds ζ) :
    ∀ (l : List Name) (n : Name) (b : Option (MBinding ζ)),
      (l.map fun c => (c, B c)).lookup n = some b → b = B n
  | [], _, _, h => by cases h
  | c :: l, n, b, h => by
    simp only [List.map_cons, List.lookup_cons] at h
    split at h
    · rename_i hc
      have : n = c := beq_iff_eq.mp hc
      subst this
      exact (Option.some.inj h).symm
    · exact lookup_map_pair B l n b h

/-- The name table of `litOf r` is `r`'s. -/
theorem litOf_B {k tk : Nat} {s : FrontSrc} {r : FrontOK s} (hr : frontGen k tk s = .ok r) :
    (litOf r).B k tk s = r.1.B := by
  funext n
  unfold Lit.B
  split
  · rename_i b hb
    exact lookup_map_pair r.1.B qNames n b hb
  · unfold fbB
    rw [hr]
    simp [litOf]

/-- **The split run**: `k1EnvCheck` from the run of `litGen` and the run of `k1EnvL` on its
literal. -/
theorem k1EnvCheck_of_lit {k tk k' : Nat} {s : FrontSrc} {L : Lit}
    (h1 : litGen k tk s = some L) (h2 : k1EnvL k' s L (L.B k tk s) (hwfOf h1) = true) :
    k1EnvCheck k tk k' s = true := by
  obtain ⟨r, hr, rfl⟩ := litGen_ok h1
  rw [litOf_B hr] at h2
  unfold k1EnvCheck
  rw [hr]
  show k1EnvB k' r = true
  obtain ⟨hP, hv, hc, -⟩ := r.2
  unfold k1EnvL at h2
  unfold k1EnvB
  rw [hP, hv, hc]
  exact h2

end Middle.FrontProg.EnvLit
