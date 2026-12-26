import Middle.Feat.PrimEq.TabLit

/-!
# A table compared with its environment without weakening

`tabOk` (`TabLit.lean`) weakens an entry to the full signature and compares; over 275 declarations this takes
3 to 12 s for each entry in the kernel. `eqX` compares a term over `ζ₁` with a term over `ζ₂` by the positions
of the heads, which weakening does not change: `eqX e e'` is `eqE (e.map pre) e'`. `tabX` walks through the
environment and the table together.

Counterpart: none (an implementation device for kernel evaluation).
-/

open Metalean CategoryTheory
open Middle.FrontProg.EnvLit

namespace Middle.Prim.Eq.TX

variable {ζ₁ ζ₂ : Sigs}

theorem position_map {σ : Sig} (pre : ζ₁ ⟶ ζ₂) (η : Head ζ₁ σ) : (η.map pre).position = η.position := by
  induction pre with
  | refl => rfl
  | step rest ih => exact ih

/-- `eqE` for terms over two signatures. -/
def eqX {ℓ : Nat} : {n : Nat} → Metalean.Expr ζ₁ ℓ n → Metalean.Expr ζ₂ ℓ n → Bool
  | _, .var x, .var y => x.val == y.val
  | _, .sort l, .sort l' => @decide (l = l') (levelDecEqFast l l')
  | _, .const η ls, .const η' ls' => η.position == η'.position && lvTab ls ls'
  | _, @Metalean.Expr.ind _ _ _ ι η s ls ps is, @Metalean.Expr.ind _ _ _ ι' η' s' ls' ps' is' =>
    η.position == η'.position && s.val == s'.val && lvTab ls ls' &&
      (if h : ι.nparams = ι'.nparams then allFin _ fun i => eqX (ps i) (ps' (Fin.cast h i))
        else false) &&
      (if h : ι.nindices s = ι'.nindices s' then allFin _ fun i => eqX (is i) (is' (Fin.cast h i))
        else false)
  | _, @Metalean.Expr.ctor _ _ _ ι η s c ls ps fds rfs,
      @Metalean.Expr.ctor _ _ _ ι' η' s' c' ls' ps' fds' rfs' =>
    η.position == η'.position && s.val == s'.val && c.val == c'.val && lvTab ls ls' &&
      (if h : ι.nparams = ι'.nparams then allFin _ fun i => eqX (ps i) (ps' (Fin.cast h i))
        else false) &&
      (if h : (ι.ctors s c).nfields = (ι'.ctors s' c').nfields then
        allFin _ fun i => eqX (fds i) (fds' (Fin.cast h i)) else false) &&
      (if h : (ι.ctors s c).nrecFields = (ι'.ctors s' c').nrecFields then
        allFin _ fun i => eqX (rfs i) (rfs' (Fin.cast h i)) else false)
  | _, @Metalean.Expr.recr _ _ _ ι η s ls l ps ms mins is maj,
      @Metalean.Expr.recr _ _ _ ι' η' s' ls' l' ps' ms' mins' is' maj' =>
    η.position == η'.position && s.val == s'.val && lvTab ls ls' &&
      @decide (l = l') (levelDecEqFast l l') &&
      (if h : ι.nparams = ι'.nparams then allFin _ fun i => eqX (ps i) (ps' (Fin.cast h i))
        else false) &&
      (if h : ι.nsorts = ι'.nsorts then
        (allFin _ fun i => eqX (ms i) (ms' (Fin.cast h i))) &&
          allFin _ fun t =>
            if h₂ : ι.nctors t = ι'.nctors (Fin.cast h t) then
              allFin _ fun c => eqX (mins t c) (mins' (Fin.cast h t) (Fin.cast h₂ c))
            else false
        else false) &&
      (if h : ι.nindices s = ι'.nindices s' then allFin _ fun i => eqX (is i) (is' (Fin.cast h i))
        else false) &&
      eqX maj maj'
  | _, .quot η l a r, .quot η' l' a' r' =>
    η.position == η'.position && @decide (l = l') (levelDecEqFast l l') && eqX a a' && eqX r r'
  | _, .quotMk η l a r x, .quotMk η' l' a' r' x' =>
    η.position == η'.position && @decide (l = l') (levelDecEqFast l l') && eqX a a' &&
      eqX r r' && eqX x x'
  | _, .quotLift η l₁ l₂ a r β f h x, .quotLift η' l₁' l₂' a' r' β' f' h' x' =>
    η.position == η'.position && @decide (l₁ = l₁') (levelDecEqFast l₁ l₁') &&
      @decide (l₂ = l₂') (levelDecEqFast l₂ l₂') && eqX a a' && eqX r r' && eqX β β' &&
      eqX f f' && eqX h h' && eqX x x'
  | _, .quotInd η l a r β f x, .quotInd η' l' a' r' β' f' x' =>
    η.position == η'.position && @decide (l = l') (levelDecEqFast l l') && eqX a a' &&
      eqX r r' && eqX β β' && eqX f f' && eqX x x'
  | _, .app a b, .app a' b' => eqX a a' && eqX b b'
  | _, .lam a b, .lam a' b' => eqX a a' && eqX b b'
  | _, .forallE a b, .forallE a' b' => eqX a a' && eqX b b'
  | _, .letE a b c, .letE a' b' c' => eqX a a' && eqX b b' && eqX c c'
  | _, _, _ => false

theorem eqX_eq (pre : ζ₁ ⟶ ζ₂) {ℓ n : Nat} (e : Metalean.Expr ζ₁ ℓ n) :
    ∀ e' : Metalean.Expr ζ₂ ℓ n, eqX e e' = Middle.FrontProg.EnvLit.eqE (e.map pre) e' := by
  induction e <;> intro e' <;> cases e' <;>
    simp_all only [Metalean.Expr.map, eqX, Middle.FrontProg.EnvLit.eqE, position_map]

def teleX {ℓ a : Nat} : {b : Nat} →
    Tele (Metalean.Expr ζ₁ ℓ) a b → Tele (Metalean.Expr ζ₂ ℓ) a b → Bool
  | _, .nil, .nil => true
  | _, .snoc t x, .snoc t' x' => teleX t t' && eqX x x'
  | _, _, _ => false

theorem teleX_eq (pre : ζ₁ ⟶ ζ₂) {ℓ a b : Nat} (t : Tele (Metalean.Expr ζ₁ ℓ) a b) :
    ∀ t', teleX t t' = teleEqB (Ctx.map pre t) t' := by
  induction t with
  | nil => intro t'; cases t' <;> rfl
  | snoc t x ih =>
    intro t'
    cases t' with
    | nil => rfl
    | snoc t' x' =>
      change (teleX t t' && eqX x x') = (teleEqB (Ctx.map pre t) t' && Middle.FrontProg.EnvLit.eqE (x.map pre) x')
      rw [ih, eqX_eq pre]

def ctorX {ι : IndSig} {s : Fin ι.nsorts} {cs : CtorSig ι.nsorts}
    (C : Ctor ζ₁ ι s cs) (C' : Ctor ζ₂ ι s cs) : Bool :=
  (allFin _ fun f => eqX (C.ordinary f).type (C'.ordinary f).type &&
      @decide ((C.ordinary f).level = (C'.ordinary f).level) (levelDecEqFast _ _)) &&
    (allFin _ fun f => teleX (C.recursive f).tele (C'.recursive f).tele &&
      allFin _ fun i => eqX ((C.recursive f).indices i) ((C'.recursive f).indices i)) &&
    allFin _ fun i => eqX (C.targetIndices i) (C'.targetIndices i)

theorem ctorX_eq (pre : ζ₁ ⟶ ζ₂) {ι : IndSig} {s : Fin ι.nsorts} {cs : CtorSig ι.nsorts}
    (C : Ctor ζ₁ ι s cs) (C' : Ctor ζ₂ ι s cs) : ctorX C C' = ctorEqB (C.map pre) C' := by
  simp only [ctorX, eqX_eq pre, teleX_eq pre]
  rfl

def indX {ι : IndSig} (I : Inductive ζ₁ ι) (I' : Inductive ζ₂ ι) : Bool :=
  teleX I.params I'.params && (allFin _ fun s => teleX (I.indices s) (I'.indices s)) &&
    @decide (I.level = I'.level) (levelDecEqFast _ _) &&
    allFin _ fun s => allFin _ fun c => ctorX (I.ctors s c) (I'.ctors s c)

theorem indX_eq (pre : ζ₁ ⟶ ζ₂) {ι : IndSig} (I : Inductive ζ₁ ι) (I' : Inductive ζ₂ ι) :
    indX I I' = indEqB (I.map pre) I' := by
  simp only [indX, ctorX_eq pre, teleX_eq pre]
  rfl

/-- `entEqB` for entries over two signatures. -/
def entX : {σ : Sig} → Entry ζ₁ σ → Entry ζ₂ σ → Bool
  | _, .axiom t, .axiom t' => eqX t t'
  | _, .opaque t, .opaque t' => eqX t t'
  | _, .def t e, .def t' e' => eqX t t' && eqX e e'
  | _, .inductive I, .inductive I' => indX I I'
  | _, .quot η, .quot η' => η.position == η'.position
  | _, _, _ => false

theorem entX_sound (pre : ζ₁ ⟶ ζ₂) {σ : Sig} {en : Entry ζ₁ σ} {en' : Entry ζ₂ σ} (h : entX en en' = true) :
    en.map pre = en' := by
  cases en <;> cases en' <;> simp only [entX, Bool.and_eq_true] at h
  · rw [eqX_eq pre] at h; cases Middle.FrontProg.EnvLit.eqE_sound h; rfl
  · rw [eqX_eq pre] at h; cases Middle.FrontProg.EnvLit.eqE_sound h; rfl
  · rw [eqX_eq pre, eqX_eq pre] at h; cases Middle.FrontProg.EnvLit.eqE_sound h.1; cases Middle.FrontProg.EnvLit.eqE_sound h.2; rfl
  · rw [indX_eq pre] at h; cases indEqB_sound h; rfl
  · rename_i η η'
    have h := beq_iff_eq.mp h
    rw [← position_map pre] at h
    cases head_eq_of_position h
    rfl

end Middle.Prim.Eq.TX

namespace Middle.Prim.Eq.PF
open TX
open EraseProof.ProgModel (hidx)

/-- The table along an environment, compared from the newest entry (number `i`), for the numbers in
`lo ≤ i < hi`. -/
def tabGo {ζ₀ : Sigs} (lo hi : Nat) : {ζ : Sigs} → Env ζ → TbL ζ₀ ζ → Nat → Bool
  | _, .nil, _, _ => true
  | _, .snoc E en, t, i =>
    (match t.2 with
      | none => true
      | some e => !(Nat.ble lo i && Nat.blt i hi) || entX en e) && tabGo lo hi E t.1 (i + 1)

/-- The entries of `t` with the numbers `lo ≤ i < hi` are those of `E`, without weakening. -/
def tabX {ζ : Sigs} (E : Env ζ) (t : TbT ζ) (lo hi : Nat) : Bool := tabGo lo hi E t.t 0

theorem tabGo_sound {ζ₀ : Sigs} {lo hi : Nat} : {ζ : Sigs} → (E : Env ζ) → (t : TbL ζ₀ ζ) → (i : Nat) →
    (pre : ζ ⟶ ζ₀) → tabGo lo hi E t i = true → ∀ {σ : Sig} (η : Head ζ σ) {e : Entry ζ₀ σ}, t.get η = some e →
    lo ≤ i + hidx η → i + hidx η < hi → (E.get η).map pre = e
  | _, .snoc E en, t, i, pre, h, _, .here, e, he, h1, h2 => by
    simp only [tabGo, Bool.and_eq_true] at h
    have h := h.1
    change t.2 = some e at he
    rw [he] at h
    have h1' : Nat.ble lo i = true := Nat.ble_eq.mpr h1
    have h2' : Nat.blt i hi = true := Nat.ble_eq.mpr h2
    simp only [h1', h2', Bool.and_self, Bool.not_true, Bool.false_or] at h
    have := entX_sound ((Sigs.Prefix.step .refl : _ ⟶ _) ≫ pre) h
    rw [← this]
    exact ((Entry.functor _).map_comp_apply _ pre en).symm
  | _, .snoc E en, t, i, pre, h, _, .there η, e, he, h1, h2 => by
    simp only [tabGo, Bool.and_eq_true] at h
    have := tabGo_sound E t.1 (i + 1) ((Sigs.Prefix.step .refl : _ ⟶ _) ≫ pre) h.2 η he
      (by simp only [hidx] at h1; omega) (by simp only [hidx] at h2; omega)
    rw [← this]
    exact ((Entry.functor _).map_comp_apply _ pre _).symm

/-- **A table that is checked in parts is the table of the environment.** `ps`: the bounds of the parts. -/
theorem Tab.lit_eqX {ζ : Sigs} {E : Env ζ} {t : TbT ζ}
    (h : ∀ i : Nat, ∃ lo hi, lo ≤ i ∧ (i < hi ∨ ζ.length ≤ i) ∧ tabX E t lo hi = true)
    (hs : ∀ {σ : Sig} (η : Head ζ σ), hidx η < ζ.length) : Tab.lit E t = Tab.std E := by
  have h : ∀ {σ : Sig} (η : Head ζ σ), (t.get η).getD (E.getImpl η) = E.getImpl η := by
    intro σ η
    cases ht : t.get η with
    | none => rfl
    | some e =>
      obtain ⟨lo, hi, h1, h2, h3⟩ := h (hidx η)
      have h2 : hidx η < hi := h2.resolve_right (Nat.not_le.mpr (hs η))
      have h4 := tabGo_sound E t.t 0 (𝟙 ζ) h3 η ht (by omega) (by omega)
      have h5 : (E.get η).map (𝟙 ζ) = E.get η := (Entry.functor σ).map_id_apply _ _
      rw [h5, Env.get_eq_getImpl] at h4
      exact h4.symm
  rw [← Tab.one_eq]
  unfold Tab.lit Tab.one
  simp only [h]

/-- No declaration is beyond the end of the signature. -/
theorem hidx_lt {ζ : Sigs} {σ : Sig} (η : Head ζ σ) : hidx η < ζ.length := by
  induction η with
  | here => exact Nat.succ_pos _
  | there η ih => exact Nat.succ_lt_succ ih

/-- The signature has at most `n` declarations. -/
def lenB (ζ : Sigs) (n : Nat) : Bool := Nat.ble ζ.length n

/-- A table checked in one part. -/
theorem Tab.lit_eqX1 {ζ : Sigs} {E : Env ζ} {t : TbT ζ} {n : Nat} (h : tabX E t 0 n = true)
    (hn : lenB ζ n = true) : Tab.lit E t = Tab.std E :=
  Tab.lit_eqX (fun i => ⟨0, n, Nat.zero_le _,
    (Nat.lt_or_ge i n).imp_right fun h => Nat.le_trans (Nat.le_of_ble_eq_true hn) h, h⟩) hidx_lt

end Middle.Prim.Eq.PF
