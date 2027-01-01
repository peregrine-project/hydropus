import EraseProof.MachineEnv.EnvQuot

/-!
# Comparisons of Metalean environments that Lean's kernel evaluates

Metalean's `Inductive.decEq?` and `Expr.decEq?` normalize levels by well-founded recursion, and cast along equations of
signatures; the kernel does not reduce the first. Here levels are first compared by their representatives, heads by their
positions, and tables on `Fin k` by recursion on `k`; the only casts are along equations of numbers.

`eqE` … `entEqB` and their proofs are those of `Middle/FrontProg/EnvLit/Basic.lean`; `Middle` is no target of this package.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.EnvEq

open Metalean
open EraseProof

/-! ## Tables, levels and heads -/

/-- `∀ i : Fin k, p i` by recursion on `k`. -/
def allFin : (k : Nat) → (Fin k → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p 0 && allFin k fun i => p i.succ

theorem allFin_iff : ∀ {k : Nat} {p : Fin k → Bool}, allFin k p = true ↔ ∀ i, p i = true
  | 0, p => by simp [allFin]
  | k + 1, p => by
    simp only [allFin, Bool.and_eq_true, allFin_iff]
    exact ⟨fun ⟨h0, hs⟩ i => Fin.cases h0 hs i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

/-- Equality of levels: equal representatives, else `≈`. -/
@[instance_reducible]
def levelDecEqFast {ℓ : Nat} : DecidableEq (Metalean.Level ℓ) := fun u v =>
  Quotient.recOnSubsingleton₂ u v fun a b =>
    if h : a = b then isTrue (congrArg _ h)
    else decidable_of_iff (a ≈ b) ⟨Quotient.sound, Quotient.exact⟩

def lvB {ℓ : Nat} (l l' : Metalean.Level ℓ) : Bool := @decide (l = l') (levelDecEqFast l l')

theorem lvB_sound {ℓ : Nat} {l l' : Metalean.Level ℓ} (h : lvB l l' = true) : l = l' :=
  @of_decide_eq_true _ (levelDecEqFast _ _) h

/-- Two tables, pointwise. -/
def tabB {α : Type} (r : α → α → Bool) {k k' : Nat} (f : Fin k → α) (g : Fin k' → α) : Bool :=
  if h : k = k' then allFin k fun i => r (f i) (g (Fin.cast h i)) else false

theorem tabB_sound {α : Type} {r : α → α → Bool} {k : Nat} {f g : Fin k → α} (ih : ∀ i y, r (f i) y = true → f i = y)
    (h : tabB r f g = true) : f = g := by
  simp only [tabB, dite_true, allFin_iff, Fin.cast_eq_self] at h
  exact funext fun i => ih i _ (h i)

theorem head_eq_of_position {ζ : Sigs} {σ₁ σ₂ : Sig} {η₁ : Head ζ σ₁} {η₂ : Head ζ σ₂}
    (h : η₁.position = η₂.position) : (⟨σ₁, η₁⟩ : Σ σ, Head ζ σ) = ⟨σ₂, η₂⟩ := by
  have h1 := Sigs.lookup_position η₁
  have h2 := Sigs.lookup_position η₂
  rw [h] at h1
  rw [h1] at h2
  exact Option.some.inj h2

/-! ## Terms -/

/-- **Equality of terms of one type.** -/
def eqE {ζ : Sigs} {ℓ : Nat} : {n : Nat} → Metalean.Expr ζ ℓ n → Metalean.Expr ζ ℓ n → Bool
  | _, .var x, .var y => x.val == y.val
  | _, .sort l, .sort l' => lvB l l'
  | _, .const η ls, .const η' ls' => η.position == η'.position && tabB lvB ls ls'
  | _, @Metalean.Expr.ind _ _ _ ι η s ls ps is, @Metalean.Expr.ind _ _ _ ι' η' s' ls' ps' is' =>
    η.position == η'.position && s.val == s'.val && tabB lvB ls ls' &&
      (if h : ι.nparams = ι'.nparams then allFin _ fun i => eqE (ps i) (ps' (Fin.cast h i)) else false) &&
      (if h : ι.nindices s = ι'.nindices s' then allFin _ fun i => eqE (is i) (is' (Fin.cast h i)) else false)
  | _, @Metalean.Expr.ctor _ _ _ ι η s c ls ps fds rfs, @Metalean.Expr.ctor _ _ _ ι' η' s' c' ls' ps' fds' rfs' =>
    η.position == η'.position && s.val == s'.val && c.val == c'.val && tabB lvB ls ls' &&
      (if h : ι.nparams = ι'.nparams then allFin _ fun i => eqE (ps i) (ps' (Fin.cast h i)) else false) &&
      (if h : (ι.ctors s c).nfields = (ι'.ctors s' c').nfields then
        allFin _ fun i => eqE (fds i) (fds' (Fin.cast h i)) else false) &&
      (if h : (ι.ctors s c).nrecFields = (ι'.ctors s' c').nrecFields then
        allFin _ fun i => eqE (rfs i) (rfs' (Fin.cast h i)) else false)
  | _, @Metalean.Expr.recr _ _ _ ι η s ls l ps ms mins is maj, @Metalean.Expr.recr _ _ _ ι' η' s' ls' l' ps' ms' mins' is' maj' =>
    η.position == η'.position && s.val == s'.val && tabB lvB ls ls' && lvB l l' &&
      (if h : ι.nparams = ι'.nparams then allFin _ fun i => eqE (ps i) (ps' (Fin.cast h i)) else false) &&
      (if h : ι.nsorts = ι'.nsorts then
        (allFin _ fun i => eqE (ms i) (ms' (Fin.cast h i))) &&
          allFin _ fun t =>
            if h₂ : ι.nctors t = ι'.nctors (Fin.cast h t) then
              allFin _ fun c => eqE (mins t c) (mins' (Fin.cast h t) (Fin.cast h₂ c))
            else false
        else false) &&
      (if h : ι.nindices s = ι'.nindices s' then allFin _ fun i => eqE (is i) (is' (Fin.cast h i)) else false) &&
      eqE maj maj'
  | _, .quot η l a r, .quot η' l' a' r' => η.position == η'.position && lvB l l' && eqE a a' && eqE r r'
  | _, .quotMk η l a r x, .quotMk η' l' a' r' x' =>
    η.position == η'.position && lvB l l' && eqE a a' && eqE r r' && eqE x x'
  | _, .quotLift η l₁ l₂ a r β f h x, .quotLift η' l₁' l₂' a' r' β' f' h' x' =>
    η.position == η'.position && lvB l₁ l₁' && lvB l₂ l₂' && eqE a a' && eqE r r' && eqE β β' && eqE f f' && eqE h h' && eqE x x'
  | _, .quotInd η l a r β f x, .quotInd η' l' a' r' β' f' x' =>
    η.position == η'.position && lvB l l' && eqE a a' && eqE r r' && eqE β β' && eqE f f' && eqE x x'
  | _, .app a b, .app a' b' => eqE a a' && eqE b b'
  | _, .lam a b, .lam a' b' => eqE a a' && eqE b b'
  | _, .forallE a b, .forallE a' b' => eqE a a' && eqE b b'
  | _, .letE a b c, .letE a' b' c' => eqE a a' && eqE b b' && eqE c c'
  | _, _, _ => false

theorem eqE_sound {ζ : Sigs} {ℓ : Nat} {n : Nat} {e : Metalean.Expr ζ ℓ n} :
    ∀ {e' : Metalean.Expr ζ ℓ n}, eqE e e' = true → e = e' := by
  induction e with
  | var x =>
    intro e' h
    cases e' <;> simp only [eqE, beq_iff_eq, Bool.false_eq_true] at h
    exact congrArg _ (Fin.ext h)
  | sort l =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    exact congrArg _ (lvB_sound h)
  | const η ls =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hη, hls⟩ := h
    cases head_eq_of_position hη
    cases tabB_sound (fun _ _ => lvB_sound) hls
    rfl
  | ind η s ls ps is ihps ihis =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hη, hs⟩, hls⟩, hps⟩, his⟩ := h
    cases head_eq_of_position hη
    cases Fin.ext hs
    cases tabB_sound (fun _ _ => lvB_sound) hls
    cases tabB_sound (r := eqE) (fun i _ => ihps i) hps
    cases tabB_sound (r := eqE) (fun i _ => ihis i) his
    rfl
  | ctor η s c ls ps fds rfs ihps ihfds ihrfs =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hη, hs⟩, hc⟩, hls⟩, hps⟩, hfds⟩, hrfs⟩ := h
    cases head_eq_of_position hη
    cases Fin.ext hs
    cases Fin.ext hc
    cases tabB_sound (fun _ _ => lvB_sound) hls
    cases tabB_sound (r := eqE) (fun i _ => ihps i) hps
    cases tabB_sound (r := eqE) (fun i _ => ihfds i) hfds
    cases tabB_sound (r := eqE) (fun i _ => ihrfs i) hrfs
    rfl
  | recr η s ls l ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    rename_i η' s' ls' l' ps' ms' mins' is' maj'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hη, hs⟩, hls⟩, hl⟩, hps⟩, hsorts⟩, his⟩, hmaj⟩ := h
    cases head_eq_of_position hη
    cases Fin.ext hs
    cases tabB_sound (fun _ _ => lvB_sound) hls
    cases lvB_sound hl
    cases tabB_sound (r := eqE) (fun i _ => ihps i) hps
    cases tabB_sound (r := eqE) (fun i _ => ihis i) his
    cases ihmaj hmaj
    simp only [dite_true, Bool.and_eq_true, allFin_iff, Fin.cast_eq_self] at hsorts
    obtain ⟨hms, hmins⟩ := hsorts
    have e1 : ms = ms' := funext fun i => ihms i (hms i)
    have e2 : mins = mins' := funext fun t => funext fun c => ihmins t c (hmins t c)
    cases e1
    cases e2
    rfl
  | quot η l a r iha ihr =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hη, hl⟩, ha⟩, hr⟩ := h
    cases head_eq_of_position hη
    cases lvB_sound hl; cases iha ha; cases ihr hr
    rfl
  | quotMk η l a r x iha ihr ihx =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hη, hl⟩, ha⟩, hr⟩, hx⟩ := h
    cases head_eq_of_position hη
    cases lvB_sound hl; cases iha ha; cases ihr hr; cases ihx hx
    rfl
  | quotLift η l₁ l₂ a r β f hh x iha ihr ihβ ihf ihh ihx =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hη, hl₁⟩, hl₂⟩, ha⟩, hr⟩, hβ⟩, hf⟩, hhh⟩, hx⟩ := h
    cases head_eq_of_position hη
    cases lvB_sound hl₁; cases lvB_sound hl₂; cases iha ha; cases ihr hr; cases ihβ hβ; cases ihf hf; cases ihh hhh; cases ihx hx
    rfl
  | quotInd η l a r β f x iha ihr ihβ ihf ihx =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hη, hl⟩, ha⟩, hr⟩, hβ⟩, hf⟩, hx⟩ := h
    cases head_eq_of_position hη
    cases lvB_sound hl; cases iha ha; cases ihr hr; cases ihβ hβ; cases ihf hf; cases ihx hx
    rfl
  | app a b iha ihb | lam a b iha ihb | forallE a b iha ihb =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true] at h
    cases iha h.1; cases ihb h.2
    rfl
  | letE a b c iha ihb ihc =>
    intro e' h
    cases e' <;> simp only [eqE, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true] at h
    cases iha h.1.1; cases ihb h.1.2; cases ihc h.2
    rfl

/-! ## Blocks and entries -/

def teleEqB {ζ : Sigs} {ℓ a : Nat} : {b : Nat} → Tele (Metalean.Expr ζ ℓ) a b → Tele (Metalean.Expr ζ ℓ) a b → Bool
  | _, .nil, .nil => true
  | _, .snoc t x, .snoc t' x' => teleEqB t t' && eqE x x'
  | _, _, _ => false

theorem teleEqB_sound {ζ : Sigs} {ℓ a b : Nat} (t : Tele (Metalean.Expr ζ ℓ) a b) : ∀ t', teleEqB t t' = true → t = t' := by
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

def fieldEqB {ζ : Sigs} {ι : IndSig} {nf : Nat} (F F' : Field ζ ι nf) : Bool := eqE F.type F'.type && lvB F.level F'.level

theorem fieldEqB_sound {ζ : Sigs} {ι : IndSig} {nf : Nat} {F F' : Field ζ ι nf} (h : fieldEqB F F' = true) : F = F' := by
  obtain ⟨t, l⟩ := F
  obtain ⟨t', l'⟩ := F'
  simp only [fieldEqB, Bool.and_eq_true] at h
  cases eqE_sound h.1
  cases lvB_sound h.2
  rfl

def recFieldEqB {ζ : Sigs} {ι : IndSig} {nf ar : Nat} {tg : Fin ι.nsorts} (R R' : RecField ζ ι nf ar tg) : Bool :=
  teleEqB R.tele R'.tele && allFin _ fun i => eqE (R.indices i) (R'.indices i)

theorem recFieldEqB_sound {ζ : Sigs} {ι : IndSig} {nf ar : Nat} {tg : Fin ι.nsorts} {R R' : RecField ζ ι nf ar tg}
    (h : recFieldEqB R R' = true) : R = R' := by
  obtain ⟨t, is⟩ := R
  obtain ⟨t', is'⟩ := R'
  simp only [recFieldEqB, Bool.and_eq_true, allFin_iff] at h
  cases teleEqB_sound _ _ h.1
  cases (funext fun i => eqE_sound (h.2 i) : is = is')
  rfl

def ctorEqB {ζ : Sigs} {ι : IndSig} {s : Fin ι.nsorts} {cs : CtorSig ι.nsorts} (C C' : Ctor ζ ι s cs) : Bool :=
  (allFin _ fun f => fieldEqB (C.ordinary f) (C'.ordinary f)) &&
    (allFin _ fun f => recFieldEqB (C.recursive f) (C'.recursive f)) &&
    allFin _ fun i => eqE (C.targetIndices i) (C'.targetIndices i)

theorem ctorEqB_sound {ζ : Sigs} {ι : IndSig} {s : Fin ι.nsorts} {cs : CtorSig ι.nsorts} {C C' : Ctor ζ ι s cs}
    (h : ctorEqB C C' = true) : C = C' := by
  obtain ⟨o, r, t⟩ := C
  obtain ⟨o', r', t'⟩ := C'
  simp only [ctorEqB, Bool.and_eq_true, allFin_iff] at h
  obtain ⟨⟨ho, hr⟩, ht⟩ := h
  cases (funext fun f => fieldEqB_sound (ho f) : o = o')
  cases (funext fun f => recFieldEqB_sound (hr f) : r = r')
  cases (funext fun i => eqE_sound (ht i) : t = t')
  rfl

def indEqB {ζ : Sigs} {ι : IndSig} (I I' : Inductive ζ ι) : Bool :=
  teleEqB I.params I'.params && (allFin _ fun s => teleEqB (I.indices s) (I'.indices s)) && lvB I.level I'.level &&
    allFin _ fun s => allFin _ fun c => ctorEqB (I.ctors s c) (I'.ctors s c)

theorem indEqB_sound {ζ : Sigs} {ι : IndSig} {I I' : Inductive ζ ι} (h : indEqB I I' = true) : I = I' := by
  obtain ⟨p, ix, l, c⟩ := I
  obtain ⟨p', ix', l', c'⟩ := I'
  simp only [indEqB, Bool.and_eq_true, allFin_iff] at h
  obtain ⟨⟨⟨hp, hix⟩, hl⟩, hc⟩ := h
  cases teleEqB_sound _ _ hp
  cases (funext fun s => teleEqB_sound _ _ (hix s) : ix = ix')
  cases lvB_sound hl
  cases (funext fun s => funext fun k => ctorEqB_sound (hc s k) : c = c')
  rfl

def entEqB {ζ : Sigs} : {σ : Sig} → Entry ζ σ → Entry ζ σ → Bool
  | _, .axiom t, .axiom t' => eqE t t'
  | _, .opaque t, .opaque t' => eqE t t'
  | _, .def t e, .def t' e' => eqE t t' && eqE e e'
  | _, .inductive I, .inductive I' => indEqB I I'
  | _, .quot η, .quot η' => η.position == η'.position
  | _, _, _ => false

theorem entEqB_sound {ζ : Sigs} {σ : Sig} {en en' : Entry ζ σ} (h : entEqB en en' = true) : en = en' := by
  cases en <;> cases en' <;> simp only [entEqB, Bool.and_eq_true, beq_iff_eq] at h
  · cases eqE_sound h; rfl
  · cases eqE_sound h; rfl
  · cases eqE_sound h.1; cases eqE_sound h.2; rfl
  · cases indEqB_sound h; rfl
  · cases head_eq_of_position h; rfl

end NaturalModel.E4.Gen.EnvEq

/-! ## The quotient constants -/

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (Env Sigs EnvWF)
open EraseProof.ProgModel.Gen

variable {ζ : Sigs}

/-- `eqHead?` with the comparison `indEqB`. -/
def eqHeadE? (E : Env ζ) (B : Binds ζ) :
    Option {η : Metalean.Head ζ (.inductive Metalean.Eq.sig) // B ``Eq = some (.ind η 0) ∧ (E.get η).block = Metalean.Eq.block} :=
  match h : B ``Eq with
  | some (.ind (ι := ι) η s) =>
    if hι : ι = Metalean.Eq.sig then by
      subst hι
      exact
        if hs : s = 0 then
          if hb : EnvEq.indEqB (E.get η).block Metalean.Eq.block = true then some ⟨η, by rw [hs], EnvEq.indEqB_sound hb⟩
          else none
        else none
    else none
  | _ => none

/-- `stepQuot` with the comparison `indEqB`. -/
def stepQuotE (k : Nat) {P : List ConstantInfo} (g : GEnv P) (qi ql qm qt : QuotVal) :
    Except String (GEnv (.quotInfo qi :: .quotInfo ql :: .quotInfo qm :: .quotInfo qt :: P)) :=
  match eqHeadE? g.E g.B with
  | none => .error "quotient: Eq is not in the environment with Metalean's block"
  | some ⟨η, hB, hb⟩ =>
    have hE' : EnvWF (g.E.snoc (.quot η)) := .snoc g.hwf (.quot hb)
    if hn : [qt, qm, ql, qi].map (·.name) = [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind] then
    if hs : [qt, qm, ql, qi].all quotShapeB = true then
    if hf : [qt, qm, ql, qi].all (fun q => (findDecl P q.name).isNone) = true then
    if hl : [qt, qm, ql, qi].all (fun q => decide q.levelParams.Nodup) = true then
      match constTypedAll k (quotBinds g.B) hE' ([qt, qm, ql, qi].map .quotInfo) with
      | .ok ⟨hct⟩ =>
        .ok ⟨_, _, _, ProgEnv.quot (qs := [qt, qm, ql, qi]) (B' := quotBinds g.B) g.henv hB hn
          (fun q hq => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hf q hq))
          (fun q hq => of_decide_eq_true (List.all_eq_true.mp hl q hq))
          (by
            intro n hnot
            rw [hn] at hnot
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
            obtain ⟨h1, h2, h3, h4⟩ := hnot
            simp [quotBinds, h1, h2, h3, h4])
          (fun q hq =>
            have h := quotShape_of_B (List.all_eq_true.mp hs q hq)
            ⟨quotBinds_of_shape g.B h, hct _ (List.mem_map_of_mem hq), h⟩), hE'⟩
      | .error e => .error s!"quotient: {e}"
    else .error "quotient: level parameters"
    else .error "quotient: name not fresh"
    else .error "quotient: the shape of a declaration"
    else .error "quotient: not the four constants in Lean's order"

end NaturalModel.E4.Gen
