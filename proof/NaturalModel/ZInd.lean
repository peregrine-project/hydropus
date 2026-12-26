import NaturalModel.ZSet
import MetaleanExt.Compat.OldSet.SetSemantics.Consistency.Environment

open Metalean.OldSet

/-!
# The rules of an inductive block at the level of values

`ZIndRules Z ε ν I η ls` (the rules of an inductive block for a ZF-presented model `Z`, Metalean's
`Inductive.SemRules` restated) quantifies over all contexts `γ` and all argument expressions. In
Metalean's set semantics the atoms of an inductive block are interpreted by functions of the
*values* of their arguments (`InductiveModel.sortValue`, `ctorResult`, `recLeaf`), and the rules
are proved from properties of those values (`InductiveModel.Interprets`).

This file states the formation and introduction rules at the level of values, once for every
ZF-presented model, and proves that the value-level statement is equivalent to the corresponding
fields of `ZIndRules`:

* `ZIndVal.ind`: for parameter values `vps` and index values `vis` in the carriers of the
  parameter and index telescopes, `ε (.ind η s ls vps vis)` is in the carrier of `Sort I.level`;
* `ZIndVal.ctor`: for parameter, field and recursive-field values in their carriers, the
  constructor's denotation is in the carrier of the inductive type at the target indices.

The telescopes are evaluated at the *generic context*: the arguments are variables (`pv`, `fv`,
`rv`) and the valuation is the list of values (`Fin.append`). The translation uses Metalean's
substitution lemmas for the syntax of inductive blocks (`Inductive.paramType_subst`,
`Ctor.targetIndex_subst`, `RecField.instantiatedType_subst`, `Expr.subst_subst`) and the
substitution lemma of the raw interpretation (`zden_subst`); no property of `Z` is used.

`zindVal_iff` : `ZIndVal ↔` (the fields `ind` and `ctor` of `ZIndRules`). At the set model,
Metalean's `Inductive.SemRules` gives `ZIndRules setZ` (`zindRules_setZ`) and hence `ZIndVal setZ`;
for Metalean's sound inductive models (`InductiveModel.Sound`) this is `zindVal_of_sound`.
-/

namespace NaturalModel.ZSem

open Metalean ZFSet

universe u

variable {Z : ZModel.{u}} {ζ : Sigs} {ℓ : Nat} {ε : Atom ζ ℓ → ZFSet.{u}} {ν : Param ℓ → Nat}

/-! ## Generic variables -/

/-- The first block of variables of a context `a + b`. -/
def gvL (a b : Nat) : Fin a → Expr ζ ℓ (a + b) := fun p => .var (Fin.castAdd b p)
/-- The second block of variables of a context `a + b`. -/
def gvR (a b : Nat) : Fin b → Expr ζ ℓ (a + b) := fun p => .var (Fin.natAdd a p)

@[simp] theorem gvL_subst {a b n : Nat} (xs : Fin a → Expr ζ ℓ n) (ys : Fin b → Expr ζ ℓ n)
    (p : Fin a) : (gvL a b p).subst (Fin.append xs ys) = xs p := by
  simp [gvL, Expr.subst]

@[simp] theorem gvR_subst {a b n : Nat} (xs : Fin a → Expr ζ ℓ n) (ys : Fin b → Expr ζ ℓ n)
    (p : Fin b) : (gvR a b p).subst (Fin.append xs ys) = ys p := by
  simp [gvR, Expr.subst]

@[simp] theorem gvL_zden {a b : Nat} (xs : Fin a → ZFSet.{u}) (ys : Fin b → ZFSet.{u}) (p : Fin a) :
    zden Z ε ν (Fin.append xs ys) (gvL a b p) = xs p := by
  simp [gvL, zden]

@[simp] theorem gvR_zden {a b : Nat} (xs : Fin a → ZFSet.{u}) (ys : Fin b → ZFSet.{u}) (p : Fin b) :
    zden Z ε ν (Fin.append xs ys) (gvR a b p) = ys p := by
  simp [gvR, zden]

theorem gvL_gvL_subst {a b c n : Nat} (xs : Fin a → Expr ζ ℓ n) (ys : Fin b → Expr ζ ℓ n)
    (zs : Fin c → Expr ζ ℓ n) (p : Fin a) :
    ((gvL a b p).subst (Subst.comp (gvL (a + b) c) (Fin.append (Fin.append xs ys) zs))) = xs p := by
  simp [gvL, Expr.subst, Subst.comp]

/-- The raw interpretation of the values of an appended substitution. -/
theorem zden_append {a b n : Nat} (γ : Fin n → ZFSet.{u}) (xs : Fin a → Expr ζ ℓ n)
    (ys : Fin b → Expr ζ ℓ n) :
    (zden Z ε ν γ <| Fin.append xs ys ·) =
      Fin.append (zden Z ε ν γ <| xs ·) (zden Z ε ν γ <| ys ·) := by
  funext v
  refine Fin.addCases (fun i => ?_) (fun i => ?_) v <;> simp

/-- **Transfer**: an expression over the generic context, substituted by the arguments, denotes
what it denotes at the values of the arguments. -/
theorem zden_transfer {a b n : Nat} (γ : Fin n → ZFSet.{u}) (xs : Fin a → Expr ζ ℓ n)
    (ys : Fin b → Expr ζ ℓ n) (T : Expr ζ ℓ (a + b)) :
    zden Z ε ν γ (T.subst (Fin.append xs ys)) =
      zden Z ε ν (Fin.append (zden Z ε ν γ <| xs ·) (zden Z ε ν γ <| ys ·)) T := by
  rw [zden_subst, zden_append]

/-! ## The formation rule -/

variable {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)

theorem paramType_generic {a n : Nat} (ps : Fin ι.nparams → Expr ζ ℓ n) (xs : Fin a → Expr ζ ℓ n)
    (p : Fin ι.nparams) :
    I.paramType ls ps p = (I.paramType ls (gvL ι.nparams a) p).subst (Fin.append ps xs) := by
  rw [Inductive.paramType_subst]
  simp

theorem indexType_generic {n : Nat} (s : Fin ι.nsorts) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) (i : Fin (ι.nindices s)) :
    I.indexType ls s ps is i =
      (I.indexType ls s (gvL _ _) (gvR _ _) i).subst (Fin.append ps is) := by
  rw [Inductive.indexType_subst]
  simp

variable (Z ε ν) in
/-- The formation rule at the level of values. -/
def ZIndFormVal : Prop :=
  ∀ (s : Fin ι.nsorts) (vps : Fin ι.nparams → ZFSet.{u}) (vis : Fin (ι.nindices s) → ZFSet.{u}),
    (∀ p, vps p ∈ Z.car (zden Z ε ν (Fin.append vps vis) (I.paramType ls (gvL _ _) p))) →
    (∀ i, vis i ∈ Z.car (zden Z ε ν (Fin.append vps vis) (I.indexType ls s (gvL _ _) (gvR _ _) i))) →
    ε (.ind η s ls vps vis) ∈ Z.car (Z.sort (I.level{ls}.eval ν))

variable (Z ε ν) in
/-- The formation rule of `ZIndRules`. -/
def ZIndFormRule : Prop :=
  ∀ {n : Nat} {γ : Fin n → ZFSet.{u}} {s ps₁ ps₂ is₁ is₂},
    (∀ p, ZDefeq Z ε ν γ (ps₁ p) (ps₂ p) (I.paramType ls ps₁ p)) →
    (∀ i, ZDefeq Z ε ν γ (is₁ i) (is₂ i) (I.indexType ls s ps₁ is₁ i)) →
    ZDefeq Z ε ν γ (.ind η s ls ps₁ is₁) (.ind η s ls ps₂ is₂) (.sort I.level{ls})

theorem zindForm_iff : ZIndFormVal Z ε ν I η ls ↔ ZIndFormRule Z ε ν I η ls := by
  constructor
  · intro h n γ s ps₁ ps₂ is₁ is₂ hps his
    refine ⟨?_, ?_⟩
    · have e1 : (fun x => zden Z ε ν γ (ps₁ x)) = fun x => zden Z ε ν γ (ps₂ x) :=
        funext fun p => (hps p).eq
      have e2 : (fun x => zden Z ε ν γ (is₁ x)) = fun x => zden Z ε ν γ (is₂ x) :=
        funext fun i => (his i).eq
      simp only [zden, e1, e2]
    · simp only [zden]
      refine h s _ _ (fun p => ?_) (fun i => ?_)
      · have hp := (hps p).mem
        rw [paramType_generic I ls ps₁ is₁ p, zden_transfer] at hp
        simpa using hp
      · have hi := (his i).mem
        rw [indexType_generic I ls s ps₁ is₁ i, zden_transfer] at hi
        simpa using hi
  · intro h s vps vis hps his
    have := (h (γ := Fin.append vps vis) (s := s) (ps₁ := gvL _ _) (ps₂ := gvL _ _)
      (is₁ := gvR _ _) (is₂ := gvR _ _) (fun p => ⟨rfl, by simpa using hps p⟩)
      (fun i => ⟨rfl, by simpa using his i⟩)).mem
    simpa [zden] using this

/-! ## The introduction rule -/

/-- Generic variables of the context `np + nf + nr` (parameters, fields, recursive fields). -/
def cp (a b c : Nat) : Fin a → Expr ζ ℓ (a + b + c) := fun p => .var (Fin.castAdd c (Fin.castAdd b p))
def cf (a b c : Nat) : Fin b → Expr ζ ℓ (a + b + c) := fun p => .var (Fin.castAdd c (Fin.natAdd a p))
def cr (a b c : Nat) : Fin c → Expr ζ ℓ (a + b + c) := fun p => .var (Fin.natAdd (a + b) p)

@[simp] theorem cp_subst {a b c n : Nat} (xs : Fin a → Expr ζ ℓ n) (ys : Fin b → Expr ζ ℓ n)
    (zs : Fin c → Expr ζ ℓ n) (p : Fin a) :
    (cp a b c p).subst (Fin.append (Fin.append xs ys) zs) = xs p := by
  simp [cp, Expr.subst]
@[simp] theorem cf_subst {a b c n : Nat} (xs : Fin a → Expr ζ ℓ n) (ys : Fin b → Expr ζ ℓ n)
    (zs : Fin c → Expr ζ ℓ n) (p : Fin b) :
    (cf a b c p).subst (Fin.append (Fin.append xs ys) zs) = ys p := by
  simp [cf, Expr.subst]
@[simp] theorem cr_subst {a b c n : Nat} (xs : Fin a → Expr ζ ℓ n) (ys : Fin b → Expr ζ ℓ n)
    (zs : Fin c → Expr ζ ℓ n) (p : Fin c) :
    (cr a b c p).subst (Fin.append (Fin.append xs ys) zs) = zs p := by
  simp [cr, Expr.subst]
@[simp] theorem cp_zden {a b c : Nat} (xs : Fin a → ZFSet.{u}) (ys : Fin b → ZFSet.{u})
    (zs : Fin c → ZFSet.{u}) (p : Fin a) :
    zden Z ε ν (Fin.append (Fin.append xs ys) zs) (cp a b c p) = xs p := by
  simp [cp, zden]
@[simp] theorem cf_zden {a b c : Nat} (xs : Fin a → ZFSet.{u}) (ys : Fin b → ZFSet.{u})
    (zs : Fin c → ZFSet.{u}) (p : Fin b) :
    zden Z ε ν (Fin.append (Fin.append xs ys) zs) (cf a b c p) = ys p := by
  simp [cf, zden]
@[simp] theorem cr_zden {a b c : Nat} (xs : Fin a → ZFSet.{u}) (ys : Fin b → ZFSet.{u})
    (zs : Fin c → ZFSet.{u}) (p : Fin c) :
    zden Z ε ν (Fin.append (Fin.append xs ys) zs) (cr a b c p) = zs p := by
  simp [cr, zden]

theorem zden_transfer3 {a b c n : Nat} (γ : Fin n → ZFSet.{u}) (xs : Fin a → Expr ζ ℓ n)
    (ys : Fin b → Expr ζ ℓ n) (zs : Fin c → Expr ζ ℓ n) (T : Expr ζ ℓ (a + b + c)) :
    zden Z ε ν γ (T.subst (Fin.append (Fin.append xs ys) zs)) =
      zden Z ε ν (Fin.append (Fin.append (zden Z ε ν γ <| xs ·) (zden Z ε ν γ <| ys ·))
        (zden Z ε ν γ <| zs ·)) T := by
  rw [zden_subst, zden_append, zden_append]

section Ctor

variable {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

set_option quotPrecheck false in
local notation "NP" => ι.nparams
set_option quotPrecheck false in
local notation "NF" => (ι.ctors s c).nfields
set_option quotPrecheck false in
local notation "NR" => (ι.ctors s c).nrecFields

theorem paramType_generic3 {n : Nat} (ps : Fin NP → Expr ζ ℓ n) (fds : Fin NF → Expr ζ ℓ n)
    (recFds : Fin NR → Expr ζ ℓ n) (p : Fin NP) :
    I.paramType ls ps p =
      (I.paramType ls (cp NP NF NR) p).subst (Fin.append (Fin.append ps fds) recFds) := by
  rw [Inductive.paramType_subst]
  simp

theorem fieldType_generic {n : Nat} (ps : Fin NP → Expr ζ ℓ n) (fds : Fin NF → Expr ζ ℓ n)
    (recFds : Fin NR → Expr ζ ℓ n) (f : Fin NF) :
    ((I.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)) =
      (((I.ctors s c).ordinary f).type{ls}.subst
        (Fin.append (cp NP NF NR) fun previous : Fin f.val =>
          cf NP NF NR (previous.castLE f.isLt.le))).subst
        (Fin.append (Fin.append ps fds) recFds) := by
  rw [Expr.subst_subst]
  congr 1
  funext v
  refine Fin.addCases (fun i => ?_) (fun i => ?_) v <;> simp [Subst.comp]

theorem recType_generic {n : Nat} (ps : Fin NP → Expr ζ ℓ n) (fds : Fin NF → Expr ζ ℓ n)
    (recFds : Fin NR → Expr ζ ℓ n) (f : Fin NR) :
    ((I.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds) =
      (((I.ctors s c).recursive f).instantiatedType η ls (cp NP NF NR)
        (Fin.append (cp NP NF NR) (cf NP NF NR))).subst
        (Fin.append (Fin.append ps fds) recFds) := by
  rw [RecField.instantiatedType_subst]
  congr 1
  · funext p; simp
  · funext v
    refine Fin.addCases (fun i => ?_) (fun i => ?_) v <;> simp [Subst.comp]

theorem targetIndex_generic {n : Nat} (ps : Fin NP → Expr ζ ℓ n) (fds : Fin NF → Expr ζ ℓ n)
    (recFds : Fin NR → Expr ζ ℓ n) (i : Fin (ι.nindices s)) :
    (I.ctors s c).targetIndex ls ps fds i =
      ((I.ctors s c).targetIndex ls (cp NP NF NR) (cf NP NF NR) i).subst
        (Fin.append (Fin.append ps fds) recFds) := by
  rw [Ctor.targetIndex_subst]
  congr 1 <;> funext p <;> simp

end Ctor

variable (Z ε ν) in
/-- The introduction rule at the level of values. -/
def ZIndCtorVal : Prop :=
  ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vps : Fin ι.nparams → ZFSet.{u})
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (vrec : Fin (ι.ctors s c).nrecFields → ZFSet.{u}),
    (∀ p, vps p ∈ Z.car (zden Z ε ν (Fin.append (Fin.append vps vfds) vrec)
      (I.paramType ls (cp _ _ _) p))) →
    (∀ f, vfds f ∈ Z.car (zden Z ε ν (Fin.append (Fin.append vps vfds) vrec)
      (((I.ctors s c).ordinary f).type{ls}.subst
        (Fin.append (cp _ _ _) fun previous : Fin f.val => cf _ _ _ (previous.castLE f.isLt.le))))) →
    (∀ f, vrec f ∈ Z.car (zden Z ε ν (Fin.append (Fin.append vps vfds) vrec)
      (((I.ctors s c).recursive f).instantiatedType η ls (cp _ _ _)
        (Fin.append (cp _ _ _) (cf _ _ _))))) →
    ε (.ctor η s c ls vps vfds vrec) ∈ Z.car (ε (.ind η s ls vps fun i =>
      zden Z ε ν (Fin.append (Fin.append vps vfds) vrec)
        ((I.ctors s c).targetIndex ls (cp _ _ _) (cf _ _ _) i)))

variable (Z ε ν) in
/-- The introduction rule of `ZIndRules`. -/
def ZIndCtorRule : Prop :=
  ∀ {n : Nat} {γ : Fin n → ZFSet.{u}} {s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂},
    (∀ p, ZDefeq Z ε ν γ (ps₁ p) (ps₂ p) (I.paramType ls ps₁ p)) →
    (∀ f, ZDefeq Z ε ν γ (fds₁ f) (fds₂ f) (((I.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))) →
    (∀ f, ZDefeq Z ε ν γ (recFds₁ f) (recFds₂ f)
      (((I.ctors s c).recursive f).instantiatedType η ls ps₁ (Fin.append ps₁ fds₁))) →
    ZDefeq Z ε ν γ (.ctor η s c ls ps₁ fds₁ recFds₁) (.ctor η s c ls ps₂ fds₂ recFds₂)
      (.ind η s ls ps₁ fun i => (I.ctors s c).targetIndex ls ps₁ fds₁ i)

theorem zindCtor_iff : ZIndCtorVal Z ε ν I η ls ↔ ZIndCtorRule Z ε ν I η ls := by
  constructor
  · intro h n γ s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ hps hfds hrec
    refine ⟨?_, ?_⟩
    · have e1 : (fun x => zden Z ε ν γ (ps₁ x)) = fun x => zden Z ε ν γ (ps₂ x) :=
        funext fun p => (hps p).eq
      have e2 : (fun x => zden Z ε ν γ (fds₁ x)) = fun x => zden Z ε ν γ (fds₂ x) :=
        funext fun i => (hfds i).eq
      have e3 : (fun x => zden Z ε ν γ (recFds₁ x)) = fun x => zden Z ε ν γ (recFds₂ x) :=
        funext fun i => (hrec i).eq
      simp only [zden, e1, e2, e3]
    · have := h s c (zden Z ε ν γ <| ps₁ ·) (zden Z ε ν γ <| fds₁ ·) (zden Z ε ν γ <| recFds₁ ·) (fun p => ?_) (fun f => ?_) (fun f => ?_)
      · simp only [zden]
        convert this using 4
        funext i
        rw [targetIndex_generic I ls ps₁ fds₁ recFds₁ i, zden_transfer3]
      · have hp := (hps p).mem
        rw [paramType_generic3 I ls ps₁ fds₁ recFds₁ p, zden_transfer3] at hp
        simpa using hp
      · have hf := (hfds f).mem
        rw [fieldType_generic I ls ps₁ fds₁ recFds₁ f, zden_transfer3] at hf
        simpa using hf
      · have hf := (hrec f).mem
        rw [recType_generic I η ls ps₁ fds₁ recFds₁ f, zden_transfer3] at hf
        simpa using hf
  · intro h s c vps vfds vrec hps hfds hrec
    have := (h (γ := Fin.append (Fin.append vps vfds) vrec) (s := s) (c := c)
      (ps₁ := cp _ _ _) (ps₂ := cp _ _ _) (fds₁ := cf _ _ _) (fds₂ := cf _ _ _)
      (recFds₁ := cr _ _ _) (recFds₂ := cr _ _ _)
      (fun p => ⟨rfl, by simpa using hps p⟩) (fun f => ⟨rfl, by simpa using hfds f⟩)
      (fun f => ⟨rfl, by simpa using hrec f⟩)).mem
    simpa [zden] using this

/-! ## The rules of a block with formation and introduction at the level of values -/

variable (Z ε ν) in
/-- The rules of an inductive block for `Z`, with formation and introduction stated at the level
of values; elimination, ι and η for structures as in `ZIndRules`. -/
structure ZIndVal : Prop where
  ind : ZIndFormVal Z ε ν I η ls
  ctor : ZIndCtorVal Z ε ν I η ls
  recr : ∀ {n : Nat} {γ : Fin n → ZFSet.{u}}
      {s l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂},
    I.RecAllowed l →
    (∀ p, ZDefeq Z ε ν γ (ps₁ p) (ps₂ p) (I.paramType ls ps₁ p)) →
    (∀ s, ZDefeq Z ε ν γ (ms₁ s) (ms₂ s) (I.motiveType η ls ps₁ l s)) →
    (∀ s c, ZDefeq Z ε ν γ (mins₁ s c) (mins₂ s c) (I.caseFnType η ls ps₁ ms₁ s c)) →
    (∀ i, ZDefeq Z ε ν γ (is₁ i) (is₂ i) (I.indexType ls s ps₁ is₁ i)) →
    ZDefeq Z ε ν γ maj₁ maj₂ (.ind η s ls ps₁ is₁) →
    ZDefeq Z ε ν γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
      (Inductive.motiveResult (ms₁ s) is₁ maj₁)
  iota : ∀ {n : Nat} {γ : Fin n → ZFSet.{u}} {l ps ms mins s c fds recFds},
    I.LargeElim →
    (∀ p, ZDefeq Z ε ν γ (ps p) (ps p) (I.paramType ls ps p)) →
    (∀ s, ZDefeq Z ε ν γ (ms s) (ms s) (I.motiveType η ls ps l s)) →
    (∀ s c, ZDefeq Z ε ν γ (mins s c) (mins s c) (I.caseFnType η ls ps ms s c)) →
    (∀ f, ZDefeq Z ε ν γ (fds f) (fds f) (((I.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))) →
    (∀ f, ZDefeq Z ε ν γ (recFds f) (recFds f)
      (((I.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))) →
    ZDefeq Z ε ν γ (I.iotaLhs η ls l ps ms mins s c fds recFds)
      (I.iotaRhs η ls l ps ms mins s c fds recFds) (I.iotaType η ls ps ms s c fds recFds)
  etaStruct : ∀ {n : Nat} {γ : Fin n → ZFSet.{u}} {s c ps is maj} (h : I.IsStructure s c),
    (∀ p, ZDefeq Z ε ν γ (ps p) (ps p) (I.paramType ls ps p)) →
    ZDefeq Z ε ν γ maj maj (.ind η s ls ps is) →
    ZDefeq Z ε ν γ (h.rebuildTerm η ls ps maj) maj (.ind η s ls ps is)

/-- **Value-level rules are the rules**: `ZIndVal` is equivalent to `ZIndRules`, for every
ZF-presented model. -/
theorem zindVal_iff : ZIndVal Z ε ν I η ls ↔ ZIndRules Z ε ν I η ls := by
  constructor
  · intro h
    exact ⟨(zindForm_iff I η ls).mp h.ind, (zindCtor_iff I η ls).mp h.ctor, h.recr, h.iota,
      h.etaStruct⟩
  · intro h
    exact ⟨(zindForm_iff I η ls).mpr h.ind, (zindCtor_iff I η ls).mpr h.ctor, h.recr, h.iota,
      h.etaStruct⟩

/-! ## The set model -/

/-- Metalean's rules of an inductive block are the rules of `setZ`. -/
theorem zindRules_setZ {ε : Atom ζ ℓ → ZFSet.{u}} (h : Inductive.SemRules ε ν I η ls) :
    ZIndRules setZ ε ν I η ls := by
  constructor <;> simp only [zdefeq_setZ]
  · exact h.ind
  · exact h.ctor
  · exact h.recr
  · exact h.iota
  · exact h.etaStruct

/-- At the set model the value-level rules hold for every block whose rules hold in Metalean's
sense. -/
theorem zindVal_setZ {ε : Atom ζ ℓ → ZFSet.{u}} (h : Inductive.SemRules ε ν I η ls) :
    ZIndVal setZ ε ν I η ls :=
  (zindVal_iff I η ls).mpr (zindRules_setZ I η ls h)

/-- Metalean's sound inductive models (`InductiveModel.Sound`, the clause of `Env.Sound` for an
inductive declaration) give the value-level rules at the set model. -/
theorem zindVal_of_sound {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}} {ls : Fin ι.nlevels → Level 0}
    {w : InductiveModel.{u} ι} (h : InductiveModel.Sound E ε I η ls w) :
    ZIndVal setZ ε ![] (E.get η).block η ls := by
  have hr := h.rules (E₂ := E) (ε₂ := ε) .refl
    (funext fun a => congrArg ε ((Atom.functor _).map_id_apply _ a))
  have hη : η.map (Env.Prefix.refl : E.as ⟶ E.as).sigs = η :=
    (Head.functor _).map_id_apply _ η
  rw [hη] at hr
  exact zindVal_setZ _ η ls hr

end NaturalModel.ZSem
