import NaturalModel.Er.Gen.MachNum

/-!
# A computed check that an environment is standard

`axOK?` computes `AxOK E`. At an axiom of type `T` it extends the environment by copies of the blocks `Eq`, `Iff`, `Nonempty` of
`ClassicalEnv.E` with the classical axioms for the copies, and tries an element of `T` there (`choiceEl`, `propextEl`, `soundEl`). The
verified checker types the element, so the function returns the proof and there is no statement of its correctness to trust.

The blocks of the environment do not have to be literally those of `ClassicalEnv.E`: `Nonempty` may have a parameter whose type is
only convertible to `Sort u` (`Hydropus/AltEnvTest.lean`). `stdB` is the check of all conditions of `StdEnv`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Mach

open Lean Erasure EraseProof
open Metalean (EnvWF Env Sigs Sig Ctx Head Entry Defeq Inductive IndSig ConstKind)
open Metalean.StructSemantics (E₀)
open Metalean.ClassicalEnv (propextType quotSoundType classicalChoiceType propextType_isType quotSoundType_isType)
open EraseProof.ProgModel.Gen (GEnv trAny)
open EraseProof.ProgModel.SlowW (recSel)
open EraseProof.Test.NVL (nSig nBlock mN)
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.E4.Gen
open NaturalModel.Tower.Cmp (AxOK AxExt)

variable {ζ : Sigs}

/-! ## The names -/

/-- The table of the environment without its last entry. -/
def downB {sig : Sig} (B : Binds (ζ.snoc sig)) : Binds ζ := fun c =>
  match B c with
  | some (.const η) => η.unstep.map .const
  | some (.ind η s) => η.unstep.map fun η => .ind η s
  | some (.ctor η s c o) => η.unstep.map fun η => .ctor η s c o
  | some (.recr η s o) => η.unstep.map fun η => .recr η s o
  | some (.quot η k) => η.unstep.map fun η => .quot η k
  | none => none

/-- The name of the copy of a constant. -/
def cp (n : Name) : Name := `classicalCopy ++ n

/-! ## The elements -/

private def p0 : Lean.Expr := .sort .zero
private def l1 : Lean.Level := .succ .zero
private def lu : Lean.Level := .param `u
/-- The level of `Quot r`. -/
private def lq : Lean.Level := .max (.succ .zero) lu
private def v (i : Nat) : Lean.Expr := .bvar i
private def lam' (t b : Lean.Expr) : Lean.Expr := .lam `x t b .default
private def pi' (t b : Lean.Expr) : Lean.Expr := .forallE `x t b .default
private def ap (c : Name) (us : Array Lean.Level) (as : Array Lean.Expr) : Lean.Expr := mkAppN (.const c us.toList) as

/-- `fun α (h : Nonempty α) => choice' α (Nonempty.rec (fun v => Nonempty'.intro v) h)`, for the copies `choice'`, `Nonempty'`. -/
def choiceEl : Lean.Expr :=
  lam' (.sort lu) <| lam' (ap ``Nonempty #[lu] #[v 0]) <| ap (cp ``Classical.choice) #[lu] #[v 1,
    ap ``Nonempty.rec #[lu] #[v 1, lam' (ap ``Nonempty #[lu] #[v 1]) (ap (cp ``Nonempty) #[lu] #[v 2]),
      lam' (v 1) (ap (cp ``Nonempty.intro) #[lu] #[v 2, v 0]), v 0]]

/-- `fun a b (h : a ↔ b) => Eq'.rec (Eq.refl a) (propext' (Iff'.intro h.mp h.mpr))`, for the copies `Eq'`, `Iff'`, `propext'`. -/
def propextEl : Lean.Expr :=
  let iff := ap ``Iff #[] #[v 2, v 1]
  let side (m b : Lean.Expr) : Lean.Expr := ap ``Iff.rec #[.zero] #[v 2, v 1, lam' iff m,
    lam' (pi' (v 2) (v 2)) (lam' (pi' (v 2) (v 4)) b), v 0]
  lam' p0 <| lam' p0 <| lam' (ap ``Iff #[] #[v 1, v 0]) <|
    ap (cp ``Eq.rec) #[.zero, l1] #[p0, v 2,
      lam' p0 (lam' (ap (cp ``Eq) #[l1] #[p0, v 3, v 0]) (ap ``Eq #[l1] #[p0, v 4, v 1])),
      ap ``Eq.refl #[l1] #[p0, v 2], v 1,
      ap (cp ``propext) #[] #[v 2, v 1, ap (cp ``Iff.intro) #[] #[v 2, v 1,
        side (pi' (v 3) (v 3)) (v 1), side (pi' (v 2) (v 4)) (v 0)]]]

/-- `fun α r a b h => Eq'.rec (Eq.refl (Quot.mk r a)) (sound' h)`, for the copies `Eq'`, `sound'`. -/
def soundEl : Lean.Expr :=
  let q (i : Nat) : Lean.Expr := ap ``Quot #[lu] #[v (4 + i), v (3 + i)]
  let mk (i j : Nat) : Lean.Expr := ap ``Quot.mk #[lu] #[v (4 + i), v (3 + i), v (j + i)]
  lam' (.sort lu) <| lam' (pi' (v 0) (pi' (v 1) p0)) <| lam' (v 1) <| lam' (v 2) <| lam' (.app (.app (v 2) (v 1)) (v 0)) <|
    ap (cp ``Eq.rec) #[.zero, lq] #[q 0, mk 0 2,
      lam' (q 0) (lam' (ap (cp ``Eq) #[lq] #[q 1, mk 1 2, v 0]) (ap ``Eq #[lq] #[q 2, mk 2 2, v 1])),
      ap ``Eq.refl #[lq] #[q 0, mk 0 2], mk 0 1, ap (cp ``Quot.sound) #[lu] #[v 4, v 3, v 2, v 1, v 0]]

/-! ## The extensions by copies -/

/-- An environment that extends `E` by justified axioms. -/
structure Ext (E : Env ζ) where
  ζ' : Sigs
  F : Env ζ'
  B : Binds ζ'
  pre : E.as ⟶ F.as
  ax : AxExt E F pre
  wf : EnvWF F

/-- Add a block with one inductive type and one constructor `c`, whose fields have the order `o`. -/
def Ext.block {E : Env ζ} (x : Ext E) (n c : Name) (o : List Nat) {ι : IndSig} (I : Inductive x.ζ' ι)
    (hI : Metalean.InductiveWF x.F I) (h1 : 0 < ι.nsorts) (h2 : 0 < ι.nctors ⟨0, h1⟩) : Ext E where
  ζ' := x.ζ'.snoc (.inductive ι)
  F := x.F.snoc (.inductive I)
  B := fun m =>
    if m = cp n then some (.ind .here ⟨0, h1⟩)
    else if m = cp (mkRecName n) then some (.recr .here ⟨0, h1⟩ ((o :: .nil) :: .nil))
    else if m = cp c then some (.ctor .here ⟨0, h1⟩ ⟨0, h2⟩ o)
    else x.B.wk m
  pre := Metalean.Env.Prefix.step x.pre
  ax := x.ax.entry nofun
  wf := .snoc x.wf (.inductive hI)

/-- The environment itself. -/
def Ext.self {E : Env ζ} (hE : EnvWF E) (B : Binds ζ) : Ext E := ⟨ζ, E, B, .refl, .refl E, hE⟩

/-- Add `propext`. -/
def Ext.addPropext {E : Env ζ} (x : Ext E) (ηeq : Head x.ζ' (.inductive Metalean.Eq.sig)) (ηiff : Head x.ζ' (.inductive Metalean.Iff.sig))
    (he : (x.F.get ηeq).block = Metalean.Eq.block) (hi : (x.F.get ηiff).block = Metalean.Iff.block) : Ext E where
  ζ' := x.ζ'.snoc (.const .axiom 0)
  F := x.F.snoc (.axiom (propextType ηeq ηiff))
  B := (x.B.wk).set (cp ``propext) (.const .here)
  pre := Metalean.Env.Prefix.step x.pre
  ax := x.ax.propext he hi
  wf := .snoc x.wf (.axiom (propextType_isType he hi))

/-- Add `Classical.choice`. -/
def Ext.addChoice {E : Env ζ} (x : Ext E) (ηne : Head x.ζ' (.inductive Metalean.Nonempty.sig))
    (hn : (x.F.get ηne).block = Metalean.Nonempty.block) : Ext E where
  ζ' := x.ζ'.snoc (.const .axiom 1)
  F := x.F.snoc (.axiom (classicalChoiceType ηne))
  B := (x.B.wk).set (cp ``Classical.choice) (.const .here)
  pre := Metalean.Env.Prefix.step x.pre
  ax := x.ax.choice hn
  wf := .snoc x.wf (.axiom (Metalean.ClassicalEnv.classicalChoiceType_isType hn))

/-- Add `Quot.sound`. -/
def Ext.addSound {E : Env ζ} (x : Ext E) (ηeq : Head x.ζ' (.inductive Metalean.Eq.sig)) (ηq : Head x.ζ' .quot)
    (he : (x.F.get ηeq).block = Metalean.Eq.block) : Ext E where
  ζ' := x.ζ'.snoc (.const .axiom 1)
  F := x.F.snoc (.axiom (quotSoundType ηeq ηq))
  B := (x.B.wk).set (cp ``Quot.sound) (.const .here)
  pre := Metalean.Env.Prefix.step x.pre
  ax := x.ax.quotSound he
  wf := .snoc x.wf (.axiom (quotSoundType_isType he))

/-- The copies of `Eq`, `Iff` and `propext`. -/
def extP {E : Env ζ} (hE : EnvWF E) (B : Binds ζ) : Ext E :=
  (((Ext.self hE B).block ``Eq ``Eq.refl .nil Metalean.Eq.block (Metalean.Eq.wf _) Nat.one_pos Nat.one_pos).block ``Iff ``Iff.intro
      (0 :: 1 :: .nil) Metalean.Iff.block (Metalean.Iff.wf _) Nat.one_pos Nat.one_pos).addPropext Head.here.there Head.here
    (by
      show (((E.snoc (.inductive Metalean.Eq.block)).snoc (.inductive Metalean.Iff.block)).get Head.here.there).block = _
      simp! [Env.get, Entry.block]; rfl)
    (by
      show (((E.snoc (.inductive Metalean.Eq.block)).snoc (.inductive Metalean.Iff.block)).get Head.here).block = _
      simp! [Env.get, Entry.block]; rfl)

/-- The copies of `Nonempty` and `Classical.choice`. -/
def extC {E : Env ζ} (hE : EnvWF E) (B : Binds ζ) : Ext E :=
  ((Ext.self hE B).block ``Nonempty ``Nonempty.intro (0 :: .nil) Metalean.Nonempty.block (Metalean.Nonempty.wf _) Nat.one_pos
      Nat.one_pos).addChoice Head.here (by
    show ((E.snoc (.inductive Metalean.Nonempty.block)).get Head.here).block = _
    simp! [Env.get, Entry.block]; rfl)

/-- The copies of `Eq` and `Quot.sound`. -/
def extQ {E : Env ζ} (hE : EnvWF E) (B : Binds ζ) (ηq : Head ζ .quot) : Ext E :=
  ((Ext.self hE B).block ``Eq ``Eq.refl .nil Metalean.Eq.block (Metalean.Eq.wf _) Nat.one_pos Nat.one_pos).addSound Head.here ηq.there
    (by
      show ((E.snoc (.inductive Metalean.Eq.block)).get Head.here).block = _
      simp! [Env.get, Entry.block]; rfl)

/-! ## The check -/

/-- An axiom of type `T` is justified by the element `e` in the extension `x`. -/
def elem? (k : Nat) {E : Env ζ} (h : AxOK E) (x : Ext E) (lps : List Name) (T : Metalean.Expr ζ lps.length 0) (e : Lean.Expr) :
    Option (PLift (AxOK (E.snoc (.axiom T)))) :=
  match trAny x.F x.B x.wf k k lps e with
  | none => none
  | some ⟨t, _⟩ =>
    match EraseProof.ProgModel.SlowF.checkTypedP (recSel k) x.wf EraseProof.ProgModel.SlowF.ctxWF_nil t (T.map x.pre.sigs) with
    | .ok ⟨ha⟩ => some ⟨by obtain ⟨_, h⟩ := h; exact ⟨_, h.inhab x.ax x.wf ha⟩⟩
    | .error _ => none

/-- An axiom of type `T` is justified. -/
def axiom? (k : Nat) {E : Env ζ} (hE : EnvWF E) (B : Binds ζ) (h : AxOK E) :
    {nl : Nat} → (T : Metalean.Expr ζ nl 0) → Option (PLift (AxOK (E.snoc (.axiom T))))
  | 0, T => elem? k h (extP hE B) .nil T propextEl
  | 1, T => match elem? k h (extC hE B) (`u :: .nil) T choiceEl with
    | some h => some h
    | none => match B ``Quot with
      | some (.quot ηq _) => elem? k h (extQ hE B ηq) (`u :: .nil) T soundEl
      | _ => none
  | _ + 2, _ => none

/-- **All axioms of the environment are justified**, as a computation. -/
def axOK? (k : Nat) : {ζ : Sigs} → (E : Env ζ) → EnvWF E → Binds ζ → Option (PLift (AxOK E))
  | _, .nil, _, _ => some ⟨_, .refl E₀⟩
  | _, .snoc E a, hE, B =>
    have hE' := Metalean.StructSemantics.envWF_of_snoc hE
    match axOK? k E hE' (downB B) with
    | none => none
    | some ⟨h⟩ => match a with
      | .axiom T => axiom? k hE' (downB B) h T
      | .def _ _ => some ⟨by obtain ⟨_, h⟩ := h; exact ⟨_, h.entry nofun⟩⟩
      | .«opaque» _ => some ⟨by obtain ⟨_, h⟩ := h; exact ⟨_, h.entry nofun⟩⟩
      | .«inductive» _ => some ⟨by obtain ⟨_, h⟩ := h; exact ⟨_, h.entry nofun⟩⟩
      | .quot _ => some ⟨by obtain ⟨_, h⟩ := h; exact ⟨_, h.entry nofun⟩⟩

/-- **The checked environment `g` is standard**, as a computation. -/
def stdB (chk : ∀ {P : List ConstantInfo}, GEnv P → Bool) (k : Nat) {P : List ConstantInfo} (g : GEnv P) : Bool :=
  (axOK? k g.E g.hwf g.B).isSome && eqB g.E g.B && opsChk chk g

theorem stdEnv_of_B {chk : ∀ {P : List ConstantInfo}, GEnv P → Bool}
    (hchk : ∀ {P : List ConstantInfo} (g : GEnv P), chk g = true → OpsK g.E g.B) {k : Nat} {P : List ConstantInfo} {g : GEnv P}
    (h : stdB chk k g = true) : ∃ ηN, StdEnv P g.E g.B ηN := by
  unfold stdB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨⟨hax⟩, -⟩ := Option.isSome_iff_exists.1 h1
  have h3' := h3
  unfold opsChk at h3'
  split at h3'
  · rename_i η hη _
    exact ⟨η, g.henv, g.hwf, eqOK_of_B h2, hax, hη.1, hη.2, opsChk_snd (hchk g) h3⟩
  · cases h3'

end NaturalModel.E4.Gen.Mach
