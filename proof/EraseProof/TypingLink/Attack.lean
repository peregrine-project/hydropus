import EraseProof.TypingLink.Stage

/-! # Attacks on the statements of the stage of typing -/

set_option autoImplicit false

namespace TypingLink

open Metalean (Sigs Sig Env Ctx Head ConstKind Expr Defeq EnvWF EntryWF Level Inductive IndSig Entry)
open Lean (ConstantInfo AxiomVal DefinitionVal TheoremVal OpaqueVal InductiveVal ConstructorVal RecursorVal QuotVal)
open EraseProof (TrM ProgEnv Binds MBinding findDecl PlainExpr ConstsIn IndBlock BindsExt ConstTyped QuotShape quotKindOf)
open CLAccept (CBinds CHead TrX leanLv BindsCorrI extendBindsK)
open NaturalModel.E4.Gen.Mach (stdShapeB)

variable {ζ : Sigs}

section Attack

/-- A spine of a constant is not a term with another head. -/
theorem mkAppN_ne {c : Lean.Name} {us : List Lean.Level} {as : Array Lean.Expr} {e : Lean.Expr} (he : e.getAppFn = e)
    (hc : ∀ c us, e ≠ .const c us) : Lean.mkAppN (.const c us) as ≠ e := by
  intro h
  have h1 := congrArg Lean.Expr.getAppFn h
  have h2 := EraseProof.SrcDefeq.getAppFn_mkAppN_const c us as.toList
  rw [Array.toArray_toList] at h2
  exact hc c us (he.symm.trans (h1.symm.trans h2))

/-- A string literal has no Lean form in Metalean. -/
theorem trM_str {E : Env ζ} {B : Binds ζ} {lps : List Lean.Name} {n : Nat} {Γ : Ctx ζ lps.length 0 n} {Δ} {s : String}
    {t : Expr ζ lps.length n} : ¬ TrM E B lps Γ Δ (.lit (.strVal s)) t := by
  intro h
  generalize he : Lean.Expr.lit (.strVal s) = e at h
  cases h with
  | special => exact mkAppN_ne (e := .lit (.strVal s)) rfl (fun _ _ h => by cases h) he.symm
  | _ => cases he

/-- A metavariable has no Lean form in Metalean. -/
theorem trM_mvar {E : Env ζ} {B : Binds ζ} {lps : List Lean.Name} {n : Nat} {Γ : Ctx ζ lps.length 0 n} {Δ} {m : Lean.MVarId}
    {t : Expr ζ lps.length n} : ¬ TrM E B lps Γ Δ (.mvar m) t := by
  intro h
  generalize he : Lean.Expr.mvar m = e at h
  cases h with
  | special => exact mkAppN_ne (e := .mvar m) rfl (fun _ _ h => by cases h) he.symm
  | _ => cases he

/-- **Attack 1: hole 1 without the condition on terms is false.** con-leche reads a metavariable as `Prop` (`CLB.conv`) and accepts it. -/
theorem trMofTrX_needs_readable : ¬ ∀ {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {B' : CBinds ζ}, ProgEnv P ζ E B →
    EnvWF E → LinkB E B B' → ∀ {lps : List Lean.Name} {e : Lean.Expr} {x T : Expr ζ lps.length 0},
      TrX B' (leanLv lps) 0 0 (CLB.conv e) x → E[.nil] ⊢ x : T → ∃ t, TrM E B lps .nil List.nil e t ∧ E[.nil] ⊢ t ≡ x : T := by
  intro h
  obtain ⟨t, ht, -⟩ := h .nil .nil LinkB.nil (lps := List.nil) (e := .mvar ⟨`m⟩) (x := .sort .zero)
    (.sort (Nat.le_refl 0) rfl) .sortDF
  exact trM_mvar ht

/-- **Attack 2: `ProgEnv` has no nested types.** So hole 2 is false for a stream with one, if `SourceOK` does not exclude it. -/
theorem numNested_of_prog {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ} (h : ProgEnv P ζ E B) {v : InductiveVal}
    (hv : .inductInfo v ∈ P) : v.numNested = 0 := by
  induction h with
  | nil => cases hv
  | «axiom» _ _ _ _ _ ih | defn _ _ _ _ _ _ _ ih | thm _ _ _ _ _ _ _ ih | «opaque» _ _ _ _ _ _ _ _ ih =>
    rcases List.mem_cons.mp hv with h | h
    · cases h
    · exact ih h
  | induct _ _ _ _ _ hb _ ih =>
    rcases List.mem_append.mp hv with h | h
    · rcases EraseProof.IndBlock.mem_decls h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨s, h⟩
      · cases h
      · cases h
      · cases h; exact (hb.ind s).2.2.2.2.2.2.2
    · exact ih h
  | quot _ _ _ _ _ _ _ ih =>
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
    · exact ih h

/-- A theorem of a mutual block has no `ProgEnv`: the entry asks `all = [name]`. -/
theorem thm_all_of_prog {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ} (h : ProgEnv P ζ E B) {v : TheoremVal}
    (hv : .thmInfo v ∈ P) : v.all = [v.name] := by
  induction h with
  | nil => cases hv
  | «axiom» _ _ _ _ _ ih | defn _ _ _ _ _ _ _ ih | «opaque» _ _ _ _ _ _ _ _ ih =>
    rcases List.mem_cons.mp hv with h | h
    · cases h
    · exact ih h
  | thm _ _ _ ha _ _ _ ih =>
    rcases List.mem_cons.mp hv with h | h
    · cases h; exact ha
    · exact ih h
  | induct _ _ _ _ _ _ _ ih =>
    rcases List.mem_append.mp hv with h | h
    · rcases EraseProof.IndBlock.mem_decls h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
    · exact ih h
  | quot _ _ _ _ _ _ _ ih =>
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
    · exact ih h

/-- A definition with a value and a type as in the test below. -/
def tDefn (n : Lean.Name) (t e : Lean.Expr) : DefinitionVal :=
  { name := n, levelParams := List.nil, type := t, value := e, hints := .abbrev, safety := .safe, all := [n] }

/-- The program of the test. -/
def tProg : List ConstantInfo :=
  .cons (.defnInfo (tDefn `B (.sort (.succ .zero)) (.const `A List.nil)))
    (.cons (.defnInfo (tDefn `A (.sort (.succ .zero)) (.sort .zero))) List.nil)

/-- A constructor of `Nat` without a field. -/
def badCtor (n : Lean.Name) (k : Nat) : ConstructorVal where
  name := n
  levelParams := List.nil
  type := .const ``Nat List.nil
  «induct» := ``Nat
  cidx := k
  numParams := 0
  numFields := 0
  isUnsafe := false

/-- A `Nat` of the wrong shape: both constructors are constants. (The recursor is left out: no check here reads it.) -/
def badNat : List ConstantInfo :=
  let ind : InductiveVal := {
    name := ``Nat, levelParams := List.nil, type := .sort (.succ .zero), numParams := 0, numIndices := 0,
    all := [``Nat], ctors := [``Nat.zero, ``Nat.succ], numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }
  let ctor (n : Lean.Name) (k : Nat) : ConstructorVal := badCtor n k
  let q : QuotVal := { name := ``Quot, levelParams := List.nil, type := .sort .zero, kind := .type }
  .cons (.quotInfo q) (.cons (.ctorInfo (ctor ``Nat.succ 1)) (.cons (.ctorInfo (ctor ``Nat.zero 0)) (.cons (.inductInfo ind) List.nil)))

/-- **Attack 3: the checks of today pass on a `Nat` that is `Bool`.** So the stage with `stdShapeB` (and `natCtorsB`) in place of
`NatShape` is false: no block with the signature of `Nat` belongs to it. -/
theorem badNat_passes : stdShapeB badNat = true ∧ NaturalModel.E4.Gen.Mach.natCtorsB badNat = true ∧ ¬ NatShape badNat := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  obtain ⟨v, n, bi, h1, h2, -⟩ := h.succ
  have h3 : findDecl badNat ``Nat.succ = some (.ctorInfo (badCtor ``Nat.succ 1)) := by rfl
  cases h1.symm.trans h3
  cases h2

/-- **Test: the trace is not empty and `SourceOK` holds** for `def A : Type := Prop` and `def B : Type := A`. -/
theorem test_stream (Shp : ShapeRel) (Blk : BlockRel) (Qt : QuotRel) : Typed Blk Qt tProg ∧ SourceOK Shp tProg := by
  refine ⟨⟨_, _, _, .snoc (.snoc .nil (.def ⟨_, .sortDF⟩ .sortDF)) (.def ⟨_, .sortDF⟩ ?_),
    .defn (.defn .nil (.sort (Nat.le_refl 0) rfl) (.sort (Nat.le_refl 0) rfl) .sortDF .sortDF)
      (.sort (Nat.le_refl 0) rfl) (.const (Nat.le_refl 0) (by dsimp only [extendBindsK]; exact ite_eq_left rfl) rfl) .sortDF ?_⟩, ?_⟩
  · exact .constDF .sortDF
  · exact .constDF .sortDF
  · simp [tProg, SourceOK, DeclOK, Readable, PlainExpr, ConstsIn, tDefn, findDecl, EraseProof.LevelPlain, Lean.ConstantInfo.name,
      Lean.ConstantInfo.toConstantVal, Lean.ConstantInfo.levelParams]

end Attack

/-! ## The statements before the repairs -/

section Repair1

/-- `DeclOK` before the repair: nothing is asked of the types of a block and of `Quot`. -/
def DeclOK₀ (Shp : ShapeRel) (P : List ConstantInfo) : ConstantInfo → Prop
  | .axiomInfo v => v.isUnsafe = false ∧ Readable P v.type
  | .defnInfo v => v.safety = .safe ∧ v.name ∈ v.all ∧ Readable P v.type ∧ Readable P v.value
  | .thmInfo v => v.all = [v.name] ∧ ConstsIn (· ≠ v.name) v.value ∧ Readable P v.type
  | .opaqueInfo v => v.isUnsafe = false ∧ v.all = [v.name] ∧ Readable P v.type ∧ Readable P v.value
  | .inductInfo v => v.isUnsafe = false ∧ v.numNested = 0
  | .ctorInfo v => v.isUnsafe = false ∧ Shp P (.ctorInfo v)
  | .recInfo v => v.isUnsafe = false ∧ Shp P (.recInfo v)
  | .quotInfo q => QuotShape q

def SourceOK₀ (Shp : ShapeRel) : List ConstantInfo → Prop
  | [] => True
  | ci :: P => findDecl P ci.name = none ∧ ci.levelParams.Nodup ∧ DeclOK₀ Shp P ci ∧ SourceOK₀ Shp P

/-- `BlockLink` before the repair. -/
def BlockLink₀ (Shp : ShapeRel) (Blk : BlockRel) : Prop :=
  ∀ {P : List ConstantInfo} {ζ : Sigs} {ι : IndSig} {E₁ E₂ : Env ζ} {B : Binds ζ} {B' : CBinds ζ} {I : Inductive ζ ι}
    {lps : List Lean.Name} {Is : Fin ι.nsorts → InductiveVal} {Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal}
    {Rs : Fin ι.nsorts → RecursorVal} {B₂' : CBinds (ζ.snoc (.inductive ι))},
    Blk E₁ B' I lps Is Cs Rs B₂' → SourceOK₀ Shp (IndBlock.decls Is Cs Rs ++ P) → EnvConv E₁ E₂ → ProgEnv P ζ E₂ B →
    EnvWF (E₂.snoc (.inductive I)) → LinkB E₂ B B' →
    ∃ (B₂ : Binds (ζ.snoc (.inductive ι))) (orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat),
      BindsExt B B₂ ((IndBlock.decls Is Cs Rs).map (·.name)) ∧ IndBlock (E₂.snoc (.inductive I)) B₂ .here lps Is Cs Rs orders ∧
      (∀ ci ∈ IndBlock.decls Is Cs Rs, ConstTyped (E₂.snoc (.inductive I)) B₂ ci) ∧ LinkB (E₂.snoc (.inductive I)) B₂ B₂'

/-- One type, no parameter, no index, no constructor. -/
abbrev jSig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nindices _ := 0
  nctors _ := 0
  ctors _ c := c.elim0

/-- The empty proposition. -/
def jBlock : Inductive .nil jSig where
  params := .nil
  indices _ := .nil
  level := .zero
  ctors _ c := c.elim0

/-- `J : ?m`. con-leche reads the metavariable as `Prop` (`CLB.conv`), and `J` as the empty proposition. -/
def jInd : InductiveVal :=
  { name := `J, levelParams := List.nil, type := .mvar ⟨`m⟩, numParams := 0, numIndices := 0, all := [`J], ctors := List.nil,
    numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }

/-- **Attack 4: `BlockLink` without `Readable` is false**, if the relation of the acceptance has the block `J : ?m`: a metavariable has no
Lean form in Metalean, so `J` is not typed there. The recursor may be any that `Shp` accepts. -/
theorem blockLink₀_false {Shp : ShapeRel} {Blk : BlockRel} {B₂' : CBinds (Sigs.nil.snoc (.inductive jSig))} {R : RecursorVal}
    (hn : R.name = `J.rec) (hl : R.levelParams.Nodup) (hu : R.isUnsafe = false) (hR : Shp [.inductInfo jInd] (.recInfo R))
    (hB : Blk Env.nil (CBinds.empty .nil) jBlock List.nil (fun _ => jInd) (fun _ c => c.elim0) (fun _ => R) B₂') :
    ¬ BlockLink₀ Shp Blk := by
  intro h
  have hs : SourceOK₀ Shp (IndBlock.decls (ι := jSig) (fun _ => jInd) (fun _ c => c.elim0) (fun _ => R) ++ List.nil) := by
    refine ⟨?_, hl, ⟨hu, hR⟩, rfl, List.nodup_nil, ⟨rfl, rfl⟩, trivial⟩
    show findDecl [.inductInfo jInd] R.name = none
    rw [hn]; rfl
  have hwf : EnvWF (Env.nil.snoc (.inductive jBlock)) := .snoc .nil (.inductive ⟨.nil, fun _ => .nil, fun _ c => c.elim0⟩)
  obtain ⟨_, _, -, -, hct, -⟩ := h hB hs .refl_nil .nil hwf LinkB.nil
  obtain ⟨_, _, hT, -⟩ := hct (.inductInfo jInd) (by simp [IndBlock.decls])
  exact trM_mvar hT

end Repair1

section Repair2

theorem head_flatten {α : Type} {a : α} : ∀ {L : List (List α)} {t : List α}, L.flatten = a :: t → ∃ l ∈ L, l.head? = some a
  | [], _, h => by cases h
  | [] :: L, _, h => by
    obtain ⟨l, hl, h⟩ := head_flatten (L := L) h
    exact ⟨l, List.mem_cons_of_mem _ hl, h⟩
  | (b :: l) :: L, _, h => by cases h; exact ⟨_, List.mem_cons_self, rfl⟩

/-- **After the recursor of a block comes its first constructor**, in every program with an environment. -/
theorem ctor_after_rec {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ} (h : ProgEnv P ζ E B) {r : RecursorVal}
    {c : ConstructorVal} {P₀ : List ConstantInfo} (hP : P = .recInfo r :: .ctorInfo c :: P₀) : c.cidx = 0 := by
  induction h with
  | nil => cases hP
  | «axiom» | defn | thm | «opaque» => cases hP
  | @induct _ _ _ _ ι _ _ _ Is Cs Rs _ _ _ _ _ _ hb _ ih =>
    by_cases hs : ι.nsorts = 0
    · have h0 : IndBlock.decls Is Cs Rs = List.nil := by
        have e : ∀ {β : Type} (f : Fin ι.nsorts → β), List.ofFn f = List.nil := fun f => List.ofFn_eq_nil_iff.mpr hs
        unfold IndBlock.decls; rw [e, e, e]; rfl
      rw [h0] at hP; exact ih hP
    · unfold IndBlock.decls at hP
      cases hr : List.ofFn (fun s => ConstantInfo.recInfo (Rs s)) with
      | nil => exact absurd (List.ofFn_eq_nil_iff.mp hr) hs
      | cons d L =>
        rw [hr] at hP
        cases L with
        | cons d' L =>
          have : d' ∈ List.ofFn (fun s => ConstantInfo.recInfo (Rs s)) := by rw [hr]; simp
          obtain ⟨_, rfl⟩ := List.mem_ofFn.mp this
          cases hP
        | nil =>
          have h1 : ((List.ofFn fun s => List.ofFn fun k => ConstantInfo.ctorInfo (Cs s k)).flatten ++
              List.ofFn (fun s => ConstantInfo.inductInfo (Is s))) ++ _ = .ctorInfo c :: P₀ := (List.cons.inj hP).2
          cases hf : (List.ofFn fun s => List.ofFn fun k => ConstantInfo.ctorInfo (Cs s k)).flatten with
          | nil =>
            rw [hf] at h1
            cases hi : List.ofFn (fun s => ConstantInfo.inductInfo (Is s)) with
            | nil => exact absurd (List.ofFn_eq_nil_iff.mp hi) hs
            | cons d' L' =>
              have : d' ∈ List.ofFn (fun s => ConstantInfo.inductInfo (Is s)) := by rw [hi]; simp
              obtain ⟨_, rfl⟩ := List.mem_ofFn.mp this
              rw [hi] at h1; cases h1
          | cons d' L' =>
            rw [hf] at h1
            obtain rfl : d' = .ctorInfo c := (List.cons.inj h1).1
            obtain ⟨l, hl, hh⟩ := head_flatten hf
            obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hl
            rw [List.head?_eq_getElem?, List.getElem?_ofFn] at hh
            split at hh
            · rename_i h0
              have := ConstantInfo.ctorInfo.inj (Option.some.inj hh)
              rw [← this]; exact (hb.ctor s ⟨0, h0⟩).2.2.2.1
            · cases hh
  | @quot _ _ _ _ _ qs _ _ _ _ _ _ _ _ ih =>
    cases hq : qs.reverse with
    | nil => rw [hq] at hP; exact ih hP
    | cons q L => rw [hq] at hP; cases hP

/-- **Attack 5: an export read backwards has no typed environment.** Its newest block is `Nat.rec, Nat.succ, Nat.zero, Nat`, say. So the
stage with the conclusion about `P` itself is false for every acceptance that is given the ordinary export. -/
theorem natural_order_untyped {r : RecursorVal} {c : ConstructorVal} (hc : c.cidx ≠ 0) {P : List ConstantInfo} {e : Lean.Expr} :
    ¬ TypedMain (.recInfo r :: .ctorInfo c :: P) e :=
  fun ⟨_, _, _, _, _, h, _⟩ => hc (ctor_after_rec h.prog rfl)

end Repair2

end TypingLink