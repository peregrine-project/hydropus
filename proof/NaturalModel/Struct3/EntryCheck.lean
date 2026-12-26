import NaturalModel.Struct3.EmitDefK
import NaturalModel.Struct3.EmitFwd
import NaturalModel.Struct3.LenvTransfer

set_option autoImplicit false

/-!
# One theorem for every program: the bridge as a Boolean check on the output of `#erase`

`entryCheck` reads the program that the pure path of `#erase`'s entry point returns (`route`, a function the
kernel evaluates since the eraser keeps its maps as association lists) and checks, by evaluation:

* the declarations agree with the model's λ□ declarations up to binder names and projection names
  (`noProjs`; `equiv_noProjs`: λ□ evaluation reads neither), with the parameter boxes of
  `ParBox.mapLenv np` (`gdEqB`);
* the emitted main term `tb` evaluates (fuel `n`) to the constructor value `construct i c []`;
* either the emitted main term is the erasure `erS` up to binder names and parameter boxes (the
  α-check), or that erasure (computed as `erSS`) evaluates to the same constructor value (the run
  check).

`vdecide_entry` is the meta-theorem of the glued model for every program `e` and every translation `t` in an
environment assembled by `Asm`: from `entryCheck … = true` it concludes that the entry point returns
a program whose main term evaluates to `construct i c []`, and that the denotation of `t` is that
of `ttrue`. Per program, the bridge, the run of the entry point and the run of the emitted term are
one Boolean evaluation (`decide +kernel`); no per-program lemma relates the two erasures.
-/

namespace NaturalModel.Struct3.EntryCheck

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (erS erSS erSS_eq pfL pfL_ok InFrag Uses Allow)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.Multi
open NaturalModel.Struct3.EmitTLP (lbEqB lbEqB_sound)
open NaturalModel.Struct3.ListProp (isCtorVal eq_of_isCtorVal)

universe u

/-! ## Boolean equality of λ□ declarations -/

/-- Pointwise Boolean equality of lists. -/
def listEqB {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && listEqB f as bs
  | _, _ => false

theorem listEqB_sound {α : Type} {f : α → α → Bool} (hf : ∀ a b, f a b = true → a = b) :
    ∀ {as bs : List α}, listEqB f as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [listEqB, Bool.and_eq_true] at h
    rw [hf a b h.1, listEqB_sound hf h.2]
  | [], _ :: _, h => by simp [listEqB] at h
  | _ :: _, [], h => by simp [listEqB] at h

def optEqB {α : Type} (f : α → α → Bool) : Option α → Option α → Bool
  | none, none => true
  | some a, some b => f a b
  | _, _ => false

theorem optEqB_sound {α : Type} {f : α → α → Bool} (hf : ∀ a b, f a b = true → a = b) :
    ∀ {a b : Option α}, optEqB f a b = true → a = b
  | none, none, _ => rfl
  | some a, some b, h => by rw [hf a b h]
  | none, some _, h => by simp [optEqB] at h
  | some _, none, h => by simp [optEqB] at h

def elimEqB : AllowedEliminations → AllowedEliminations → Bool
  | .IntoSProp, .IntoSProp | .IntoPropSProp, .IntoPropSProp
  | .IntoSetPropSProp, .IntoSetPropSProp | .IntoAny, .IntoAny => true
  | _, _ => false

theorem elimEqB_sound : ∀ {a b : AllowedEliminations}, elimEqB a b = true → a = b := by
  intro a b h; cases a <;> cases b <;> first | rfl | simp [elimEqB] at h

def recKEqB : RecursivityKind → RecursivityKind → Bool
  | .finite, .finite | .cofinite, .cofinite | .bifinite, .bifinite => true
  | _, _ => false

theorem recKEqB_sound : ∀ {a b : RecursivityKind}, recKEqB a b = true → a = b := by
  intro a b h; cases a <;> cases b <;> first | rfl | simp [recKEqB] at h

def ctorEqB (a b : ConstructorBody) : Bool := decide (a.name = b.name) && decide (a.nargs = b.nargs)

theorem ctorEqB_sound (a b : ConstructorBody) (h : ctorEqB a b = true) : a = b := by
  obtain ⟨n, k⟩ := a; obtain ⟨n', k'⟩ := b
  simp only [ctorEqB, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [h.1, h.2]

def projEqB (a b : ProjectionBody) : Bool := decide (a.name = b.name)

theorem projEqB_sound (a b : ProjectionBody) (h : projEqB a b = true) : a = b := by
  obtain ⟨n⟩ := a; obtain ⟨n'⟩ := b
  simp only [projEqB, decide_eq_true_eq] at h
  rw [h]

def oneEqB (a b : OneInductiveBody) : Bool :=
  decide (a.name = b.name) && (a.propositional == b.propositional) && elimEqB a.kelim b.kelim &&
    listEqB ctorEqB a.ctors b.ctors && listEqB projEqB a.projs b.projs

theorem oneEqB_sound (a b : OneInductiveBody) (h : oneEqB a b = true) : a = b := by
  obtain ⟨n, p, k, cs, ps⟩ := a; obtain ⟨n', p', k', cs', ps'⟩ := b
  simp only [oneEqB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  rw [h1, h2, elimEqB_sound h3, listEqB_sound ctorEqB_sound h4, listEqB_sound projEqB_sound h5]

def mutEqB (a b : MutualInductiveBody) : Bool :=
  recKEqB a.finite b.finite && decide (a.npars = b.npars) && listEqB oneEqB a.bodies b.bodies

theorem mutEqB_sound (a b : MutualInductiveBody) (h : mutEqB a b = true) : a = b := by
  obtain ⟨f, n, bs⟩ := a; obtain ⟨f', n', bs'⟩ := b
  simp only [mutEqB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [recKEqB_sound h1, h2, listEqB_sound oneEqB_sound h3]

def gdeclEqB : GlobalDecl → GlobalDecl → Bool
  | .constantDecl ⟨a⟩, .constantDecl ⟨b⟩ => optEqB lbEqB a b
  | .inductiveDecl a, .inductiveDecl b => mutEqB a b
  | _, _ => false

theorem gdeclEqB_sound : ∀ (a b : GlobalDecl), gdeclEqB a b = true → a = b
  | .constantDecl ⟨a⟩, .constantDecl ⟨b⟩, h => by
    rw [optEqB_sound (fun _ _ => lbEqB_sound) h]
  | .inductiveDecl a, .inductiveDecl b, h => by rw [mutEqB_sound a b h]
  | .constantDecl _, .inductiveDecl _, h => by simp [gdeclEqB] at h
  | .inductiveDecl _, .constantDecl _, h => by simp [gdeclEqB] at h

/-- Boolean equality of λ□ declaration lists. -/
def gdEqB : GlobalDeclarations → GlobalDeclarations → Bool :=
  listEqB (fun a b => (a.1 == b.1) && gdeclEqB a.2 b.2)

theorem gdEqB_sound {a b : GlobalDeclarations} (h : gdEqB a b = true) : a = b := by
  refine listEqB_sound ?_ h
  intro x y hxy
  obtain ⟨kx, dx⟩ := x; obtain ⟨ky, dy⟩ := y
  simp only [Bool.and_eq_true] at hxy
  rw [ParBox.kername_eq_of_beq _ _ hxy.1, gdeclEqB_sound _ _ hxy.2]

/-! ## Declarations up to projection names -/

/-- A λ□ body without projection names. -/
def clearB (b : OneInductiveBody) : OneInductiveBody := { b with projs := [] }

def clearD : Kername × GlobalDecl → Kername × GlobalDecl
  | (kn, .inductiveDecl mib) => (kn, .inductiveDecl { mib with bodies := mib.bodies.map clearB })
  | d => d

/-- The declarations with the projection names removed (λ□ evaluation does not read them). -/
def noProjs (l : GlobalDeclarations) : GlobalDeclarations := l.map clearD

theorem clearD_fst (d : Kername × GlobalDecl) : (clearD d).1 = d.1 := by
  obtain ⟨kn, d⟩ := d; cases d <;> rfl

theorem find_noProjs (l : GlobalDeclarations) (kn : Kername) :
    (noProjs l).find? (·.1 == kn) = (l.find? (·.1 == kn)).map clearD := by
  unfold noProjs
  rw [List.find?_map]
  congr 2
  funext d
  simp [clearD_fst]

theorem lookupConst_noProjs (l : GlobalDeclarations) (kn : Kername) :
    lookupConst (noProjs l) kn = lookupConst l kn := by
  unfold lookupConst
  rw [find_noProjs]
  cases h : l.find? (·.1 == kn) with
  | none => rfl
  | some d =>
    obtain ⟨kn', d⟩ := d
    cases d <;> rfl

theorem lookupInd_noProjs (l : GlobalDeclarations) (ind : InductiveId) :
    lookupInd (noProjs l) ind =
      (lookupInd l ind).map (fun x => ({ x.1 with bodies := x.1.bodies.map clearB }, clearB x.2)) := by
  unfold lookupInd
  rw [find_noProjs]
  cases h : l.find? (·.1 == ind.mutualBlockName) with
  | none => rfl
  | some d =>
    obtain ⟨kn', d⟩ := d
    cases d with
    | constantDecl _ => rfl
    | inductiveDecl mib =>
      simp only [Option.map_some, clearD, List.getElem?_map]
      cases mib.bodies[ind.idx]? <;> rfl

/-- **Removing projection names keeps every lookup that λ□ evaluation reads.** -/
theorem equiv_noProjs (l : GlobalDeclarations) : LenvTransfer.LenvEquiv l (noProjs l) where
  const kn := (lookupConst_noProjs l kn).symm
  ctor ind c := by
    unfold ctorIsPropParsDecl lookupCtor
    rw [lookupInd_noProjs]
    cases lookupInd l ind with
    | none => rfl
    | some x => obtain ⟨mib, oib⟩ := x; simp [clearB]
  ind ind := by
    unfold indIsPropAndPars
    rw [lookupInd_noProjs]
    cases lookupInd l ind with
    | none => rfl
    | some x => obtain ⟨mib, oib⟩ := x; simp [clearB]
  ctorN ind c := by
    unfold lookupCtor
    rw [lookupInd_noProjs]
    cases lookupInd l ind with
    | none => rfl
    | some x => obtain ⟨mib, oib⟩ := x; simp [clearB]

/-! ## The program of the pure path -/

/-- The declarations and the main term that the pure path of `#erase`'s entry point returns, if it returns
an untyped program with a main term. -/
def routeProg (view : Erasure.EnvView) (cfg : Erasure.ErasureConfig) (e : Lean.Expr) :
    Option (GlobalDeclarations × LBTerm) :=
  match Erasure.route view cfg e with
  | .viaPure (.ok (.untyped lenv (some tb), _)) => some (lenv, tb)
  | _ => none

theorem routeProg_entry {view : Erasure.EnvView} {cfg : Erasure.ErasureConfig} {e : Lean.Expr}
    {lenv : GlobalDeclarations} {tb : LBTerm} (h : routeProg view cfg e = some (lenv, tb)) :
    ∃ inl, Erasure.eraseEntry view cfg e = pure (.untyped lenv (some tb), inl) := by
  unfold routeProg at h
  split at h
  · rename_i lenv' tb' inl hr
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨inl, by simp only [Erasure.eraseEntry, hr]⟩
  · simp at h

/-! ## The check -/

/-- **The bridge check on the output of `#erase`.** `lenvS` are the model's λ□ declarations (without
parameters), `np` the parameter counts of the emitted blocks, `s` the erasure `erS` of the term
(`erSS`, which the kernel evaluates), `n` the fuel of the λ□ evaluator. -/
def entryCheck (n : Nat) (view : Erasure.EnvView) (cfg : Erasure.ErasureConfig) (e : Lean.Expr)
    (np : Kername → Nat) (lenvS : GlobalDeclarations) (s : LBTerm) (i : InductiveId) (c : Nat) :
    Bool :=
  match routeProg view cfg e with
  | some (lenvE, tb) =>
    gdEqB (Anon.mapLenvA (noProjs lenvE)) (Anon.mapLenvA (ParBox.mapLenv np lenvS)) &&
      isCtorVal i c (NaturalModel.LBEvalFuel.lbEvalEnv n lenvE tb) &&
      (lbEqB (Anon.an tb) (Anon.an (ParBox.ap np s)) ||
        isCtorVal i c (NaturalModel.LBEvalFuel.lbEvalEnv n lenvS s))
  | none => false

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- **The meta-theorem for every program that `#erase`'s entry point emits, with the bridge checked
on its output.** For every Lean term `e` and every closed, typed term `t` of the fragment in an
environment assembled by `Asm` over `ρ`, if `entryCheck` accepts, then the pure path of
the entry point returns a program whose main term evaluates to `construct i c []` in its own
declarations, and the denotation of `t` is that of `ttrue` (`hfo`: `construct i c []` realizes
only the denotation of `ttrue`). `s` is the erasure `erS` of `t` in a form the kernel evaluates
(`erSS` by `erSS_eq`, or a computed normal form). -/
theorem vdecide_entry {ρ : RParams} {L : List (GBlk ρ)} (hL : LOK L) (hB : BEnv ρ) {ζ : Sigs}
    {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (hA : Asm hm hi L E H Ep)
    (A : Allow ζ) (np : Kername → Nat) {view : Erasure.EnvView} {cfg : Erasure.ErasureConfig}
    {e : Lean.Expr} {t tB ttrue : Expr ζ 0 0} (hty : E[.nil] ⊢ t : tB) (hfr : InFrag t)
    (hu : Uses (pfL E) A Ctx.nil t) {i : InductiveId} {c : Nat}
    (hfo : ∀ o, (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Ctx.nil tB Fin.elim0))
      o (.construct i c List.nil) → o = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0)
    {s : LBTerm} (hs : erS Ep (pfL E) Ctx.nil t = s)
    (n : Nat) (hchk : entryCheck n view cfg e np ρ.lenv s i c = true) :
    (∃ lenvE tb inl, Erasure.eraseEntry view cfg e = pure (.untyped lenvE (some tb), inl) ∧
      LBEval ρ.fl lenvE tb (.construct i c List.nil)) ∧
    den E (MR hm hi ρ) H ν0 Ctx.nil t Fin.elim0 = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0 := by
  unfold entryCheck at hchk
  split at hchk
  · rename_i lenvE tb hr
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
    obtain ⟨⟨hd, hv⟩, hb⟩ := hchk
    obtain ⟨inl, hrun⟩ := routeProg_entry hr
    have hvE : LBEval ρ.fl lenvE tb (.construct i c List.nil) := by
      rw [hB.fl]
      exact NaturalModel.LBEvalFuel.lbEvalEnv_sound (eq_of_isCtorVal hv)
    refine ⟨⟨lenvE, tb, inl, hrun, hvE⟩, ?_⟩
    rcases hb with ha | hw
    · let ρE : RParams := ⟨ρ.fl, noProjs lenvE, ρ.pairV, ρ.nodeV⟩
      rw [← hs] at ha
      exact EmitDefK.vdecide_alpha_parA hm hi hL hB hA A np (ρE := ρE) rfl (gdEqB_sound hd) hty
        hfr hu hfo (lbEqB_sound ha) (LenvTransfer.eval_transfer (equiv_noProjs lenvE) hvE)
    · have hw' : Ev ρ (erS Ep (pfL E) Ctx.nil t) (.construct i c List.nil) := by
        rw [hs]
        show LBEval ρ.fl ρ.lenv _ _
        rw [hB.fl]
        exact NaturalModel.LBEvalFuel.lbEvalEnv_sound (eq_of_isCtorVal hw)
      have h := hA.inv hm hi hL hB
      exact vdecide_asm hm hi hL hB hA A (pfL_ok h.1) hty hfr hu hfo hw'
  · simp at hchk

end NaturalModel.Struct3.EntryCheck
