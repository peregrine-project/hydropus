import EraseProof.Machine.Iface7.KnFrame
import EraseProof.Machine.Iface6.NoLimbsRun

/-!
# The result frame of the traversal's runs, for `noLimbs`

`noLimbs t` says that no λ of the λ□ term `t` is named `limbs`. The relation `ErasesMR` does not give
it for the output of the eraser: the rule `litVal` relates `2 ^ 62` to `enc (2 ^ 62)`, a λ named
`limbs`. The eraser itself never builds a λ named `limbs`: large literals are split by
`natLimbSplit` into a Lean term without λ before erasure, and every λ the eraser
builds is named by `binderNameOf`, `.anon` or the fixed names of `natRecMachineBody`
(`Iface6/NoLimbsT.lean`). This file gives the frame for that induction: a triple whose
post-condition speaks of the run's result.

* `ResIn pc C I P x`: every run of `x` in a context satisfying `C`, from a state satisfying `I`,
  returns a result satisfying `P` and ends in a state satisfying `I`;
* the glue: `ResIn.pure`, `ResIn.bind`, `ResIn.read_bind`, `ResIn.ite`, `ResIn.withReader`,
  `ResIn.liftM`, `ResIn.of_invIn` (an invariant frame with a trivial result),
  `ResIn.mono`, `ResIn.foldlM_list`;
* the arms: `ResIn.visitLambda` (`mkLambda` keeps `noLimbs`), `ResIn.visitLet` (`mkLetIn`),
  `ResIn.visitLiteral` (`nat := .machine`: a primitive integer or the run on the limb split),
  `ResIn.visitAppArgs`, and the
  dispatch `ResIn.visitExpr_succ` (an erasable term is `□`, a free variable is itself).

The invariant for the stored bodies is `envNoLimbsB st.gdecls = true` (`NoLimbsI`); it reads only
the λ□ environment, so every arm that pushes no declaration keeps it.

The other arms and the induction on the fuel are in the files `Res*.lean` of this directory.

Counterpart: none (MetaRocq's λ□ has no machine-integer encoding of literals).
-/

open Lean Erasure EraseProof AsmNat Middle.LBoxNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface6 EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps TravFrame

/-- **The result frame of a run**: every run of `x`, in a context satisfying `C`, from a state
satisfying `I`, returns a result satisfying `P` and ends in a state satisfying `I`.
Counterpart: none. -/
def ResIn (pc : PureCtx) (C : TravCtx → Prop) (I : ErasureState → Prop) {α : Type}
    (P : α → Prop) (x : EraseT PureM α) : Prop :=
  ∀ st tc ps r st' ps', C tc → I st → x.runPure st tc pc ps = .ok ((r, st'), ps') → P r ∧ I st'

/-- The invariant for the stored bodies: no body of the λ□ environment has a λ named `limbs`. -/
def NoLimbsI (st : ErasureState) : Prop := envNoLimbsB st.gdecls = true

/-- `NoLimbsI` reads only the λ□ environment. -/
theorem noLimbsI_reads : IReads NoLimbsI := by
  intro s s' _ _ hg h
  unfold NoLimbsI at h ⊢
  rw [hg]
  exact h

section
variable {pc : PureCtx} {C : TravCtx → Prop} {I : ErasureState → Prop}

theorem ResIn.mono {α : Type} {P P' : α → Prop} {x : EraseT PureM α} (h : ResIn pc C I P x)
    (hP : ∀ a, P a → P' a) : ResIn pc C I P' x :=
  fun st tc ps r st' ps' hC hs hr =>
    let h' := h st tc ps r st' ps' hC hs hr
    ⟨hP r h'.1, h'.2⟩

/-- An invariant frame with a result that holds outright. -/
theorem ResIn.of_invIn {α : Type} {P : α → Prop} {x : EraseT PureM α} (h : InvIn pc C I x)
    (hP : ∀ a, P a) : ResIn pc C I P x :=
  fun st tc ps r st' ps' hC hs hr => ⟨hP r, h st tc ps r st' ps' hC hs hr⟩

theorem ResIn.toInvIn {α : Type} {P : α → Prop} {x : EraseT PureM α} (h : ResIn pc C I P x) :
    InvIn pc C I x :=
  fun st tc ps r st' ps' hC hs hr => (h st tc ps r st' ps' hC hs hr).2

theorem ResIn.pure {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ResIn pc C I P (Pure.pure a : EraseT PureM α) := by
  intro st tc ps r st' ps' _ hs hr
  cases hr
  exact ⟨ha, hs⟩

/-- **Sequencing**: the continuation runs on a result satisfying the first post-condition. -/
theorem ResIn.bind {α β : Type} {Pa : α → Prop} {P : β → Prop} {x : EraseT PureM α}
    {k : α → EraseT PureM β} (hx : ResIn pc C I Pa x) (hk : ∀ a, Pa a → ResIn pc C I P (k a)) :
    ResIn pc C I P (x >>= k) := by
  intro st tc ps r st' ps' hC hs h
  rw [runPure_bind] at h
  obtain ⟨⟨⟨a, st₁⟩, ps₁⟩, h1, h2⟩ := OracleWhnf.ok_of_bind h
  obtain ⟨ha, hs₁⟩ := hx _ _ _ _ _ _ hC hs h1
  exact hk a ha _ _ _ _ _ _ hC hs₁ h2

theorem ResIn.read_bind {α : Type} {P : α → Prop} {k : TravCtx → EraseT PureM α}
    (hk : ∀ tc, C tc → ResIn pc C I P (k tc)) : ResIn pc C I P (read >>= k) := by
  intro st tc ps r st' ps' hC hs h
  rw [runPure_read_bind] at h
  exact hk tc hC _ _ _ _ _ _ hC hs h

theorem ResIn.ite {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : EraseT PureM α}
    (ha : c → ResIn pc C I P a) (hb : ¬c → ResIn pc C I P b) :
    ResIn pc C I P (if c then a else b) := by
  split
  · exact ha ‹c›
  · exact hb ‹¬c›

theorem ResIn.withReader {C' : TravCtx → Prop} {α : Type} {P : α → Prop} {f : TravCtx → TravCtx}
    {x : EraseT PureM α} (hf : ∀ tc, C tc → C' (f tc)) (hx : ResIn pc C' I P x) :
    ResIn pc C I P (withReader f x) := by
  intro st tc ps r st' ps' hC hs h
  rw [runPure_withReader] at h
  exact hx _ _ _ _ _ _ (hf tc hC) hs h

/-- A lifted run of the pure backend keeps the state; its result is any. -/
theorem ResIn.liftM {α : Type} {P : α → Prop} {x : PureM α} (hP : ∀ a, P a) :
    ResIn pc C I P (_root_.liftM x : EraseT PureM α) :=
  ResIn.of_invIn InvIn.liftM hP

/-- A lifted run that fails. -/
theorem ResIn.throwM {α : Type} {P : α → Prop} (err : EraseError) :
    ResIn pc C I P (_root_.liftM (throw err : PureM α) : EraseT PureM α) :=
  fun st tc ps r st' ps' _ hs hr => RegisterInd.HT.throwM (tc := tc) (pc := pc) (I := I)
    (Q := fun r s => P r ∧ I s) err st ps r st' ps' hs hr

/-- **A left fold over a list whose steps keep a predicate of the accumulator.** -/
theorem ResIn.foldlM_list {α β : Type} {P : β → Prop} {f : β → α → EraseT PureM β} {L : List α}
    (hf : ∀ a ∈ L, ∀ b, P b → ResIn pc C I P (f b a)) (b : β) (hb : P b) :
    ResIn pc C I P (L.foldlM f b) := by
  induction L generalizing b with
  | nil => exact ResIn.pure hb
  | cons a L ih =>
    rw [List.foldlM_cons]
    exact ResIn.bind (hf a (by simp) b hb) fun b' hb' =>
      ih (fun a' ha' => hf a' (by simp [ha'])) b' hb'

/-! ## The arms of `visitExpr` that build no declaration, for `noLimbs` -/

/-- `mkLambda` returns a λ whose body is the given body abstracted: `noLimbs` is kept. -/
theorem ResIn.mkLambda {x : FVarId} {body : LBTerm} (hb : noLimbs body = true) :
    ResIn pc C I (fun r => noLimbs r = true) (Erasure.mkLambda (m := PureM) x body) := by
  intro st tc ps r st' ps' _ hs hr
  have hst : st' = st := by
    unfold Erasure.mkLambda at hr
    rw [runPure_bind] at hr
    obtain ⟨⟨⟨nm, st₁⟩, ps₁⟩, hn, h⟩ := OracleWhnf.ok_of_bind hr
    obtain ⟨n, -, rfl, -⟩ := fvar_to_name_ok hn
    cases h
    rfl
  grind [noLimbs_mkLambda_run]

/-- `mkLetIn` returns a `let` whose binder is named by `binderNameOf`: `noLimbs` is kept. -/
theorem ResIn.mkLetIn {x : FVarId} {val body : LBTerm} (hv : noLimbs val = true)
    (hb : noLimbs body = true) :
    ResIn pc C I (fun r => noLimbs r = true) (Erasure.mkLetIn (m := PureM) x val body) := by
  intro st tc ps r st' ps' _ hs hr
  have hst : st' = st := by
    unfold Erasure.mkLetIn at hr
    rw [runPure_bind] at hr
    obtain ⟨⟨⟨nm, st₁⟩, ps₁⟩, hn, h⟩ := OracleWhnf.ok_of_bind hr
    obtain ⟨n, -, rfl, -⟩ := fvar_to_name_ok hn
    cases h
    rfl
  grind [noLimbs_mkLetIn_run]

/-- **The λ step returns a term without a λ named `limbs`** when the run on the opened body does
(`visitLambda`; `mkLambda` names its binder by `binderNameOf`). Counterpart: none. -/
theorem ResIn.visitLambda {cfg : ErasureConfig} {fuel : Nat} {x : Name} {A b : Lean.Expr}
    {bi : BinderInfo}
    (hV : ∀ y : FVarId, ResIn pc (fun tc => tc.config = cfg) I (fun r => noLimbs r = true)
      (visitExpr (m := PureM) fuel (Backend.instantiate1 (m := PureM) b (.fvar y)))) :
    ResIn pc (fun tc => tc.config = cfg) I (fun r => noLimbs r = true)
      (Erasure.visitLambda (m := PureM) (fuel + 1) (.lam x A b bi)) := by
  rw [Erasure.visitLambda]
  unfold Erasure.lambdaMonocular Erasure.withLocalDecl
  dsimp only
  refine ResIn.bind (Pa := fun _ => True) (ResIn.liftM fun _ => trivial) fun y _ => ?_
  refine ResIn.withReader (C' := fun tc => tc.config = cfg) (fun tc h => h) ?_
  exact ResIn.bind (hV y) fun t ht => ResIn.mkLambda ht

/-- **The let step returns a term without a λ named `limbs`** when the runs on the value and
the opened body do (`visitLet`). Counterpart: none. -/
theorem ResIn.visitLet {cfg : ErasureConfig} {fuel : Nat} {x : Name} {A v b : Lean.Expr}
    {nd : Bool}
    (hv : ResIn pc (fun tc => tc.config = cfg) I (fun r => noLimbs r = true)
      (visitExpr (m := PureM) fuel v))
    (hV : ∀ y : FVarId, ResIn pc (fun tc => tc.config = cfg) I (fun r => noLimbs r = true)
      (visitExpr (m := PureM) fuel (Backend.instantiate1 (m := PureM) b (.fvar y)))) :
    ResIn pc (fun tc => tc.config = cfg) I (fun r => noLimbs r = true)
      (Erasure.visitLet (m := PureM) (fuel + 1) (.letE x A v b nd)) := by
  rw [Erasure.visitLet]
  unfold Erasure.letMonocular Erasure.withLocalDef
  dsimp only
  refine ResIn.bind (Pa := fun _ => True) (ResIn.liftM fun _ => trivial) fun y _ => ?_
  refine ResIn.withReader (C' := fun tc => tc.config = cfg) (fun tc h => h) ?_
  exact ResIn.bind hv fun t ht => ResIn.bind (hV y) fun t' ht' => ResIn.mkLetIn ht ht'

/-- **The literal step at `nat := .machine`**: a primitive integer, or the run on the limb split
(a Lean term). Counterpart: none (the machine encoding of literals). -/
theorem ResIn.visitLiteral {cfg : ErasureConfig} (hnat : cfg.nat = .machine) {fuel : Nat}
    {l : Literal}
    (hV : ∀ n, ResIn pc (fun tc => tc.config = cfg) I (fun r => noLimbs r = true)
      (visitExpr (m := PureM) fuel (natLimbSplit n))) :
    ResIn pc (fun tc => tc.config = cfg) I (fun r => noLimbs r = true)
      (Erasure.visitLiteral (m := PureM) (fuel + 1) l) := by
  rw [Erasure.visitLiteral]
  refine ResIn.read_bind fun tc hC => ?_
  rw [hC, hnat]
  cases l with
  | natVal n =>
    dsimp only
    split
    · exact ResIn.pure rfl
    · exact hV n
  | strVal _ =>
    intro st tc' ps r st' ps' _ hs hr
    cases hr
    exact ⟨rfl, hs⟩

/-- **The arguments of an application**: the fold builds applications of the head to the
arguments' results. Counterpart: none. -/
theorem ResIn.visitAppArgs {fuel : Nat} {f : LBTerm} {args : Array Lean.Expr}
    (hf : noLimbs f = true)
    (hV : ∀ a ∈ args, ResIn pc C I (fun r => noLimbs r = true) (visitExpr (m := PureM) fuel a)) :
    ResIn pc C I (fun r => noLimbs r = true)
      (Erasure.visitAppArgs (m := PureM) (fuel + 1) f args) := by
  rw [Erasure.visitAppArgs, ← Array.foldlM_toList]
  refine ResIn.foldlM_list (P := fun r => noLimbs r = true) (fun a ha b hb => ?_) f hf
  exact ResIn.bind (hV a (Array.mem_toList_iff.1 ha)) fun t ht =>
    ResIn.pure (by simp [noLimbs, hb, ht])

/-- **An application whose head is no constant** (`visitApp`, second branch). Counterpart:
none. -/
theorem ResIn.visitApp_head {fuel : Nat} {e : Lean.Expr} {Q : Lean.Expr → Prop}
    (hnc : ∀ c us, e.getAppFn ≠ .const c us) (hQ0 : Q (mkSort .zero)) (hsp : FrameM.SpineArgs Q e)
    (hf : ResIn pc C I (fun r => noLimbs r = true) (visitExpr (m := PureM) (fuel + 1) e.getAppFn))
    (ha : ∀ a, Q a → ResIn pc C I (fun r => noLimbs r = true) (visitExpr (m := PureM) fuel a)) :
    ResIn pc C I (fun r => noLimbs r = true) (Erasure.visitApp (m := PureM) (fuel + 2) e) := by
  rw [Erasure.visitApp]
  split
  · rename_i c us h
    exact absurd h (hnc c us)
  · rw [FrameM.withApp_eq]
    refine ResIn.bind hf fun t ht => ?_
    exact ResIn.visitAppArgs ht (fun a ha' => ha a (FrameM.withApp_args hQ0 hsp a ha'))

/-- **The dispatch of `visitExpr`**: an erasable term returns `□`, a free variable itself, and
the other constructors the run of their arm. Counterpart: none. -/
theorem ResIn.visitExpr_succ {fuel : Nat} {e : Lean.Expr}
    (happ : ∀ f a, e = .app f a →
      ResIn pc C I (fun r => noLimbs r = true) (Erasure.visitApp (m := PureM) fuel e))
    (hconst : ∀ c us, e = .const c us →
      ResIn pc C I (fun r => noLimbs r = true) (Erasure.visitApp (m := PureM) fuel e))
    (hproj : ∀ s i b, e = .proj s i b →
      ResIn pc C I (fun r => noLimbs r = true) (Erasure.visitProj (m := PureM) fuel s i b))
    (hmd : ∀ d b, e = .mdata d b →
      ResIn pc C I (fun r => noLimbs r = true) (visitExpr (m := PureM) fuel b))
    (hlam : ∀ x A b bi, e = .lam x A b bi →
      ResIn pc C I (fun r => noLimbs r = true) (Erasure.visitLambda (m := PureM) fuel e))
    (hlet : ∀ x A v b nd, e = .letE x A v b nd →
      ResIn pc C I (fun r => noLimbs r = true) (Erasure.visitLet (m := PureM) fuel e))
    (hlit : ∀ l, e = .lit l →
      ResIn pc C I (fun r => noLimbs r = true) (Erasure.visitLiteral (m := PureM) fuel l)) :
    ResIn pc C I (fun r => noLimbs r = true) (visitExpr (m := PureM) (fuel + 1) e) := by
  rw [Erasure.visitExpr.eq_def]
  dsimp only
  refine ResIn.read_bind fun _ _ => ?_
  refine ResIn.read_bind fun _ _ => ?_
  refine ResIn.bind (Pa := fun _ => True) (ResIn.liftM fun _ => trivial) fun er _ => ?_
  refine ResIn.ite (fun _ => ResIn.pure rfl) (fun _ => ?_)
  cases e with
  | app f a => exact happ f a rfl
  | const c us => exact hconst c us rfl
  | proj s i b => exact hproj s i b rfl
  | mdata d b => exact hmd d b rfl
  | lam x A b bi => exact hlam x A b bi rfl
  | letE x A v b nd => exact hlet x A v b nd rfl
  | lit l => exact hlit l rfl
  | fvar _ => exact ResIn.pure rfl
  | forallE _ _ _ _ => exact ResIn.throwM _
  | mvar _ => exact ResIn.throwM _
  | bvar _ => exact ResIn.throwM _
  | sort _ => exact ResIn.throwM _

end

end EraseProof.Machine.Iface7
