import EraseProof.Machine.Iface5.RegIn
import EraseProof.Machine.Iface6.NoShadow

/-!
# The invariant frame of the traversal's runs, for distinct kernames

`NoShadow` of the eraser's output holds when the visit keeps the kernames of the λ□ environment
distinct (`noShadow_of_visitG`). Distinct kernames (`KnNodup`) are not a consequence of `StateOKMX`
(an entry may repeat a registered constant's
kername) and are not kept by `LenvExt`, so they cannot be part of the state predicate `R` of
`ExprSpecNR`. This file gives a separate frame, an invariant of the erasure state that is followed
through the monadic code, in the style of the registration frame `RegIn`:

* `InvIn pc C I x`: every run of `x` in a context satisfying `C`, from a state satisfying `I`,
  ends in a state satisfying `I`;
* the glue: `InvIn.of_keepsCG` (a run that keeps the registered constants, the inductives and the
  λ□ environment keeps an invariant that reads only them, `IReads`), `InvIn.pure`, `InvIn.bind`,
  `InvIn.read_bind`, `InvIn.ite`, `InvIn.withReader`, `InvIn.liftM`, `InvIn.getOrFail`,
  `InvIn.foldlM_list`, `InvIn.forIn_list`, `InvIn.fvar_to_name`;
* the arms that build no declaration: `InvIn.visitLambda`, `InvIn.visitLet`,
  `InvIn.visitLiteral`, `InvIn.visitAppArgs`;
* `KnI σ st`, the invariant for distinct kernames: the kernames are distinct, every entry is a
  registered constant's or a registered inductive's block, a registered constant has the kername
  of a declaration of the closure that is no block name, a registered inductive's block name is
  that of its declaration, and a registered inductive's block is registered whole. It reads only
  the registered constants, the inductives and the λ□ environment (`knI_reads`) and
  gives `KnNodup` (`KnI.nodup`);
* `KnI.pushReg`, `InvIn.addAxiom`, `InvIn.ensureAxiom`: registering a constant of the closure keeps
  `KnI`.

The other arms are in the files `Kn*.lean` of `Iface7` and `Iface8`.

Counterpart: MetaRocq's `fresh_global` (`MR common/theories/EnvironmentTyping.v`), the freshness
of each declaration that MetaRocq's `erase_global_deps` adds (`MR E/ErasureFunction.v:1602`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface6 EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps TravFrame

/-- **The invariant frame of a run**: every run of `x`, in a context satisfying `C`, from a
state satisfying `I`, ends in a state satisfying `I`. Counterpart: none (MetaRocq's
`erase_global_deps` is a function, its invariants are proved by induction on its argument). -/
def InvIn (pc : PureCtx) (C : TravCtx → Prop) (I : ErasureState → Prop) {α : Type}
    (x : EraseT PureM α) : Prop :=
  ∀ st tc ps r st' ps', C tc → I st → x.runPure st tc pc ps = .ok ((r, st'), ps') → I st'

/-- An invariant that reads only the registered constants, the inductives and the λ□
environment. -/
def IReads (I : ErasureState → Prop) : Prop :=
  ∀ s s', s'.constants = s.constants → s'.inductives = s.inductives → s'.gdecls = s.gdecls →
    I s → I s'

section
variable {pc : PureCtx} {C : TravCtx → Prop} {I : ErasureState → Prop}

/-- A run that keeps the registered constants, the inductives and the λ□ environment keeps an
invariant that reads only them. -/
theorem InvIn.of_keepsCG (hI : IReads I) {α : Type} {x : EraseT PureM α} (h : KeepsCG pc x) :
    InvIn pc C I x := by
  intro st tc ps r st' ps' _ hs hr
  obtain ⟨hc, hi, hg, -⟩ := h st tc ps r st' ps' hr
  exact hI st st' hc hi hg hs

theorem InvIn.pure {α : Type} (a : α) : InvIn pc C I (Pure.pure a : EraseT PureM α) := by
  intro st tc ps r st' ps' _ hs hr
  cases hr
  exact hs

/-- **Sequencing.** -/
theorem InvIn.bind {α β : Type} {x : EraseT PureM α} {k : α → EraseT PureM β}
    (hx : InvIn pc C I x) (hk : ∀ a, InvIn pc C I (k a)) : InvIn pc C I (x >>= k) := by
  intro st tc ps r st' ps' hC hs h
  rw [runPure_bind] at h
  obtain ⟨⟨⟨a, st₁⟩, ps₁⟩, h1, h2⟩ := OracleWhnf.ok_of_bind h
  exact hk a _ _ _ _ _ _ hC (hx _ _ _ _ _ _ hC hs h1) h2

theorem InvIn.read_bind {α : Type} {k : TravCtx → EraseT PureM α}
    (hk : ∀ tc, C tc → InvIn pc C I (k tc)) : InvIn pc C I (read >>= k) := by
  intro st tc ps r st' ps' hC hs h
  rw [runPure_read_bind] at h
  exact hk tc hC _ _ _ _ _ _ hC hs h

theorem InvIn.ite {α : Type} {c : Prop} [Decidable c] {a b : EraseT PureM α}
    (ha : c → InvIn pc C I a) (hb : ¬c → InvIn pc C I b) : InvIn pc C I (if c then a else b) := by
  split
  · exact ha ‹c›
  · exact hb ‹¬c›

theorem InvIn.withReader {C' : TravCtx → Prop} {α : Type} {f : TravCtx → TravCtx}
    {x : EraseT PureM α} (hf : ∀ tc, C tc → C' (f tc)) (hx : InvIn pc C' I x) :
    InvIn pc C I (withReader f x) := by
  intro st tc ps r st' ps' hC hs h
  rw [runPure_withReader] at h
  exact hx _ _ _ _ _ _ (hf tc hC) hs h

theorem InvIn.liftM {α : Type} {x : PureM α} : InvIn pc C I (_root_.liftM x : EraseT PureM α) := by
  intro st tc ps r st' ps' _ hs h
  obtain ⟨rfl, -⟩ := EraseProof.Machine.RunsP.liftM (tc := tc) (pc := pc) ⟨ps, ps', h⟩
  exact hs

theorem InvIn.getOrFail {γ : Type} [Inhabited γ] (o : Option γ) (msg : String) :
    InvIn pc C I (getOrFail (m := PureM) o msg) := by
  intro st tc ps r st' ps' _ hs h
  obtain ⟨rfl, -⟩ := RegisterInd.HT.getOrFail (tc := tc) (pc := pc) (I := (· = st)) o msg st ps r
    st' ps' rfl h
  exact hs

/-- **A left fold over a list keeps what its steps keep.** -/
theorem InvIn.foldlM_list {α β : Type} {f : β → α → EraseT PureM β} {L : List α}
    (hf : ∀ a ∈ L, ∀ b, InvIn pc C I (f b a)) (b : β) : InvIn pc C I (L.foldlM f b) := by
  induction L generalizing b with
  | nil => exact InvIn.pure b
  | cons a L ih =>
    rw [List.foldlM_cons]
    exact InvIn.bind (hf a (by simp) b) fun b' => ih (fun a' ha' => hf a' (by simp [ha'])) b'

/-- **A loop over a list (`forIn`) keeps what its steps keep.** -/
theorem InvIn.forIn_list {α β : Type} {L : List α} {f : α → β → EraseT PureM (ForInStep β)}
    (hf : ∀ a ∈ L, ∀ b, InvIn pc C I (f a b)) (b : β) : InvIn pc C I (forIn L b f) := by
  induction L generalizing b with
  | nil => exact InvIn.pure b
  | cons a L ih =>
    rw [List.forIn_cons]
    refine InvIn.bind (hf a (by simp) b) fun r => ?_
    cases r with
    | done b' => exact InvIn.pure _
    | yield b' => exact ih (fun a' ha' => hf a' (by simp [ha'])) b'

/-- `fvar_to_name` keeps every invariant. -/
theorem InvIn.fvar_to_name {x : FVarId} : InvIn pc C I (Erasure.fvar_to_name (m := PureM) x) := by
  unfold Erasure.fvar_to_name
  repeat' with_reducible_and_instances first
    | exact InvIn.pure _
    | exact InvIn.getOrFail _ _
    | refine InvIn.read_bind fun _ _ => ?_
    | refine InvIn.bind ?_ fun _ => ?_

/-! ## The arms of `visitExpr` that build no declaration -/

/-- **The λ step keeps what the run on the opened body keeps** (`visitLambda`). Counterpart: the
`tLambda` case of MetaRocq's `erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem InvIn.visitLambda {cfg : ErasureConfig} {fuel : Nat} {x : Name} {A b : Lean.Expr}
    {bi : BinderInfo}
    (hV : ∀ y : FVarId, InvIn pc (fun tc => tc.config = cfg) I
      (visitExpr (m := PureM) fuel (Backend.instantiate1 (m := PureM) b (.fvar y)))) :
    InvIn pc (fun tc => tc.config = cfg) I
      (Erasure.visitLambda (m := PureM) (fuel + 1) (.lam x A b bi)) := by
  rw [Erasure.visitLambda]
  unfold Erasure.lambdaMonocular Erasure.withLocalDecl Erasure.mkLambda
  dsimp only
  repeat' with_reducible_and_instances first
    | exact InvIn.pure _
    | exact InvIn.liftM
    | exact hV _
    | refine InvIn.bind ?_ fun _ => ?_
    | refine InvIn.withReader (C' := fun tc => tc.config = cfg) (fun tc h => h) ?_
    | exact InvIn.fvar_to_name

/-- **The let step keeps what the runs on the value and the opened body keep** (`visitLet`).
Counterpart: the `tLetIn` case of MetaRocq's `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`). -/
theorem InvIn.visitLet {cfg : ErasureConfig} {fuel : Nat} {x : Name} {A v b : Lean.Expr}
    {nd : Bool} (hv : InvIn pc (fun tc => tc.config = cfg) I (visitExpr (m := PureM) fuel v))
    (hV : ∀ y : FVarId, InvIn pc (fun tc => tc.config = cfg) I
      (visitExpr (m := PureM) fuel (Backend.instantiate1 (m := PureM) b (.fvar y)))) :
    InvIn pc (fun tc => tc.config = cfg) I
      (Erasure.visitLet (m := PureM) (fuel + 1) (.letE x A v b nd)) := by
  rw [Erasure.visitLet]
  unfold Erasure.letMonocular Erasure.withLocalDef Erasure.mkLetIn
  dsimp only
  repeat' with_reducible_and_instances first
    | exact InvIn.pure _
    | exact InvIn.liftM
    | exact hV _
    | refine InvIn.bind ?_ fun _ => ?_
    | refine InvIn.withReader (C' := fun tc => tc.config = cfg) (fun tc h => h) ?_
    | exact hv
    | exact InvIn.fvar_to_name

/-- **The literal step at `nat := .machine` keeps what the run on the limb split keeps**
(`visitLiteral`). Counterpart: none (the machine encoding of literals). -/
theorem InvIn.visitLiteral {cfg : ErasureConfig} (hnat : cfg.nat = .machine) {fuel : Nat}
    {l : Literal}
    (hV : ∀ n, InvIn pc (fun tc => tc.config = cfg) I (visitExpr (m := PureM) fuel (natLimbSplit n))) :
    InvIn pc (fun tc => tc.config = cfg) I (Erasure.visitLiteral (m := PureM) (fuel + 1) l) := by
  rw [Erasure.visitLiteral]
  refine InvIn.read_bind fun tc hC => ?_
  rw [hC, hnat]
  cases l with
  | natVal n =>
    dsimp only
    split
    · exact InvIn.pure _
    · exact hV n
  | strVal _ => exact InvIn.pure _

/-- **The arguments of an application keep what their runs keep** (`visitAppArgs`). -/
theorem InvIn.visitAppArgs {fuel : Nat} {f : LBTerm} {args : Array Lean.Expr}
    (hV : ∀ a ∈ args, InvIn pc C I (visitExpr (m := PureM) fuel a)) :
    InvIn pc C I (Erasure.visitAppArgs (m := PureM) (fuel + 1) f args) := by
  rw [Erasure.visitAppArgs, ← Array.foldlM_toList]
  refine InvIn.foldlM_list (fun a ha b => ?_) f
  exact InvIn.bind (hV a (Array.mem_toList_iff.1 ha)) fun _ => InvIn.pure _

/-- **An application whose head is no constant keeps what the runs on the head and the
arguments keep** (`visitApp`, second branch). Counterpart: the `tApp` case of
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem InvIn.visitApp_head {fuel : Nat} {e : Lean.Expr} {Q : Lean.Expr → Prop}
    (hnc : ∀ c us, e.getAppFn ≠ .const c us) (hQ0 : Q (mkSort .zero)) (hsp : FrameM.SpineArgs Q e)
    (hf : InvIn pc C I (visitExpr (m := PureM) (fuel + 1) e.getAppFn))
    (ha : ∀ a, Q a → InvIn pc C I (visitExpr (m := PureM) fuel a)) :
    InvIn pc C I (Erasure.visitApp (m := PureM) (fuel + 2) e) := by
  rw [Erasure.visitApp]
  split
  · rename_i c us h
    exact absurd h (hnc c us)
  · rw [FrameM.withApp_eq]
    refine InvIn.bind hf fun t => ?_
    exact InvIn.visitAppArgs (fun a ha' => ha a (FrameM.withApp_args hQ0 hsp a ha'))

/-- **The dispatch of `visitExpr`**: a run keeps what the run of the arm for the term's
constructor keeps (an erasable term, a free variable and the failing arms keep the state). -/
theorem InvIn.visitExpr_succ {fuel : Nat} {e : Lean.Expr}
    (happ : ∀ f a, e = .app f a → InvIn pc C I (Erasure.visitApp (m := PureM) fuel e))
    (hconst : ∀ c us, e = .const c us → InvIn pc C I (Erasure.visitApp (m := PureM) fuel e))
    (hproj : ∀ s i b, e = .proj s i b → InvIn pc C I (Erasure.visitProj (m := PureM) fuel s i b))
    (hmd : ∀ d b, e = .mdata d b → InvIn pc C I (visitExpr (m := PureM) fuel b))
    (hlam : ∀ x A b bi, e = .lam x A b bi → InvIn pc C I (Erasure.visitLambda (m := PureM) fuel e))
    (hlet : ∀ x A v b nd, e = .letE x A v b nd → InvIn pc C I (Erasure.visitLet (m := PureM) fuel e))
    (hlit : ∀ l, e = .lit l → InvIn pc C I (Erasure.visitLiteral (m := PureM) fuel l)) :
    InvIn pc C I (visitExpr (m := PureM) (fuel + 1) e) := by
  rw [Erasure.visitExpr.eq_def]
  dsimp only
  repeat' with_reducible_and_instances first
    | exact InvIn.pure _
    | exact InvIn.liftM
    | refine InvIn.read_bind fun _ _ => ?_
    | refine InvIn.bind ?_ fun _ => ?_
    | refine InvIn.ite (fun _ => ?_) (fun _ => ?_)
  cases e with
  | app f a => exact happ f a rfl
  | const c us => exact hconst c us rfl
  | proj s i b => exact hproj s i b rfl
  | mdata d b => exact hmd d b rfl
  | lam x A b bi => exact hlam x A b bi rfl
  | letE x A v b nd => exact hlet x A v b nd rfl
  | lit l => exact hlit l rfl
  | fvar _ => exact InvIn.pure _
  | forallE _ _ _ _ => exact InvIn.liftM
  | mvar _ => exact InvIn.liftM
  | bvar _ => exact InvIn.liftM
  | sort _ => exact InvIn.liftM

end

/-! ## The invariant for distinct kernames -/

/-- **The invariant for distinct kernames**: the kernames of the λ□ environment are distinct;
every entry is a registered constant's or the block of a registered inductive; a registered
constant has the kername of a declaration of the closure that is no block name; a registered
inductive is an inductive of the closure whose block name is its declaration's; the block of a
registered inductive is registered whole. The fields `entries` and `whole` are `StateOKMX`'s;
the others are the name parts of its `registered` and `inductives`, without the erasure
relations, so that the invariant holds at the intermediate states of `visitMutual`'s fixpoint
loop. `KnI` adds the clause on blocks; this part holds while the members of a block are registered one after the other.
Counterpart: `fresh_global` (MetaRocq, `MR common/theories/EnvironmentTyping.v`). -/
structure KnIOpen (σ : EvalEnv) (st : ErasureState) : Prop where
  nodup : KnNodup st.gdecls
  entries : ∀ d ∈ st.gdecls, (∃ c : Name, st.constants[c]? = some d.1) ∨
    ∃ (T : Name) (r : InductiveId × InductiveArgMasks), st.inductives[T]? = some r ∧
      r.1.mutualBlockName = d.1
  registered : ∀ c kn, st.constants[c]? = some kn → kn = toKername c ∧
    (findDecl σ.decls c).isSome ∧ KnNotBlock σ c
  inductives : ∀ (T : Name) (r : InductiveId × InductiveArgMasks), st.inductives[T]? = some r →
    ∃ iv, findDecl σ.decls T = some (.inductInfo iv) ∧ r.1.mutualBlockName = mutualBlockKername iv.all
  whole : ∀ (T : Name) (r : InductiveId × InductiveArgMasks), st.inductives[T]? = some r →
    ∀ iv, findDecl σ.decls T = some (.inductInfo iv) → ∀ n ∈ iv.all, (st.inductives[n]?).isSome

/-- **The invariant for distinct kernames**: `KnIOpen`, and the members of a block of definitions are registered together
(`BlockReg`, a clause of `StateOKMX`). -/
structure KnI (σ : EvalEnv) (st : ErasureState) : Prop extends KnIOpen σ st where
  blocks : BlockReg σ st

/-- `KnI` reads only the registered constants, the inductives and the λ□ environment. -/
theorem knI_reads (σ : EvalEnv) : IReads (KnI σ) := by
  intro s s' hc hi hg h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, h.blocks.congr hc⟩
  · rw [hg]; exact h.nodup
  · rw [hg, hc, hi]; exact h.entries
  · rw [hc]; exact h.registered
  · rw [hi]; exact h.inductives
  · rw [hi]; exact h.whole

/-- `KnI` gives distinct kernames. -/
theorem KnI.toNodup {σ : EvalEnv} {st : ErasureState} (h : KnI σ st) : KnNodup st.gdecls :=
  h.nodup

/-- **`KnI` at the empty state.** -/
theorem knI_empty (σ : EvalEnv) : KnI σ {} := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, .empty⟩
  · exact List.nodup_nil
  · intro d hd; exact absurd hd List.not_mem_nil
  · intro c kn h; simp at h
  · intro T r h; simp at h
  · intro T r h; simp at h

/-- **Registering an unregistered constant of the closure with its entry keeps `KnIOpen`**: the
entry's kername is fresh (an entry with it would be a registered constant's, the same constant by
`KernameInj`, or a block's, excluded by `KnNotBlock`). The sites: `addAxiom`, the value and
fixpoint branches of `visitMutual`, `addNatRecMachine`. Counterpart: `fresh_global` (MetaRocq,
`MR common/theories/EnvironmentTyping.v`). -/
theorem KnIOpen.pushReg {σ : EvalEnv} {st : ErasureState} (h : KnIOpen σ st)
    (hinj : KernameInj σ.decls) {c : Name} (hc : (findDecl σ.decls c).isSome)
    (hnb : KnNotBlock σ c) (hnew : st.constants[c]? = none) (g : GlobalDecl) :
    KnIOpen σ { st with constants := st.constants.insert c (toKername c),
                        gdecls := (toKername c, g) :: st.gdecls } := by
  have hfresh : ∀ d ∈ st.gdecls, d.1 ≠ toKername c := by
    intro d hd heq
    rcases h.entries d hd with ⟨c', hc'⟩ | ⟨T, r, hT, hbl⟩
    · obtain ⟨hk, hc'd, -⟩ := h.registered c' d.1 hc'
      have hcc : c' = c := hinj c' c hc'd hc (hk ▸ heq)
      subst hcc
      rw [hnew] at hc'
      cases hc'
    · obtain ⟨iv, hfT, hbn⟩ := h.inductives T r hT
      exact hnb iv ⟨_, (findDecl_eq_some hfT).1, rfl⟩ (by rw [← heq, ← hbl, hbn]; rfl)
  refine ⟨KnNodup.cons h.nodup hfresh, ?_, ?_, h.inductives, h.whole⟩
  · intro d hd
    rcases List.mem_cons.1 hd with rfl | hd'
    · left
      exact ⟨c, by simp⟩
    · rcases h.entries d hd' with ⟨c', hc'⟩ | hb
      · left
        refine ⟨c', ?_⟩
        rw [Erasure.AssocMap.getElem?_insert]
        split
        · rename_i hcc
          have := beq_iff_eq.1 hcc
          subst this
          rw [hnew] at hc'
          cases hc'
        · exact hc'
      · right
        exact hb
  · intro c' kn hc'
    rw [Erasure.AssocMap.getElem?_insert] at hc'
    split at hc'
    · rename_i hcc
      cases hc'
      have := beq_iff_eq.1 hcc
      subst this
      exact ⟨rfl, hc, hnb⟩
    · exact h.registered c' kn hc'

/-- **Registering a constant that can be registered alone (`RegAlone`) keeps `KnI`** (`KnIOpen.pushReg`). -/
theorem KnI.pushReg {σ : EvalEnv} {st : ErasureState} (h : KnI σ st)
    (hinj : KernameInj σ.decls) {c : Name} (hc : (findDecl σ.decls c).isSome)
    (hnb : KnNotBlock σ c) (hal : RegAlone σ c) (hnew : st.constants[c]? = none) (g : GlobalDecl) :
    KnI σ { st with constants := st.constants.insert c (toKername c),
                    gdecls := (toKername c, g) :: st.gdecls } :=
  ⟨h.toKnIOpen.pushReg hinj hc hnb hnew g, h.blocks.insert hal⟩

section
variable {pc : PureCtx} {C : TravCtx → Prop}

/-- **`addAxiom` keeps `KnI`** on a constant of the closure that is no block name (it fails on a
registered constant). Counterpart: `fresh_global` (MetaRocq,
`MR common/theories/EnvironmentTyping.v`). -/
theorem InvIn.addAxiom {σ : EvalEnv} {n : Name} (hinj : KernameInj σ.decls)
    (hn : (findDecl σ.decls n).isSome) (hnb : KnNotBlock σ n) (hal : RegAlone σ n) :
    InvIn pc C (KnI σ) (Erasure.addAxiom (m := PureM) n) := by
  intro st tc ps r st' ps' _ hs hr
  cases hnew : st.constants[n]? with
  | none =>
    rw [AsmNat.addAxiom_run hnew] at hr
    cases hr
    exact hs.pushReg hinj hn hnb hal hnew _
  | some kn =>
    exfalso
    have h : EraseProof.Machine.RunsP tc pc (Erasure.addAxiom (m := PureM) n) st r st' :=
      ⟨ps, ps', hr⟩
    unfold Erasure.addAxiom at h
    obtain ⟨st2, s2, h2, k2⟩ := h.bind
    obtain ⟨rfl, rfl⟩ := h2.get
    have hcn : s2.constants.contains n = true := by
      rw [Erasure.AssocMap.contains_iff_mem, Erasure.AssocMap.mem_iff_isSome_getElem?, hnew]
      rfl
    simp only [hcn, ↓reduceIte] at k2
    obtain ⟨u, s3, h3, -⟩ := k2.bind
    obtain ⟨-, ps₁, ps₁', h'⟩ := h3.liftM
    cases h'

/-- **`ensureAxiom` keeps `KnI`** (`addAxiom` on an unregistered constant). Counterpart:
`fresh_global` (MetaRocq, `MR common/theories/EnvironmentTyping.v`). -/
theorem InvIn.ensureAxiom {σ : EvalEnv} {n : Name} (hinj : KernameInj σ.decls)
    (hn : (findDecl σ.decls n).isSome) (hnb : KnNotBlock σ n) (hal : RegAlone σ n) :
    InvIn pc C (KnI σ) (Erasure.ensureAxiom (m := PureM) n) := by
  unfold Erasure.ensureAxiom
  repeat' with_reducible_and_instances first
    | exact InvIn.pure _
    | exact InvIn.addAxiom hinj hn hnb hal
    | refine InvIn.bind ?_ fun _ => ?_
    | refine InvIn.ite (fun _ => ?_) (fun _ => ?_)
    | exact InvIn.of_keepsCG (knI_reads σ) (KeepsCG.get)

end

end EraseProof.Machine.Iface7
