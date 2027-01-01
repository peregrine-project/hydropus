import EraseProof.Machine.NatRecSat

/-!
# The declarations and dependencies of the corrected erasure

`ErasesDeclMR`, `ErasesDepsMR`: the relations `ErasesDeclM`, `ErasesDepsM`
(`Pipeline/Spec/Machine.lean`) with the corrected relation `ErasesMR` (`NatRecSat.lean`) for the
bodies of the declarations. A simulation over `ErasesMR` unfolds a constant at the `delta` rule
and needs the body's erasure in the corrected relation: with `ErasesDepsM`, whose bodies are
erased by `ErasesM`, the statement over `ErasesMR` is false (a definition whose body is a short
spine of `Nat.rec` erases, by `ErasesM.natRec`, to the λ□ constant `Nat.rec` applied; the source
evaluates the body by the `eta` rule to a λ, λ□ to a partial application of the fixpoint, and no
`ErasesMR` erasure of the λ is that partial application). The eraser η-expands short spines before
`visitRec`, so its declarations satisfy the corrected relation.

`ErasesDeclMR.toM`, `ErasesDepsMR.toM`: the two relations are contained in `ErasesDeclM` and
`ErasesDepsM`.

Counterpart: MetaRocq's `erases_constant_body` (`MR E/Extract.v:264`) and `erases_deps` (`:306`);
MetaRocq has one erasure relation.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open LcnfProof.PassB.N
open Metalean (Defeq TypeEq IsType CtxWF)

namespace EraseProof.Machine

/-- A constant's λ□ body erases its Lean value: none for declarations without value and for
remapped externs; for a definition erased through its compiled pre-definition `pre`
(the partial function `recPre?` of the evaluation environment), the λ□ fixpoint of its block `ms` (`FixBlock`), with one
definition for each member, recursive-argument index 0, whose body abstracts the fix variables of the block from an erasure of
the member's pre-definition, in which the fix variable of a member is a local (`MLDecl.vfix`) standing for the member's
translation at the block's level parameters, closed and without free variables (`visitMutual`,
`LeanToLambdaBox/Erasure.lean:1269`); an erasure of the value otherwise. Reference:
MetaRocq's `erases_constant_body` (`MR E/Extract.v:264`). -/
def ErasesDeclMR {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv)
    (ci : ConstantInfo) (cb : ConstantBody) : Prop :=
  match ci.value? (allowOpaque := true) with
  | none => cb.cst_body = none
  | some v => (σ.axiomatized ci = true ∧ cb.cst_body = none) ∨
    (σ.axiomatized ci = false ∧ σ.recPre? ci = none ∧ ∃ b', cb.cst_body = some b' ∧
      ErasesMR E B ci.levelParams σ .nil List.nil v b') ∨
    (σ.axiomatized ci = false ∧ ∃ (pre : Lean.Expr) (ms : List (FixMember ζ ci.levelParams.length)) (i : Nat)
      (m : FixMember ζ ci.levelParams.length), σ.recPre? ci = some pre ∧
      cb.cst_body = some (.fix (fixDefs ms) i) ∧
      FixBlock E B ci.levelParams σ ci.levelParams (ci.levelParams.map .param) ms ∧
      ms[i]? = some m ∧ m.name = ci.name ∧
      (∀ m' ∈ ms, ErasesMR E B ci.levelParams σ .nil (fixCtx ms) m'.pre m'.b) ∧
      closedn 0 (.fix (fixDefs ms) i) = true ∧ ∀ y, hasFVar y (.fix (fixDefs ms) i) = false)

/-- The fixpoint of `ErasesDeclMR` for a definition that is alone in its block. -/
theorem erasesDeclMR_fix1 {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} {ci : ConstantInfo}
    {cb : ConstantBody} {pre : Lean.Expr} {x : FVarId} {b : LBTerm} {t : Metalean.Expr ζ ci.levelParams.length 0}
    (hci : findDecl σ.decls ci.name = some ci) (hp : σ.recPre? ci = some pre)
    (hbd : cb.cst_body = some (.fix [⟨fixDefName ci.name, toBvar x 0 b, 0⟩] 0))
    (hca : ConstAt ci.name (ci.levelParams.map .param) pre)
    (htr : ∃ p : Metalean.Expr ζ ci.levelParams.length 0, TrM E B ci.levelParams .nil List.nil pre p)
    (ht : TrM E B ci.levelParams .nil List.nil (.const ci.name (ci.levelParams.map .param)) t)
    (hb : ErasesMR E B ci.levelParams σ .nil ([(some x, .vfix t)] : MLCtx ζ ci.levelParams.length 0) pre b)
    (hcl : closedn 1 (toBvar x 0 b) = true) (hfv : ∀ y, hasFVar y (toBvar x 0 b) = false) :
    ∃ (pre : Lean.Expr) (ms : List (FixMember ζ ci.levelParams.length)) (i : Nat)
      (m : FixMember ζ ci.levelParams.length), σ.recPre? ci = some pre ∧
      cb.cst_body = some (.fix (fixDefs ms) i) ∧
      FixBlock E B ci.levelParams σ ci.levelParams (ci.levelParams.map .param) ms ∧
      ms[i]? = some m ∧ m.name = ci.name ∧
      (∀ m' ∈ ms, ErasesMR E B ci.levelParams σ .nil (fixCtx ms) m'.pre m'.b) ∧
      closedn 0 (.fix (fixDefs ms) i) = true ∧ ∀ y, hasFVar y (.fix (fixDefs ms) i) = false :=
  ⟨pre, [⟨ci.name, x, pre, t, b⟩], 0, _, hp, hbd, .single hci hp hca htr ht, rfl, rfl,
    fun m hm => by cases List.mem_singleton.1 hm; exact hb, (fixDefs_single_closed hcl hfv).1, (fixDefs_single_closed hcl hfv).2⟩

/-- The λ□ environment contains erasures of the erased term's dependencies, transitively, incl.
the inductive blocks of its constructors, cases and projections. Reference:
MetaRocq's `erases_deps` (`MR E/Extract.v:306`). -/
inductive ErasesDepsMR {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv)
    (lenv : GlobalDeclarations) : LBTerm → Prop
  | box : ErasesDepsMR E B σ lenv .box
  | bvar : ErasesDepsMR E B σ lenv (.bvar i)
  | fvar : ErasesDepsMR E B σ lenv (.fvar x)
  | lambda : ErasesDepsMR E B σ lenv b → ErasesDepsMR E B σ lenv (.lambda na b)
  | letIn : ErasesDepsMR E B σ lenv v → ErasesDepsMR E B σ lenv b →
      ErasesDepsMR E B σ lenv (.letIn na v b)
  | app : ErasesDepsMR E B σ lenv f → ErasesDepsMR E B σ lenv a → ErasesDepsMR E B σ lenv (.app f a)
  /-- MetaRocq's `erases_deps_tConst` (`:324`), indexed by the source constant, at a kername other
  than that of `Nat.rec`. The λ□ constant `Nat.rec` is related by the rule `natRec` only, with its
  body `natRecMachineBody`: an application of a `Nat.rec` without body does not evaluate. -/
  | const : findDecl σ.decls c = some ci → lookupConst lenv (toKername c) = some cb →
      ErasesDeclMR E B σ ci cb → (∀ b, cb.cst_body = some b → ErasesDepsMR E B σ lenv b) →
      toKername c ≠ toKername ``Nat.rec →
      ErasesDepsMR E B σ lenv (.const (toKername c))
  /-- MetaRocq's `erases_deps_tConstruct` (`:329`). -/
  | construct : IndIdOf σ T = some iid → ErasesInd E B σ lenv T →
      (∀ a ∈ args, ErasesDepsMR E B σ lenv a) → ErasesDepsMR E B σ lenv (.construct iid c args)
  /-- MetaRocq's `erases_deps_tCase` (`:334`). -/
  | case : IndIdOf σ T = some iid → ErasesInd E B σ lenv T → ErasesDepsMR E B σ lenv d →
      (∀ br ∈ brs, ErasesDepsMR E B σ lenv br.2) → ErasesDepsMR E B σ lenv (.case (iid, np) d brs)
  /-- MetaRocq's `erases_deps_tProj` (`:343`). -/
  | proj : IndIdOf σ T = some p.indType → ErasesInd E B σ lenv T → ErasesDepsMR E B σ lenv d →
      ErasesDepsMR E B σ lenv (.proj p d)
  /-- MetaRocq's `erases_deps_tFix` (`:352`). -/
  | fix : (∀ d ∈ defs, ErasesDepsMR E B σ lenv d.body) → ErasesDepsMR E B σ lenv (.fix defs i)
  /-- A primitive value (the `primInt`s of `enc`). -/
  | prim : ErasesDepsMR E B σ lenv (.prim p)
  /-- The λ□ constant `Nat.rec` of the `.machine` erasure, with body `natRecMachineBody` over the
  axioms `Nat.beq` and `Nat.sub` and the inductive `Bool` (`addNatRecMachine`,
  `LeanToLambdaBox/Erasure.lean:670`). -/
  | natRec : lookupConst lenv (toKername ``Nat.rec) =
        some ⟨some (Erasure.natRecMachineBody (toKername ``Nat.beq) (toKername ``Nat.sub) bid)⟩ →
      IndIdOf σ ``Bool = some bid → ErasesInd E B σ lenv ``Bool →
      lookupConst lenv (toKername ``Nat.beq) = some ⟨none⟩ →
      lookupConst lenv (toKername ``Nat.sub) = some ⟨none⟩ →
      ErasesDepsMR E B σ lenv (.const (toKername ``Nat.rec))

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
  {lenv : GlobalDeclarations}

/-- `ErasesDeclMR` is contained in `ErasesDeclM`. -/
theorem ErasesDeclMR.toM {ci : ConstantInfo} {cb : ConstantBody}
    (h : ErasesDeclMR E B σ ci cb) : ErasesDeclM E B σ ci cb := by
  unfold ErasesDeclMR at h
  unfold ErasesDeclM
  split at h <;> rename_i heq <;> simp only [heq]
  · exact h
  · exact h.imp id (Or.imp (fun ⟨h1, h2, b', h3, h4⟩ => ⟨h1, h2, b', h3, h4.toM⟩)
      (fun ⟨h1, pre, ms, i, m, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
        ⟨h1, pre, ms, i, m, h2, h3, h4, h5, h6, fun m' hm' => (h7 m' hm').toM, h8, h9⟩))

/-- `ErasesDepsMR` is contained in `ErasesDepsM`. -/
theorem ErasesDepsMR.toM {t : LBTerm} (h : ErasesDepsMR E B σ lenv t) : ErasesDepsM E B σ lenv t := by
  induction h with
  | box => exact .box
  | bvar => exact .bvar
  | fvar => exact .fvar
  | lambda _ ih => exact .lambda ih
  | letIn _ _ ih1 ih2 => exact .letIn ih1 ih2
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | const h1 h2 h3 _ _ ih => exact .const h1 h2 h3.toM ih
  | construct h1 h2 _ ih => exact .construct h1 h2 ih
  | case h1 h2 _ _ ih1 ih2 => exact .case h1 h2 ih1 ih2
  | proj h1 h2 _ ih => exact .proj h1 h2 ih
  | fix _ ih => exact .fix ih
  | prim => exact .prim
  | natRec h1 h2 h3 h4 h5 => exact .natRec h1 h2 h3 h4 h5

/-! ## Terms whose constants have no body -/

/-- Every constant of the λ□ term has no body in `lenv` (the axioms of the realizer, `Nat.beq`,
`Nat.sub`). On such terms `ErasesDepsM` and `ErasesDepsMR` agree. -/
inductive NoBodyC (lenv : GlobalDeclarations) : LBTerm → Prop
  | box : NoBodyC lenv .box
  | bvar {i : Nat} : NoBodyC lenv (.bvar i)
  | fvar {x : FVarId} : NoBodyC lenv (.fvar x)
  | lambda {na : BinderName} {b : LBTerm} : NoBodyC lenv b → NoBodyC lenv (.lambda na b)
  | letIn {na : BinderName} {v b : LBTerm} : NoBodyC lenv v → NoBodyC lenv b →
      NoBodyC lenv (.letIn na v b)
  | app {f a : LBTerm} : NoBodyC lenv f → NoBodyC lenv a → NoBodyC lenv (.app f a)
  | const {k : Kername} : k ≠ toKername ``Nat.rec → lookupConst lenv k = some ⟨none⟩ →
      NoBodyC lenv (.const k)
  | construct {iid : InductiveId} {c : Nat} {args : List LBTerm} :
      (∀ a ∈ args, NoBodyC lenv a) → NoBodyC lenv (.construct iid c args)
  | case {p : InductiveId × Nat} {d : LBTerm} {brs : List (List BinderName × LBTerm)} :
      NoBodyC lenv d → (∀ br ∈ brs, NoBodyC lenv br.2) → NoBodyC lenv (.case p d brs)
  | proj {p : ProjectionInfo} {d : LBTerm} : NoBodyC lenv d → NoBodyC lenv (.proj p d)
  | fix {defs : List (@FixDef LBTerm)} {i : Nat} : (∀ d ∈ defs, NoBodyC lenv d.body) →
      NoBodyC lenv (.fix defs i)
  | prim {p : PrimVal} : NoBodyC lenv (.prim p)

/-- A declaration relation at a constant without body is the corrected one. -/
theorem ErasesDeclM.toMR_none {ci : ConstantInfo} {cb : ConstantBody}
    (h : ErasesDeclM E B σ ci cb) (hb : cb.cst_body = none) : ErasesDeclMR E B σ ci cb := by
  unfold ErasesDeclM at h
  unfold ErasesDeclMR
  split at h <;> rename_i heq <;> simp only [heq]
  · exact h
  · exact h.imp id (Or.imp (fun ⟨_, _, _, h3, _⟩ => by rw [hb] at h3; cases h3)
      (fun ⟨_, _, _, _, _, _, h3, _⟩ => by rw [hb] at h3; cases h3))

/-- The kernames of `Nat.beq` and `Nat.sub` are not that of `Nat.rec`. -/
theorem beq_ne_natRec : toKername ``Nat.beq ≠ toKername ``Nat.rec := by decide

theorem sub_ne_natRec : toKername ``Nat.sub ≠ toKername ``Nat.rec := by decide

/-- On terms whose constants have no body, `ErasesDepsM` implies `ErasesDepsMR`. -/
theorem ErasesDepsM.toMR_nb {t : LBTerm} (h : ErasesDepsM E B σ lenv t) (hn : NoBodyC lenv t) :
    ErasesDepsMR E B σ lenv t := by
  induction h with
  | box => exact .box
  | bvar => exact .bvar
  | fvar => exact .fvar
  | lambda _ ih => cases hn with | lambda hn => exact .lambda (ih hn)
  | letIn _ _ ih1 ih2 => cases hn with | letIn h1 h2 => exact .letIn (ih1 h1) (ih2 h2)
  | app _ _ ih1 ih2 => cases hn with | app h1 h2 => exact .app (ih1 h1) (ih2 h2)
  | const h1 h2 h3 _ _ =>
    cases hn with
    | const hnr hk =>
      rw [hk] at h2
      cases h2
      exact .const h1 hk (ErasesDeclM.toMR_none h3 rfl) (fun b hb => by cases hb) hnr
  | construct h1 h2 _ ih => cases hn with
    | construct hn => exact .construct h1 h2 fun a ha => ih a ha (hn a ha)
  | case h1 h2 _ _ ih1 ih2 => cases hn with
    | case hd hb => exact .case h1 h2 (ih1 hd) fun br hbr => ih2 br hbr (hb br hbr)
  | proj h1 h2 _ ih => cases hn with | proj hd => exact .proj h1 h2 (ih hd)
  | fix _ ih => cases hn with | fix hd => exact .fix fun d hd' => ih d hd' (hd d hd')
  | prim => exact .prim
  | natRec h1 h2 h3 h4 h5 => exact .natRec h1 h2 h3 h4 h5

theorem noBodyC_mkApps {f : LBTerm} : ∀ {args : List LBTerm}, NoBodyC lenv f →
    (∀ a ∈ args, NoBodyC lenv a) → NoBodyC lenv (mkApps f args)
  | [], hf, _ => hf
  | a :: as, hf, ha => by
    simp only [mkApps]
    exact noBodyC_mkApps (.app hf (ha a List.mem_cons_self))
      fun b hb => ha b (List.mem_cons_of_mem _ hb)

/-- The λ□ values of the results of the `Nat` operations have no constants. -/
theorem noBodyC_toLB (r : NatRes) : NoBodyC lenv r.toLB := by
  cases r with
  | nat n =>
    simp only [NatRes.toLB, enc]
    split
    · exact .prim
    · exact .lambda (noBodyC_mkApps .bvar fun a ha => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha; exact .prim)
  | bool b => exact .construct fun a ha => by simp at ha
  | dec b =>
    simp only [NatRes.toLB, decT]
    refine noBodyC_mkApps (.construct fun a ha => by simp at ha) fun a ha => ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact .box
    · exact .construct fun a ha => by simp at ha
    · exact .box

/-- The results of the realized axioms have erased dependencies in the corrected relation
(`ResDeps`, first half). -/
theorem resDepsMR_res (hR : ResDeps E B σ lenv) {c : Kername} {ar : Nat}
    {g : List LBTerm → Option LBTerm} {vs : List LBTerm} {r : LBTerm}
    (hl : lookupConst lenv c = some ⟨none⟩) (hc : RNatS c = some (ar, g)) (hg : g vs = some r) :
    ErasesDepsMR E B σ lenv r := by
  refine ErasesDepsM.toMR_nb (hR.1 c ar g vs r hl hc hg) ?_
  simp only [RNatS, Option.map_eq_some_iff] at hc
  obtain ⟨op, -, hop⟩ := hc
  cases hop
  simp only [gS] at hg
  split at hg
  · obtain ⟨xs, -, rfl⟩ := Option.map_eq_some_iff.1 hg
    exact noBodyC_toLB _
  · cases hg

/-- The body of the λ□ constant `Nat.rec` has erased dependencies in the corrected relation
(`ResDeps`, second half). -/
theorem resDepsMR_natRec (hR : ResDeps E B σ lenv) {bid : InductiveId}
    (hl : lookupConst lenv (toKername ``Nat.rec) =
      some ⟨some (Erasure.natRecMachineBody (toKername ``Nat.beq) (toKername ``Nat.sub) bid)⟩)
    (hbeq : lookupConst lenv (toKername ``Nat.beq) = some ⟨none⟩)
    (hsub : lookupConst lenv (toKername ``Nat.sub) = some ⟨none⟩) :
    ErasesDepsMR E B σ lenv
      (Erasure.natRecMachineBody (toKername ``Nat.beq) (toKername ``Nat.sub) bid) := by
  refine ErasesDepsM.toMR_nb (hR.2 _ hl) ?_
  simp only [Erasure.natRecMachineBody]
  refine .fix fun d hd => ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  subst hd
  refine .lambda (.lambda (.lambda (.lambda (.case (.app (.app (.const beq_ne_natRec hbeq) .bvar) .prim)
    fun br hbr => ?_))))
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hbr
  rcases hbr with rfl | rfl
  · exact .letIn (.app (.app (.const sub_ne_natRec hsub) .bvar) .prim)
      (.app (.app .bvar .bvar) (.app (.app (.app (.app .bvar .bvar) .bvar) .bvar) .bvar))
  · exact .bvar

end EraseProof.Machine
