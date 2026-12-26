import CLAccept.Carve.Ind.ExtendEntry
import CLAccept.Carve.Accept
import ConLeche.Semantics.Bridge.Sound
import ConLeche.Verify.EnvWF
import ConLeche.Verify.Inductives.BlockInv
import ConLeche.Verify.Inductives.BlockShapeInv
import CLAccept.Carve.MathlibBase

/-!
# What an accepted block installs (con-leche side)

con-leche's `.indDecl` arm (`checkBlock`, `ConLeche/Kernel/Inductives/BlockInstall.lean`) is
recorded as `BlockRun env block p₀ env₂` (`ConLeche/Semantics/Inductives/DeclBlock.lean:95`),
reached from `checkDecl` by con-leche's `checkDeclRun_ofEnvFactsK`
(`Semantics/Bridge/Sound.lean`). This module reads off it the facts the Metalean side uses:

* `declBlockRun_cons`: the install conses constants in front of the old ones
  (`env₂.consts = new ++ env.consts`), each a type former of a member as declared
  (`.indInfo m.declared _`), a constructor of a member (`.ctorInfo c nP nF T` for `(c, nF)` among
  the member `T`'s constructors), or a recursor; none is a definition (`NewConst`);
* `blockRun_formers`: each member's declared former was checked as a constant at the pre-block
  environment: its name is fresh and its type has con-leche derivations
  `Infer env .full 0 type st`, `Red env 0 st (.sort u)` (by the run-to-relation bridge, as for a
  definition's type, `defnRun_derivs`).

The recursors' names are the stream's (con-leche's `RecShape`, `BlockShape.lean:72`); the run
record does not state their freshness (it is not among the conjuncts of con-leche's
`ConstantValRun` for recursors).
-/

namespace CLAccept

open ConLeche (Env Expr Name Level ConstantVal ConstantInfo BlockShape MemberShape)
open ConLeche.RulesG

/-- A constant a block installs: a former as declared, a constructor of a member, a recursor. -/
inductive NewConst (p : BlockShape) : ConstantInfo → Prop
  | former {cv : ConstantVal} {caps : ConLeche.IndCaps} :
      cv ∈ p.members.map (·.declared) → NewConst p (.indInfo cv caps)
  | ctor {c : ConstantVal} {nP nF : Nat} {T : Name} {cs : List (ConstantVal × Nat)} :
      (T, cs) ∈ p.ctorGroups → (c, nF) ∈ cs → NewConst p (.ctorInfo c nP nF T)
  | recr {cv : ConstantVal} {mI rP : Nat} {k : Bool} {rules : List ConLeche.RecRule} :
      NewConst p (.recInfo cv mI rP k rules)

theorem NewConst.notDefn {p : BlockShape} {ci : ConstantInfo} (h : NewConst p ci) : NotDefn ci := by
  cases h <;> trivial

/-- `env'` is `env` with constants satisfying `P` consed in front. -/
def ConsBy (P : ConstantInfo → Prop) (env env' : Env) : Prop :=
  ∃ new, env'.consts = new ++ env.consts ∧ ∀ ci ∈ new, P ci

theorem ConsBy.refl {P : ConstantInfo → Prop} (env : Env) : ConsBy P env env :=
  ⟨[], rfl, fun _ h => nomatch h⟩

theorem ConsBy.trans {P : ConstantInfo → Prop} {e₁ e₂ e₃ : Env} (h₁ : ConsBy P e₁ e₂)
    (h₂ : ConsBy P e₂ e₃) : ConsBy P e₁ e₃ := by
  obtain ⟨n₁, hc₁, hp₁⟩ := h₁
  obtain ⟨n₂, hc₂, hp₂⟩ := h₂
  refine ⟨n₂ ++ n₁, by rw [hc₂, hc₁, List.append_assoc], fun ci hci => ?_⟩
  rcases List.mem_append.mp hci with h | h
  · exact hp₂ ci h
  · exact hp₁ ci h

theorem ConsBy.cons {P : ConstantInfo → Prop} {env : Env} {ci : ConstantInfo} (h : P ci) :
    ConsBy P env ⟨ci :: env.consts, env.tables⟩ :=
  ⟨[ci], rfl, fun c hc => by rw [List.mem_singleton.mp hc]; exact h⟩

theorem ConsBy.mono {P Q : ConstantInfo → Prop} (hPQ : ∀ ci, P ci → Q ci) {env env' : Env}
    (h : ConsBy P env env') : ConsBy Q env env' := by
  obtain ⟨n, hc, hp⟩ := h
  exact ⟨n, hc, fun ci hci => hPQ ci (hp ci hci)⟩

theorem consBlockInds_consBy (p₁ : BlockShape) (isRec : Bool) :
    ∀ (cvs : List ConstantVal) (i : Nat) (env : Env),
      ConsBy (fun ci => ∃ cv ∈ cvs, ∃ caps, ci = .indInfo cv caps) env
        (ConLeche.consBlockInds p₁ isRec cvs i env)
  | [], _, env => ConsBy.refl env
  | cv :: rest, i, env => by
    unfold ConLeche.consBlockInds
    refine ConsBy.trans (ConsBy.cons (P := fun ci => ∃ c ∈ cv :: rest, ∃ caps, ci = .indInfo c caps)
      (ci := .indInfo cv (ConLeche.blockCapsAt p₁ i isRec)) ⟨cv, List.mem_cons_self, _, rfl⟩) ?_
    exact (consBlockInds_consBy p₁ isRec rest (i + 1) _).mono fun ci ⟨c, hc, caps, h⟩ =>
      ⟨c, List.mem_cons_of_mem _ hc, caps, h⟩

theorem consSumCtors_consBy (nP : Nat) (T : Name) :
    ∀ (cs : List (ConstantVal × Nat)) (env : Env),
      ConsBy (fun ci => ∃ c ∈ cs, ci = .ctorInfo c.1 nP c.2 T) env
        (ConLeche.consSumCtors nP T cs env)
  | [], env => ConsBy.refl env
  | c :: cs, env => by
    unfold ConLeche.consSumCtors
    refine ConsBy.trans (ConsBy.cons (P := fun ci => ∃ c' ∈ c :: cs, ci = .ctorInfo c'.1 nP c'.2 T)
      (ci := .ctorInfo c.1 nP c.2 T) ⟨c, List.mem_cons_self, rfl⟩) ?_
    exact (consSumCtors_consBy nP T cs _).mono fun ci ⟨c', hc, h⟩ =>
      ⟨c', List.mem_cons_of_mem _ hc, h⟩

theorem consBlockCtors_consBy (nP : Nat) :
    ∀ (gs : List (Name × List (ConstantVal × Nat))) (env : Env),
      ConsBy (fun ci => ∃ g ∈ gs, ∃ c ∈ g.2, ci = .ctorInfo c.1 nP c.2 g.1) env
        (ConLeche.consBlockCtors nP gs env)
  | [], env => ConsBy.refl env
  | g :: gs, env => by
    unfold ConLeche.consBlockCtors
    refine ConsBy.trans ((consSumCtors_consBy nP g.1 g.2 env).mono fun ci ⟨c, hc, h⟩ =>
      ⟨g, List.mem_cons_self, c, hc, h⟩) ?_
    exact (consBlockCtors_consBy nP gs _).mono fun ci ⟨g', hg, c, hc, h⟩ =>
      ⟨g', List.mem_cons_of_mem _ hg, c, hc, h⟩

theorem consBlockRecsT_consBy (p : BlockShape) :
    ∀ (m : Nat) (out : List (ConstantVal × ConLeche.TargetMajor × List Expr)) (env : Env),
      ConsBy (fun ci => ∃ cv mI rP k rules, ci = .recInfo cv mI rP k rules) env
        (ConLeche.consBlockRecsT p m out env)
  | _, [], env => ConsBy.refl env
  | m, (cv, M, rhss) :: rest, env => by
    unfold ConLeche.consBlockRecsT
    exact ConsBy.trans (ConsBy.cons ⟨_, _, _, _, _, rfl⟩) (consBlockRecsT_consBy p (m + 1) rest _)

theorem pushDelta_nil_consts (env : Env) (Q : List ConLeche.ProjTable) :
    (env.pushDelta [] Q).consts = env.consts := rfl

/-- The pre-block environment's lookups of a block's former names. -/
theorem ctorGroups_withSort (p : BlockShape) (s : Level) :
    (p.withSort s).ctorGroups = p.ctorGroups := rfl

theorem members_withSort (p : BlockShape) (s : Level) :
    (p.withSort s).members = p.members := rfl

/-- **The install conses the block's constants.** -/
theorem declBlockRun_cons {env env₂ : Env} {block : List ConstantInfo} {p : BlockShape}
    (h : ConLeche.Semantics.DeclBlockRun env block p env₂) :
    ConsBy (NewConst p) env env₂ := by
  obtain ⟨-, -, -, isRec, env₁, p₁, _sortsss, _ctx, _holes, _rd, _Ms, _kinds, _nfs, _pos, _st, _isorts,
    _out, _Q, hInds, hrest⟩ := h
  have henv₂ := hrest.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨-, -, -, s0, -, -, rfl, rfl, -, -, -⟩ := ConLeche.checkBlockInds_shape hInds
  subst henv₂
  have h1 := consBlockInds_consBy (p.withSort s0) isRec (p.members.map (·.declared)) 0 env
  have h2 := consBlockCtors_consBy (p.withSort s0).nP (p.withSort s0).ctorGroups
    (ConLeche.consBlockInds (p.withSort s0) isRec (p.members.map (·.declared)) 0 env)
  obtain ⟨n₃, hc₃, hp₃⟩ := consBlockRecsT_consBy (p.withSort s0) 0
    (ConLeche.streamRecs (p.withSort s0).recs _)
    (ConLeche.consBlockCtors (p.withSort s0).nP (p.withSort s0).ctorGroups
      (ConLeche.consBlockInds (p.withSort s0) isRec (p.members.map (·.declared)) 0 env))
  refine ConsBy.trans (h1.mono fun ci ⟨cv, hcv, caps, he⟩ => he ▸ .former hcv) ?_
  refine ConsBy.trans (h2.mono fun ci ⟨g, hg, c, hc, he⟩ => he ▸ .ctor (T := g.1) (cs := g.2)
    (by rw [ctorGroups_withSort] at hg; exact hg) hc) ?_
  refine ⟨n₃, by rw [pushDelta_nil_consts]; exact hc₃, fun ci hci => ?_⟩
  obtain ⟨cv, mI, rP, k, rules, rfl⟩ := hp₃ ci hci
  exact .recr

/-- A constant checked by `checkConstantVal` is fresh and its type has derivations. -/
theorem checkConstantVal_derivs {env : Env} {cv : ConstantVal} {a b c : Bool}
    (h : ConLeche.checkConstantVal (ConLeche.pureOps .verified) env cv a b c = .ok ()) :
    env.find? cv.name = none ∧
      ∃ st u, Infer env .full 0 cv.type st ∧ Red env 0 st (.sort u) := by
  obtain ⟨hnone, -, -, -, st, u, -, -, hinf, hsort⟩ := ConLeche.checkConstantVal_inv h
  exact ⟨hnone, st, u, inferTypeCore_bridge hinf, whnf_bridge (ConLeche.ensureSort_inv hsort)⟩

/-- **The formers of an accepted block**, at the pre-block environment: each member's declared
former is fresh and its type has derivations. -/
theorem blockRun_formers {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    (h : ConLeche.Semantics.BlockRun env block p₀ env₂) :
    ∃ ms : List MemberShape, ms.map (·.declared) = p₀.members.map (·.declared) ∧
      ConLeche.Semantics.DeclBlockRun env block { p₀ with members := ms } env₂ ∧
      (∀ m ∈ ms, m.cvT.name = m.declared.name) ∧
      (∀ m ∈ ms, env.find? m.declared.name = none ∧
        ∃ st u, Infer env .full 0 m.declared.type st ∧ Red env 0 st (.sort u)) ∧
      (∀ m ∈ ms, m.declared.levelParams.Nodup) ∧
      ConLeche.reduceMembers (m := ConLeche.CheckM) (ConLeche.pureOps .verified) env p₀.nP
        p₀.members = .ok ms := by
  obtain ⟨ms, hred, hat, hdecl, hrun⟩ := h
  refine ⟨ms, hdecl, hrun, fun m hm => (hat m hm).name, fun m hm => ?_, fun m hm => ?_, hred⟩
  · obtain ⟨-, -, -, isRec, env₁, p₁, _sortsss, _ctx, _holes, _rd, _Ms, _kinds, _nfs, _pos, _st,
      _isorts, _out, _Q, hInds, -⟩ := hrun
    have hchk := ConLeche.checkBlockInds_checked hInds m hm
    rcases (hat m hm).how with ⟨-, heq⟩ | ⟨-, -, hcv, -, -⟩
    · rw [← heq]; exact checkConstantVal_derivs hchk
    · exact checkConstantVal_derivs hcv
  · obtain ⟨-, -, -, isRec, env₁, p₁, _sortsss, _ctx, _holes, _rd, _Ms, _kinds, _nfs, _pos, _st,
      _isorts, _out, _Q, hInds, -⟩ := hrun
    have hchk := ConLeche.checkBlockInds_checked hInds m hm
    rcases (hat m hm).how with ⟨-, heq⟩ | ⟨-, -, hcv, -, -⟩
    · rw [← heq]; exact ConLeche.nodup_of_nameNodup (ConLeche.checkConstantVal_inv hchk).2.1
    · exact ConLeche.nodup_of_nameNodup (ConLeche.checkConstantVal_inv hcv).2.1

/-- The install's shape is `readBlock`'s, up to the members' reduced formers. -/
def ShapeOf (nP : Nat) (blk : List ConstantInfo) (p : BlockShape) : Prop :=
  ∃ p₀, ConLeche.readBlock nP blk = .ok p₀ ∧ p.recs = p₀.recs ∧
    p.members.map (·.declared) = p₀.members.map (·.declared) ∧
    p.members.map (·.ctors) = p₀.members.map (·.ctors)

/-- The install's shape is `readBlock`'s (`reduceMembers_inv`). -/
theorem shapeOf_of_run {nP : Nat} {blk : List ConstantInfo} {p₀ : BlockShape} {env : Env}
    {ms : List MemberShape} (hrd : ConLeche.readBlock nP blk = .ok p₀)
    (hred : ConLeche.reduceMembers (m := ConLeche.CheckM) (ConLeche.pureOps .verified) env p₀.nP
      p₀.members = .ok ms) :
    ShapeOf nP blk { p₀ with members := ms } := by
  obtain ⟨-, hdecl, -, -, hctors⟩ :=
    ConLeche.reduceMembers_inv (ConLeche.readBlock_declared hrd) hred
  exact ⟨p₀, hrd, rfl, hdecl, hctors⟩

end CLAccept
