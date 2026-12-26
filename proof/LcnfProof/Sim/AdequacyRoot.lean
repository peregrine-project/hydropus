import LcnfProof.Sim.AdequacyProg
import LcnfProof.Sim.AdequacyScope

/-!
# The root declaration (`root`)

The run of `eraseLcnfPure` on components whose last one is the root declaration `f`, without
parameters and not recursive: the λ□ program's main term is `.const (toKername f)`, and the
environment's first entry for that kername is the translation of `f`'s code, which `TrCode`
describes.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Sim.Adequacy

variable {tc : TravCtx} {pc : PureCtx} {K : Name → Prop} {GD : Name → GlobalDecl → Prop}
  {P0 : Name → Prop} {X : InvX} {Xc : Name → Prop} {ic : Bool}

theorem Inv.mono {F} {K K' : Name → Prop} {s} (h : Inv F K GD P0 X s) (hK : ∀ n, K n → K' n) :
    Inv F K' GD P0 X s :=
  ⟨h.const, fun n kn hn => hK n (h.keys n kn hn), h.ind, fun e he => by
    rcases h.gd e he with hb | ⟨n, hn, h1, h2⟩
    · exact .inl hb
    · exact .inr ⟨n, hK n hn, h1, h2⟩, h.ex, h.pres, h.blkIn, h.lo, h.met, h.xreg⟩

/-- A context whose heads are the constants and the free variables, for the invariant alone. -/
def invCtx (pc : PureCtx) : Ctx where
  F := findConst pc.decls
  H n h := h = .const (toKername n) ∨ ∃ x, h = .fvar x
  boolInd := (indIdOf (findConst pc.decls) ``Bool).getD default
  D _ := none
  Ar _ := none
  C _ := True

theorem invCtx_hyps (hE : EnvWfX pc Xc) (hcfg : tc.config = { intCtors := ic })
    (hKc : ∀ c ci, findConst pc.decls c = some (.ctorInfo ci) → K c)
    (fix : Std.HashMap Name FVarId) : HypsX tc pc (invCtx pc) Xc fix K ic where
  keyC := hKc
  env := hE
  F := rfl
  cfg := hcfg
  headC _ _ _ := .inl rfl
  headF _ x _ := .inr ⟨x, rfl⟩
  bool b h := by simp [invCtx, h]
  closedH c h hh := by rcases hh with rfl | ⟨x, rfl⟩ <;> rfl

theorem codeTerm_inv (hE : EnvWfX pc Xc) (hcfg : tc.config = { intCtors := ic })
    (hKc : ∀ c ci, findConst pc.decls c = some (.ctorInfo ci) → K c)
    {fix : Std.HashMap Name FVarId} {c : Code .pure} (hok : codeOk c = true)
    (hwf : codeWf (findConst pc.decls) c ic = true) (hX : X.decls = pc.decls) (hG : GDx pc Xc GD) (hM : MetX pc Xc X) {s t s'}
    (hI : Inv (findConst pc.decls) K GD P0 X s)
    (hr : Runs tc pc (codeTerm fix c) s t s') :
    Inv (findConst pc.decls) K GD P0 X s' ∧ ∀ n, Meets (findConst pc.decls) c n → Reg s' n :=
  have h := codeTerm_specX (invCtx_hyps hE hcfg hKc fix) hG _ c (Nat.lt_succ_self _) hok hwf
    (fun _ _ _ _ => trivial) _ _ _ _ hX hM hI hr
  ⟨h.1, h.2.2⟩

/-- A constant without LCNF code that the translation emits as an axiom: tagged `@[extern]`, alone
in its block. -/
def BuiltinOk (pc : PureCtx) (n : Name) : Prop :=
  pc.view.isExtern n = true ∧ ∀ ci, findConst pc.decls n = some ci → ci.all = [n]

theorem declInfo_all {cfg : ErasureConfig} {n : Name} {s a s'}
    (h : Runs tc pc (Backend.declInfo? (m := LcnfPureM) cfg n : EraseT LcnfPureM _) s a s') :
    s' = s ∧ ∀ ci, a = some ci → ∃ ci', findConst pc.decls n = some ci' ∧ ci.all = ci'.all := by
  obtain ⟨rfl, ls, ls', h⟩ := Runs.lift h
  refine ⟨rfl, fun ci hci => ?_⟩
  have e : (Backend.declInfo? (m := LcnfPureM) cfg n : LcnfPureM _) pc ls =
      .ok ((findConst pc.decls n).map fun ci => match ci, preDef? pc.view cfg ci with
        | .defnInfo d, some pre => .defnInfo { d with value := pre }
        | ci, _ => ci, { ls with next := ls.next }) := rfl
  rw [e] at h
  cases h
  cases hf : findConst pc.decls n with
  | none => rw [hf] at hci; cases hci
  | some ci' =>
    rw [hf] at hci
    simp only [Option.map_some, Option.some.injEq] at hci
    subst hci
    refine ⟨ci', rfl, ?_⟩
    split <;> rfl

theorem visitMutual_axiom (hcfg : tc.config = { intCtors := ic }) {n : Name} (hb : BuiltinOk pc n) (hK : K n)
    (hG : GD n (.constantDecl ⟨none⟩)) (hmet : ∀ m, ¬ X.met n m)
    (fuel : Nat) {s u s'} (hI : Inv (findConst pc.decls) K GD P0 X s)
    (hr : Runs tc pc (visitMutual (fuel + 1) n : EraseT LcnfPureM Unit) s u s') :
    Inv (findConst pc.decls) K GD P0 X s' := by
  rw [visitMutual] at hr
  obtain ⟨b0, s0, h0, k0⟩ := hr.bind
  obtain ⟨hb0, rfl⟩ := h0.read
  rw [hb0] at k0
  obtain ⟨di, s1, h1, k1⟩ := k0.bind
  obtain ⟨rfl, hdi⟩ := declInfo_all h1
  obtain ⟨ci, s2, h2, k2⟩ := k1.bind
  obtain ⟨hci, rfl⟩ := getOrFail_spec h2
  obtain ⟨ci', hci', hall⟩ := hdi ci hci
  rw [hb.2 _ hci'] at hall
  obtain ⟨a3, s3, h3, k3⟩ := k2.bind
  have := (Runs.lift h3).1; subst this
  obtain ⟨a4, s4, h4, k4⟩ := k3.bind
  have := (Runs.lift h4).1; subst this
  dsimp only at k4
  rw [hall] at k4
  simp only [List.length_singleton, beq_self_eq_true, Bool.true_and, ite_true] at k4
  split at k4 <;> simp only [ite_true, Bool.false_eq_true, ite_false] at k4
  any_goals
    obtain ⟨_, s5, h5, k5⟩ := k4.bind
    have := Runs.log h5; subst this
    obtain ⟨_, s6, h6, k6⟩ := k5.bind
    have hs6 := h6.modify; subst hs6
    obtain ⟨e1, sA, hA, kA⟩ := k6.bind
    obtain ⟨he1, rfl⟩ := hA.isExtern
    obtain ⟨e2, sB, hB, kB⟩ := kA.bind
    obtain ⟨he2, rfl⟩ := hB.read
    rw [he2, hcfg, he1, hb.1] at kB
    split at kB
    · obtain ⟨_, sC, hC, kC⟩ := kB.bind
      have := Runs.log hC; subst this
      refine addAxiom_spec ?_ hK hG (fun m h => (hmet m h).elim) kC
      exact ⟨hI.const, hI.keys, hI.ind, hI.gd, hI.ex, hI.pres, hI.blkIn, hI.lo, hI.met, hI.xreg⟩
    · rename_i h; simp at h
    · obtain ⟨_, sC, hC, kC⟩ := kB.bind
      have := Runs.log hC; subst this
      refine addAxiom_spec ?_ hK hG (fun m h => (hmet m h).elim) kC
      exact ⟨hI.const, hI.keys, hI.ind, hI.gd, hI.ex, hI.pres, hI.blkIn, hI.lo, hI.met, hI.xreg⟩
    · rename_i h; simp at h
  all_goals
    obtain ⟨e1, sA, hA, kA⟩ := k4.bind
    obtain ⟨he1, rfl⟩ := hA.isExtern
    obtain ⟨e2, sB, hB, kB⟩ := kA.bind
    obtain ⟨he2, rfl⟩ := hB.read
    rw [he2, hcfg, he1, hb.1] at kB
    split at kB
    · obtain ⟨_, sC, hC, kC⟩ := kB.bind
      have := Runs.log hC; subst this
      exact addAxiom_spec hI hK hG (fun m h => (hmet m h).elim) kC
    · rename_i h; simp at h
    · obtain ⟨_, sC, hC, kC⟩ := kB.bind
      have := Runs.log hC; subst this
      exact addAxiom_spec hI hK hG (fun m h => (hmet m h).elim) kC
    · rename_i h; simp at h

theorem getConstKn_axiom (hcfg : tc.config = { intCtors := ic }) {n : Name} (hb : BuiltinOk pc n) (hK : K n)
    (hG : GD n (.constantDecl ⟨none⟩)) (hmet : ∀ m, ¬ X.met n m)
    {s kn s'} (hI : Inv (findConst pc.decls) K GD P0 X s)
    (hr : Runs tc pc (get_constant_kername travFuel n : EraseT LcnfPureM Kername) s kn s') :
    Inv (findConst pc.decls) K GD P0 X s' := by
  rw [show travFuel = (4294967294 + 1) + 1 from rfl, get_constant_kername] at hr
  obtain ⟨st, s1, h1, k1⟩ := hr.bind
  obtain ⟨rfl, rfl⟩ := h1.get
  split at k1
  · exact (k1.pure).2 ▸ hI
  · obtain ⟨u, s2, h2, k2⟩ := k1.bind
    have hI2 := visitMutual_axiom hcfg hb hK hG hmet _ hI h2
    obtain ⟨b, s3, h3, k3⟩ := k2.bind
    obtain ⟨rfl, rfl⟩ := h3.get
    exact (getOrFail_spec k3).2 ▸ hI2

theorem declBody_spec {fix : Std.HashMap Name FVarId} {d : Decl .pure} {s t s'}
    (hr : Runs tc pc (declBody fix d : EraseT LcnfPureM LBTerm) s t s') :
    ∃ c, d.value = .code c ∧ ∃ tb, Runs tc pc (codeTerm fix c) s tb s' ∧ t = lambdas d.params tb := by
  unfold declBody at hr
  split at hr
  · rename_i c hc
    obtain ⟨tb, s1, h1, k1⟩ := hr.bind
    obtain ⟨rfl, rfl⟩ := k1.pure
    exact ⟨c, hc, tb, h1, rfl⟩
  · exact hr.error.elim

/-- The code of the declarations of a component: in the fragment and well-formed. -/
def CodeOkIn (pc : PureCtx) (g : Std.HashMap Name Node) (n : Name) (ic : Bool := false) : Prop :=
  ∀ d, (g[n]?.bind (·.decl)) = some d → ∀ c, d.value = .code c →
    codeOk c = true ∧ codeWf (findConst pc.decls) c ic = true

/-- The variables `freshFVarId` returns from the counter `k` on. -/
def freshList (k n : Nat) : List FVarId := (List.range n).map fun i => ⟨.num `_pure (k + i)⟩

theorem fresh_eq (tc : TravCtx) (pc : PureCtx) (s : ErasureState) (ls : LcnfPureState) :
    (liftM (Backend.freshFVarId (m := LcnfPureM)) : EraseT LcnfPureM FVarId) s tc pc ls =
      .ok ((⟨.num `_pure ls.next⟩, s), { ls with next := ls.next + 1 }) := rfl

theorem bind_eq {α β} (x : EraseT LcnfPureM α) (f : α → EraseT LcnfPureM β) (s tc pc ls) :
    (x >>= f) s tc pc ls = (match x s tc pc ls with
      | .ok ((a, s'), ls') => f a s' tc pc ls'
      | .error e => .error e) := by
  show (StateT.bind x f) s tc pc ls = _
  unfold StateT.bind
  show ReaderT.bind (x s) _ tc pc ls = _
  unfold ReaderT.bind
  show ReaderT.bind (x s tc) _ pc ls = _
  unfold ReaderT.bind
  show StateT.bind (x s tc pc) _ ls = _
  unfold StateT.bind
  show Except.bind (x s tc pc ls) _ = _
  rcases x s tc pc ls with _ | ⟨⟨a, s'⟩, ls'⟩ <;> rfl

theorem mapM_fresh (tc : TravCtx) (pc : PureCtx) : ∀ (names : List Name) (s : ErasureState)
    (ls : LcnfPureState),
    (names.mapM (fun _ => (liftM (Backend.freshFVarId (m := LcnfPureM)) : EraseT LcnfPureM FVarId)))
      s tc pc ls = .ok ((freshList ls.next names.length, s), { ls with next := ls.next + names.length })
  | [], s, ls => by simp [freshList]; rfl
  | n :: names, s, ls => by
    rw [List.mapM_cons, bind_eq, fresh_eq]
    dsimp only
    rw [bind_eq, mapM_fresh tc pc names s]
    dsimp only
    simp only [freshList, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_assoc, Nat.add_comm 1]
    rfl


/-- What a run of `addFix` computes: fresh variables `ids`, and for each member `n` a
definition whose body is `brBody ids (lambdas ps tb)` for a run of `codeTerm` on its code with
the fixpoint map `names ↦ ids`, from a state satisfying the invariant. -/
def AddFixRun (tc : TravCtx) (pc : PureCtx) (K : Name → Prop) (GD : Name → GlobalDecl → Prop)
    (P0 : Name → Prop) (g : Std.HashMap Name Node) (names : List Name) (ids : List FVarId)
    (defs : List (@FixDef LBTerm)) : Prop :=
  (∃ k, ids = freshList k names.length) ∧
  List.Forall₂ (fun n (df : @FixDef LBTerm) => ∃ d c tb s1 s2, g[n]?.bind (·.decl) = some d ∧
    d.value = .code c ∧ d.params.isEmpty = false ∧
    (∃ X : InvX, X.decls = pc.decls ∧ Inv (findConst pc.decls) K GD P0 X s1) ∧
    Runs tc pc (codeTerm (Std.HashMap.ofList (names.zip ids)) c) s1 tb s2 ∧
    df = { name := .named n.toString, body := brBody ids (lambdas d.params tb) }) names defs

theorem addFix_inv (hE : EnvWfX pc Xc) (hcfg : tc.config = { intCtors := ic })
    (hKc : ∀ c ci, findConst pc.decls c = some (.ctorInfo ci) → K c)
    (g : Std.HashMap Name Node) (names : List Name) (hcode : ∀ n ∈ names, CodeOkIn pc g n ic)
    (hKn : ∀ n ∈ names, K n) (hX : X.decls = pc.decls) (hG : GDx pc Xc GD) (hM : MetX pc Xc X)
    (hmetC : ∀ n ∈ names, ∀ m, X.met n m → ∃ d c, g[n]?.bind (·.decl) = some d ∧
      d.value = .code c ∧ Meets (findConst pc.decls) c m)
    (hGfix : ∀ ids defs, AddFixRun tc pc K GD P0 g names ids defs →
      ∀ n i, (n, i) ∈ names.zipIdx → GD n (.constantDecl ⟨some (.fix defs i)⟩))
    {s u s'} (hI : Inv (findConst pc.decls) K GD P0 X s)
    (hr : Runs tc pc (addComponent.addFix g names : EraseT LcnfPureM Unit) s u s') :
    Inv (findConst pc.decls) K GD P0 X s' := by
  unfold addComponent.addFix at hr
  obtain ⟨ids, s1, h1, k1⟩ := hr.bind
  have hids : s1 = s ∧ ∃ k, ids = freshList k names.length := by
    obtain ⟨ls, ls', h⟩ := h1
    rw [mapM_fresh] at h
    cases h
    exact ⟨rfl, _, rfl⟩
  obtain ⟨rfl, hids⟩ := hids
  dsimp only at k1
  obtain ⟨defs, s2, h2, k2⟩ := k1.bind
  let XP : List Name → InvX := fun pre => ⟨fun m => X.lo m ∨ ∃ n ∈ pre, X.met n m, X.decls, X.met, X.xa⟩
  have hmap := Runs.mapM_pre (fun pre s => Inv (findConst pc.decls) K GD P0 (XP pre) s)
    (fun n (df : @FixDef LBTerm) => ∃ d c tb s1 s2, g[n]?.bind (·.decl) = some d ∧
      d.value = .code c ∧ d.params.isEmpty = false ∧
      (∃ X : InvX, X.decls = pc.decls ∧ Inv (findConst pc.decls) K GD P0 X s1) ∧
      Runs tc pc (codeTerm (Std.HashMap.ofList (names.zip ids)) c) s1 tb s2 ∧
      df = { name := .named n.toString, body := brBody ids (lambdas d.params tb) }) names []
    (fun n hn pre s0 b s0' hP h => ?_) h2
    (hI.weakLo rfl (fun m h => h.elim id (fun ⟨_, h, _⟩ => by cases h)) (fun _ _ h => h) (fun _ h => h))
  · obtain ⟨hI2, hQ⟩ := hmap
    simp only [List.nil_append] at hI2
    have hG := hGfix ids defs ⟨hids, hQ⟩
    obtain ⟨u3, s3, h3, k3⟩ := k2.bind
    obtain ⟨rfl, rfl⟩ := k3.pure
    have := Runs.forIn_list _ (fun (l : List (Name × Nat)) (_ : PUnit) s0 =>
      Inv (findConst pc.decls) K GD P0 (XP names) s0 ∧ ∀ p ∈ l, p ∈ names.zipIdx) ?_ _ _ _ _ _
      ⟨hI2, fun p hp => hp⟩ h3
    · exact this.1.weakLo rfl (fun m h => Or.inl h) (fun _ _ h => h) (fun _ h => h)
    · rintro ⟨n, i⟩ l _ s0 r s0' ⟨hP, hK⟩ h
      dsimp only at h
      obtain ⟨u4, s4, h4, k4⟩ := h.bind
      obtain ⟨rfl, rfl⟩ := k4.pure
      have hm := hK _ (.head _)
      have hn : n ∈ names := by
        obtain ⟨-, hlt, he⟩ := List.mem_zipIdx hm
        exact he ▸ List.getElem_mem _
      refine ⟨_, rfl, Inv.addConst hP (hKn n hn) (hG n i hm)
        (fun m hmt => hP.lo m (.inr ⟨n, hn, hmt⟩)) ?_ ?_ ?_, fun p hp => hK p (.tail _ hp)⟩
      · rw [h4.modify]
      · rw [h4.modify]
      · rw [h4.modify]
  · try dsimp only at h
    split at h
    · rename_i d hd
      try dsimp only at h
      split at h
      · obtain ⟨e, s5, h5, k5⟩ := h.bind
        exact h5.error.elim
      · obtain ⟨body, s5, h5, k5⟩ := h.bind
        obtain ⟨c, hc, tb, htb, rfl⟩ := declBody_spec h5
        obtain ⟨hok, hwf⟩ := hcode n hn d hd c hc
        obtain ⟨hI5', hreg5⟩ := codeTerm_inv (X := XP pre) hE hcfg hKc hok hwf hX hG (hM.ofMet rfl rfl) hP htb
        have hI5 : Inv (findConst pc.decls) K GD P0 (XP (pre ++ [n])) s5 := by
          refine (hI5'.withReg (fun m => X.met n m) ?_).weakLo rfl ?_ (fun _ _ hh => hh) (fun _ hh => hh)
          · intro m hm
            obtain ⟨d', c', hd', hc', hmc⟩ := hmetC n hn m hm
            rw [hd] at hd'; cases hd'; rw [hc] at hc'; cases hc'
            exact hreg5 m hmc
          · intro m hlo
            rcases hlo with hlo | ⟨k, hk, hkm⟩
            · exact .inl (.inl hlo)
            · rcases List.mem_append.mp hk with hk | hk
              · exact .inl (.inr ⟨k, hk, hkm⟩)
              · simp only [List.mem_singleton] at hk; subst hk; exact .inr hkm
        obtain ⟨b6, s6, h6, k6⟩ := k5.bind
        have hs6 := Runs.forIn_list _ (fun l b s => s = s5 ∧ ∃ pre, pre ++ l = ids.reverse.zipIdx ∧
            b = pre.foldl (fun b (x : FVarId × Nat) => toBvar x.1 x.2 b) (lambdas d.params tb))
          ?_ _ _ _ _ _ ⟨rfl, [], rfl, rfl⟩ h6
        · obtain ⟨hs, pre, hpre, hb⟩ := hs6
          subst hs
          simp only [List.append_nil] at hpre
          subst hpre
          obtain ⟨rfl, rfl⟩ := k6.pure
          refine ⟨hI5, d, c, tb, s0, _, hd, hc, by simpa using ‹¬d.params.isEmpty = true›,
            ⟨XP pre, hX, hP⟩, htb, ?_⟩
          rw [hb]; rfl
        · rintro ⟨x, i⟩ l b s7 r s7' ⟨rfl, pre, hpre, hb⟩ h7
          obtain ⟨rfl, rfl⟩ := h7.pure
          refine ⟨_, rfl, rfl, pre ++ [(x, i)], by rw [← hpre]; simp, ?_⟩
          rw [List.foldl_append, ← hb]; rfl
    · exact h.error.elim


theorem Runs.discard {α} {x : EraseT LcnfPureM α} {s u s'}
    (h : Runs tc pc (Functor.discard x : EraseT LcnfPureM PUnit) s u s') :
    ∃ a, Runs tc pc x s a s' := by
  rw [show (Functor.discard x : EraseT LcnfPureM PUnit) = (x >>= fun _ => Pure.pure PUnit.unit) from
    rfl] at h
  obtain ⟨a, s1, h1, k1⟩ := h.bind
  obtain ⟨rfl, rfl⟩ := k1.pure
  exact ⟨a, h1⟩

theorem addComponent_inv (hE : EnvWfX pc Xc) (hcfg : tc.config = { intCtors := ic })
    (hKc : ∀ c ci, findConst pc.decls c = some (.ctorInfo ci) → K c)
    (g : Std.HashMap Name Node) (comp : List Name) (hcode : ∀ n ∈ comp, CodeOkIn pc g n ic)
    (hbuilt : ∀ n ∈ comp, g[n]?.bind (·.decl) = none → BuiltinOk pc n)
    (hKn : ∀ n ∈ comp, K n)
    (hGax : ∀ n ∈ comp, g[n]?.bind (·.decl) = none → GD n (.constantDecl ⟨none⟩))
    (hGnr : ∀ n ∈ comp, ∀ d c, g[n]?.bind (·.decl) = some d → d.value = .code c →
      ∀ (X : InvX) s tb s', X.decls = pc.decls → Inv (findConst pc.decls) K GD P0 X s →
        Runs tc pc (codeTerm ∅ c) s tb s' → GD n (.constantDecl ⟨some (lambdas d.params tb)⟩))
    (hX : X.decls = pc.decls) (hG : GDx pc Xc GD) (hM : MetX pc Xc X)
    (hmetC : ∀ n ∈ comp, ∀ m, X.met n m → ∃ d c, g[n]?.bind (·.decl) = some d ∧
      d.value = .code c ∧ Meets (findConst pc.decls) c m)
    (hGfix : (∀ m, comp = [m] → ((g[m]?.map (·.deps.contains m)).getD false) = true) →
      ∀ ids defs, AddFixRun tc pc K GD P0 g comp ids defs →
        ∀ n i, (n, i) ∈ comp.zipIdx → GD n (.constantDecl ⟨some (.fix defs i)⟩))
    {s u s'} (hI : Inv (findConst pc.decls) K GD P0 X s)
    (hr : Runs tc pc (addComponent .base g comp : EraseT LcnfPureM Unit) s u s') :
    Inv (findConst pc.decls) K GD P0 X s' := by
  unfold addComponent at hr
  dsimp only at hr
  split at hr
  · rename_i n
    obtain ⟨st, s1, h1, k1⟩ := hr.bind
    obtain ⟨rfl, rfl⟩ := h1.get
    split at k1
    · exact (k1.pure).2 ▸ hI
    split at k1
    · rename_i hnone
      obtain ⟨c?, s2, h2, k2⟩ := k1.bind
      obtain ⟨rfl, rfl⟩ := h2.find
      split at k2
      · obtain ⟨kn, hkn⟩ := Runs.discard k2
        exact getConstKn_axiom hcfg (hbuilt n (.head _) hnone) (hKn n (.head _))
          (hGax n (.head _) hnone) (fun m hm => by
            obtain ⟨d, c, hd, -⟩ := hmetC n (.head _) m hm
            rw [hnone] at hd; cases hd) hI hkn
      · obtain ⟨u3, s3, h3, k3⟩ := k2.bind
        have := h3.log; subst this
        exact addAxiom_spec hI (hKn n (.head _)) (hGax n (.head _) hnone) (fun m hm => by
            obtain ⟨d, c, hd, -⟩ := hmetC n (.head _) m hm
            rw [hnone] at hd; cases hd) k3
    · rename_i d hd
      dsimp only at k1
      split at k1
      · obtain ⟨t, s2, h2, k2⟩ := k1.bind
        obtain ⟨c, hc, tb, htb, rfl⟩ := declBody_spec h2
        obtain ⟨hok, hwf⟩ := hcode n (.head _) d hd c hc
        obtain ⟨hI2, hreg2⟩ := codeTerm_inv hE hcfg hKc hok hwf hX hG hM hI htb
        obtain ⟨u3, s3, h3, k3⟩ := k2.bind
        obtain ⟨rfl, rfl⟩ := k3.pure
        refine Inv.addConst hI2 (hKn n (.head _)) (hGnr n (.head _) d c hd hc _ _ _ _ hX hI htb)
          (fun m hm => ?_) (by rw [h3.modify]) (by rw [h3.modify]) (by rw [h3.modify])
        obtain ⟨d', c', hd', hc', hmc⟩ := hmetC n (.head _) m hm
        rw [hd] at hd'; cases hd'; rw [hc] at hc'; cases hc'
        exact hreg2 m hmc
      · rename_i hrec
        refine addFix_inv hE hcfg hKc g [n] hcode hKn hX hG hM hmetC (hGfix fun m hm => ?_) hI k1
        cases hm; simpa using hrec
  · rename_i hne
    refine addFix_inv hE hcfg hKc g comp hcode hKn hX hG hM hmetC (hGfix fun m hm => ?_) hI hr
    exact absurd hm (hne m)

/-! ## The run of `eraseLcnfPure` -/

theorem ofList_map_get {β γ} (l : List (Name × β)) (φ : Name × β → Name × γ)
    (hφ : ∀ x, (φ x).1 = x.1) (hnd : (l.map (·.1)).Nodup) {n : Name} {b : β} (hmem : (n, b) ∈ l) :
    (Std.HashMap.ofList (l.map φ))[n]? = some (φ (n, b)).2 := by
  have hm : ((φ (n, b)).1, (φ (n, b)).2) ∈ l.map φ := List.mem_map_of_mem hmem
  refine Std.HashMap.getElem?_ofList_of_mem (by rw [hφ]; exact BEq.rfl) ?_ hm
  rw [List.pairwise_map]
  refine (List.pairwise_map.mp hnd).imp ?_
  intro a c hac
  rw [hφ, hφ]; simpa using hac

theorem graphOf_get {m : Bool} {F : Name → Option ConstantInfo} {comps : List Component}
    (hnd : (comps.flatten.map (·.1)).Nodup) {n : Name} {d? : Option (Decl .pure)}
    (hmem : (n, d?) ∈ comps.flatten) :
    (graphOf m F comps)[n]?.bind (·.decl) =
      match d? with
      | some d => (declCode? (some d)).map fun _ => d
      | none => none := by
  unfold graphOf
  rw [ofList_map_get _ _ (fun x => by rcases x with ⟨n, d?⟩; dsimp only; split <;> rfl) hnd hmem]
  rcases d? with _ | d
  · rfl
  · dsimp only
    cases declCode? (some d) <;> rfl


theorem eraseLcnfPure_runs {comps : List Component} {f : Name} {lenv main ws}
    (htr : eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws)) :
    ∃ s, Runs { «config» := { intCtors := ic } } pc (do
      for comp in comps do
        addComponent .base (graphOf true (findConst pc.decls) comps) (comp.map (·.1))
      knOf {} f : EraseT LcnfPureM LBTerm) {} main s ∧ lenv = s.gdecls := by
  unfold eraseLcnfPure at htr
  simp only [bind, Except.bind] at htr
  split at htr
  · cases htr
  · rename_i r hr
    obtain ⟨⟨t, s⟩, st⟩ := r
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, ASTType.untyped.injEq,
      Option.some.injEq] at htr
    obtain ⟨⟨rfl, rfl⟩, -⟩ := htr
    exact ⟨s, ⟨{}, st, hr⟩, rfl⟩

/-- What the run needs of the components: distinct names, code in the fragment and well-formed,
the constants without code are builtins that the translation emits as axioms. -/
structure CompsOk (pc : PureCtx) (comps : List Component) (ic : Bool := false) : Prop where
  nodup : (comps.flatten.map (·.1)).Nodup
  code : ∀ p ∈ comps.flatten, ∀ d c, p.2 = some d → d.value = .code c →
    codeOk c = true ∧ codeWf (findConst pc.decls) c ic = true
  hasCode : ∀ p ∈ comps.flatten, ∀ d, p.2 = some d → ∃ c, d.value = .code c
  builtin : ∀ p ∈ comps.flatten, p.2 = none → BuiltinOk pc p.1
  /-- The code of a declaration uses only its parameters and the variables it binds. -/
  scopes : ∀ p ∈ comps.flatten, ∀ d c, p.2 = some d → d.value = .code c →
    scopedC (d.params.toList.map (·.fvarId)) c = true

theorem CompsOk.codeOkIn {comps : List Component} (hC : CompsOk pc comps ic) {n : Name}
    {d? : Option (Decl .pure)} (hmem : (n, d?) ∈ comps.flatten) :
    CodeOkIn pc (graphOf true (findConst pc.decls) comps) n ic := by
  intro d hd c hc
  rw [graphOf_get hC.nodup hmem] at hd
  rcases d? with _ | d'
  · cases hd
  · simp only [Option.map_eq_some_iff] at hd
    obtain ⟨_, -, rfl⟩ := hd
    exact hC.code _ hmem _ _ rfl hc

theorem CompsOk.builtinOk {comps : List Component} (hC : CompsOk pc comps ic) {n : Name}
    {d? : Option (Decl .pure)} (hmem : (n, d?) ∈ comps.flatten)
    (hn : (graphOf true (findConst pc.decls) comps)[n]?.bind (·.decl) = none) : BuiltinOk pc n := by
  rw [graphOf_get hC.nodup hmem] at hn
  rcases d? with _ | d
  · exact hC.builtin _ hmem rfl
  · obtain ⟨c, hc⟩ := hC.hasCode _ hmem d rfl
    obtain ⟨sig, value, rec, ia⟩ := d
    simp only at hc; subst hc
    simp [declCode?] at hn

theorem inv_empty {F} {d : List ConstantInfo} {mt : Name → Name → Prop} {xa : Name → Prop} :
    Inv F K GD (fun _ => False) ⟨fun _ => False, d, mt, xa⟩ {} :=
  ⟨fun n kn h => by simp at h, fun n kn h => by simp at h, fun n p h => by simp at h,
    fun e he => by simp at he, fun n kn h => by simp at h, fun n h => h.elim,
    fun n p h => by simp at h, fun n h => h.elim, fun n kn h => by simp at h,
    fun n p h => by simp at h⟩

/-- The constants of the components before the root, or constructors. -/
def KPre (pc : PureCtx) (pre : List Component) (n : Name) : Prop :=
  n ∈ pre.flatten.map (·.1) ∨ ∃ ci, findConst pc.decls n = some (.ctorInfo ci)

theorem not_mem_of_forall₂ {α β} {n : α} : ∀ {l : List α} {bs : List β},
    List.Forall₂ (fun a _ => a ≠ n) l bs → n ∉ l
  | _, _, .nil, h => by cases h
  | _, _, .cons h hs, hm => by
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact h rfl
    · exact not_mem_of_forall₂ hs hm'

theorem addFix_fails {tc : TravCtx} (g : Std.HashMap Name Node) {names : List Name} {n : Name}
    (hn : n ∈ names) {d : Decl .pure} (hd : g[n]?.bind (·.decl) = some d)
    (hp : d.params.isEmpty = true) {s u s'}
    (hr : Runs tc pc (addComponent.addFix g names : EraseT LcnfPureM Unit) s u s') : False := by
  unfold addComponent.addFix at hr
  obtain ⟨ids, s1, h1, k1⟩ := hr.bind
  dsimp only at k1
  obtain ⟨defs, s2, h2, k2⟩ := k1.bind
  have := (Runs.mapM (fun _ => True) (fun a _ => a ≠ n) names
    (fun a ha s0 b s0' _ h => ⟨trivial, ?_⟩) h2 trivial).2
  · exact not_mem_of_forall₂ this hn
  · rintro rfl
    try dsimp only at h
    rw [hd] at h
    try dsimp only at h
    rw [if_pos hp] at h
    obtain ⟨e, s5, h5, k5⟩ := h.bind
    exact h5.error.elim


/-- The constructors of the inductives that the code of the components meets are in `Γ.C`. -/
def CompsC (F : Name → Option ConstantInfo) (Γ : Ctx) (comps : List Component) : Prop :=
  ∀ m d body, (m, some d) ∈ comps.flatten → d.value = .code body → CtorsC F Γ body

/-- The state after the root's component: `f` is translated to its kername, and the first entry
of the environment is the translation of its code. -/
def RootDone (Γ : Ctx) (Xc : Name → Prop) (f : Name) (body : Code .pure) (s : ErasureState) : Prop :=
  s.constants[f]? = some (toKername f) ∧ ∃ tb rest, TrCodeX Γ Xc body tb ∧ FVIn [] tb ∧
    s.gdecls = (toKername f, .constantDecl ⟨some tb⟩) :: rest

theorem root_step {Γ : Ctx} (hE : EnvWfX pc Xc) (hΓF : Γ.F = findConst pc.decls)
    {pre : List Component} {f : Name} {d : Decl .pure} {body : Code .pure}
    (hHc : ∀ n, KPre pc pre n → (∀ ci, findConst pc.decls n ≠ some (.ctorInfo ci)) →
      Γ.H n (.const (toKername n))) (hHcl : ∀ c h, Γ.H c h → closedn 0 h = true)
    (hbool : ∀ b, indIdOf (findConst pc.decls) ``Bool = some b → b = Γ.boolInd)
    (hHnf : ∀ c h, Γ.H c h → NoFV h)
    (hC : CompsOk pc (pre ++ [[(f, some d)]]) ic)
    (hnc : ∀ ci, findConst pc.decls f ≠ some (.ctorInfo ci))
    (hd : d.value = .code body) (hp : d.params.isEmpty = true) (hsc : scopedC [] body = true)
    (hCb : CtorsC (findConst pc.decls) Γ body) (hX : X.decls = pc.decls) (hG : GDx pc Xc GD)
    (hM : MetX pc Xc X) {s u s'}
    (hI : Inv (findConst pc.decls) (KPre pc pre) GD P0 X s)
    (hr : Runs { «config» := { intCtors := ic } } pc (addComponent .base
      (graphOf true (findConst pc.decls) (pre ++ [[(f, some d)]])) [f] : EraseT LcnfPureM Unit)
      s u s') : RootDone Γ Xc f body s' := by
  have hroot : (f, some d) ∈ (pre ++ [[(f, some d)]]).flatten := by simp
  have hfpre : f ∉ pre.flatten.map (·.1) := by
    intro hf
    have := hC.nodup
    rw [List.flatten_append, List.map_append] at this
    exact (List.nodup_append.mp this).2.2 _ hf _ (by simp) rfl
  have hgf : (graphOf true (findConst pc.decls) (pre ++ [[(f, some d)]]))[f]?.bind (·.decl) =
      some d := by
    rw [graphOf_get hC.nodup hroot]
    have : declCode? (some d) = some body := by
      obtain ⟨sig, value, rec, ia⟩ := d
      simp only at hd; subst hd; rfl
    simp [this]
  unfold addComponent at hr
  dsimp only at hr
  obtain ⟨st5, s5, h5, k5⟩ := hr.bind
  obtain ⟨hst, hs5⟩ := h5.get
  rw [hst, hs5] at k5
  have hnf : s.constants.contains f = false := by
    cases hc : s.constants[f]? with
    | none => rw [Erasure.AssocMap.contains_eq_isSome_getElem?, hc]; rfl
    | some kn =>
      rcases hI.keys f kn hc with h | ⟨ci, h⟩
      · exact absurd h hfpre
      · exact absurd h (hnc ci)
  rw [hnf] at k5
  simp only [Bool.false_eq_true, ite_false] at k5
  rw [hgf] at k5
  dsimp only at k5
  split at k5
  · obtain ⟨t, s6, h6, k6⟩ := k5.bind
    obtain ⟨c, hc, tb, htb, rfl⟩ := declBody_spec h6
    rw [hd] at hc; cases hc
    have H : HypsX { «config» := { intCtors := ic } } pc Γ Xc ∅ (KPre pc pre) ic :=
      ⟨fun c ci h => .inr ⟨ci, h⟩, hE, hΓF, rfl, hHc, fun n x h => by simp at h, hbool, hHcl⟩
    obtain ⟨hok, hwf⟩ := hC.code _ hroot d body rfl hd
    obtain ⟨-, htr, -⟩ := codeTerm_specX H hG _ body (Nat.lt_succ_self _) hok hwf hCb _ _ _ _ hX hM hI htb
    have hfv := codeTerm_fvX (xs0 := []) H (fun c h hh y _ => hHnf c h hh y) hG hM hX _ body
      (Nat.lt_succ_self _) hok hwf [] (fun y hy => by cases hy) hsc _ _ _ hI htb
    obtain ⟨u7, s7, h7, k7⟩ := k6.bind
    obtain ⟨rfl, rfl⟩ := k7.pure
    rw [h7.modify]
    have hpe : d.params = #[] := by simpa using hp
    refine ⟨by simp, tb, s6.gdecls, htr, hfv, ?_⟩
    simp [lambdas, hpe]
  · exact (addFix_fails _ (List.mem_singleton_self f) hgf hp k5).elim

theorem root_run {Γ : Ctx} (hE : EnvWfX pc Xc) (hΓF : Γ.F = findConst pc.decls)
    {pre : List Component} {f : Name} {d : Decl .pure} {body : Code .pure}
    (hHc : ∀ n, KPre pc pre n → (∀ ci, findConst pc.decls n ≠ some (.ctorInfo ci)) →
      Γ.H n (.const (toKername n))) (hHcl : ∀ c h, Γ.H c h → closedn 0 h = true)
    (hbool : ∀ b, indIdOf (findConst pc.decls) ``Bool = some b → b = Γ.boolInd)
    (hHnf : ∀ c h, Γ.H c h → NoFV h)
    (hC : CompsOk pc (pre ++ [[(f, some d)]]) ic)
    (hnc : ∀ ci, findConst pc.decls f ≠ some (.ctorInfo ci))
    (hd : d.value = .code body) (hp : d.params.isEmpty = true) (hsc : scopedC [] body = true)
    (hCb : CtorsC (findConst pc.decls) Γ body) {lenv main ws}
    (htr : eraseLcnfPure pc { intCtors := ic } .base (pre ++ [[(f, some d)]]) f =
      .ok (.untyped lenv (some main), ws)) :
    main = .const (toKername f) ∧ ∃ tb, TrCodeX Γ Xc body tb ∧ FVIn [] tb ∧
      lookupConst lenv (toKername f) = some ⟨some tb⟩ := by
  obtain ⟨s, hr, rfl⟩ := eraseLcnfPure_runs htr
  obtain ⟨u, s1, h1, k1⟩ := hr.bind
  have hKc : ∀ c ci, findConst pc.decls c = some (.ctorInfo ci) → KPre pc pre c :=
    fun c ci h => .inr ⟨ci, h⟩
  have hloop := Runs.forIn_list _ (fun (l : List Component) (_ : PUnit) s0 =>
      (Inv (findConst pc.decls) (KPre pc pre) (fun _ _ => True) (fun _ => False)
        ⟨fun _ => False, pc.decls, fun _ _ => False, fun _ => False⟩ s0 ∧
        ∃ p, l = p ++ [[(f, some d)]] ∧ ∀ c ∈ p, c ∈ pre) ∨
      (l = [] ∧ RootDone Γ Xc f body s0)) ?_ _ _ _ _ _ (.inl ⟨inv_empty, pre, rfl, fun c hc => hc⟩) h1
  · rcases hloop with ⟨-, p, hp', -⟩ | ⟨-, hdone, tb, rest, htb, hfv, hg⟩
    · cases p <;> simp at hp'
    · obtain ⟨rfl, hk⟩ := knOf_spec k1
      rcases hk with ⟨x, hx, -⟩ | ⟨-, kn, hkn, rfl⟩
      · simp at hx
      · rw [hdone] at hkn; cases hkn
        refine ⟨rfl, tb, htb, hfv, ?_⟩
        simp only [lookupConst, hg, List.find?_cons, kername_beq_self]
  · rintro comp l _ s0 r s0' hI h
    obtain ⟨u3, s3, h3, k3⟩ := h.bind
    obtain ⟨rfl, rfl⟩ := k3.pure
    refine ⟨_, rfl, ?_⟩
    rcases hI with ⟨hI0, p, hpl, hpre⟩ | ⟨h, -⟩
    · cases p with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hpl
        obtain ⟨rfl, rfl⟩ := hpl
        simp only [List.map_cons, List.map_nil] at h3
        exact .inr ⟨rfl, root_step hE hΓF hHc hHcl hbool hHnf hC hnc hd hp hsc hCb rfl (fun _ _ _ => trivial)
          ⟨fun _ _ _ _ h => h, fun _ h => by exact h.elim⟩ hI0 h3⟩
      | cons comp' p =>
        simp only [List.cons_append, List.cons.injEq] at hpl
        obtain ⟨rfl, rfl⟩ := hpl
        have hcp : comp ∈ pre := hpre _ (.head _)
        have hmemc : ∀ n ∈ comp.map (·.1), ∃ d?, (n, d?) ∈ (pre ++ [[(f, some d)]]).flatten := by
          intro n hn
          obtain ⟨⟨n', d?⟩, hm, rfl⟩ := List.mem_map.mp hn
          exact ⟨d?, List.mem_flatten.mpr ⟨comp, List.mem_append_left _ hcp, hm⟩⟩
        refine .inl ⟨addComponent_inv hE rfl hKc _ _ (fun n hn => ?_) (fun n hn => ?_)
          (fun n hn => ?_) (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) rfl
          (fun _ _ _ => trivial) ⟨fun _ _ _ _ h => h, fun _ h => by exact h.elim⟩ (fun _ _ _ h => by exact h.elim) (fun _ _ _ _ _ _ _ => trivial) hI0 h3, p, rfl,
          fun c hc => hpre c (.tail _ hc)⟩
        · obtain ⟨d?, hm⟩ := hmemc n hn
          exact hC.codeOkIn hm
        · obtain ⟨d?, hm⟩ := hmemc n hn
          exact hC.builtinOk hm
        · obtain ⟨⟨n', d?⟩, hm, rfl⟩ := List.mem_map.mp hn
          exact .inl (List.mem_map.mpr ⟨_, List.mem_flatten.mpr ⟨comp, hcp, hm⟩, rfl⟩)
    · cases h

theorem eq_of_nodup_fst {α β} {l : List (α × β)} (h : (l.map (·.1)).Nodup) :
    ∀ {a b}, a ∈ l → b ∈ l → a.1 = b.1 → a = b := by
  induction l with
  | nil => intro a b ha; cases ha
  | cons x l ih =>
    intro a b ha hb hab
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
    · rw [ha', hb']
    · subst ha'; exact absurd ⟨b, hb', hab.symm⟩ h.1
    · subst hb'; exact absurd ⟨a, ha', hab⟩ h.1
    · exact ih h.2 ha' hb' hab

/-- The field `root` of the main theorem's assumptions, from the success of the translation. -/
theorem root_ofX {Γ : Ctx} (hE : EnvWfX pc Xc) (hΓF : Γ.F = findConst pc.decls)
    {comps : List Component}
    (hHc : ∀ c ∈ comps.flatten.map (·.1), Γ.H c (.const (toKername c)))
    (hHok : ∀ c h, Γ.H c h → closedn 0 h = true ∧ NoFV h)
    (hbool : indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    {f : Name} (hC : CompsOk pc comps ic)
    (hlast : ∃ pre d0, comps = pre ++ [[(f, some d0)]])
    (hnc : ∀ ci, findConst pc.decls f ≠ some (.ctorInfo ci))
    (hCC : CompsC (findConst pc.decls) Γ comps) {lenv main ws}
    (htr : eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws))
    (R : Realizer) :
    ∀ d body, (progOfComps Γ.F comps).decl? f = some d → d.value = .code body →
      d.params.isEmpty = true →
      ∃ tb, TrCodeX Γ Xc body tb ∧ ∀ t, Ev R lenv (subst (fun _ => .box) tb) t → Ev R lenv main t := by
  intro d body hdecl hd hp
  obtain ⟨pre, d0, rfl⟩ := hlast
  have hroot : (f, some d0) ∈ (pre ++ [[(f, some d0)]]).flatten := by simp
  have hdd : d = d0 := by
    simp only [progOfComps] at hdecl
    cases hfind : (pre ++ [[(f, some d0)]]).flatten.find? (·.1 == f) with
    | none => rw [hfind] at hdecl; cases hdecl
    | some q =>
      rw [hfind] at hdecl
      have hq := List.mem_of_find?_eq_some hfind
      have hq1 : q.1 = f := by simpa using List.find?_some hfind
      have := eq_of_nodup_fst hC.nodup hq hroot hq1
      subst this
      simpa using hdecl.symm
  subst hdd
  have hsc : scopedC [] body = true := by
    have := hC.scopes _ hroot d body rfl hd
    have hpe : d.params = #[] := by simpa using hp
    simpa [hpe] using this
  obtain ⟨rfl, tb, htb, hfv, hlk⟩ := root_run hE hΓF
    (fun n hn hnc' => hHc n (by
      rcases hn with hn | ⟨ci, hci⟩
      · rw [List.flatten_append, List.map_append]; exact List.mem_append_left _ hn
      · exact absurd hci (hnc' ci)))
    (fun c h hc => (hHok c h hc).1) (fun b hb => by rw [hbool] at hb; cases hb; rfl)
    (fun c h hc => (hHok c h hc).2) hC hnc hd hp hsc (hCC f d body hroot hd) htr
  refine ⟨tb, htb, fun t ht => ?_⟩
  rw [subst_noFVar _ tb (fun y => hfv y (List.not_mem_nil))] at ht
  exact .delta hlk rfl ht

/-- `root_ofX` without extern constructors. -/
theorem root_of {Γ : Ctx} (hE : EnvWf pc) (hΓF : Γ.F = findConst pc.decls)
    {comps : List Component}
    (hHc : ∀ c ∈ comps.flatten.map (·.1), Γ.H c (.const (toKername c)))
    (hHok : ∀ c h, Γ.H c h → closedn 0 h = true ∧ NoFV h)
    (hbool : indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    {f : Name} (hC : CompsOk pc comps ic)
    (hlast : ∃ pre d0, comps = pre ++ [[(f, some d0)]])
    (hnc : ∀ ci, findConst pc.decls f ≠ some (.ctorInfo ci))
    (hCC : CompsC (findConst pc.decls) Γ comps) {lenv main ws}
    (htr : eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws))
    (R : Realizer) :
    ∀ d body, (progOfComps Γ.F comps).decl? f = some d → d.value = .code body →
      d.params.isEmpty = true →
      ∃ tb, TrCode Γ body tb ∧ ∀ t, Ev R lenv (subst (fun _ => .box) tb) t → Ev R lenv main t :=
  root_ofX hE hΓF hHc hHok hbool hC hlast hnc hCC htr R

end LcnfProof.Sim.Adequacy
