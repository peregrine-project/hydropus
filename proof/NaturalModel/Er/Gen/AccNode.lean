import NaturalModel.Er.Gen.AccState
import NaturalModel.Er.Gen.AccMono
import EraseProof.Core.StepsCasesCase

/-!
# One node of the traversal and of the walk

A `Wit` is a position of the traversal and of the two walks: the locals of the run, the renamed locals of the walks, and the
scope. `NodeOK x chk e` says what a run of the function `x` of the traversal gives for the node `e`, if the walk through the
source accepts `e`: the state keeps its invariant and grows, the kept constants are registered, the output is closed up to
the variables of the scope, it is the term of the model (`ModAt`), and outside of a block of recursive definitions the walk
accepts it in each later list of declarations (`AccAt`).
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof EraseProof.OracleAgree EraseProof.TravFrame EraseProof.Steps
open NaturalModel.Struct3.Anon (an)

/-- **A position of the traversal and of the walks.** The run has the locals `L`, maybe with others below them; the walks have
the locals `L'`, the depth `k` and the scope `zs`; `π` renames the variables of the run. `self` has the members of the block of
recursive definitions that is erased, with their variables of λ□. -/
structure Wit where
  π : FVarId → FVarId
  L : List Local
  L' : List Local
  zs : List (Option FVarId)
  k : Nat
  lps : List Name
  p : List Bool
  self : List (Name × FVarId)

namespace Wit

/-- The variable is in the scope. -/
def In (w : Wit) (x : FVarId) : Prop := some x ∈ w.zs

/-- The variable may be free in the output. -/
def Fr (w : Wit) (x : FVarId) : Prop := w.In x ∨ ∃ q ∈ w.self, q.2 = x

/-- The members of the block. -/
def mem (w : Wit) : List Name := w.self.map (·.1)

/-- The scope of the output: the members of the block are the outermost variables, the last one first. -/
def scope (w : Wit) : List (Option FVarId) := w.zs ++ selfZ w.self.reverse

/-- The scope of the model. -/
def zsM (w : Wit) : List (Option FVarId) := w.zs.map (Option.map w.π)

/-- The scope of the walk. -/
def slots (w : Wit) : List Slot := w.zs.map fun z => z.map fun y => (w.π y, ⟨.no, none⟩)

/-- The position fits a run with the counter `N`. -/
structure OK (w : Wit) (N : Nat) : Prop where
  supp : LocalsSupport w.In w.L
  loc : LocR w.π w.In w.L w.L'
  run : ∀ x, w.In x → ∃ i < N, x = fv i
  walk : ∀ x, w.In x → ∃ i < w.k, w.π x = fv i
  inj : ∀ x y, w.In x → w.In y → w.π x = w.π y → x = y
  selfRun : ∀ q ∈ w.self, ∃ i < N, q.2 = fv i
  selfNew : ∀ q ∈ w.self, ¬ w.In q.2
  names : (w.self.map (·.1)).Nodup
  vars : (w.self.map (·.2)).Nodup

/-- Below a binder: the run takes the variable `fv N`, and the walks the variable `fv k`. -/
def push (w : Wit) (N : Nat) (x : Name) (A : Expr) (v : Option Expr) : Wit where
  π := upd w.π (fv N) (fv w.k)
  L := ⟨fv N, x, A, v⟩ :: w.L
  L' := ⟨fv w.k, x, ren w.π A, v.map (ren w.π)⟩ :: w.L'
  zs := some (fv N) :: w.zs
  k := w.k + 1
  lps := w.lps
  p := w.p
  self := w.self

/-- Below a `let` of λ□ for which the source has no variable. -/
def skip (w : Wit) : Wit := { w with zs := none :: w.zs }

variable {w : Wit} {N : Nat}

theorem fv_inj {i j : Nat} (h : fv i = fv j) : i = j := pureFVar_inj h

theorem OK.mono {N' : Nat} (h : w.OK N) (hN : N ≤ N') : w.OK N' :=
  ⟨h.supp, h.loc, fun x hx => let ⟨i, hi, e⟩ := h.run x hx; ⟨i, by omega, e⟩, h.walk, h.inj,
    fun q hq => let ⟨i, hi, e⟩ := h.selfRun q hq; ⟨i, by omega, e⟩, h.selfNew, h.names, h.vars⟩

theorem OK.fresh (h : w.OK N) {x : FVarId} (hx : w.In x) : x ≠ fv N := by
  obtain ⟨i, hi, rfl⟩ := h.run x hx
  intro e; have := fv_inj e; omega

theorem push_In {x : Name} {A : Expr} {v : Option Expr} {y : FVarId} : (w.push N x A v).In y ↔ y = fv N ∨ w.In y := by
  unfold In push
  simp only [List.mem_cons, Option.some.injEq]

theorem ren_push (h : w.OK N) {x : Name} {A : Expr} {v : Option Expr} {e : Expr} (he : FVarsIn w.In e) :
    ren (w.push N x A v).π e = ren w.π e :=
  ren_congr (fun _ hy => upd_ne (h.fresh hy)) he

theorem fvarsIn_push {x : Name} {A : Expr} {v : Option Expr} {e : Expr} (he : FVarsIn w.In e) :
    FVarsIn (w.push N x A v).In e := fvarsIn_mono (fun _ hy => push_In.2 (.inr hy)) he

theorem ren_new {x : Name} {A : Expr} {v : Option Expr} : ren (w.push N x A v).π (.fvar (fv N)) = .fvar (fv w.k) := by
  simp only [ren, push, upd_self]

/-- The body of a binder, opened on both sides. -/
theorem ren_open (h : w.OK N) {x : Name} {A : Expr} {v : Option Expr} {b : Expr} (hb : FVarsIn w.In b) :
    ren (w.push N x A v).π (b.instantiate1' (.fvar (fv N))) = (ren w.π b).instantiate1' (.fvar (fv w.k)) := by
  rw [ren_inst, ren_new, ren_push h hb]

theorem fvarsIn_open {x : Name} {A : Expr} {v : Option Expr} {b : Expr} (hb : FVarsIn w.In b) :
    FVarsIn (w.push N x A v).In (b.instantiate1' (.fvar (fv N))) :=
  fvarsIn_inst (p := (w.push N x A v).In) (a := .fvar (fv N))
    (show (w.push N x A v).In (fv N) from push_In.2 (.inl rfl)) (fvarsIn_push hb)

theorem OK.push (h : w.OK N) (x : Name) {A : Expr} {v : Option Expr} (hA : FVarsIn w.In A)
    (hv : ∀ u, v = some u → FVarsIn w.In u) : (w.push N x A v).OK (N + 1) := by
  have hwk : ∀ y, w.In y → (w.push N x A v).π y ≠ fv w.k := fun y hy e => by
    obtain ⟨i, hi, e'⟩ := h.walk y hy
    have := fv_inj ((((upd_ne (h.fresh hy)).symm.trans e).symm.trans e').symm)
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, fun q hq => ?_, fun q hq hI => ?_, h.names, h.vars⟩
  · have := TravFrame.LocalsSupport.push (l := ⟨fv N, x, A, v⟩) h.supp hA hv
    intro y hy l hl
    have hy' : w.In y ∨ y = fv N := (push_In.1 hy).symm
    obtain ⟨h1, h2⟩ := this y hy' l hl
    exact ⟨fvarsIn_mono (fun z hz => push_In.2 hz.symm) h1, fun u hu => fvarsIn_mono (fun z hz => push_In.2 hz.symm) (h2 u hu)⟩
  · intro y hy
    rcases push_In.1 hy with rfl | hy
    · show Pure.findLocal (⟨fv w.k, x, ren w.π A, v.map (ren w.π)⟩ :: w.L') (upd w.π (fv N) (fv w.k) (fv N)) = _
      rw [upd_self]
      show Pure.findLocal (_ :: w.L') (Local.fvarId ⟨fv w.k, x, ren w.π A, v.map (ren w.π)⟩) =
        (Pure.findLocal (_ :: w.L) (Local.fvarId ⟨fv N, x, A, v⟩)).map _
      rw [findLocal_cons_self, findLocal_cons_self]
      simp only [Option.map_some, renL, Option.some.injEq, Local.mk.injEq, true_and]
      refine ⟨upd_self.symm, (ren_push (v := v) (x := x) (A := A) h hA).symm, ?_⟩
      cases v with
      | none => rfl
      | some u => simp only [Option.map_some]; rw [← ren_push (v := some u) (x := x) (A := A) h (hv u rfl)]
    · have hne := h.fresh hy
      have hne' : fv w.k ≠ w.π y := by
        obtain ⟨i, hi, e⟩ := h.walk y hy
        rw [e]; intro e'; have := fv_inj e'; omega
      show Pure.findLocal (⟨fv w.k, x, ren w.π A, v.map (ren w.π)⟩ :: w.L') (upd w.π (fv N) (fv w.k) y) =
        (Pure.findLocal (⟨fv N, x, A, v⟩ :: w.L) y).map _
      rw [upd_ne hne, findLocal_cons_ne hne', findLocal_cons_ne (l := ⟨fv N, x, A, v⟩) hne.symm, h.loc y hy]
      cases hl : Pure.findLocal w.L y with
      | none => rfl
      | some l =>
        obtain ⟨h1, h2⟩ := h.supp y hy l hl
        have e : l.fvarId = y := (fvarId_beq_iff _ _).1
          (List.find?_some (p := fun l : Local => l.fvarId == y) (show w.L.find? _ = some l from hl))
        simp only [Option.map_some, Option.some.injEq]
        exact renL_congr (fun z hz => (upd_ne (h.fresh hz)).symm) (by rw [e]; exact (upd_ne hne).symm) h1 h2
  · intro y hy
    rcases push_In.1 hy with rfl | hy
    · exact ⟨N, by omega, rfl⟩
    · obtain ⟨i, hi, e⟩ := h.run y hy; exact ⟨i, by omega, e⟩
  · intro y hy
    rcases push_In.1 hy with rfl | hy
    · exact ⟨w.k, Nat.lt_succ_self _, upd_self⟩
    · obtain ⟨i, hi, e⟩ := h.walk y hy
      exact ⟨i, Nat.lt_succ_of_lt hi, (upd_ne (h.fresh hy)).trans e⟩
  · intro y z hy hz e
    rcases push_In.1 hy with rfl | hy <;> rcases push_In.1 hz with rfl | hz
    · rfl
    · exact absurd (e.symm.trans upd_self) (hwk z hz)
    · exact absurd (e.trans upd_self) (hwk y hy)
    · exact h.inj y z hy hz ((upd_ne (h.fresh hy)).symm.trans (e.trans (upd_ne (h.fresh hz))))
  · obtain ⟨i, hi, e⟩ := h.selfRun q hq
    exact ⟨i, by omega, e⟩
  · rcases push_In.1 hI with e | hI
    · obtain ⟨i, hi, e'⟩ := h.selfRun q hq
      have := fv_inj (e'.symm.trans e)
      omega
    · exact h.selfNew q hq hI

theorem skip_In {y : FVarId} : w.skip.In y ↔ w.In y := by simp [In, skip]

theorem OK.skip (h : w.OK N) : w.skip.OK N := by
  have e : w.skip.In = w.In := funext fun y => propext skip_In
  exact ⟨by rw [e]; exact h.supp, by rw [e]; exact h.loc, by rw [e]; exact h.run, by rw [e]; exact h.walk,
    by rw [e]; exact h.inj, h.selfRun, by rw [e]; exact h.selfNew, h.names, h.vars⟩

theorem push_Fr {x : Name} {A : Expr} {v : Option Expr} {y : FVarId} (h : (w.push N x A v).Fr y) : y = fv N ∨ w.Fr y := by
  rcases h with h | h
  · exact (push_In.1 h).imp id .inl
  · exact .inr (.inr h)

theorem skip_Fr {y : FVarId} : w.skip.Fr y ↔ w.Fr y := or_congr skip_In .rfl

theorem slots_push (h : w.OK N) {x : Name} {A : Expr} {v : Option Expr} :
    (w.push N x A v).slots = some (fv w.k, ⟨.no, none⟩) :: w.slots := by
  unfold slots push
  simp only [List.map_cons, Option.map_some, upd_self, List.cons.injEq, true_and]
  refine List.map_congr_left fun z hz => ?_
  cases z with
  | none => rfl
  | some y => simp only [Option.map_some, upd_ne (h.fresh (show w.In y from hz))]

theorem zsM_push (h : w.OK N) {x : Name} {A : Expr} {v : Option Expr} : (w.push N x A v).zsM = some (fv w.k) :: w.zsM := by
  unfold zsM push
  simp only [List.map_cons, Option.map_some, upd_self, List.cons.injEq, true_and]
  refine List.map_congr_left fun z hz => ?_
  cases z with
  | none => rfl
  | some y => simp only [Option.map_some, upd_ne (h.fresh (show w.In y from hz))]

theorem zsM_length : w.zsM.length = w.zs.length := List.length_map _

/-- The index of a variable of the scope, in the run and in the model. -/
theorem pos_In (h : w.OK N) {x : FVarId} (hx : w.In x) : Mod.posZ w.scope x = Mod.posZ w.zsM (w.π x) := by
  unfold scope zsM
  rw [posZ_left hx, posZ_map hx fun y hy e => h.inj y x hy hx e]

/-- The index of a member of the block. -/
theorem pos_self (h : w.OK N) {q : Name × FVarId} (hq : q ∈ w.self) :
    some q.2 ∈ w.scope ∧ Mod.posZ w.scope q.2 = w.zsM.length + w.mem.reverse.idxOf q.1 := by
  unfold scope
  refine ⟨List.mem_append_right _ (List.mem_map.2 ⟨q, List.mem_reverse.2 hq, rfl⟩), ?_⟩
  rw [posZ_right (h.selfNew q hq), zsM_length, posZ_self (m := q.1) (List.mem_reverse.2 hq)
    (by rw [List.map_reverse]; exact List.nodup_reverse.2 h.names) (by rw [List.map_reverse]; exact List.nodup_reverse.2 h.vars),
    List.map_reverse]
  rfl

theorem slots_skip : w.skip.slots = none :: w.slots := rfl

theorem slots_length : w.slots.length = w.zs.length := List.length_map _

end Wit

variable {decls : List ConstantInfo} {S : List At}

/-! ## The oracle at the two sides -/

section oracle

variable {view : EnvView} {cfg : ErasureConfig} (hS : Setting decls S view cfg) {w : Wit} {N : Nat} (hw : w.OK N) {e : Expr} (he : FVarsIn w.In e)
include hS hw he

theorem erasable_ren (f : Nat) : Pure.isErasable ⟨decls⟩ f w.L' (ren w.π e) = Pure.isErasable ⟨decls⟩ f w.L e :=
  isErasable_ren (cx := ⟨decls⟩) hS.closed hw.supp hw.loc f he

theorem level_ren (f : Nat) : Pure.typeLevel ⟨decls⟩ f w.L' (ren w.π e) = Pure.typeLevel ⟨decls⟩ f w.L e :=
  typeLevel_ren (cx := ⟨decls⟩) hS.closed hw.supp hw.loc f he

theorem infer_ren (f : Nat) : Pure.inferType ⟨decls⟩ f w.L' .nil (ren w.π e) = (Pure.inferType ⟨decls⟩ f w.L .nil e).map (ren w.π) :=
  inferType_ren (cx := ⟨decls⟩) hS.closed hw.supp hw.loc f .nil e he (by simp)

theorem nf_ren (f : Nat) : Pure.whnf ⟨decls⟩ f w.L' (ren w.π e) = (Pure.whnf ⟨decls⟩ f w.L e).map (ren w.π) :=
  whnf_ren (cx := ⟨decls⟩) hS.closed hw.supp hw.loc f e he

theorem infer_fv {f : Nat} {T : Expr} (h : Pure.inferType ⟨decls⟩ f w.L .nil e = .ok T) : FVarsIn w.In T :=
  (inferType_agree (cx := ⟨decls⟩) hS.closed hw.supp (fun _ _ => rfl) f .nil e he (by simp)).2 T h

theorem nf_fv {f : Nat} {T : Expr} (h : Pure.whnf ⟨decls⟩ f w.L e = .ok T) : FVarsIn w.In T :=
  (whnf_agree (cx := ⟨decls⟩) hS.closed hw.supp (fun _ _ => rfl) f e he).2 T h

/-- A new local does not change the answers on the old terms. -/
theorem infer_push (f : Nat) (x : Name) (A : Expr) (v : Option Expr) :
    Pure.inferType ⟨decls⟩ f (w.push N x A v).L .nil e = Pure.inferType ⟨decls⟩ f w.L .nil e :=
  ((inferType_agree (cx := ⟨decls⟩) hS.closed hw.supp (fun _ hy =>
    (findLocal_cons_ne (l := ⟨fv N, x, A, v⟩) (hw.fresh hy).symm).symm) f .nil e he (by simp)).1).symm

theorem nf_push (f : Nat) (x : Name) (A : Expr) (v : Option Expr) :
    Pure.whnf ⟨decls⟩ f (w.push N x A v).L e = Pure.whnf ⟨decls⟩ f w.L e :=
  ((whnf_agree (cx := ⟨decls⟩) hS.closed hw.supp (fun _ hy =>
    (findLocal_cons_ne (l := ⟨fv N, x, A, v⟩) (hw.fresh hy).symm).symm) f e he).1).symm

end oracle

/-! ## The statement for a node -/

variable (decls S) (view : EnvView) (cfg : ErasureConfig)

/-- The walk through the source accepts the node, with the kept constants `as`. -/
def SrcAt (w : Wit) (f : Nat) (chk : Bool) (e : Expr) (as : List At) : Prop :=
  srcOK (sAt decls w.lps w.p) f chk w.L' w.k (ren w.π e) = .ok as

/-- Outside of a block, the walk accepts the output `t` for `e` in each later list of declarations. -/
def AccAt (st : ErasureState) (w : Wit) (f : Nat) (e : Expr) (t : LBTerm) : Prop :=
  w.self = .nil → ∀ lenv, Later st.gdecls lenv →
    walk (wAt decls S lenv w.lps w.p) f w.L' w.slots w.k (ren w.π e) (closeAt 0 w.zs t) = true

/-- **The closed output is the term of the model**, up to the names of binders. -/
def ModAt (w : Wit) (f : Nat) (chk : Bool) (e : Expr) (t : LBTerm) : Prop :=
  an (closeAt 0 w.scope t) = srcM decls w.mem f chk w.zsM w.L' w.k (ren w.π e)

/-- The output is closed up to the variables of the scope and of the members of the block. -/
structure OutOK (w : Wit) (t : LBTerm) : Prop where
  closed : closedn 0 t = true
  fvs : ∀ x, hasFVar x t = true → w.Fr x

/-- The state keeps the invariant and grows. -/
structure StepOK (Sc : Scp) (st st' : ErasureState) (N N' : Nat) : Prop where
  inv : StOK decls S view cfg st'
  ext : Ext Sc st st'
  next : N ≤ N'

/-- What a run gives for the node `e` with the output `t`. -/
structure Res (Sc : Scp) (st st' : ErasureState) (N N' : Nat) (w : Wit) (f : Nat) (chk : Bool) (e : Expr) (t : LBTerm)
    (as : List At) : Prop extends StepOK decls S view cfg Sc st st' N N' where
  out : OutOK w t
  reg : Reg Sc.mem st' as
  acc : AccAt decls S st' w f e t
  mod : ModAt decls w f chk e t

/-- The same for all fuels of the walk. -/
def PRes (Sc : Scp) (st st' : ErasureState) (N N' : Nat) (w : Wit) (chk : Bool) (e : Expr) (t : LBTerm) : Prop :=
  ∀ f as, SrcAt decls w f chk e as → InS decls S as → Res decls S view cfg Sc st st' N N' w f chk e t as

/-- The run is at the position `w`. -/
structure AtPos (Sc : Scp) (w : Wit) (tc : TravCtx) : Prop where
  cfg : tc.config = cfg
  fix : tc.fixvars = if w.self = .nil then none else some (Erasure.AssocMap.ofList w.self)
  locals : tc.locals = w.L
  mem : Sc.mem = w.mem

/-- **What a run of one function of the traversal gives for the node `e`.** `chk` as in `Src.T`. -/
def NodeOK (Sc : Scp) (x : EraseT PureM LBTerm) (chk : Bool) (e : Expr) : Prop :=
  ∀ {w : Wit} {N : Nat} {st st' : ErasureState} {tc : TravCtx} {ps' : PureState} {t : LBTerm},
    w.OK N → FVarsIn w.In e → StOK decls S view cfg st → AtPos cfg Sc w tc →
    x.runPure st tc ⟨decls, view⟩ ⟨N⟩ = .ok ((t, st'), ps') → PRes decls S view cfg Sc st st' N ps'.next w chk e t

/-- **The statement of the induction.** -/
def VisitOK (g : Nat) : Prop :=
  ∀ Sc, Scoped decls view cfg Sc → ∀ e, ConstsIn Sc.all e → NodeOK decls S view cfg Sc (visitExpr (m := PureM) g e) true e

variable {decls S view cfg}

theorem StepOK.trans {Sc : Scp} {st₁ st₂ st₃ : ErasureState} {N₁ N₂ N₃ : Nat}
    (h : StepOK decls S view cfg Sc st₁ st₂ N₁ N₂) (h' : StepOK decls S view cfg Sc st₂ st₃ N₂ N₃) :
    StepOK decls S view cfg Sc st₁ st₃ N₁ N₃ :=
  ⟨h'.inv, h.ext.trans h'.ext, h.next.trans h'.next⟩

theorem StepOK.refl {Sc : Scp} {st : ErasureState} (h : StOK decls S view cfg st) (N : Nat) :
    StepOK decls S view cfg Sc st st N N := ⟨h, .refl _, Nat.le_refl _⟩

theorem AccAt.mono {Sc : Scp} {st st' : ErasureState} {w : Wit} {f : Nat} {e : Expr} {t : LBTerm}
    (h : AccAt decls S st w f e t) (hx : Ext Sc st st') : AccAt decls S st' w f e t :=
  fun h0 lenv hl => h h0 lenv (hx.later.trans hl)

theorem InS.left {as bs : List At} (h : InS decls S (as ++ bs)) : InS decls S as := fun a ha => h a (List.mem_append_left _ ha)
theorem InS.right {as bs : List At} (h : InS decls S (as ++ bs)) : InS decls S bs := fun a ha => h a (List.mem_append_right _ ha)

/-- A step of `Except` in `do` notation. -/
theorem bind_ok {ε α β : Type} {x : Except ε α} {k : α → Except ε β} {b : β} (h : (x >>= k) = .ok b) :
    ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error _ => cases h
  | «ok» a => exact ⟨a, rfl, h⟩

theorem need_ok {b : Bool} {m : String} {u : Unit} (h : Src.need b m = .ok u) : b = true := by
  unfold Src.need at h
  split at h
  · assumption
  · cases h

/-- What an accepted node says: the answer of the oracle, and the step without the question. -/
theorem src_chk {w : Wit} {f : Nat} {e : Expr} {as : List At} (h : SrcAt decls w f true e as) :
    ∃ b, Pure.isErasable ⟨decls⟩ oracleFuel w.L' (ren w.π e) = .ok b ∧ (b = true → as = .nil) ∧
      (b = false → SrcAt decls w f false e as) := by
  cases f with
  | zero => cases h
  | succ f =>
    unfold SrcAt srcOK Src.step at h ⊢
    simp only [Bool.true_and] at h
    obtain ⟨b, hb, h⟩ := bind_ok h
    have hb' : Pure.isErasable ⟨decls⟩ oracleFuel w.L' (ren w.π e) = .ok b := by
      unfold Src.erased at hb
      split at hb <;> cases hb
      assumption
    refine ⟨b, hb', fun e => ?_, fun e => ?_⟩
    · subst e; cases h; rfl
    · subst e; rw [hb]; exact h

/-- **The question of the oracle at the start of a node.** -/
theorem visit_box (hS : Setting decls S view cfg) {Sc : Scp} {K : EraseT PureM LBTerm} {e : Expr}
    (hK : NodeOK decls S view cfg Sc K false e) : NodeOK decls S view cfg Sc (read >>= fun c₁ => read >>= fun c₂ =>
        (liftM (Backend.isErasable (m := PureM) c₁.lctx c₂.locals e) : EraseT PureM Bool) >>=
          fun b => if b = true then Pure.pure LBTerm.box else K) true e := by
  intro w N st st' tc ps' t hw he hst hp hr f as hs hin
  obtain ⟨b, hb, h1, h2⟩ := src_chk hs
  rcases oracle_run hr with ⟨ho, rfl, rfl, rfl⟩ | ⟨ho, hr⟩
  · rw [hp.locals] at ho
    rw [erasable_ren hS hw he, ho] at hb
    cases hb
    rw [h1 rfl]
    cases f with
    | zero => cases hs
    | succ f =>
    refine ⟨.refl hst _, ⟨rfl, fun x h => by cases h⟩, .nil, fun _ lenv _ => ?_, ?_⟩
    · rw [closeAt_box]
      unfold walk walkStep
      simp only [WCtx.isBox]
      rw [show Pure.isErasable ⟨(wAt decls S lenv w.lps w.p).decls⟩ oracleFuel w.L' (ren w.π e) = .ok true by
        rw [erasable_ren hS hw he, ho]]
      rfl
    · unfold ModAt
      rw [closeAt_box, srcM_box (by rw [erasable_ren hS hw he, ho])]; rfl
  · rw [hp.locals] at ho
    rw [erasable_ren hS hw he, ho] at hb
    cases hb
    have R := hK hw he hst hp hr f as (h2 rfl) hin
    refine ⟨R.toStepOK, R.out, R.reg, R.acc, ?_⟩
    unfold ModAt
    rw [srcM_chk (by rw [erasable_ren hS hw he, ho])]
    exact R.mod

/-- The walk below a binder, with the output closed over its variable. -/
theorem AccAt.body {st : ErasureState} {w : Wit} {N : Nat} (hw : w.OK N) {x : Name} {A b : Expr} {v : Option Expr}
    {f : Nat} {t : LBTerm} (hb : FVarsIn w.In b)
    (h : AccAt decls S st (w.push N x A v) f (b.instantiate1' (.fvar (fv N))) t) (h0 : w.self = .nil)
    {lenv : GlobalDeclarations} (hl : Later st.gdecls lenv) :
    walk (wAt decls S lenv w.lps w.p) f (⟨fv w.k, x, ren w.π A, v.map (ren w.π)⟩ :: w.L') (some (fv w.k, ⟨.no, none⟩) :: w.slots)
      (w.k + 1) ((ren w.π b).instantiate1' (.fvar (fv w.k))) (closeAt 1 w.zs (_root_.abstract (fv N) t)) = true := by
  have := h h0 lenv hl
  rw [Wit.slots_push hw, Wit.ren_open hw hb] at this
  exact this

/-- The model below a binder. -/
theorem ModAt.body {w : Wit} {N : Nat} (hw : w.OK N) {x : Name} {A b : Expr} {v : Option Expr} {f : Nat} {chk : Bool} {t : LBTerm}
    (hb : FVarsIn w.In b) (h : ModAt decls (w.push N x A v) f chk (b.instantiate1' (.fvar (fv N))) t) :
    an (closeAt 1 w.scope (_root_.abstract (fv N) t)) = srcM decls w.mem f chk (some (fv w.k) :: w.zsM)
      (⟨fv w.k, x, ren w.π A, v.map (ren w.π)⟩ :: w.L') (w.k + 1) ((ren w.π b).instantiate1' (.fvar (fv w.k))) := by
  unfold ModAt at h
  rw [Wit.zsM_push hw, Wit.ren_open hw hb] at h
  exact h

theorem OutOK.abs {w : Wit} {N : Nat} {x : Name} {A : Expr} {v : Option Expr} {t : LBTerm} (h : OutOK (w.push N x A v) t) :
    closedn 1 (_root_.abstract (fv N) t) = true ∧ ∀ y, hasFVar y (_root_.abstract (fv N) t) = true → w.Fr y := by
  refine ⟨closedn_toBvar _ t 0 h.closed, fun y hy => ?_⟩
  obtain ⟨h1, h2⟩ := hasFVar_toBvar _ y t 0 hy
  exact (Wit.push_Fr (h.fvs y h1)).resolve_left h2

end NaturalModel.E4.Gen
