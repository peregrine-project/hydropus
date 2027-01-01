import Middle.Inline.Accept.Chain
import LcnfProof.PassBN.WTyped

/-!
# The code of pass B is in scope

**`scDs_passBOut`**: every function that pass B emits passes the scope check `scD false`. `WTyped.lean` shows that a variable that is read is bound *somewhere* in the body,
without an order. Here is the order: `CtxL n0 n1 A c L` says that the context `c`, compiled while the counter of variables goes from `n0` to `n1`, is in scope where the
variables of `A` are, if its continuation is in scope where also those of `L` are. All variables and labels in scope have a number below the counter (`Bd`), so a new one
hides none. The proof follows `WTyped.lean` case by case.
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E
open LcnfProof.LBEnv LcnfProof.PassB.N
open LcnfProof.PassB hiding pbVar pbVar_inj runM runM_freshVars runM_fixPrelude progOfDecls runM_bind_ok runM_pure_ok compileTerm compileAlts compileFix compileProgramM
open LcnfProof (PassB.letV PassB.bindV PassB.freshVar)
open LcnfProof
open LcnfProof.PassB.N.WfB
open LcnfProof.PassB.N.WfB.Typed (EnvAT EnvBT ParA envAT_lift mem_objs objs envAT_nil)
open PureVeir.Compiler (RTy rtyOf)
open PureVeir.Proof (ctorTag?)
open PureVeir.Proof.RcMain (tParams TEnv)
open PureVeir.Proof.RcMain.Gate (JAr bodyD allObj argTy)
open PureVeir.Proof (RcMain.tagsB RcBig.tagNB)

namespace Middle.Inline.Accept

/-- A list of one element (the brackets clash with a notation of another library). -/
local notation "o1(" a ")" => List.cons a List.nil

/-! ## Scopes -/

/-- The typed variables of `A` are in scope. -/
def Has (A : FVarId × RTy → Prop) (T : TEnv) : Prop := ∀ y, A y → T.find y.1 = some y.2

/-- The variables and labels in scope have a number below `n`. -/
structure Bd (n : Nat) (T : TEnv) (J : JAr) : Prop where
  ty : ∀ x t, T.find x = some t → ∃ m, m < n ∧ x = pbVar m
  lb : ∀ j a, J j = some a → ∃ m, m < n ∧ j = pbVar m

/-- More is in scope. -/
abbrev Ex (T T' : TEnv) (J J' : JAr) : Prop := Wk (fun _ => False) T T' J J'

theorem Ex.refl (T : TEnv) (J : JAr) : Ex T T J J := ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩

theorem Ex.trans {T T' T'' : TEnv} {J J' J'' : JAr} (h : Ex T T' J J') (h' : Ex T' T'' J' J'') : Ex T T'' J J'' :=
  ⟨fun x t n hx => h'.ty x t n (h.ty x t n hx), fun j a n hj => h'.lb j a n (h.lb j a n hj)⟩

theorem Has.ex {A : FVarId × RTy → Prop} {T T' : TEnv} {J J' : JAr} (h : Has A T) (h' : Ex T T' J J') : Has A T' := fun y hy => h'.ty _ _ id (h y hy)

theorem Bd.mono {n n' : Nat} {T : TEnv} {J : JAr} (h : Bd n T J) (hn : n ≤ n') : Bd n' T J :=
  ⟨fun x t hx => let ⟨m, h1, h2⟩ := h.ty x t hx; ⟨m, Nat.lt_of_lt_of_le h1 hn, h2⟩, fun j a hj => let ⟨m, h1, h2⟩ := h.lb j a hj; ⟨m, Nat.lt_of_lt_of_le h1 hn, h2⟩⟩

/-- A new variable is not in scope. -/
theorem Bd.new {n m : Nat} {T : TEnv} {J : JAr} (h : Bd n T J) (hm : n ≤ m) : T.find (pbVar m) = none ∧ J (pbVar m) = none := by
  constructor
  · cases e : T.find (pbVar m) with
    | none => rfl
    | some t =>
      obtain ⟨k, h1, h2⟩ := h.ty _ _ e
      rw [pbVar_inj] at h2; omega
  · cases e : J (pbVar m) with
    | none => rfl
    | some t =>
      obtain ⟨k, h1, h2⟩ := h.lb _ _ e
      rw [pbVar_inj] at h2; omega

/-- The scope after the binding of a new variable. -/
theorem Bd.bind {n m : Nat} {T : TEnv} {J : JAr} (h : Bd n T J) (hm : n ≤ m) (t : RTy) :
    Ex T (List.cons (pbVar m, t) T) J (off1 J (pbVar m)) ∧ Bd (m + 1) (List.cons (pbVar m, t) T) (off1 J (pbVar m)) := by
  obtain ⟨h1, h2⟩ := h.new hm
  refine ⟨⟨fun x u _ hx => ?_, fun j a _ hj => ?_⟩, ⟨fun x u hx => ?_, fun j a hj => ?_⟩⟩
  · rw [find_cons, ite_eq_right]
    · exact hx
    · rintro rfl; rw [h1] at hx; cases hx
  · unfold off1 JAr.off
    rw [ite_eq_right]
    · exact hj
    · intro hc
      have e : j = pbVar m := by simpa using hc
      rw [e, h2] at hj; cases hj
  · rw [find_cons] at hx
    split at hx
    · rename_i e; exact ⟨m, Nat.lt_succ_self _, e.symm⟩
    · obtain ⟨k, h3, h4⟩ := h.ty x u hx; exact ⟨k, by omega, h4⟩
  · unfold off1 JAr.off at hj
    split at hj
    · cases hj
    · obtain ⟨k, h3, h4⟩ := h.lb j a hj; exact ⟨k, by omega, h4⟩

/-- The scope after the binding of a new label. -/
theorem Bd.label {n m : Nat} {T : TEnv} {J : JAr} (h : Bd n T J) (hm : n ≤ m) (a : Nat) :
    Ex T (T.filter fun q => q.1 != pbVar m) J (J.on (pbVar m) a) ∧ Bd (m + 1) (T.filter fun q => q.1 != pbVar m) (J.on (pbVar m) a) := by
  obtain ⟨h1, h2⟩ := h.new hm
  refine ⟨⟨fun x u _ hx => ?_, fun j a _ hj => ?_⟩, ⟨fun x u hx => ?_, fun j a hj => ?_⟩⟩
  · rw [find_filter, ite_eq_right]
    · exact hx
    · rintro rfl; rw [h1] at hx; cases hx
  · unfold JAr.on
    rw [ite_eq_right]
    · exact hj
    · intro hc
      have e : j = pbVar m := by simpa using hc
      rw [e, h2] at hj; cases hj
  · rw [find_filter] at hx
    split at hx
    · cases hx
    · obtain ⟨k, h3, h4⟩ := h.ty x u hx; exact ⟨k, by omega, h4⟩
  · unfold JAr.on at hj
    split at hj
    · rename_i e; exact ⟨m, Nat.lt_succ_self _, by simpa using e⟩
    · obtain ⟨k, h3, h4⟩ := h.lb j a hj; exact ⟨k, by omega, h4⟩

/-! ## Contexts -/

/-- The context `c` is in scope where `A` is, if its continuation is in scope where also `L` is. -/
def CtxL (n0 n1 : Nat) (A : FVarId × RTy → Prop) (c : Ctx) (L : List (FVarId × RTy)) : Prop :=
  ∀ T J, Has A T → Bd n0 T J → ∀ k, (∀ T' J', Ex T T' J J' → Has (· ∈ L) T' → Bd n1 T' J' → scC false T' J' k = true) → scC false T J (c k) = true

variable {n0 n1 n2 : Nat} {A A' : FVarId × RTy → Prop} {c c' : Ctx} {L L' : List (FVarId × RTy)}

theorem CtxL.id_of (h : ∀ y ∈ L, A y) (hn : n0 ≤ n1) : CtxL n0 n1 A _root_.id L :=
  fun T J hA hb k hk => hk T J (Ex.refl T J) (fun y hy => hA y (h y hy)) (hb.mono hn)

theorem CtxL.mono (h : CtxL n0 n1 A c L) (hA : ∀ y, A y → A' y) : CtxL n0 n1 A' c L :=
  fun T J hA' hb => h T J (fun y hy => hA' y (hA y hy)) hb

theorem CtxL.wid {m0 m1 : Nat} (h : CtxL n0 n1 A c L) (h0 : m0 ≤ n0) (h1 : n1 ≤ m1) : CtxL m0 m1 A c L :=
  fun T J hA hb k hk => h T J hA (hb.mono h0) k fun T' J' he hL hb' => hk T' J' he hL (hb'.mono h1)

theorem CtxL.comp (h : CtxL n0 n1 A c L) (h' : CtxL n1 n2 (fun y => A y ∨ y ∈ L) c' L') : CtxL n0 n2 A (c ∘ c') L' := by
  intro T J hA hb k hk
  refine h T J hA hb (c' k) fun T' J' he hL hb' => ?_
  exact h' T' J' (fun y hy => hy.elim (hA.ex he y) (hL y)) hb' k fun T'' J'' he' hL' hb'' => hk T'' J'' (he.trans he') hL' hb''

theorem CtxL.hand (h : CtxL n0 n1 A c L) (hL : ∀ y ∈ L', y ∈ L ∨ A y) : CtxL n0 n1 A c L' :=
  fun T J hA hb k hk => h T J hA hb k fun T' J' he hL' hb' => hk T' J' he (fun y hy => (hL y hy).elim (hL' y) (hA.ex he y)) hb'

/-- Sequencing: `c` hands `L` over, `c'` hands `L'` over, and the continuation gets both. -/
theorem CtxL.comp_append (h : CtxL n0 n1 A c L) (h' : CtxL n1 n2 A c' L') : CtxL n0 n2 A (c ∘ c') (L ++ L') := by
  intro T J hA hb k hk
  refine h T J hA hb (c' k) fun T' J' he hL hb' => ?_
  refine h' T' J' (hA.ex he) hb' k fun T'' J'' he' hL' hb'' => hk T'' J'' (he.trans he') (fun y hy => ?_) hb''
  exact (List.mem_append.mp hy).elim (hL.ex he' y) (hL' y)

theorem CtxL.unreach (hn : n0 ≤ n1) : CtxL n0 n1 A (fun _ => Code.unreach tobjTy) L := by
  intro T J _ _ k _
  simp [scC]

/-- The variable that was bound last. -/
theorem Has.top (x : FVarId) (t : RTy) (T : TEnv) : Has (· ∈ o1((x, t))) (List.cons (x, t) T) := by
  intro y hy
  have h : y = (x, t) := List.mem_singleton.1 hy
  subst h
  rw [find_cons, ite_eq_left rfl]

/-- A `let` of a new variable, whose value is in scope where `A` is. -/
theorem CtxL.letV {v : LetValue .impure} (hv : ∀ T, Has A T → scV false T .obj v = true) :
    CtxL n0 (n0 + 1) A (PassB.letV (pbVar n0) v) o1((pbVar n0, .obj)) := by
  intro T J hA hb k hk
  have ho : rtyOf tobjTy = .ok .obj := rfl
  obtain ⟨h1, h2⟩ := hb.bind (Nat.le_refl n0) .obj
  show scC false T J (.let { fvarId := pbVar n0, binderName := `x, type := tobjTy, value := v } k) = true
  rw [scC]
  simp only [ho, Bool.and_eq_true]
  exact ⟨hv T hA, hk _ _ h1 (Has.top _ _ _) h2⟩

theorem CtxL.letU8 {v : LetValue .impure} (hv : ∀ T, Has A T → scV false T (.u 8) v = true) :
    CtxL n0 (n0 + 1) A (N.letU8 (pbVar n0) v) o1((pbVar n0, .u 8)) := by
  intro T J hA hb k hk
  have ho : rtyOf (.const ``UInt8 List.nil) = .ok (.u 8) := rfl
  obtain ⟨h1, h2⟩ := hb.bind (Nat.le_refl n0) (.u 8)
  show scC false T J (.let { fvarId := pbVar n0, binderName := `x, type := .const ``UInt8 List.nil, value := v } k) = true
  rw [scC]
  simp only [ho, Bool.and_eq_true]
  exact ⟨hv T hA, hk _ _ h1 (Has.top _ _ _) h2⟩

theorem scA_of_code {z : Bool} {T : TEnv} {J : JAr} {a : Alt .impure} (h : scC z T J a.getCode = true) : scA z T J a = true := by
  cases a with
  | ctorAlt => exact h
  | default => exact h
  | alt _ _ _ hh => cases hh

theorem scAl_of_code {z : Bool} {T : TEnv} {J : JAr} : ∀ {l : List (Alt .impure)}, (∀ a ∈ l, scC z T J a.getCode = true) → scAl z T J l = true
  | .nil, _ => by rw [scAl]
  | .cons a l, h => by
    rw [scAl, scA_of_code (h a List.mem_cons_self), scAl_of_code fun b hb => h b (List.mem_cons_of_mem _ hb)]; rfl

/-- A join point of one parameter around a `match` whose alternatives jump to it. -/
theorem CtxL.caseJp {j r nb : Nat} {x : FVarId} {τ : RTy} {tn : Name} {alts : List (Alt .impure)} (hj : n0 ≤ j) (hr : n0 ≤ r) (hj1 : j < nb) (hr1 : r < n1)
    (hx : A (x, τ)) (hs : scX tn alts (some τ) = true) (ht : (alts.map ctorTag?).Nodup)
    (halts : ∀ T J, Has A T → Bd nb T J → J (pbVar j) = some 1 → ∀ a ∈ alts, scC false T J a.getCode = true) :
    CtxL n0 n1 A (fun k => .jp (.mk (pbVar j) `jp #[mkParam (pbVar r)] tobjTy k) (.cases ⟨tn, tobjTy, x, alts.toArray⟩)) o1((pbVar r, .obj)) := by
  intro T J hA hb k hk
  obtain ⟨h1, h2⟩ := hb.bind hr .obj
  obtain ⟨h3, h4⟩ := hb.label hj 1
  have hA' := hA.ex h3
  rw [scC, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · have e1 : tParams T ((#[mkParam (pbVar r)] : Array (Param .impure)).toList.map (·.fvarId)) = List.cons (pbVar r, .obj) T := rfl
    rw [e1]
    exact hk _ _ h1 (Has.top _ _ _) (h2.mono hr1)
  · show scC false (T.filter fun q => q.1 != pbVar j) (J.on (pbVar j) 1) (.cases (.mk tn tobjTy x ⟨alts⟩)) = true
    rw [scC, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨?_, decide_eq_true ht⟩, ?_⟩
    · rw [hA' _ hx]; exact hs
    · rw [scAs]
      exact scAl_of_code (halts _ _ hA' (h4.mono hj1) (by unfold JAr.on; simp))

/-! ## Operands -/

theorem allObj_args {T : TEnv} {xs : List FVarId} (h : ∀ x ∈ xs, T.find x = some .obj) : allObj T (args xs) = true := by
  refine List.all_eq_true.2 fun a ha => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (show a ∈ List.map _ _ from ha)
  exact decide_eq_true (h x hx)

theorem args_size (xs : List FVarId) : (args xs).size = xs.length := by simp [args]

theorem sv_pap {T : TEnv} {f : Name} {xs : List FVarId} {hh} (h : ∀ x ∈ xs, T.find x = some .obj) : scV false T .obj (.pap f (args xs) hh) = true := by
  simp [scV, allObj_args h]

theorem sv_fap {T : TEnv} {f : Name} {xs : List FVarId} {hh} (h : ∀ x ∈ xs, T.find x = some .obj) : scV false T .obj (.fap f (args xs) hh) = true := by
  simp [scV, allObj_args h]

theorem sv_ctor {T : TEnv} {ind : InductiveId} {i ar : Nat} {xs : List FVarId} {hh} (h : ∀ x ∈ xs, T.find x = some .obj) (hl : xs.length = ar) :
    scV false T .obj (.ctor (ctorInfo ind i ar) (args xs) hh) = true := by
  simp [scV, allObj_args h, args_size, ctorInfo, hl]

theorem sv_app {T : TEnv} {f x : FVarId} (hf : T.find f = some .obj) (hx : T.find x = some .obj) : scV false T .obj (.fvar f (args [x])) = true := by
  simp [scV, hf, allObj_args (T := T) (xs := [x]) (by simpa using hx), args_size]

theorem sv_proj {T : TEnv} {i : Nat} {x : FVarId} {hh} (hx : T.find x = some .obj) : scV false T .obj (.oproj i x hh) = true := by simp [scV, hx]

/-! ## The invariant of an action -/

/-- The declarations of the state are in scope. -/
def StL (st : St) : Prop := ∀ d ∈ st.decls.toList, scD false d = true

/-- A successful run of `x` from the counter `n0` keeps `StL`, does not decrease the counter, and its result satisfies `Q` at the counter after it. -/
structure InvL {α : Type} (lenv : GlobalDeclarations) (n0 : Nat) (Q : Nat → α → Prop) (x : M α) : Prop where
  run : ∀ st a st', st.nextVar = n0 → runM x lenv st = .ok (a, st') → StL st → n0 ≤ st'.nextVar ∧ StL st' ∧ Q st'.nextVar a

variable {lenv : GlobalDeclarations}

theorem InvL.bind {α β : Type} {Q : Nat → α → Prop} {R : Nat → β → Prop} {x : M α} {f : α → M β}
    (hx : InvL lenv n0 Q x) (hf : ∀ n1 a, n0 ≤ n1 → Q n1 a → InvL lenv n1 R (f a)) : InvL lenv n0 R (x >>= f) := by
  refine ⟨fun st b st'' e h hs => ?_⟩
  obtain ⟨a, st', h1, h2⟩ := runM_bind_ok.mp h
  obtain ⟨hn, hs', ha⟩ := hx.run _ _ _ e h1 hs
  obtain ⟨hn', hs'', hb⟩ := (hf _ a hn ha).run _ _ _ rfl h2 hs'
  exact ⟨Nat.le_trans hn hn', hs'', hb⟩

theorem InvL.pure {α : Type} {Q : Nat → α → Prop} {a : α} (h : Q n0 a) : InvL lenv n0 Q (Pure.pure a : M α) := by
  refine ⟨fun st b st' e hr hs => ?_⟩
  obtain ⟨rfl, rfl⟩ := runM_pure_ok.mp hr
  exact ⟨Nat.le_of_eq e.symm, hs, by rw [e]; exact h⟩

theorem InvL.mono {α : Type} {Q Q' : Nat → α → Prop} {x : M α} (hx : InvL lenv n0 Q x) (h : ∀ n1 a, n0 ≤ n1 → Q n1 a → Q' n1 a) : InvL lenv n0 Q' x :=
  ⟨fun st a st' e hr hs => let r := hx.run st a st' e hr hs; ⟨r.1, r.2.1, h _ a r.1 r.2.2⟩⟩

theorem InvL.throw {α : Type} {Q : Nat → α → Prop} (e : PassBError) : InvL lenv n0 Q (MonadExcept.throw e : M α) := ⟨fun _ _ _ _ h => by cases h⟩
theorem InvL.throw' {α : Type} {Q : Nat → α → Prop} (e : PassBError) : InvL lenv n0 Q (MonadExceptOf.throw e : M α) := ⟨fun _ _ _ _ h => by cases h⟩

theorem InvL.read : InvL lenv n0 (fun n1 a => n1 = n0 ∧ a = lenv) (MonadReader.read : M GlobalDeclarations) :=
  ⟨fun _ _ _ e h hs => by cases h; exact ⟨Nat.le_of_eq e.symm, hs, e, rfl⟩⟩

theorem InvL.freshVar : InvL lenv n0 (fun n1 x => n1 = n0 + 1 ∧ x = pbVar n0) PassB.freshVar :=
  ⟨fun st _ _ e h hs => by cases h; subst e; exact ⟨Nat.le_succ _, hs, rfl, rfl⟩⟩

theorem InvL.freshFun (hint : Name) : InvL lenv n0 (fun n1 _ => n1 = n0) (PassB.freshFun hint) :=
  ⟨fun _ _ _ e h hs => by cases h; exact ⟨Nat.le_of_eq e.symm, hs, e⟩⟩

theorem InvL.recordOrigin (f : Name) (o : Origin) : InvL lenv n0 (fun n1 _ => n1 = n0) (PassB.recordOrigin f o) :=
  ⟨fun _ _ _ e h hs => by cases h; exact ⟨Nat.le_of_eq e.symm, hs, e⟩⟩

theorem InvL.emitDecl {d : Decl .impure} (hd : scD false d = true) : InvL lenv n0 (fun n1 _ => n1 = n0) (PassB.emitDecl d) := by
  refine ⟨fun st _ st' e h hs => ?_⟩
  cases h
  refine ⟨Nat.le_of_eq e.symm, fun d' hd' => ?_, e⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd'
  rcases hd' with h' | rfl
  · exact hs d' h'
  · exact hd

/-- `bindV` binds a new variable. -/
theorem InvL.bindV (v : LetValue .impure) : InvL lenv n0 (fun n1 p => ∀ A : FVarId × RTy → Prop, (∀ T, Has A T → scV false T .obj v = true) →
    CtxL n0 n1 A p.1 o1((p.2, .obj))) (PassB.bindV v) :=
  InvL.bind InvL.freshVar fun _ _ _ ⟨e1, e2⟩ => InvL.pure fun _ hA => by subst e1 e2; exact CtxL.letV hA

theorem InvL.mapM_same {α β : Type} {f : α → M β} (hf : ∀ n a, InvL lenv n (fun n1 _ => n1 = n) (f a)) :
    ∀ (l : List α) (n : Nat), InvL lenv n (fun n1 bs => n1 = n ∧ bs.length = l.length) (l.mapM f)
  | [], n => by simpa using (InvL.pure ⟨rfl, rfl⟩ : InvL lenv n (fun n1 (bs : List β) => n1 = n ∧ bs.length = 0) (Pure.pure []))
  | a :: l, n => by
    simp only [List.mapM_cons]
    refine InvL.bind (hf n a) fun n1 b _ e => ?_
    exact InvL.bind (InvL.mapM_same hf l n1) fun n2 bs _ ⟨e', hl⟩ => InvL.pure ⟨e'.trans e, by simp [hl]⟩

/-- New variables, in order. -/
def Fv (n : Nat) (ys : List FVarId) : Prop := ys = (List.range ys.length).map fun i => pbVar (n + i)

theorem Fv.mem {n : Nat} {ys : List FVarId} (h : Fv n ys) {y : FVarId} (hy : y ∈ ys) : ∃ m, m < n + ys.length ∧ n ≤ m ∧ y = pbVar m := by
  rw [h] at hy
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
  have := List.mem_range.1 hi
  exact ⟨n + i, by omega, by omega, rfl⟩

theorem Fv.cons {n : Nat} {y : FVarId} {ys : List FVarId} (h : Fv n (y :: ys)) : y = pbVar n ∧ Fv (n + 1) ys := by
  unfold Fv at h ⊢
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map] at h
  obtain ⟨h1, h2⟩ := List.cons.inj h
  refine ⟨h1, h2.trans (List.map_congr_left fun i _ => ?_)⟩
  show pbVar (n + (i + 1)) = pbVar (n + 1 + i)
  rw [Nat.add_assoc, Nat.add_comm 1 i]

theorem InvL.freshVars {α : Type} (l : List α) : InvL lenv n0 (fun n1 ys => n1 = n0 + l.length ∧ ys.length = l.length ∧ Fv n0 ys) (l.mapM fun _ => PassB.freshVar) := by
  refine ⟨fun st ys st' e h hs => ?_⟩
  obtain ⟨h1, rfl⟩ := runM_freshVars l h
  subst e
  have hl : ys.length = l.length := by rw [h1]; simp
  exact ⟨Nat.le_add_right _ _, hs, rfl, hl, by unfold Fv; rw [hl]; exact h1⟩

theorem InvL.forIn {α β : Type} {I : Nat → β → Prop} {f : α → β → M (ForInStep β)}
    (hf : ∀ n a b, I n b → InvL lenv n (fun n1 r => I n1 r.value) (f a b)) : ∀ (l : List α) (n : Nat) (b : β), I n b → InvL lenv n I (ForIn.forIn l b f)
  | [], n, b, hb => by simpa using (InvL.pure hb : InvL lenv n I (Pure.pure b))
  | a :: l, n, b, hb => by
    simp only [List.forIn_cons]
    refine InvL.bind (hf n a b hb) fun n1 r _ hr => ?_
    cases r with
    | done b' => exact InvL.pure hr
    | yield b' => exact InvL.forIn hf l n1 b' hr

/-! ## The helpers of `compileTerm` -/

/-- The result of a compiled term. -/
abbrev QL (n0 : Nat) (A : FVarId × RTy → Prop) : Nat → Ctx × Atom → Prop := fun n1 p => CtxL n0 n1 A p.1 (objs (atomVars p.2))

/-- Variables handed over are in scope at `obj`. -/
theorem Has.objs {xs : List FVarId} {T : TEnv} (h : Has (· ∈ objs xs) T) : ∀ x ∈ xs, T.find x = some .obj := fun x hx => h (x, .obj) (mem_objs.mpr ⟨hx, rfl⟩)

theorem InvL.materialize (a : Atom) : InvL lenv n0 (fun n1 p => ∀ A : FVarId × RTy → Prop, (∀ y ∈ atomVars a, A (y, .obj)) →
    CtxL n0 n1 A p.1 o1((p.2, .obj))) (PassB.materialize a) := by
  unfold PassB.materialize
  split
  · refine InvL.pure fun A hA => CtxL.id_of (fun y hy => ?_) (Nat.le_refl _)
    rw [List.mem_singleton] at hy
    subst hy
    exact hA _ (by simp [atomVars])
  · rename_i ind i ar xs
    split
    · exact InvL.mono (InvL.bindV _) fun n1 p _ h A _ => h A fun T _ => sv_ctor (xs := []) (by simp) rfl
    · refine InvL.bind InvL.read fun n1 l _ ⟨e, _⟩ => ?_
      subst e
      exact InvL.mono (InvL.bindV _) fun n1 p _ h A hA => h A fun T hT => sv_pap fun x hx => hT _ (hA x (by simpa [atomVars] using hx))

theorem InvL.mat {m : Nat} (c : Ctx) (a : Atom) : InvL lenv n0 (fun n1 q => ∀ A : FVarId × RTy → Prop, CtxL m n0 A c (objs (atomVars a)) →
    CtxL m n1 A q.1 o1((q.2, .obj))) (PassB.mat (c, a)) := by
  unfold PassB.mat
  refine InvL.bind (InvL.materialize a) fun n1 p _ hp => ?_
  obtain ⟨c', x⟩ := p
  exact InvL.pure fun A hc => (CtxL.comp hc (hp _ fun y hy => .inr (mem_objs.mpr ⟨hy, rfl⟩)) : CtxL m n1 A (c ∘ c') o1((x, .obj)))

theorem InvL.boxV : InvL lenv n0 (fun n1 p => ∀ A : FVarId × RTy → Prop, CtxL n0 n1 A p.1 o1((p.2, .obj))) PassB.boxV :=
  InvL.mono (InvL.bindV _) fun _ p _ h A => h A fun T _ => sv_pap (xs := []) (by simp)

theorem InvL.boxes : ∀ (n n0 : Nat), InvL lenv n0 (fun n1 p => p.2.length = n ∧ ∀ A : FVarId × RTy → Prop, CtxL n0 n1 A p.1 (objs p.2)) (PassB.boxes n)
  | 0, _ => InvL.pure ⟨rfl, fun A => CtxL.id_of (by simp) (Nat.le_refl _)⟩
  | n + 1, n0 => by
    unfold PassB.boxes
    refine InvL.bind InvL.boxV fun n1 p _ hp => ?_
    obtain ⟨c, x⟩ := p
    refine InvL.bind (InvL.boxes n n1) fun n2 q _ ⟨hl, hq⟩ => ?_
    obtain ⟨cs, xs⟩ := q
    exact InvL.pure ⟨by simp [hl], fun A => (CtxL.comp_append (hp A) (hq A) : CtxL n0 n2 A (c ∘ cs) (o1((x, .obj)) ++ objs xs))⟩

/-- An alternative of the conversion of a scalar. -/
theorem sc_altB {T : TEnv} {J : JAr} {n m : Nat} {j : FVarId} (hb : Bd n T J) (hm : n ≤ m) (hj : J j = some 1) (i : Nat) :
    scC false T J (PassB.letV (pbVar m) (.ctor (ctorInfo boolInd i 0) #[]) (.jmp j #[.fvar (pbVar m)])) = true := by
  refine CtxL.letV (n0 := m) (A := fun _ => False) (fun T _ => sv_ctor (xs := []) (by simp) rfl) T J (fun _ h => h.elim) (hb.mono hm) _ fun T' J' he hL _ => ?_
  rw [scC, Bool.and_eq_true]
  exact ⟨decide_eq_true (he.lb _ _ id hj), allObj_args (xs := [pbVar m]) (by simpa using hL _ List.mem_cons_self)⟩

theorem InvL.boolConv (s : FVarId) : InvL lenv n0 (fun n1 p => ∀ A : FVarId × RTy → Prop, A (s, .u 8) → CtxL n0 n1 A p.1 o1((p.2, .obj))) (N.boolConv s) := by
  unfold N.boolConv
  dsimp only
  refine InvL.bind InvL.freshVar fun n1 j _ ⟨e1, hj⟩ => InvL.bind InvL.freshVar fun n2 r _ ⟨e2, hr⟩ =>
    InvL.bind InvL.freshVar fun n3 y0 _ ⟨e3, h0⟩ => InvL.bind InvL.freshVar fun n4 y1 _ ⟨e4, h1⟩ => InvL.pure ?_
  subst e1 e2 e3 e4 hj hr h0 h1
  intro A hs
  refine CtxL.caseJp (nb := n0 + 2) (alts := [_, _]) (by omega) (by omega) (by omega) (by omega) hs ?_ ?_ fun T J _ hb hj a ha => ?_
  · simp [scX, RcMain.tagsB, RcBig.tagNB, ctorTag?, ctorInfo]
  · simp [ctorTag?, ctorInfo]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact sc_altB hb (by omega) hj _
    · exact sc_altB hb (by omega) hj _

theorem InvL.natCall (op : NatOp) (hop : op ∈ natOps) (xs : List FVarId) : InvL lenv n0 (fun n1 p => ∀ A : FVarId × RTy → Prop, (∀ x ∈ xs, A (x, .obj)) →
    CtxL n0 n1 A p.1 o1((p.2, .obj))) (N.natCall op xs) := by
  have hu : ∀ (A : FVarId × RTy → Prop), (op.k.isBool || op.k.isDec) = true → (∀ x ∈ xs, A (x, .obj)) → ∀ T, Has A T →
      scV false T (.u 8) (.fap op.name (args xs)) = true := by
    intro A hk hA T hT
    have hw : boolW op.name = true := List.any_eq_true.2 ⟨op, hop, by simp [hk]⟩
    simp only [scV, hw, allObj_args fun x hx => hT _ (hA x hx)]
    simp
  unfold N.natCall
  split
  · rename_i hk
    refine InvL.bind InvL.freshVar fun n1 s _ ⟨e1, hs⟩ => InvL.bind (InvL.boolConv s) fun n2 p _ hp => ?_
    subst e1 hs
    obtain ⟨c2, r⟩ := p
    refine InvL.pure fun A hA => ?_
    exact (CtxL.comp (CtxL.letU8 (hu A (by simp [hk]) hA)) (hp _ (.inr List.mem_cons_self)) : CtxL n0 n2 A (_ ∘ c2) o1((r, .obj)))
  · split
    · rename_i hk
      refine InvL.bind InvL.freshVar fun n1 s _ ⟨e1, hs⟩ => InvL.bind (InvL.boolConv s) fun n2 p _ hp => ?_
      subst e1 hs
      obtain ⟨c2, r⟩ := p
      refine InvL.bind InvL.boxV fun n3 q _ hq => ?_
      obtain ⟨c3, bx⟩ := q
      refine InvL.bind (InvL.bindV _) fun n4 u _ hu4 => ?_
      obtain ⟨c4, y⟩ := u
      refine InvL.pure fun A hA => ?_
      refine (CtxL.comp (CtxL.letU8 (hu A (by simp [hk]) hA)) (CtxL.comp (hp _ (.inr List.mem_cons_self)) (CtxL.comp (hq _) (hu4 _ fun T hT => ?_))) :
        CtxL n0 n4 A (_ ∘ c2 ∘ c3 ∘ c4) o1((y, .obj)))
      refine sv_ctor (xs := [bx, r, bx]) (fun x hx => ?_) rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hT (_, .obj) (.inr List.mem_cons_self)
      · exact hT (_, .obj) (.inl (.inr List.mem_cons_self))
      · exact hT (_, .obj) (.inr List.mem_cons_self)
    · exact InvL.mono (InvL.bindV _) fun n1 p _ h A hA => h A fun T hT => sv_fap fun x hx => hT _ (hA x hx)

theorem InvL.appGenK {A : FVarId × RTy → Prop} {cf ca : M (Ctx × Atom)} (hf : ∀ n, InvL lenv n (QL n A) cf) (ha : ∀ n, InvL lenv n (QL n A) ca) (n0 : Nat) :
    InvL lenv n0 (QL n0 A) (N.appGenK cf ca) := by
  unfold N.appGenK
  refine InvL.bind (hf n0) fun n1 p _ hp => ?_
  obtain ⟨c1, a1⟩ := p
  refine InvL.bind (ha n1) fun n2 q _ hq => InvL.bind (InvL.mat (m := n1) _ _) fun n3 r _ hr => ?_
  obtain ⟨c2, xa⟩ := r
  have h2 := hr A hq
  dsimp only
  split
  · rename_i ind i arity xs
    have h1 : CtxL n0 n1 A c1 (objs xs) := hp
    have h12 := CtxL.comp_append h1 h2
    split
    · rename_i hl
      refine InvL.bind (InvL.bindV _) fun n4 u _ hu => InvL.pure ?_
      obtain ⟨cc, y⟩ := u
      refine (CtxL.comp h12 (hu _ fun T hT => sv_ctor (fun x hx => ?_) (by simpa using hl)) : CtxL n0 n4 A ((c1 ∘ c2) ∘ cc) o1((y, .obj)))
      rcases List.mem_append.mp hx with hx | hx
      · exact hT (x, .obj) (.inr (List.mem_append_left _ (mem_objs.mpr ⟨hx, rfl⟩)))
      · rw [List.mem_singleton] at hx; subst hx
        exact hT (_, .obj) (.inr (List.mem_append_right _ List.mem_cons_self))
    · split
      · refine InvL.pure ?_
        refine (CtxL.hand h12 fun z hz => .inl ?_ : CtxL n0 n3 A (c1 ∘ c2) (objs (xs ++ [xa])))
        simpa [objs] using hz
      · exact InvL.throw _
  · rename_i xf
    have h1 : CtxL n0 n1 A c1 o1((xf, .obj)) := hp
    have h12 := CtxL.comp_append h1 h2
    refine InvL.bind (InvL.bindV _) fun n4 u _ hu => InvL.pure ?_
    obtain ⟨cr, r⟩ := u
    exact (CtxL.comp h12 (hu _ fun T hT => sv_app (hT (xf, .obj) (.inr (by simp))) (hT (xa, .obj) (.inr (by simp)))) :
      CtxL n0 n4 A ((c1 ∘ c2) ∘ cr) o1((r, .obj)))

/-- One more argument of a spine. -/
theorem InvL.argSnoc {A : FVarId × RTy → Prop} {cs : M (Ctx × List FVarId)} {ca : M (Ctx × Atom)} (hs : ∀ n, InvL lenv n (fun n1 p => CtxL n n1 A p.1 (objs p.2)) cs)
    (ha : ∀ n, InvL lenv n (QL n A) ca) (n0 : Nat) : InvL lenv n0 (fun n1 p => CtxL n0 n1 A p.1 (objs p.2)) (N.argSnoc cs ca) := by
  unfold N.argSnoc
  refine InvL.bind (hs n0) fun n1 q0 _ hq0 => InvL.bind (ha n1) fun n2 q _ hq => InvL.bind (InvL.mat (m := n1) _ _) fun n3 r _ hr => ?_
  obtain ⟨c0, xs⟩ := q0
  obtain ⟨c2, xa⟩ := r
  refine InvL.pure ?_
  show CtxL n0 n3 A (c0 ∘ c2) (objs (xs ++ [xa]))
  rw [objs, List.map_append]
  exact CtxL.comp_append hq0 (hr A hq)

theorem natDirect_mem {kn : Kername} {n : Nat} {op : NatOp} (h : natDirect? lenv kn n = some op) : op ∈ natOps := by
  unfold natDirect? at h
  split at h
  · split at h
    · rename_i op' he
      split at h
      · cases h; exact List.mem_of_find?_eq_some he
      · cases h
    · cases h
  · cases h

theorem InvL.appNat {A : FVarId × RTy → Prop} (f : LBTerm) {cs : M (Ctx × List FVarId)} {ca cf : M (Ctx × Atom)}
    (hs : ∀ n, InvL lenv n (fun n1 p => CtxL n n1 A p.1 (objs p.2)) cs) (ha : ∀ n, InvL lenv n (QL n A) ca) (hf : ∀ n, InvL lenv n (QL n A) cf) (n0 : Nat) :
    InvL lenv n0 (QL n0 A) (N.appNat f cs ca cf) := by
  unfold N.appNat
  refine InvL.bind InvL.read fun n1 l _ ⟨e, hl⟩ => ?_
  subst e hl
  split
  · rename_i op hop
    obtain ⟨kn, -, hd⟩ := natHead_direct hop
    refine InvL.bind (InvL.argSnoc hs ha _) fun n2 r _ hr => ?_
    obtain ⟨c2, xs⟩ := r
    refine InvL.bind (InvL.natCall op (natDirect_mem hd) _) fun n3 u _ hu => InvL.pure ?_
    obtain ⟨c3, y⟩ := u
    exact (CtxL.comp hr (hu _ fun z hz => .inr (mem_objs.mpr ⟨hz, rfl⟩)) : CtxL _ n3 A (c2 ∘ c3) o1((y, .obj)))
  · exact InvL.appGenK hf ha _

theorem InvL.fixVals (fs : List Name) (qs : List FVarId) : InvL lenv n0 (fun n1 p => ∀ A : FVarId × RTy → Prop, (∀ q ∈ qs, A (q, .obj)) →
    CtxL n0 n1 A p.1 (objs p.2)) (PassB.fixVals fs qs) := by
  unfold PassB.fixVals
  dsimp only
  refine InvL.bind (InvL.forIn (I := fun n1 (b : Ctx × List FVarId) => ∀ A : FVarId × RTy → Prop, (∀ q ∈ qs, A (q, .obj)) → CtxL n0 n1 A b.1 (objs b.2))
    (fun n1 i b hb => ?_) _ _ _ (fun A _ => CtxL.id_of (by simp) (Nat.le_refl _))) fun _ b _ hb => InvL.pure hb
  refine InvL.bind (InvL.bindV _) fun n2 u _ hu => InvL.pure fun A hA => ?_
  obtain ⟨c', y⟩ := u
  have h1 := CtxL.comp_append (hb A hA) (hu A fun T hT => sv_pap fun x hx => hT _ (hA x hx))
  have e : objs (b.2 ++ [y]) = objs b.2 ++ o1((y, .obj)) := by simp [objs]
  show CtxL n0 n2 A (b.1 ∘ c') (objs (b.2 ++ [y]))
  rw [e]; exact h1

theorem InvL.fixPrelude' (n : Nat) (fvs : List Nat) (fs : List Name) : InvL lenv n0 (fun n1 p => (p.1.length = fvs.length ∧ ∃ ys m, p.2.2.2 = ys ++ liftEnv n fvs p.1 ∧
      (∀ y ∈ p.1 ++ [p.2.1], ∃ k, k < m ∧ y = pbVar k) ∧ ∀ A : FVarId × RTy → Prop, (∀ q ∈ p.1, A (q, .obj)) → CtxL m n1 A p.2.2.1 (objs ys)) ∧
      ∃ ys, p.2.2.2 = ys ++ liftEnv n fvs p.1 ∧ ys.length = fs.length) (PassB.fixPrelude n fvs fs) := by
  have h1 : InvL lenv n0 (fun n1 p => p.1.length = fvs.length ∧ ∃ ys m, p.2.2.2 = ys ++ liftEnv n fvs p.1 ∧
      (∀ y ∈ p.1 ++ [p.2.1], ∃ k, k < m ∧ y = pbVar k) ∧ ∀ A : FVarId × RTy → Prop, (∀ q ∈ p.1, A (q, .obj)) → CtxL m n1 A p.2.2.1 (objs ys))
      (PassB.fixPrelude n fvs fs) := by
    unfold PassB.fixPrelude
    refine InvL.bind (InvL.freshVars fvs) fun n1 qs _ ⟨e1, hl, hq⟩ => ?_
    refine InvL.bind InvL.freshVar fun n2 x _ ⟨e2, hx⟩ => ?_
    refine InvL.bind (InvL.fixVals fs qs) fun n3 p _ hp => ?_
    obtain ⟨cv, ys⟩ := p
    refine InvL.pure ⟨hl, ys, n2, rfl, fun y hy => ?_, hp⟩
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨k, h1, -, h2⟩ := hq.mem hy
      exact ⟨k, by omega, h2⟩
    · rw [List.mem_singleton] at hy
      exact ⟨n1, by omega, hy.trans hx⟩
  refine ⟨fun st a st' e h hs => ?_⟩
  obtain ⟨hn, hs', hq⟩ := h1.run st a st' e h hs
  obtain ⟨qs, x, cv, Γ'⟩ := a
  obtain ⟨hqs, -, -, hΓ, -⟩ := runM_fixPrelude (P := progOfDecls #[]) h
  exact ⟨hn, hs', hq, _, hΓ, by simp⟩

/-- The projections of the fields of an alternative. -/
theorem CtxL.projs {A : FVarId × RTy → Prop} (pars : Nat) {x : FVarId} (hx : A (x, .obj)) : ∀ (l : List (Nat × FVarId)) (n : Nat), Fv n (l.map Prod.snd) →
    CtxL n (n + l.length) A (l.foldr (fun (iy : Nat × FVarId) acc => PassB.letV iy.2 (LetValue.oproj (pars + iy.1) x) ∘ acc) _root_.id) (objs (l.map Prod.snd))
  | [], n, _ => CtxL.id_of (by simp) (Nat.le_refl _)
  | (i, y) :: l, n, h => by
    obtain ⟨h1, h2⟩ := Fv.cons (ys := l.map Prod.snd) h
    have h1 : y = pbVar n := h1
    subst h1
    simp only [List.foldr_cons, List.map_cons]
    have h3 : CtxL n (n + 1) A (PassB.letV (pbVar n) (LetValue.oproj (pars + i) x)) o1((pbVar n, .obj)) := CtxL.letV fun T hT => sv_proj (hT _ hx)
    have h4 := CtxL.comp_append h3 (CtxL.projs pars hx l (n + 1) h2)
    have e : n + 1 + l.length = n + ((i, pbVar n) :: l).length := by simp only [List.length_cons]; omega
    rw [e] at h4
    exact h4

/-- The body of a function with the parameters `ps`. -/
theorem scD_of_ctx {f : Name} {ps : List FVarId} {c : Ctx} {r : FVarId} (hp : ∀ y ∈ ps, ∃ k, k < n0 ∧ y = pbVar k)
    (h : CtxL n0 n1 (ParA ps) c o1((r, .obj))) : scD false (PassB.mkDecl f ps (c (.return r))) = true := by
  have e : PureVeir.Impure.declParams (PassB.mkDecl f ps (c (.return r))) = ps := by
    unfold PureVeir.Impure.declParams PassB.mkDecl; simp [PassB.mkParam, Function.comp_def]
  refine scD_iff.2 ⟨?_, rfl, ?_⟩
  · refine List.all_eq_true.2 fun p hp => ?_
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 (show p ∈ List.map _ _ from hp)
    rfl
  · rw [e]
    show scC false (tParams List.nil ps) JAr.nil (c (.return r)) = true
    refine h _ _ (fun y hy => ?_) ⟨fun x t hx => ?_, fun j a hj => by cases hj⟩ _ fun T' J' _ hL _ => ?_
    · obtain ⟨h1, h2⟩ := hy
      rw [h2]; exact find_tParams h1
    · by_cases hx' : x ∈ ps
      · exact hp x hx'
      · exfalso
        have hno : ∀ {qs : List FVarId} {T : TEnv}, x ∉ qs → (tParams T qs).find x = T.find x := by
          intro qs
          induction qs with
          | nil => intro T _; rfl
          | cons q qs ih2 =>
            intro T hq
            rw [tParams_cons, ih2 fun h => hq (List.mem_cons_of_mem _ h), find_cons, ite_eq_right]
            rintro rfl; exact hq List.mem_cons_self
        rw [hno hx'] at hx; cases hx
    · rw [scC]; exact decide_eq_true (hL (r, .obj) List.mem_cons_self)

/-! ## The compilation of terms -/

theorem InvL.lookupAll (Γ : List FVarId) (is : List Nat) : InvL lenv n0 (fun n1 us => n1 = n0 ∧ ∀ u ∈ us, ∃ i ∈ is, Γ[i]? = some u) (PassB.lookupAll Γ is) := by
  unfold PassB.lookupAll
  induction is with
  | nil => exact InvL.pure ⟨rfl, fun u hu => by cases hu⟩
  | cons i is ih =>
    simp only [List.mapM_cons]
    split
    · rename_i x hx
      refine InvL.bind (InvL.pure (Q := fun n1 a => n1 = n0 ∧ a = x) ⟨rfl, rfl⟩) fun n1 a _ ⟨e, ha⟩ => ?_
      subst e ha
      refine InvL.bind ih fun n2 us _ ⟨e, hus⟩ => InvL.pure ⟨e, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨i, List.mem_cons_self, hx⟩
      · obtain ⟨i', hi', h'⟩ := hus u hu
        exact ⟨i', List.mem_cons_of_mem _ hi', h'⟩
    · exact InvL.bind (InvL.throw' (Q := fun _ _ => False) _) fun _ _ _ h => h.elim

theorem InvL.ctorArity (ind : InductiveId) (i : Nat) : InvL lenv n0 (fun n1 _ => n1 = n0) (PassB.ctorArity ind i) := by
  unfold PassB.ctorArity
  refine InvL.bind InvL.read fun n1 l _ ⟨e, _⟩ => ?_
  split
  · exact InvL.pure e
  · exact InvL.throw' _

theorem InvL.monoA {A A' : FVarId × RTy → Prop} {x : M (Ctx × Atom)} (h : InvL lenv n0 (QL n0 A) x) (hA : ∀ y, A y → A' y) : InvL lenv n0 (QL n0 A') x :=
  InvL.mono h fun _ _ _ hp => CtxL.mono hp hA

end Middle.Inline.Accept
