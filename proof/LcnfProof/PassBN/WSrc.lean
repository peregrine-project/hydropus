import LcnfProof.PassBN.WAr

/-!
# Pass B's output passes `srcProgB`

`srcProgB ds` (pure-veir `SrcCheck.srcB` with no join point in scope, on every declaration):
no join-point variable of the scope is read or bound again. Pass B's join points are fresh
variables (`freshVar`, numbered by the counter `nextVar`), bound in `boolConv` and in the
compilation of a non-propositional `case`, whose alternatives are compiled after the join point
is created. Every variable that compiled code reads is a variable of the environment `Γ` (created
before), `deadVar`, or a variable created during the compilation; every variable it binds is
created during the compilation.

The invariant `InvS lenv Q x`: a successful run of `x` from `st` to `st'` preserves that every
emitted declaration passes `srcB []`, does not decrease the counter, and satisfies
`Q st.nextVar st'.nextVar a`. A context `c` compiled in `Γ` from counter `b` is `CtxS b Γ c`:
for every list `J` of variables created before `b` and outside `Γ`, `c` preserves `srcB J`.

Counterpart: CertiRocq's `unique_bindings` and `closed` invariants of λANF programs
(`LambdaANF/toplevel_theorems.v`), which play the role of the freshness of join points.
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Proof.SrcCheck
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N

namespace LcnfProof.PassB.N.WfB

/-! ## Variables -/

/-- A variable created before counter `n`. -/
def Old (n : Nat) (y : FVarId) : Prop := ∃ m, y = pbVar m ∧ m < n

/-- The variables of `Γ` are `deadVar` or created before `n`. -/
def VarsIn (n : Nat) (Γ : List FVarId) : Prop := ∀ y ∈ Γ, y = deadVar ∨ Old n y

/-- The join-point variables `J` admissible for code compiled in `Γ` from counter `n`: created
before `n`, not in `Γ`. -/
def JOK (n : Nat) (Γ J : List FVarId) : Prop := ∀ y ∈ J, Old n y ∧ y ∉ Γ

/-- A variable that code compiled in `Γ` from counter `b` may read: in `Γ`, `deadVar`, or
created from `b` on. -/
def Avail (b : Nat) (Γ : List FVarId) (y : FVarId) : Prop :=
  y ∈ Γ ∨ y = deadVar ∨ ∃ m, y = pbVar m ∧ b ≤ m

theorem deadVar_ne_pbVar (m : Nat) : deadVar ≠ pbVar m := by
  intro h
  simp [deadVar, pbVar] at h

theorem Avail.not_mem {b : Nat} {Γ J : List FVarId} {y : FVarId} (hy : Avail b Γ y)
    (hJ : JOK b Γ J) : y ∉ J := by
  intro hm
  obtain ⟨⟨m, rfl, hm'⟩, hnot⟩ := hJ y hm
  rcases hy with h | h | ⟨m', e, h⟩
  · exact hnot h
  · exact deadVar_ne_pbVar m h.symm
  · rw [pbVar_inj] at e; omega

theorem Avail.mono {b b' : Nat} {Γ : List FVarId} {y : FVarId} (h : Avail b Γ y) (hb : b' ≤ b) :
    Avail b' Γ y := by
  rcases h with h | h | ⟨m, e, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨m, e, by omega⟩)

theorem JOK.mono {b b' : Nat} {Γ J : List FVarId} (h : JOK b Γ J) (hb : b ≤ b') : JOK b' Γ J :=
  fun y hy => let ⟨⟨m, e, hm⟩, hn⟩ := h y hy; ⟨⟨m, e, by omega⟩, hn⟩

theorem JOK.nil (b : Nat) (Γ : List FVarId) : JOK b Γ List.nil := fun _ h => by cases h

/-! ## `srcB` on pass B's code shapes -/

theorem srcB_let (J : List FVarId) (d : LetDecl .impure) (k : Code .impure) :
    srcB J (.let d k) = (letB J d.value && !J.contains d.fvarId && srcB J k) := by
  rw [srcB]

theorem srcB_jp (J : List FVarId) (d : FunDecl .impure) (k : Code .impure) :
    srcB J (.jp d k) = ((PureVeir.Impure.jpParams d).all (fun p => !J.contains p) && srcB J d.value &&
      srcB (d.fvarId :: J) k) := by
  rw [srcB]

theorem srcB_jmp (J : List FVarId) (j : FVarId) (args : Array (Arg .impure)) :
    srcB J (.jmp j args) = argsB J args := by
  rw [srcB]

theorem srcB_return (J : List FVarId) (x : FVarId) : srcB J (.return x) = !J.contains x := by
  rw [srcB]

theorem srcB_unreach (J : List FVarId) (t : Lean.Expr) : srcB J (.unreach t) = true := by
  rw [srcB]

theorem srcB_cases (J : List FVarId) (tn : Name) (rt : Lean.Expr) (x : FVarId)
    (alts : List (Alt .impure)) :
    srcB J (.cases ⟨tn, rt, x, alts.toArray⟩) = alts.all (fun a => srcB J a.getCode) := by
  rw [srcB]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact h ⟨j, by show j < alts.toArray.size; simpa using hj⟩
  · intro h j
    have hj : j.1 < alts.length := by
      have h2 : j.1 < alts.toArray.size := j.2; simpa only [List.size_toArray] using h2
    exact h _ (List.getElem_mem (l := alts) (n := j.1) hj)

/-- A context that preserves `srcB J` for the admissible `J`. -/
def CtxS (b : Nat) (Γ : List FVarId) (c : Ctx) : Prop :=
  ∀ J, JOK b Γ J → ∀ k, srcB J k = true → srcB J (c k) = true

theorem CtxS.id (b : Nat) (Γ : List FVarId) : CtxS b Γ _root_.id := fun _ _ _ h => h

theorem CtxS.comp {b : Nat} {Γ : List FVarId} {c c' : Ctx} (h : CtxS b Γ c) (h' : CtxS b Γ c') :
    CtxS b Γ (c ∘ c') := fun J hJ k hk => h J hJ _ (h' J hJ k hk)

theorem CtxS.mono {b b' : Nat} {Γ : List FVarId} {c : Ctx} (h : CtxS b' Γ c) (hb : b ≤ b') :
    CtxS b Γ c := fun J hJ k hk => h J (hJ.mono hb) k hk

/-- The variables that a `let` value reads. -/
def readsL : LetValue .impure → List FVarId
  | .ctor _ args _ => args.toList.filterMap fun a => match a with | .fvar x => some x | _ => none
  | .fap _ args _ => args.toList.filterMap fun a => match a with | .fvar x => some x | _ => none
  | .pap _ args _ => args.toList.filterMap fun a => match a with | .fvar x => some x | _ => none
  | .oproj _ x _ => [x]
  | .fvar f args => f :: args.toList.filterMap fun a => match a with | .fvar x => some x | _ => none
  | _ => []

theorem argsB_of {J : List FVarId} {args : Array (Arg .impure)}
    (h : ∀ x, Arg.fvar x ∈ args.toList → x ∉ J) : argsB J args = true := by
  simp only [argsB, List.all_eq_true]
  intro a ha
  cases a with
  | fvar x => simpa [argB] using h x ha
  | _ => rfl

/-- `y` was created between counters `n0` and `n1`. -/
def InRange (n0 n1 : Nat) (y : FVarId) : Prop := ∃ m, y = pbVar m ∧ n0 ≤ m ∧ m < n1

/-- `y` is in `Γ`, `deadVar`, or created between `n0` and `n1`. -/
def Avail2 (n0 n1 : Nat) (Γ : List FVarId) (y : FVarId) : Prop :=
  y ∈ Γ ∨ y = deadVar ∨ InRange n0 n1 y

theorem Avail2.avail {n0 n1 : Nat} {Γ : List FVarId} {y : FVarId} (h : Avail2 n0 n1 Γ y) :
    Avail n0 Γ y := by
  rcases h with h | h | ⟨m, e, h1, -⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨m, e, h1⟩)

theorem Avail2.mono {n0 n1 n0' n1' : Nat} {Γ : List FVarId} {y : FVarId} (h : Avail2 n0 n1 Γ y)
    (h0 : n0' ≤ n0) (h1 : n1 ≤ n1') : Avail2 n0' n1' Γ y := by
  rcases h with h | h | ⟨m, e, a, b⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨m, e, by omega, by omega⟩)

theorem VarsIn.mono {n n' : Nat} {Γ : List FVarId} (h : VarsIn n Γ) (hn : n ≤ n') : VarsIn n' Γ :=
  fun y hy => (h y hy).imp id fun ⟨m, e, hm⟩ => ⟨m, e, by omega⟩

/-- A context compiled in `L ++ Γ` from `n1` is admissible in `Γ` from `n0 ≤ n1` when the
variables of `L` are available in `Γ` from `n0`. -/
theorem CtxS.extend {n0 n1 : Nat} {L Γ : List FVarId} {c : Ctx} (h : CtxS n1 (L ++ Γ) c)
    (hn : n0 ≤ n1) (hL : ∀ y ∈ L, Avail n0 Γ y) : CtxS n0 Γ c := by
  intro J hJ k hk
  refine h J (fun y hy => ⟨?_, ?_⟩) k hk
  · obtain ⟨⟨m, e, hm⟩, -⟩ := hJ y hy; exact ⟨m, e, by omega⟩
  · intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact (hL y hm).not_mem hJ hy
    · exact (hJ y hy).2 hm

/-- The variables of an atom. -/
def atomVars : Atom → List FVarId
  | .var x => [x]
  | .pctor _ _ _ xs => xs

/-! ## `letV` -/

/-- A `let` value that `letB` admits when its reads avoid `J`. -/
def LetVS : LetValue .impure → Prop
  | .uproj .. => False
  | .sproj .. => False
  | _ => True

theorem letB_of {J : List FVarId} {v : LetValue .impure} (hv : LetVS v)
    (hr : ∀ y ∈ readsL v, y ∉ J) : letB J v = true := by
  have ha : ∀ (args : Array (Arg .impure)),
      (∀ y ∈ args.toList.filterMap (fun a => match a with | .fvar x => some x | _ => none), y ∉ J) →
      argsB J args = true := by
    intro args h
    refine argsB_of fun x hx => h x ?_
    exact List.mem_filterMap.mpr ⟨_, hx, rfl⟩
  cases v with
  | ctor i args h => exact ha args hr
  | fap f args h => exact ha args hr
  | pap f args h => exact ha args hr
  | oproj i x h => simpa [letB] using hr x (by simp [readsL])
  | fvar f args =>
    simp only [letB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
    refine ⟨?_, ha args fun y hy => hr y (by simp [readsL, hy])⟩
    simpa using hr f (by simp [readsL])
  | uproj => exact hv.elim
  | sproj => exact hv.elim
  | _ => rfl

theorem CtxS.letV {b : Nat} {Γ : List FVarId} {x : FVarId} {v : LetValue .impure}
    (hx : Avail b Γ x) (hv : LetVS v) (hr : ∀ y ∈ readsL v, Avail b Γ y) :
    CtxS b Γ (PassB.letV x v) := by
  intro J hJ k hk
  rw [PassB.letV, srcB_let, letB_of hv fun y hy => (hr y hy).not_mem hJ, hk]
  simp only [Bool.true_and, Bool.and_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  simpa using hx.not_mem hJ

/-! ## The invariant -/

/-- A declaration whose code passes `srcB []`. -/
def DeclS (d : Decl .impure) : Prop :=
  match d.value with
  | .code b => srcB [] b = true
  | .extern _ => True

/-- The declarations of the state pass `srcB []`. -/
def StS (st : St) : Prop := ∀ d ∈ st.decls.toList, DeclS d

/-- A successful run of `x` from `st` keeps `StS`, does not decrease the counter, and its
result satisfies `Q` at the counters before and after. -/
structure InvS {α : Type} (lenv : GlobalDeclarations) (Q : Nat → Nat → α → Prop) (x : M α) :
    Prop where
  run : ∀ st a st', runM x lenv st = .ok (a, st') → StS st →
    st.nextVar ≤ st'.nextVar ∧ StS st' ∧ Q st.nextVar st'.nextVar a

variable {lenv : GlobalDeclarations}

theorem InvS.bind {α β : Type} {Q : Nat → Nat → α → Prop} {R : Nat → Nat → β → Prop} {x : M α}
    {f : α → M β} (hx : InvS lenv Q x)
    (hf : ∀ n0 n1 a, n0 ≤ n1 → Q n0 n1 a → InvS lenv (fun m n2 b => m = n1 → R n0 n2 b) (f a)) :
    InvS lenv R (x >>= f) := by
  refine ⟨fun st b st'' h hs => ?_⟩
  obtain ⟨a, st', h1, h2⟩ := runM_bind_ok.mp h
  obtain ⟨l1, hs', ha⟩ := hx.run _ _ _ h1 hs
  obtain ⟨l2, hs'', hb⟩ := (hf _ _ a l1 ha).run _ _ _ h2 hs'
  exact ⟨Nat.le_trans l1 l2, hs'', hb rfl⟩

theorem InvS.pure {α : Type} {Q : Nat → Nat → α → Prop} {a : α} (h : ∀ n, Q n n a) :
    InvS lenv Q (Pure.pure a : M α) := by
  refine ⟨fun st b st' hr hs => ?_⟩
  obtain ⟨rfl, rfl⟩ := runM_pure_ok.mp hr
  exact ⟨Nat.le_refl _, hs, h _⟩

theorem InvS.mono {α : Type} {Q Q' : Nat → Nat → α → Prop} {x : M α} (hx : InvS lenv Q x)
    (h : ∀ n0 n1 a, n0 ≤ n1 → Q n0 n1 a → Q' n0 n1 a) : InvS lenv Q' x :=
  ⟨fun st a st' hr hs => let r := hx.run st a st' hr hs; ⟨r.1, r.2.1, h _ _ a r.1 r.2.2⟩⟩

theorem InvS.throw' {α : Type} {Q : Nat → Nat → α → Prop} (e : PassBError) :
    InvS lenv Q (MonadExceptOf.throw e : M α) := ⟨fun _ _ _ h => by cases h⟩

theorem InvS.throw {α : Type} {Q : Nat → Nat → α → Prop} (e : PassBError) :
    InvS lenv Q (MonadExcept.throw e : M α) := ⟨fun _ _ _ h => by cases h⟩

theorem InvS.read :
    InvS lenv (fun n0 n1 a => n1 = n0 ∧ a = lenv) (MonadReader.read : M GlobalDeclarations) :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨Nat.le_refl _, hs, rfl, rfl⟩⟩

theorem InvS.freshVar :
    InvS lenv (fun n0 n1 x => x = pbVar n0 ∧ n1 = n0 + 1) PassB.freshVar :=
  ⟨fun st _ _ h hs => by cases h; exact ⟨Nat.le_succ _, hs, rfl, rfl⟩⟩

theorem InvS.freshFun (hint : Name) : InvS lenv (fun n0 n1 _ => n1 = n0) (PassB.freshFun hint) :=
  ⟨fun st _ _ h hs => by cases h; exact ⟨Nat.le_refl _, hs, rfl⟩⟩

theorem InvS.recordOrigin (f : Name) (o : Origin) :
    InvS lenv (fun n0 n1 _ => n1 = n0) (PassB.recordOrigin f o) :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨Nat.le_refl _, hs, rfl⟩⟩

theorem InvS.emitDecl {d : Decl .impure} (hd : DeclS d) :
    InvS lenv (fun n0 n1 _ => n1 = n0) (PassB.emitDecl d) := by
  refine ⟨fun st _ st' h hs => ?_⟩
  cases h
  refine ⟨Nat.le_refl _, fun d' hd' => ?_, rfl⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd'
  rcases hd' with h' | rfl
  · exact hs d' h'
  · exact hd

theorem InvS.bindV (v : LetValue .impure) :
    InvS lenv (fun n0 n1 p => n1 = n0 + 1 ∧ p = (PassB.letV (pbVar n0) v, pbVar n0))
      (PassB.bindV v) := by
  unfold PassB.bindV
  exact InvS.bind InvS.freshVar fun n0 n1 x _ ⟨hx, hn⟩ =>
    InvS.pure fun n e => by subst e hx hn; exact ⟨rfl, rfl⟩

theorem InvS.mapM_fresh {α : Type} :
    ∀ l : List α, InvS lenv (fun n0 n1 ys => n1 = n0 + l.length ∧ ∀ y ∈ ys, InRange n0 n1 y)
      (l.mapM fun _ => PassB.freshVar)
  | [] => InvS.pure fun n => ⟨rfl, fun y hy => by cases hy⟩
  | a :: l => by
    simp only [List.mapM_cons]
    exact InvS.bind InvS.freshVar fun n0 n1 x _ ⟨hx, hn⟩ =>
      InvS.bind (InvS.mapM_fresh l) fun n1' n2 ys _ ⟨hn2, hys⟩ =>
        InvS.pure fun n e1 e2 => by
          subst e1 e2 hx hn hn2
          refine ⟨by simp; omega, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨_, rfl, Nat.le_refl _, by omega⟩
          · obtain ⟨m, e, h1, h2⟩ := hys y hy
            exact ⟨m, e, by omega, by omega⟩

theorem InvS.forIn {α β : Type} {f : α → β → M (ForInStep β)}
    (hf : ∀ a b, InvS lenv (fun _ _ _ => True) (f a b)) :
    ∀ (l : List α) (b : β), InvS lenv (fun _ _ _ => True) (ForIn.forIn l b f)
  | [], b => by simpa using (InvS.pure (fun _ => trivial) : InvS lenv (fun _ _ (_ : β) => True) (Pure.pure b))
  | a :: l, b => by
    simp only [List.forIn_cons]
    refine InvS.bind (hf a b) fun _ _ r _ _ => ?_
    cases r with
    | done b' => exact InvS.pure fun _ _ => trivial
    | yield b' => exact InvS.mono (InvS.forIn hf l b') fun _ _ _ _ _ _ => trivial

/-! ## The helpers -/

theorem avail_fresh {b n : Nat} {Γ : List FVarId} (h : b ≤ n) : Avail b Γ (pbVar n) :=
  .inr (.inr ⟨n, rfl, h⟩)

theorem inRange_fresh (n : Nat) : InRange n (n + 1) (pbVar n) := ⟨n, rfl, Nat.le_refl _, by omega⟩

theorem InRange.mono {n0 n1 n0' n1' : Nat} {y : FVarId} (h : InRange n0 n1 y) (h0 : n0' ≤ n0)
    (h1 : n1 ≤ n1') : InRange n0' n1' y :=
  let ⟨m, e, a, b⟩ := h; ⟨m, e, by omega, by omega⟩

theorem InRange.avail {n0 n1 b : Nat} {Γ : List FVarId} {y : FVarId} (h : InRange n0 n1 y)
    (hb : b ≤ n0) : Avail b Γ y :=
  let ⟨m, e, a, _⟩ := h; .inr (.inr ⟨m, e, by omega⟩)

theorem InvS.materialize (a : Atom) :
    InvS lenv (fun n0 n1 p => (∀ b Γ, b ≤ n0 → (∀ y ∈ atomVars a, Avail b Γ y) → CtxS b Γ p.1) ∧
      (p.2 ∈ atomVars a ∨ InRange n0 n1 p.2)) (PassB.materialize a) := by
  unfold PassB.materialize
  split
  · exact InvS.pure fun n => ⟨fun b Γ _ _ => CtxS.id b Γ, .inl (by simp [atomVars])⟩
  · split
    · exact InvS.mono (InvS.bindV _) fun n0 n1 p _ ⟨hn, hp⟩ => by
        subst hp hn
        exact ⟨fun b Γ hb _ => CtxS.letV (avail_fresh hb) trivial (by simp [readsL]),
          .inr (inRange_fresh n0)⟩
    · refine InvS.bind InvS.read fun n0 n1 l _ ⟨hn, hl⟩ => ?_
      subst hl hn
      exact InvS.mono (InvS.bindV _) fun m n2 p _ ⟨hn, hp⟩ e => by
        subst hp hn e
        refine ⟨fun b Γ hb hxs => CtxS.letV (avail_fresh hb) trivial fun y hy => ?_,
          .inr (inRange_fresh _)⟩
        simp only [readsL, args, List.toList_toArray, List.filterMap_map] at hy
        simp only [Function.comp_def, List.mem_filterMap, Option.some.injEq] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        exact hxs z (by simpa [atomVars] using hz)

theorem InvS.mat (c : Ctx) (a : Atom) :
    InvS lenv (fun n0 n1 q => ∀ b Γ, b ≤ n0 → CtxS b Γ c → (∀ y ∈ atomVars a, Avail b Γ y) →
      CtxS b Γ q.1 ∧ (q.2 ∈ atomVars a ∨ InRange n0 n1 q.2)) (PassB.mat (c, a)) := by
  unfold PassB.mat
  refine InvS.bind (InvS.materialize a) fun n0 n1 p _ ⟨hc, hx⟩ => ?_
  obtain ⟨c', x⟩ := p
  exact InvS.pure fun n e b Γ hb hcs hxs => by
    subst e
    exact ⟨(CtxS.comp hcs (hc b Γ hb hxs) : CtxS b Γ (c ∘ c')), hx⟩

theorem InvS.boxV :
    InvS lenv (fun n0 n1 p => (∀ b Γ, b ≤ n0 → CtxS b Γ p.1) ∧ InRange n0 n1 p.2) PassB.boxV :=
  InvS.mono (InvS.bindV _) fun n0 n1 p _ ⟨hn, hp⟩ => by
    subst hp hn
    exact ⟨fun b Γ hb => CtxS.letV (avail_fresh hb) trivial (by simp [readsL]),
      inRange_fresh n0⟩

theorem InvS.boxes : ∀ n,
    InvS lenv (fun n0 n1 p => (∀ b Γ, b ≤ n0 → CtxS b Γ p.1) ∧ ∀ y ∈ p.2, InRange n0 n1 y)
      (PassB.boxes n)
  | 0 => InvS.pure fun n => ⟨fun b Γ _ => CtxS.id b Γ, fun y hy => by cases hy⟩
  | n + 1 => by
    unfold PassB.boxes
    refine InvS.bind InvS.boxV fun n0 n1 p h01 ⟨hc, hx⟩ => ?_
    obtain ⟨c, x⟩ := p
    refine InvS.bind (InvS.boxes n) fun m n2 q h12 ⟨hc', hys⟩ => ?_
    obtain ⟨cs, xs⟩ := q
    exact InvS.pure fun k e1 e2 => by
      subst e1 e2
      refine ⟨fun b Γ hb => (CtxS.comp (hc b Γ hb) (hc' b Γ (by omega)) : CtxS b Γ (c ∘ cs)),
        fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx.mono (Nat.le_refl _) h12
      · exact (hys y hy).mono h01 (Nat.le_refl _)

theorem InvS.lookupAll (Γ : List FVarId) (is : List Nat) :
    InvS lenv (fun n0 n1 us => n1 = n0 ∧ ∀ u ∈ us, u ∈ Γ) (PassB.lookupAll Γ is) := by
  unfold PassB.lookupAll
  induction is with
  | nil => exact InvS.pure fun n => ⟨rfl, fun u hu => by cases hu⟩
  | cons i is ih =>
    simp only [List.mapM_cons]
    split
    · rename_i x hx
      refine InvS.bind (InvS.pure (Q := fun n0 n1 a => n1 = n0 ∧ a = x) fun n => ⟨rfl, rfl⟩)
        fun n0 n1 a _ ⟨hn, ha⟩ => ?_
      subst hn ha
      refine InvS.bind ih fun m n2 us _ ⟨hn, hus⟩ => InvS.pure fun k e1 e2 => ?_
      subst hn e1 e2
      refine ⟨rfl, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact List.mem_of_getElem? hx
      · exact hus u hu
    · exact InvS.bind (InvS.throw' (Q := fun _ _ (_ : FVarId) => False) _) fun _ _ _ _ h => h.elim

theorem pbVar_not_mem {b n : Nat} {Γ J : List FVarId} (hJ : JOK b Γ J) (h : b ≤ n) :
    pbVar n ∉ J := (avail_fresh h).not_mem hJ

theorem srcB_alt_jmp {J : List FVarId} {j y : FVarId} {i : CtorInfo} (hy : y ∉ J) :
    srcB J (PassB.letV y (.ctor i #[]) (.jmp j #[.fvar y])) = true := by
  rw [PassB.letV, srcB_let, srcB_jmp]
  simp [letB, argsB, argB, hy]

theorem InvS.boolConv (s : FVarId) :
    InvS lenv (fun n0 n1 p => (∀ b Γ, b ≤ n0 → CtxS b Γ p.1) ∧ InRange n0 n1 p.2)
      (N.boolConv s) := by
  unfold N.boolConv
  dsimp only
  refine InvS.bind InvS.freshVar fun n0 n1 j _ ⟨hj, hn1⟩ => ?_
  refine InvS.bind InvS.freshVar fun m1 n2 r _ ⟨hr, hn2⟩ => ?_
  refine InvS.bind InvS.freshVar fun m2 n3 y0 _ ⟨hy0, hn3⟩ => ?_
  refine InvS.bind InvS.freshVar fun m3 n4 y1 _ ⟨hy1, hn4⟩ => ?_
  refine InvS.pure fun n e4 e3 e2 e1 => ?_
  subst e1 e2 e3 e4 hj hr hy0 hy1 hn1 hn2 hn3 hn4
  refine ⟨fun b Γ hb J hJ k hk => ?_, ⟨n0 + 1, rfl, by omega, by omega⟩⟩
  rw [srcB_jp]
  simp only [PureVeir.Impure.jpParams, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨?_, hk⟩, ?_⟩
  · intro p hp
    simp only [FunDecl.params, mkParam, List.mem_map] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    simp at ha
    subst ha
    simpa using pbVar_not_mem hJ (show b ≤ n0 + 1 by omega)
  · show srcB _ (.cases ⟨_, _, s, [_, _].toArray⟩) = true
    rw [srcB_cases]
    have h2 : pbVar (n0 + 2) ∉ pbVar n0 :: J := by
      simp only [List.mem_cons, not_or, pbVar_inj]
      exact ⟨by omega, pbVar_not_mem hJ (by omega)⟩
    have h3 : pbVar (n0 + 1 + 1 + 1) ∉ pbVar n0 :: J := by
      simp only [List.mem_cons, not_or, pbVar_inj]
      exact ⟨by omega, pbVar_not_mem hJ (by omega)⟩
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Alt.getCode]
    exact ⟨srcB_alt_jmp h2, srcB_alt_jmp h3⟩

theorem mem_filterMap_args {xs : List FVarId} {y : FVarId}
    (h : y ∈ (args xs).toList.filterMap fun a => match a with | .fvar x => some x | _ => none) :
    y ∈ xs := by
  simp only [args, List.toList_toArray, List.filterMap_map, Function.comp_def,
    List.mem_filterMap, Option.some.injEq] at h
  obtain ⟨z, hz, rfl⟩ := h
  exact hz

theorem CtxS.letU8 {b : Nat} {Γ : List FVarId} {x : FVarId} {v : LetValue .impure}
    (hx : Avail b Γ x) (hv : LetVS v) (hr : ∀ y ∈ readsL v, Avail b Γ y) :
    CtxS b Γ (N.letU8 x v) := by
  intro J hJ k hk
  rw [N.letU8, srcB_let, letB_of hv fun y hy => (hr y hy).not_mem hJ, hk]
  simp only [Bool.true_and, Bool.and_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  simpa using hx.not_mem hJ

/-- The result of a helper that reads `R` and returns a fresh variable. -/
abbrev QR (R : List FVarId) : Nat → Nat → Ctx × FVarId → Prop := fun n0 n1 p =>
  (∀ b Γ, b ≤ n0 → (∀ y ∈ R, Avail b Γ y) → CtxS b Γ p.1) ∧ InRange n0 n1 p.2

theorem InvS.natCall (op : NatOp) (xs : List FVarId) : InvS lenv (QR xs) (N.natCall op xs) := by
  have hfap : ∀ b Γ, (∀ y ∈ xs, Avail b Γ y) →
      ∀ y ∈ readsL (.fap op.name (args xs) : LetValue .impure), Avail b Γ y :=
    fun b Γ h y hy => h y (mem_filterMap_args hy)
  unfold N.natCall
  split
  · refine InvS.bind InvS.freshVar fun n0 n1 s _ ⟨hs, hn1⟩ => ?_
    refine InvS.bind (InvS.boolConv s) fun m n2 p h12 ⟨hc, hr⟩ => ?_
    obtain ⟨c2, r⟩ := p
    refine InvS.pure fun n e2 e1 => ?_
    subst e1 e2 hs hn1
    exact ⟨fun b Γ hb hxs => (CtxS.comp
      (CtxS.letU8 (v := .fap op.name (args xs)) (avail_fresh hb) trivial (hfap b Γ hxs))
      (hc b Γ (by omega)) : CtxS b Γ (_ ∘ c2)), hr.mono (by omega) (Nat.le_refl _)⟩
  · split
    · refine InvS.bind InvS.freshVar fun n0 n1 s _ ⟨hs, hn1⟩ => ?_
      refine InvS.bind (InvS.boolConv s) fun m n2 p h12 ⟨hc, hr⟩ => ?_
      obtain ⟨c2, r⟩ := p
      refine InvS.bind InvS.boxV fun m2 n3 q h23 ⟨hc3, hbx⟩ => ?_
      obtain ⟨c3, bx⟩ := q
      refine InvS.bind (InvS.bindV _) fun m3 n4 u h34 ⟨hn4, hu⟩ => ?_
      refine InvS.pure fun n e4 e3 e2 e1 => ?_
      subst e1 e2 e3 e4 hs hn1 hn4 hu
      refine ⟨fun b Γ hb hxs => ?_, ⟨m3, rfl, by omega, by omega⟩⟩
      have hl8 := CtxS.letU8 (v := .fap op.name (args xs)) (x := pbVar n0) (avail_fresh hb) trivial
        (hfap b Γ hxs)
      have hl := CtxS.letV (b := b) (Γ := Γ) (x := pbVar m3)
        (v := .ctor (ctorInfo decInd 0 3) (args [bx, r, bx])) (avail_fresh (by omega)) trivial
        (fun y hy => by
          have hy' := mem_filterMap_args hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
          rcases hy' with rfl | rfl | rfl
          · exact hbx.avail (by omega)
          · exact hr.avail (by omega)
          · exact hbx.avail (by omega))
      exact (CtxS.comp hl8 (CtxS.comp (hc b Γ (by omega)) (CtxS.comp (hc3 b Γ (by omega)) hl)) :
        CtxS b Γ (_ ∘ c2 ∘ c3 ∘ _))
    · exact InvS.mono (InvS.bindV _) fun n0 n1 p _ ⟨hn, hp⟩ => by
        subst hp hn
        exact ⟨fun b Γ hb hxs => CtxS.letV (avail_fresh hb) trivial (hfap b Γ hxs),
          inRange_fresh n0⟩

/-- The invariant of the compilation of a term in `Γ`. -/
abbrev QT (Γ : List FVarId) : Nat → Nat → Ctx × Atom → Prop := fun n0 n1 p =>
  VarsIn n0 Γ → CtxS n0 Γ p.1 ∧ ∀ y ∈ atomVars p.2, Avail2 n0 n1 Γ y

/-- The materialisation of a compiled term: context and variable, from counter `n0`. -/
theorem mat_after {Γ : List FVarId} {n0 n1 n2 n3 : Nat} {c c' : Ctx} {a : Atom} {x : FVarId}
    (h01 : n0 ≤ n1) (h12 : n1 ≤ n2) (h23 : n2 ≤ n3) (hv : VarsIn n0 Γ) (hq : QT Γ n1 n2 (c, a))
    (hr : ∀ b Γ, b ≤ n2 → CtxS b Γ c → (∀ y ∈ atomVars a, Avail b Γ y) →
      CtxS b Γ c' ∧ (x ∈ atomVars a ∨ InRange n2 n3 x)) :
    CtxS n0 Γ c' ∧ Avail2 n0 n3 Γ x := by
  obtain ⟨hc, ha⟩ := hq (hv.mono h01)
  obtain ⟨hc', hx⟩ := hr n0 Γ (by omega) (hc.mono h01) fun y hy => ((ha y hy).avail).mono h01
  refine ⟨hc', ?_⟩
  rcases hx with hx | hx
  · exact (ha x hx).mono h01 h23
  · exact .inr (.inr (hx.mono (by omega) (Nat.le_refl _)))

theorem InvS.appGenK {Γ : List FVarId} {cf ca : M (Ctx × Atom)} (hf : InvS lenv (QT Γ) cf)
    (ha : InvS lenv (QT Γ) ca) : InvS lenv (QT Γ) (N.appGenK cf ca) := by
  unfold N.appGenK
  refine InvS.bind hf fun n0 n1 p h01 hp => ?_
  obtain ⟨c1, a1⟩ := p
  refine InvS.bind ha fun m1 n2 q h12 hq => ?_
  obtain ⟨c0, a0⟩ := q
  refine InvS.bind (InvS.mat c0 a0) fun m2 n3 r h23 hr => ?_
  obtain ⟨c2, xa⟩ := r
  dsimp only
  split
  · rename_i ind c arity xs
    split
    · refine InvS.bind (InvS.bindV _) fun m3 n4 u h34 ⟨hn4, hu⟩ => ?_
      refine InvS.pure fun n e4 e3 e2 e1 hv => ?_
      subst e1 e2 e3 e4 hn4 hu
      obtain ⟨hc1, ha1⟩ := hp hv
      obtain ⟨hc2, hxa⟩ := mat_after h01 h12 h23 hv hq hr
      have hl := CtxS.letV (b := n0) (Γ := Γ) (x := pbVar m3)
        (v := .ctor (ctorInfo ind c arity) (args (xs ++ [xa]))) (avail_fresh (by omega)) trivial
        (fun y hy => by
          have hy' := mem_filterMap_args hy
          rcases List.mem_append.mp hy' with hy' | hy'
          · exact (ha1 y hy').avail
          · simp only [List.mem_singleton] at hy'; subst hy'; exact hxa.avail)
      exact ⟨(CtxS.comp hc1 (CtxS.comp hc2 hl) : CtxS n0 Γ (c1 ∘ c2 ∘ _)), fun y hy => by
        simp only [atomVars, List.mem_singleton] at hy
        subst hy
        exact .inr (.inr ⟨m3, rfl, by omega, by omega⟩)⟩
    · split
      · refine InvS.pure fun n e3 e2 e1 hv => ?_
        subst e1 e2 e3
        obtain ⟨hc1, ha1⟩ := hp hv
        obtain ⟨hc2, hxa⟩ := mat_after h01 h12 h23 hv hq hr
        refine ⟨(CtxS.comp hc1 hc2 : CtxS n0 Γ (c1 ∘ c2)), fun y hy => ?_⟩
        simp only [atomVars, List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact (ha1 y (by simpa [atomVars] using hy)).mono (Nat.le_refl _) (by omega)
        · exact hxa
      · exact InvS.throw _
  · rename_i xf
    refine InvS.bind (InvS.bindV _) fun m3 n4 u h34 ⟨hn4, hu⟩ => ?_
    refine InvS.pure fun n e4 e3 e2 e1 hv => ?_
    subst e1 e2 e3 e4 hn4 hu
    obtain ⟨hc1, ha1⟩ := hp hv
    obtain ⟨hc2, hxa⟩ := mat_after h01 h12 h23 hv hq hr
    have hl := CtxS.letV (b := n0) (Γ := Γ) (x := pbVar m3)
      (v := .fvar xf (args [xa])) (avail_fresh (by omega)) trivial
      (fun y hy => by
        simp only [readsL, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact (ha1 y (by simp [atomVars])).avail
        · have hy' := mem_filterMap_args hy
          simp only [List.mem_singleton] at hy'; subst hy'; exact hxa.avail)
    exact ⟨(CtxS.comp hc1 (CtxS.comp hc2 hl) : CtxS n0 Γ (c1 ∘ c2 ∘ _)), fun y hy => by
      simp only [atomVars, List.mem_singleton] at hy
      subst hy
      exact .inr (.inr ⟨m3, rfl, by omega, by omega⟩)⟩

theorem InvS.appConst {Γ : List FVarId} (kn : Kername) {ca cf : M (Ctx × Atom)}
    (ha : InvS lenv (QT Γ) ca) (hf : InvS lenv (QT Γ) cf) : InvS lenv (QT Γ) (N.appConst kn ca cf) := by
  unfold N.appConst
  refine InvS.bind InvS.read fun n0 n1 l h01 ⟨hn, hl⟩ => ?_
  subst hl
  rw [hn]
  split
  · rename_i op _
    refine InvS.bind ha fun m1 n2 q h12 hq => ?_
    obtain ⟨c0, a0⟩ := q
    refine InvS.bind (InvS.mat c0 a0) fun m2 n3 r h23 hr => ?_
    obtain ⟨c2, xa⟩ := r
    refine InvS.bind (InvS.natCall op (List.cons xa List.nil)) fun m3 n4 u h34 ⟨hcu, hru⟩ => ?_
    obtain ⟨cr, rv⟩ := u
    refine InvS.pure fun n e4 e3 e2 e1 hv => ?_
    subst e1 e2 e3 e4
    obtain ⟨hc2, hxa⟩ := mat_after (Nat.le_refl _) h12 h23 hv hq hr
    refine ⟨(CtxS.comp hc2 (hcu m1 Γ (by omega) (by simpa using hxa.avail)) : CtxS m1 Γ (c2 ∘ cr)),
      fun y hy => ?_⟩
    simp only [atomVars, List.mem_singleton] at hy
    subst hy
    exact .inr (.inr (hru.mono (by omega) (Nat.le_refl _)))
  · exact InvS.mono (InvS.appGenK hf ha) fun m n2 p _ h e => by subst e; exact h

theorem InvS.appConst2 {Γ : List FVarId} (kn : Kername) {c0 ca cf : M (Ctx × Atom)}
    (h0 : InvS lenv (QT Γ) c0) (ha : InvS lenv (QT Γ) ca) (hf : InvS lenv (QT Γ) cf) :
    InvS lenv (QT Γ) (N.appConst2 kn c0 ca cf) := by
  unfold N.appConst2
  refine InvS.bind InvS.read fun m1 n1 l h01 ⟨hn, hl⟩ => ?_
  subst hl
  rw [hn]
  split
  · rename_i op _
    refine InvS.bind h0 fun m1 n2 q h12 hq => ?_
    obtain ⟨d0, a0⟩ := q
    refine InvS.bind (InvS.mat d0 a0) fun m2 n3 r h23 hr => ?_
    obtain ⟨c2, x0⟩ := r
    refine InvS.bind ha fun m3 n4 q' h34 hq' => ?_
    obtain ⟨d1, a1⟩ := q'
    refine InvS.bind (InvS.mat d1 a1) fun m4 n5 r' h45 hr' => ?_
    obtain ⟨c3, xa⟩ := r'
    refine InvS.bind (InvS.natCall op (List.cons x0 (List.cons xa List.nil))) fun m5 n6 u h56 ⟨hcu, hru⟩ => ?_
    obtain ⟨cr, rv⟩ := u
    refine InvS.pure fun n e6 e5 e4 e3 e2 e1 hv => ?_
    subst e1 e2 e3 e4 e5 e6
    obtain ⟨hc2, hx0⟩ := mat_after (Nat.le_refl _) h12 h23 hv hq hr
    obtain ⟨hc3, hxa⟩ := mat_after (by omega) h34 h45 hv hq' hr'
    refine ⟨(CtxS.comp hc2 (CtxS.comp hc3 (hcu m1 Γ (by omega) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro y (rfl | rfl)
      · exact hx0.avail
      · exact hxa.avail))) : CtxS m1 Γ (c2 ∘ c3 ∘ cr)), fun y hy => ?_⟩
    simp only [atomVars, List.mem_singleton] at hy
    subst hy
    exact .inr (.inr (hru.mono (by omega) (Nat.le_refl _)))
  · exact InvS.mono (InvS.appGenK hf ha) fun m n2 p _ h e => by subst e; exact h

/-! ## The compilation of terms -/

theorem mem_liftEnv {n : Nat} {fvs : List Nat} {ps : List FVarId} {y : FVarId}
    (h : y ∈ liftEnv n fvs ps) : y ∈ ps ∨ y = deadVar := by
  simp only [liftEnv, List.mem_map, List.mem_range] at h
  obtain ⟨i, -, rfl⟩ := h
  split
  · rename_i j _
    rw [List.getD_eq_getElem?_getD]
    cases hj : ps[j]? with
    | none => exact .inr rfl
    | some z => exact .inl (List.mem_of_getElem? hj)
  · exact .inr rfl

theorem Avail2.unextend {m n0 n : Nat} {L Γ : List FVarId} {y : FVarId}
    (h : Avail2 m n (L ++ Γ) y) (hL : ∀ z ∈ L, Avail2 n0 n Γ z) (hm : n0 ≤ m) :
    Avail2 n0 n Γ y := by
  rcases h with h | h | h
  · rcases List.mem_append.mp h with h | h
    · exact hL y h
    · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (h.mono hm (Nat.le_refl _)))

/-- `CtxS` with no join point in scope. -/
theorem CtxS.nil {b : Nat} {Γ : List FVarId} {c : Ctx} (h : CtxS b Γ c) {k : Code .impure}
    (hk : srcB [] k = true) : srcB [] (c k) = true :=
  h [] (JOK.nil b Γ) k hk

theorem srcB_return_nil (x : FVarId) : srcB [] (.return x) = true := by
  rw [srcB_return]; rfl

theorem InvS.mapM_same {α β : Type} {f : α → M β}
    (hf : ∀ a, InvS lenv (fun n0 n1 _ => n1 = n0) (f a)) :
    ∀ l : List α, InvS lenv (fun n0 n1 _ => n1 = n0) (l.mapM f)
  | [] => InvS.pure fun _ => rfl
  | a :: l => by
    simp only [List.mapM_cons]
    exact InvS.bind (hf a) fun _ _ _ _ h1 => InvS.bind (InvS.mapM_same hf l) fun _ _ _ _ h2 =>
      InvS.pure fun _ e2 e1 => by omega

theorem InvS.ctorArity (ind : InductiveId) (c : Nat) :
    InvS lenv (fun n0 n1 _ => n1 = n0) (PassB.ctorArity ind c) := by
  unfold PassB.ctorArity
  refine InvS.bind InvS.read fun n0 n1 l _ ⟨hn, _⟩ => ?_
  split
  · exact InvS.pure fun n e => by omega
  · exact InvS.throw' _

theorem CtxS.projs (pars : Nat) (x : FVarId) (J : List FVarId) (hx : x ∉ J) :
    ∀ l : List (Nat × FVarId), (∀ p ∈ l, p.2 ∉ J) → ∀ k, srcB J k = true →
      srcB J (l.foldr (fun (iy : Nat × FVarId) acc =>
        PassB.letV iy.2 (LetValue.oproj (pars + iy.1) x) ∘ acc) _root_.id k) = true
  | [], _, k, hk => hk
  | (i, y) :: l, hl, k, hk => by
    simp only [List.foldr_cons, Function.comp_apply]
    rw [PassB.letV, srcB_let, CtxS.projs pars x J hx l (fun p hp => hl p (by simp [hp])) k hk]
    have hy : y ∉ J := hl (i, y) (by simp)
    simp [letB, hx, hy]

theorem InvS.forInI {α β : Type} {I : β → Prop} {f : α → β → M (ForInStep β)}
    (hf : ∀ a b, I b → InvS lenv (fun _ _ r => I r.value) (f a b)) :
    ∀ (l : List α) (b : β), I b → InvS lenv (fun _ _ r => I r) (ForIn.forIn l b f)
  | [], b, hb => by simpa using (InvS.pure (fun _ => hb) : InvS lenv (fun _ _ r => I r) (Pure.pure b))
  | a :: l, b, hb => by
    simp only [List.forIn_cons]
    refine InvS.bind (hf a b hb) fun _ _ r _ hr => ?_
    cases r with
    | done b' => exact InvS.pure fun _ _ => hr
    | yield b' => exact InvS.mono (InvS.forInI hf l b' hr) fun _ _ _ _ h _ => h

theorem InvS.fixVals_ctx (fs : List Name) (qs : List FVarId) :
    InvS lenv (fun _ _ p => ∀ k, srcB [] k = true → srcB [] (p.1 k) = true)
      (PassB.fixVals fs qs) := by
  unfold PassB.fixVals
  dsimp only
  refine InvS.bind (InvS.forInI (I := fun r : Ctx × List FVarId =>
      ∀ k, srcB [] k = true → srcB [] (r.1 k) = true) (fun i r hr => ?_) _ _ (fun k hk => hk))
    fun _ _ r _ hr => InvS.pure fun _ _ => hr
  refine InvS.bind (InvS.bindV _) fun n0 n1 u _ ⟨_, hu⟩ => ?_
  subst hu
  exact InvS.pure fun _ _ k hk => hr _ (by show srcB [] (PassB.letV _ _ k) = true; rw [PassB.letV, srcB_let]; simp [letB, argsB, argB, hk]; intro i h; split <;> rfl)

theorem InvS.fixPrelude (n : Nat) (fvs : List Nat) (fs : List Name) :
    InvS lenv (fun _ n1 p => (∀ k, srcB [] k = true → srcB [] (p.2.2.1 k) = true) ∧
      VarsIn n1 (p.2.1 :: p.2.2.2)) (PassB.fixPrelude n fvs fs) := by
  refine ⟨fun st a st' h hs => ?_⟩
  obtain ⟨qs, x, cv, Γ'⟩ := a
  obtain ⟨hqs, hx, hst, hΓ, -⟩ := runM_fixPrelude (P := progOfDecls #[]) h
  have hcv : ∀ k, srcB [] k = true → srcB [] (cv k) = true := by
    simp only [PassB.fixPrelude] at h
    obtain ⟨qs', st1, h1, h2⟩ := runM_bind_ok.mp h
    obtain ⟨x', st2, h3, h4⟩ := runM_bind_ok.mp h2
    obtain ⟨⟨cv', ys⟩, st3, h5, h6⟩ := runM_bind_ok.mp h4
    simp only [runM_pure_ok, Prod.mk.injEq] at h6
    obtain ⟨⟨-, -, rfl, -⟩, -⟩ := h6
    have hs1 := ((InvS.mapM_fresh fvs).run _ _ _ h1 hs).2.1
    have hs2 := (InvS.freshVar.run _ _ _ h3 hs1).2.1
    exact ((InvS.fixVals_ctx fs qs').run _ _ _ h5 hs2).2.2
  subst hst
  refine ⟨by simp; omega, hs, hcv, ?_⟩
  intro y hy
  simp only [List.mem_cons] at hy
  rcases hy with rfl | hy
  · exact .inr ⟨_, hx, by simp only; omega⟩
  · rw [hΓ] at hy
    rcases List.mem_append.mp hy with hy | hy
    · simp only [List.mem_map, List.mem_range] at hy
      obtain ⟨j, hj, rfl⟩ := hy
      exact .inr ⟨_, rfl, by simp only; omega⟩
    · rcases mem_liftEnv hy with hy | rfl
      · rw [hqs] at hy
        simp only [List.mem_map, List.mem_range] at hy
        obtain ⟨j, hj, rfl⟩ := hy
        exact .inr ⟨_, rfl, by simp only; omega⟩
      · exact .inl rfl

/-! ## Runs from a given counter -/

/-- `InvS` for the runs that start at counter `n0`; `Q` at the final counter. -/
def InvSAt {α : Type} (lenv : GlobalDeclarations) (n0 : Nat) (Q : Nat → α → Prop) (x : M α) :
    Prop :=
  ∀ st a st', st.nextVar = n0 → runM x lenv st = .ok (a, st') → StS st →
    n0 ≤ st'.nextVar ∧ StS st' ∧ Q st'.nextVar a

theorem InvS.of_at {α : Type} {Q : Nat → Nat → α → Prop} {x : M α}
    (h : ∀ n0, InvSAt lenv n0 (Q n0) x) : InvS lenv Q x :=
  ⟨fun st a st' hr hs => h st.nextVar st a st' rfl hr hs⟩

theorem InvSAt.of {α : Type} {Q : Nat → Nat → α → Prop} {x : M α} {n0 : Nat}
    (h : InvS lenv Q x) : InvSAt lenv n0 (Q n0) x :=
  fun st a st' e hr hs => e ▸ h.run st a st' hr hs

theorem InvSAt.bind {α β : Type} {n0 : Nat} {Q : Nat → Nat → α → Prop} {R : Nat → β → Prop}
    {x : M α} {f : α → M β} (hx : InvS lenv Q x)
    (hf : ∀ n1 a, n0 ≤ n1 → Q n0 n1 a → InvSAt lenv n1 R (f a)) : InvSAt lenv n0 R (x >>= f) := by
  intro st b st'' e h hs
  obtain ⟨a, st', h1, h2⟩ := runM_bind_ok.mp h
  obtain ⟨l1, hs', ha⟩ := hx.run _ _ _ h1 hs
  rw [e] at l1 ha
  obtain ⟨l2, hs'', hb⟩ := hf _ a l1 ha st' b st'' rfl h2 hs'
  exact ⟨Nat.le_trans l1 l2, hs'', hb⟩

theorem InvSAt.pure {α : Type} {n0 : Nat} {Q : Nat → α → Prop} {a : α} (h : Q n0 a) :
    InvSAt lenv n0 Q (Pure.pure a : M α) := by
  intro st b st' e hr hs
  obtain ⟨rfl, rfl⟩ := runM_pure_ok.mp hr
  exact ⟨e ▸ Nat.le_refl _, hs, e ▸ h⟩

theorem InvSAt.throw' {α : Type} {n0 : Nat} {Q : Nat → α → Prop} (e : PassBError) :
    InvSAt lenv n0 Q (MonadExceptOf.throw e : M α) := fun _ _ _ _ h => by cases h

theorem InvSAt.throw {α : Type} {n0 : Nat} {Q : Nat → α → Prop} (e : PassBError) :
    InvSAt lenv n0 Q (MonadExcept.throw e : M α) := fun _ _ _ _ h => by cases h

theorem InvSAt.mono {α : Type} {n0 : Nat} {Q Q' : Nat → α → Prop} {x : M α}
    (hx : InvSAt lenv n0 Q x) (h : ∀ n1 a, n0 ≤ n1 → Q n1 a → Q' n1 a) : InvSAt lenv n0 Q' x :=
  fun st a st' e hr hs => let r := hx st a st' e hr hs; ⟨r.1, r.2.1, h _ a r.1 r.2.2⟩

theorem DeclS.mkDecl {f : Name} {ps : List FVarId} {b : Code .impure} (h : srcB [] b = true) :
    DeclS (mkDecl f ps b) := h

theorem old_of_inRange {n0 n1 n : Nat} {y : FVarId} (h : InRange n0 n1 y) (hn : n1 ≤ n) : Old n y :=
  let ⟨m, e, _, b⟩ := h; ⟨m, e, by omega⟩

/-- The invariant of the compilation of the alternatives of a `case` on `x`. -/
abbrev QA (Γ : List FVarId) (x : FVarId) : Nat → Nat → List (Alt .impure) → Prop := fun n0 _ alts =>
  VarsIn n0 Γ → ∀ J, JOK n0 Γ J → x ∉ J → alts.all (fun a => srcB J a.getCode) = true

theorem pbVar_not_mem_vars {n0 n : Nat} {Γ : List FVarId} (hv : VarsIn n0 Γ) (hn : n0 ≤ n) :
    pbVar n ∉ Γ := by
  intro hm
  rcases hv _ hm with h | ⟨m, e, hm'⟩
  · exact deadVar_ne_pbVar n h.symm
  · rw [pbVar_inj] at e; omega

theorem Avail2.ne_fresh {n0 n2 n : Nat} {Γ : List FVarId} {y : FVarId} (h : Avail2 n0 n2 Γ y)
    (hv : VarsIn n0 Γ) (h0 : n0 ≤ n) (h2 : n2 ≤ n) : y ≠ pbVar n := by
  rintro rfl
  rcases h with h | h | ⟨m, e, _, hm⟩
  · exact pbVar_not_mem_vars hv h0 h
  · exact deadVar_ne_pbVar n h.symm
  · rw [pbVar_inj] at e; omega

/-- The code of a non-propositional `case`. -/
theorem CtxS.caseJp {b : Nat} {Γ : List FVarId} {j r x : FVarId} {alts : List (Alt .impure)}
    (hr : Avail b Γ r)
    (halts : ∀ J, JOK b Γ J → alts.all (fun a => srcB (j :: J) a.getCode) = true) :
    CtxS b Γ (fun k => .jp (.mk j `jp #[mkParam r] tobjTy k)
      (.cases ⟨`passB, tobjTy, x, alts.toArray⟩)) := by
  intro J hJ k hk
  rw [srcB_jp, srcB_cases]
  rw [show (FunDecl.mk j `jp #[mkParam r] tobjTy k).fvarId = j from rfl,
    show (FunDecl.mk j `jp #[mkParam r] tobjTy k).value = k from rfl]
  rw [halts J hJ, hk]
  simp only [PureVeir.Impure.jpParams, Bool.and_true, List.all_eq_true]
  intro p hp
  simp only [FunDecl.params, mkParam, List.mem_map] at hp
  obtain ⟨a, ha, rfl⟩ := hp
  simp at ha
  subst ha
  simpa using hr.not_mem hJ

set_option maxHeartbeats 4000000 in
mutual
theorem compileTerm_src (Γ : List FVarId) : ∀ t, InvS lenv (QT Γ) (compileTerm Γ t)
  | .box => by
    refine InvS.of_at fun n0 => ?_
    simp only [compileTerm]
    refine InvSAt.bind InvS.boxV fun n1 p h01 ⟨hc, hx⟩ => ?_
    obtain ⟨c, x⟩ := p
    exact InvSAt.pure fun hv => ⟨hc n0 Γ (Nat.le_refl _), fun y hy => by
      simp only [atomVars, List.mem_singleton] at hy; subst hy; exact .inr (.inr hx)⟩
  | .bvar i => by
    refine InvS.of_at fun n0 => ?_
    simp only [compileTerm]
    split
    · rename_i x hx
      exact InvSAt.pure fun hv => ⟨CtxS.id n0 Γ, fun y hy => by
        simp only [atomVars, List.mem_singleton] at hy; subst hy
        exact .inl (List.mem_of_getElem? hx)⟩
    · exact InvSAt.throw' _
  | .fvar _ => by
    refine InvS.of_at fun n0 => ?_
    simp only [compileTerm]; exact InvSAt.throw' _
  | .prim ⟨.primInt, _⟩ => by
    refine InvS.of_at fun n0 => ?_
    simp only [compileTerm]
    refine InvSAt.bind (InvS.bindV _) fun n1 u h01 ⟨hn, hu⟩ => ?_
    obtain ⟨c, x⟩ := u
    simp only [Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    exact InvSAt.pure fun hv => ⟨CtxS.letV (avail_fresh (Nat.le_refl _)) trivial (by simp [readsL]),
      fun y hy => by
        simp only [atomVars, List.mem_singleton] at hy; subst hy
        exact .inr (.inr ⟨n0, rfl, Nat.le_refl _, by omega⟩)⟩
  | .lambda na b => by
    refine InvS.of_at fun n0 => ?_
    simp only [compileTerm]
    split
    · refine InvSAt.bind (InvS.bindV _) fun n1 u h01 ⟨hn, hu⟩ => ?_
      obtain ⟨c, x⟩ := u
      simp only [Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      exact InvSAt.pure fun hv => ⟨CtxS.letV (avail_fresh (Nat.le_refl _)) trivial (by simp [readsL]),
        fun y hy => by
          simp only [atomVars, List.mem_singleton] at hy; subst hy
          exact .inr (.inr ⟨n0, rfl, Nat.le_refl _, by omega⟩)⟩
    · refine InvSAt.bind (InvS.lookupAll _ _) fun n1 us h01 ⟨hn1, hus⟩ => ?_
      refine InvSAt.bind (InvS.freshFun _) fun n2 f h12 hn2 => ?_
      refine InvSAt.bind (InvS.recordOrigin _ _) fun n3 _ h23 hn3 => ?_
      refine InvSAt.bind (InvS.mapM_fresh _) fun n4 ps h34 ⟨hn4, hps⟩ => ?_
      refine InvSAt.bind InvS.freshVar fun n5 x h45 ⟨hx, hn5⟩ => ?_
      refine InvSAt.bind (compileTerm_src _ b) fun n6 q h56 hq => ?_
      obtain ⟨c0, a0⟩ := q
      refine InvSAt.bind (InvS.mat c0 a0) fun n7 r h67 hr => ?_
      obtain ⟨cb, rv⟩ := r
      have hvars : VarsIn n5 (x :: liftEnv Γ.length (freeAbove Γ.length 1 b) ps) := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact .inr ⟨n4, hx, by omega⟩
        · rcases mem_liftEnv hy with hy | rfl
          · exact .inr (old_of_inRange (hps y hy) (by omega))
          · exact .inl rfl
      obtain ⟨hc0, ha0⟩ := hq hvars
      obtain ⟨hcb, -⟩ := hr n5 _ h56 hc0 (fun y hy => (ha0 y hy).avail)
      refine InvSAt.bind (InvS.emitDecl (DeclS.mkDecl (f := f) (ps := ps ++ [x])
        (hcb.nil (srcB_return_nil rv)))) fun n8 _ h78 hn8 => ?_
      refine InvSAt.bind (InvS.bindV _) fun n9 u h89 ⟨hn9, hu⟩ => ?_
      obtain ⟨cl, y⟩ := u
      simp only [Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      exact InvSAt.pure fun hv => ⟨CtxS.letV (avail_fresh (by omega)) trivial (fun z hz =>
          .inl (hus z (mem_filterMap_args hz))), fun z hz => by
        simp only [atomVars, List.mem_singleton] at hz; subst hz
        exact .inr (.inr ⟨n8, rfl, by omega, by omega⟩)⟩
  | .letIn _ b0 b1 => by
    refine InvS.of_at fun n0 => ?_
    simp only [compileTerm]
    refine InvSAt.bind (compileTerm_src Γ b0) fun n1 q h01 hq => ?_
    obtain ⟨c0, a0⟩ := q
    refine InvSAt.bind (InvS.mat c0 a0) fun n2 r h12 hr => ?_
    obtain ⟨cx, x⟩ := r
    refine InvSAt.bind (compileTerm_src (x :: Γ) b1) fun n3 p h23 hp => ?_
    obtain ⟨c1, a1⟩ := p
    exact InvSAt.pure fun hv => by
      obtain ⟨hcx, hxa⟩ := mat_after (Nat.le_refl _) h01 h12 hv hq hr
      have hvx : VarsIn n2 (x :: Γ) := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · rcases hxa with h | h | h
          · exact hv.mono (by omega) y h
          · exact .inl h
          · exact .inr (old_of_inRange h (Nat.le_refl _))
        · exact hv.mono (by omega) y hy
      obtain ⟨hc1, ha1⟩ := hp hvx
      refine ⟨(CtxS.comp hcx (CtxS.extend (L := [x]) hc1 (by omega) (by simpa using hxa.avail)) :
        CtxS n0 Γ (cx ∘ c1)), fun y hy => ?_⟩
      exact (ha1 y hy).unextend (L := [x]) (by simpa using hxa.mono (Nat.le_refl _) h23) (by omega)
  | .app f a => by
    have ihf := compileTerm_src Γ f
    have iha := compileTerm_src Γ a
    rcases app_shape f with ⟨kn, rfl⟩ | ⟨kn, a0, rfl⟩ | h
    · rw [compileTerm_app_const]; exact InvS.appConst kn iha ihf
    · rw [compileTerm_app_app_const]; exact InvS.appConst2 kn (compileTerm_src Γ a0) iha ihf
    · rw [compileTerm_app_gen Γ a h]; exact InvS.appGenK ihf iha
  | .const kn => by
    refine InvS.of_at fun n0 => ?_
    simp only [compileTerm]
    refine InvSAt.bind InvS.read fun n1 l h01 ⟨hn1, hl⟩ => ?_
    subst l
    have fin : ∀ m, n0 ≤ m → ∀ v : LetValue .impure, readsL v = [] → LetVS v →
        InvSAt lenv m (QT Γ n0) (PassB.bindV v >>= fun u => Pure.pure (u.1, Atom.var u.2)) := by
      intro n1 h01 v hr hv
      refine InvSAt.bind (InvS.bindV _) fun n2 u h12 ⟨hn2, hu⟩ => ?_
      obtain ⟨c, y⟩ := u
      simp only [Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      exact InvSAt.pure fun hvs => ⟨CtxS.letV (avail_fresh (by omega)) hv (by simp [hr]),
        fun z hz => by
          simp only [atomVars, List.mem_singleton] at hz; subst hz
          exact .inr (.inr ⟨n1, rfl, by omega, by omega⟩)⟩
    split
    · refine InvSAt.bind InvS.read fun n2 l h12 ⟨hn2, hl⟩ => ?_
      subst l
      refine InvSAt.mono (fin n2 (by omega) _ ?_ ?_) fun _ _ _ h => h
      · simp [readsL]
      · trivial
    · split
      · refine fin n1 h01 _ ?_ ?_
        · simp [readsL]
        · trivial
      · exact InvSAt.throw' _
    · exact InvSAt.throw' _
  | .construct _ _ List.nil => by
    refine InvS.of_at fun n0 => ?_
    simp only [compileTerm]
    refine InvSAt.bind (InvS.ctorArity _ _) fun n1 _ h01 hn1 => ?_
    exact InvSAt.pure fun hv => ⟨CtxS.id n0 Γ, fun y hy => by simp [atomVars] at hy⟩
  | .construct _ _ (_ :: _) => by
    refine InvS.of_at fun n0 => ?_
    simp only [compileTerm]; exact InvSAt.throw' _
  | .proj p d => by
    refine InvS.of_at fun n0 => ?_
    simp only [compileTerm]
    refine InvSAt.bind (compileTerm_src Γ d) fun n1 q h01 hq => ?_
    obtain ⟨c0, a0⟩ := q
    refine InvSAt.bind (InvS.mat c0 a0) fun n2 r h12 hr => ?_
    obtain ⟨cd, x⟩ := r
    refine InvSAt.bind InvS.read fun n3 l h23 ⟨hn3, hl⟩ => ?_
    subst l
    split
    · refine InvSAt.bind InvS.boxV fun n4 u h34 ⟨hcb, hy⟩ => ?_
      obtain ⟨cb, y⟩ := u
      exact InvSAt.pure fun hv => by
        obtain ⟨hcd, -⟩ := mat_after (Nat.le_refl _) h01 h12 hv hq hr
        refine ⟨(CtxS.comp hcd (hcb n0 Γ (by omega)) : CtxS n0 Γ (cd ∘ cb)), fun z hz => ?_⟩
        simp only [atomVars, List.mem_singleton] at hz; subst hz
        exact .inr (.inr (hy.mono (by omega) (Nat.le_refl _)))
    · refine InvSAt.bind (InvS.bindV _) fun n4 u h34 ⟨hn4, hu⟩ => ?_
      obtain ⟨cp, y⟩ := u
      simp only [Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      exact InvSAt.pure fun hv => by
        obtain ⟨hcd, hxa⟩ := mat_after (Nat.le_refl _) h01 h12 hv hq hr
        refine ⟨(CtxS.comp hcd (CtxS.letV (v := LetValue.oproj (p.paramCount + p.fieldIdx) x)
          (avail_fresh (by omega)) trivial (fun z hz => by
          simp only [readsL, List.mem_singleton] at hz; subst hz; exact hxa.avail)) :
          CtxS n0 Γ (cd ∘ _)), fun z hz => ?_⟩
        simp only [atomVars, List.mem_singleton] at hz; subst hz
        exact .inr (.inr ⟨n3, rfl, by omega, by omega⟩)
    · exact InvSAt.throw' _
  | .case (ind, pars) d List.nil => by
    refine InvS.of_at fun n0 => ?_
    simp only [compileTerm]
    refine InvSAt.bind (compileTerm_src Γ d) fun n1 q h01 hq => ?_
    obtain ⟨c0, a0⟩ := q
    refine InvSAt.bind (InvS.mat c0 a0) fun n2 r h12 hr => ?_
    obtain ⟨cd, x⟩ := r
    refine InvSAt.bind InvS.read fun n3 l h23 ⟨hn3, hl⟩ => ?_
    subst l
    split
    · split
      · exact InvSAt.throw' _
      · exact InvSAt.pure fun hv => by
          obtain ⟨hcd, hxa⟩ := mat_after (Nat.le_refl _) h01 h12 hv hq hr
          refine ⟨(CtxS.comp hcd (fun _ _ _ _ => srcB_unreach _ _) : CtxS n0 Γ (cd ∘ _)), fun y hy => ?_⟩
          simp only [atomVars, List.mem_singleton] at hy
          subst hy
          exact .inr (.inl rfl)
    · split
      · exact InvSAt.throw' _
      · refine InvSAt.bind InvS.freshVar fun n4 j h34 ⟨hj, hn4⟩ => ?_
        refine InvSAt.bind InvS.freshVar fun n5 rv h45 ⟨hrv, hn5⟩ => ?_
        refine InvSAt.bind (compileAlts_src Γ ind pars x j 0 List.nil) fun n6 alts h56 halts => ?_
        exact InvSAt.pure fun hv => by
          obtain ⟨hcd, hxa⟩ := mat_after (Nat.le_refl _) h01 h12 hv hq hr
          refine ⟨(CtxS.comp hcd (CtxS.caseJp (j := j) (r := rv) (x := x) (alts := alts)
            (by rw [hrv]; exact avail_fresh (by omega)) fun J hJ => ?_) :
            CtxS n0 Γ (cd ∘ _)), fun y hy => ?_⟩
          · refine halts (hv.mono (by omega)) (j :: J) (fun y hy => ?_) ?_
            · rcases List.mem_cons.mp hy with rfl | hy
              · refine ⟨⟨n3, hj, by omega⟩, fun hm => ?_⟩
                rw [hj] at hm
                exact pbVar_not_mem_vars hv (by omega) hm
              · obtain ⟨⟨m, e, hm⟩, hn⟩ := hJ y hy
                exact ⟨⟨m, e, by omega⟩, hn⟩
            · intro hm
              rcases List.mem_cons.mp hm with e | hm
              · exact hxa.ne_fresh hv (by omega) (by omega) (e.trans hj)
              · exact hxa.avail.not_mem hJ hm
          · simp only [atomVars, List.mem_singleton] at hy
            subst hy
            exact .inr (.inr ⟨n4, hrv, by omega, by omega⟩)
    · exact InvSAt.throw' _
  | .case (ind, pars) d (List.cons (ns0, f) List.nil) => by
    refine InvS.of_at fun n0 => ?_
    simp only [compileTerm]
    refine InvSAt.bind (compileTerm_src Γ d) fun n1 q h01 hq => ?_
    obtain ⟨c0, a0⟩ := q
    refine InvSAt.bind (InvS.mat c0 a0) fun n2 r h12 hr => ?_
    obtain ⟨cd, x⟩ := r
    refine InvSAt.bind InvS.read fun n3 l h23 ⟨hn3, hl⟩ => ?_
    subst l
    split
    · split
      · exact InvSAt.throw' _
      · refine InvSAt.bind (InvS.boxes _) fun n4 p h34 ⟨hcb, hys⟩ => ?_
        obtain ⟨cb, ys⟩ := p
        refine InvSAt.bind (compileTerm_src (ys ++ Γ) f) fun n5 q' h45 hq' => ?_
        obtain ⟨cf, a⟩ := q'
        exact InvSAt.pure fun hv => by
          obtain ⟨hcd, hxa⟩ := mat_after (Nat.le_refl _) h01 h12 hv hq hr
          have hvy : VarsIn n4 (ys ++ Γ) := by
            intro y hy
            rcases List.mem_append.mp hy with hy | hy
            · exact .inr (old_of_inRange (hys y hy) (Nat.le_refl _))
            · exact hv.mono (by omega) y hy
          obtain ⟨hcf, haf⟩ := hq' hvy
          have hyA : ∀ y ∈ ys, Avail2 n0 n5 Γ y := fun y hy =>
            .inr (.inr ((hys y hy).mono (by omega) h45))
          refine ⟨(CtxS.comp hcd (CtxS.comp (hcb n0 Γ (by omega))
            (CtxS.extend hcf (by omega) fun y hy => (hyA y hy).avail)) : CtxS n0 Γ (cd ∘ cb ∘ cf)),
            fun y hy => (haf y hy).unextend hyA (by omega)⟩
    · split
      · exact InvSAt.throw' _
      · refine InvSAt.bind InvS.freshVar fun n4 j h34 ⟨hj, hn4⟩ => ?_
        refine InvSAt.bind InvS.freshVar fun n5 rv h45 ⟨hrv, hn5⟩ => ?_
        refine InvSAt.bind (compileAlts_src Γ ind pars x j 0 (List.cons (ns0, f) List.nil)) fun n6 alts h56 halts => ?_
        exact InvSAt.pure fun hv => by
          obtain ⟨hcd, hxa⟩ := mat_after (Nat.le_refl _) h01 h12 hv hq hr
          refine ⟨(CtxS.comp hcd (CtxS.caseJp (j := j) (r := rv) (x := x) (alts := alts)
            (by rw [hrv]; exact avail_fresh (by omega)) fun J hJ => ?_) :
            CtxS n0 Γ (cd ∘ _)), fun y hy => ?_⟩
          · refine halts (hv.mono (by omega)) (j :: J) (fun y hy => ?_) ?_
            · rcases List.mem_cons.mp hy with rfl | hy
              · refine ⟨⟨n3, hj, by omega⟩, fun hm => ?_⟩
                rw [hj] at hm
                exact pbVar_not_mem_vars hv (by omega) hm
              · obtain ⟨⟨m, e, hm⟩, hn⟩ := hJ y hy
                exact ⟨⟨m, e, by omega⟩, hn⟩
            · intro hm
              rcases List.mem_cons.mp hm with e | hm
              · exact hxa.ne_fresh hv (by omega) (by omega) (e.trans hj)
              · exact hxa.avail.not_mem hJ hm
          · simp only [atomVars, List.mem_singleton] at hy
            subst hy
            exact .inr (.inr ⟨n4, hrv, by omega, by omega⟩)
    · exact InvSAt.throw' _
  | .case (ind, pars) d (b1 :: b2 :: brs) => by
    refine InvS.of_at fun n0 => ?_
    simp only [compileTerm]
    refine InvSAt.bind (compileTerm_src Γ d) fun n1 q h01 hq => ?_
    obtain ⟨c0, a0⟩ := q
    refine InvSAt.bind (InvS.mat c0 a0) fun n2 r h12 hr => ?_
    obtain ⟨cd, x⟩ := r
    refine InvSAt.bind InvS.read fun n3 l h23 ⟨hn3, hl⟩ => ?_
    subst l
    split
    · split
      · exact InvSAt.throw' _
      · exact InvSAt.pure fun hv => by
          obtain ⟨hcd, hxa⟩ := mat_after (Nat.le_refl _) h01 h12 hv hq hr
          refine ⟨(CtxS.comp hcd (fun _ _ _ _ => srcB_unreach _ _) : CtxS n0 Γ (cd ∘ _)), fun y hy => ?_⟩
          simp only [atomVars, List.mem_singleton] at hy
          subst hy
          exact .inr (.inl rfl)
    · split
      · exact InvSAt.throw' _
      · refine InvSAt.bind InvS.freshVar fun n4 j h34 ⟨hj, hn4⟩ => ?_
        refine InvSAt.bind InvS.freshVar fun n5 rv h45 ⟨hrv, hn5⟩ => ?_
        refine InvSAt.bind (compileAlts_src Γ ind pars x j 0 (b1 :: b2 :: brs)) fun n6 alts h56 halts => ?_
        exact InvSAt.pure fun hv => by
          obtain ⟨hcd, hxa⟩ := mat_after (Nat.le_refl _) h01 h12 hv hq hr
          refine ⟨(CtxS.comp hcd (CtxS.caseJp (j := j) (r := rv) (x := x) (alts := alts)
            (by rw [hrv]; exact avail_fresh (by omega)) fun J hJ => ?_) :
            CtxS n0 Γ (cd ∘ _)), fun y hy => ?_⟩
          · refine halts (hv.mono (by omega)) (j :: J) (fun y hy => ?_) ?_
            · rcases List.mem_cons.mp hy with rfl | hy
              · refine ⟨⟨n3, hj, by omega⟩, fun hm => ?_⟩
                rw [hj] at hm
                exact pbVar_not_mem_vars hv (by omega) hm
              · obtain ⟨⟨m, e, hm⟩, hn⟩ := hJ y hy
                exact ⟨⟨m, e, by omega⟩, hn⟩
            · intro hm
              rcases List.mem_cons.mp hm with e | hm
              · exact hxa.ne_fresh hv (by omega) (by omega) (e.trans hj)
              · exact hxa.avail.not_mem hJ hm
          · simp only [atomVars, List.mem_singleton] at hy
            subst hy
            exact .inr (.inr ⟨n4, hrv, by omega, by omega⟩)
    · exact InvSAt.throw' _
  | .fix defs idx => by
    refine InvS.of_at fun n0 => ?_
    simp only [compileTerm]
    refine InvSAt.bind (InvS.lookupAll _ _) fun n1 us h01 ⟨hn1, hus⟩ => ?_
    refine InvSAt.bind (InvS.mapM_same (fun _ => InvS.freshFun _) _) fun n2 fs h12 hn2 => ?_
    refine InvSAt.bind (InvS.forIn (fun _ _ => InvS.bind (InvS.recordOrigin _ _)
      fun _ _ _ _ _ => InvS.pure fun _ _ => trivial) _ _) fun n3 _ h23 _ => ?_
    refine InvSAt.bind (compileFix_src (Γ.length) (freeAboveD Γ.length defs.length defs) fs 0 defs)
      fun n4 _ h34 _ => ?_
    split
    · refine InvSAt.bind (InvS.bindV _) fun n5 u h45 ⟨hn5, hu⟩ => ?_
      obtain ⟨c, y⟩ := u
      simp only [Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      exact InvSAt.pure fun hv => ⟨CtxS.letV (avail_fresh (by omega)) trivial (fun z hz =>
          .inl (hus z (mem_filterMap_args hz))), fun z hz => by
        simp only [atomVars, List.mem_singleton] at hz; subst hz
        exact .inr (.inr ⟨n4, rfl, by omega, by omega⟩)⟩
    · exact InvSAt.throw' _
termination_by t => sizeOf t

theorem compileAlts_src (Γ : List FVarId) (ind : InductiveId) (pars : Nat) (x j : FVarId) (c : Nat) :
    ∀ brs, InvS lenv (QA Γ x) (compileAlts Γ ind pars x j c brs)
  | [] => by simp only [compileAlts]; exact InvS.pure fun _ _ _ _ _ => rfl
  | (ns, t) :: brs => by
    refine InvS.of_at fun n0 => ?_
    simp only [compileAlts]
    refine InvSAt.bind (InvS.mapM_fresh _) fun n1 ys h01 ⟨hn1, hys⟩ => ?_
    refine InvSAt.bind (compileTerm_src (ys.reverse ++ Γ) t) fun n2 q h12 hq => ?_
    obtain ⟨c0, a0⟩ := q
    refine InvSAt.bind (InvS.mat c0 a0) fun n3 r h23 hr => ?_
    obtain ⟨ct, rv⟩ := r
    refine InvSAt.bind (compileAlts_src Γ ind pars x j (c + 1) brs) fun n4 rest h34 hrest => ?_
    exact InvSAt.pure fun hv J hJ hx => by
      have hvy : VarsIn n1 (ys.reverse ++ Γ) := by
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact .inr (old_of_inRange (hys y (List.mem_reverse.mp hy)) (Nat.le_refl _))
        · exact hv.mono h01 y hy
      obtain ⟨hct, hrv⟩ := mat_after (Nat.le_refl _) h12 h23 hvy hq hr
      have hJ' : JOK n1 (ys.reverse ++ Γ) J := fun y hy => by
        obtain ⟨⟨m, e, hm⟩, hn⟩ := hJ y hy
        refine ⟨⟨m, e, by omega⟩, fun hm' => ?_⟩
        rcases List.mem_append.mp hm' with hm' | hm'
        · obtain ⟨m', e', h1, -⟩ := hys y (List.mem_reverse.mp hm')
          rw [e, pbVar_inj] at e'; omega
        · exact hn hm'
      simp only [List.all_cons, Bool.and_eq_true, Alt.getCode]
      refine ⟨CtxS.projs pars x J hx _ (fun p hp => ?_) _ (hct J hJ' _ ?_),
        hrest (hv.mono (by omega)) J (hJ.mono (by omega)) hx⟩
      · obtain ⟨i, y⟩ := p
        have : y ∈ ys := (List.of_mem_zip hp).2
        obtain ⟨m', e', h1, -⟩ := hys y this
        intro hm
        obtain ⟨⟨m, e, hm⟩, -⟩ := hJ y hm
        rw [e, pbVar_inj] at e'; omega
      · rw [srcB_jmp]
        refine argsB_of fun z hz => ?_
        simp only [List.mem_singleton, Arg.fvar.injEq] at hz
        subst hz
        exact hrv.avail.not_mem hJ'
termination_by brs => sizeOf brs

theorem compileFix_src (n : Nat) (fvs : List Nat) (fs : List Name) (i : Nat) :
    ∀ defs, InvS lenv (fun _ _ _ => True) (compileFix n fvs fs i defs)
  | [] => by simp only [compileFix]; exact InvS.pure fun _ => trivial
  | ⟨na, b, ra⟩ :: ds => by
    have ihr := compileFix_src n fvs fs (i + 1) ds
    cases b
    case lambda nb bb =>
      refine InvS.of_at fun n0 => ?_
      simp only [compileFix]
      refine InvSAt.bind (InvS.fixPrelude n fvs fs) fun n1 p h01 ⟨hcv, hvars⟩ => ?_
      obtain ⟨qs, x, cv, Γ'⟩ := p
      refine InvSAt.bind (compileTerm_src (x :: Γ') bb) fun n2 q h12 hq => ?_
      obtain ⟨c0, a0⟩ := q
      refine InvSAt.bind (InvS.mat c0 a0) fun n3 r h23 hr => ?_
      obtain ⟨cb, rv⟩ := r
      obtain ⟨hc0, ha0⟩ := hq hvars
      obtain ⟨hcb, -⟩ := hr n1 _ h12 hc0 (fun y hy => (ha0 y hy).avail)
      exact InvSAt.bind (InvS.emitDecl (DeclS.mkDecl (hcv _ (hcb.nil (srcB_return_nil rv)))))
        fun _ _ _ _ => InvSAt.mono (InvSAt.of ihr) fun _ _ _ _ => trivial
    all_goals
      refine InvS.of_at fun n0 => ?_
      simp only [compileFix]
      refine InvSAt.bind (InvS.fixPrelude n fvs fs) fun n1 p h01 ⟨hcv, hvars⟩ => ?_
      obtain ⟨qs, x, cv, Γ'⟩ := p
      have hvars' : VarsIn n1 Γ' := fun y hy => hvars y (List.mem_cons_of_mem _ hy)
      refine InvSAt.bind (compileTerm_src Γ' _) fun n2 q h12 hq => ?_
      obtain ⟨c0, a0⟩ := q
      refine InvSAt.bind (InvS.mat c0 a0) fun n3 r h23 hr => ?_
      obtain ⟨cb, v⟩ := r
      obtain ⟨hc0, ha0⟩ := hq hvars'
      obtain ⟨hcb, -⟩ := hr n1 _ h12 hc0 (fun y hy => (ha0 y hy).avail)
      refine InvSAt.bind (InvS.bindV _) fun n4 u h34 ⟨hn4, hu⟩ => ?_
      obtain ⟨ca, rv⟩ := u
      simp only [Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      have hca : srcB [] (PassB.letV (pbVar n3) (.fvar v (args [x])) (.return (pbVar n3))) = true := by
        rw [PassB.letV, srcB_let, srcB_return]
        simp [letB, argsB, argB]
        intro i h
        split <;> rfl
      exact InvSAt.bind (InvS.emitDecl (DeclS.mkDecl (hcv _ (hcb.nil hca))))
        fun _ _ _ _ => InvSAt.mono (InvSAt.of ihr) fun _ _ _ _ => trivial
termination_by defs => sizeOf defs
end

/-! ## The program -/

theorem InvS.boxDecl : InvS lenv (fun _ _ d => DeclS d) PassB.boxDecl := by
  unfold PassB.boxDecl
  refine InvS.bind InvS.freshVar fun n0 n1 x _ _ => ?_
  refine InvS.bind (InvS.bindV _) fun m n2 u _ ⟨_, hu⟩ => ?_
  obtain ⟨c, y⟩ := u
  simp only [Prod.mk.injEq] at hu
  obtain ⟨rfl, rfl⟩ := hu
  refine InvS.pure fun n _ _ => DeclS.mkDecl ?_
  rw [PassB.letV, srcB_let, srcB_return]
  simp [letB, argsB]

theorem InvS.wrapDecl (ind : InductiveId) (c : Nat) :
    InvS lenv (fun _ _ d => DeclS d) (PassB.wrapDecl ind c) := by
  unfold PassB.wrapDecl
  refine InvS.bind (InvS.ctorArity _ _) fun n0 n1 ar _ _ => ?_
  refine InvS.bind (InvS.mapM_fresh _) fun m1 n2 ps _ _ => ?_
  refine InvS.bind (InvS.bindV _) fun m2 n3 u _ ⟨_, hu⟩ => ?_
  obtain ⟨cc, y⟩ := u
  simp only [Prod.mk.injEq] at hu
  obtain ⟨rfl, rfl⟩ := hu
  refine InvS.bind InvS.read fun m3 n4 l _ _ => ?_
  refine InvS.pure fun n _ _ _ _ => DeclS.mkDecl ?_
  rw [PassB.letV, srcB_let, srcB_return]
  simp [letB, argsB, argB]
  intro i h
  split <;> rfl

theorem compileProgramM_src (t : LBTerm) : InvS lenv (fun _ _ _ => True) (compileProgramM t) := by
  unfold compileProgramM
  refine InvS.bind InvS.read fun n0 n1 l _ ⟨_, hl⟩ => ?_
  subst l
  refine InvS.bind (InvS.forIn (fun kn _ => ?_) _ _) fun n2 n3 _ _ _ => ?_
  · split
    · rename_i b _
      refine InvS.of_at fun m0 => ?_
      refine InvSAt.bind (compileTerm_src List.nil b) fun m1 q h01 hq => ?_
      obtain ⟨c0, a0⟩ := q
      refine InvSAt.bind (InvS.mat c0 a0) fun m2 r h12 hr => ?_
      obtain ⟨c, x⟩ := r
      obtain ⟨hc0, ha0⟩ := hq (fun _ h => by cases h)
      obtain ⟨hc, -⟩ := hr m0 _ h01 hc0 (fun y hy => (ha0 y hy).avail)
      exact InvSAt.bind (InvS.emitDecl (DeclS.mkDecl (hc.nil (srcB_return_nil x))))
        fun _ _ _ _ => InvSAt.pure trivial
    · split
      · exact InvS.bind (InvS.throw' (Q := fun _ _ (_ : PUnit) => True) _)
          fun _ _ _ _ _ => InvS.pure fun _ _ => trivial
      · exact InvS.pure fun _ => trivial
    · exact InvS.throw' _
  · refine InvS.of_at fun m0 => ?_
    refine InvSAt.bind (compileTerm_src List.nil t) fun m1 q h01 hq => ?_
    obtain ⟨c0, a0⟩ := q
    refine InvSAt.bind (InvS.mat c0 a0) fun m2 r h12 hr => ?_
    obtain ⟨c, x⟩ := r
    obtain ⟨hc0, ha0⟩ := hq (fun _ h => by cases h)
    obtain ⟨hc, -⟩ := hr m0 _ h01 hc0 (fun y hy => (ha0 y hy).avail)
    refine InvSAt.bind (InvS.emitDecl (DeclS.mkDecl (hc.nil (srcB_return_nil x))))
      fun m3 _ _ _ => ?_
    refine InvSAt.bind InvS.boxDecl fun m4 d _ hd => InvSAt.bind (InvS.emitDecl hd) fun m5 _ _ _ => ?_
    refine InvSAt.mono (InvSAt.of (Q := fun _ _ _ => True) (InvS.bind (InvS.forIn (fun p _ => ?_) _ _)
      fun _ _ _ _ _ => InvS.pure fun _ _ => trivial)) fun _ _ _ _ _ _ => trivial
    obtain ⟨kn, d⟩ := p
    dsimp only
    split
    · refine InvS.bind (InvS.forIn (fun q _ => ?_) _ _) fun _ _ _ _ _ => InvS.pure fun _ _ => trivial
      obtain ⟨oib, j⟩ := q
      dsimp only
      refine InvS.bind (InvS.forIn (fun c _ => ?_) _ _) fun _ _ _ _ _ => InvS.pure fun _ _ => trivial
      refine InvS.bind (InvS.ctorArity _ _) fun _ _ _ _ _ => ?_
      split
      · exact InvS.bind (InvS.wrapDecl _ _) fun _ _ d _ hd => InvS.bind (InvS.emitDecl hd)
          fun _ _ _ _ _ => InvS.pure fun _ _ _ _ => trivial
      · exact InvS.pure fun _ _ => trivial
    · exact InvS.pure fun _ => trivial

/-! ## The translation `wrapDs` -/

theorem srcB_cases_arr (J : List FVarId) (cs : Cases .impure) :
    srcB J (.cases cs) = cs.alts.toList.all (fun a => srcB J a.getCode) := by
  rw [srcB]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have := h ⟨j, by simpa using hj⟩
    simpa using this
  · intro h j
    exact h _ (by simp)

theorem wrapAl_eq : ∀ l : List (Alt .impure), wrapAl l = l.map wrapA
  | [] => rfl
  | a :: l => by rw [wrapAl, wrapAl_eq l]; rfl

theorem getCode_wrapA (a : Alt .impure) : (wrapA a).getCode = wrapC a.getCode := by
  cases a <;> rfl

theorem letB_wrapLV (J : List FVarId) (v : LetValue .impure) : letB J (wrapLV v) = letB J v := by
  cases v <;> rfl

theorem srcB_wrapC : ∀ (N : Nat) (c : Code .impure), sizeOf c < N →
    ∀ J, srcB J (wrapC c) = srcB J c
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, c, hN, J => by
    cases c with
    | «let» d k =>
      rw [wrapC, srcB_let, srcB_let, letB_wrapLV,
        srcB_wrapC N k (by simp only [Code.let.sizeOf_spec] at hN; omega)]
    | jp d k =>
      obtain ⟨x, n, ps, t, v⟩ := d
      rw [wrapC, srcB_jp, srcB_jp]
      have h1 := srcB_wrapC N k (by simp only [Code.jp.sizeOf_spec] at hN; omega)
      have h2 := srcB_wrapC N v (by
        simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hN; omega)
      rw [show (FunDecl.mk x n ps t (wrapC v)).value = wrapC v from rfl,
        show (FunDecl.mk x n ps t v).value = v from rfl,
        show (FunDecl.mk x n ps t (wrapC v)).fvarId = x from rfl,
        show (FunDecl.mk x n ps t v).fvarId = x from rfl,
        show PureVeir.Impure.jpParams (FunDecl.mk x n ps t (wrapC v)) =
          PureVeir.Impure.jpParams (FunDecl.mk x n ps t v) from rfl, h1, h2]
    | cases cs =>
      obtain ⟨tn, rt, d, ⟨l⟩⟩ := cs
      rw [wrapC, wrapAs, srcB_cases_arr, srcB_cases_arr]
      show (wrapAl l).all (fun a => srcB J a.getCode) = l.all (fun a => srcB J a.getCode)
      have IH : ∀ a ∈ l, srcB J (wrapC a.getCode) = srcB J a.getCode := by
        intro a ha
        apply srcB_wrapC N
        have h1 := Array.sizeOf_lt_of_mem (as := ⟨l⟩) (a := a) (by simpa using ha)
        have h2 := PureVeir.Compiler.Alt.sizeOf_getCode_lt a
        simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hN
        omega
      rw [wrapAl_eq, List.all_map]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, Function.comp_apply, getCode_wrapA]
      exact ⟨fun h a ha => (IH a ha) ▸ h a ha, fun h a ha => (IH a ha).symm ▸ h a ha⟩
    | sset x i off y ty k h =>
      rw [wrapC]
      rw [srcB, srcB]
      exact srcB_wrapC N k (by simp only [Code.sset.sizeOf_spec] at hN; omega) J
    | uset x i y k h =>
      rw [wrapC]
      rw [srcB, srcB]
      exact srcB_wrapC N k (by simp only [Code.uset.sizeOf_spec] at hN; omega) J
    | _ => rfl

theorem srcB_wrapper (g : Name) (hg : g ∈ goodW) :
    (match (wrapper g).value with | .code b => srcB [] b | .extern _ => true) = true := by
  revert g; decide +kernel

/-- **Pass B's output passes `srcProgB`**, for every program that pass B compiles. -/
theorem srcProgB_passBOut {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hout : passBOut lenv t = .ok out) : srcProgB (wrapDs out.decls) = true := by
  obtain ⟨s, hrun, rfl⟩ := passBOut_inv hout
  have hst : StS s := ((compileProgramM_src t).run _ _ _ hrun (fun d hd => by simp at hd)).2.1
  simp only [srcProgB, wrapDs, List.all_append, List.all_map, Bool.and_eq_true, List.all_eq_true,
    Function.comp_apply]
  refine ⟨fun d hd => ?_, fun g hg => srcB_wrapper g hg⟩
  have hd' := hst d hd
  unfold DeclS at hd'
  simp only [E2E.NatW.wrapDecl]
  split at hd'
  · rename_i b hb
    rw [hb]
    simp only
    rw [srcB_wrapC _ b (Nat.lt_succ_self _)]
    exact hd'
  · rename_i e he
    rw [he]

/-! ## The second corrected invariant reduced to two conjuncts -/

/-- The open part of the second corrected invariant after `wcheck`, `sigBP`, `arB` and
`srcProgB`: the emitter's fragment and the names. -/
def B_wf_rest4_statement : Prop :=
  ∀ (p : Pipeline.Spec.LProg) (out : PassBOut), WfLBE2 p → passBOut p.1 p.2 = .ok out →
    PureVeir.Proof.InFragment (rtOfP (wrapDs out.decls) (EmitRelN.widthsN out.decls))
        (IProg.ofDeclsP (wrapDs out.decls)) (wrapDs out.decls) = true ∧
      namesP2 (wrapDs out.decls) = true

/-- **The second corrected invariant from its two open conjuncts.** -/
theorem B_wf_corrected2_of_rest4 (H : B_wf_rest4_statement) : B_wf_corrected2_statement :=
  B_wf_corrected2_of_rest3 fun p out hp ho =>
    let ⟨h1, h3⟩ := H p out hp ho
    ⟨h1, srcProgB_passBOut ho, h3⟩

/-- Pass B as a pass with invariants (`pre := WfLBE2`, `post := WfPure`) from the two open
conjuncts. -/
def passBPassR4 (H : B_wf_rest4_statement) : PassI LBoxN PureN :=
  passBPassE2 (B_wf_corrected2_of_rest4 H)

end LcnfProof.PassB.N.WfB
