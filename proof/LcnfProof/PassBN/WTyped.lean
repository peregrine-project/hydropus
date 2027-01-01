import LcnfProof.PassBN.WScope

/-!
# Typed scoping of the variables that pass B's code reads

`chk` reads every variable at the type `obj`, except the scrutinee of a `case` on `UInt8`, which
it reads at `u 8` (the scalar that `boolConv` turns into `Bool`). `readsT c` lists the reads of `c`
with these types; `ctxList c` lists the binders with their types. In every declaration that pass B
emits, every typed read `(y, τ)` is a parameter at `obj` or a binder of the body at `τ`
(`scopeT_passBOut`); with freshness (`WFresh.lean`), `declCtx` gives `y` the type `τ`
(`declCtx_readsT_passBOut`). The proof is that of `WScope.lean` with the reads typed: the
`UInt8` binder of `letU8` is handed over at `u 8` and read only by `boolConv`'s `case`.

Counterpart: CertiRocq's `closed` invariant (`LambdaANF/toplevel_theorems.v`), with types.
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N

namespace LcnfProof.PassB.N.WfB.Typed

open LcnfProof.PassB.N.WfB.Fresh (flatMap_finRange_toArray rtyOf_tobjTy readsL_args_fap
  readsL_args_pap readsL_args_ctor readsL_fvar rtyOf_u8 params_mkDecl envA_lift EnvA EnvB)

/-! ## Typed reads -/

/-- The type at which a `case` reads its scrutinee. -/
def scrTy (tn : Name) : RTy := if tn == ``UInt8 then .u 8 else .obj

theorem scrTy_passB : scrTy `passB = .obj := by decide

/-- The variables that `c` reads, with the type at which `chk` reads them. -/
def readsT : Code .impure → List (FVarId × RTy)
  | .let d k => (readsL d.value).map (·, RTy.obj) ++ readsT k
  | .jp d k => readsT d.value ++ readsT k
  | .cases cs => (cs.discr, scrTy cs.typeName) ::
      (List.finRange cs.alts.size).flatMap fun j => readsT cs.alts[j].getCode
  | .jmp _ args => (args.toList.filterMap fun a => match a with | .fvar x => some x | _ => none).map
      (·, RTy.obj)
  | .return x => [(x, .obj)]
  | .sset x _ _ y _ k _ => (x, .obj) :: (y, .obj) :: readsT k
  | .uset x _ y k _ => (x, .obj) :: (y, .obj) :: readsT k
  | .inc x _ _ _ k _ => (x, .obj) :: readsT k
  | .dec x _ _ _ _ k _ => (x, .obj) :: readsT k
  | _ => []
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (apply sizeOf_alt_lt)

theorem readsT_let (d : LetDecl .impure) (k : Code .impure) :
    readsT (.let d k) = (readsL d.value).map (·, RTy.obj) ++ readsT k := by rw [readsT]

theorem readsT_jp (d : FunDecl .impure) (k : Code .impure) :
    readsT (.jp d k) = readsT d.value ++ readsT k := by rw [readsT]

theorem readsT_return (x : FVarId) : readsT (.return x) = [(x, .obj)] := by rw [readsT]

theorem readsT_unreach (t : Lean.Expr) : readsT (.unreach t) = [] := by simp [readsT]

theorem readsT_jmp (j : FVarId) (xs : List FVarId) :
    readsT (.jmp j (args xs)) = xs.map (·, RTy.obj) := by
  rw [readsT]
  simp only [args, List.toList_toArray, List.filterMap_map]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih => simp

theorem readsT_cases (tn : Name) (rt : Lean.Expr) (x : FVarId) (alts : List (Alt .impure)) :
    readsT (.cases ⟨tn, rt, x, alts.toArray⟩) =
      (x, scrTy tn) :: alts.flatMap (fun a => readsT a.getCode) := by
  rw [readsT]
  exact congrArg _ (flatMap_finRange_toArray alts (fun a => readsT a.getCode))

theorem ctxList_letV (x : FVarId) (v : LetValue .impure) (k : Code .impure) :
    ctxList (PassB.letV x v k) = (x, .obj) :: ctxList k := by
  rw [PassB.letV, ctxList]
  rfl

theorem ctxList_letU8 (x : FVarId) (v : LetValue .impure) (k : Code .impure) :
    ctxList (N.letU8 x v k) = (x, .u 8) :: ctxList k := by
  rw [N.letU8, ctxList]
  simp only [rtyOf_u8]
  rfl

theorem ctxList_jp1 (j r : FVarId) (k c : Code .impure) :
    ctxList (.jp (.mk j `jp #[mkParam r] tobjTy k) c) = (r, .obj) :: (ctxList k ++ ctxList c) := by
  rw [ctxList]
  simp [FunDecl.params, mkParam, rtyOf_tobjTy, FunDecl.value]

theorem ctxList_cases (tn : Name) (rt : Lean.Expr) (x : FVarId) (alts : List (Alt .impure)) :
    ctxList (.cases ⟨tn, rt, x, alts.toArray⟩) = alts.flatMap (fun a => ctxList a.getCode) := by
  rw [ctxList]
  exact flatMap_finRange_toArray alts (fun a => ctxList a.getCode)

/-- The reads of a `let` value at `obj`. -/
abbrev readsLT (v : LetValue .impure) : List (FVarId × RTy) := (readsL v).map (·, RTy.obj)

/-- Variables handed over at `obj`. -/
abbrev objs (xs : List FVarId) : List (FVarId × RTy) := xs.map (·, RTy.obj)


/-! ## Contexts -/

/-- A context reads, beyond its binders and those of the continuation, only typed variables of
`A`, when the continuation reads only its own binders, the handed-over `L` and typed variables of
a set `S ⊇ A`. -/
def CtxR (A : FVarId × RTy → Prop) (c : Ctx) (L : List (FVarId × RTy)) : Prop :=
  ∀ S : FVarId × RTy → Prop, (∀ y, A y → S y) → ∀ k,
    (∀ y ∈ readsT k, S y ∨ y ∈ ctxList k ∨ y ∈ L) → ∀ y ∈ readsT (c k), S y ∨ y ∈ ctxList (c k)

theorem CtxR.id_of {A : FVarId × RTy → Prop} {L : List (FVarId × RTy)} (h : ∀ y ∈ L, A y) :
    CtxR A _root_.id L := by
  intro S hS k hk y hy
  rcases hk y hy with h' | h' | h'
  · exact Or.inl h'
  · exact Or.inr h'
  · exact Or.inl (hS y (h y h'))

theorem CtxR.mono {A A' : FVarId × RTy → Prop} {c : Ctx} {L : List (FVarId × RTy)} (h : CtxR A c L)
    (hA : ∀ y, A y → A' y) : CtxR A' c L :=
  fun S hS => h S fun y hy => hS y (hA y hy)

theorem CtxR.comp {A : FVarId × RTy → Prop} {c c' : Ctx} {L L' : List (FVarId × RTy)}
    (h : CtxR A c L) (h' : CtxR (fun y => A y ∨ y ∈ L) c' L') : CtxR A (c ∘ c') L' := by
  intro S hS k hk y hy
  have hk' : ∀ w ∈ readsT k, (S w ∨ w ∈ L) ∨ w ∈ ctxList k ∨ w ∈ L' := by
    intro w hw
    rcases hk w hw with h2 | h2 | h2
    · exact .inl (.inl h2)
    · exact .inr (.inl h2)
    · exact .inr (.inr h2)
  refine h S hS (c' k) (fun z hz => ?_) y hy
  rcases h' (fun y => S y ∨ y ∈ L) (fun y hy => hy.imp (hS y) _root_.id) k hk' z hz with
    (h1 | h1) | h1
  · exact .inl h1
  · exact .inr (.inr h1)
  · exact .inr (.inl h1)

theorem CtxR.hand {A : FVarId × RTy → Prop} {c : Ctx} {L L' : List (FVarId × RTy)} (h : CtxR A c L)
    (hL : ∀ y ∈ L', y ∈ L ∨ A y) : CtxR A c L' := by
  intro S hS k hk y hy
  refine h S hS k (fun z hz => ?_) y hy
  rcases hk z hz with h1 | h1 | h1
  · exact .inl h1
  · exact .inr (.inl h1)
  · rcases hL z h1 with h2 | h2
    · exact .inr (.inr h2)
    · exact .inl (hS z h2)

/-- A `let` of `x` at `obj` whose value reads variables of `A` at `obj`; it hands `x` over. -/
theorem CtxR.letV {A : FVarId × RTy → Prop} {x : FVarId} {v : LetValue .impure}
    (hv : ∀ y ∈ readsL v, A (y, .obj)) :
    CtxR A (PassB.letV x v) ([(x, .obj)] : List (FVarId × RTy)) := by
  intro S hS k hk y hy
  rw [PassB.letV, readsT_let] at hy
  rw [show ctxList (PassB.letV x v k) = (x, .obj) :: ctxList k from ctxList_letV x v k]
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact .inl (hS _ (hv z hz))
  · rcases hk y hy with h | h | h
    · exact .inl h
    · exact .inr (List.mem_cons_of_mem _ h)
    · simp only [List.mem_singleton] at h
      subst h
      exact .inr List.mem_cons_self

/-- The `UInt8` binder of a builtin call: handed over at `u 8`. -/
theorem CtxR.letU8 {A : FVarId × RTy → Prop} {x : FVarId} {v : LetValue .impure}
    (hv : ∀ y ∈ readsL v, A (y, .obj)) :
    CtxR A (N.letU8 x v) ([(x, .u 8)] : List (FVarId × RTy)) := by
  intro S hS k hk y hy
  rw [N.letU8, readsT_let] at hy
  rw [ctxList_letU8]
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact .inl (hS _ (hv z hz))
  · rcases hk y hy with h | h | h
    · exact .inl h
    · exact .inr (List.mem_cons_of_mem _ h)
    · simp only [List.mem_singleton] at h
      subst h
      exact .inr List.mem_cons_self

theorem CtxR.unreach (A : FVarId × RTy → Prop) (L : List (FVarId × RTy)) :
    CtxR A (fun _ => Code.unreach tobjTy) L := by
  intro S _ k _ y hy
  rw [readsT_unreach] at hy
  cases hy

/-- A join point of one parameter `r` around a `case` on `x` (read at `scrTy tn`) whose
alternatives read only variables of `A` and their own binders. -/
theorem CtxR.caseJp {A : FVarId × RTy → Prop} {j r x : FVarId} {tn : Name}
    {alts : List (Alt .impure)} (hx : A (x, scrTy tn))
    (halts : ∀ a ∈ alts, ∀ y ∈ readsT a.getCode, A y ∨ y ∈ ctxList a.getCode) :
    CtxR A (fun k => .jp (.mk j `jp #[mkParam r] tobjTy k) (.cases ⟨tn, tobjTy, x, alts.toArray⟩))
      ([(r, .obj)] : List (FVarId × RTy)) := by
  intro S hS k hk y hy
  rw [readsT_jp, readsT_cases] at hy
  rw [show (FunDecl.mk j `jp #[mkParam r] tobjTy k).value = k from rfl] at hy
  rw [ctxList_jp1, ctxList_cases]
  rcases List.mem_append.mp hy with hy | hy
  · rcases hk y hy with h | h | h
    · exact .inl h
    · exact .inr (List.mem_cons_of_mem _ (List.mem_append_left _ h))
    · simp only [List.mem_singleton] at h
      subst h
      exact .inr List.mem_cons_self
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact .inl (hS _ hx)
    · obtain ⟨a, ha, hy⟩ := List.mem_flatMap.mp hy
      rcases halts a ha y hy with h | h
      · exact .inl (hS y h)
      · exact .inr (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨a, ha, h⟩)))

/-! ## The invariant of an action -/

/-- A declaration reads its parameters at `obj` and the binders of its body at their types. -/
def DeclR (d : Decl .impure) : Prop :=
  match d.value with
  | .code b => ∀ y ∈ readsT b, (y.1 ∈ d.params.toList.map (·.fvarId) ∧ y.2 = .obj) ∨ y ∈ ctxList b
  | .extern _ => True

/-- The parameters `ps` at `obj`. -/
def ParA (ps : List FVarId) (y : FVarId × RTy) : Prop := y.1 ∈ ps ∧ y.2 = .obj

theorem DeclR.mkDecl {f : Name} {ps : List FVarId} {b : Code .impure}
    (h : ∀ y ∈ readsT b, ParA ps y ∨ y ∈ ctxList b) : DeclR (PassB.mkDecl f ps b) := by
  unfold DeclR
  rw [show (PassB.mkDecl f ps b).value = .code b from rfl, params_mkDecl]
  exact h

/-- The body `c k` of a declaration with parameters `ps`, from a context that reads only `ps`. -/
theorem DeclR.of_ctx {f : Name} {ps : List FVarId} {c : Ctx} {r : FVarId}
    (h : CtxR (ParA ps) c ([(r, .obj)] : List (FVarId × RTy))) :
    DeclR (PassB.mkDecl f ps (c (.return r))) := by
  refine DeclR.mkDecl fun y hy => ?_
  refine h (ParA ps) (fun _ h => h) (.return r) (fun z hz => ?_) y hy
  rw [readsT_return] at hz
  exact .inr (.inr hz)

/-- The declarations of the state read only their parameters and binders. -/
def StR (st : St) : Prop := ∀ d ∈ st.decls.toList, DeclR d

/-- A successful run of `x` keeps `StR` and returns a result satisfying `Q`. -/
structure InvR {α : Type} (lenv : GlobalDeclarations) (Q : α → Prop) (x : M α) : Prop where
  run : ∀ st a st', runM x lenv st = .ok (a, st') → StR st → StR st' ∧ Q a

variable {lenv : GlobalDeclarations}

theorem InvR.bind {α β : Type} {Q : α → Prop} {R : β → Prop} {x : M α} {f : α → M β}
    (hx : InvR lenv Q x) (hf : ∀ a, Q a → InvR lenv R (f a)) : InvR lenv R (x >>= f) := by
  refine ⟨fun st b st'' h hs => ?_⟩
  obtain ⟨a, st', h1, h2⟩ := runM_bind_ok.mp h
  obtain ⟨hs', ha⟩ := hx.run _ _ _ h1 hs
  exact (hf a ha).run _ _ _ h2 hs'

theorem InvR.pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : InvR lenv Q (Pure.pure a : M α) := by
  refine ⟨fun st b st' hr hs => ?_⟩
  obtain ⟨rfl, rfl⟩ := runM_pure_ok.mp hr
  exact ⟨hs, h⟩

theorem InvR.mono {α : Type} {Q Q' : α → Prop} {x : M α} (hx : InvR lenv Q x)
    (h : ∀ a, Q a → Q' a) : InvR lenv Q' x :=
  ⟨fun st a st' hr hs => let r := hx.run st a st' hr hs; ⟨r.1, h a r.2⟩⟩

theorem InvR.throw {α : Type} {Q : α → Prop} (e : PassBError) :
    InvR lenv Q (MonadExcept.throw e : M α) := ⟨fun _ _ _ h => by cases h⟩

theorem InvR.throw' {α : Type} {Q : α → Prop} (e : PassBError) :
    InvR lenv Q (MonadExceptOf.throw e : M α) := ⟨fun _ _ _ h => by cases h⟩

theorem InvR.read : InvR lenv (fun a => a = lenv) (MonadReader.read : M GlobalDeclarations) :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨hs, rfl⟩⟩

theorem InvR.freshVar : InvR lenv (fun _ => True) PassB.freshVar :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨hs, trivial⟩⟩

theorem InvR.freshFun (hint : Name) : InvR lenv (fun _ => True) (PassB.freshFun hint) :=
  ⟨fun st _ _ h hs => by cases h; exact ⟨hs, trivial⟩⟩

theorem InvR.recordOrigin (f : Name) (o : Origin) :
    InvR lenv (fun _ => True) (PassB.recordOrigin f o) :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨hs, trivial⟩⟩

theorem InvR.emitDecl {d : Decl .impure} (hd : DeclR d) :
    InvR lenv (fun _ => True) (PassB.emitDecl d) := by
  refine ⟨fun st _ st' h hs => ?_⟩
  cases h
  refine ⟨fun d' hd' => ?_, trivial⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd'
  rcases hd' with h' | rfl
  · exact hs d' h'
  · exact hd

/-- `bindV` reads what its value reads and hands its variable over. -/
theorem InvR.bindV (v : LetValue .impure) :
    InvR lenv (fun p => ∀ A : FVarId × RTy → Prop, (∀ y ∈ readsL v, A (y, .obj)) →
      CtxR A p.1 ([(p.2, .obj)] : List (FVarId × RTy))) (PassB.bindV v) :=
  InvR.bind InvR.freshVar fun _ _ => InvR.pure fun _ hA => CtxR.letV hA

theorem InvR.mapM {α β : Type} {f : α → M β} (hf : ∀ a, InvR lenv (fun _ => True) (f a)) :
    ∀ l : List α, InvR lenv (fun bs => bs.length = l.length) (l.mapM f)
  | [] => by simpa using (InvR.pure rfl : InvR lenv (fun bs : List β => bs.length = 0) (Pure.pure []))
  | a :: l => by
    simp only [List.mapM_cons]
    exact InvR.bind (hf a) fun _ _ => InvR.bind (InvR.mapM hf l) fun bs hbs =>
      InvR.pure (by simp [hbs])

theorem InvR.forIn {α β : Type} {I : β → Prop} {f : α → β → M (ForInStep β)}
    (hf : ∀ a b, I b → InvR lenv (fun r => I r.value) (f a b)) :
    ∀ (l : List α) (b : β), I b → InvR lenv I (ForIn.forIn l b f)
  | [], b, hb => by simpa using (InvR.pure hb : InvR lenv I (Pure.pure b))
  | a :: l, b, hb => by
    simp only [List.forIn_cons]
    refine InvR.bind (hf a b hb) fun r hr => ?_
    cases r with
    | done b' => exact InvR.pure hr
    | yield b' => exact InvR.forIn hf l b' hr

/-! ## The helpers of `compileTerm` -/

/-- The result of a compiled term for the reads `A`: its context reads only `A` and hands over the
variables of its atom at `obj`. -/
abbrev QR (A : FVarId × RTy → Prop) : Ctx × Atom → Prop := fun p => CtxR A p.1 (objs (atomVars p.2))

/-- `y` at `obj` is handed over by `objs xs` exactly when `y ∈ xs`. -/
theorem mem_objs {xs : List FVarId} {y : FVarId × RTy} : y ∈ objs xs ↔ y.1 ∈ xs ∧ y.2 = .obj := by
  obtain ⟨a, t⟩ := y
  simp only [objs, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨z, hz, rfl, rfl⟩; exact ⟨hz, rfl⟩
  · rintro ⟨hz, rfl⟩; exact ⟨a, hz, rfl, rfl⟩

theorem InvR.materialize (a : Atom) :
    InvR lenv (fun p => ∀ A : FVarId × RTy → Prop, (∀ y ∈ atomVars a, A (y, .obj)) →
      CtxR A p.1 ([(p.2, .obj)] : List (FVarId × RTy))) (PassB.materialize a) := by
  unfold PassB.materialize
  split
  · exact InvR.pure fun A hA => CtxR.id_of (by
      intro y hy
      simp only [List.mem_singleton] at hy
      subst hy
      exact hA _ (by simp [atomVars]))
  · split
    · exact InvR.mono (InvR.bindV _) fun p h A _ => h A (by simp [readsL])
    · refine InvR.bind InvR.read fun l _ => ?_
      exact InvR.mono (InvR.bindV _) fun p h A hA => h A (by
        rw [readsL_args_pap]; exact hA)

theorem InvR.mat (c : Ctx) (a : Atom) :
    InvR lenv (fun q => ∀ A : FVarId × RTy → Prop, CtxR A c (objs (atomVars a)) →
      CtxR A q.1 ([(q.2, .obj)] : List (FVarId × RTy))) (PassB.mat (c, a)) := by
  unfold PassB.mat
  refine InvR.bind (InvR.materialize a) fun p hp => ?_
  obtain ⟨c', x⟩ := p
  exact InvR.pure fun A hc =>
    (show CtxR A (c ∘ c') ([(x, .obj)] : List (FVarId × RTy)) from
      CtxR.comp hc (hp _ fun y hy => .inr (mem_objs.mpr ⟨hy, rfl⟩)))

theorem InvR.boxV :
    InvR lenv (fun p => ∀ A : FVarId × RTy → Prop, CtxR A p.1 ([(p.2, .obj)] : List (FVarId × RTy)))
      PassB.boxV :=
  InvR.mono (InvR.bindV _) fun p h A => h A (by simp [readsL])

theorem InvR.boxes : ∀ n,
    InvR lenv (fun p => p.2.length = n ∧ ∀ A : FVarId × RTy → Prop, CtxR A p.1 (objs p.2))
      (PassB.boxes n)
  | 0 => InvR.pure ⟨rfl, fun A => CtxR.id_of (by simp)⟩
  | n + 1 => by
    unfold PassB.boxes
    refine InvR.bind InvR.boxV fun p hp => ?_
    obtain ⟨c, x⟩ := p
    refine InvR.bind (InvR.boxes n) fun q ⟨hl, hq⟩ => ?_
    obtain ⟨cs, xs⟩ := q
    refine InvR.pure ⟨by simp [hl], fun A => ?_⟩
    exact (show CtxR A (c ∘ cs) (objs (x :: xs)) from
      CtxR.comp (hp A) (CtxR.hand (hq _) fun y hy => by
        simp only [objs, List.map_cons, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact .inr (.inr List.mem_cons_self)
        · exact .inl hy))

theorem readsT_altB (i : CtorInfo) (y j : FVarId) :
    readsT (PassB.letV y (.ctor i #[]) (.jmp j #[.fvar y])) = [(y, .obj)] := by
  rw [PassB.letV, readsT_let]
  simp [readsL, readsT]

theorem InvR.boolConv (s : FVarId) :
    InvR lenv (fun p => ∀ A : FVarId × RTy → Prop, A (s, .u 8) →
      CtxR A p.1 ([(p.2, .obj)] : List (FVarId × RTy))) (N.boolConv s) := by
  unfold N.boolConv
  dsimp only
  refine InvR.bind InvR.freshVar fun j _ => InvR.bind InvR.freshVar fun r _ =>
    InvR.bind InvR.freshVar fun y0 _ => InvR.bind InvR.freshVar fun y1 _ => InvR.pure ?_
  intro A hs
  refine CtxR.caseJp (alts := [_, _]) (by simpa [scrTy] using hs) fun a ha y hy => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · simp only [Alt.getCode] at hy ⊢
    rw [readsT_altB] at hy
    simp only [List.mem_singleton] at hy
    subst hy
    exact .inr (by rw [ctxList_letV]; exact List.mem_cons_self)
  · simp only [Alt.getCode] at hy ⊢
    rw [readsT_altB] at hy
    simp only [List.mem_singleton] at hy
    subst hy
    exact .inr (by rw [ctxList_letV]; exact List.mem_cons_self)

theorem InvR.natCall (op : NatOp) (xs : List FVarId) :
    InvR lenv (fun p => ∀ A : FVarId × RTy → Prop, (∀ x ∈ xs, A (x, .obj)) →
      CtxR A p.1 ([(p.2, .obj)] : List (FVarId × RTy))) (N.natCall op xs) := by
  unfold N.natCall
  split
  · refine InvR.bind InvR.freshVar fun s _ => InvR.bind (InvR.boolConv s) fun p hp => ?_
    obtain ⟨c2, r⟩ := p
    refine InvR.pure fun A hA => ?_
    exact (CtxR.comp (CtxR.letU8 (x := s) (v := .fap op.name (args xs))
      (by rw [readsL_args_fap]; exact hA)) (hp _ (.inr List.mem_cons_self)) :
        CtxR A (_ ∘ c2) ([(r, .obj)] : List (FVarId × RTy)))
  · split
    · refine InvR.bind InvR.freshVar fun s _ => InvR.bind (InvR.boolConv s) fun p hp => ?_
      obtain ⟨c2, r⟩ := p
      refine InvR.bind InvR.boxV fun q hq => ?_
      obtain ⟨c3, bx⟩ := q
      refine InvR.bind (InvR.bindV _) fun u hu => ?_
      obtain ⟨c4, y⟩ := u
      refine InvR.pure fun A hA => ?_
      refine (CtxR.comp (CtxR.letU8 (x := s) (v := .fap op.name (args xs))
        (by rw [readsL_args_fap]; exact hA)) (CtxR.comp (hp _ (.inr List.mem_cons_self))
          (CtxR.comp (hq _) (hu _ ?_))) :
            CtxR A (_ ∘ c2 ∘ c3 ∘ c4) ([(y, .obj)] : List (FVarId × RTy)))
      intro z hz
      rw [readsL_args_ctor] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact .inr List.mem_cons_self
      · exact .inl (.inr List.mem_cons_self)
      · exact .inr List.mem_cons_self
    · exact InvR.mono (InvR.bindV _) fun p h A hA => h A (by rw [readsL_args_fap]; exact hA)

theorem InvR.appGenK {A : FVarId × RTy → Prop} {cf ca : M (Ctx × Atom)} (hf : InvR lenv (QR A) cf)
    (ha : InvR lenv (QR A) ca) : InvR lenv (QR A) (N.appGenK cf ca) := by
  unfold N.appGenK
  refine InvR.bind hf fun p hp => ?_
  obtain ⟨c1, a1⟩ := p
  refine InvR.bind ha fun q hq => InvR.bind (InvR.mat _ _) fun r hr => ?_
  obtain ⟨c2, xa⟩ := r
  have h2 := hr A hq
  dsimp only
  split
  · rename_i ind c arity xs
    have h1 : CtxR A c1 (objs xs) := hp
    have h2' : CtxR (fun y => A y ∨ y ∈ objs xs) c2 ([(xa, .obj)] : List (FVarId × RTy)) :=
      h2.mono fun y h => .inl h
    split
    · refine InvR.bind (InvR.bindV _) fun u hu => InvR.pure ?_
      obtain ⟨cc, y⟩ := u
      exact (CtxR.comp h1 (CtxR.comp h2' (hu _ fun z hz => by
        rw [readsL_args_ctor] at hz
        rcases List.mem_append.mp hz with hz | hz
        · exact .inl (.inr (mem_objs.mpr ⟨hz, rfl⟩))
        · simp only [List.mem_singleton] at hz; subst hz; exact .inr List.mem_cons_self)) :
          CtxR A (c1 ∘ c2 ∘ cc) ([(y, .obj)] : List (FVarId × RTy)))
    · split
      · refine InvR.pure ?_
        exact (CtxR.comp h1 (CtxR.hand h2' fun z hz => by
          simp only [objs, List.map_append, List.mem_append] at hz
          rcases hz with hz | hz
          · exact .inr (.inr hz)
          · exact .inl (by simpa using hz)) : CtxR A (c1 ∘ c2) (objs (xs ++ [xa])))
      · exact InvR.throw _
  · rename_i xf
    have h1 : CtxR A c1 ([(xf, .obj)] : List (FVarId × RTy)) := hp
    have h2' : CtxR (fun y => A y ∨ y ∈ ([(xf, .obj)] : List (FVarId × RTy))) c2
        ([(xa, .obj)] : List (FVarId × RTy)) := h2.mono fun y h => .inl h
    refine InvR.bind (InvR.bindV _) fun u hu => InvR.pure ?_
    obtain ⟨cr, r⟩ := u
    exact (CtxR.comp h1 (CtxR.comp h2' (hu _ fun z hz => by
      rw [readsL_fvar] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact .inl (.inr List.mem_cons_self)
      · exact .inr List.mem_cons_self)) : CtxR A (c1 ∘ c2 ∘ cr) ([(r, .obj)] : List (FVarId × RTy)))

/-- Sequencing: `c` hands `L` over, `c'` hands `L'` over, and the continuation gets both. -/
theorem CtxR.comp_append {A : FVarId × RTy → Prop} {c c' : Ctx} {L L' : List (FVarId × RTy)}
    (h : CtxR A c L) (h' : CtxR A c' L') : CtxR A (c ∘ c') (L ++ L') := by
  intro S hS k hk y hy
  refine h S hS (c' k) (fun z hz => ?_) y hy
  rcases h' (fun y => S y ∨ y ∈ L) (fun y hy => .inl (hS y hy)) k (fun w hw => by
    rcases hk w hw with h2 | h2 | h2
    · exact .inl (.inl h2)
    · exact .inr (.inl h2)
    · exact (List.mem_append.mp h2).imp .inr .inr) z hz with (h1 | h1) | h1
  · exact .inl h1
  · exact .inr (.inr h1)
  · exact .inr (.inl h1)

/-- One more argument of a spine. -/
theorem InvR.argSnoc {A : FVarId × RTy → Prop} {cs : M (Ctx × List FVarId)} {ca : M (Ctx × Atom)}
    (hs : InvR lenv (fun p => CtxR A p.1 (objs p.2)) cs) (ha : InvR lenv (QR A) ca) :
    InvR lenv (fun p => CtxR A p.1 (objs p.2)) (N.argSnoc cs ca) := by
  unfold N.argSnoc
  refine InvR.bind hs fun q0 hq0 => InvR.bind ha fun q hq => InvR.bind (InvR.mat _ _) fun r hr => ?_
  obtain ⟨c0, xs⟩ := q0
  obtain ⟨c2, xa⟩ := r
  refine InvR.pure ?_
  show CtxR A (c0 ∘ c2) (objs (xs ++ [xa]))
  rw [objs, List.map_append]
  exact CtxR.comp_append hq0 (hr A hq)

theorem InvR.appNat {A : FVarId × RTy → Prop} (f : LBTerm) {cs : M (Ctx × List FVarId)}
    {ca cf : M (Ctx × Atom)} (hs : InvR lenv (fun p => CtxR A p.1 (objs p.2)) cs)
    (ha : InvR lenv (QR A) ca) (hf : InvR lenv (QR A) cf) :
    InvR lenv (QR A) (N.appNat f cs ca cf) := by
  unfold N.appNat
  refine InvR.bind InvR.read fun l hl => ?_
  split
  · refine InvR.bind (InvR.argSnoc hs ha) fun r hr => ?_
    obtain ⟨c2, xs⟩ := r
    refine InvR.bind (InvR.natCall _ _) fun u hu => InvR.pure ?_
    obtain ⟨c3, y⟩ := u
    exact (CtxR.comp hr (hu _ fun z hz => .inr (mem_objs.mpr ⟨hz, rfl⟩)) :
      CtxR A (c2 ∘ c3) ([(y, .obj)] : List (FVarId × RTy)))
  · exact InvR.appGenK hf ha

theorem InvR.fixVals (fs : List Name) (qs : List FVarId) :
    InvR lenv (fun p => ∀ A : FVarId × RTy → Prop, (∀ q ∈ qs, A (q, .obj)) → CtxR A p.1 (objs p.2))
      (PassB.fixVals fs qs) := by
  unfold PassB.fixVals
  dsimp only
  refine InvR.bind (InvR.forIn (I := fun b : Ctx × List FVarId =>
      ∀ A : FVarId × RTy → Prop, (∀ q ∈ qs, A (q, .obj)) → CtxR A b.1 (objs b.2)) (fun i b hb => ?_) _ _
      (fun A _ => CtxR.id_of (by simp))) fun b hb => InvR.pure hb
  refine InvR.bind (InvR.bindV _) fun u hu => InvR.pure fun A hA => ?_
  obtain ⟨c', y⟩ := u
  exact (CtxR.comp (hb A hA) (CtxR.hand (hu _ fun z hz => by
      rw [readsL_args_pap] at hz; exact .inl (hA z hz)) fun z hz => by
    simp only [objs, List.map_append, List.mem_append] at hz
    rcases hz with hz | hz
    · exact .inr (.inr hz)
    · exact .inl (by simpa using hz)) : CtxR A (b.1 ∘ c') (objs (b.2 ++ [y])))

theorem InvR.fixPrelude' (n : Nat) (fvs : List Nat) (fs : List Name) :
    InvR lenv (fun p => (p.1.length = fvs.length ∧ ∃ ys, p.2.2.2 = ys ++ liftEnv n fvs p.1 ∧
      ∀ A : FVarId × RTy → Prop, (∀ q ∈ p.1, A (q, .obj)) → CtxR A p.2.2.1 (objs ys)) ∧
      ∃ ys, p.2.2.2 = ys ++ liftEnv n fvs p.1 ∧ ys.length = fs.length)
      (PassB.fixPrelude n fvs fs) := by
  have h1 : InvR lenv (fun p => p.1.length = fvs.length ∧ ∃ ys, p.2.2.2 = ys ++ liftEnv n fvs p.1 ∧
      ∀ A : FVarId × RTy → Prop, (∀ q ∈ p.1, A (q, .obj)) → CtxR A p.2.2.1 (objs ys))
      (PassB.fixPrelude n fvs fs) := by
    unfold PassB.fixPrelude
    refine InvR.bind (InvR.mapM (fun _ => InvR.freshVar) fvs) fun qs hqs => ?_
    refine InvR.bind InvR.freshVar fun x _ => ?_
    refine InvR.bind (InvR.fixVals fs qs) fun p hp => ?_
    obtain ⟨cv, ys⟩ := p
    exact InvR.pure ⟨hqs, ys, rfl, hp⟩
  refine ⟨fun st a st' h hs => ?_⟩
  obtain ⟨hs', hq⟩ := h1.run st a st' h hs
  obtain ⟨qs, x, cv, Γ'⟩ := a
  obtain ⟨hqs, -, -, hΓ, -⟩ := runM_fixPrelude (P := progOfDecls #[]) h
  exact ⟨hs', hq, _, hΓ, by simp⟩

/-- The projections of the fields of an alternative: they read the scrutinee and hand over the
fields. -/
theorem CtxR.projs {A : FVarId × RTy → Prop} (pars : Nat) {x : FVarId} (hx : A (x, .obj)) :
    ∀ l : List (Nat × FVarId), CtxR A (l.foldr (fun (iy : Nat × FVarId) acc =>
        PassB.letV iy.2 (LetValue.oproj (pars + iy.1) x) ∘ acc) _root_.id) (objs (l.map Prod.snd))
  | [] => CtxR.id_of (by simp)
  | (i, y) :: l => by
    simp only [List.foldr_cons, List.map_cons]
    have h1 : CtxR A (PassB.letV y (LetValue.oproj (pars + i) x)) ([(y, .obj)] : List (FVarId × RTy)) :=
      CtxR.letV fun z hz => by simp only [readsL, List.mem_singleton] at hz; subst hz; exact hx
    have h2 := CtxR.projs (A := fun z => A z ∨ z ∈ ([(y, .obj)] : List (FVarId × RTy))) pars
      (.inl hx) l
    exact CtxR.comp h1 (CtxR.hand h2 fun z hz => by
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact .inr (.inr List.mem_cons_self)
      · exact .inl hz)

/-! ## The compilation of terms -/

/-- The variables of `Γ` at the indices free in `t`, at `obj`. -/
def EnvAT (Γ : List FVarId) (t : LBTerm) (y : FVarId × RTy) : Prop :=
  ∃ i, occ i t = true ∧ Γ[i]? = some y.1 ∧ y.2 = .obj

/-- The variables of `Γ` at the indices free in the branches `brs`, at `obj`. -/
def EnvBT (Γ : List FVarId) (brs : List (List BinderName × LBTerm)) (y : FVarId × RTy) : Prop :=
  ∃ i, occB i brs = true ∧ Γ[i]? = some y.1 ∧ y.2 = .obj

theorem InvR.lookupAll (Γ : List FVarId) (is : List Nat) :
    InvR lenv (fun us => us.length = is.length ∧ ∀ u ∈ us, ∃ i ∈ is, Γ[i]? = some u)
      (PassB.lookupAll Γ is) := by
  unfold PassB.lookupAll
  induction is with
  | nil => exact InvR.pure ⟨rfl, fun u hu => by cases hu⟩
  | cons i is ih =>
    simp only [List.mapM_cons]
    split
    · rename_i x hx
      refine InvR.bind (InvR.pure (Q := fun a => a = x) rfl) fun a ha => ?_
      subst ha
      refine InvR.bind ih fun us ⟨hl, hus⟩ => InvR.pure ⟨by simp [hl], fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨i, List.mem_cons_self, hx⟩
      · obtain ⟨i', hi', h'⟩ := hus u hu
        exact ⟨i', List.mem_cons_of_mem _ hi', h'⟩
    · exact InvR.bind (InvR.throw' (Q := fun _ => False) _) fun _ h => h.elim

theorem InvR.ctorArity (ind : InductiveId) (c : Nat) :
    InvR lenv (fun _ => True) (PassB.ctorArity ind c) := by
  unfold PassB.ctorArity
  refine InvR.bind InvR.read fun l _ => ?_
  split
  · exact InvR.pure trivial
  · exact InvR.throw' _

theorem InvR.monoA {A A' : FVarId × RTy → Prop} {x : M (Ctx × Atom)} (h : InvR lenv (QR A) x)
    (hA : ∀ y, A y → A' y) : InvR lenv (QR A') x :=
  InvR.mono h fun _ hp => CtxR.mono hp hA

/-- The environment of a lifted body: its parameters. -/
theorem envAT_lift {n : Nat} {b : LBTerm} {ps : List FVarId} {x : FVarId}
    (hl : ps.length = (freeAbove n 1 b).length) {y : FVarId × RTy}
    (h : EnvAT (x :: liftEnv n (freeAbove n 1 b) ps) b y) : ParA (ps ++ [x]) y := by
  obtain ⟨i, hi, hy, ht⟩ := h
  exact ⟨envA_lift hl ⟨i, hi, hy⟩, ht⟩

set_option maxHeartbeats 4000000 in
mutual
theorem compileTerm_scope (Γ : List FVarId) : ∀ t, InvR lenv (QR (EnvAT Γ t)) (compileTerm Γ t)
  | .box => by
    simp only [compileTerm]
    exact InvR.bind InvR.boxV fun p hp => InvR.pure (hp _)
  | .bvar i => by
    simp only [compileTerm]
    split
    · rename_i x hx
      exact InvR.pure (CtxR.id_of fun y hy => by
        simp only [atomVars, objs, List.map_cons, List.map_nil, List.mem_singleton] at hy
        subst hy
        exact ⟨i, by simp [occ], hx, rfl⟩)
    · exact InvR.throw' _
  | .fvar _ => by simp only [compileTerm]; exact InvR.throw' _
  | .prim ⟨.primInt, _⟩ => by
    simp only [compileTerm]
    exact InvR.bind (InvR.bindV _) fun p hp => InvR.pure (hp _ (by simp [readsL]))
  | .lambda na b => by
    simp only [compileTerm]
    split
    · exact InvR.bind (InvR.bindV _) fun p hp => InvR.pure (hp _ (by simp [readsL]))
    · refine InvR.bind (InvR.lookupAll _ _) fun us ⟨_, hus⟩ => ?_
      refine InvR.bind (InvR.freshFun _) fun f _ => ?_
      refine InvR.bind (InvR.recordOrigin _ _) fun _ _ => ?_
      refine InvR.bind (InvR.mapM (fun _ => InvR.freshVar) _) fun ps hps => ?_
      refine InvR.bind InvR.freshVar fun x _ => ?_
      refine InvR.bind (compileTerm_scope _ b) fun q hq => InvR.bind (InvR.mat _ _) fun r hr => ?_
      obtain ⟨cb, rv⟩ := r
      have hcb := hr _ hq
      refine InvR.bind (InvR.emitDecl (DeclR.of_ctx (f := f) (ps := ps ++ [x])
        (hcb.mono fun y hy => envAT_lift hps hy))) fun _ _ => ?_
      refine InvR.bind (InvR.bindV _) fun p hp => InvR.pure (hp _ fun y hy => ?_)
      rw [readsL_args_pap] at hy
      obtain ⟨i, hi, hiy⟩ := hus y hy
      refine ⟨i, ?_, hiy, rfl⟩
      simp only [freeAbove, List.mem_filter, List.mem_range] at hi
      simpa [occ] using hi.2
  | .letIn na b0 b1 => by
    simp only [compileTerm]
    refine InvR.bind (InvR.monoA (compileTerm_scope Γ b0) (A' := EnvAT Γ (.letIn na b0 b1))
      fun y ⟨i, hi, h, ht⟩ => ⟨i, by simp [occ, hi], h, ht⟩) fun q hq => ?_
    refine InvR.bind (InvR.mat _ _) fun r hr => ?_
    obtain ⟨cx, x⟩ := r
    refine InvR.bind (compileTerm_scope (x :: Γ) b1) fun p hp => InvR.pure ?_
    obtain ⟨c1, a1⟩ := p
    refine (CtxR.comp (hr _ hq) (hp.mono fun y ⟨i, hi, h, ht⟩ => ?_) : CtxR _ (cx ∘ c1) _)
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      obtain ⟨a, τ⟩ := y
      simp only at h ht
      subst h ht
      exact .inr List.mem_cons_self
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      exact .inl ⟨j, by simp [occ, hi], h, ht⟩
  | .app f a => by
    have ihf := InvR.monoA (compileTerm_scope Γ f) (A' := EnvAT Γ (.app f a))
      fun y ⟨i, hi, h, ht⟩ => ⟨i, by simp [occ, hi], h, ht⟩
    have iha := InvR.monoA (compileTerm_scope Γ a) (A' := EnvAT Γ (.app f a))
      fun y ⟨i, hi, h, ht⟩ => ⟨i, by simp [occ, hi], h, ht⟩
    rw [compileTerm_app]
    exact InvR.appNat f (InvR.mono (compileArgs_scope Γ f) fun p hp => hp.mono
      fun y ⟨i, hi, h, ht⟩ => ⟨i, by simp [occ, hi], h, ht⟩) iha ihf
  | .const kn => by
    simp only [compileTerm]
    refine InvR.bind InvR.read fun l hl => ?_
    split
    · refine InvR.bind InvR.read fun l' _ => ?_
      exact InvR.bind (InvR.bindV _) fun p hp => InvR.pure (hp _ (by simp [readsL]))
    · split
      · exact InvR.bind (InvR.bindV _) fun p hp => InvR.pure (hp _ (by simp [readsL]))
      · exact InvR.throw' _
    · exact InvR.throw' _
  | .construct _ _ List.nil => by
    simp only [compileTerm]
    exact InvR.bind (InvR.ctorArity _ _) fun _ _ => InvR.pure (CtxR.id_of (by simp [atomVars]))
  | .construct _ _ (_ :: _) => by simp only [compileTerm]; exact InvR.throw' _
  | .proj p d => by
    simp only [compileTerm]
    refine InvR.bind (InvR.monoA (compileTerm_scope Γ d) (A' := EnvAT Γ (.proj p d))
      fun y ⟨i, hi, h, ht⟩ => ⟨i, by simp [occ, hi], h, ht⟩) fun q hq => ?_
    refine InvR.bind (InvR.mat _ _) fun r hr => ?_
    obtain ⟨cd, x⟩ := r
    have hcd := hr _ hq
    refine InvR.bind InvR.read fun l _ => ?_
    split
    · exact InvR.bind InvR.boxV fun u hu => InvR.pure
        (show CtxR _ (cd ∘ u.1) ([(u.2, .obj)] : List (FVarId × RTy)) from CtxR.comp hcd (hu _))
    · exact InvR.bind (InvR.bindV _) fun u hu => InvR.pure
        (show CtxR _ (cd ∘ u.1) ([(u.2, .obj)] : List (FVarId × RTy)) from CtxR.comp hcd (hu _ fun z hz => by
          simp only [readsL, List.mem_singleton] at hz; subst hz; exact .inr List.mem_cons_self))
    · exact InvR.throw' _
  | .case (ind, pars) d brs => by
    simp only [compileTerm]
    refine InvR.bind (InvR.monoA (compileTerm_scope Γ d) (A' := EnvAT Γ (.case (ind, pars) d brs))
      fun y ⟨i, hi, h, ht⟩ => ⟨i, by simp [occ, hi], h, ht⟩) fun q hq => ?_
    refine InvR.bind (InvR.mat _ _) fun r hr => ?_
    obtain ⟨cd, x⟩ := r
    have hcd := hr _ hq
    refine InvR.bind InvR.read fun l _ => ?_
    split
    · split
      · exact InvR.throw' _
      · split
        · rename_i ns f
          refine InvR.bind (InvR.boxes _) fun p ⟨hl, hp⟩ => ?_
          obtain ⟨cb, ys⟩ := p
          simp only at hl
          refine InvR.bind (compileTerm_scope _ f) fun q' hq' => InvR.pure ?_
          obtain ⟨cf, a⟩ := q'
          refine (CtxR.comp hcd (CtxR.comp (hp _) (hq'.mono fun y ⟨i, hi, h, ht⟩ => ?_)) :
            CtxR _ (cd ∘ cb ∘ cf) _)
          by_cases hil : i < ys.length
          · rw [List.getElem?_append_left hil] at h
            exact .inr (mem_objs.mpr ⟨List.mem_of_getElem? h, ht⟩)
          · rw [List.getElem?_append_right (by omega)] at h
            refine .inl (.inl ⟨i - ys.length, ?_, h, ht⟩)
            simp only [occ, occB, Bool.or_eq_true]
            refine .inr (.inl ?_)
            rw [show i - ys.length + ns.length = i by omega]
            exact hi
        · exact InvR.pure (show CtxR _ (cd ∘ fun _ => Code.unreach tobjTy)
            ([(deadVar, .obj)] : List (FVarId × RTy)) from CtxR.comp hcd (CtxR.unreach _ _))
    · split
      · exact InvR.throw' _
      · refine InvR.bind InvR.freshVar fun j _ => InvR.bind InvR.freshVar fun rv _ => ?_
        refine InvR.bind (compileAlts_scope Γ ind pars x j 0 brs) fun alts halts => InvR.pure ?_
        refine (CtxR.comp hcd (CtxR.caseJp (tn := `passB) (.inr (by rw [scrTy_passB]; exact List.mem_cons_self))
          (halts _ (fun y ⟨i, hi, h, ht⟩ => .inl ⟨i, by simp [occ, hi], h, ht⟩)
            (.inr List.mem_cons_self))) : CtxR _ (cd ∘ _) _)
    · exact InvR.throw' _
  | .fix defs idx => by
    simp only [compileTerm]
    refine InvR.bind (InvR.lookupAll _ _) fun us ⟨_, hus⟩ => ?_
    refine InvR.bind (InvR.mapM (fun _ => InvR.freshFun _) _) fun fs hfs => ?_
    refine InvR.bind (InvR.forIn (I := fun _ => True) (fun _ _ _ => InvR.bind (InvR.recordOrigin _ _)
      fun _ _ => InvR.pure trivial) _ _ trivial) fun _ _ => ?_
    refine InvR.bind (compileFix_scope (Γ.length) (freeAboveD Γ.length defs.length defs) fs 0 defs
      (fun d hd j hj ho => ?_)) fun _ _ => ?_
    · simp only [freeAboveD, List.mem_filter, List.mem_range]
      refine ⟨hj, ?_⟩
      rw [hfs, Nat.add_comm] at ho
      exact occD_of_mem hd ho
    split
    · refine InvR.bind (InvR.bindV _) fun p hp => InvR.pure (hp _ fun y hy => ?_)
      rw [readsL_args_pap] at hy
      obtain ⟨i, hi, hiy⟩ := hus y hy
      refine ⟨i, ?_, hiy, rfl⟩
      simp only [freeAboveD, List.mem_filter, List.mem_range] at hi
      simpa [occ] using hi.2
    · exact InvR.throw' _
termination_by t => sizeOf t

theorem compileArgs_scope (Γ : List FVarId) :
    ∀ t, InvR lenv (fun p => CtxR (EnvAT Γ t) p.1 (objs p.2)) (compileArgs Γ t)
  | .app f a => by
    rw [compileArgs_app]
    exact InvR.argSnoc (InvR.mono (compileArgs_scope Γ f) fun p hp => hp.mono
        fun y ⟨i, hi, h, ht⟩ => ⟨i, by simp [occ, hi], h, ht⟩)
      (InvR.monoA (compileTerm_scope Γ a) fun y ⟨i, hi, h, ht⟩ => ⟨i, by simp [occ, hi], h, ht⟩)
  | .box | .bvar _ | .fvar _ | .prim _ | .lambda _ _ | .letIn _ _ _ | .const _
  | .construct _ _ _ | .case _ _ _ | .proj _ _ | .fix _ _ => by
    rw [compileArgs_nil Γ (by simp)]; exact InvR.pure (CtxR.id_of (by simp))
termination_by t => sizeOf t

theorem compileAlts_scope (Γ : List FVarId) (ind : InductiveId) (pars : Nat) (x j : FVarId) (c : Nat) :
    ∀ brs, InvR lenv (fun alts => ∀ A : FVarId × RTy → Prop, (∀ y, EnvBT Γ brs y → A y) →
      A (x, .obj) → ∀ a ∈ alts, ∀ y ∈ readsT a.getCode, A y ∨ y ∈ ctxList a.getCode)
      (compileAlts Γ ind pars x j c brs)
  | [] => by
    simp only [compileAlts]
    exact InvR.pure fun _ _ _ a ha => by cases ha
  | (ns, t) :: brs => by
    simp only [compileAlts]
    refine InvR.bind (InvR.mapM (fun _ => InvR.freshVar) _) fun ys hys => ?_
    refine InvR.bind (compileTerm_scope (ys.reverse ++ Γ) t) fun q hq => ?_
    refine InvR.bind (InvR.mat _ _) fun r hr => ?_
    obtain ⟨ct, rv⟩ := r
    refine InvR.bind (compileAlts_scope Γ ind pars x j (c + 1) brs) fun rest hrest => ?_
    refine InvR.pure fun A hA hx a ha => ?_
    rcases List.mem_cons.mp ha with rfl | ha
    · simp only [Alt.getCode]
      intro y hy
      have hct : CtxR (fun y => A y ∨ y ∈ objs ys) ct ([(rv, .obj)] : List (FVarId × RTy)) :=
        (hr _ hq).mono fun y ⟨i, hi, h, ht⟩ => by
          by_cases hil : i < ys.reverse.length
          · rw [List.getElem?_append_left hil] at h
            exact .inr (mem_objs.mpr ⟨List.mem_reverse.mp (List.mem_of_getElem? h), ht⟩)
          · rw [List.getElem?_append_right (by omega)] at h
            refine .inl (hA _ ⟨i - ys.reverse.length, ?_, h, ht⟩)
            simp only [occB, Bool.or_eq_true]
            refine .inl ?_
            rw [List.length_reverse, hys] at hil ⊢
            rw [show i - ns.length + ns.length = i by omega]
            exact hi
      have hpj := CtxR.projs (A := A) pars hx ((List.range ns.length).zip ys)
      have hzip : ((List.range ns.length).zip ys).map Prod.snd = ys :=
        List.map_snd_zip (by simp [hys])
      rw [hzip] at hpj
      refine CtxR.comp hpj hct A (fun _ h => h) (Code.jmp j #[Arg.fvar rv]) (fun z hz => ?_) y hy
      have : readsT (Code.jmp j #[Arg.fvar rv]) = ([(rv, .obj)] : List (FVarId × RTy)) :=
        readsT_jmp (xs := List.cons rv List.nil) j
      rw [this] at hz
      exact .inr (.inr hz)
    · exact hrest A (fun y ⟨i, hi, h, ht⟩ => hA y ⟨i, by simp [occB, hi], h, ht⟩) hx a ha
termination_by brs => sizeOf brs

theorem compileFix_scope (n : Nat) (fvs : List Nat) (fs : List Name) (i : Nat) :
    ∀ defs, (∀ d ∈ defs, ∀ j, j < n → occ (fs.length + j) d.body = true → j ∈ fvs) →
      InvR lenv (fun _ => True) (compileFix n fvs fs i defs)
  | [], _ => by simp only [compileFix]; exact InvR.pure trivial
  | ⟨na, b, ra⟩ :: ds, hfv => by
    have ihr := compileFix_scope n fvs fs (i + 1) ds fun d hd => hfv d (List.mem_cons_of_mem _ hd)
    have h0 := hfv _ List.mem_cons_self
    simp only at h0
    have henv : ∀ (qs ys : List FVarId), qs.length = fvs.length → ys.length = fs.length →
        ∀ m y, occ m b = true → (ys ++ liftEnv n fvs qs)[m]? = some y → y ∈ qs ∨ y ∈ ys := by
      intro qs ys hql hyl m y ho h
      by_cases hm : m < ys.length
      · rw [List.getElem?_append_left hm] at h
        exact .inr (List.mem_of_getElem? h)
      · rw [List.getElem?_append_right (by omega)] at h
        have hjn : m - ys.length < n := by
          have := (List.getElem?_eq_some_iff.mp h).1
          rwa [liftEnv_length] at this
        have hmem : m - ys.length ∈ fvs :=
          h0 _ hjn (by rw [← hyl, show ys.length + (m - ys.length) = m by omega]; exact ho)
        obtain ⟨_, -, z, hz, hz'⟩ := liftEnv_getElem?_of_mem hjn hmem hql
        rw [hz'] at h
        cases h
        exact .inl (List.mem_of_getElem? hz)
    cases b
    case lambda nb bb =>
      simp only [compileFix]
      refine InvR.bind (InvR.fixPrelude' n fvs fs) fun p ⟨⟨hql, ys, hΓ, hcv⟩, ys', hΓ', hyl⟩ => ?_
      obtain ⟨qs, x, cv, Γ'⟩ := p
      simp only at hql hΓ hcv hΓ' hyl
      have hys : ys = ys' := List.append_cancel_right (hΓ.symm.trans hΓ')
      subst hys
      refine InvR.bind (compileTerm_scope (x :: Γ') bb) fun q hq => InvR.bind (InvR.mat _ _) fun r hr => ?_
      obtain ⟨cb, rv⟩ := r
      have hcb : CtxR (fun y => ParA (qs ++ [x]) y ∨ y ∈ objs ys) cb ([(rv, .obj)] : List (FVarId × RTy)) :=
        (hr _ hq).mono fun y ⟨m, hm, h, ht⟩ => by
          cases m with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h
            exact .inl ⟨by simp [← h], ht⟩
          | succ m =>
            simp only [List.getElem?_cons_succ] at h
            rw [hΓ] at h
            rcases henv qs ys hql hyl m y.1 (by simpa [occ] using hm) h with h | h
            · exact .inl ⟨List.mem_append_left _ h, ht⟩
            · exact .inr (mem_objs.mpr ⟨h, ht⟩)
      have hc : CtxR (ParA (qs ++ [x])) (cv ∘ cb) ([(rv, .obj)] : List (FVarId × RTy)) :=
        CtxR.comp (hcv _ fun q hq => ⟨List.mem_append_left _ hq, rfl⟩) hcb
      exact InvR.bind (InvR.emitDecl (DeclR.of_ctx hc)) fun _ _ => ihr
    all_goals
      simp only [compileFix]
      refine InvR.bind (InvR.fixPrelude' n fvs fs) fun p ⟨⟨hql, ys, hΓ, hcv⟩, ys', hΓ', hyl⟩ => ?_
      obtain ⟨qs, x, cv, Γ'⟩ := p
      simp only at hql hΓ hcv hΓ' hyl
      have hys : ys = ys' := List.append_cancel_right (hΓ.symm.trans hΓ')
      subst hys
      refine InvR.bind (compileTerm_scope Γ' _) fun q hq => InvR.bind (InvR.mat _ _) fun r hr => ?_
      obtain ⟨cb, v⟩ := r
      have hcb : CtxR (fun y => ParA (qs ++ [x]) y ∨ y ∈ objs ys) cb ([(v, .obj)] : List (FVarId × RTy)) :=
        (hr _ hq).mono fun y ⟨m, hm, h, ht⟩ => by
          rw [hΓ] at h
          rcases henv qs ys hql hyl m y.1 hm h with h | h
          · exact .inl ⟨List.mem_append_left _ h, ht⟩
          · exact .inr (mem_objs.mpr ⟨h, ht⟩)
      refine InvR.bind (InvR.bindV _) fun u hu => ?_
      obtain ⟨ca, rv⟩ := u
      have hca := hu (fun y => (ParA (qs ++ [x]) y ∨ y ∈ objs ys) ∨
          y ∈ ([(v, .obj)] : List (FVarId × RTy))) fun z hz => by
        rw [readsL_fvar] at hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact .inr List.mem_cons_self
        · exact .inl (.inl ⟨by simp, rfl⟩)
      have hc : CtxR (ParA (qs ++ [x])) (cv ∘ cb ∘ ca) ([(rv, .obj)] : List (FVarId × RTy)) :=
        CtxR.comp (hcv _ fun q hq => ⟨List.mem_append_left _ hq, rfl⟩) (CtxR.comp hcb hca)
      exact InvR.bind (InvR.emitDecl (DeclR.of_ctx hc)) fun _ _ => ihr
termination_by defs => sizeOf defs
end

/-! ## The program -/

theorem InvR.boxDecl : InvR lenv (fun d => DeclR d) PassB.boxDecl := by
  unfold PassB.boxDecl
  refine InvR.bind InvR.freshVar fun x _ => InvR.bind (InvR.bindV _) fun u hu => ?_
  obtain ⟨c, y⟩ := u
  exact InvR.pure (DeclR.of_ctx ((hu (ParA [x]) (by simp [readsL])).mono fun _ h => h))

theorem InvR.wrapDecl (ind : InductiveId) (c : Nat) :
    InvR lenv (fun d => DeclR d) (PassB.wrapDecl ind c) := by
  unfold PassB.wrapDecl
  refine InvR.bind (InvR.ctorArity _ _) fun ar _ => ?_
  refine InvR.bind (InvR.mapM (fun _ => InvR.freshVar) _) fun ps _ => ?_
  refine InvR.bind (InvR.bindV _) fun u hu => ?_
  obtain ⟨cc, y⟩ := u
  refine InvR.bind InvR.read fun l _ => InvR.pure ?_
  exact DeclR.of_ctx (hu (ParA ps) fun z hz => by rw [readsL_args_ctor] at hz; exact ⟨hz, rfl⟩)

theorem envAT_nil (t : LBTerm) (y : FVarId × RTy) : ¬ EnvAT [] t y := fun ⟨_, _, h, _⟩ => by
  cases h

theorem compileProgramM_scope (t : LBTerm) :
    InvR lenv (fun _ => True) (compileProgramM t) := by
  unfold compileProgramM
  refine InvR.bind InvR.read fun l hl => ?_
  subst l
  refine InvR.bind (InvR.forIn (I := fun _ => True) (fun kn _ _ => ?_) _ _ trivial) fun _ _ => ?_
  · split
    · rename_i b _
      refine InvR.bind (compileTerm_scope List.nil b) fun q hq => InvR.bind (InvR.mat _ _) fun r hr => ?_
      obtain ⟨c, x⟩ := r
      exact InvR.bind (InvR.emitDecl (DeclR.of_ctx (ps := []) ((hr _ hq).mono fun y h =>
        absurd h (envAT_nil b y)))) fun _ _ => InvR.pure trivial
    · split
      · exact InvR.bind (InvR.throw' (Q := fun _ => True) _) fun _ _ => InvR.pure trivial
      · exact InvR.pure trivial
    · exact InvR.throw' _
  · refine InvR.bind (compileTerm_scope List.nil t) fun q hq => InvR.bind (InvR.mat _ _) fun r hr => ?_
    obtain ⟨c, x⟩ := r
    refine InvR.bind (InvR.emitDecl (DeclR.of_ctx (ps := []) ((hr _ hq).mono fun y h =>
      absurd h (envAT_nil t y)))) fun _ _ => ?_
    refine InvR.bind InvR.boxDecl fun d hd => InvR.bind (InvR.emitDecl hd) fun _ _ => ?_
    refine InvR.bind (InvR.forIn (I := fun _ => True) (fun p _ _ => ?_) _ _ trivial)
      fun _ _ => InvR.pure trivial
    obtain ⟨kn, d⟩ := p
    dsimp only
    split
    · refine InvR.bind (InvR.forIn (I := fun _ => True) (fun q _ _ => ?_) _ _ trivial)
        fun _ _ => InvR.pure trivial
      obtain ⟨oib, j⟩ := q
      dsimp only
      refine InvR.bind (InvR.forIn (I := fun _ => True) (fun c _ _ => ?_) _ _ trivial)
        fun _ _ => InvR.pure trivial
      refine InvR.bind (InvR.ctorArity _ _) fun _ _ => ?_
      split
      · exact InvR.bind (InvR.wrapDecl _ _) fun d hd => InvR.bind (InvR.emitDecl hd)
          fun _ _ => InvR.pure trivial
      · exact InvR.pure trivial
    · exact InvR.pure trivial

/-! ## The translation `wrapDs` -/

theorem readsT_wrapC : ∀ (N : Nat) (c : Code .impure), sizeOf c < N → readsT (wrapC c) = readsT c
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, c, hN => by
    cases c with
    | «let» d k =>
      rw [wrapC, readsT_let, readsT_let, Fresh.readsL_wrapLV,
        readsT_wrapC N k (by simp only [Code.let.sizeOf_spec] at hN; omega)]
    | jp d k =>
      obtain ⟨x, n, ps, t, v⟩ := d
      rw [wrapC, readsT_jp, readsT_jp]
      rw [show (FunDecl.mk x n ps t (wrapC v)).value = wrapC v from rfl,
        show (FunDecl.mk x n ps t v).value = v from rfl,
        readsT_wrapC N k (by simp only [Code.jp.sizeOf_spec] at hN; omega),
        readsT_wrapC N v (by simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hN; omega)]
    | cases cs =>
      obtain ⟨tn, rt, d, ⟨l⟩⟩ := cs
      rw [wrapC, wrapAs, readsT_cases, readsT_cases, wrapAl_eq, List.flatMap_map]
      refine congrArg _ (List.flatMap_congr fun a ha => ?_)
      rw [getCode_wrapA]
      apply readsT_wrapC N
      have h1 := Array.sizeOf_lt_of_mem (as := ⟨l⟩) (a := a) (by simpa using ha)
      have h2 := PureVeir.Compiler.Alt.sizeOf_getCode_lt a
      simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hN
      omega
    | sset x i off y ty k h =>
      rw [wrapC, readsT, readsT, readsT_wrapC N k (by simp only [Code.sset.sizeOf_spec] at hN; omega)]
    | uset x i y k h =>
      rw [wrapC, readsT, readsT, readsT_wrapC N k (by simp only [Code.uset.sizeOf_spec] at hN; omega)]
    | _ => rfl

theorem ctxList_wrapC : ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ctxList (wrapC c) = ctxList c
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, c, hN => by
    cases c with
    | «let» d k =>
      rw [wrapC, ctxList, ctxList, ctxList_wrapC N k (by simp only [Code.let.sizeOf_spec] at hN; omega)]
    | jp d k =>
      obtain ⟨x, n, ps, t, v⟩ := d
      rw [wrapC, ctxList, ctxList]
      rw [show (FunDecl.mk x n ps t (wrapC v)).value = wrapC v from rfl,
        show (FunDecl.mk x n ps t v).value = v from rfl,
        ctxList_wrapC N k (by simp only [Code.jp.sizeOf_spec] at hN; omega),
        ctxList_wrapC N v (by simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hN; omega)]
      rfl
    | cases cs =>
      obtain ⟨tn, rt, d, ⟨l⟩⟩ := cs
      rw [wrapC, wrapAs, ctxList_cases, ctxList_cases, wrapAl_eq, List.flatMap_map]
      refine List.flatMap_congr fun a ha => ?_
      rw [getCode_wrapA]
      apply ctxList_wrapC N
      have h1 := Array.sizeOf_lt_of_mem (as := ⟨l⟩) (a := a) (by simpa using ha)
      have h2 := PureVeir.Compiler.Alt.sizeOf_getCode_lt a
      simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hN
      omega
    | sset x i off y ty k h =>
      rw [wrapC, ctxList, ctxList]
      exact ctxList_wrapC N k (by simp only [Code.sset.sizeOf_spec] at hN; omega)
    | uset x i y k h =>
      rw [wrapC, ctxList, ctxList]
      exact ctxList_wrapC N k (by simp only [Code.uset.sizeOf_spec] at hN; omega)
    | _ => rfl

theorem DeclR.wrapDecl {d : Decl .impure} (h : DeclR d) : DeclR (E2E.NatW.wrapDecl d) := by
  unfold DeclR at h ⊢
  simp only [E2E.NatW.wrapDecl]
  split at h
  · rename_i b hb
    rw [hb]
    simp only
    rw [readsT_wrapC _ b (Nat.lt_succ_self _), ctxList_wrapC _ b (Nat.lt_succ_self _)]
    exact h
  · rename_i e he
    rw [he]
    trivial

/-- **Typed scoping of reads**: in every declaration that pass B emits (after the translation of
`wrapDs`), every variable read at a type is a parameter (read at `obj`) or a binder of the body at
that type. -/
theorem scopeT_passBOut {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hout : passBOut lenv t = .ok out) :
    ∀ f ps b, mkDecl f ps b ∈ out.decls.toList.map E2E.NatW.wrapDecl →
      ∀ y ∈ readsT b, ParA ps y ∨ y ∈ ctxList b := by
  obtain ⟨s, hrun, rfl⟩ := passBOut_inv hout
  have hst : StR s := ((compileProgramM_scope t).run _ _ _ hrun (fun d hd => by simp at hd)).1
  intro f ps b hm
  obtain ⟨d, hd, e⟩ := List.mem_map.mp hm
  have h := DeclR.wrapDecl (hst d hd)
  rw [e] at h
  unfold DeclR at h
  rw [show (PassB.mkDecl f ps b).value = .code b from rfl, params_mkDecl] at h
  exact h

/-- **Freshness and typed scoping**: `declCtx` gives every variable that a declaration of pass B's
output reads the type at which `chk` reads it (`obj`, or `u 8` for the scrutinee of a `case` on
`UInt8`). -/
theorem declCtx_readsT_passBOut {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hout : passBOut lenv t = .ok out) {f : Name} {ps : List FVarId} {b : Code .impure}
    (hd : mkDecl f ps b ∈ out.decls.toList.map E2E.NatW.wrapDecl) :
    ∀ y ∈ readsT b, declCtx (mkDecl f ps b) (ps.map fun _ => RTy.obj) b y.1 = some y.2 := by
  intro y hy
  obtain ⟨hp, hb⟩ := Fresh.declCtx_passBOut hout hd
  rcases scopeT_passBOut hout f ps b hd y hy with ⟨h1, h2⟩ | h
  · rw [h2]; exact hp _ h1
  · exact hb y.1 y.2 h

end LcnfProof.PassB.N.WfB.Typed
