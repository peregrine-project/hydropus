import LcnfProof.PassBN.WSrc

/-!
# Freshness of the binders of pass B's code

The emitter's fragment check `chk` types a declaration's variables by `declCtx`, the first entry of the list
of its parameters followed by every binder of its body (`ctxList`); `jpCtx` likewise for join
points. The lookup returns a variable's own binding when no variable is bound twice. Pass B binds
only fresh variables (`freshVar`, numbered by the counter `nextVar`): in every declaration it
emits, the parameters and the binders of the body are pairwise distinct (`fresh_passBOut`).

The invariant `InvU lenv Q x`: a successful run of `x` preserves that every emitted declaration has
distinct binders (`DeclU`), does not decrease the counter, and satisfies `Q` at the
counters before and after. A context `c` compiled from counter `n0` to `n1`
is `Fr n0 n1 c`: for a continuation `k` with distinct binders outside the range `[n0, n1)`, the
binders of `c k` are distinct, and those not of `k` lie in the range.

Counterpart: CertiRocq's `unique_bindings` invariant of λANF programs
(`LambdaANF/toplevel_theorems.v`, `LambdaANF/identifiers.v`).
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N

namespace LcnfProof.PassB.N.WfB.Fresh

/-! ## Binders -/

/-- The variables bound in `c` (`let` binders and join-point parameters), as `ctxList` lists
them. -/
def keys (c : Code .impure) : List FVarId := (ctxList c).map Prod.fst

theorem keys_let (d : LetDecl .impure) (k : Code .impure) :
    keys (.let d k) = (match rtyOf d.type with
      | .ok _ => [d.fvarId]
      | .error _ => []) ++ keys k := by
  unfold keys
  rw [ctxList]
  simp only [List.map_append]
  congr 1
  split <;> simp_all

theorem keys_jp (d : FunDecl .impure) (k : Code .impure) :
    keys (.jp d k) = (d.params.toList.filterMap fun p => match rtyOf p.type with
      | .ok t => some (p.fvarId, t)
      | .error _ => none).map Prod.fst ++ keys d.value ++ keys k := by
  unfold keys
  rw [ctxList]
  simp only [List.map_append]
  rfl

theorem keys_return (x : FVarId) : keys (.return x) = [] := by
  simp [keys, ctxList]

theorem keys_jmp (j : FVarId) (args : Array (Arg .impure)) : keys (.jmp j args) = [] := by
  simp [keys, ctxList]

theorem keys_unreach (t : Lean.Expr) : keys (.unreach t) = [] := by
  simp [keys, ctxList]

theorem flatMap_finRange_toArray {α β : Type} (l : List α) (f : α → List β) :
    (List.finRange l.toArray.size).flatMap (fun j => f l.toArray[j]) = l.flatMap f := by
  simp [List.flatMap, ← List.ofFn_eq_map, List.ofFn_getElem_eq_map]

theorem keys_cases (tn : Name) (rt : Lean.Expr) (x : FVarId) (alts : List (Alt .impure)) :
    keys (.cases ⟨tn, rt, x, alts.toArray⟩) = alts.flatMap (fun a => keys a.getCode) := by
  unfold keys
  rw [ctxList, List.map_flatMap]
  exact flatMap_finRange_toArray alts (fun a => (ctxList a.getCode).map Prod.fst)

theorem rtyOf_tobjTy : rtyOf tobjTy = .ok .obj := rfl

/-- The binders of a `let` are its variable (or none). -/
theorem keys_let_sub (d : LetDecl .impure) (k : Code .impure) :
    ∃ l, l.Sublist [d.fvarId] ∧ keys (.let d k) = l ++ keys k := by
  rw [keys_let]
  split
  · exact ⟨_, List.Sublist.refl _, rfl⟩
  · exact ⟨_, List.nil_sublist _, rfl⟩

/-! ## Contexts -/

/-- The binders of `c k` beyond those of `k` are distinct and lie in the counter range
`[n0, n1)`, for every continuation `k` whose binders are distinct and outside the range. -/
def Fr (n0 n1 : Nat) (c : Ctx) : Prop :=
  ∀ k, (keys k).Nodup → (∀ y ∈ keys k, ¬ InRange n0 n1 y) →
    (keys (c k)).Nodup ∧ ∀ y ∈ keys (c k), y ∈ keys k ∨ InRange n0 n1 y

theorem Fr.id (n0 n1 : Nat) : Fr n0 n1 _root_.id :=
  fun _ hk _ => ⟨hk, fun _ hy => .inl hy⟩

theorem Fr.mono {n0 n1 n0' n1' : Nat} {c : Ctx} (h : Fr n0 n1 c) (h0 : n0' ≤ n0) (h1 : n1 ≤ n1') :
    Fr n0' n1' c := by
  intro k hk hout
  obtain ⟨hn, hm⟩ := h k hk (fun y hy hr => hout y hy (hr.mono h0 h1))
  exact ⟨hn, fun y hy => (hm y hy).imp_right fun hr => hr.mono h0 h1⟩

theorem Fr.comp {n0 n1 n2 : Nat} {c c' : Ctx} (h : Fr n0 n1 c) (h' : Fr n1 n2 c')
    (h01 : n0 ≤ n1) (h12 : n1 ≤ n2) : Fr n0 n2 (c ∘ c') := by
  intro k hk hout
  obtain ⟨hn', hm'⟩ := h' k hk (fun y hy hr => hout y hy (hr.mono h01 (Nat.le_refl _)))
  have hout' : ∀ y ∈ keys (c' k), ¬ InRange n0 n1 y := by
    intro y hy hr
    rcases hm' y hy with hy' | ⟨m, e, a, b⟩
    · exact hout y hy' (hr.mono (Nat.le_refl _) h12)
    · obtain ⟨m', e', a', b'⟩ := hr
      rw [e, pbVar_inj] at e'
      omega
  obtain ⟨hn, hm⟩ := h (c' k) hn' hout'
  refine ⟨hn, fun y hy => ?_⟩
  rcases hm y hy with hy | hy
  · rcases hm' y hy with hy | hy
    · exact .inl hy
    · exact .inr (hy.mono h01 (Nat.le_refl _))
  · exact .inr (hy.mono (Nat.le_refl _) h12)

/-- A `let` of a variable of the range. -/
theorem Fr.let {n0 n1 : Nat} {x : FVarId} (hx : InRange n0 n1 x)
    (D : Code .impure → LetDecl .impure) (hD : ∀ k, (D k).fvarId = x) :
    Fr n0 n1 (fun k => .let (D k) k) := by
  intro k hk hout
  obtain ⟨l, hl, e⟩ := keys_let_sub (D k) k
  simp only [e]
  rw [hD] at hl
  refine ⟨?_, fun y hy => ?_⟩
  · refine List.nodup_append.mpr ⟨(List.nodup_singleton x).sublist hl, hk, ?_⟩
    intro a ha b hb e
    subst e
    have := hl.subset ha
    simp only [List.mem_singleton] at this
    subst this
    exact hout a hb hx
  · rcases List.mem_append.mp hy with hy | hy
    · have := hl.subset hy
      simp only [List.mem_singleton] at this
      subst this
      exact .inr hx
    · exact .inl hy

theorem Fr.letV {n0 n1 : Nat} {x : FVarId} (hx : InRange n0 n1 x) (v : LetValue .impure) :
    Fr n0 n1 (PassB.letV x v) :=
  Fr.let hx (fun _ => { fvarId := x, binderName := `x, type := tobjTy, value := v }) fun _ => rfl

theorem Fr.letU8 {n0 n1 : Nat} {x : FVarId} (hx : InRange n0 n1 x) (v : LetValue .impure) :
    Fr n0 n1 (N.letU8 x v) := by
  unfold N.letU8
  exact Fr.let hx _ fun _ => rfl

theorem Fr.unreach (n0 n1 : Nat) : Fr n0 n1 (fun _ => Code.unreach tobjTy) := by
  intro k _ _
  simp [keys_unreach]

/-- Closed code whose binders are distinct and lie in the range `[n0, n1)`. -/
def CodeU (n0 n1 : Nat) (c : Code .impure) : Prop :=
  (keys c).Nodup ∧ ∀ y ∈ keys c, InRange n0 n1 y

/-- A join point of one parameter `r` bound around the code `cs`. -/
theorem Fr.jp {n0 n1 : Nat} {j r : FVarId} {nm : Name} {ty : Lean.Expr} {cs : Code .impure}
    (hr : InRange n0 n1 r) (hcs : CodeU n0 n1 cs) (hrc : r ∉ keys cs) :
    Fr n0 n1 (fun k => .jp (.mk j nm #[mkParam r] ty k) cs) := by
  intro k hk hout
  rw [keys_jp]
  rw [show (FunDecl.mk j nm #[mkParam r] ty k).value = k from rfl]
  generalize hP : (List.filterMap _ (FunDecl.mk j nm #[mkParam r] ty k).params.toList).map Prod.fst
    = P
  have hP' : P.Sublist [r] := by
    subst hP
    simp only [FunDecl.params, List.toList_toArray]
    simp [mkParam, rtyOf_tobjTy]
  have hPr : ∀ y ∈ P, y = r := fun y hy => by simpa using hP'.subset hy
  refine ⟨?_, fun y hy => ?_⟩
  · refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨(List.nodup_singleton r).sublist hP', hk,
      ?_⟩, hcs.1, ?_⟩
    · intro a ha b hb e
      subst e
      rw [hPr a ha] at hb
      exact hout r hb hr
    · intro a ha b hb e
      subst e
      rcases List.mem_append.mp ha with ha | ha
      · rw [hPr a ha] at hb
        exact hrc hb
      · exact hout a ha (hcs.2 a hb)
  · rcases List.mem_append.mp hy with hy | hy
    · rcases List.mem_append.mp hy with hy | hy
      · rw [hPr y hy]; exact .inr hr
      · exact .inl hy
    · exact .inr (hcs.2 y hy)

/-! ## Declarations and states -/

/-- The parameters and the binders of the body of a declaration are pairwise distinct. -/
def DeclU (d : Decl .impure) : Prop :=
  match d.value with
  | .code b => (d.params.toList.map (·.fvarId) ++ keys b).Nodup
  | .extern _ => True

theorem params_mkDecl (f : Name) (ps : List FVarId) (b : Code .impure) :
    (mkDecl f ps b).params.toList.map (·.fvarId) = ps := by
  simp [mkDecl, Function.comp_def, mkParam]

theorem DeclU.mkDecl {f : Name} {ps : List FVarId} {b : Code .impure}
    (h : (ps ++ keys b).Nodup) : DeclU (mkDecl f ps b) := by
  unfold DeclU
  rw [show (PassB.mkDecl f ps b).value = .code b from rfl, params_mkDecl]
  exact h

/-- The declarations of the state have distinct binders. -/
def StU (st : St) : Prop := ∀ d ∈ st.decls.toList, DeclU d

/-! ## The invariant of an action -/

/-- A successful run of `x` from `st` keeps `StU`, does not decrease the counter, and its
result satisfies `Q` at the counters before and after. -/
structure InvU {α : Type} (lenv : GlobalDeclarations) (Q : Nat → Nat → α → Prop) (x : M α) :
    Prop where
  run : ∀ st a st', runM x lenv st = .ok (a, st') → StU st →
    st.nextVar ≤ st'.nextVar ∧ StU st' ∧ Q st.nextVar st'.nextVar a

variable {lenv : GlobalDeclarations}

theorem InvU.bind {α β : Type} {Q : Nat → Nat → α → Prop} {R : Nat → Nat → β → Prop} {x : M α}
    {f : α → M β} (hx : InvU lenv Q x)
    (hf : ∀ n0 n1 a, n0 ≤ n1 → Q n0 n1 a → InvU lenv (fun m n2 b => m = n1 → R n0 n2 b) (f a)) :
    InvU lenv R (x >>= f) := by
  refine ⟨fun st b st'' h hs => ?_⟩
  obtain ⟨a, st', h1, h2⟩ := runM_bind_ok.mp h
  obtain ⟨l1, hs', ha⟩ := hx.run _ _ _ h1 hs
  obtain ⟨l2, hs'', hb⟩ := (hf _ _ a l1 ha).run _ _ _ h2 hs'
  exact ⟨Nat.le_trans l1 l2, hs'', hb rfl⟩

theorem InvU.pure {α : Type} {Q : Nat → Nat → α → Prop} {a : α} (h : ∀ n, Q n n a) :
    InvU lenv Q (Pure.pure a : M α) := by
  refine ⟨fun st b st' hr hs => ?_⟩
  obtain ⟨rfl, rfl⟩ := runM_pure_ok.mp hr
  exact ⟨Nat.le_refl _, hs, h _⟩

theorem InvU.mono {α : Type} {Q Q' : Nat → Nat → α → Prop} {x : M α} (hx : InvU lenv Q x)
    (h : ∀ n0 n1 a, n0 ≤ n1 → Q n0 n1 a → Q' n0 n1 a) : InvU lenv Q' x :=
  ⟨fun st a st' hr hs => let r := hx.run st a st' hr hs; ⟨r.1, r.2.1, h _ _ a r.1 r.2.2⟩⟩

theorem InvU.throw' {α : Type} {Q : Nat → Nat → α → Prop} (e : PassBError) :
    InvU lenv Q (MonadExceptOf.throw e : M α) := ⟨fun _ _ _ h => by cases h⟩

theorem InvU.throw {α : Type} {Q : Nat → Nat → α → Prop} (e : PassBError) :
    InvU lenv Q (MonadExcept.throw e : M α) := ⟨fun _ _ _ h => by cases h⟩

theorem InvU.read :
    InvU lenv (fun n0 n1 a => n1 = n0 ∧ a = lenv) (MonadReader.read : M GlobalDeclarations) :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨Nat.le_refl _, hs, rfl, rfl⟩⟩

theorem InvU.freshVar :
    InvU lenv (fun n0 n1 x => x = pbVar n0 ∧ n1 = n0 + 1) PassB.freshVar :=
  ⟨fun st _ _ h hs => by cases h; exact ⟨Nat.le_succ _, hs, rfl, rfl⟩⟩

theorem InvU.freshFun (hint : Name) : InvU lenv (fun n0 n1 _ => n1 = n0) (PassB.freshFun hint) :=
  ⟨fun st _ _ h hs => by cases h; exact ⟨Nat.le_refl _, hs, rfl⟩⟩

theorem InvU.recordOrigin (f : Name) (o : Origin) :
    InvU lenv (fun n0 n1 _ => n1 = n0) (PassB.recordOrigin f o) :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨Nat.le_refl _, hs, rfl⟩⟩

theorem InvU.emitDecl {d : Decl .impure} (hd : DeclU d) :
    InvU lenv (fun n0 n1 _ => n1 = n0) (PassB.emitDecl d) := by
  refine ⟨fun st _ st' h hs => ?_⟩
  cases h
  refine ⟨Nat.le_refl _, fun d' hd' => ?_, rfl⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd'
  rcases hd' with h' | rfl
  · exact hs d' h'
  · exact hd

theorem InvU.bindV (v : LetValue .impure) :
    InvU lenv (fun n0 n1 p => n1 = n0 + 1 ∧ p = (PassB.letV (pbVar n0) v, pbVar n0))
      (PassB.bindV v) := by
  unfold PassB.bindV
  exact InvU.bind InvU.freshVar fun n0 n1 x _ ⟨hx, hn⟩ =>
    InvU.pure fun n e => by subst e hx hn; exact ⟨rfl, rfl⟩

/-- `bindV` as a context of its range. -/
theorem InvU.bindV' (v : LetValue .impure) :
    InvU lenv (fun n0 n1 p => Fr n0 n1 p.1 ∧ InRange n0 n1 p.2) (PassB.bindV v) :=
  InvU.mono (InvU.bindV v) fun n0 n1 p _ ⟨hn, hp⟩ => by
    subst hn hp
    exact ⟨Fr.letV (inRange_fresh n0) v, inRange_fresh n0⟩

theorem nodup_pbVars (n k : Nat) : ((List.range k).map fun i => pbVar (n + i)).Nodup := by
  refine List.Nodup.map (fun a b e => ?_) List.nodup_range
  rw [pbVar_inj] at e
  omega

theorem InvU.mapM_fresh {α : Type} (l : List α) :
    InvU lenv (fun n0 n1 ys => n1 = n0 + l.length ∧ ys.Nodup ∧ ∀ y ∈ ys, InRange n0 n1 y)
      (l.mapM fun _ => PassB.freshVar) := by
  refine ⟨fun st ys st' h hs => ?_⟩
  obtain ⟨rfl, rfl⟩ := runM_freshVars l h
  refine ⟨by simp, hs, rfl, nodup_pbVars _ _, fun y hy => ?_⟩
  simp only [List.mem_map, List.mem_range] at hy
  obtain ⟨i, hi, rfl⟩ := hy
  exact ⟨_, rfl, by omega, by simp only; omega⟩

theorem InvU.mapM_same {α β : Type} {f : α → M β}
    (hf : ∀ a, InvU lenv (fun n0 n1 _ => n1 = n0) (f a)) :
    ∀ l : List α, InvU lenv (fun n0 n1 _ => n1 = n0) (l.mapM f)
  | [] => InvU.pure fun _ => rfl
  | a :: l => by
    simp only [List.mapM_cons]
    exact InvU.bind (hf a) fun _ _ _ _ h1 => InvU.bind (InvU.mapM_same hf l) fun _ _ _ _ h2 =>
      InvU.pure fun _ e2 e1 => by omega

theorem InvU.forIn {α β : Type} {f : α → β → M (ForInStep β)}
    (hf : ∀ a b, InvU lenv (fun _ _ _ => True) (f a b)) :
    ∀ (l : List α) (b : β), InvU lenv (fun _ _ _ => True) (ForIn.forIn l b f)
  | [], b => by simpa using (InvU.pure (fun _ => trivial) : InvU lenv (fun _ _ (_ : β) => True) (Pure.pure b))
  | a :: l, b => by
    simp only [List.forIn_cons]
    refine InvU.bind (hf a b) fun _ _ r _ _ => ?_
    cases r with
    | done b' => exact InvU.pure fun _ _ => trivial
    | yield b' => exact InvU.mono (InvU.forIn hf l b') fun _ _ _ _ _ _ => trivial

/-- A loop whose body extends a relation `I` between a start counter, the current counter and
the accumulator. -/
theorem InvU.forInR {α β : Type} {I : Nat → Nat → β → Prop} {f : α → β → M (ForInStep β)}
    (hf : ∀ a b, InvU lenv (fun m m' r => ∀ n0, n0 ≤ m → I n0 m b → I n0 m' r.value) (f a b)) :
    ∀ (l : List α) (b : β),
      InvU lenv (fun m m' r => ∀ n0, n0 ≤ m → I n0 m b → I n0 m' r) (ForIn.forIn l b f)
  | [], b => by
    simpa using (InvU.pure (fun _ _ _ h => h) :
      InvU lenv (fun m m' (r : β) => ∀ n0, n0 ≤ m → I n0 m b → I n0 m' r) (Pure.pure b))
  | a :: l, b => by
    simp only [List.forIn_cons]
    refine InvU.bind (hf a b) fun m1 m2 r h12 hr => ?_
    cases r with
    | done b' => exact InvU.pure fun n e n0 h0 hI => by subst e; exact hr n0 h0 hI
    | yield b' =>
      exact InvU.mono (InvU.forInR hf l b') fun m n2 r' hm h e n0 h0 hI => by
        subst e
        exact h n0 (by omega) (hr n0 h0 hI)

/-! ## Runs from a given counter -/

/-- `InvU` for the runs that start at counter `n0`; `Q` at the final counter. -/
def InvUAt {α : Type} (lenv : GlobalDeclarations) (n0 : Nat) (Q : Nat → α → Prop) (x : M α) :
    Prop :=
  ∀ st a st', st.nextVar = n0 → runM x lenv st = .ok (a, st') → StU st →
    n0 ≤ st'.nextVar ∧ StU st' ∧ Q st'.nextVar a

theorem InvU.of_at {α : Type} {Q : Nat → Nat → α → Prop} {x : M α}
    (h : ∀ n0, InvUAt lenv n0 (Q n0) x) : InvU lenv Q x :=
  ⟨fun st a st' hr hs => h st.nextVar st a st' rfl hr hs⟩

theorem InvUAt.of {α : Type} {Q : Nat → Nat → α → Prop} {x : M α} {n0 : Nat}
    (h : InvU lenv Q x) : InvUAt lenv n0 (Q n0) x :=
  fun st a st' e hr hs => e ▸ h.run st a st' hr hs

theorem InvUAt.bind {α β : Type} {n0 : Nat} {Q : Nat → Nat → α → Prop} {R : Nat → β → Prop}
    {x : M α} {f : α → M β} (hx : InvU lenv Q x)
    (hf : ∀ n1 a, n0 ≤ n1 → Q n0 n1 a → InvUAt lenv n1 R (f a)) : InvUAt lenv n0 R (x >>= f) := by
  intro st b st'' e h hs
  obtain ⟨a, st', h1, h2⟩ := runM_bind_ok.mp h
  obtain ⟨l1, hs', ha⟩ := hx.run _ _ _ h1 hs
  rw [e] at l1 ha
  obtain ⟨l2, hs'', hb⟩ := hf _ a l1 ha st' b st'' rfl h2 hs'
  exact ⟨Nat.le_trans l1 l2, hs'', hb⟩

theorem InvUAt.pure {α : Type} {n0 : Nat} {Q : Nat → α → Prop} {a : α} (h : Q n0 a) :
    InvUAt lenv n0 Q (Pure.pure a : M α) := by
  intro st b st' e hr hs
  obtain ⟨rfl, rfl⟩ := runM_pure_ok.mp hr
  exact ⟨e ▸ Nat.le_refl _, hs, e ▸ h⟩

theorem InvUAt.throw' {α : Type} {n0 : Nat} {Q : Nat → α → Prop} (e : PassBError) :
    InvUAt lenv n0 Q (MonadExceptOf.throw e : M α) := fun _ _ _ _ h => by cases h

theorem InvUAt.throw {α : Type} {n0 : Nat} {Q : Nat → α → Prop} (e : PassBError) :
    InvUAt lenv n0 Q (MonadExcept.throw e : M α) := fun _ _ _ _ h => by cases h

theorem InvUAt.mono {α : Type} {n0 : Nat} {Q Q' : Nat → α → Prop} {x : M α}
    (hx : InvUAt lenv n0 Q x) (h : ∀ n1 a, n0 ≤ n1 → Q n1 a → Q' n1 a) : InvUAt lenv n0 Q' x :=
  fun st a st' e hr hs => let r := hx st a st' e hr hs; ⟨r.1, r.2.1, h _ a r.1 r.2.2⟩

/-! ## The helpers of `compileTerm` -/

/-- The invariant of a compiled term: its context is fresh in its counter range. -/
abbrev QT : Nat → Nat → Ctx × Atom → Prop := fun n0 n1 p => Fr n0 n1 p.1

theorem InvU.materialize (a : Atom) :
    InvU lenv (fun n0 n1 p => Fr n0 n1 p.1) (PassB.materialize a) := by
  unfold PassB.materialize
  split
  · exact InvU.pure fun n => Fr.id n n
  · split
    · exact InvU.mono (InvU.bindV' _) fun _ _ _ _ h => h.1
    · refine InvU.bind InvU.read fun n0 n1 l _ ⟨hn, _⟩ => ?_
      subst hn
      exact InvU.mono (InvU.bindV' _) fun _ _ _ _ h e => by subst e; exact h.1

theorem InvU.mat (c : Ctx) (a : Atom) :
    InvU lenv (fun n0 n1 q => ∀ b, b ≤ n0 → Fr b n0 c → Fr b n1 q.1) (PassB.mat (c, a)) := by
  unfold PassB.mat
  refine InvU.bind (InvU.materialize a) fun n0 n1 p h01 hc => ?_
  obtain ⟨c', x⟩ := p
  exact InvU.pure fun n e b hb hcb => by
    subst e
    exact (show Fr b n (c ∘ c') from Fr.comp hcb hc hb h01)

theorem InvU.boxV : InvU lenv (fun n0 n1 p => Fr n0 n1 p.1) PassB.boxV :=
  InvU.mono (InvU.bindV' _) fun _ _ _ _ h => h.1

theorem InvU.boxes : ∀ n, InvU lenv (fun n0 n1 p => Fr n0 n1 p.1) (PassB.boxes n)
  | 0 => InvU.pure fun n => Fr.id n n
  | n + 1 => by
    unfold PassB.boxes
    refine InvU.bind InvU.boxV fun n0 n1 p h01 hc => ?_
    obtain ⟨c, x⟩ := p
    refine InvU.bind (InvU.boxes n) fun m n2 q h12 hc' => ?_
    obtain ⟨cs, xs⟩ := q
    exact InvU.pure fun k e1 e2 => by
      subst e1 e2
      exact (Fr.comp hc hc' (by omega) (by omega) : Fr _ _ (c ∘ cs))

theorem InvU.lookupAll (Γ : List FVarId) (is : List Nat) :
    InvU lenv (fun n0 n1 _ => n1 = n0) (PassB.lookupAll Γ is) := by
  unfold PassB.lookupAll
  refine InvU.mapM_same (fun i => ?_) is
  split
  · exact InvU.pure fun _ => rfl
  · exact InvU.throw' _

theorem InvU.ctorArity (ind : InductiveId) (c : Nat) :
    InvU lenv (fun n0 n1 _ => n1 = n0) (PassB.ctorArity ind c) := by
  unfold PassB.ctorArity
  refine InvU.bind InvU.read fun n0 n1 l _ ⟨hn, _⟩ => ?_
  split
  · exact InvU.pure fun n e => by omega
  · exact InvU.throw' _

theorem keys_letV (x : FVarId) (v : LetValue .impure) (k : Code .impure) :
    keys (PassB.letV x v k) = x :: keys k := by
  rw [PassB.letV, keys_let]
  rfl

theorem InvU.boolConv (s : FVarId) :
    InvU lenv (fun n0 n1 p => Fr n0 n1 p.1) (N.boolConv s) := by
  unfold N.boolConv
  dsimp only
  refine InvU.bind InvU.freshVar fun n0 n1 j _ ⟨hj, hn1⟩ => ?_
  refine InvU.bind InvU.freshVar fun m1 n2 r _ ⟨hr, hn2⟩ => ?_
  refine InvU.bind InvU.freshVar fun m2 n3 y0 _ ⟨hy0, hn3⟩ => ?_
  refine InvU.bind InvU.freshVar fun m3 n4 y1 _ ⟨hy1, hn4⟩ => ?_
  refine InvU.pure fun n e4 e3 e2 e1 => ?_
  subst e1 e2 e3 e4 hj hr hy0 hy1 hn1 hn2 hn3 hn4
  refine Fr.jp ⟨n0 + 1, rfl, by omega, by omega⟩ ⟨?_, ?_⟩ ?_
  · show (keys (.cases ⟨_, _, s, [_, _].toArray⟩)).Nodup
    rw [keys_cases]
    simp only [List.flatMap_cons, List.flatMap_nil, Alt.getCode, keys_letV, keys_jmp,
      List.append_nil, List.singleton_append]
    simp [pbVar_inj]
  · show ∀ y ∈ keys (.cases ⟨_, _, s, [_, _].toArray⟩), _
    rw [keys_cases]
    simp only [List.flatMap_cons, List.flatMap_nil, Alt.getCode, keys_letV, keys_jmp,
      List.append_nil, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl | rfl)
    · exact ⟨n0 + 1 + 1, rfl, by omega, by omega⟩
    · exact ⟨n0 + 1 + 1 + 1, rfl, by omega, by omega⟩
  · show pbVar (n0 + 1) ∉ keys (.cases ⟨_, _, s, [_, _].toArray⟩)
    rw [keys_cases]
    simp only [List.flatMap_cons, List.flatMap_nil, Alt.getCode, keys_letV, keys_jmp,
      List.append_nil, List.singleton_append]
    simp [pbVar_inj]

theorem InvU.natCall (op : NatOp) (xs : List FVarId) :
    InvU lenv (fun n0 n1 p => Fr n0 n1 p.1) (N.natCall op xs) := by
  unfold N.natCall
  split
  · refine InvU.bind InvU.freshVar fun n0 n1 s _ ⟨hs, hn1⟩ => ?_
    refine InvU.bind (InvU.boolConv s) fun m n2 p h12 hc => ?_
    obtain ⟨c2, r⟩ := p
    refine InvU.pure fun n e2 e1 => ?_
    subst e1 e2 hs hn1
    exact (Fr.comp (Fr.letU8 (inRange_fresh _) _) hc (by omega) (by omega) : Fr _ _ (_ ∘ c2))
  · split
    · refine InvU.bind InvU.freshVar fun n0 n1 s _ ⟨hs, hn1⟩ => ?_
      refine InvU.bind (InvU.boolConv s) fun m n2 p h12 hc => ?_
      obtain ⟨c2, r⟩ := p
      refine InvU.bind InvU.boxV fun m2 n3 q h23 hc3 => ?_
      obtain ⟨c3, bx⟩ := q
      refine InvU.bind (InvU.bindV' _) fun m3 n4 u h34 ⟨hc4, _⟩ => ?_
      refine InvU.pure fun n e4 e3 e2 e1 => ?_
      subst e1 e2 e3 e4 hs hn1
      exact (Fr.comp (Fr.letU8 (inRange_fresh _) _) (Fr.comp hc (Fr.comp hc3 hc4 (by omega)
        (by omega)) (by omega) (by omega)) (by omega) (by omega) : Fr _ _ (_ ∘ c2 ∘ c3 ∘ _))
    · exact InvU.mono (InvU.bindV' _) fun _ _ _ _ h => h.1

theorem InvU.appGenK {cf ca : M (Ctx × Atom)} (hf : InvU lenv QT cf) (ha : InvU lenv QT ca) :
    InvU lenv QT (N.appGenK cf ca) := by
  unfold N.appGenK
  refine InvU.bind hf fun n0 n1 p h01 hp => ?_
  obtain ⟨c1, a1⟩ := p
  refine InvU.bind ha fun m1 n2 q h12 hq => ?_
  obtain ⟨c0, a0⟩ := q
  refine InvU.bind (InvU.mat c0 a0) fun m2 n3 r h23 hr => ?_
  obtain ⟨c2, xa⟩ := r
  dsimp only
  split
  · split
    · refine InvU.bind (InvU.bindV' _) fun m3 n4 u h34 ⟨hu, _⟩ => ?_
      refine InvU.pure fun n e4 e3 e2 e1 => ?_
      subst e1 e2 e3 e4
      exact (Fr.comp hp (Fr.comp (hr _ (by omega) hq) hu (by omega) (by omega)) (by omega)
        (by omega) : Fr _ _ (c1 ∘ c2 ∘ _))
    · split
      · refine InvU.pure fun n e3 e2 e1 => ?_
        subst e1 e2 e3
        exact (Fr.comp hp (hr _ (by omega) hq) (by omega) (by omega) : Fr _ _ (c1 ∘ c2))
      · exact InvU.throw _
  · refine InvU.bind (InvU.bindV' _) fun m3 n4 u h34 ⟨hu, _⟩ => ?_
    refine InvU.pure fun n e4 e3 e2 e1 => ?_
    subst e1 e2 e3 e4
    exact (Fr.comp hp (Fr.comp (hr _ (by omega) hq) hu (by omega) (by omega)) (by omega)
      (by omega) : Fr _ _ (c1 ∘ c2 ∘ _))

theorem InvU.appConst (kn : Kername) {ca cf : M (Ctx × Atom)}
    (ha : InvU lenv QT ca) (hf : InvU lenv QT cf) : InvU lenv QT (N.appConst kn ca cf) := by
  unfold N.appConst
  refine InvU.bind InvU.read fun n0 n1 l h01 ⟨hn, hl⟩ => ?_
  subst hl
  rw [hn]
  split
  · refine InvU.bind ha fun m1 n2 q h12 hq => ?_
    obtain ⟨c0, a0⟩ := q
    refine InvU.bind (InvU.mat c0 a0) fun m2 n3 r h23 hr => ?_
    obtain ⟨c2, xa⟩ := r
    refine InvU.bind (InvU.natCall _ _) fun m3 n4 u h34 hu => ?_
    obtain ⟨c3, y⟩ := u
    refine InvU.pure fun n e4 e3 e2 e1 => ?_
    subst e1 e2 e3 e4
    exact (Fr.comp (hr _ (by omega) hq) hu (by omega) (by omega) : Fr _ _ (c2 ∘ c3))
  · exact InvU.mono (InvU.appGenK hf ha) fun m n2 p _ h e => by subst e; exact h

theorem InvU.appConst2 (kn : Kername) {c0 ca cf : M (Ctx × Atom)}
    (h0 : InvU lenv QT c0) (ha : InvU lenv QT ca) (hf : InvU lenv QT cf) :
    InvU lenv QT (N.appConst2 kn c0 ca cf) := by
  unfold N.appConst2
  refine InvU.bind InvU.read fun n0 n1 l h01 ⟨hn, hl⟩ => ?_
  subst hl
  rw [hn]
  split
  · refine InvU.bind h0 fun m1 n2 q h12 hq => ?_
    obtain ⟨c0', a0⟩ := q
    refine InvU.bind (InvU.mat c0' a0) fun m2 n3 r h23 hr => ?_
    obtain ⟨cx, x0⟩ := r
    refine InvU.bind ha fun m3 n4 q' h34 hq' => ?_
    obtain ⟨ca', aa⟩ := q'
    refine InvU.bind (InvU.mat ca' aa) fun m4 n5 r' h45 hr' => ?_
    obtain ⟨cy, xa⟩ := r'
    refine InvU.bind (InvU.natCall _ _) fun m5 n6 u h56 hu => ?_
    obtain ⟨c3, y⟩ := u
    refine InvU.pure fun n e6 e5 e4 e3 e2 e1 => ?_
    subst e1 e2 e3 e4 e5 e6
    exact (Fr.comp (hr _ (by omega) hq) (Fr.comp (hr' _ (by omega) hq') hu (by omega)
      (by omega)) (by omega) (by omega) : Fr _ _ (cx ∘ cy ∘ c3))
  · exact InvU.mono (InvU.appGenK hf ha) fun m n2 p _ h e => by subst e; exact h

theorem InvU.fixVals (fs : List Name) (qs : List FVarId) :
    InvU lenv (fun n0 n1 p => Fr n0 n1 p.1) (PassB.fixVals fs qs) := by
  unfold PassB.fixVals
  dsimp only
  refine InvU.bind (InvU.forInR (I := fun a b (r : Ctx × List FVarId) => Fr a b r.1)
    (fun i r => ?_) _ _) fun n0 n1 r h01 hr => InvU.pure fun n e => by
      subst e; exact hr n0 (Nat.le_refl _) (Fr.id n0 n0)
  refine InvU.bind (InvU.bindV' _) fun m m' u hm ⟨hu, _⟩ => ?_
  exact InvU.pure fun n e a ha hI => by
    subst e
    exact (Fr.comp hI hu ha hm : Fr _ _ (r.1 ∘ u.1))

theorem InvU.fixPrelude (n : Nat) (fvs : List Nat) (fs : List Name) :
    InvU lenv (fun n0 n1 p => ∃ m, n0 ≤ m ∧ m ≤ n1 ∧ (p.1 ++ [p.2.1]).Nodup ∧
      (∀ y ∈ p.1 ++ [p.2.1], InRange n0 m y) ∧ Fr m n1 p.2.2.1) (PassB.fixPrelude n fvs fs) := by
  unfold PassB.fixPrelude
  refine InvU.bind (InvU.mapM_fresh fvs) fun n0 n1 qs h01 ⟨hn1, hnd, hqs⟩ => ?_
  refine InvU.bind InvU.freshVar fun m1 n2 x h12 ⟨hx, hn2⟩ => ?_
  refine InvU.bind (InvU.fixVals fs qs) fun m2 n3 p h23 hp => ?_
  obtain ⟨cv, ys⟩ := p
  refine InvU.pure fun k e3 e2 e1 => ?_
  subst m1 m2 k hx hn2
  refine ⟨n1 + 1, by omega, h23, ?_, ?_, hp⟩
  · refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun a ha b hb e => ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    subst e
    obtain ⟨m, e, _, h⟩ := hqs _ ha
    rw [pbVar_inj] at e
    omega
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact (hqs y hy).mono (Nat.le_refl _) (by omega)
    · simp only [List.mem_singleton] at hy
      subst hy
      exact ⟨n1, rfl, h01, by omega⟩

theorem keys_projs (pars : Nat) (x : FVarId) (k : Code .impure) :
    ∀ l : List (Nat × FVarId), keys (l.foldr (fun (iy : Nat × FVarId) acc =>
        PassB.letV iy.2 (LetValue.oproj (pars + iy.1) x) ∘ acc) _root_.id k) =
      l.map Prod.snd ++ keys k
  | [] => rfl
  | (i, y) :: l => by
    simp only [List.foldr_cons, Function.comp_apply, List.map_cons, List.cons_append]
    rw [keys_letV, keys_projs pars x k l]

/-- The projections of the fields of an alternative. -/
theorem Fr.projs {n0 n1 : Nat} (pars : Nat) (x : FVarId) (l : List (Nat × FVarId))
    (hnd : (l.map Prod.snd).Nodup) (hr : ∀ p ∈ l, InRange n0 n1 p.2) :
    Fr n0 n1 (l.foldr (fun (iy : Nat × FVarId) acc =>
        PassB.letV iy.2 (LetValue.oproj (pars + iy.1) x) ∘ acc) _root_.id) := by
  intro k hk hout
  rw [keys_projs]
  have hr' : ∀ y ∈ l.map Prod.snd, InRange n0 n1 y := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact hr p hp
  refine ⟨List.nodup_append.mpr ⟨hnd, hk, fun a ha b hb e => ?_⟩, fun y hy => ?_⟩
  · subst e
    exact hout a hb (hr' a ha)
  · rcases List.mem_append.mp hy with hy | hy
    · exact .inr (hr' y hy)
    · exact .inl hy

/-! ## The compilation of terms -/

/-- The binders of the alternatives of a `case`. -/
def altKeys (alts : List (Alt .impure)) : List FVarId := alts.flatMap fun a => keys a.getCode

/-- The invariant of the compilation of the alternatives: their binders are distinct and lie in
the counter range. -/
abbrev QA : Nat → Nat → List (Alt .impure) → Prop := fun n0 n1 alts =>
  (altKeys alts).Nodup ∧ ∀ y ∈ altKeys alts, InRange n0 n1 y

theorem map_snd_zip_sublist {α β : Type} : ∀ (a : List α) (b : List β),
    ((a.zip b).map Prod.snd).Sublist b
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: a, y :: b => by
    simp only [List.zip_cons_cons, List.map_cons]
    exact (map_snd_zip_sublist a b).cons_cons y

/-- The body of an emitted declaration: parameters from `[a, m)`, the context fresh in `[m, b)`,
the continuation without binders. -/
theorem nodup_body {a m b : Nat} {ps : List FVarId} {c : Ctx} (hps : ps.Nodup)
    (hin : ∀ y ∈ ps, InRange a m y) (hc : Fr m b c) {k : Code .impure} (hk : keys k = []) :
    (ps ++ keys (c k)).Nodup := by
  obtain ⟨hn, hm⟩ := hc k (by rw [hk]; exact List.nodup_nil) (by rw [hk]; simp)
  refine List.nodup_append.mpr ⟨hps, hn, fun y hy z hz e => ?_⟩
  subst e
  rcases hm y hz with h | h
  · rw [hk] at h; cases h
  · obtain ⟨m1, e1, _, h1⟩ := hin y hy
    obtain ⟨m2, e2, h2, _⟩ := h
    rw [e1, pbVar_inj] at e2
    omega

/-- The code of a non-propositional `case`: its join point `j`, the result parameter `r` and the
alternatives compiled after `r`. -/
theorem Fr.caseJp {n0 n1 n2 : Nat} {j x : FVarId} {alts : List (Alt .impure)}
    (h01 : n0 < n1) (h12 : n1 ≤ n2) (halts : QA n1 n2 alts) :
    Fr n0 n2 (fun k => .jp (.mk j `jp #[mkParam (pbVar n0)] tobjTy k)
      (.cases ⟨`passB, tobjTy, x, alts.toArray⟩)) := by
  refine Fr.jp ⟨n0, rfl, Nat.le_refl _, by omega⟩ ⟨?_, ?_⟩ ?_
  · rw [keys_cases]; exact halts.1
  · rw [keys_cases]; exact fun y hy => (halts.2 y hy).mono (by omega) (Nat.le_refl _)
  · rw [keys_cases]
    intro hm
    obtain ⟨m, e, h, _⟩ := halts.2 _ hm
    rw [pbVar_inj] at e
    omega

set_option maxHeartbeats 4000000 in
mutual
theorem compileTerm_fresh (Γ : List FVarId) : ∀ t, InvU lenv QT (compileTerm Γ t)
  | .box => by
    simp only [compileTerm]
    exact InvU.bind InvU.boxV fun n0 n1 p _ hp => InvU.pure fun n e => by subst e; exact hp
  | .bvar i => by
    simp only [compileTerm]
    split
    · exact InvU.pure fun n => Fr.id n n
    · exact InvU.throw' _
  | .fvar _ => by simp only [compileTerm]; exact InvU.throw' _
  | .prim ⟨.primInt, _⟩ => by
    simp only [compileTerm]
    exact InvU.bind (InvU.bindV' _) fun n0 n1 p _ hp => InvU.pure fun n e => by subst e; exact hp.1
  | .lambda na b => by
    refine InvU.of_at fun n0 => ?_
    simp only [compileTerm]
    split
    · exact InvUAt.bind (InvU.bindV' _) fun n1 p _ hp => InvUAt.pure hp.1
    · refine InvUAt.bind (InvU.lookupAll _ _) fun n1 us h01 hn1 => ?_
      refine InvUAt.bind (InvU.freshFun _) fun n2 f h12 hn2 => ?_
      refine InvUAt.bind (InvU.recordOrigin _ _) fun n3 _ h23 hn3 => ?_
      refine InvUAt.bind (InvU.mapM_fresh _) fun n4 ps h34 ⟨hn4, hnd, hps⟩ => ?_
      refine InvUAt.bind InvU.freshVar fun n5 x h45 ⟨hx, hn5⟩ => ?_
      refine InvUAt.bind (compileTerm_fresh _ b) fun n6 q h56 hq => ?_
      obtain ⟨c0, a0⟩ := q
      refine InvUAt.bind (InvU.mat c0 a0) fun n7 r h67 hr => ?_
      obtain ⟨cb, rv⟩ := r
      have hcb : Fr n5 n7 cb := hr n5 (by omega) hq
      have hpx : (ps ++ [x]).Nodup ∧ ∀ y ∈ ps ++ [x], InRange n3 n5 y := by
        refine ⟨List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun a ha b hb e => ?_⟩,
          fun y hy => ?_⟩
        · simp only [List.mem_singleton] at hb
          subst hb e hx
          obtain ⟨m, e, _, h⟩ := hps _ ha
          rw [pbVar_inj] at e
          omega
        · rcases List.mem_append.mp hy with hy | hy
          · exact (hps y hy).mono (Nat.le_refl _) (by omega)
          · simp only [List.mem_singleton] at hy
            subst hy hx
            exact ⟨n4, rfl, by omega, by omega⟩
      refine InvUAt.bind (InvU.emitDecl (DeclU.mkDecl (f := f) (ps := ps ++ [x])
        (nodup_body hpx.1 hpx.2 hcb (keys_return rv)))) fun n8 _ h78 hn8 => ?_
      exact InvUAt.bind (InvU.bindV' _) fun n9 p _ hp => InvUAt.pure (hp.1.mono (by omega)
        (Nat.le_refl _))
  | .letIn _ b0 b1 => by
    refine InvU.of_at fun n0 => ?_
    simp only [compileTerm]
    refine InvUAt.bind (compileTerm_fresh Γ b0) fun n1 q h01 hq => ?_
    obtain ⟨c0, a0⟩ := q
    refine InvUAt.bind (InvU.mat c0 a0) fun n2 r h12 hr => ?_
    obtain ⟨cx, x⟩ := r
    refine InvUAt.bind (compileTerm_fresh (x :: Γ) b1) fun n3 p h23 hp => ?_
    obtain ⟨c1, a1⟩ := p
    exact InvUAt.pure (Fr.comp (hr n0 (by omega) hq) hp (by omega) (by omega) : Fr n0 n3 (cx ∘ c1))
  | .app f a => by
    have ihf := compileTerm_fresh Γ f
    have iha := compileTerm_fresh Γ a
    rcases app_shape f with ⟨kn, rfl⟩ | ⟨kn, a0, rfl⟩ | h
    · rw [compileTerm_app_const]; exact InvU.appConst kn iha ihf
    · rw [compileTerm_app_app_const]; exact InvU.appConst2 kn (compileTerm_fresh Γ a0) iha ihf
    · rw [compileTerm_app_gen Γ a h]; exact InvU.appGenK ihf iha
  | .const kn => by
    refine InvU.of_at fun n0 => ?_
    simp only [compileTerm]
    refine InvUAt.bind InvU.read fun n1 l h01 ⟨hn1, hl⟩ => ?_
    subst l hn1
    split
    · refine InvUAt.bind InvU.read fun n2 l h12 ⟨hn2, hl⟩ => ?_
      subst l hn2
      exact InvUAt.bind (InvU.bindV' _) fun n3 p _ hp => InvUAt.pure hp.1
    · split
      · exact InvUAt.bind (InvU.bindV' _) fun n3 p _ hp => InvUAt.pure hp.1
      · exact InvUAt.throw' _
    · exact InvUAt.throw' _
  | .construct _ _ List.nil => by
    simp only [compileTerm]
    exact InvU.bind (InvU.ctorArity _ _) fun n0 n1 _ _ hn => InvU.pure fun n e => Fr.id _ _
  | .construct _ _ (_ :: _) => by simp only [compileTerm]; exact InvU.throw' _
  | .proj p d => by
    refine InvU.of_at fun n0 => ?_
    simp only [compileTerm]
    refine InvUAt.bind (compileTerm_fresh Γ d) fun n1 q h01 hq => ?_
    obtain ⟨c0, a0⟩ := q
    refine InvUAt.bind (InvU.mat c0 a0) fun n2 r h12 hr => ?_
    obtain ⟨cd, x⟩ := r
    have hcd : Fr n0 n2 cd := hr n0 (by omega) hq
    refine InvUAt.bind InvU.read fun n3 l h23 ⟨hn3, hl⟩ => ?_
    subst l hn3
    split
    · exact InvUAt.bind InvU.boxV fun n4 u h34 hu =>
        InvUAt.pure (Fr.comp hcd hu (by omega) (by omega) : Fr n0 n4 (cd ∘ u.1))
    · exact InvUAt.bind (InvU.bindV' _) fun n4 u h34 hu =>
        InvUAt.pure (Fr.comp hcd hu.1 (by omega) (by omega) : Fr n0 n4 (cd ∘ u.1))
    · exact InvUAt.throw' _
  | .case (ind, pars) d brs => by
    refine InvU.of_at fun n0 => ?_
    simp only [compileTerm]
    refine InvUAt.bind (compileTerm_fresh Γ d) fun n1 q h01 hq => ?_
    obtain ⟨c0, a0⟩ := q
    refine InvUAt.bind (InvU.mat c0 a0) fun n2 r h12 hr => ?_
    obtain ⟨cd, x⟩ := r
    have hcd : Fr n0 n2 cd := hr n0 (by omega) hq
    refine InvUAt.bind InvU.read fun n3 l h23 ⟨hn3, hl⟩ => ?_
    subst l hn3
    split
    · split
      · exact InvUAt.throw' _
      · split
        · refine InvUAt.bind (InvU.boxes _) fun n4 p h34 hcb => ?_
          obtain ⟨cb, ys⟩ := p
          refine InvUAt.bind (compileTerm_fresh _ _) fun n5 q' h45 hq' => ?_
          obtain ⟨cf, a⟩ := q'
          exact InvUAt.pure (Fr.comp hcd (Fr.comp hcb hq' (by omega) (by omega)) (by omega) (by omega) :
            Fr n0 n5 (cd ∘ cb ∘ cf))
        · exact InvUAt.pure (Fr.comp hcd (Fr.unreach _ _) (by omega) (Nat.le_refl _) :
            Fr n0 _ (cd ∘ _))
    · split
      · exact InvUAt.throw' _
      · refine InvUAt.bind InvU.freshVar fun n4 j h34 ⟨hj, hn4⟩ => ?_
        refine InvUAt.bind InvU.freshVar fun n5 rv h45 ⟨hrv, hn5⟩ => ?_
        refine InvUAt.bind (compileAlts_fresh Γ ind pars x j 0 brs) fun n6 alts h56 halts => ?_
        subst hrv
        exact InvUAt.pure (Fr.comp hcd (Fr.mono (Fr.caseJp (n0 := n4) (by omega) h56 halts)
          (by omega) (Nat.le_refl _)) (by omega) (by omega) : Fr n0 n6 (cd ∘ _))
    · exact InvUAt.throw' _
  | .fix defs idx => by
    refine InvU.of_at fun n0 => ?_
    simp only [compileTerm]
    refine InvUAt.bind (InvU.lookupAll _ _) fun n1 us h01 hn1 => ?_
    refine InvUAt.bind (InvU.mapM_same (fun _ => InvU.freshFun _) _) fun n2 fs h12 hn2 => ?_
    refine InvUAt.bind (InvU.forIn (fun _ _ => InvU.bind (InvU.recordOrigin _ _)
      fun _ _ _ _ _ => InvU.pure fun _ _ => trivial) _ _) fun n3 _ h23 _ => ?_
    refine InvUAt.bind (compileFix_fresh (Γ.length) (freeAboveD Γ.length defs.length defs) fs 0 defs)
      fun n4 _ h34 _ => ?_
    split
    · exact InvUAt.bind (InvU.bindV' _) fun n5 p _ hp => InvUAt.pure (hp.1.mono (by omega)
        (Nat.le_refl _))
    · exact InvUAt.throw' _
termination_by t => sizeOf t

theorem compileAlts_fresh (Γ : List FVarId) (ind : InductiveId) (pars : Nat) (x j : FVarId) (c : Nat) :
    ∀ brs, InvU lenv QA (compileAlts Γ ind pars x j c brs)
  | [] => by
    simp only [compileAlts]
    exact InvU.pure fun _ => ⟨List.nodup_nil, fun y hy => by simp [altKeys] at hy⟩
  | (ns, t) :: brs => by
    refine InvU.of_at fun n0 => ?_
    simp only [compileAlts]
    refine InvUAt.bind (InvU.mapM_fresh _) fun n1 ys h01 ⟨hn1, hnd, hys⟩ => ?_
    refine InvUAt.bind (compileTerm_fresh (ys.reverse ++ Γ) t) fun n2 q h12 hq => ?_
    obtain ⟨c0, a0⟩ := q
    refine InvUAt.bind (InvU.mat c0 a0) fun n3 r h23 hr => ?_
    obtain ⟨ct, rv⟩ := r
    have hct : Fr n1 n3 ct := hr n1 (by omega) hq
    refine InvUAt.bind (compileAlts_fresh Γ ind pars x j (c + 1) brs) fun n4 rest h34 hrest => ?_
    refine InvUAt.pure ?_
    obtain ⟨hn3, hm3⟩ := hct (.jmp j #[.fvar rv]) (by rw [keys_jmp]; exact List.nodup_nil)
      (by rw [keys_jmp]; simp)
    rw [keys_jmp] at hm3
    have hpj := Fr.projs (n0 := n0) (n1 := n1) pars x ((List.range ns.length).zip ys)
      (hnd.sublist (map_snd_zip_sublist _ _)) (fun p hp => hys _ (List.of_mem_zip hp).2)
      (ct (.jmp j #[.fvar rv])) hn3 (fun y hy hr0 => by
        rcases hm3 y hy with h | ⟨m, e, h1, _⟩
        · cases h
        · obtain ⟨m', e', _, h2⟩ := hr0
          rw [e, pbVar_inj] at e'
          omega)
    obtain ⟨hpn, hpm⟩ := hpj
    have hin : ∀ y ∈ keys ((List.foldr (fun (iy : Nat × FVarId) acc =>
        PassB.letV iy.2 (LetValue.oproj (pars + iy.1) x) ∘ acc) _root_.id
          ((List.range ns.length).zip ys)) (ct (.jmp j #[.fvar rv]))), InRange n0 n3 y := by
      intro y hy
      rcases hpm y hy with h | h
      · rcases hm3 y h with h | h
        · cases h
        · exact h.mono h01 (Nat.le_refl _)
      · exact h.mono (Nat.le_refl _) (by omega)
    refine ⟨?_, ?_⟩
    · simp only [altKeys, List.flatMap_cons, Alt.getCode]
      refine List.nodup_append.mpr ⟨hpn, hrest.1, fun a ha b hb e => ?_⟩
      subst e
      obtain ⟨m, e, _, h1⟩ := hin a ha
      obtain ⟨m', e', h2, _⟩ := hrest.2 a hb
      rw [e, pbVar_inj] at e'
      omega
    · simp only [altKeys, List.flatMap_cons, Alt.getCode]
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact (hin y hy).mono (Nat.le_refl _) h34
      · exact (hrest.2 y hy).mono (by omega) (Nat.le_refl _)
termination_by brs => sizeOf brs

theorem compileFix_fresh (n : Nat) (fvs : List Nat) (fs : List Name) (i : Nat) :
    ∀ defs, InvU lenv (fun _ _ _ => True) (compileFix n fvs fs i defs)
  | [] => by simp only [compileFix]; exact InvU.pure fun _ => trivial
  | ⟨na, b, ra⟩ :: ds => by
    have ihr := compileFix_fresh n fvs fs (i + 1) ds
    cases b
    case lambda nb bb =>
      refine InvU.of_at fun n0 => ?_
      simp only [compileFix]
      refine InvUAt.bind (InvU.fixPrelude n fvs fs) fun n1 p h01 ⟨m, h0m, hm1, hnd, hin, hcv⟩ => ?_
      obtain ⟨qs, x, cv, Γ'⟩ := p
      refine InvUAt.bind (compileTerm_fresh (x :: Γ') bb) fun n2 q h12 hq => ?_
      obtain ⟨c0, a0⟩ := q
      refine InvUAt.bind (InvU.mat c0 a0) fun n3 r h23 hr => ?_
      obtain ⟨cb, rv⟩ := r
      have hcb : Fr n1 n3 cb := hr n1 (by omega) hq
      exact InvUAt.bind (InvU.emitDecl (DeclU.mkDecl (nodup_body hnd hin
          (Fr.comp hcv hcb hm1 (by omega) : Fr m n3 (cv ∘ cb)) (keys_return rv))))
        fun _ _ _ _ => InvUAt.mono (InvUAt.of ihr) fun _ _ _ _ => trivial
    all_goals
      refine InvU.of_at fun n0 => ?_
      simp only [compileFix]
      refine InvUAt.bind (InvU.fixPrelude n fvs fs) fun n1 p h01 ⟨m, h0m, hm1, hnd, hin, hcv⟩ => ?_
      obtain ⟨qs, x, cv, Γ'⟩ := p
      refine InvUAt.bind (compileTerm_fresh Γ' _) fun n2 q h12 hq => ?_
      obtain ⟨c0, a0⟩ := q
      refine InvUAt.bind (InvU.mat c0 a0) fun n3 r h23 hr => ?_
      obtain ⟨cb, v⟩ := r
      have hcb : Fr n1 n3 cb := hr n1 (by omega) hq
      refine InvUAt.bind (InvU.bindV' _) fun n4 u h34 ⟨hca, _⟩ => ?_
      exact InvUAt.bind (InvU.emitDecl (DeclU.mkDecl (nodup_body hnd hin
          (Fr.comp hcv (Fr.comp hcb hca (by omega) (by omega)) hm1 (by omega) : Fr m n4 (cv ∘ cb ∘ u.1))
          (keys_return u.2))))
        fun _ _ _ _ => InvUAt.mono (InvUAt.of ihr) fun _ _ _ _ => trivial
termination_by defs => sizeOf defs
end

/-! ## The program -/

theorem InvU.boxDecl : InvU lenv (fun _ _ d => DeclU d) PassB.boxDecl := by
  unfold PassB.boxDecl
  refine InvU.bind InvU.freshVar fun n0 n1 x _ ⟨hx, hn1⟩ => ?_
  refine InvU.bind (InvU.bindV _) fun m n2 u _ ⟨_, hu⟩ => ?_
  obtain ⟨c, y⟩ := u
  simp only [Prod.mk.injEq] at hu
  obtain ⟨rfl, rfl⟩ := hu
  refine InvU.pure fun n e e' => DeclU.mkDecl ?_
  subst e hx hn1
  rw [keys_letV, keys_return]
  simp only [List.singleton_append, List.nodup_cons, List.mem_singleton, pbVar_inj,
    List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, and_true]
  omega

theorem InvU.wrapDecl (ind : InductiveId) (c : Nat) :
    InvU lenv (fun _ _ d => DeclU d) (PassB.wrapDecl ind c) := by
  unfold PassB.wrapDecl
  refine InvU.bind (InvU.ctorArity _ _) fun n0 n1 ar _ _ => ?_
  refine InvU.bind (InvU.mapM_fresh _) fun m1 n2 ps _ ⟨hn2, hnd, hps⟩ => ?_
  refine InvU.bind (InvU.bindV _) fun m2 n3 u _ ⟨_, hu⟩ => ?_
  obtain ⟨cc, y⟩ := u
  simp only [Prod.mk.injEq] at hu
  obtain ⟨rfl, rfl⟩ := hu
  refine InvU.bind InvU.read fun m3 n4 l _ _ => ?_
  refine InvU.pure fun n _ _ e _ => DeclU.mkDecl ?_
  subst e
  rw [keys_letV, keys_return]
  refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun a ha b hb e => ?_⟩
  simp only [List.mem_singleton] at hb
  subst hb e
  obtain ⟨m, e, _, h⟩ := hps _ ha
  rw [pbVar_inj] at e
  omega

theorem compileProgramM_fresh (t : LBTerm) :
    InvU lenv (fun _ _ _ => True) (compileProgramM t) := by
  unfold compileProgramM
  refine InvU.bind InvU.read fun n0 n1 l _ ⟨_, hl⟩ => ?_
  subst l
  refine InvU.bind (InvU.forIn (fun kn _ => ?_) _ _) fun n2 n3 _ _ _ => ?_
  · split
    · rename_i b _
      refine InvU.of_at fun m0 => ?_
      refine InvUAt.bind (compileTerm_fresh List.nil b) fun m1 q h01 hq => ?_
      obtain ⟨c0, a0⟩ := q
      refine InvUAt.bind (InvU.mat c0 a0) fun m2 r h12 hr => ?_
      obtain ⟨c, x⟩ := r
      exact InvUAt.bind (InvU.emitDecl (DeclU.mkDecl (nodup_body (a := m0) List.nodup_nil
        (fun _ h => by cases h) (hr m0 (by omega) hq) (keys_return x))))
        fun _ _ _ _ => InvUAt.pure trivial
    · split
      · exact InvU.bind (InvU.throw' (Q := fun _ _ (_ : PUnit) => True) _)
          fun _ _ _ _ _ => InvU.pure fun _ _ => trivial
      · exact InvU.pure fun _ => trivial
    · exact InvU.throw' _
  · refine InvU.of_at fun m0 => ?_
    refine InvUAt.bind (compileTerm_fresh List.nil t) fun m1 q h01 hq => ?_
    obtain ⟨c0, a0⟩ := q
    refine InvUAt.bind (InvU.mat c0 a0) fun m2 r h12 hr => ?_
    obtain ⟨c, x⟩ := r
    refine InvUAt.bind (InvU.emitDecl (DeclU.mkDecl (nodup_body (a := m0) List.nodup_nil
        (fun _ h => by cases h) (hr m0 (by omega) hq) (keys_return x))))
      fun m3 _ _ _ => ?_
    refine InvUAt.bind InvU.boxDecl fun m4 d _ hd => InvUAt.bind (InvU.emitDecl hd) fun m5 _ _ _ => ?_
    refine InvUAt.mono (InvUAt.of (Q := fun _ _ _ => True) (InvU.bind (InvU.forIn (fun p _ => ?_) _ _)
      fun _ _ _ _ _ => InvU.pure fun _ _ => trivial)) fun _ _ _ _ _ _ => trivial
    obtain ⟨kn, d⟩ := p
    dsimp only
    split
    · refine InvU.bind (InvU.forIn (fun q _ => ?_) _ _) fun _ _ _ _ _ => InvU.pure fun _ _ => trivial
      obtain ⟨oib, j⟩ := q
      dsimp only
      refine InvU.bind (InvU.forIn (fun c _ => ?_) _ _) fun _ _ _ _ _ => InvU.pure fun _ _ => trivial
      refine InvU.bind (InvU.ctorArity _ _) fun _ _ _ _ _ => ?_
      split
      · exact InvU.bind (InvU.wrapDecl _ _) fun _ _ d _ hd => InvU.bind (InvU.emitDecl hd)
          fun _ _ _ _ _ => InvU.pure fun _ _ _ _ => trivial
      · exact InvU.pure fun _ _ => trivial
    · exact InvU.pure fun _ => trivial

/-! ## The translation `wrapDs` -/

theorem keys_cases_arr (cs : Cases .impure) :
    keys (.cases cs) = cs.alts.toList.flatMap (fun a => keys a.getCode) := by
  obtain ⟨tn, rt, x, ⟨l⟩⟩ := cs
  exact keys_cases tn rt x l

theorem keys_wrapC : ∀ (N : Nat) (c : Code .impure), sizeOf c < N → keys (wrapC c) = keys c
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, c, hN => by
    cases c with
    | «let» d k =>
      rw [wrapC, keys_let, keys_let, keys_wrapC N k (by simp only [Code.let.sizeOf_spec] at hN; omega)]
    | jp d k =>
      obtain ⟨x, n, ps, t, v⟩ := d
      rw [wrapC, keys_jp, keys_jp]
      rw [show (FunDecl.mk x n ps t (wrapC v)).value = wrapC v from rfl,
        show (FunDecl.mk x n ps t v).value = v from rfl,
        keys_wrapC N k (by simp only [Code.jp.sizeOf_spec] at hN; omega),
        keys_wrapC N v (by simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hN; omega)]
      rfl
    | cases cs =>
      obtain ⟨tn, rt, d, ⟨l⟩⟩ := cs
      rw [wrapC, wrapAs, keys_cases, keys_cases, wrapAl_eq, List.flatMap_map]
      refine List.flatMap_congr fun a ha => ?_
      rw [getCode_wrapA]
      apply keys_wrapC N
      have h1 := Array.sizeOf_lt_of_mem (as := ⟨l⟩) (a := a) (by simpa using ha)
      have h2 := PureVeir.Compiler.Alt.sizeOf_getCode_lt a
      simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hN
      omega
    | sset x i off y ty k h =>
      rw [wrapC]
      unfold keys
      rw [ctxList, ctxList]
      exact keys_wrapC N k (by simp only [Code.sset.sizeOf_spec] at hN; omega)
    | uset x i y k h =>
      rw [wrapC]
      unfold keys
      rw [ctxList, ctxList]
      exact keys_wrapC N k (by simp only [Code.uset.sizeOf_spec] at hN; omega)
    | _ => rfl

theorem DeclU.wrapDecl {d : Decl .impure} (h : DeclU d) : DeclU (E2E.NatW.wrapDecl d) := by
  unfold DeclU at h ⊢
  simp only [E2E.NatW.wrapDecl]
  split at h
  · rename_i b hb
    rw [hb]
    simp only
    rw [keys_wrapC _ b (Nat.lt_succ_self _)]
    exact h
  · rename_i e he
    rw [he]
    trivial

/-- **Freshness of binders**: in every declaration that pass B emits (after the translation of
`wrapDs`), the parameters and the binders of the body are pairwise distinct. -/
theorem fresh_passBOut {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hout : passBOut lenv t = .ok out) :
    ∀ f ps b, mkDecl f ps b ∈ out.decls.toList.map E2E.NatW.wrapDecl → (ps ++ keys b).Nodup := by
  obtain ⟨s, hrun, rfl⟩ := passBOut_inv hout
  have hst : StU s := ((compileProgramM_fresh t).run _ _ _ hrun (fun d hd => by simp at hd)).2.1
  intro f ps b hm
  obtain ⟨d, hd, e⟩ := List.mem_map.mp hm
  have h := DeclU.wrapDecl (hst d hd)
  rw [e] at h
  unfold DeclU at h
  rw [show (PassB.mkDecl f ps b).value = .code b from rfl, params_mkDecl] at h
  exact h

/-! ## `declCtx` returns a variable's own binding -/

theorem lookup_of_nodup {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List (α × β)), (l.map Prod.fst).Nodup → ∀ {x : α} {t : β}, (x, t) ∈ l → l.lookup x = some t
  | [], _, _, _, h => by cases h
  | (a, b) :: l, hnd, x, t, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with e | h'
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp [List.lookup]
    · have hxa : x ≠ a := fun e => hnd.1 (List.mem_map.mpr ⟨(x, t), h', e ▸ rfl⟩)
      have : (x == a) = false := by simpa using hxa
      simp only [List.lookup, this]
      exact lookup_of_nodup l hnd.2 h'

/-- Under the freshness of `fresh_passBOut`, `declCtx` gives a binder of the body its own type
and a parameter the type `obj`. -/
theorem declCtx_of_nodup {f : Name} {ps : List FVarId} {b : Code .impure}
    (hnd : (ps ++ keys b).Nodup) {x : FVarId} {t : RTy}
    (hm : (x, t) ∈ ps.map (fun y => (y, RTy.obj)) ++ ctxList b) :
    declCtx (mkDecl f ps b) (ps.map fun _ => RTy.obj) b x = some t := by
  unfold declCtx
  rw [params_mkDecl]
  have e : ∀ qs : List FVarId,
      qs.zip (qs.map fun _ => RTy.obj) = qs.map (fun y => (y, RTy.obj)) := by
    intro qs
    induction qs with
    | nil => rfl
    | cons y qs ih => simp only [List.map_cons, List.zip_cons_cons, ih]
  rw [e ps]
  refine lookup_of_nodup _ ?_ hm
  simpa [keys, Function.comp_def] using hnd

/-- The typing `declCtx` of a declaration of pass B's output: a parameter is `obj`, a binder of
the body has the type of its binding. -/
theorem declCtx_passBOut {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hout : passBOut lenv t = .ok out) {f : Name} {ps : List FVarId} {b : Code .impure}
    (hd : mkDecl f ps b ∈ out.decls.toList.map E2E.NatW.wrapDecl) :
    (∀ x ∈ ps, declCtx (mkDecl f ps b) (ps.map fun _ => RTy.obj) b x = some .obj) ∧
    (∀ x r, (x, r) ∈ ctxList b → declCtx (mkDecl f ps b) (ps.map fun _ => RTy.obj) b x = some r) := by
  have hnd := fresh_passBOut hout f ps b hd
  exact ⟨fun x hx => declCtx_of_nodup hnd (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)),
    fun x r hx => declCtx_of_nodup hnd (List.mem_append_right _ hx)⟩

end LcnfProof.PassB.N.WfB.Fresh
