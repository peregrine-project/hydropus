import LcnfProof.PassBN.WfBC2

/-!
# Pass B's output passes `arB` under `WfLBE2`

`arB ds`: every declaration has fewer than `2 ^ 16` parameters. Pass B's declarations: the
globals of the constants and the entry (no parameter), `boxName` (one), the wrappers of the
constructors (their arity, below `256` by `ctorB`), the lifted `λ`s and fixpoint definitions (the
free indices of the body, then the argument). The free indices of `t` above `d` number at most
`Middle.size t` (`length_freeAbove`), and at most the length of the environment
(`length_freeAbove_le`), which grows by at most `depth t` inside `t`. `sizeEB` bounds the size by
`2 ^ 15` or the depth by `2 ^ 16` (`Bnd`). `wrapDs` adds the wrappers of `goodW` (two parameters).
The condition is `arP` of `WGen.lean`, with `Bnd` of the compiled term as hypothesis.

Counterpart: none in CertiRocq (its C backend has no bound on the arity of functions).
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N

namespace LcnfProof.PassB.N.WfB

/-! ## Free indices against the size -/

theorem length_filter_or_le {α : Type} (p q : α → Bool) :
    ∀ l : List α, (l.filter fun a => p a || q a).length ≤ (l.filter p).length + (l.filter q).length
  | [] => by simp
  | a :: l => by
    have ih := length_filter_or_le p q l
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;> omega

theorem length_filter_eq_le {L : List Nat} (hL : L.Nodup) (d c : Nat) :
    (L.filter fun i => c == i + d).length ≤ 1 := by
  have hnd : (L.filter fun i => c == i + d).Nodup := hL.filter _
  have hall : ∀ i ∈ L.filter (fun i => c == i + d), i = c - d := by
    intro i hi
    simp only [List.mem_filter, beq_iff_eq] at hi
    omega
  match h : L.filter (fun i => c == i + d) with
  | [] => simp
  | [_] => simp
  | a :: b :: r =>
    rw [h] at hnd hall
    have ha := hall a (by simp)
    have hb := hall b (by simp)
    exact absurd (by rw [ha.trans hb.symm]; simp) (List.nodup_cons.mp hnd).1

mutual
theorem length_filter_occ {L : List Nat} (hL : L.Nodup) :
    ∀ (t : LBTerm) (d : Nat), (L.filter fun i => occ (i + d) t).length ≤ Middle.size t
  | .bvar c, d => by
    simp only [occ, Middle.size]
    exact length_filter_eq_le hL d c
  | .lambda _ b, d => by
    simp only [occ, Middle.size]
    have := length_filter_occ hL b (d + 1)
    simp only [← Nat.add_assoc] at this
    omega
  | .letIn _ b0 b1, d => by
    simp only [occ, Middle.size]
    have h0 := length_filter_occ hL b0 d
    have h1 := length_filter_occ hL b1 (d + 1)
    simp only [← Nat.add_assoc] at h1
    have := length_filter_or_le (fun i => occ (i + d) b0) (fun i => occ (i + d + 1) b1) L
    omega
  | .app f a, d => by
    simp only [occ, Middle.size]
    have h0 := length_filter_occ hL f d
    have h1 := length_filter_occ hL a d
    have := length_filter_or_le (fun i => occ (i + d) f) (fun i => occ (i + d) a) L
    omega
  | .construct _ _ as, d => by
    simp only [occ, Middle.size]
    have := length_filter_occL hL as d
    omega
  | .case _ c brs, d => by
    simp only [occ, Middle.size]
    have h0 := length_filter_occ hL c d
    have h1 := length_filter_occB hL brs d
    have := length_filter_or_le (fun i => occ (i + d) c) (fun i => occB (i + d) brs) L
    omega
  | .proj _ c, d => by
    simp only [occ, Middle.size]
    have := length_filter_occ hL c d
    omega
  | .fix defs _, d => by
    simp only [occ, Middle.size]
    have := length_filter_occD hL defs (d + defs.length)
    simp only [← Nat.add_assoc] at this
    omega
  | .box, d | .fvar _, d | .const _, d | .prim _, d => by simp [occ]

theorem length_filter_occL {L : List Nat} (hL : L.Nodup) :
    ∀ (ts : List LBTerm) (d : Nat), (L.filter fun i => occL (i + d) ts).length ≤ Middle.sizeL ts
  | [], d => by simp [occL]
  | t :: ts, d => by
    simp only [occL, Middle.sizeL]
    have h0 := length_filter_occ hL t d
    have h1 := length_filter_occL hL ts d
    have := length_filter_or_le (fun i => occ (i + d) t) (fun i => occL (i + d) ts) L
    omega

theorem length_filter_occB {L : List Nat} (hL : L.Nodup) :
    ∀ (bs : List (List BinderName × LBTerm)) (d : Nat),
      (L.filter fun i => occB (i + d) bs).length ≤ Middle.sizeB bs
  | [], d => by simp [occB]
  | (ns, t) :: bs, d => by
    simp only [occB, Middle.sizeB]
    have h0 := length_filter_occ hL t (d + ns.length)
    simp only [← Nat.add_assoc] at h0
    have h1 := length_filter_occB hL bs d
    have := length_filter_or_le (fun i => occ (i + d + ns.length) t) (fun i => occB (i + d) bs) L
    omega

theorem length_filter_occD {L : List Nat} (hL : L.Nodup) :
    ∀ (ds : List (@FixDef LBTerm)) (d : Nat),
      (L.filter fun i => occD (i + d) ds).length ≤ Middle.sizeD ds
  | [], d => by simp [occD]
  | ⟨na, b, ra⟩ :: ds, d => by
    simp only [occD, Middle.sizeD]
    have h0 := length_filter_occ hL b d
    have h1 := length_filter_occD hL ds d
    have := length_filter_or_le (fun i => occ (i + d) b) (fun i => occD (i + d) ds) L
    omega
end

theorem length_freeAbove (n d : Nat) (t : LBTerm) : (freeAbove n d t).length ≤ Middle.size t :=
  length_filter_occ List.nodup_range t d

theorem length_freeAboveD (n d : Nat) (defs : List (@FixDef LBTerm)) :
    (freeAboveD n d defs).length ≤ Middle.sizeD defs :=
  length_filter_occD List.nodup_range defs d

theorem size_mem_B {ns : List BinderName} {t : LBTerm} :
    ∀ {brs : List (List BinderName × LBTerm)}, (ns, t) ∈ brs → Middle.size t ≤ Middle.sizeB brs
  | [], h => by simp at h
  | (ns', t') :: bs, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; simp only [Middle.sizeB]; omega
    · have := size_mem_B h; simp only [Middle.sizeB]; omega

theorem size_mem_D {d : @FixDef LBTerm} :
    ∀ {defs : List (@FixDef LBTerm)}, d ∈ defs → Middle.size d.body ≤ Middle.sizeD defs
  | [], h => by simp at h
  | ⟨na, b, ra⟩ :: ds, h => by
    rcases List.mem_cons.mp h with h | h
    · subst h; simp only [Middle.sizeD]; omega
    · have := size_mem_D h; simp only [Middle.sizeD]; omega

/-! ## Free indices against the environment -/

theorem length_freeAbove_le (n d : Nat) (t : LBTerm) : (freeAbove n d t).length ≤ n := by
  simpa only [freeAbove, List.length_range] using
    List.length_filter_le (fun i => occ (i + d) t) (List.range n)

theorem length_freeAboveD_le (n d : Nat) (defs : List (@FixDef LBTerm)) :
    (freeAboveD n d defs).length ≤ n := by
  simpa only [freeAboveD, List.length_range] using
    List.length_filter_le (fun i => occD (i + d) defs) (List.range n)

theorem length_liftEnv (n : Nat) (fvs : List Nat) (ps : List FVarId) :
    (liftEnv n fvs ps).length = n := by simp only [liftEnv, List.length_map, List.length_range]

theorem depth_mem_B {ns : List BinderName} {t : LBTerm} :
    ∀ {brs : List (List BinderName × LBTerm)}, (ns, t) ∈ brs → depth t + ns.length ≤ depthB brs
  | [], h => by simp at h
  | (ns', t') :: bs, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; simp only [depthB]; omega
    · have := depth_mem_B h; simp only [depthB]; omega

theorem depth_mem_D {d : @FixDef LBTerm} :
    ∀ {defs : List (@FixDef LBTerm)}, d ∈ defs → depth d.body ≤ depthD defs
  | [], h => by simp at h
  | ⟨na, b, ra⟩ :: ds, h => by
    rcases List.mem_cons.mp h with h | h
    · subst h; simp only [depthD]; omega
    · have := depth_mem_D h; simp only [depthD]; omega

/-- The bound under which `t` is compiled in an environment of length `n`: few nodes, or few
binders in scope inside `t`. -/
def Bnd (n : Nat) (t : LBTerm) : Prop := Middle.size t < 2 ^ 15 ∨ n + depth t < 2 ^ 16

theorem bnd_of_sizeOK {t : LBTerm} (h : sizeOK t = true) : Bnd 0 t := by
  simpa only [sizeOK, Bnd, Bool.or_eq_true, decide_eq_true_eq, Nat.zero_add] using h

/-! ## The invariant -/

/-- Fewer than `2 ^ 16` parameters. -/
def ArD (d : Decl .impure) : Prop := d.params.size < 2 ^ 16

/-- The declarations of the state have fewer than `2 ^ 16` parameters. -/
def StA (st : St) : Prop := ∀ d ∈ st.decls.toList, ArD d

/-- A successful run of `x` keeps `StA` and returns a result satisfying `Q`. -/
structure InvA {α : Type} (lenv : GlobalDeclarations) (Q : α → Prop) (x : M α) : Prop where
  run : ∀ st a st', runM x lenv st = .ok (a, st') → StA st → StA st' ∧ Q a

variable {lenv : GlobalDeclarations}

theorem InvA.bind {α β : Type} {Q : α → Prop} {R : β → Prop} {x : M α} {f : α → M β}
    (hx : InvA lenv Q x) (hf : ∀ a, Q a → InvA lenv R (f a)) : InvA lenv R (x >>= f) := by
  refine ⟨fun st b st'' h hs => ?_⟩
  obtain ⟨a, st', h1, h2⟩ := runM_bind_ok.mp h
  obtain ⟨hs', ha⟩ := hx.run _ _ _ h1 hs
  exact (hf a ha).run _ _ _ h2 hs'

theorem InvA.mono {α : Type} {Q Q' : α → Prop} {x : M α} (hx : InvA lenv Q x)
    (h : ∀ a, Q a → Q' a) : InvA lenv Q' x :=
  ⟨fun st a st' hr hs => let r := hx.run st a st' hr hs; ⟨r.1, h a r.2⟩⟩

theorem InvA.pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : InvA lenv Q (Pure.pure a : M α) := by
  refine ⟨fun st b st' hr hs => ?_⟩
  obtain ⟨rfl, rfl⟩ := runM_pure_ok.mp hr
  exact ⟨hs, h⟩

theorem InvA.bindT {α β : Type} {R : β → Prop} {x : M α} {f : α → M β}
    (hx : InvA lenv (fun _ => True) x) (hf : ∀ a, InvA lenv R (f a)) : InvA lenv R (x >>= f) :=
  InvA.bind hx fun a _ => hf a

theorem InvA.throw' {α : Type} {Q : α → Prop} (e : PassBError) :
    InvA lenv Q (MonadExceptOf.throw e : M α) := ⟨fun _ _ _ h => by cases h⟩

theorem InvA.throw {α : Type} {Q : α → Prop} (e : PassBError) :
    InvA lenv Q (MonadExcept.throw e : M α) := ⟨fun _ _ _ h => by cases h⟩

theorem InvA.read : InvA lenv (fun a => a = lenv) (MonadReader.read : M GlobalDeclarations) :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨hs, rfl⟩⟩

theorem InvA.read' : InvA lenv (fun _ => True) (MonadReader.read : M GlobalDeclarations) :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨hs, trivial⟩⟩

theorem InvA.freshVar : InvA lenv (fun _ => True) PassB.freshVar :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨hs, trivial⟩⟩

theorem InvA.freshFun (hint : Name) : InvA lenv (fun _ => True) (PassB.freshFun hint) :=
  ⟨fun st _ _ h hs => by cases h; exact ⟨hs, trivial⟩⟩

theorem InvA.recordOrigin (f : Name) (o : Origin) :
    InvA lenv (fun _ => True) (PassB.recordOrigin f o) :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨hs, trivial⟩⟩

theorem InvA.emitDecl {d : Decl .impure} (hd : ArD d) :
    InvA lenv (fun _ => True) (PassB.emitDecl d) := by
  refine ⟨fun st _ st' h hs => ?_⟩
  cases h
  refine ⟨fun d' hd' => ?_, trivial⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd'
  rcases hd' with h' | rfl
  · exact hs d' h'
  · exact hd

theorem InvA.bindV (v : LetValue .impure) : InvA lenv (fun _ => True) (PassB.bindV v) :=
  InvA.bind InvA.freshVar fun _ _ => InvA.pure trivial

theorem InvA.mapM {α β : Type} {f : α → M β} (hf : ∀ a, InvA lenv (fun _ => True) (f a)) :
    ∀ l : List α, InvA lenv (fun bs => bs.length = l.length) (l.mapM f)
  | [] => by simpa using (InvA.pure rfl : InvA lenv (fun bs : List β => bs.length = 0) (Pure.pure []))
  | a :: l => by
    simp only [List.mapM_cons]
    exact InvA.bind (hf a) fun _ _ => InvA.bind (InvA.mapM hf l) fun bs hbs =>
      InvA.pure (by simp [hbs])

theorem InvA.forIn {α β : Type} {f : α → β → M (ForInStep β)}
    (hf : ∀ a b, InvA lenv (fun _ => True) (f a b)) :
    ∀ (l : List α) (b : β), InvA lenv (fun _ => True) (ForIn.forIn l b f)
  | [], b => by simpa using (InvA.pure trivial : InvA lenv (fun _ : β => True) (Pure.pure b))
  | a :: l, b => by
    simp only [List.forIn_cons]
    refine InvA.bind (hf a b) fun r _ => ?_
    cases r with
    | done b' => exact InvA.pure trivial
    | yield b' => exact InvA.forIn hf l b'

theorem InvA.forIn_mem {α β : Type} {f : α → β → M (ForInStep β)} :
    ∀ (l : List α), (∀ a ∈ l, ∀ b, InvA lenv (fun _ => True) (f a b)) →
      ∀ (b : β), InvA lenv (fun _ => True) (ForIn.forIn l b f)
  | [], _, b => by simpa using (InvA.pure trivial : InvA lenv (fun _ : β => True) (Pure.pure b))
  | a :: l, hf, b => by
    simp only [List.forIn_cons]
    refine InvA.bind (hf a (by simp) b) fun r _ => ?_
    cases r with
    | done b' => exact InvA.pure trivial
    | yield b' => exact InvA.forIn_mem l (fun a' ha' => hf a' (by simp [ha'])) b'

/-- A loop whose steps add one to `μ` adds the length of the list. -/
theorem InvA.forIn_len {α β : Type} {f : α → β → M (ForInStep β)} (μ : β → Nat)
    (hf : ∀ a b, InvA lenv (fun r => ∃ b', r = .yield b' ∧ μ b' = μ b + 1) (f a b)) :
    ∀ (l : List α) (b : β), InvA lenv (fun r => μ r = μ b + l.length) (ForIn.forIn l b f)
  | [], b => by simpa using (InvA.pure rfl : InvA lenv (fun r : β => μ r = μ b) (Pure.pure b))
  | a :: l, b => by
    simp only [List.forIn_cons]
    refine InvA.bind (hf a b) fun r hr => ?_
    obtain ⟨b', rfl, hb⟩ := hr
    exact InvA.mono (InvA.forIn_len μ hf l b') fun r hr => by
      simp only [List.length_cons]; omega

/-- One step of a proof of `InvA` with trivial results. -/
macro "ar_step" : tactic => `(tactic| first
  | exact InvA.pure trivial | exact InvA.freshVar | exact InvA.freshFun _
  | exact InvA.recordOrigin _ _ | exact InvA.read' | exact InvA.throw _ | exact InvA.throw' _
  | exact InvA.bindV _
  | (refine InvA.bindT ?_ fun _ => ?_) | (intro) | split)

theorem InvA.materialize (a : Atom) : InvA lenv (fun _ => True) (PassB.materialize a) := by
  unfold PassB.materialize; repeat ar_step

theorem InvA.mat (p : Ctx × Atom) : InvA lenv (fun _ => True) (PassB.mat p) := by
  unfold PassB.mat; repeat (first | exact InvA.materialize _ | ar_step)

theorem InvA.boxV : InvA lenv (fun _ => True) PassB.boxV := InvA.bindV _

theorem InvA.boxes : ∀ n, InvA lenv (fun p => p.2.length = n) (PassB.boxes n)
  | 0 => InvA.pure rfl
  | n + 1 => by
    unfold PassB.boxes
    refine InvA.bind InvA.boxV fun _ _ => InvA.bind (InvA.boxes n) fun p hp => InvA.pure ?_
    simp only [List.length_cons, hp]

theorem InvA.lookupAll (Γ : List FVarId) (is : List Nat) :
    InvA lenv (fun _ => True) (PassB.lookupAll Γ is) := by
  unfold PassB.lookupAll
  refine InvA.mono (InvA.mapM (fun i => ?_) is) fun _ _ => trivial
  split
  · exact InvA.pure trivial
  · exact InvA.throw' _

theorem InvA.boolConv (s : FVarId) : InvA lenv (fun _ => True) (N.boolConv s) := by
  unfold N.boolConv; dsimp only; repeat ar_step

theorem InvA.natCall (op : NatOp) (xs : List FVarId) : InvA lenv (fun _ => True) (N.natCall op xs) := by
  unfold N.natCall; repeat (first | exact InvA.boolConv _ | exact InvA.boxV | ar_step)

theorem InvA.appGenK {cf ca : M (Ctx × Atom)} (hf : InvA lenv (fun _ => True) cf)
    (ha : InvA lenv (fun _ => True) ca) : InvA lenv (fun _ => True) (N.appGenK cf ca) := by
  unfold N.appGenK; repeat (first | exact hf | exact ha | exact InvA.mat _ | ar_step)

/-- One more argument of a spine. -/
theorem InvA.argSnoc {cs : M (Ctx × List FVarId)} {ca : M (Ctx × Atom)}
    (hs : InvA lenv (fun _ => True) cs) (ha : InvA lenv (fun _ => True) ca) :
    InvA lenv (fun _ => True) (N.argSnoc cs ca) := by
  unfold N.argSnoc
  repeat (first | exact hs | exact ha | exact InvA.mat _ | ar_step)

theorem InvA.appNat (f : LBTerm) {cs : M (Ctx × List FVarId)} {ca cf : M (Ctx × Atom)}
    (hs : InvA lenv (fun _ => True) cs) (ha : InvA lenv (fun _ => True) ca)
    (hf : InvA lenv (fun _ => True) cf) : InvA lenv (fun _ => True) (N.appNat f cs ca cf) := by
  unfold N.appNat
  repeat (first | exact InvA.argSnoc hs ha | exact InvA.natCall _ _ | exact InvA.appGenK hf ha |
    ar_step)

theorem InvA.fixVals (fs : List Name) (qs : List FVarId) :
    InvA lenv (fun p => p.2.length = fs.length) (PassB.fixVals fs qs) := by
  unfold PassB.fixVals
  dsimp only
  refine InvA.bind (InvA.forIn_len (fun s => s.2.length) (fun _ s => InvA.bind (InvA.bindV _) fun _ _ =>
    InvA.pure ⟨_, rfl, by simp only [List.length_append, List.length_singleton]⟩) _ _) fun s hs => InvA.pure ?_
  simpa using hs

theorem InvA.fixPrelude (n : Nat) (fvs : List Nat) (fs : List Name) :
    InvA lenv (fun p => p.1.length = fvs.length ∧ p.2.2.2.length = fs.length + n)
      (PassB.fixPrelude n fvs fs) := by
  unfold PassB.fixPrelude
  refine InvA.bind (InvA.mapM (fun _ => InvA.freshVar) fvs) fun qs hqs => ?_
  refine InvA.bind InvA.freshVar fun x _ => ?_
  refine InvA.bind (InvA.fixVals fs qs) fun p hp => ?_
  obtain ⟨cv, ys⟩ := p
  refine InvA.pure ⟨hqs, ?_⟩
  simp only at hp
  simp only [List.length_append, length_liftEnv, hp]

theorem lookupCtor_arity {ind : InductiveId} {c : Nat} {mib : MutualInductiveBody}
    {oib : OneInductiveBody} {cb : ConstructorBody} (hC : ctorB lenv = true)
    (h : lookupCtor lenv ind c = some (mib, oib, cb)) : mib.npars + cb.nargs < 256 := by
  simp only [lookupCtor, lookupInd] at h
  split at h
  · rename_i kd mib' hf
    have hmem := List.mem_of_find?_eq_some hf
    have hall := List.all_eq_true.mp hC _ hmem
    simp only at hall
    cases hb : mib'.bodies[ind.idx]? with
    | none => simp [hb] at h
    | some oib' =>
      cases hc : oib'.ctors[c]? with
      | none => simp [hb, hc] at h
      | some cb' =>
        simp [hb, hc] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have h1 := List.all_eq_true.mp hall oib' (List.mem_of_getElem? hb)
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h1
        exact h1.2 _ (List.mem_of_getElem? hc)
  · simp at h

theorem InvA.ctorArity (hC : ctorB lenv = true) (ind : InductiveId) (c : Nat) :
    InvA lenv (fun a => a < 256) (PassB.ctorArity ind c) := by
  unfold PassB.ctorArity
  refine InvA.bind InvA.read fun l hl => ?_
  subst hl
  split
  · rename_i mib oib cb h
    exact InvA.pure (lookupCtor_arity hC h)
  · exact InvA.throw' _

theorem arD_mkDecl {f : Name} {ps : List FVarId} {b : Code .impure} (h : ps.length < 2 ^ 16) :
    ArD (mkDecl f ps b) := by
  simp only [ArD, mkDecl, List.size_toArray, List.length_map]; exact h

/-! ## The compilation of terms -/

/-- `Bnd` of a subterm from `Bnd` of the term. -/
macro "bnd" h:ident : tactic => `(tactic|
  (simp only [Bnd, Middle.size, Middle.sizeB, depth, depthB] at $h:ident ⊢; omega))

set_option maxHeartbeats 2000000 in
mutual
theorem compileTerm_ar (hC : ctorB lenv = true) (Γ : List FVarId) :
    ∀ t, Bnd Γ.length t → InvA lenv (fun _ => True) (compileTerm Γ t)
  | .box, _ | .bvar _, _ | .fvar _, _ | .prim _, _ | .const _, _
  | .construct _ _ List.nil, _ | .construct _ _ (_ :: _), _ => by
    simp only [compileTerm]
    repeat (first | exact InvA.boxV | exact InvA.mono (InvA.ctorArity hC _ _) fun _ _ => trivial |
      ar_step)
  | .lambda na b, hs => by
    have ihb : ∀ Γ' : List FVarId, Γ'.length = Γ.length + 1 → InvA lenv (fun _ => True) (compileTerm Γ' b) :=
      fun Γ' hΓ => compileTerm_ar hC Γ' b (by rw [hΓ]; bnd hs)
    have hl := length_freeAbove Γ.length 1 b
    have hl' := length_freeAbove_le Γ.length 1 b
    simp only [Bnd, Middle.size, depth] at hs
    simp only [compileTerm]
    split
    · exact InvA.bind (InvA.bindV _) fun _ _ => InvA.pure trivial
    · refine InvA.bind (InvA.lookupAll _ _) fun us _ => ?_
      refine InvA.bind (InvA.freshFun _) fun f _ => ?_
      refine InvA.bind (InvA.recordOrigin _ _) fun _ _ => ?_
      refine InvA.bind (InvA.mapM (fun _ => InvA.freshVar) _) fun ps hps => ?_
      refine InvA.bind InvA.freshVar fun x _ => ?_
      refine InvA.bind (ihb _ (by simp only [List.length_cons, length_liftEnv])) fun q _ =>
        InvA.bind (InvA.mat q) fun r _ => ?_
      obtain ⟨cb, rv⟩ := r
      refine InvA.bind (InvA.emitDecl (arD_mkDecl (by simp only [List.length_append, List.length_singleton, hps]; omega))) fun _ _ => ?_
      exact InvA.bind (InvA.bindV _) fun _ _ => InvA.pure trivial
  | .letIn _ b0 b1, hs => by
    have h0 := compileTerm_ar hC Γ b0 (by bnd hs)
    have h1 : ∀ x, InvA lenv (fun _ => True) (compileTerm (x :: Γ) b1) := fun x =>
      compileTerm_ar hC _ b1 (by rw [List.length_cons]; bnd hs)
    simp only [compileTerm]
    repeat (first | exact h0 | exact h1 _ | exact InvA.mat _ | ar_step)
  | .app f a, hs => by
    have ihf := compileTerm_ar hC Γ f (by bnd hs)
    have iha := compileTerm_ar hC Γ a (by bnd hs)
    rw [compileTerm_app]
    exact InvA.appNat f (compileArgs_ar hC Γ f (by bnd hs)) iha ihf
  | .proj _ d, hs => by
    have ihd := compileTerm_ar hC Γ d (by bnd hs)
    simp only [compileTerm]
    repeat (first | exact ihd | exact InvA.mat _ | exact InvA.boxV | ar_step)
  | .case (ind, pars) d List.nil, hs => by
    have ihd := compileTerm_ar hC Γ d (by bnd hs)
    simp only [compileTerm]
    repeat (first | exact ihd | exact InvA.mat _ | ar_step)
  | .case (ind, pars) d (List.cons (ns0, f) List.nil), hs => by
    have ihd := compileTerm_ar hC Γ d (by bnd hs)
    have ihf : ∀ p : Ctx × List FVarId, p.2.length = ns0.length →
        InvA lenv (fun _ => True) (compileTerm (p.2 ++ Γ) f) := fun p hp =>
      compileTerm_ar hC _ f (by rw [List.length_append, hp]; bnd hs)
    have iha : ∀ x j, InvA lenv (fun _ => True)
        (compileAlts Γ ind pars x j 0 (List.cons (ns0, f) List.nil)) :=
      fun x j => compileAlts_ar hC Γ ind pars x j 0 _ (fun ns t hm => by
        have := size_mem_B hm; have := depth_mem_B hm
        simp only [Bnd, Middle.size, depth] at hs ⊢; omega)
    simp only [compileTerm]
    repeat (first | exact ihd | exact iha _ _ | exact InvA.mat _ |
      (refine InvA.bind (InvA.boxes _) fun p hp => InvA.bind (ihf p hp) fun _ _ => ?_) | ar_step)
  | .case (ind, pars) d (b1 :: b2 :: brs), hs => by
    have ihd := compileTerm_ar hC Γ d (by bnd hs)
    have iha : ∀ x j, InvA lenv (fun _ => True) (compileAlts Γ ind pars x j 0 (b1 :: b2 :: brs)) :=
      fun x j => compileAlts_ar hC Γ ind pars x j 0 _ (fun ns t hm => by
        have := size_mem_B hm; have := depth_mem_B hm
        simp only [Bnd, Middle.size, depth] at hs ⊢; omega)
    simp only [compileTerm]
    repeat (first | exact ihd | exact iha _ _ | exact InvA.mat _ | ar_step)
  | .fix defs idx, hs => by
    have hfv := length_freeAboveD Γ.length defs.length defs
    have hfv' := length_freeAboveD_le Γ.length defs.length defs
    have ihf : ∀ fs i, fs.length = defs.length → InvA lenv (fun _ => True)
        (compileFix Γ.length (freeAboveD Γ.length defs.length defs) fs i defs) :=
      fun fs i hl => compileFix_ar hC _ _ fs i defs (by simp only [Bnd, Middle.size, depth] at hs; omega)
        (fun d hd => by
          have := size_mem_D hd; have := depth_mem_D hd
          simp only [Bnd, Middle.size, depth] at hs ⊢; omega)
    simp only [compileTerm]
    refine InvA.bind (InvA.lookupAll _ _) fun us _ => ?_
    refine InvA.bind (InvA.mapM (fun _ => InvA.freshFun _) _) fun fs hfs => ?_
    refine InvA.bind (InvA.forIn (fun _ _ => InvA.bind (InvA.recordOrigin _ _) fun _ _ =>
      InvA.pure trivial) _ _) fun _ _ => ?_
    refine InvA.bind (ihf _ _ hfs) fun _ _ => ?_
    repeat ar_step
termination_by t => sizeOf t

theorem compileArgs_ar (hC : ctorB lenv = true) (Γ : List FVarId) :
    ∀ t, Bnd Γ.length t → InvA lenv (fun _ => True) (compileArgs Γ t)
  | .app f a, hs => by
    rw [compileArgs_app]
    exact InvA.argSnoc (compileArgs_ar hC Γ f (by bnd hs)) (compileTerm_ar hC Γ a (by bnd hs))
  | .box, _ | .bvar _, _ | .fvar _, _ | .prim _, _ | .lambda _ _, _ | .letIn _ _ _, _
  | .const _, _ | .construct _ _ _, _ | .case _ _ _, _ | .proj _ _, _ | .fix _ _, _ => by
    rw [compileArgs_nil Γ (by simp)]; exact InvA.pure trivial
termination_by t => sizeOf t

theorem compileAlts_ar (hC : ctorB lenv = true) (Γ : List FVarId) (ind : InductiveId) (pars : Nat)
    (x j : FVarId) (c : Nat) :
    ∀ brs, (∀ ns t, (ns, t) ∈ brs → Bnd (ns.length + Γ.length) t) →
      InvA lenv (fun _ => True) (compileAlts Γ ind pars x j c brs)
  | [], _ => by simp only [compileAlts]; exact InvA.pure trivial
  | (ns, t) :: brs, hb => by
    have iht : ∀ Γ' : List FVarId, Γ'.length = ns.length + Γ.length →
        InvA lenv (fun _ => True) (compileTerm Γ' t) := fun Γ' h =>
      compileTerm_ar hC Γ' t (h ▸ hb ns t (by simp))
    have ihr := compileAlts_ar hC Γ ind pars x j (c + 1) brs
      (fun ns' t' hm => hb ns' t' (List.mem_cons_of_mem _ hm))
    simp only [compileAlts]
    refine InvA.bind (InvA.mapM (fun _ => InvA.freshVar) _) fun ys hys => ?_
    refine InvA.bind (iht _ (by simp only [List.length_append, List.length_reverse, hys])) fun q _ => InvA.bind (InvA.mat q) fun r _ => ?_
    obtain ⟨ct, rv⟩ := r
    exact InvA.bind ihr fun _ _ => InvA.pure trivial
termination_by brs => sizeOf brs

theorem compileFix_ar (hC : ctorB lenv = true) (n : Nat) (fvs : List Nat) (fs : List Name) (i : Nat) :
    ∀ defs, fvs.length + 1 < 2 ^ 16 → (∀ d ∈ defs, Bnd (fs.length + n) d.body) →
      InvA lenv (fun _ => True) (compileFix n fvs fs i defs)
  | [], _, _ => by simp only [compileFix]; exact InvA.pure trivial
  | ⟨na, b, ra⟩ :: ds, hfv, hd => by
    have ihr := compileFix_ar hC n fvs fs (i + 1) ds hfv (fun d h => hd d (List.mem_cons_of_mem _ h))
    have hb : Bnd (fs.length + n) b := hd ⟨na, b, ra⟩ (by simp)
    cases b
    case lambda nb bb =>
      have ihb : ∀ (x : FVarId) (Γ' : List FVarId), Γ'.length = fs.length + n →
          InvA lenv (fun _ => True) (compileTerm (x :: Γ') bb) := fun x Γ' h =>
        compileTerm_ar hC _ bb (by rw [List.length_cons, h]; bnd hb)
      simp only [compileFix]
      refine InvA.bind (InvA.fixPrelude n fvs fs) fun p hp => ?_
      obtain ⟨qs, x, cv, Γ'⟩ := p
      refine InvA.bind (ihb _ _ hp.2) fun q _ => InvA.bind (InvA.mat q) fun r _ => ?_
      obtain ⟨cb, rv⟩ := r
      exact InvA.bind (InvA.emitDecl (arD_mkDecl (by
        simp only [List.length_append, List.length_singleton]; simp only at hp; omega))) fun _ _ => ihr
    all_goals
      have ihb : ∀ Γ' : List FVarId, Γ'.length = fs.length + n →
          InvA lenv (fun _ => True) (compileTerm Γ' _) := fun Γ' h => compileTerm_ar hC Γ' _ (h ▸ hb)
      simp only [compileFix]
      refine InvA.bind (InvA.fixPrelude n fvs fs) fun p hp => ?_
      obtain ⟨qs, x, cv, Γ'⟩ := p
      refine InvA.bind (ihb _ hp.2) fun q _ => InvA.bind (InvA.mat q) fun r _ => ?_
      obtain ⟨cb, v⟩ := r
      refine InvA.bind (InvA.bindV _) fun u _ => ?_
      obtain ⟨ca, rv⟩ := u
      exact InvA.bind (InvA.emitDecl (arD_mkDecl (by
        simp only [List.length_append, List.length_singleton]; simp only at hp; omega))) fun _ _ => ihr
termination_by defs => sizeOf defs
end

/-! ## The program -/

theorem InvA.boxDecl : InvA lenv ArD PassB.boxDecl := by
  unfold PassB.boxDecl
  refine InvA.bindT InvA.freshVar fun x => ?_
  refine InvA.bindT (InvA.bindV _) fun p => ?_
  obtain ⟨c, y⟩ := p
  exact InvA.pure (arD_mkDecl (by simp))

theorem InvA.wrapDecl (hC : ctorB lenv = true) (ind : InductiveId) (c : Nat) :
    InvA lenv ArD (PassB.wrapDecl ind c) := by
  unfold PassB.wrapDecl
  refine InvA.bind (InvA.ctorArity hC _ _) fun ar har => ?_
  refine InvA.bind (InvA.mapM (fun _ => InvA.freshVar) _) fun ps hps => ?_
  refine InvA.bindT (InvA.bindV _) fun p => ?_
  obtain ⟨cc, y⟩ := p
  refine InvA.bindT InvA.read' fun l => ?_
  exact InvA.pure (arD_mkDecl (by simp only [List.length_range] at hps; omega))

theorem compileProgramM_ar {t : LBTerm} (hC : ctorB lenv = true) (hs : sizeEB lenv t = true) :
    InvA lenv (fun _ => True) (compileProgramM t) := by
  simp only [sizeEB, Bool.and_eq_true, List.all_eq_true] at hs
  obtain ⟨⟨ht, hb⟩, -⟩ := hs
  unfold compileProgramM
  refine InvA.bind InvA.read fun l hl => ?_
  subst hl
  refine InvA.bindT (InvA.forIn_mem _ (fun kn hk _ => ?_) _) fun _ => ?_
  · split
    · rename_i b hlk
      have hsz : sizeOK b = true := by
        have := hb kn hk
        rw [hlk] at this
        exact this
      refine InvA.bindT (compileTerm_ar hC List.nil b (bnd_of_sizeOK hsz)) fun q => ?_
      refine InvA.bindT (InvA.mat q) fun r => ?_
      obtain ⟨c, x⟩ := r
      exact InvA.bindT (InvA.emitDecl (arD_mkDecl (by simp))) fun _ => InvA.pure trivial
    · split
      · exact InvA.bindT (InvA.throw' _) fun _ => InvA.pure trivial
      · exact InvA.pure trivial
    · exact InvA.throw' _
  · refine InvA.bindT (compileTerm_ar hC List.nil t (bnd_of_sizeOK ht)) fun q => ?_
    refine InvA.bindT (InvA.mat q) fun r => ?_
    obtain ⟨c, x⟩ := r
    refine InvA.bindT (InvA.emitDecl (arD_mkDecl (by simp))) fun _ => ?_
    refine InvA.bind InvA.boxDecl fun d hd => InvA.bindT (InvA.emitDecl hd) fun _ => ?_
    refine InvA.bindT (InvA.forIn (fun p _ => ?_) _ _) fun _ => InvA.pure trivial
    obtain ⟨kn, d⟩ := p
    dsimp only
    split
    · refine InvA.bindT (InvA.forIn (fun q _ => ?_) _ _) fun _ => InvA.pure trivial
      obtain ⟨oib, j⟩ := q
      dsimp only
      refine InvA.bindT (InvA.forIn (fun c _ => ?_) _ _) fun _ => InvA.pure trivial
      refine InvA.bindT (InvA.mono (InvA.ctorArity hC _ _) fun _ _ => trivial) fun _ => ?_
      split
      · exact InvA.bind (InvA.wrapDecl hC _ _) fun d hd => InvA.bindT (InvA.emitDecl hd) fun _ =>
          InvA.pure trivial
      · exact InvA.pure trivial
    · exact InvA.pure trivial

/-- The arity of every wrapped operation is below the emitter's bound. -/
theorem war_lt : ∀ g ∈ E2E.NatW.goodW, E2E.NatW.war g < 2 ^ 16 := by decide +kernel

/-- **Pass B's output passes `arB`** under `WfLBE2`. -/
theorem arB_passBOut {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hC : ctorB lenv = true) (hs : sizeEB lenv t = true) (hout : passBOut lenv t = .ok out) :
    arB (wrapDs out.decls) = true := by
  obtain ⟨s, hrun, rfl⟩ := passBOut_inv hout
  have hst : StA s := ((compileProgramM_ar hC hs).run _ _ _ hrun (fun d hd => by simp at hd)).1
  simp only [arB, wrapDs, List.all_append, List.all_map, Bool.and_eq_true, List.all_eq_true,
    Function.comp, decide_eq_true_eq]
  refine ⟨fun d hd => hst d hd, fun g hg => ?_⟩
  simp only [E2E.NatW.wrapper, E2E.NatW.wparams, mkDecl, List.size_toArray, List.length_map]
  rw [List.length_range]
  exact war_lt g hg

theorem arB_of_wfLBE2 {p : Pipeline.Spec.LProg} {out : PassBOut} (hp : WfLBE2 p)
    (hout : passBOut p.1 p.2 = .ok out) : arB (wrapDs out.decls) = true := by
  have hf := hp.fmt
  simp only [fmtB, Bool.and_eq_true] at hf
  exact arB_passBOut hf.1.1 hp.toWfLBE.size hout

/-! ## The second corrected invariant reduced to three conjuncts -/

/-- The open part of the second corrected invariant after `wcheck`, `sigBP` and `arB`:
the emitter's fragment, its source check and the names. -/
def B_wf_rest3_statement : Prop :=
  ∀ (p : Pipeline.Spec.LProg) (out : PassBOut), WfLBE2 p → passBOut p.1 p.2 = .ok out →
    PureVeir.Proof.InFragment (rtOfP (wrapDs out.decls) (EmitRelN.widthsN out.decls))
        (IProg.ofDeclsP (wrapDs out.decls)) (wrapDs out.decls) = true ∧
      srcProgB (wrapDs out.decls) = true ∧ namesP2 (wrapDs out.decls) = true

/-- **The second corrected invariant from its three open conjuncts.** -/
theorem B_wf_corrected2_of_rest3 (H : B_wf_rest3_statement) : B_wf_corrected2_statement :=
  B_wf_corrected2_of_rest fun p out hp ho =>
    let ⟨h1, h2, h3⟩ := H p out hp ho
    ⟨h1, h2, h3, arB_of_wfLBE2 hp ho⟩

/-- Pass B as a pass with invariants (`pre := WfLBE2`, `post := WfPure`) from the three open
conjuncts. -/
def passBPassR3 (H : B_wf_rest3_statement) : PassI LBoxN PureN :=
  passBPassE2 (B_wf_corrected2_of_rest3 H)

end LcnfProof.PassB.N.WfB
