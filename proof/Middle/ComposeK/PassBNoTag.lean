import LcnfProof.PassBN.WSelf
import Middle.ComposeK.PrimsD

/-!
# Pass B calls no `getObjTagNat`

Pass B's `fap` and `pap` targets are builtins of `natOps` (`natCall`, the partial application of
an unapplied operation), globals of constants (`constName`), lifted globals (`passB.lam k`,
`passB.fix k`, or `anonymous` for a missing index), constructor wrappers (`ctorWrapName`) and
`boxName`; none of them is `getObjTagNat` (a one-component name outside `natOps`). The invariant
`InvT` of the compilation monad, in the form of `InvH` (`WSelf.lean`) with the fixed
name `getObjTagNat` and with `pap` targets included: every emitted declaration has no `fap`/`pap`
of `getObjTagNat`, and a compiled context keeps this.

* `noTag_passBOut : passBOut lenv t = .ok out → NoTagDs out.decls ∧ NamesNT out.decls`, without
  hypotheses on the program;
* `primsB_m4Ds_passBOut`: with `WfPure (m4Ds out.decls)` (the postcondition of `purePassC3`),
  `primsB (m4Ds out.decls) = true`.

Counterpart: none in CertiRocq.
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N

namespace LcnfProof.PassB.N.WfB.NT

/-- The builtin that `NoTagDs` excludes. -/
abbrev sv0 : Name := `getObjTagNat

/-- No call of `getObjTagNat` in a `let` value. -/
def letT : LetValue .impure → Bool
  | .fap f _ _ => f != sv0
  | .pap f _ _ => f != sv0
  | _ => true

mutual
/-- No call of `getObjTagNat` in the code. -/
def codeT : Code .impure → Bool
  | .let d k => letT d.value && codeT k
  | .jp (.mk _ _ _ _ v) k => codeT v && codeT k
  | .cases (.mk _ _ _ alts) => altsT alts
  | .uset _ _ _ k _ => codeT k
  | .sset _ _ _ _ _ k _ => codeT k
  | .inc _ _ _ _ k _ => codeT k
  | .dec _ _ _ _ _ k _ => codeT k
  | .return _ => true
  | .jmp _ _ => true
  | .unreach _ => true
  | _ => false

def altsT : Array (Alt .impure) → Bool
  | ⟨l⟩ => altlT l

def altlT : List (Alt .impure) → Bool
  | [] => true
  | a :: l => altT a && altlT l

def altT : Alt .impure → Bool
  | .alt _ _ c _ => codeT c
  | .ctorAlt _ c _ => codeT c
  | .default c => codeT c
end

/-! ## Contexts and states -/

theorem codeT_let (d : LetDecl .impure) (k : Code .impure) :
    codeT (.let d k) = (letT d.value && codeT k) := by
  rw [codeT]

theorem codeT_jp (x : FVarId) (n : Name) (ps : Array (Param .impure)) (t : Lean.Expr)
    (v k : Code .impure) :
    codeT (.jp (.mk x n ps t v) k) = (codeT v && codeT k) := by
  rw [codeT]

theorem codeT_cases (tn : Name) (rt : Lean.Expr) (d : FVarId) (alts : List (Alt .impure)) :
    codeT (.cases (.mk tn rt d alts.toArray)) = altlT alts := by
  rw [codeT, altsT]

/-- A context that preserves `codeT`. -/
def CtxT (c : Ctx) : Prop := ∀ k, codeT k = true → codeT (c k) = true

theorem CtxT.id : CtxT id := fun _ h => h

theorem CtxT.comp {c c' : Ctx} (h : CtxT c) (h' : CtxT c') : CtxT (c ∘ c') :=
  fun k hk => h _ (h' k hk)

theorem CtxT.letV {x : FVarId} {v : LetValue .impure} (h : letT v = true) : CtxT (letV x v) :=
  fun k hk => by rw [PassB.letV, codeT_let, h, hk]; rfl

/-- A declaration `mkDecl f ps b` whose body calls `getObjTagNat` nowhere. -/
def DeclT (d : Decl .impure) : Prop := ∃ f ps b, d = mkDecl f ps b ∧ codeT b = true

theorem DeclT.mkDecl {f : Name} {ps : List FVarId} {b : Code .impure} (h : codeT b = true) :
    DeclT (mkDecl f ps b) := ⟨f, ps, b, rfl, h⟩

/-- The declarations of the state pass `codeT`. -/
def StT (st : St) : Prop := ∀ d ∈ st.decls.toList, DeclT d

/-! ## The invariant of an action -/

/-- A successful run of `x` keeps `StT` and returns a result satisfying `Q`. -/
structure InvT {α : Type} (lenv : GlobalDeclarations) (Q : α → Prop) (x : M α) : Prop where
  run : ∀ st a st', runM x lenv st = .ok (a, st') → StT st → StT st' ∧ Q a

variable {lenv : GlobalDeclarations}

theorem InvT.bind {α β : Type} {Q : α → Prop} {R : β → Prop} {x : M α} {f : α → M β}
    (hx : InvT lenv Q x) (hf : ∀ a, Q a → InvT lenv R (f a)) : InvT lenv R (x >>= f) := by
  refine ⟨fun st b st'' h hs => ?_⟩
  obtain ⟨a, st', h1, h2⟩ := runM_bind_ok.mp h
  obtain ⟨hs', ha⟩ := hx.run _ _ _ h1 hs
  exact (hf a ha).run _ _ _ h2 hs'

theorem InvT.pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : InvT lenv Q (Pure.pure a : M α) := by
  refine ⟨fun st b st' hr hs => ?_⟩
  obtain ⟨rfl, rfl⟩ := runM_pure_ok.mp hr
  exact ⟨hs, h⟩

theorem InvT.throw' {α : Type} {Q : α → Prop} (e : PassBError) :
    InvT lenv Q (MonadExceptOf.throw e : M α) := ⟨fun _ _ _ h => by cases h⟩

theorem InvT.read : InvT lenv (fun a => a = lenv) (MonadReader.read : M GlobalDeclarations) :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨hs, rfl⟩⟩

theorem InvT.freshVar : InvT lenv (fun _ => True) PassB.freshVar :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨hs, trivial⟩⟩

theorem InvT.freshFun (hint : Name) :
    InvT lenv (fun f => ∃ k, f = .num hint k) (PassB.freshFun hint) :=
  ⟨fun st _ _ h hs => by cases h; exact ⟨hs, _, rfl⟩⟩

theorem InvT.recordOrigin (f : Name) (o : Origin) :
    InvT lenv (fun _ => True) (PassB.recordOrigin f o) :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨hs, trivial⟩⟩

theorem InvT.emitDecl {d : Decl .impure} (hd : DeclT d) :
    InvT lenv (fun _ => True) (PassB.emitDecl d) := by
  refine ⟨fun st _ st' h hs => ?_⟩
  cases h
  refine ⟨fun d' hd' => ?_, trivial⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd'
  rcases hd' with h' | rfl
  · exact hs d' h'
  · exact hd

theorem InvT.bindV {v : LetValue .impure} (h : letT v = true) :
    InvT lenv (fun p => CtxT p.1) (PassB.bindV v) :=
  InvT.bind InvT.freshVar fun _ _ => InvT.pure (CtxT.letV h)

theorem InvT.mapM {α β : Type} {f : α → M β} (hf : ∀ a, InvT lenv (fun _ => True) (f a)) :
    ∀ l : List α, InvT lenv (fun _ => True) (l.mapM f)
  | [] => by simpa using (InvT.pure trivial : InvT lenv (fun _ : List β => True) (Pure.pure []))
  | a :: l => by
    simp only [List.mapM_cons]
    exact InvT.bind (hf a) fun _ _ => InvT.bind (InvT.mapM hf l) fun _ _ => InvT.pure trivial

theorem InvT.forIn_mem {α β : Type} {I : β → Prop} {f : α → β → M (ForInStep β)} :
    ∀ (l : List α), (∀ a ∈ l, ∀ b, I b → InvT lenv (fun r => I r.value) (f a b)) →
      ∀ (b : β), I b → InvT lenv I (ForIn.forIn l b f)
  | [], _, b, hb => by simpa using (InvT.pure hb : InvT lenv I (Pure.pure b))
  | a :: l, hf, b, hb => by
    simp only [List.forIn_cons]
    refine InvT.bind (hf a (by simp) b hb) fun r hr => ?_
    cases r with
    | done b' => exact InvT.pure hr
    | yield b' => exact InvT.forIn_mem l (fun a' ha' => hf a' (by simp [ha'])) b' hr

theorem InvT.forIn {α β : Type} {I : β → Prop} {f : α → β → M (ForInStep β)}
    (hf : ∀ a b, I b → InvT lenv (fun r => I r.value) (f a b)) :
    ∀ (l : List α) (b : β), I b → InvT lenv I (ForIn.forIn l b f)
  | [], b, hb => by simpa using (InvT.pure hb : InvT lenv I (Pure.pure b))
  | a :: l, b, hb => by
    simp only [List.forIn_cons]
    refine InvT.bind (hf a b hb) fun r hr => ?_
    cases r with
    | done b' => exact InvT.pure hr
    | yield b' => exact InvT.forIn hf l b' hr

/-! ## The names -/

/-- A name of the forms pass B creates for lifted globals is not `getObjTagNat`. -/
theorem num_ne (p : Name) (k : Nat) : (Name.num p k != sv0) = true := by
  simp [sv0]

theorem ctorWrapName_ne (l : GlobalDeclarations) (ind : InductiveId) (c : Nat) :
    (ctorWrapName l ind c != sv0) = true := by
  simp [ctorWrapName, sv0]

theorem boxName_ne : (boxName != sv0) = true := by decide

theorem constName_ne (l : GlobalDeclarations) (kn : Kername) : (constName l kn != sv0) = true := by
  simp [constName, sv0]

theorem natOps_ne : ∀ op ∈ natOps, (op.name != sv0) = true := by decide

theorem direct_ne {kn : Kername} {k : Nat} {op : NatOp} (h : natDirect? lenv kn k = some op) :
    (op.name != sv0) = true :=
  natOps_ne op (LcnfProof.PassB.N.WfB.natOpOf_mem (LcnfProof.PassB.N.WfB.natDirect_spec h).2)

theorem getD_ne {fs : List Name} (hfs : ∀ f ∈ fs, ∃ k, f = .num `passB.fix k) (i : Nat) :
    (fs.getD i .anonymous != sv0) = true := by
  apply LcnfProof.PassB.N.WfB.getD_prop (P := fun g => (g != sv0) = true) (by decide)
  intro f hf
  obtain ⟨k, rfl⟩ := hfs f hf
  exact num_ne _ k

/-! ## The helpers of `compileTerm` -/

theorem InvT.pure_ctx {β : Type} {c : Ctx} {x : β} (h : CtxT c) :
    InvT lenv (fun p : Ctx × β => CtxT p.1) (Pure.pure (c, x) : M (Ctx × β)) := InvT.pure h

theorem InvT.materialize (a : Atom) : InvT lenv (fun p => CtxT p.1) (PassB.materialize a) := by
  unfold PassB.materialize
  split
  · exact InvT.pure CtxT.id
  · split
    · exact InvT.bindV rfl
    · exact InvT.bind InvT.read fun l _ => InvT.bindV (by simp only [letT]; exact ctorWrapName_ne _ _ _)

theorem InvT.mat {p : Ctx × Atom} (h : CtxT p.1) : InvT lenv (fun q => CtxT q.1) (PassB.mat p) := by
  obtain ⟨c, a⟩ := p
  unfold PassB.mat
  exact InvT.bind (InvT.materialize a) fun q hq => InvT.pure_ctx (CtxT.comp h hq)

theorem InvT.boxV : InvT lenv (fun p => CtxT p.1) PassB.boxV :=
  InvT.bindV (by simp only [letT]; exact boxName_ne)

theorem InvT.boxes : ∀ n, InvT lenv (fun p => CtxT p.1) (PassB.boxes n)
  | 0 => InvT.pure CtxT.id
  | n + 1 => by
    unfold PassB.boxes
    exact InvT.bind InvT.boxV fun _ h1 => InvT.bind (InvT.boxes n) fun _ h2 =>
      InvT.pure_ctx (CtxT.comp h1 h2)

theorem InvT.lookupAll (Γ : List FVarId) (is : List Nat) :
    InvT lenv (fun _ => True) (PassB.lookupAll Γ is) := by
  unfold PassB.lookupAll
  refine InvT.mapM (fun i => ?_) is
  split
  · exact InvT.pure trivial
  · exact InvT.throw' _

theorem InvT.boolConv (s : FVarId) : InvT lenv (fun p => CtxT p.1) (N.boolConv s) := by
  unfold N.boolConv
  dsimp only
  refine InvT.bind InvT.freshVar fun j _ => InvT.bind InvT.freshVar fun r _ =>
    InvT.bind InvT.freshVar fun y0 _ => InvT.bind InvT.freshVar fun y1 _ => InvT.pure_ctx fun k hk => ?_
  rw [codeT_jp, hk]
  rfl

theorem codeT_letU8 {x : FVarId} {v : LetValue .impure} (h : letT v = true) : CtxT (letU8 x v) :=
  fun k hk => by rw [letU8, codeT_let, h, hk]; rfl

theorem InvT.natCall {op : NatOp} (xs : List FVarId) (h : (op.name != sv0) = true) :
    InvT lenv (fun p => CtxT p.1) (N.natCall op xs) := by
  have hl : letT (.fap op.name (args xs) : LetValue .impure) = true := by simp only [letT, h]
  unfold N.natCall
  split
  · exact InvT.bind InvT.freshVar fun s _ => InvT.bind (InvT.boolConv s) fun p hp =>
      InvT.pure_ctx (CtxT.comp (codeT_letU8 (x := s) hl) hp)
  · split
    · exact InvT.bind InvT.freshVar fun s _ => InvT.bind (InvT.boolConv s) fun p hp =>
        InvT.bind InvT.boxV fun q hq => InvT.bind (InvT.bindV rfl) fun u hu =>
          InvT.pure_ctx (CtxT.comp (codeT_letU8 (x := s) hl) (CtxT.comp hp (CtxT.comp hq hu)))
    · exact InvT.bindV hl

/-- The invariant of the compilation of a term: the returned context preserves `codeT`. -/
abbrev QT : Ctx × Atom → Prop := fun p => CtxT p.1

theorem InvT.pure_ctxA {c : Ctx} {a : Atom} (h : CtxT c) :
    InvT lenv QT (Pure.pure (c, a) : M (Ctx × Atom)) := InvT.pure h

theorem InvT.appGenK {cf ca : M (Ctx × Atom)} (hf : InvT lenv QT cf) (ha : InvT lenv QT ca) :
    InvT lenv QT (N.appGenK cf ca) := by
  unfold N.appGenK
  refine InvT.bind hf fun p hp => ?_
  obtain ⟨c1, a1⟩ := p
  refine InvT.bind ha fun q hq => InvT.bind (InvT.mat hq) fun r hr => ?_
  obtain ⟨c2, x⟩ := r
  dsimp only
  split
  · split
    · exact InvT.bind (InvT.bindV rfl) fun u hu => InvT.pure_ctxA (CtxT.comp hp (CtxT.comp hr hu))
    · split
      · exact InvT.pure_ctxA (CtxT.comp hp hr)
      · exact InvT.throw' _
  · exact InvT.bind (InvT.bindV rfl) fun u hu => InvT.pure_ctxA (CtxT.comp hp (CtxT.comp hr hu))

/-- One more argument of a spine. -/
theorem InvT.argSnoc {cs : M (Ctx × List FVarId)} {ca : M (Ctx × Atom)}
    (hs : InvT lenv (fun p => CtxT p.1) cs) (ha : InvT lenv QT ca) :
    InvT lenv (fun p => CtxT p.1) (N.argSnoc cs ca) := by
  unfold N.argSnoc
  refine InvT.bind hs fun q0 hq0 => InvT.bind ha fun q hq => InvT.bind (InvT.mat hq) fun r hr => ?_
  obtain ⟨c0, xs⟩ := q0
  obtain ⟨c2, x⟩ := r
  exact InvT.pure (show CtxT (c0 ∘ c2) from CtxT.comp hq0 hr)

theorem InvT.appNat {f : LBTerm} {cs : M (Ctx × List FVarId)} {ca cf : M (Ctx × Atom)}
    (hs : InvT lenv (fun p => CtxT p.1) cs) (ha : InvT lenv QT ca) (hf : InvT lenv QT cf) :
    InvT lenv QT (N.appNat f cs ca cf) := by
  unfold N.appNat
  refine InvT.bind InvT.read fun l hl => ?_
  subst hl
  split
  · rename_i op hop
    obtain ⟨_, -, hd⟩ := natHead_direct hop
    refine InvT.bind (InvT.argSnoc hs ha) fun r hr => ?_
    obtain ⟨c2, xs⟩ := r
    exact InvT.bind (InvT.natCall _ (direct_ne hd)) fun u hu => InvT.pure_ctxA (CtxT.comp hr hu)
  · exact InvT.appGenK hf ha

theorem InvT.fixVals (fs : List Name) (hfs : ∀ f ∈ fs, ∃ k, f = .num `passB.fix k)
    (qs : List FVarId) : InvT lenv (fun p => CtxT p.1) (PassB.fixVals fs qs) := by
  unfold PassB.fixVals
  dsimp only
  refine InvT.bind (InvT.forIn (I := fun b : Ctx × List FVarId => CtxT b.1)
    (fun i b hb => ?_) _ _ CtxT.id) fun b hb => InvT.pure hb
  refine InvT.bind (InvT.bindV (by simp only [letT]; exact getD_ne hfs _)) fun p hp => ?_
  exact InvT.pure (show CtxT (b.1 ∘ p.1) from CtxT.comp hb hp)

theorem InvT.mapM_all {α β : Type} {P : β → Prop} {f : α → M β} (hf : ∀ a, InvT lenv P (f a)) :
    ∀ l : List α, InvT lenv (fun bs => ∀ b ∈ bs, P b) (l.mapM f)
  | [] => by simpa using (InvT.pure (by simp) : InvT lenv (fun bs : List β => ∀ b ∈ bs, P b) (Pure.pure []))
  | a :: l => by
    simp only [List.mapM_cons]
    exact InvT.bind (hf a) fun b hb => InvT.bind (InvT.mapM_all hf l) fun bs hbs =>
      InvT.pure (by simp only [List.mem_cons]; rintro c (rfl | hc); exacts [hb, hbs c hc])

theorem InvT.fixPrelude (n : Nat) (fvs : List Nat) (fs : List Name)
    (hfs : ∀ f ∈ fs, ∃ k, f = .num `passB.fix k) :
    InvT lenv (fun p => CtxT p.2.2.1) (PassB.fixPrelude n fvs fs) := by
  unfold PassB.fixPrelude
  refine InvT.bind (InvT.mapM (fun _ => InvT.freshVar) fvs) fun qs _ => ?_
  refine InvT.bind InvT.freshVar fun x _ => ?_
  refine InvT.bind (InvT.fixVals fs hfs qs) fun p hp => ?_
  obtain ⟨cv, ys⟩ := p
  exact InvT.pure hp

theorem CtxT.unreach : CtxT (fun _ => Code.unreach tobjTy) := fun _ _ => rfl

theorem CtxT.projs (pars : Nat) (x : FVarId) :
    ∀ l : List (Nat × FVarId),
      CtxT (l.foldr (fun (iy : Nat × FVarId) acc =>
        PassB.letV iy.2 (LetValue.oproj (pars + iy.1) x) ∘ acc) _root_.id)
  | [] => CtxT.id
  | (_, _) :: l => fun k hk => CtxT.letV rfl _ (CtxT.projs pars x l k hk)

theorem InvT.ctorArity (ind : InductiveId) (c : Nat) :
    InvT lenv (fun _ => True) (PassB.ctorArity ind c) := by
  unfold PassB.ctorArity
  refine InvT.bind InvT.read fun l _ => ?_
  split
  · exact InvT.pure trivial
  · exact InvT.throw' _

theorem CtxT.casesJp {j r x : FVarId} {alts : List (Alt .impure)} (h : altlT alts = true) :
    CtxT (fun k => .jp (.mk j `jp #[mkParam r] tobjTy k) (.cases ⟨`passB, tobjTy, x, alts.toArray⟩)) :=
  fun k hk => by rw [codeT_jp, hk, codeT_cases, h]; rfl

/-! ## `compileTerm` -/

set_option maxHeartbeats 4000000 in
mutual
theorem compileTerm_nt (Γ : List FVarId) : ∀ t, InvT lenv QT (compileTerm Γ t)
  | .box => by
    simp only [compileTerm]
    exact InvT.bind InvT.boxV fun p hp => by obtain ⟨c, x⟩ := p; exact InvT.pure_ctxA hp
  | .bvar i => by
    simp only [compileTerm]
    split
    · exact InvT.pure_ctxA CtxT.id
    · exact InvT.throw' _
  | .fvar _ => by simp only [compileTerm]; exact InvT.throw' _
  | .prim ⟨.primInt, _⟩ => by
    simp only [compileTerm]
    exact InvT.bind (InvT.bindV rfl) fun p hp => by obtain ⟨c, x⟩ := p; exact InvT.pure_ctxA hp
  | .lambda na b => by
    simp only [compileTerm]
    split
    · exact InvT.bind (InvT.bindV rfl) fun p hp => by obtain ⟨c, x⟩ := p; exact InvT.pure_ctxA hp
    · refine InvT.bind (InvT.lookupAll _ _) fun us _ => ?_
      refine InvT.bind (InvT.freshFun _) fun f hf => ?_
      obtain ⟨k, rfl⟩ := hf
      refine InvT.bind (InvT.recordOrigin _ _) fun _ _ => ?_
      refine InvT.bind (InvT.mapM (fun _ => InvT.freshVar) _) fun ps _ => ?_
      refine InvT.bind InvT.freshVar fun x _ => ?_
      refine InvT.bind (compileTerm_nt _ b) fun q hq => InvT.bind (InvT.mat hq) fun r hr => ?_
      obtain ⟨cb, rv⟩ := r
      refine InvT.bind (InvT.emitDecl (DeclT.mkDecl (hr _ rfl))) fun _ _ => ?_
      refine InvT.bind (InvT.bindV (by simp only [letT]; exact num_ne _ k)) fun p hp => ?_
      obtain ⟨c, y⟩ := p
      exact InvT.pure_ctxA hp
  | .letIn _ b0 b1 => by
    have ih0 := compileTerm_nt Γ b0
    have ih1 : ∀ x, InvT lenv QT (compileTerm (x :: Γ) b1) := fun x => compileTerm_nt _ b1
    simp only [compileTerm]
    refine InvT.bind ih0 fun q hq => InvT.bind (InvT.mat hq) fun r hr => ?_
    obtain ⟨c0, x⟩ := r
    refine InvT.bind (ih1 x) fun p hp => ?_
    obtain ⟨c1, a⟩ := p
    exact InvT.pure_ctxA (CtxT.comp hr hp)
  | .app f a => by
    have ihf := compileTerm_nt Γ f
    have iha := compileTerm_nt Γ a
    rw [compileTerm_app]; exact InvT.appNat (compileArgs_nt Γ f) iha ihf
  | .const kn => by
    simp only [compileTerm]
    refine InvT.bind InvT.read fun l hl => ?_
    subst hl
    split
    · refine InvT.bind InvT.read fun l hl => ?_
      subst hl
      refine InvT.bind (InvT.bindV (by simp only [letT]; exact constName_ne _ _)) fun p hp => ?_
      obtain ⟨c, y⟩ := p
      exact InvT.pure_ctxA hp
    · split
      · rename_i op hop
        refine InvT.bind (InvT.bindV (by
          simp only [letT]
          exact natOps_ne op (LcnfProof.PassB.N.WfB.natOpOf_mem hop))) fun p hp => ?_
        obtain ⟨c, y⟩ := p
        exact InvT.pure_ctxA hp
      · exact InvT.throw' _
    · exact InvT.throw' _
  | .construct _ _ List.nil => by
    simp only [compileTerm]
    exact InvT.bind (InvT.ctorArity _ _) fun _ _ => InvT.pure_ctxA CtxT.id
  | .construct _ _ (_ :: _) => by simp only [compileTerm]; exact InvT.throw' _
  | .proj _ d => by
    have ihd := compileTerm_nt Γ d
    simp only [compileTerm]
    refine InvT.bind ihd fun q hq => InvT.bind (InvT.mat hq) fun r hr => ?_
    obtain ⟨cd, x⟩ := r
    refine InvT.bind InvT.read fun l hl => ?_
    subst hl
    split
    · exact InvT.bind InvT.boxV fun p hp => by
        obtain ⟨c, y⟩ := p; exact InvT.pure_ctxA (CtxT.comp hr hp)
    · exact InvT.bind (InvT.bindV rfl) fun p hp => by
        obtain ⟨c, y⟩ := p; exact InvT.pure_ctxA (CtxT.comp hr hp)
    · exact InvT.throw' _
  | .case (ind, pars) d List.nil => by
    have ihd := compileTerm_nt Γ d
    have iha : ∀ x j, InvT lenv (fun as => altlT as = true) (compileAlts Γ ind pars x j 0 List.nil) :=
      fun x j => compileAlts_nt Γ ind pars x j 0 _
    simp only [compileTerm]
    refine InvT.bind ihd fun q hq => InvT.bind (InvT.mat hq) fun r hr => ?_
    obtain ⟨cd, x⟩ := r
    refine InvT.bind InvT.read fun l hl => ?_
    subst hl
    split
    · split
      · exact InvT.throw' _
      · exact InvT.pure_ctxA (CtxT.comp hr CtxT.unreach)
    · split
      · exact InvT.throw' _
      · exact InvT.bind InvT.freshVar fun j _ => InvT.bind InvT.freshVar fun r' _ =>
          InvT.bind (iha x j) fun alts ha => InvT.pure_ctxA (CtxT.comp hr (CtxT.casesJp ha))
    · exact InvT.throw' _
  | .case (ind, pars) d (List.cons (ns0, f) List.nil) => by
    have ihd := compileTerm_nt Γ d
    have iha : ∀ x j, InvT lenv (fun as => altlT as = true)
        (compileAlts Γ ind pars x j 0 (List.cons (ns0, f) List.nil)) :=
      fun x j => compileAlts_nt Γ ind pars x j 0 _
    have ihf : ∀ Γ', InvT lenv QT (compileTerm Γ' f) := fun Γ' => compileTerm_nt Γ' f
    simp only [compileTerm]
    refine InvT.bind ihd fun q hq => InvT.bind (InvT.mat hq) fun r hr => ?_
    obtain ⟨cd, x⟩ := r
    refine InvT.bind InvT.read fun l hl => ?_
    subst hl
    split
    · split
      · exact InvT.throw' _
      · exact InvT.bind (InvT.boxes _) fun p hp => by
          obtain ⟨cb, ys⟩ := p
          exact InvT.bind (ihf _) fun q hq => by
            obtain ⟨cf, a⟩ := q; exact InvT.pure_ctxA (CtxT.comp hr (CtxT.comp hp hq))
    · split
      · exact InvT.throw' _
      · exact InvT.bind InvT.freshVar fun j _ => InvT.bind InvT.freshVar fun r' _ =>
          InvT.bind (iha x j) fun alts ha => InvT.pure_ctxA (CtxT.comp hr (CtxT.casesJp ha))
    · exact InvT.throw' _
  | .case (ind, pars) d (b1 :: b2 :: brs) => by
    have ihd := compileTerm_nt Γ d
    have iha : ∀ x j, InvT lenv (fun as => altlT as = true)
        (compileAlts Γ ind pars x j 0 (b1 :: b2 :: brs)) :=
      fun x j => compileAlts_nt Γ ind pars x j 0 _
    simp only [compileTerm]
    refine InvT.bind ihd fun q hq => InvT.bind (InvT.mat hq) fun r hr => ?_
    obtain ⟨cd, x⟩ := r
    refine InvT.bind InvT.read fun l hl => ?_
    subst hl
    split
    · split
      · exact InvT.throw' _
      · exact InvT.pure_ctxA (CtxT.comp hr CtxT.unreach)
    · split
      · exact InvT.throw' _
      · exact InvT.bind InvT.freshVar fun j _ => InvT.bind InvT.freshVar fun r' _ =>
          InvT.bind (iha x j) fun alts ha => InvT.pure_ctxA (CtxT.comp hr (CtxT.casesJp ha))
    · exact InvT.throw' _
  | .fix defs idx => by
    simp only [compileTerm]
    refine InvT.bind (InvT.lookupAll _ _) fun us _ => ?_
    refine InvT.bind (InvT.mapM_all (P := fun f => ∃ k, f = .num `passB.fix k)
      (fun _ => InvT.freshFun _) _) fun fs hfs => ?_
    refine InvT.bind (InvT.forIn (I := fun _ => True)
      (fun _ _ _ => InvT.bind (InvT.recordOrigin _ _) fun _ _ => InvT.pure trivial) _ _ trivial)
      fun _ _ => ?_
    refine InvT.bind (compileFix_nt _ _ fs 0 defs hfs) fun _ _ => ?_
    split
    · rename_i f hf
      have hfm : f ∈ fs := by
        simp only [List.getElem?_eq_some_iff] at hf
        obtain ⟨_, rfl⟩ := hf
        exact List.getElem_mem _
      obtain ⟨k, rfl⟩ := hfs f hfm
      refine InvT.bind (InvT.bindV (by simp only [letT]; exact num_ne _ k)) fun p hp => ?_
      obtain ⟨c, y⟩ := p
      exact InvT.pure_ctxA hp
    · exact InvT.throw' _
termination_by t => sizeOf t

theorem compileArgs_nt (Γ : List FVarId) :
    ∀ t, InvT lenv (fun p => CtxT p.1) (compileArgs Γ t)
  | .app f a => by
    rw [compileArgs_app]; exact InvT.argSnoc (compileArgs_nt Γ f) (compileTerm_nt Γ a)
  | .box | .bvar _ | .fvar _ | .prim _ | .lambda _ _ | .letIn _ _ _ | .const _
  | .construct _ _ _ | .case _ _ _ | .proj _ _ | .fix _ _ => by
    rw [compileArgs_nil Γ (by simp)]; exact InvT.pure CtxT.id
termination_by t => sizeOf t

theorem compileAlts_nt (Γ : List FVarId) (ind : InductiveId) (pars : Nat) (x j : FVarId) (c : Nat) :
    ∀ brs, InvT lenv (fun as => altlT as = true) (compileAlts Γ ind pars x j c brs)
  | [] => by simp only [compileAlts]; exact InvT.pure rfl
  | (ns, t) :: brs => by
    have iht : ∀ Γ', InvT lenv QT (compileTerm Γ' t) := fun Γ' => compileTerm_nt Γ' t
    have ihr := compileAlts_nt Γ ind pars x j (c + 1) brs
    simp only [compileAlts]
    refine InvT.bind (InvT.mapM (fun _ => InvT.freshVar) _) fun ys _ => ?_
    refine InvT.bind (iht _) fun q hq => InvT.bind (InvT.mat hq) fun r hr => ?_
    obtain ⟨ct, rv⟩ := r
    refine InvT.bind ihr fun rest hrest => InvT.pure ?_
    simp only [altlT, altT, hrest, Bool.and_true]
    exact CtxT.projs pars x _ _ (hr _ rfl)
termination_by brs => sizeOf brs

theorem compileFix_nt (n : Nat) (fvs : List Nat) (fs : List Name) (i : Nat) :
    ∀ defs, (∀ f ∈ fs, ∃ k, f = .num `passB.fix k) →
      InvT lenv (fun _ => True) (compileFix n fvs fs i defs)
  | [], _ => by simp only [compileFix]; exact InvT.pure trivial
  | ⟨na, b, ra⟩ :: ds, hfs => by
    have ihr := compileFix_nt n fvs fs (i + 1) ds hfs
    cases b
    case lambda nb bb =>
      simp only [compileFix]
      refine InvT.bind (InvT.fixPrelude n fvs fs hfs) fun p hp => ?_
      obtain ⟨qs, x, cv, Γ'⟩ := p
      refine InvT.bind (compileTerm_nt _ bb) fun q hq =>
        InvT.bind (InvT.mat hq) fun r hr => ?_
      obtain ⟨cb, rv⟩ := r
      exact InvT.bind (InvT.emitDecl (DeclT.mkDecl (hp _ (hr _ rfl)))) fun _ _ => ihr
    all_goals
      simp only [compileFix]
      refine InvT.bind (InvT.fixPrelude n fvs fs hfs) fun p hp => ?_
      obtain ⟨qs, x, cv, Γ'⟩ := p
      refine InvT.bind (compileTerm_nt _ _) fun q hq =>
        InvT.bind (InvT.mat hq) fun r hr => ?_
      obtain ⟨cb, v⟩ := r
      refine InvT.bind (InvT.bindV rfl) fun u hu => ?_
      obtain ⟨ca, rv⟩ := u
      exact InvT.bind (InvT.emitDecl (DeclT.mkDecl (hp _ (hr _ (hu _ rfl))))) fun _ _ => ihr
termination_by defs => sizeOf defs
end

/-! ## The program -/

theorem compileProgramM_nt {t : LBTerm} : InvT lenv (fun _ => True) (compileProgramM t) := by
  unfold compileProgramM
  refine InvT.bind InvT.read fun l hl => ?_
  subst l
  refine InvT.bind (InvT.forIn_mem (I := fun _ => True) _ (fun kn hk _ _ => ?_) _ trivial)
    fun _ _ => ?_
  · split
    · rename_i b hb
      refine InvT.bind (compileTerm_nt List.nil b) fun q hq => ?_
      refine InvT.bind (InvT.mat hq) fun r hr => ?_
      obtain ⟨c, x⟩ := r
      exact InvT.bind (InvT.emitDecl (DeclT.mkDecl (hr _ rfl))) fun _ _ => InvT.pure trivial
    · split
      · exact InvT.bind (InvT.throw' (Q := fun _ => True) _) fun _ _ => InvT.pure trivial
      · exact InvT.pure trivial
    · exact InvT.throw' _
  · refine InvT.bind (compileTerm_nt List.nil t) fun q hq => ?_
    refine InvT.bind (InvT.mat hq) fun r hr => ?_
    obtain ⟨c, x⟩ := r
    refine InvT.bind (InvT.emitDecl (DeclT.mkDecl (hr _ rfl))) fun _ _ => ?_
    have hbox : InvT lenv (fun d => DeclT d) PassB.boxDecl := by
      unfold PassB.boxDecl
      exact InvT.bind InvT.freshVar fun _ _ =>
        InvT.bind (InvT.bindV (by simp only [letT]; exact boxName_ne)) fun p hp => by
          obtain ⟨c, y⟩ := p
          exact InvT.pure (DeclT.mkDecl (hp _ rfl))
    refine InvT.bind hbox fun d hd => InvT.bind (InvT.emitDecl hd) fun _ _ => ?_
    have hw : ∀ ind c, InvT lenv (fun d => DeclT d) (PassB.wrapDecl ind c) := by
      intro ind c
      unfold PassB.wrapDecl
      refine InvT.bind (InvT.ctorArity _ _) fun _ _ => ?_
      refine InvT.bind (InvT.mapM (fun _ => InvT.freshVar) _) fun _ _ => ?_
      refine InvT.bind (InvT.bindV rfl) fun p hp => ?_
      obtain ⟨cc, y⟩ := p
      exact InvT.bind InvT.read fun l hl => by
        subst l
        exact InvT.pure (DeclT.mkDecl (hp _ rfl))
    refine InvT.bind (InvT.forIn (I := fun _ => True) (fun p _ _ => ?_) _ _ trivial) fun _ _ =>
      InvT.pure trivial
    obtain ⟨kn, d⟩ := p
    dsimp only
    split
    · refine InvT.bind (InvT.forIn (I := fun _ => True) (fun q _ _ => ?_) _ _ trivial) fun _ _ =>
        InvT.pure trivial
      obtain ⟨oib, j⟩ := q
      dsimp only
      refine InvT.bind (InvT.forIn (I := fun _ => True) (fun c _ _ => ?_) _ _ trivial) fun _ _ =>
        InvT.pure trivial
      refine InvT.bind (InvT.ctorArity _ _) fun _ _ => ?_
      split
      · exact InvT.bind (hw _ _) fun d hd => InvT.bind (InvT.emitDecl hd) fun _ _ => InvT.pure trivial
      · exact InvT.pure trivial
    · exact InvT.pure trivial

/-- `codeT` is the call clause `noTag`. -/
theorem callsB_of_codeT : ∀ (N : Nat) (c : Code .impure), sizeOf c < N → codeT c = true →
    Middle.EmitWf.callsB Middle.ComposeK.noTag c = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    rw [codeT_let, Bool.and_eq_true] at h
    rw [Middle.ComposeK.callsB_let', Bool.and_eq_true]
    refine ⟨?_, ih k hk h.2⟩
    have h1 := h.1
    cases hv : d.value with
    | fap f args hh => rw [hv] at h1; simpa [letT, Middle.ComposeK.lvB, Middle.ComposeK.noTag] using h1
    | pap f args hh => rw [hv] at h1; simpa [letT, Middle.ComposeK.lvB, Middle.ComposeK.noTag] using h1
    | _ => rfl
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    rw [codeT_jp, Bool.and_eq_true] at h
    rw [Middle.ComposeK.callsB_jp, Bool.and_eq_true]
    exact ⟨ih v hv h.1, ih k hk h.2⟩
  | cases cs =>
    obtain ⟨tn, rty, dsc, ⟨l⟩⟩ := cs
    rw [codeT_cases] at h
    rw [Middle.ComposeK.callsB_cases_mk, List.all_eq_true]
    intro a ha
    have hs := Middle.Known.Wf.sizeOf_mem_alt (cs := ⟨tn, rty, dsc, ⟨l⟩⟩)
      (Array.mem_toList_iff.mp ha)
    simp only [Code.cases.sizeOf_spec] at hcN
    have hal : ∀ {l : List (Alt .impure)}, altlT l = true → ∀ a ∈ l, codeT a.getCode = true := by
      intro l
      induction l with
      | nil => intro _ a ha; cases ha
      | cons b l ihl =>
        intro hl a ha
        simp only [altlT, Bool.and_eq_true] at hl
        rcases List.mem_cons.mp ha with rfl | ha
        · cases a <;> simpa [altT, Alt.getCode] using hl.1
        · exact ihl hl.2 a ha
    exact ih _ (by omega) (hal h a ha)
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    rw [codeT] at h
    rw [Middle.EmitWf.callsB]
    exact ih k hk h
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    rw [codeT] at h
    rw [Middle.EmitWf.callsB]
    exact ih k hk h
  | inc y n c' p' k hh =>
    have hk : sizeOf k < N := by simp only [Code.inc.sizeOf_spec] at hcN; omega
    rw [codeT] at h
    rw [Middle.EmitWf.callsB]
    exact ih k hk h
  | dec y n c' p' o k hh =>
    have hk : sizeOf k < N := by simp only [Code.dec.sizeOf_spec] at hcN; omega
    rw [codeT] at h
    rw [Middle.EmitWf.callsB]
    exact ih k hk h
  | jmp => rw [Middle.EmitWf.callsB]
  | «return» => rw [Middle.EmitWf.callsB]
  | unreach => rw [Middle.EmitWf.callsB]
  | «fun» _ _ hh => cases hh
  | oset => simp [codeT] at h
  | setTag => simp [codeT] at h
  | del => simp [codeT] at h

/-- **Pass B calls no `getObjTagNat` and declares no global of that name** (no hypothesis on
the program). -/
theorem noTag_passBOut {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hout : passBOut lenv t = .ok out) :
    Middle.ComposeK.NoTagDs out.decls ∧ Middle.ComposeK.NamesNT out.decls := by
  have hnm : Middle.ComposeK.NamesNT out.decls := by
    intro d hd
    have h1 := Middle.ComposeK.okName_wrapDs_passBOut hout (E2E.NatW.wrapDecl d)
      (by simp only [wrapDs, List.mem_append, List.mem_map]; exact .inl ⟨d, hd, rfl⟩)
    have h0 : Middle.EmitWf.okName `getObjTagNat = false := by decide +kernel
    unfold Middle.ComposeK.noTag
    rw [bne_iff_ne]
    intro e
    rw [show (E2E.NatW.wrapDecl d).name = d.name from rfl, e, h0] at h1
    cases h1
  refine ⟨?_, hnm⟩
  obtain ⟨s, hrun, rfl⟩ := passBOut_inv hout
  have hst : StT s := (compileProgramM_nt.run _ _ _ hrun (fun d hd => by simp at hd)).1
  intro d hd b hb
  obtain ⟨f, ps, b', rfl, hb'⟩ := hst d hd
  simp only [mkDecl, DeclValue.code.injEq] at hb
  subst hb
  exact callsB_of_codeT _ _ (Nat.lt_succ_self _) hb'

/-- **`primsB` of P1–P5's output on pass B's output**, from `WfPure` of that output (the
postcondition of `purePassC3`). -/
theorem primsB_m4Ds_passBOut {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hout : passBOut lenv t = .ok out) (hw : WfPure (Middle.M4.m4Ds out.decls)) :
    Middle.EmitWf.primsB (Middle.M4.m4Ds out.decls) = true := by
  obtain ⟨h1, h2⟩ := noTag_passBOut hout
  exact Middle.ComposeK.primsB_of_wfPure_noTag hw (Middle.ComposeK.noTag_m4Ds h1 h2).1

end LcnfProof.PassB.N.WfB.NT
