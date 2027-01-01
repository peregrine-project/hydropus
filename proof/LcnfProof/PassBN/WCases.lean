import LcnfProof.PassBN.WTy

/-!
# The `cases` of pass B's output: type names and tags below `250`

A part of the check `chk` of pass B's bodies (`B_chk_decls_statement`): `chk` admits a
`cases` on an object only with a type name outside `scalarTypeNames` and constructor tags below
`250` (`tagsBelow`), on a `UInt8` scalar only with a scalar type name. Pass B's `cases` come from
a `case` of the term (type name `passB`), whose alternatives are numbered from `0`
(`compileAlts`), and from `boolConv` (type name `UInt8`, tags `0`, `1`); `casesOK` (in `fmtB`)
bounds the branches of every `case` by `250`. The invariant `InvH` of the compilation monad (the
one of `WSelf.lean`, with the code predicate `fapOK`: every `cases` has the type name `passB` or
`UInt8` and tags below `250`; the parameter `sv` is unused), with `casesOK` of the compiled term as
hypothesis, gives `declH_wrapDs`: under `selfB` and `fmtB`, every declaration of `wrapDs` of pass
B's output is `mkDecl f ps b` with `fapOK f b`.

Counterpart: none in CertiRocq.
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N

namespace LcnfProof.PassB.N.WfB.Cs

/-- The type names of pass B's `cases`: `passB` (on an object) or `UInt8` (`boolConv`). -/
def tnB (tn : Name) : Bool := tn == `passB || tn == ``UInt8

/-- No condition on a `let` value. -/
def letF (_sv : Name) : LetValue .impure → Bool := fun _ => true

mutual
/-- Every `cases` of the code has the type name `passB` or `UInt8` and tags below `250`. -/
def fapOK (sv : Name) : Code .impure → Bool
  | .let d k => letF sv d.value && fapOK sv k
  | .jp (.mk _ _ _ _ v) k => fapOK sv v && fapOK sv k
  | .cases (.mk tn _ _ alts) => tnB tn && tagsBelow alts 250 && altsF sv alts
  | .uset _ _ _ k _ => fapOK sv k
  | .sset _ _ _ _ _ k _ => fapOK sv k
  | _ => true
def altsF (sv : Name) : Array (Alt .impure) → Bool
  | ⟨l⟩ => altlF sv l

def altlF (sv : Name) : List (Alt .impure) → Bool
  | [] => true
  | a :: l => altF sv a && altlF sv l

def altF (sv : Name) : Alt .impure → Bool
  | .alt _ _ c _ => fapOK sv c
  | .ctorAlt _ c _ => fapOK sv c
  | .default c => fapOK sv c
end

variable {sv : Name}

/-! ## Contexts and states -/

theorem fapOK_let (d : LetDecl .impure) (k : Code .impure) :
    fapOK sv (.let d k) = (letF sv d.value && fapOK sv k) := by
  rw [fapOK]

theorem fapOK_jp (x : FVarId) (n : Name) (ps : Array (Param .impure)) (t : Lean.Expr)
    (v k : Code .impure) :
    fapOK sv (.jp (.mk x n ps t v) k) = (fapOK sv v && fapOK sv k) := by
  rw [fapOK]

theorem fapOK_cases (tn : Name) (rt : Lean.Expr) (d : FVarId) (alts : List (Alt .impure)) :
    fapOK sv (.cases (.mk tn rt d alts.toArray)) =
      (tnB tn && tagsBelow alts.toArray 250 && altlF sv alts) := by
  rw [fapOK, altsF]

/-- A context that preserves `fapOK sv`. -/
def CtxF (sv : Name) (c : Ctx) : Prop := ∀ k, fapOK sv k = true → fapOK sv (c k) = true

theorem CtxF.id : CtxF sv id := fun _ h => h

theorem CtxF.comp {c c' : Ctx} (h : CtxF sv c) (h' : CtxF sv c') : CtxF sv (c ∘ c') :=
  fun k hk => h _ (h' k hk)

theorem CtxF.letV {x : FVarId} {v : LetValue .impure} (h : letF sv v = true) : CtxF sv (letV x v) :=
  fun k hk => by rw [PassB.letV, fapOK_let, h, hk]; rfl

/-- A declaration `mkDecl f ps b` whose body passes `fapOK f`. -/
def DeclH (d : Decl .impure) : Prop := ∃ f ps b, d = mkDecl f ps b ∧ fapOK f b = true

theorem DeclH.mkDecl {f : Name} {ps : List FVarId} {b : Code .impure} (h : fapOK f b = true) :
    DeclH (mkDecl f ps b) := ⟨f, ps, b, rfl, h⟩

/-- The declarations of the state are `DeclH`. -/
def StH (st : St) : Prop := ∀ d ∈ st.decls.toList, DeclH d

/-! ## The invariant of an action -/

/-- A successful run of `x` keeps `StH` and returns a result satisfying `Q`. -/
structure InvH {α : Type} (lenv : GlobalDeclarations) (Q : α → Prop) (x : M α) : Prop where
  run : ∀ st a st', runM x lenv st = .ok (a, st') → StH st → StH st' ∧ Q a

variable {lenv : GlobalDeclarations}

theorem InvH.bind {α β : Type} {Q : α → Prop} {R : β → Prop} {x : M α} {f : α → M β}
    (hx : InvH lenv Q x) (hf : ∀ a, Q a → InvH lenv R (f a)) : InvH lenv R (x >>= f) := by
  refine ⟨fun st b st'' h hs => ?_⟩
  obtain ⟨a, st', h1, h2⟩ := runM_bind_ok.mp h
  obtain ⟨hs', ha⟩ := hx.run _ _ _ h1 hs
  exact (hf a ha).run _ _ _ h2 hs'

theorem InvH.pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : InvH lenv Q (Pure.pure a : M α) := by
  refine ⟨fun st b st' hr hs => ?_⟩
  obtain ⟨rfl, rfl⟩ := runM_pure_ok.mp hr
  exact ⟨hs, h⟩

theorem InvH.mono {α : Type} {Q Q' : α → Prop} {x : M α} (hx : InvH lenv Q x)
    (h : ∀ a, Q a → Q' a) : InvH lenv Q' x :=
  ⟨fun st a st' hr hs => let r := hx.run st a st' hr hs; ⟨r.1, h a r.2⟩⟩

theorem InvH.throw {α : Type} {Q : α → Prop} (e : PassBError) :
    InvH lenv Q (MonadExcept.throw e : M α) := ⟨fun _ _ _ h => by cases h⟩

theorem InvH.throw' {α : Type} {Q : α → Prop} (e : PassBError) :
    InvH lenv Q (MonadExceptOf.throw e : M α) := ⟨fun _ _ _ h => by cases h⟩

theorem InvH.read : InvH lenv (fun a => a = lenv) (MonadReader.read : M GlobalDeclarations) :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨hs, rfl⟩⟩

theorem InvH.freshVar : InvH lenv (fun _ => True) PassB.freshVar :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨hs, trivial⟩⟩

theorem InvH.freshFun (hint : Name) :
    InvH lenv (fun f => ∃ k, f = .num hint k) (PassB.freshFun hint) :=
  ⟨fun st _ _ h hs => by cases h; exact ⟨hs, _, rfl⟩⟩

theorem InvH.recordOrigin (f : Name) (o : Origin) :
    InvH lenv (fun _ => True) (PassB.recordOrigin f o) :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨hs, trivial⟩⟩

theorem InvH.emitDecl {d : Decl .impure} (hd : DeclH d) :
    InvH lenv (fun _ => True) (PassB.emitDecl d) := by
  refine ⟨fun st _ st' h hs => ?_⟩
  cases h
  refine ⟨fun d' hd' => ?_, trivial⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd'
  rcases hd' with h' | rfl
  · exact hs d' h'
  · exact hd

theorem InvH.bindV {v : LetValue .impure} (h : letF sv v = true) :
    InvH lenv (fun p => CtxF sv p.1) (PassB.bindV v) :=
  InvH.bind InvH.freshVar fun _ _ => InvH.pure (CtxF.letV h)

theorem InvH.mapM {α β : Type} {f : α → M β} (hf : ∀ a, InvH lenv (fun _ => True) (f a)) :
    ∀ l : List α, InvH lenv (fun _ => True) (l.mapM f)
  | [] => by simpa using (InvH.pure trivial : InvH lenv (fun _ : List β => True) (Pure.pure []))
  | a :: l => by
    simp only [List.mapM_cons]
    exact InvH.bind (hf a) fun _ _ => InvH.bind (InvH.mapM hf l) fun _ _ => InvH.pure trivial

theorem InvH.forIn_mem {α β : Type} {I : β → Prop} {f : α → β → M (ForInStep β)} :
    ∀ (l : List α), (∀ a ∈ l, ∀ b, I b → InvH lenv (fun r => I r.value) (f a b)) →
      ∀ (b : β), I b → InvH lenv I (ForIn.forIn l b f)
  | [], _, b, hb => by simpa using (InvH.pure hb : InvH lenv I (Pure.pure b))
  | a :: l, hf, b, hb => by
    simp only [List.forIn_cons]
    refine InvH.bind (hf a (by simp) b hb) fun r hr => ?_
    cases r with
    | done b' => exact InvH.pure hr
    | yield b' => exact InvH.forIn_mem l (fun a' ha' => hf a' (by simp [ha'])) b' hr

theorem InvH.forIn {α β : Type} {I : β → Prop} {f : α → β → M (ForInStep β)}
    (hf : ∀ a b, I b → InvH lenv (fun r => I r.value) (f a b)) :
    ∀ (l : List α) (b : β), I b → InvH lenv I (ForIn.forIn l b f)
  | [], b, hb => by simpa using (InvH.pure hb : InvH lenv I (Pure.pure b))
  | a :: l, b, hb => by
    simp only [List.forIn_cons]
    refine InvH.bind (hf a b hb) fun r hr => ?_
    cases r with
    | done b' => exact InvH.pure hr
    | yield b' => exact InvH.forIn hf l b' hr

/-! ## The helpers of `compileTerm` -/

theorem InvH.pure_ctx {β : Type} {c : Ctx} {x : β} (h : CtxF sv c) :
    InvH lenv (fun p : Ctx × β => CtxF sv p.1) (Pure.pure (c, x) : M (Ctx × β)) := InvH.pure h

theorem InvH.materialize (a : Atom) : InvH lenv (fun p => CtxF sv p.1) (PassB.materialize a) := by
  unfold PassB.materialize
  split
  · exact InvH.pure CtxF.id
  · split
    · exact InvH.bindV rfl
    · exact InvH.bind InvH.read fun l _ => InvH.bindV (by simp [letF])

theorem InvH.mat {p : Ctx × Atom} (h : CtxF sv p.1) : InvH lenv (fun q => CtxF sv q.1) (PassB.mat p) := by
  obtain ⟨c, a⟩ := p
  unfold PassB.mat
  exact InvH.bind (InvH.materialize a) fun q hq => InvH.pure_ctx (CtxF.comp h hq)

theorem InvH.boxV : InvH lenv (fun p => CtxF sv p.1) PassB.boxV :=
  InvH.bindV (by simp [letF])

theorem InvH.boxes : ∀ n, InvH lenv (fun p => CtxF sv p.1) (PassB.boxes n)
  | 0 => InvH.pure CtxF.id
  | n + 1 => by
    unfold PassB.boxes
    exact InvH.bind InvH.boxV fun _ h1 => InvH.bind (InvH.boxes n) fun _ h2 =>
      InvH.pure_ctx (CtxF.comp h1 h2)

theorem InvH.lookupAll (Γ : List FVarId) (is : List Nat) :
    InvH lenv (fun _ => True) (PassB.lookupAll Γ is) := by
  unfold PassB.lookupAll
  refine InvH.mapM (fun i => ?_) is
  split
  · exact InvH.pure trivial
  · exact InvH.throw' _

theorem InvH.boolConv (s : FVarId) : InvH lenv (fun p => CtxF sv p.1) (N.boolConv s) := by
  unfold N.boolConv
  dsimp only
  refine InvH.bind InvH.freshVar fun j _ => InvH.bind InvH.freshVar fun r _ =>
    InvH.bind InvH.freshVar fun y0 _ => InvH.bind InvH.freshVar fun y1 _ => InvH.pure_ctx fun k hk => ?_
  rw [fapOK_jp, hk]
  rfl

theorem fapOK_letU8 {x : FVarId} {v : LetValue .impure} (h : letF sv v = true) : CtxF sv (letU8 x v) :=
  fun k hk => by rw [letU8, fapOK_let, h, hk]; rfl

theorem InvH.natCall {op : NatOp} (xs : List FVarId) (_h : (op.name != sv) = true) :
    InvH lenv (fun p => CtxF sv p.1) (N.natCall op xs) := by
  have hl : letF sv (.fap op.name (args xs) : LetValue .impure) = true := rfl
  unfold N.natCall
  split
  · exact InvH.bind InvH.freshVar fun s _ => InvH.bind (InvH.boolConv s) fun p hp =>
      InvH.pure_ctx (CtxF.comp (fapOK_letU8 (x := s) hl) hp)
  · split
    · exact InvH.bind InvH.freshVar fun s _ => InvH.bind (InvH.boolConv s) fun p hp =>
        InvH.bind InvH.boxV fun q hq => InvH.bind (InvH.bindV (sv := sv) rfl) fun u hu =>
          InvH.pure_ctx (CtxF.comp (fapOK_letU8 (x := s) hl) (CtxF.comp hp (CtxF.comp hq hu)))
    · exact InvH.bindV hl

/-- The invariant of the compilation of a term: the returned context preserves `fapOK sv`. -/
abbrev QF (sv : Name) : Ctx × Atom → Prop := fun p => CtxF sv p.1

theorem InvH.pure_ctxA {c : Ctx} {a : Atom} (h : CtxF sv c) :
    InvH lenv (QF sv) (Pure.pure (c, a) : M (Ctx × Atom)) := InvH.pure h

theorem InvH.appGenK {cf ca : M (Ctx × Atom)} (hf : InvH lenv (QF sv) cf) (ha : InvH lenv (QF sv) ca) :
    InvH lenv (QF sv) (N.appGenK cf ca) := by
  unfold N.appGenK
  refine InvH.bind hf fun p hp => ?_
  obtain ⟨c1, a1⟩ := p
  refine InvH.bind ha fun q hq => InvH.bind (InvH.mat hq) fun r hr => ?_
  obtain ⟨c2, x⟩ := r
  dsimp only
  split
  · split
    · exact InvH.bind (InvH.bindV (sv := sv) rfl) fun u hu => InvH.pure_ctxA (CtxF.comp hp (CtxF.comp hr hu))
    · split
      · exact InvH.pure_ctxA (CtxF.comp hp hr)
      · exact InvH.throw' _
  · exact InvH.bind (InvH.bindV (sv := sv) rfl) fun u hu => InvH.pure_ctxA (CtxF.comp hp (CtxF.comp hr hu))

/-- One more argument of a spine. -/
theorem InvH.argSnoc {cs : M (Ctx × List FVarId)} {ca : M (Ctx × Atom)}
    (hs : InvH lenv (fun p => CtxF sv p.1) cs) (ha : InvH lenv (QF sv) ca) :
    InvH lenv (fun p => CtxF sv p.1) (N.argSnoc cs ca) := by
  unfold N.argSnoc
  refine InvH.bind hs fun q0 hq0 => InvH.bind ha fun q hq => InvH.bind (InvH.mat hq) fun r hr => ?_
  obtain ⟨c0, xs⟩ := q0
  obtain ⟨c2, x⟩ := r
  exact InvH.pure (show CtxF sv (c0 ∘ c2) from CtxF.comp hq0 hr)

theorem InvH.appNat {f : LBTerm} {cs : M (Ctx × List FVarId)} {ca cf : M (Ctx × Atom)}
    (hk : ∀ op, natHead lenv f = some op → (op.name != sv) = true)
    (hs : InvH lenv (fun p => CtxF sv p.1) cs) (ha : InvH lenv (QF sv) ca)
    (hf : InvH lenv (QF sv) cf) : InvH lenv (QF sv) (N.appNat f cs ca cf) := by
  unfold N.appNat
  refine InvH.bind InvH.read fun l hl => ?_
  subst hl
  split
  · rename_i op hop
    refine InvH.bind (InvH.argSnoc hs ha) fun r hr => ?_
    obtain ⟨c2, xs⟩ := r
    exact InvH.bind (InvH.natCall _ (hk op hop)) fun u hu => InvH.pure_ctxA (CtxF.comp hr hu)
  · exact InvH.appGenK hf ha

theorem InvH.fixVals (fs : List Name) (qs : List FVarId) :
    InvH lenv (fun p => CtxF sv p.1) (PassB.fixVals fs qs) := by
  unfold PassB.fixVals
  dsimp only
  refine InvH.bind (InvH.forIn (I := fun b : Ctx × List FVarId => CtxF sv b.1)
    (fun i b hb => ?_) _ _ CtxF.id) fun b hb => InvH.pure hb
  refine InvH.bind (InvH.bindV (sv := sv) rfl) fun p hp => ?_
  exact InvH.pure (show CtxF sv (b.1 ∘ p.1) from CtxF.comp hb hp)

theorem InvH.mapM_all {α β : Type} {P : β → Prop} {f : α → M β} (hf : ∀ a, InvH lenv P (f a)) :
    ∀ l : List α, InvH lenv (fun bs => ∀ b ∈ bs, P b) (l.mapM f)
  | [] => by simpa using (InvH.pure (by simp) : InvH lenv (fun bs : List β => ∀ b ∈ bs, P b) (Pure.pure []))
  | a :: l => by
    simp only [List.mapM_cons]
    exact InvH.bind (hf a) fun b hb => InvH.bind (InvH.mapM_all hf l) fun bs hbs =>
      InvH.pure (by simp only [List.mem_cons]; rintro c (rfl | hc); exacts [hb, hbs c hc])

theorem InvH.fixPrelude (n : Nat) (fvs : List Nat) (fs : List Name) :
    InvH lenv (fun p => CtxF sv p.2.2.1) (PassB.fixPrelude n fvs fs) := by
  unfold PassB.fixPrelude
  refine InvH.bind (InvH.mapM (fun _ => InvH.freshVar) fvs) fun qs _ => ?_
  refine InvH.bind InvH.freshVar fun x _ => ?_
  refine InvH.bind (InvH.fixVals (sv := sv) fs qs) fun p hp => ?_
  obtain ⟨cv, ys⟩ := p
  exact InvH.pure hp


/-! ## The compilation of terms -/

theorem CtxF.unreach : CtxF sv (fun _ => Code.unreach tobjTy) := fun _ _ => rfl

theorem CtxF.projs (pars : Nat) (x : FVarId) :
    ∀ l : List (Nat × FVarId),
      CtxF sv (l.foldr (fun (iy : Nat × FVarId) acc =>
        PassB.letV iy.2 (LetValue.oproj (pars + iy.1) x) ∘ acc) _root_.id)
  | [] => CtxF.id
  | (_, _) :: l => fun k hk => CtxF.letV rfl _ (CtxF.projs pars x l k hk)

theorem InvH.ctorArity (ind : InductiveId) (c : Nat) :
    InvH lenv (fun _ => True) (PassB.ctorArity ind c) := by
  unfold PassB.ctorArity
  refine InvH.bind InvH.read fun l _ => ?_
  split
  · exact InvH.pure trivial
  · exact InvH.throw' _

/-- The constructor tags of the alternatives are below `n`. -/
def TagsLt (n : Nat) (as : List (Alt .impure)) : Prop := ∀ a ∈ as, ∀ k, ctorTag? a = some k → k < n

theorem tagsBelow_of {n : Nat} {as : List (Alt .impure)} (h : TagsLt n as) (hn : n ≤ 250) :
    tagsBelow as.toArray 250 = true := by
  unfold tagsBelow
  rw [List.all_eq_true]
  intro a ha
  split
  · rename_i k hk
    exact decide_eq_true (by have := h a ha k hk; omega)
  · rfl

theorem CtxF.casesJp {j r x : FVarId} {alts : List (Alt .impure)} (h : altlF sv alts = true)
    (ht : tagsBelow alts.toArray 250 = true) :
    CtxF sv (fun k => .jp (.mk j `jp #[mkParam r] tobjTy k) (.cases ⟨`passB, tobjTy, x, alts.toArray⟩)) :=
  fun k hk => by rw [fapOK_jp, hk, fapOK_cases, ht, h]; rfl

set_option maxHeartbeats 4000000 in
mutual
theorem compileTerm_cs (Γ : List FVarId) :
    ∀ t (sv : Name), NoOp sv → TopOK lenv sv t → casesOK t = true → InvH lenv (QF sv) (compileTerm Γ t)
  | .box, sv, _, _, _ => by
    simp only [compileTerm]
    exact InvH.bind InvH.boxV fun p hp => by obtain ⟨c, x⟩ := p; exact InvH.pure_ctxA hp
  | .bvar i, sv, _, _, _ => by
    simp only [compileTerm]
    split
    · exact InvH.pure_ctxA CtxF.id
    · exact InvH.throw' _
  | .fvar _, sv, _, _, _ => by simp only [compileTerm]; exact InvH.throw' _
  | .prim ⟨.primInt, _⟩, sv, _, _, _ => by
    simp only [compileTerm]
    exact InvH.bind (InvH.bindV (sv := sv) rfl) fun p hp => by obtain ⟨c, x⟩ := p; exact InvH.pure_ctxA hp
  | .lambda na b, sv, hn, hc, hcs => by
    simp only [compileTerm]
    split
    · exact InvH.bind (InvH.bindV (sv := sv) rfl) fun p hp => by obtain ⟨c, x⟩ := p; exact InvH.pure_ctxA hp
    · refine InvH.bind (InvH.lookupAll _ _) fun us _ => ?_
      refine InvH.bind (InvH.freshFun _) fun f hf => ?_
      obtain ⟨k, rfl⟩ := hf
      refine InvH.bind (InvH.recordOrigin _ _) fun _ _ => ?_
      refine InvH.bind (InvH.mapM (fun _ => InvH.freshVar) _) fun ps _ => ?_
      refine InvH.bind InvH.freshVar fun x _ => ?_
      refine InvH.bind (compileTerm_cs _ b (.num `passB.lam k) (noOp_of_not_twoStr rfl)
        (fun kn _ => constName_ne_num lenv kn _ k) (by simpa [casesOK] using hcs)) fun q hq => InvH.bind (InvH.mat hq) fun r hr => ?_
      obtain ⟨cb, rv⟩ := r
      refine InvH.bind (InvH.emitDecl (DeclH.mkDecl (hr _ rfl))) fun _ _ => ?_
      refine InvH.bind (InvH.bindV (sv := sv) rfl) fun p hp => ?_
      obtain ⟨c, y⟩ := p
      exact InvH.pure_ctxA hp
  | .letIn _ b0 b1, sv, hn, hc, hcs => by
    have ih0 := compileTerm_cs Γ b0 sv hn (fun kn hk => hc kn (by simp [topC, hk])) (by simp_all [casesOK])
    have ih1 : ∀ x, InvH lenv (QF sv) (compileTerm (x :: Γ) b1) := fun x =>
      compileTerm_cs _ b1 sv hn (fun kn hk => hc kn (by simp [topC, hk])) (by simp_all [casesOK])
    simp only [compileTerm]
    refine InvH.bind ih0 fun q hq => InvH.bind (InvH.mat hq) fun r hr => ?_
    obtain ⟨c0, x⟩ := r
    refine InvH.bind (ih1 x) fun p hp => ?_
    obtain ⟨c1, a⟩ := p
    exact InvH.pure_ctxA (CtxF.comp hr hp)
  | .app f a, sv, hn, hc, hcs => by
    have ihf := compileTerm_cs Γ f sv hn (fun kn hk => hc kn (by simp [topC, hk])) (by simp_all [casesOK])
    have iha := compileTerm_cs Γ a sv hn (fun kn hk => hc kn (by simp [topC, hk])) (by simp_all [casesOK])
    rw [compileTerm_app]
    exact InvH.appNat (fun op h => let ⟨_, _, h'⟩ := natHead_direct h; noOp_direct hn h')
      (compileArgs_cs Γ f sv hn (fun kn hk => hc kn (by simp [topC, hk])) (by simp_all [casesOK]))
      iha ihf
  | .const kn, sv, hn, hc, hcs => by
    simp only [compileTerm]
    refine InvH.bind InvH.read fun l hl => ?_
    subst hl
    split
    · refine InvH.bind InvH.read fun l hl => ?_
      subst hl
      refine InvH.bind (InvH.bindV (sv := sv) rfl) fun p hp => ?_
      obtain ⟨c, y⟩ := p
      exact InvH.pure_ctxA hp
    · split
      · exact InvH.bind (InvH.bindV (sv := sv) rfl) fun p hp => by obtain ⟨c, y⟩ := p; exact InvH.pure_ctxA hp
      · exact InvH.throw' _
    · exact InvH.throw' _
  | .construct _ _ List.nil, sv, _, _, _ => by
    simp only [compileTerm]
    exact InvH.bind (InvH.ctorArity _ _) fun _ _ => InvH.pure_ctxA CtxF.id
  | .construct _ _ (_ :: _), sv, _, _, _ => by simp only [compileTerm]; exact InvH.throw' _
  | .proj _ d, sv, hn, hc, hcs => by
    have ihd := compileTerm_cs Γ d sv hn (fun kn hk => hc kn (by simp [topC, hk])) (by simp_all [casesOK])
    simp only [compileTerm]
    refine InvH.bind ihd fun q hq => InvH.bind (InvH.mat hq) fun r hr => ?_
    obtain ⟨cd, x⟩ := r
    refine InvH.bind InvH.read fun l hl => ?_
    subst hl
    split
    · exact InvH.bind InvH.boxV fun p hp => by
        obtain ⟨c, y⟩ := p; exact InvH.pure_ctxA (CtxF.comp hr hp)
    · exact InvH.bind (InvH.bindV (sv := sv) rfl) fun p hp => by
        obtain ⟨c, y⟩ := p; exact InvH.pure_ctxA (CtxF.comp hr hp)
    · exact InvH.throw' _
  | .case (ind, pars) d List.nil, sv, hn, hc, hcs => by
    have ihd := compileTerm_cs Γ d sv hn (fun kn hk => hc kn (by simp [topC, hk])) (by simp_all [casesOK])
    have iha : ∀ x j, InvH lenv (fun as => altlF sv as = true ∧ TagsLt (0 + List.length List.nil) as)
        (compileAlts Γ ind pars x j 0 List.nil) :=
      fun x j => compileAlts_cs Γ ind pars x j 0 _ sv hn (fun kn hk => hc kn (by simp [topC, hk])) rfl
    simp only [compileTerm]
    refine InvH.bind ihd fun q hq => InvH.bind (InvH.mat hq) fun r hr => ?_
    obtain ⟨cd, x⟩ := r
    refine InvH.bind InvH.read fun l hl => ?_
    subst hl
    split
    · split
      · exact InvH.throw' _
      · exact InvH.pure_ctxA (CtxF.comp hr CtxF.unreach)
    · split
      · exact InvH.throw' _
      · exact InvH.bind InvH.freshVar fun j _ => InvH.bind InvH.freshVar fun r' _ =>
          InvH.bind (iha x j) fun alts ha => InvH.pure_ctxA (CtxF.comp hr (CtxF.casesJp ha.1
            (tagsBelow_of ha.2 (by simp only [casesOK, Bool.and_eq_true, decide_eq_true_eq] at hcs
                                   simp only [List.length_nil] at hcs ⊢
                                   omega))))
    · exact InvH.throw' _
  | .case (ind, pars) d (List.cons (ns0, f) List.nil), sv, hn, hc, hcs => by
    have ihd := compileTerm_cs Γ d sv hn (fun kn hk => hc kn (by simp [topC, hk])) (by simp_all [casesOK])
    have iha : ∀ x j, InvH lenv (fun as => altlF sv as = true ∧ TagsLt (0 + List.length (List.cons (ns0, f) List.nil)) as)
        (compileAlts Γ ind pars x j 0 (List.cons (ns0, f) List.nil)) :=
      fun x j => compileAlts_cs Γ ind pars x j 0 _ sv hn (fun kn hk => hc kn (by simp [topC, hk])) (by simp_all [casesOK, casesOKB])
    have ihf : ∀ Γ', InvH lenv (QF sv) (compileTerm Γ' f) := fun Γ' =>
      compileTerm_cs Γ' f sv hn (fun kn hk => hc kn (by simp [topC, topCB, hk])) (by simp_all [casesOK, casesOKB])
    simp only [compileTerm]
    refine InvH.bind ihd fun q hq => InvH.bind (InvH.mat hq) fun r hr => ?_
    obtain ⟨cd, x⟩ := r
    refine InvH.bind InvH.read fun l hl => ?_
    subst hl
    split
    · split
      · exact InvH.throw' _
      · exact InvH.bind (InvH.boxes _) fun p hp => by
          obtain ⟨cb, ys⟩ := p
          exact InvH.bind (ihf _) fun q hq => by
            obtain ⟨cf, a⟩ := q; exact InvH.pure_ctxA (CtxF.comp hr (CtxF.comp hp hq))
    · split
      · exact InvH.throw' _
      · exact InvH.bind InvH.freshVar fun j _ => InvH.bind InvH.freshVar fun r' _ =>
          InvH.bind (iha x j) fun alts ha => InvH.pure_ctxA (CtxF.comp hr (CtxF.casesJp ha.1
            (tagsBelow_of ha.2 (by simp only [casesOK, Bool.and_eq_true, decide_eq_true_eq] at hcs
                                   simp only [List.length_cons, List.length_nil] at hcs ⊢
                                   omega))))
    · exact InvH.throw' _
  | .case (ind, pars) d (b1 :: b2 :: brs), sv, hn, hc, hcs => by
    have ihd := compileTerm_cs Γ d sv hn (fun kn hk => hc kn (by simp [topC, hk])) (by simp_all [casesOK])
    have iha : ∀ x j, InvH lenv (fun as => altlF sv as = true ∧ TagsLt (0 + List.length (b1 :: b2 :: brs)) as)
        (compileAlts Γ ind pars x j 0 (b1 :: b2 :: brs)) :=
      fun x j => compileAlts_cs Γ ind pars x j 0 _ sv hn (fun kn hk => hc kn (by simp [topC, hk])) (by simp_all [casesOK])
    simp only [compileTerm]
    refine InvH.bind ihd fun q hq => InvH.bind (InvH.mat hq) fun r hr => ?_
    obtain ⟨cd, x⟩ := r
    refine InvH.bind InvH.read fun l hl => ?_
    subst hl
    split
    · split
      · exact InvH.throw' _
      · exact InvH.pure_ctxA (CtxF.comp hr CtxF.unreach)
    · split
      · exact InvH.throw' _
      · exact InvH.bind InvH.freshVar fun j _ => InvH.bind InvH.freshVar fun r' _ =>
          InvH.bind (iha x j) fun alts ha => InvH.pure_ctxA (CtxF.comp hr (CtxF.casesJp ha.1
            (tagsBelow_of ha.2 (by simp only [casesOK, Bool.and_eq_true, decide_eq_true_eq] at hcs
                                   simp only [List.length_cons] at hcs ⊢
                                   omega))))
    · exact InvH.throw' _
  | .fix defs idx, sv, hn, hc, hcs => by
    simp only [compileTerm]
    refine InvH.bind (InvH.lookupAll _ _) fun us _ => ?_
    refine InvH.bind (InvH.mapM_all (P := fun f => ∃ k, f = .num `passB.fix k)
      (fun _ => InvH.freshFun _) _) fun fs hfs => ?_
    refine InvH.bind (InvH.forIn (I := fun _ => True)
      (fun _ _ _ => InvH.bind (InvH.recordOrigin _ _) fun _ _ => InvH.pure trivial) _ _ trivial)
      fun _ _ => ?_
    refine InvH.bind (compileFix_cs _ _ fs 0 defs hfs (by simp_all [casesOK])) fun _ _ => ?_
    split
    · refine InvH.bind (InvH.bindV (sv := sv) rfl) fun p hp => ?_
      obtain ⟨c, y⟩ := p
      exact InvH.pure_ctxA hp
    · exact InvH.throw' _
termination_by t => sizeOf t

theorem compileArgs_cs (Γ : List FVarId) :
    ∀ t (sv : Name), NoOp sv → TopOK lenv sv t → casesOK t = true →
      InvH lenv (fun p => CtxF sv p.1) (compileArgs Γ t)
  | .app f a, sv, hn, hc, hcs => by
    rw [compileArgs_app]
    exact InvH.argSnoc
      (compileArgs_cs Γ f sv hn (fun kn hk => hc kn (by simp [topC, hk])) (by simp_all [casesOK]))
      (compileTerm_cs Γ a sv hn (fun kn hk => hc kn (by simp [topC, hk])) (by simp_all [casesOK]))
  | .box, _, _, _, _ | .bvar _, _, _, _, _ | .fvar _, _, _, _, _ | .prim _, _, _, _, _
  | .lambda _ _, _, _, _, _ | .letIn _ _ _, _, _, _, _ | .const _, _, _, _, _
  | .construct _ _ _, _, _, _, _ | .case _ _ _, _, _, _, _ | .proj _ _, _, _, _, _
  | .fix _ _, _, _, _, _ => by
    rw [compileArgs_nil Γ (by simp)]; exact InvH.pure CtxF.id
termination_by t => sizeOf t

theorem compileAlts_cs (Γ : List FVarId) (ind : InductiveId) (pars : Nat) (x j : FVarId) (c : Nat) :
    ∀ brs (sv : Name), NoOp sv → (∀ kn ∈ topCB brs, constName lenv kn ≠ sv) → casesOKB brs = true →
      InvH lenv (fun as => altlF sv as = true ∧ TagsLt (c + brs.length) as)
        (compileAlts Γ ind pars x j c brs)
  | [], sv, _, _, _ => by
    simp only [compileAlts]
    exact InvH.pure ⟨rfl, fun a ha => by cases ha⟩
  | (ns, t) :: brs, sv, hn, hc, hcs => by
    have iht : ∀ Γ', InvH lenv (QF sv) (compileTerm Γ' t) := fun Γ' =>
      compileTerm_cs Γ' t sv hn (fun kn hk => hc kn (by simp [topCB, hk])) (by simp_all [casesOKB])
    have ihr := compileAlts_cs Γ ind pars x j (c + 1) brs sv hn
      (fun kn hk => hc kn (by simp [topCB, hk])) (by simp_all [casesOKB])
    simp only [compileAlts]
    refine InvH.bind (InvH.mapM (fun _ => InvH.freshVar) _) fun ys _ => ?_
    refine InvH.bind (iht _) fun q hq => InvH.bind (InvH.mat hq) fun r hr => ?_
    obtain ⟨ct, rv⟩ := r
    refine InvH.bind ihr fun rest hrest => InvH.pure ⟨?_, ?_⟩
    · simp only [altlF, altF, hrest.1, Bool.and_true]
      exact CtxF.projs pars x _ _ (hr _ rfl)
    · intro a ha k hk
      rcases List.mem_cons.mp ha with rfl | ha
      · simp only [ctorTag?, ctorInfo, Option.some.injEq] at hk
        simp only [List.length_cons]
        omega
      · have := hrest.2 a ha k hk
        simp only [List.length_cons]
        omega
termination_by brs => sizeOf brs

theorem compileFix_cs (n : Nat) (fvs : List Nat) (fs : List Name) (i : Nat) :
    ∀ defs, (∀ f ∈ fs, ∃ k, f = .num `passB.fix k) → casesOKD defs = true →
      InvH lenv (fun _ => True) (compileFix n fvs fs i defs)
  | [], _, _ => by simp only [compileFix]; exact InvH.pure trivial
  | ⟨na, b, ra⟩ :: ds, hfs, hcs => by
    have ihr := compileFix_cs n fvs fs (i + 1) ds hfs (by simp_all [casesOKD])
    have hsh : (∃ k, fs.getD i .anonymous = .num `passB.fix k) ∨ fs.getD i .anonymous = .anonymous :=
      getD_prop (P := fun g => (∃ k, g = .num `passB.fix k) ∨ g = .anonymous) (.inr rfl)
        (fun f hf => .inl (hfs f hf)) i
    have hn : NoOp (fs.getD i .anonymous) := by
      rcases hsh with ⟨k, e⟩ | e <;> rw [e] <;> exact noOp_of_not_twoStr rfl
    have hc : ∀ kn, constName lenv kn ≠ fs.getD i .anonymous := by
      intro kn
      rcases hsh with ⟨k, e⟩ | e <;> rw [e]
      · exact constName_ne_num lenv kn _ k
      · exact constName_ne_anon lenv kn
    cases b
    case lambda nb bb =>
      simp only [compileFix]
      refine InvH.bind (InvH.fixPrelude (sv := fs.getD i .anonymous) n fvs fs) fun p hp => ?_
      obtain ⟨qs, x, cv, Γ'⟩ := p
      refine InvH.bind (compileTerm_cs _ bb _ hn (fun kn _ => hc kn) (by simp_all [casesOKD, casesOK])) fun q hq =>
        InvH.bind (InvH.mat hq) fun r hr => ?_
      obtain ⟨cb, rv⟩ := r
      exact InvH.bind (InvH.emitDecl (DeclH.mkDecl (hp _ (hr _ rfl)))) fun _ _ => ihr
    all_goals
      simp only [compileFix]
      refine InvH.bind (InvH.fixPrelude (sv := fs.getD i .anonymous) n fvs fs) fun p hp => ?_
      obtain ⟨qs, x, cv, Γ'⟩ := p
      refine InvH.bind (compileTerm_cs _ _ _ hn (fun kn _ => hc kn) (by first | rfl | simp_all [casesOKD])) fun q hq =>
        InvH.bind (InvH.mat hq) fun r hr => ?_
      obtain ⟨cb, v⟩ := r
      refine InvH.bind (InvH.bindV (sv := fs.getD i .anonymous) rfl) fun u hu => ?_
      obtain ⟨ca, rv⟩ := u
      exact InvH.bind (InvH.emitDecl (DeclH.mkDecl (hp _ (hr _ (hu _ rfl))))) fun _ _ => ihr
termination_by defs => sizeOf defs
end

/-! ## The program -/

theorem compileProgramM_cs {t : LBTerm} (hself : selfB lenv t = true) (hfmt : fmtB lenv t = true) :
    InvH lenv (fun _ => True) (compileProgramM t) := by
  simp only [fmtB, Bool.and_eq_true] at hfmt
  unfold compileProgramM
  refine InvH.bind InvH.read fun l hl => ?_
  subst l
  refine InvH.bind (InvH.forIn_mem (I := fun _ => True) _ (fun kn hk _ _ => ?_) _ trivial)
    fun _ _ => ?_
  · split
    · rename_i b hb
      have hidx := lookupConst_idx hb
      have hs := List.all_eq_true.mp hself kn hk
      rw [hb] at hs
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_mem, decide_eq_false_iff_not]
        at hs
      have hc : TopOK lenv (constName lenv kn) b := fun kn' hk' e => hs (constName_inj hidx e ▸ hk')
      have hcs := List.all_eq_true.mp hfmt.2 kn hk
      simp only [hb] at hcs
      refine InvH.bind (compileTerm_cs List.nil b _ (noOp_of_not_twoStr (sv := constName lenv kn) rfl) hc
        hcs) fun q hq => ?_
      refine InvH.bind (InvH.mat hq) fun r hr => ?_
      obtain ⟨c, x⟩ := r
      exact InvH.bind (InvH.emitDecl (DeclH.mkDecl (hr _ rfl))) fun _ _ => InvH.pure trivial
    · split
      · exact InvH.bind (InvH.throw' (Q := fun _ => True) _) fun _ _ => InvH.pure trivial
      · exact InvH.pure trivial
    · exact InvH.throw' _
  · have hnm : NoOp mainName := by
      intro op hop e
      have h1 := List.all_eq_true.mp (show natOps.all (fun op => op.name != mainName) = true by decide)
        op hop
      simp [e] at h1
    refine InvH.bind (compileTerm_cs List.nil t mainName hnm (fun kn _ => by simp [constName, mainName])
      hfmt.1.2)
      fun q hq => ?_
    refine InvH.bind (InvH.mat hq) fun r hr => ?_
    obtain ⟨c, x⟩ := r
    refine InvH.bind (InvH.emitDecl (DeclH.mkDecl (hr _ rfl))) fun _ _ => ?_
    have hbox : InvH lenv (fun d => DeclH d) PassB.boxDecl := by
      unfold PassB.boxDecl
      exact InvH.bind InvH.freshVar fun _ _ => InvH.bind (InvH.bindV (sv := boxName) rfl) fun p hp => by
        obtain ⟨c, y⟩ := p
        exact InvH.pure (DeclH.mkDecl (hp _ rfl))
    refine InvH.bind hbox fun d hd => InvH.bind (InvH.emitDecl hd) fun _ _ => ?_
    have hw : ∀ ind c, InvH lenv (fun d => DeclH d) (PassB.wrapDecl ind c) := by
      intro ind c
      unfold PassB.wrapDecl
      refine InvH.bind (InvH.ctorArity _ _) fun _ _ => ?_
      refine InvH.bind (InvH.mapM (fun _ => InvH.freshVar) _) fun _ _ => ?_
      refine InvH.bind (InvH.bindV (sv := ctorWrapName lenv ind c) rfl) fun p hp => ?_
      obtain ⟨cc, y⟩ := p
      exact InvH.bind InvH.read fun l hl => by
        subst l
        exact InvH.pure (DeclH.mkDecl (hp _ rfl))
    refine InvH.bind (InvH.forIn (I := fun _ => True) (fun p _ _ => ?_) _ _ trivial) fun _ _ =>
      InvH.pure trivial
    obtain ⟨kn, d⟩ := p
    dsimp only
    split
    · refine InvH.bind (InvH.forIn (I := fun _ => True) (fun q _ _ => ?_) _ _ trivial) fun _ _ =>
        InvH.pure trivial
      obtain ⟨oib, j⟩ := q
      dsimp only
      refine InvH.bind (InvH.forIn (I := fun _ => True) (fun c _ _ => ?_) _ _ trivial) fun _ _ =>
        InvH.pure trivial
      refine InvH.bind (InvH.ctorArity _ _) fun _ _ => ?_
      split
      · exact InvH.bind (hw _ _) fun d hd => InvH.bind (InvH.emitDecl hd) fun _ _ => InvH.pure trivial
      · exact InvH.pure trivial
    · exact InvH.pure trivial

/-! ## The translation `wrapDs` -/

theorem letF_wrapLV (sv : Name) (v : LetValue .impure) : letF sv (wrapLV v) = letF sv v := by
  cases v <;> rfl

theorem altlF_map (sv : Name) (l : List (Alt .impure))
    (h : ∀ a ∈ l, fapOK sv (wrapC a.getCode) = fapOK sv a.getCode) :
    altlF sv (l.map wrapA) = altlF sv l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, altlF]
    rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    congr 1
    have := h a List.mem_cons_self
    cases a <;> simpa [altF, wrapA, Alt.getCode] using this

theorem fapOK_wrapC (sv : Name) : ∀ (N : Nat) (c : Code .impure), sizeOf c < N →
    fapOK sv (wrapC c) = fapOK sv c
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, c, hN => by
    cases c with
    | «let» d k =>
      rw [wrapC, fapOK_let, fapOK_let, letF_wrapLV,
        fapOK_wrapC sv N k (by simp only [Code.let.sizeOf_spec] at hN; omega)]
    | jp d k =>
      obtain ⟨x, n, ps, t, v⟩ := d
      rw [wrapC, fapOK_jp, fapOK_jp,
        fapOK_wrapC sv N v (by simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hN; omega),
        fapOK_wrapC sv N k (by simp only [Code.jp.sizeOf_spec] at hN; omega)]
    | cases cs =>
      obtain ⟨tn, rt, d, ⟨l⟩⟩ := cs
      rw [wrapC, wrapAs, wrapAl_eq]
      have e1 : tagsBelow ⟨l.map wrapA⟩ 250 = tagsBelow ⟨l⟩ 250 := by
        unfold tagsBelow
        simp only [List.all_map]
        congr 1
        funext a
        cases a <;> rfl
      show (tnB tn && tagsBelow ⟨l.map wrapA⟩ 250 && altlF sv (l.map wrapA)) =
        (tnB tn && tagsBelow ⟨l⟩ 250 && altlF sv l)
      rw [e1]
      congr 1
      apply altlF_map
      intro a ha
      apply fapOK_wrapC sv N
      have ha0 : a ∈ (⟨l⟩ : Array (Alt .impure)) := by simpa using ha
      have h1 := Array.sizeOf_lt_of_mem ha0
      have h2 := PureVeir.Compiler.Alt.sizeOf_getCode_lt a
      simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hN
      omega
    | sset x i off y ty k h =>
      rw [wrapC]
      show fapOK sv (wrapC k) = fapOK sv k
      exact fapOK_wrapC sv N k (by simp only [Code.sset.sizeOf_spec] at hN; omega)
    | uset x i y k h =>
      rw [wrapC]
      show fapOK sv (wrapC k) = fapOK sv k
      exact fapOK_wrapC sv N k (by simp only [Code.uset.sizeOf_spec] at hN; omega)
    | _ => rfl

theorem fapOK_wrapper : ∀ g ∈ goodW,
    fapOK (wname g) (if boolOps.contains g then wrapBodyB g else wrapBody g) = true := by
  decide +kernel

/-- Every declaration of `wrapDs` of pass B's output is `mkDecl f ps b` whose `cases` have tags
below `250`, under `selfB` and `fmtB`. -/
theorem declH_wrapDs {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hself : selfB lenv t = true) (hfmt : fmtB lenv t = true) (hout : passBOut lenv t = .ok out) :
    ∀ d ∈ wrapDs out.decls, DeclH d := by
  obtain ⟨s, hrun, rfl⟩ := passBOut_inv hout
  have hst : StH s := ((compileProgramM_cs hself hfmt).run _ _ _ hrun (fun d hd => by simp at hd)).1
  intro d hd
  simp only [wrapDs, List.mem_append, List.mem_map] at hd
  rcases hd with ⟨d0, hd0, rfl⟩ | ⟨g, hg, rfl⟩
  · obtain ⟨f, ps, b, rfl, hb⟩ := hst d0 hd0
    refine ⟨f, ps, wrapC b, rfl, ?_⟩
    rw [fapOK_wrapC f _ b (Nat.lt_succ_self _)]
    exact hb
  · exact ⟨wname g, _, _, rfl, fapOK_wrapper g hg⟩

end LcnfProof.PassB.N.WfB.Cs
