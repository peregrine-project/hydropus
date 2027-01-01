import LcnfProof.PassBN.WfBC

/-!
# Pass B's output passes `wcheck`'s code condition under `opsB`

`wcheck ds` (`e2e/E2E/NatWrap.lean`) has two parts: every declaration's code passes `codeOK` (no
`fap`/`pap` of an operation of `natOps` outside `goodW`), and no declaration is named as an
operation of `natOps` or as a wrapper. This file proves the invariant for the first part along
pass B's compilation: `Inv lenv Q x` says that a successful run of `x` from a state whose
declarations pass `codeOK` ends in such a state, with a result satisfying `Q`. The contexts that
`compileTerm` returns preserve `codeOK` (`CtxG`). The only names a context or declaration calls
are lifted globals, `constName`s, `boxName`, constructor wrappers (all outside `natOps`) and the
operations `natOpOf kn` of reachable constants without body, which `opsB` puts in `goodW`.

Counterpart: none in CertiRocq (its λANF has no partial primitive table).
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open E2E.NatW
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N

namespace LcnfProof.PassB.N.WfB

/-! ## Names outside `natOps` -/

/-- The name has exactly two components, both strings, as the name of every operation of `natOps`. -/
def twoStr : Name → Bool
  | .str (.str .anonymous _) _ => true
  | _ => false

theorem natOps_twoStr : natOps.all (fun op => twoStr op.name) = true := by decide

theorem bad_of_not_twoStr {f : Name} (h : twoStr f = false) : bad f = false := by
  simp only [bad, Bool.and_eq_false_iff]
  left
  rw [List.any_eq_false]
  intro op hop e
  have h1 := List.all_eq_true.mp natOps_twoStr op hop
  rw [beq_iff_eq.mp e] at h1
  rw [h1] at h
  cases h

theorem bad_num {f : Name} {k : Nat} : bad (.num f k) = false := bad_of_not_twoStr rfl

theorem bad_anonymous : bad .anonymous = false := bad_of_not_twoStr rfl

theorem bad_constName (lenv : GlobalDeclarations) (kn : Kername) : bad (constName lenv kn) = false :=
  bad_of_not_twoStr rfl

theorem bad_boxName : bad boxName = false := by decide

theorem bad_ctorWrapName (lenv : GlobalDeclarations) (ind : InductiveId) (c : Nat) :
    bad (ctorWrapName lenv ind c) = false := bad_of_not_twoStr rfl

theorem bad_of_goodW {f : Name} (h : goodW.contains f = true) : bad f = false := by
  simp only [bad, h, Bool.not_true, Bool.and_false]

/-! ## Contexts and states -/

theorem codeOK_let (d : LetDecl .impure) (k : Code .impure) :
    codeOK (.let d k) = (letOK d.value && codeOK k) := by
  rw [codeOK]

theorem codeOK_jp (x : FVarId) (n : Name) (ps : Array (Param .impure)) (t : Lean.Expr)
    (v k : Code .impure) :
    codeOK (.jp (.mk x n ps t v) k) = (codeOK v && codeOK k) := by
  rw [codeOK]

theorem codeOK_cases (tn : Name) (rt : Lean.Expr) (d : FVarId) (alts : List (Alt .impure)) :
    codeOK (.cases (.mk tn rt d alts.toArray)) = altlOK alts := by
  rw [codeOK, altsOK]

/-- A context that preserves `codeOK`. -/
def CtxG (c : Ctx) : Prop := ∀ k, codeOK k = true → codeOK (c k) = true

theorem CtxG.id : CtxG id := fun _ h => h

theorem CtxG.comp {c c' : Ctx} (h : CtxG c) (h' : CtxG c') : CtxG (c ∘ c') :=
  fun k hk => h _ (h' k hk)

theorem CtxG.letV {x : FVarId} {v : LetValue .impure} (h : letOK v = true) : CtxG (letV x v) :=
  fun k hk => by rw [PassB.letV, codeOK_let, h, hk]; rfl

/-- The name `n` is not a wrapper `wname g` of an operation of `goodW`. -/
def notW (n : Name) : Bool := !(goodW.any fun g => wname g == n)

/-- The shape of the wrapper names: `passB.natw` extended by two strings. -/
def isW : Name → Bool
  | .str (.str (.str (.str .anonymous "passB") "natw") _) _ => true
  | _ => false

theorem goodW_isW : goodW.all (fun g => isW (wname g)) = true := by decide

theorem notW_of_not_isW {n : Name} (h : isW n = false) : notW n = true := by
  simp only [notW, Bool.not_eq_eq_eq_not, Bool.not_true]
  rw [List.any_eq_false]
  intro g hg e
  have h1 := List.all_eq_true.mp goodW_isW g hg
  rw [beq_iff_eq.mp e] at h1
  rw [h1] at h
  cases h

theorem notW_num {f : Name} {k : Nat} : notW (.num f k) = true := notW_of_not_isW rfl

theorem notW_anonymous : notW .anonymous = true := notW_of_not_isW rfl

/-- A declaration whose code passes `codeOK` and whose name is not a wrapper's. -/
def DeclG (d : Decl .impure) : Prop :=
  (match d.value with
  | .code b => codeOK b = true
  | .extern _ => True) ∧ notW d.name = true

theorem DeclG.mkDecl {f : Name} {ps : List FVarId} {b : Code .impure} (h : codeOK b = true)
    (hf : notW f = true) : DeclG (mkDecl f ps b) := ⟨h, hf⟩

/-- The declarations of the state pass `codeOK`. -/
def StG (st : St) : Prop := ∀ d ∈ st.decls.toList, DeclG d

/-! ## The invariant of an action -/

/-- A successful run of `x` keeps `StG` and returns a result satisfying `Q`. -/
structure Inv {α : Type} (lenv : GlobalDeclarations) (Q : α → Prop) (x : M α) : Prop where
  run : ∀ st a st', runM x lenv st = .ok (a, st') → StG st → StG st' ∧ Q a

variable {lenv : GlobalDeclarations}

theorem Inv.bind {α β : Type} {Q : α → Prop} {R : β → Prop} {x : M α} {f : α → M β}
    (hx : Inv lenv Q x) (hf : ∀ a, Q a → Inv lenv R (f a)) : Inv lenv R (x >>= f) := by
  refine ⟨fun st b st'' h hs => ?_⟩
  obtain ⟨a, st', h1, h2⟩ := runM_bind_ok.mp h
  obtain ⟨hs', ha⟩ := hx.run _ _ _ h1 hs
  exact (hf a ha).run _ _ _ h2 hs'

theorem Inv.pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Inv lenv Q (Pure.pure a : M α) := by
  refine ⟨fun st b st' hr hs => ?_⟩
  obtain ⟨rfl, rfl⟩ := runM_pure_ok.mp hr
  exact ⟨hs, h⟩

theorem Inv.mono {α : Type} {Q Q' : α → Prop} {x : M α} (hx : Inv lenv Q x)
    (h : ∀ a, Q a → Q' a) : Inv lenv Q' x :=
  ⟨fun st a st' hr hs => let r := hx.run st a st' hr hs; ⟨r.1, h a r.2⟩⟩

theorem Inv.throw {α : Type} {Q : α → Prop} (e : PassBError) :
    Inv lenv Q (MonadExcept.throw e : M α) := ⟨fun _ _ _ h => by cases h⟩

theorem Inv.throw' {α : Type} {Q : α → Prop} (e : PassBError) :
    Inv lenv Q (MonadExceptOf.throw e : M α) := ⟨fun _ _ _ h => by cases h⟩

theorem Inv.read : Inv lenv (fun a => a = lenv) (MonadReader.read : M GlobalDeclarations) :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨hs, rfl⟩⟩

theorem Inv.freshVar : Inv lenv (fun _ => True) PassB.freshVar :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨hs, trivial⟩⟩

theorem Inv.freshFun (hint : Name) :
    Inv lenv (fun f => ∃ k, f = .num hint k) (PassB.freshFun hint) :=
  ⟨fun st _ _ h hs => by cases h; exact ⟨hs, _, rfl⟩⟩

theorem Inv.recordOrigin (f : Name) (o : Origin) :
    Inv lenv (fun _ => True) (PassB.recordOrigin f o) :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨hs, trivial⟩⟩

theorem Inv.emitDecl {d : Decl .impure} (hd : DeclG d) :
    Inv lenv (fun _ => True) (PassB.emitDecl d) := by
  refine ⟨fun st _ st' h hs => ?_⟩
  cases h
  refine ⟨fun d' hd' => ?_, trivial⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd'
  rcases hd' with h' | rfl
  · exact hs d' h'
  · exact hd

theorem Inv.bindV {v : LetValue .impure} (h : letOK v = true) :
    Inv lenv (fun p => CtxG p.1) (PassB.bindV v) :=
  Inv.bind Inv.freshVar fun _ _ => Inv.pure (CtxG.letV h)

theorem Inv.mapM {α β : Type} {f : α → M β} (hf : ∀ a, Inv lenv (fun _ => True) (f a)) :
    ∀ l : List α, Inv lenv (fun _ => True) (l.mapM f)
  | [] => by simpa using (Inv.pure trivial : Inv lenv (fun _ : List β => True) (Pure.pure []))
  | a :: l => by
    simp only [List.mapM_cons]
    exact Inv.bind (hf a) fun _ _ => Inv.bind (Inv.mapM hf l) fun _ _ => Inv.pure trivial

theorem Inv.forIn_mem {α β : Type} {I : β → Prop} {f : α → β → M (ForInStep β)} :
    ∀ (l : List α), (∀ a ∈ l, ∀ b, I b → Inv lenv (fun r => I r.value) (f a b)) →
      ∀ (b : β), I b → Inv lenv I (ForIn.forIn l b f)
  | [], _, b, hb => by simpa using (Inv.pure hb : Inv lenv I (Pure.pure b))
  | a :: l, hf, b, hb => by
    simp only [List.forIn_cons]
    refine Inv.bind (hf a (by simp) b hb) fun r hr => ?_
    cases r with
    | done b' => exact Inv.pure hr
    | yield b' => exact Inv.forIn_mem l (fun a' ha' => hf a' (by simp [ha'])) b' hr

theorem Inv.forIn {α β : Type} {I : β → Prop} {f : α → β → M (ForInStep β)}
    (hf : ∀ a b, I b → Inv lenv (fun r => I r.value) (f a b)) :
    ∀ (l : List α) (b : β), I b → Inv lenv I (ForIn.forIn l b f)
  | [], b, hb => by simpa using (Inv.pure hb : Inv lenv I (Pure.pure b))
  | a :: l, b, hb => by
    simp only [List.forIn_cons]
    refine Inv.bind (hf a b hb) fun r hr => ?_
    cases r with
    | done b' => exact Inv.pure hr
    | yield b' => exact Inv.forIn hf l b' hr

/-! ## The helpers of `compileTerm` -/

theorem Inv.pure_ctx {β : Type} {c : Ctx} {x : β} (h : CtxG c) :
    Inv lenv (fun p : Ctx × β => CtxG p.1) (Pure.pure (c, x) : M (Ctx × β)) := Inv.pure h

/-- One step of an invariant proof. -/
macro "inv_step" : tactic => `(tactic| first
  | exact Inv.freshVar | exact Inv.freshFun _ | exact Inv.recordOrigin _ _ | exact Inv.read
  | exact Inv.throw _ | exact Inv.throw' _
  | exact Inv.bindV rfl
  | refine Inv.bind ?_ ?_ | (intro) | split)

theorem Inv.materialize (a : Atom) : Inv lenv (fun p => CtxG p.1) (PassB.materialize a) := by
  unfold PassB.materialize
  split
  · exact Inv.pure CtxG.id
  · split
    · exact Inv.bindV rfl
    · exact Inv.bind Inv.read fun l _ => Inv.bindV (by simp [letOK, bad_ctorWrapName])

theorem Inv.mat {p : Ctx × Atom} (h : CtxG p.1) : Inv lenv (fun q => CtxG q.1) (PassB.mat p) := by
  obtain ⟨c, a⟩ := p
  unfold PassB.mat
  exact Inv.bind (Inv.materialize a) fun q hq => Inv.pure_ctx (CtxG.comp h hq)

theorem Inv.boxV : Inv lenv (fun p => CtxG p.1) PassB.boxV :=
  Inv.bindV (by simp [letOK, bad_boxName])

theorem Inv.boxes : ∀ n, Inv lenv (fun p => CtxG p.1) (PassB.boxes n)
  | 0 => Inv.pure CtxG.id
  | n + 1 => by
    unfold PassB.boxes
    exact Inv.bind Inv.boxV fun _ h1 => Inv.bind (Inv.boxes n) fun _ h2 =>
      Inv.pure_ctx (CtxG.comp h1 h2)

theorem Inv.lookupAll (Γ : List FVarId) (is : List Nat) :
    Inv lenv (fun _ => True) (PassB.lookupAll Γ is) := by
  unfold PassB.lookupAll
  refine Inv.mapM (fun i => ?_) is
  split
  · exact Inv.pure trivial
  · exact Inv.throw' _

theorem Inv.boolConv (s : FVarId) : Inv lenv (fun p => CtxG p.1) (N.boolConv s) := by
  unfold N.boolConv
  dsimp only
  refine Inv.bind Inv.freshVar fun j _ => Inv.bind Inv.freshVar fun r _ =>
    Inv.bind Inv.freshVar fun y0 _ => Inv.bind Inv.freshVar fun y1 _ => Inv.pure_ctx fun k hk => ?_
  rw [codeOK_jp, hk]
  rfl

theorem codeOK_letU8 {x : FVarId} {v : LetValue .impure} (h : letOK v = true) : CtxG (letU8 x v) :=
  fun k hk => by rw [letU8, codeOK_let, h, hk]; rfl

theorem Inv.natCall {op : NatOp} (xs : List FVarId) (h : bad op.name = false) :
    Inv lenv (fun p => CtxG p.1) (N.natCall op xs) := by
  have hl : letOK (.fap op.name (args xs) : LetValue .impure) = true := by simp [letOK, h]
  unfold N.natCall
  split
  · exact Inv.bind Inv.freshVar fun s _ => Inv.bind (Inv.boolConv s) fun p hp =>
      Inv.pure_ctx (CtxG.comp (codeOK_letU8 (x := s) hl) hp)
  · split
    · exact Inv.bind Inv.freshVar fun s _ => Inv.bind (Inv.boolConv s) fun p hp =>
        Inv.bind Inv.boxV fun q hq => Inv.bind (Inv.bindV rfl) fun u hu =>
          Inv.pure_ctx (CtxG.comp (codeOK_letU8 (x := s) hl) (CtxG.comp hp (CtxG.comp hq hu)))
    · exact Inv.bindV hl

/-- The invariant of the compilation of a term: the returned context preserves `codeOK`. -/
abbrev QC : Ctx × Atom → Prop := fun p => CtxG p.1

theorem Inv.pure_ctxA {c : Ctx} {a : Atom} (h : CtxG c) :
    Inv lenv QC (Pure.pure (c, a) : M (Ctx × Atom)) := Inv.pure h

theorem Inv.appGenK {cf ca : M (Ctx × Atom)} (hf : Inv lenv QC cf) (ha : Inv lenv QC ca) :
    Inv lenv QC (N.appGenK cf ca) := by
  unfold N.appGenK
  refine Inv.bind hf fun p hp => ?_
  obtain ⟨c1, a1⟩ := p
  refine Inv.bind ha fun q hq => Inv.bind (Inv.mat hq) fun r hr => ?_
  obtain ⟨c2, x⟩ := r
  dsimp only
  split
  · split
    · exact Inv.bind (Inv.bindV rfl) fun u hu => Inv.pure_ctxA (CtxG.comp hp (CtxG.comp hr hu))
    · split
      · exact Inv.pure_ctxA (CtxG.comp hp hr)
      · exact Inv.throw' _
  · exact Inv.bind (Inv.bindV rfl) fun u hu => Inv.pure_ctxA (CtxG.comp hp (CtxG.comp hr hu))

/-- One more argument of a spine. -/
theorem Inv.argSnoc {cs : M (Ctx × List FVarId)} {ca : M (Ctx × Atom)}
    (hs : Inv lenv (fun p => CtxG p.1) cs) (ha : Inv lenv QC ca) :
    Inv lenv (fun p => CtxG p.1) (N.argSnoc cs ca) := by
  unfold N.argSnoc
  refine Inv.bind hs fun q0 hq0 => Inv.bind ha fun q hq => Inv.bind (Inv.mat hq) fun r hr => ?_
  obtain ⟨c0, xs⟩ := q0
  obtain ⟨c2, x⟩ := r
  exact Inv.pure (show CtxG (c0 ∘ c2) from CtxG.comp hq0 hr)

theorem Inv.appNat {f : LBTerm} {cs : M (Ctx × List FVarId)} {ca cf : M (Ctx × Atom)}
    (hk : ∀ op, natHead lenv f = some op → bad op.name = false)
    (hs : Inv lenv (fun p => CtxG p.1) cs) (ha : Inv lenv QC ca) (hf : Inv lenv QC cf) :
    Inv lenv QC (N.appNat f cs ca cf) := by
  unfold N.appNat
  refine Inv.bind Inv.read fun l hl => ?_
  subst hl
  split
  · rename_i op hop
    refine Inv.bind (Inv.argSnoc hs ha) fun r hr => ?_
    obtain ⟨c2, xs⟩ := r
    exact Inv.bind (Inv.natCall _ (hk op hop)) fun u hu => Inv.pure_ctxA (CtxG.comp hr hu)
  · exact Inv.appGenK hf ha

theorem getD_prop {P : Name → Prop} {fs : List Name} (h0 : P .anonymous) (hfs : ∀ f ∈ fs, P f)
    (i : Nat) : P (fs.getD i .anonymous) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : fs[i]? with
  | none => exact h0
  | some f => exact hfs f (List.mem_of_getElem? h)

theorem bad_getD {fs : List Name} (hfs : ∀ f ∈ fs, bad f = false) (i : Nat) :
    bad (fs.getD i .anonymous) = false := getD_prop bad_anonymous hfs i

theorem Inv.fixVals {fs : List Name} (qs : List FVarId) (hfs : ∀ f ∈ fs, bad f = false) :
    Inv lenv (fun p => CtxG p.1) (PassB.fixVals fs qs) := by
  unfold PassB.fixVals
  dsimp only
  refine Inv.bind (Inv.forIn (I := fun b : Ctx × List FVarId => CtxG b.1)
    (fun i b hb => ?_) _ _ CtxG.id) fun b hb => Inv.pure hb
  refine Inv.bind (Inv.bindV (by simp only [letOK, bad_getD hfs, Bool.not_false])) fun p hp => ?_
  exact Inv.pure (show CtxG (b.1 ∘ p.1) from CtxG.comp hb hp)

theorem Inv.mapM_all {α β : Type} {P : β → Prop} {f : α → M β} (hf : ∀ a, Inv lenv P (f a)) :
    ∀ l : List α, Inv lenv (fun bs => ∀ b ∈ bs, P b) (l.mapM f)
  | [] => by simpa using (Inv.pure (by simp) : Inv lenv (fun bs : List β => ∀ b ∈ bs, P b) (Pure.pure []))
  | a :: l => by
    simp only [List.mapM_cons]
    exact Inv.bind (hf a) fun b hb => Inv.bind (Inv.mapM_all hf l) fun bs hbs =>
      Inv.pure (by simp only [List.mem_cons]; rintro c (rfl | hc); exacts [hb, hbs c hc])

theorem Inv.fixPrelude (n : Nat) (fvs : List Nat) {fs : List Name} (hfs : ∀ f ∈ fs, bad f = false) :
    Inv lenv (fun p => CtxG p.2.2.1) (PassB.fixPrelude n fvs fs) := by
  unfold PassB.fixPrelude
  refine Inv.bind (Inv.mapM (fun _ => Inv.freshVar) fvs) fun qs _ => ?_
  refine Inv.bind Inv.freshVar fun x _ => ?_
  refine Inv.bind (Inv.fixVals qs hfs) fun p hp => ?_
  obtain ⟨cv, ys⟩ := p
  exact Inv.pure hp

/-! ## The compilation of terms -/

/-- The operations of the constants without body of `R` are not excluded. -/
def OpsR (lenv : GlobalDeclarations) (R : List Kername) : Prop :=
  ∀ kn ∈ R, ∀ op, lookupConst lenv kn = some ⟨none⟩ → natOpOf kn = some op → bad op.name = false

theorem natDirect_spec {kn : Kername} {n : Nat} {op : NatOp} (h : natDirect? lenv kn n = some op) :
    lookupConst lenv kn = some ⟨none⟩ ∧ natOpOf kn = some op := by
  unfold natDirect? at h
  split at h
  · rename_i hl
    split at h
    · rename_i op' hop
      split at h
      · cases h; exact ⟨hl, hop⟩
      · cases h
    · cases h
  · cases h

theorem OpsR.direct {R : List Kername} (hR : OpsR lenv R) {kn : Kername} (hk : kn ∈ R) (n : Nat) :
    ∀ op, natDirect? lenv kn n = some op → bad op.name = false := fun op h =>
  let ⟨h1, h2⟩ := natDirect_spec h
  hR kn hk op h1 h2

theorem CtxG.unreach : CtxG (fun _ => Code.unreach tobjTy) := fun _ _ => rfl

theorem CtxG.projs (pars : Nat) (x : FVarId) :
    ∀ l : List (Nat × FVarId),
      CtxG (l.foldr (fun (iy : Nat × FVarId) acc =>
        PassB.letV iy.2 (LetValue.oproj (pars + iy.1) x) ∘ acc) _root_.id)
  | [] => CtxG.id
  | (_, _) :: l => fun k hk => CtxG.letV rfl _ (CtxG.projs pars x l k hk)

theorem Inv.ctorArity (ind : InductiveId) (c : Nat) :
    Inv lenv (fun _ => True) (PassB.ctorArity ind c) := by
  unfold PassB.ctorArity
  refine Inv.bind Inv.read fun l _ => ?_
  split
  · exact Inv.pure trivial
  · exact Inv.throw' _

theorem CtxG.casesJp {j r x : FVarId} {alts : List (Alt .impure)} (h : altlOK alts = true) :
    CtxG (fun k => .jp (.mk j `jp #[mkParam r] tobjTy k) (.cases ⟨`passB, tobjTy, x, alts.toArray⟩)) :=
  fun k hk => by rw [codeOK_jp, hk, codeOK_cases, h]; rfl

variable {R : List Kername}

set_option maxHeartbeats 2000000 in
mutual
theorem compileTerm_inv (hR : OpsR lenv R) (Γ : List FVarId) :
    ∀ t, ConstsIn R t → Inv lenv QC (compileTerm Γ t)
  | .box, _ => by
    simp only [compileTerm]
    exact Inv.bind Inv.boxV fun p hp => by obtain ⟨c, x⟩ := p; exact Inv.pure_ctxA hp
  | .bvar i, _ => by
    simp only [compileTerm]
    split
    · exact Inv.pure_ctxA CtxG.id
    · exact Inv.throw' _
  | .fvar _, _ => by simp only [compileTerm]; exact Inv.throw' _
  | .prim ⟨.primInt, _⟩, _ => by
    simp only [compileTerm]
    exact Inv.bind (Inv.bindV rfl) fun p hp => by obtain ⟨c, x⟩ := p; exact Inv.pure_ctxA hp
  | .lambda na b, hc => by
    have ihb : ∀ Γ' : List FVarId, Inv lenv QC (compileTerm Γ' b) :=
      fun Γ' => compileTerm_inv hR Γ' b (fun kn hk => hc kn (by simpa [constsOf] using hk))
    simp only [compileTerm]
    split
    · exact Inv.bind (Inv.bindV rfl) fun p hp => by obtain ⟨c, x⟩ := p; exact Inv.pure_ctxA hp
    · refine Inv.bind (Inv.lookupAll _ _) fun us _ => ?_
      refine Inv.bind (Inv.freshFun _) fun f hf => ?_
      obtain ⟨k, rfl⟩ := hf
      refine Inv.bind (Inv.recordOrigin _ _) fun _ _ => ?_
      refine Inv.bind (Inv.mapM (fun _ => Inv.freshVar) _) fun ps _ => ?_
      refine Inv.bind Inv.freshVar fun x _ => ?_
      refine Inv.bind (ihb _) fun q hq => Inv.bind (Inv.mat hq) fun r hr => ?_
      obtain ⟨cb, rv⟩ := r
      refine Inv.bind (Inv.emitDecl (DeclG.mkDecl (hr _ rfl) notW_num)) fun _ _ => ?_
      refine Inv.bind (Inv.bindV (by simp only [letOK, bad_num, Bool.not_false])) fun p hp => ?_
      obtain ⟨c, y⟩ := p
      exact Inv.pure_ctxA hp
  | .letIn _ b0 b1, hc => by
    have ih0 := compileTerm_inv hR Γ b0 (fun kn hk => hc kn (by simp [constsOf, hk]))
    have ih1 : ∀ x, Inv lenv QC (compileTerm (x :: Γ) b1) := fun x =>
      compileTerm_inv hR _ b1 (fun kn hk => hc kn (by simp [constsOf, hk]))
    simp only [compileTerm]
    refine Inv.bind ih0 fun q hq => Inv.bind (Inv.mat hq) fun r hr => ?_
    obtain ⟨c0, x⟩ := r
    refine Inv.bind (ih1 x) fun p hp => ?_
    obtain ⟨c1, a⟩ := p
    exact Inv.pure_ctxA (CtxG.comp hr hp)
  | .app f a, hc => by
    have ihf := compileTerm_inv hR Γ f (fun kn hk => hc kn (by simp [constsOf, hk]))
    have iha := compileTerm_inv hR Γ a (fun kn hk => hc kn (by simp [constsOf, hk]))
    rw [compileTerm_app]
    exact Inv.appNat
      (fun op h => let ⟨kn, hk, h'⟩ := natHead_direct h
        hR.direct (hc kn (by simp [constsOf, hk])) _ op h')
      (compileArgs_inv hR Γ f (fun kn hk => hc kn (by simp [constsOf, hk]))) iha ihf
  | .const kn, hc => by
    simp only [compileTerm]
    refine Inv.bind Inv.read fun l hl => ?_
    subst hl
    split
    · refine Inv.bind Inv.read fun l hl => ?_
      subst hl
      refine Inv.bind (Inv.bindV (by simp only [letOK, bad_constName, Bool.not_false])) fun p hp => ?_
      obtain ⟨c, y⟩ := p
      exact Inv.pure_ctxA hp
    · rename_i hl
      split
      · rename_i op hop
        have hb := hR kn (hc kn (by simp [constsOf])) op hl hop
        refine Inv.bind (Inv.bindV (by simp only [letOK, hb, Bool.not_false])) fun p hp => ?_
        obtain ⟨c, y⟩ := p
        exact Inv.pure_ctxA hp
      · exact Inv.throw' _
    · exact Inv.throw' _
  | .construct _ _ List.nil, _ => by
    simp only [compileTerm]
    exact Inv.bind (Inv.ctorArity _ _) fun _ _ => Inv.pure_ctxA CtxG.id
  | .construct _ _ (_ :: _), _ => by simp only [compileTerm]; exact Inv.throw' _
  | .proj _ d, hc => by
    have ihd := compileTerm_inv hR Γ d (fun kn hk => hc kn (by simp [constsOf, hk]))
    simp only [compileTerm]
    refine Inv.bind ihd fun q hq => Inv.bind (Inv.mat hq) fun r hr => ?_
    obtain ⟨cd, x⟩ := r
    refine Inv.bind Inv.read fun l hl => ?_
    subst hl
    split
    · exact Inv.bind Inv.boxV fun p hp => by
        obtain ⟨c, y⟩ := p; exact Inv.pure_ctxA (CtxG.comp hr hp)
    · exact Inv.bind (Inv.bindV rfl) fun p hp => by
        obtain ⟨c, y⟩ := p; exact Inv.pure_ctxA (CtxG.comp hr hp)
    · exact Inv.throw' _
  | .case (ind, pars) d List.nil, hc => by
    have ihd := compileTerm_inv hR Γ d (fun kn hk => hc kn (by simp [constsOf, hk]))
    have iha : ∀ x j, Inv lenv (fun as => altlOK as = true) (compileAlts Γ ind pars x j 0 List.nil) :=
      fun x j => compileAlts_inv hR Γ ind pars x j 0 List.nil (by simp)
    simp only [compileTerm]
    refine Inv.bind ihd fun q hq => Inv.bind (Inv.mat hq) fun r hr => ?_
    obtain ⟨cd, x⟩ := r
    refine Inv.bind Inv.read fun l hl => ?_
    subst hl
    split
    · split
      · exact Inv.throw' _
      · exact Inv.pure_ctxA (CtxG.comp hr CtxG.unreach)
    · split
      · exact Inv.throw' _
      · exact Inv.bind Inv.freshVar fun j _ => Inv.bind Inv.freshVar fun r' _ =>
          Inv.bind (iha x j) fun alts ha => Inv.pure_ctxA (CtxG.comp hr (CtxG.casesJp ha))
    · exact Inv.throw' _
  | .case (ind, pars) d (List.cons (ns0, f) List.nil), hc => by
    have ihd := compileTerm_inv hR Γ d (fun kn hk => hc kn (by simp [constsOf, hk]))
    have ihf : ∀ Γ', Inv lenv QC (compileTerm Γ' f) := fun Γ' =>
      compileTerm_inv hR Γ' f (fun kn hk => hc kn (by simp [constsOf, constsOfB, hk]))
    have iha : ∀ x j, Inv lenv (fun as => altlOK as = true)
        (compileAlts Γ ind pars x j 0 (List.cons (ns0, f) List.nil)) :=
      fun x j => compileAlts_inv hR Γ ind pars x j 0 _ (fun ns t hm kn hk => by
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        exact hc kn (by simp [constsOf, constsOfB, hk]))
    simp only [compileTerm]
    refine Inv.bind ihd fun q hq => Inv.bind (Inv.mat hq) fun r hr => ?_
    obtain ⟨cd, x⟩ := r
    refine Inv.bind Inv.read fun l hl => ?_
    subst hl
    split
    · split
      · exact Inv.throw' _
      · exact Inv.bind (Inv.boxes _) fun p hp => by
          obtain ⟨cb, ys⟩ := p
          exact Inv.bind (ihf _) fun q hq => by
            obtain ⟨cf, a⟩ := q; exact Inv.pure_ctxA (CtxG.comp hr (CtxG.comp hp hq))
    · split
      · exact Inv.throw' _
      · exact Inv.bind Inv.freshVar fun j _ => Inv.bind Inv.freshVar fun r' _ =>
          Inv.bind (iha x j) fun alts ha => Inv.pure_ctxA (CtxG.comp hr (CtxG.casesJp ha))
    · exact Inv.throw' _
  | .case (ind, pars) d (b1 :: b2 :: brs), hc => by
    have ihd := compileTerm_inv hR Γ d (fun kn hk => hc kn (by simp [constsOf, hk]))
    have iha : ∀ x j, Inv lenv (fun as => altlOK as = true)
        (compileAlts Γ ind pars x j 0 (b1 :: b2 :: brs)) :=
      fun x j => compileAlts_inv hR Γ ind pars x j 0 _ (fun ns t hm kn hk =>
        hc kn (by simp [constsOf, constsOfB_of_mem hm kn hk]))
    simp only [compileTerm]
    refine Inv.bind ihd fun q hq => Inv.bind (Inv.mat hq) fun r hr => ?_
    obtain ⟨cd, x⟩ := r
    refine Inv.bind Inv.read fun l hl => ?_
    subst hl
    split
    · split
      · exact Inv.throw' _
      · exact Inv.pure_ctxA (CtxG.comp hr CtxG.unreach)
    · split
      · exact Inv.throw' _
      · exact Inv.bind Inv.freshVar fun j _ => Inv.bind Inv.freshVar fun r' _ =>
          Inv.bind (iha x j) fun alts ha => Inv.pure_ctxA (CtxG.comp hr (CtxG.casesJp ha))
    · exact Inv.throw' _
  | .fix defs idx, hc => by
    have ihf : ∀ n fvs fs i, (∀ f ∈ fs, bad f = false) → (∀ f ∈ fs, notW f = true) →
        Inv lenv (fun _ => True) (compileFix n fvs fs i defs) :=
      fun n fvs fs i hfs hws => compileFix_inv hR n fvs fs i defs hfs hws (fun d hd kn hk =>
        hc kn (by simp [constsOf, constsOfD_of_mem hd kn hk]))
    simp only [compileTerm]
    refine Inv.bind (Inv.lookupAll _ _) fun us _ => ?_
    refine Inv.bind (Inv.mapM_all (P := fun f => ∃ k, f = .num `passB.fix k)
      (fun _ => Inv.freshFun _) _) fun fs hfs => ?_
    have hfs' : ∀ f ∈ fs, bad f = false := fun f hf => by
      obtain ⟨k, rfl⟩ := hfs f hf; exact bad_num
    have hws : ∀ f ∈ fs, notW f = true := fun f hf => by
      obtain ⟨k, rfl⟩ := hfs f hf; exact notW_num
    refine Inv.bind (Inv.forIn (I := fun _ => True)
      (fun _ _ _ => Inv.bind (Inv.recordOrigin _ _) fun _ _ => Inv.pure trivial) _ _ trivial)
      fun _ _ => ?_
    refine Inv.bind (ihf _ _ _ _ hfs' hws) fun _ _ => ?_
    split
    · rename_i f hf
      refine Inv.bind (Inv.bindV (by
        simp only [letOK, hfs' f (List.mem_of_getElem? hf), Bool.not_false])) fun p hp => ?_
      obtain ⟨c, y⟩ := p
      exact Inv.pure_ctxA hp
    · exact Inv.throw' _
termination_by t => sizeOf t

theorem compileArgs_inv (hR : OpsR lenv R) (Γ : List FVarId) :
    ∀ t, ConstsIn R t → Inv lenv (fun p => CtxG p.1) (compileArgs Γ t)
  | .app f a, hc => by
    rw [compileArgs_app]
    exact Inv.argSnoc (compileArgs_inv hR Γ f (fun kn hk => hc kn (by simp [constsOf, hk])))
      (compileTerm_inv hR Γ a (fun kn hk => hc kn (by simp [constsOf, hk])))
  | .box, _ | .bvar _, _ | .fvar _, _ | .prim _, _ | .lambda _ _, _ | .letIn _ _ _, _
  | .const _, _ | .construct _ _ _, _ | .case _ _ _, _ | .proj _ _, _ | .fix _ _, _ => by
    rw [compileArgs_nil Γ (by simp)]; exact Inv.pure CtxG.id
termination_by t => sizeOf t

theorem compileAlts_inv (hR : OpsR lenv R) (Γ : List FVarId) (ind : InductiveId) (pars : Nat)
    (x j : FVarId) (c : Nat) :
    ∀ brs, (∀ ns t, (ns, t) ∈ brs → ConstsIn R t) →
      Inv lenv (fun as => altlOK as = true) (compileAlts Γ ind pars x j c brs)
  | [], _ => by simp only [compileAlts]; exact Inv.pure rfl
  | (ns, t) :: brs, hb => by
    have iht : ∀ Γ', Inv lenv QC (compileTerm Γ' t) := fun Γ' =>
      compileTerm_inv hR Γ' t (hb ns t (by simp))
    have ihr := compileAlts_inv hR Γ ind pars x j (c + 1) brs
      (fun ns' t' hm => hb ns' t' (List.mem_cons_of_mem _ hm))
    simp only [compileAlts]
    refine Inv.bind (Inv.mapM (fun _ => Inv.freshVar) _) fun ys _ => ?_
    refine Inv.bind (iht _) fun q hq => Inv.bind (Inv.mat hq) fun r hr => ?_
    obtain ⟨ct, rv⟩ := r
    refine Inv.bind ihr fun rest hrest => Inv.pure ?_
    simp only [altlOK, altOK, hrest, Bool.and_true]
    exact CtxG.projs pars x _ _ (hr _ rfl)
termination_by brs => sizeOf brs

theorem compileFix_inv (hR : OpsR lenv R) (n : Nat) (fvs : List Nat) (fs : List Name) (i : Nat) :
    ∀ defs, (∀ f ∈ fs, bad f = false) → (∀ f ∈ fs, notW f = true) →
      (∀ d ∈ defs, ConstsIn R d.body) → Inv lenv (fun _ => True) (compileFix n fvs fs i defs)
  | [], _, _, _ => by simp only [compileFix]; exact Inv.pure trivial
  | ⟨na, b, ra⟩ :: ds, hfs, hws, hd => by
    have hw : notW (fs.getD i .anonymous) = true := getD_prop notW_anonymous hws i
    have ihr := compileFix_inv hR n fvs fs (i + 1) ds hfs hws
      (fun d h => hd d (List.mem_cons_of_mem _ h))
    have hb : ConstsIn R b := hd ⟨na, b, ra⟩ (by simp)
    cases b
    case lambda nb bb =>
      have ihb : ∀ Γ', Inv lenv QC (compileTerm Γ' bb) := fun Γ' =>
        compileTerm_inv hR Γ' bb (fun kn hk => hb kn (by simpa [constsOf] using hk))
      simp only [compileFix]
      refine Inv.bind (Inv.fixPrelude n fvs hfs) fun p hp => ?_
      obtain ⟨qs, x, cv, Γ'⟩ := p
      refine Inv.bind (ihb _) fun q hq => Inv.bind (Inv.mat hq) fun r hr => ?_
      obtain ⟨cb, rv⟩ := r
      exact Inv.bind (Inv.emitDecl (DeclG.mkDecl (hp _ (hr _ rfl)) hw)) fun _ _ => ihr
    all_goals
      have ihb : ∀ Γ', Inv lenv QC (compileTerm Γ' _) := fun Γ' => compileTerm_inv hR Γ' _ hb
      simp only [compileFix]
      refine Inv.bind (Inv.fixPrelude n fvs hfs) fun p hp => ?_
      obtain ⟨qs, x, cv, Γ'⟩ := p
      refine Inv.bind (ihb _) fun q hq => Inv.bind (Inv.mat hq) fun r hr => ?_
      obtain ⟨cb, v⟩ := r
      refine Inv.bind (Inv.bindV rfl) fun u hu => ?_
      obtain ⟨ca, rv⟩ := u
      exact Inv.bind (Inv.emitDecl (DeclG.mkDecl (hp _ (hr _ (hu _ rfl))) hw)) fun _ _ => ihr
termination_by defs => sizeOf defs
end

/-! ## The program -/

theorem Inv.boxDecl : Inv lenv DeclG PassB.boxDecl := by
  unfold PassB.boxDecl
  refine Inv.bind Inv.freshVar fun x _ => ?_
  refine Inv.bind (Inv.bindV (by simp only [letOK, bad_boxName, Bool.not_false])) fun p hp => ?_
  obtain ⟨c, y⟩ := p
  exact Inv.pure (DeclG.mkDecl (hp _ rfl) (by decide))

theorem Inv.wrapDecl (ind : InductiveId) (c : Nat) : Inv lenv DeclG (PassB.wrapDecl ind c) := by
  unfold PassB.wrapDecl
  refine Inv.bind (Inv.ctorArity _ _) fun ar _ => ?_
  refine Inv.bind (Inv.mapM (fun _ => Inv.freshVar) _) fun ps _ => ?_
  refine Inv.bind (Inv.bindV rfl) fun p hp => ?_
  obtain ⟨cc, y⟩ := p
  refine Inv.bind Inv.read fun l hl => ?_
  subst hl
  exact Inv.pure (DeclG.mkDecl (hp _ rfl) (notW_of_not_isW rfl))

theorem consts_of_input {t : LBTerm} (hin : inputCheck lenv t = true) :
    ConstsIn (reachable lenv t) t ∧
    ∀ kn ∈ reachable lenv t, ∀ b, lookupConst lenv kn = some ⟨some b⟩ →
      ConstsIn (reachable lenv t) b := by
  simp only [inputCheck, Bool.and_eq_true, List.all_eq_true] at hin
  obtain ⟨⟨-, h1⟩, h2⟩ := hin
  refine ⟨fun kn hk => memK_iff.mp (h1 kn hk), fun kn hk b hb kn' hk' => ?_⟩
  have := h2 kn hk
  rw [hb] at this
  simp only [Bool.and_eq_true, List.all_eq_true] at this
  exact memK_iff.mp (this.2 kn' hk')

theorem opsR_of_opsB {t : LBTerm} (h : opsB lenv t = true) : OpsR lenv (reachable lenv t) := by
  intro kn hk op hl hop
  have := List.all_eq_true.mp h kn hk
  rw [hl] at this
  simp only [hop] at this
  exact bad_of_goodW this

theorem compileProgramM_inv {t : LBTerm} (hR : OpsR lenv (reachable lenv t))
    (hin : inputCheck lenv t = true) : Inv lenv (fun _ => True) (compileProgramM t) := by
  obtain ⟨hct, hcb⟩ := consts_of_input hin
  unfold compileProgramM
  refine Inv.bind Inv.read fun l hl => ?_
  subst hl
  refine Inv.bind (Inv.forIn_mem (I := fun _ => True) _ (fun kn hk _ _ => ?_) _ trivial) fun _ _ => ?_
  · split
    · rename_i b hb
      refine Inv.bind (compileTerm_inv hR List.nil b (hcb kn hk b hb)) fun q hq => ?_
      refine Inv.bind (Inv.mat hq) fun r hr => ?_
      obtain ⟨c, x⟩ := r
      exact Inv.bind (Inv.emitDecl (DeclG.mkDecl (hr _ rfl) (notW_of_not_isW rfl))) fun _ _ =>
        Inv.pure trivial
    · split
      · exact Inv.bind (Inv.throw' (Q := fun _ => True) _) fun _ _ => Inv.pure trivial
      · exact Inv.pure trivial
    · exact Inv.throw' _
  · refine Inv.bind (compileTerm_inv hR List.nil t hct) fun q hq => ?_
    refine Inv.bind (Inv.mat hq) fun r hr => ?_
    obtain ⟨c, x⟩ := r
    refine Inv.bind (Inv.emitDecl (DeclG.mkDecl (hr _ rfl) (by decide))) fun _ _ => ?_
    refine Inv.bind Inv.boxDecl fun d hd => Inv.bind (Inv.emitDecl hd) fun _ _ => ?_
    refine Inv.bind (Inv.forIn (I := fun _ => True) (fun p _ _ => ?_) _ _ trivial) fun _ _ =>
      Inv.pure trivial
    obtain ⟨kn, d⟩ := p
    dsimp only
    split
    · refine Inv.bind (Inv.forIn (I := fun _ => True) (fun q _ _ => ?_) _ _ trivial) fun _ _ =>
        Inv.pure trivial
      obtain ⟨oib, j⟩ := q
      dsimp only
      refine Inv.bind (Inv.forIn (I := fun _ => True) (fun c _ _ => ?_) _ _ trivial) fun _ _ =>
        Inv.pure trivial
      refine Inv.bind (Inv.ctorArity _ _) fun _ _ => ?_
      split
      · exact Inv.bind (Inv.wrapDecl _ _) fun d hd => Inv.bind (Inv.emitDecl hd) fun _ _ =>
          Inv.pure trivial
      · exact Inv.pure trivial
    · exact Inv.pure trivial

/-! ## `wcheck` of pass B's output -/

/-- **Pass B's output passes `wcheck`** when the reachable realised axioms have operations of
`goodW` (`opsB`) and pass B's input condition holds: the first conjunct of `WfPure` under
`WfLBE`. -/
theorem wcheck_passBOut {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hops : opsB lenv t = true) (hin : inputCheck lenv t = true)
    (hout : passBOut lenv t = .ok out) : wcheck out.decls = true := by
  obtain ⟨s, hs, rfl⟩ := passBOut_inv hout
  have hst : StG s := ((compileProgramM_inv (opsR_of_opsB hops) hin).run _ _ _ hs
    (fun d hd => by simp at hd)).1
  obtain ⟨-, -, -, hn⟩ := compileProgramM_names hs
  simp only [wcheck, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨h1, -⟩ := hst d hd
    revert h1
    split <;> simp_all
  · obtain ⟨-, h2⟩ := hst d hd
    refine ⟨?_, ?_⟩
    · simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false]
      intro op hop e
      have := hn op hop d hd
      rw [beq_iff_eq.mp e] at this
      simp at this
    · simpa [notW] using h2

theorem wcheck_of_wfLBE {p : Pipeline.Spec.LProg} {out : PassBOut} (hp : WfLBE p)
    (hout : passBOut p.1 p.2 = .ok out) : wcheck out.decls = true :=
  wcheck_passBOut hp.ops hp.wf.input hout

end LcnfProof.PassB.N.WfB
