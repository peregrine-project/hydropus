import EraseProof.TypingLink.Stage
import LcnfProof.ProgModel.SlowLit
import LcnfProof.ProgModel.LeanEq

/-!
# Relations and checks for a stream with a block

`TStream` has the steps for a block and for `Quot` as parameters, since the relations of conleche-metalean are on Lean 4.38. `BlkT` and
`QtT` are such relations, said with what this checkout has: the names of the block are bound to the heads that `CLAccept` gives to a type
former, a constructor and a recursor, the older names keep their heads, and the con-leche form of each declared type is a type of the
head. `trX?` computes a con-leche form with its derivation, and `declTyped_of` types it by the verified checker. `ShpT` is a computed
condition on the shape of constructors and recursors, `sourceB` the computed `SourceOK`, and `NoOps` a condition `Ops` for which hole 5
holds. These are for the test in `StreamTest.lean`; no statement of the stage depends on them.
-/

set_option autoImplicit false

namespace TypingLink

open Metalean (Sigs Env Ctx Head Expr Defeq EnvWF Level Inductive IndSig)
open Lean (ConstantInfo InductiveVal ConstructorVal RecursorVal QuotVal)
open EraseProof (ProgEnv Binds findDecl PlainExpr ConstsIn IndBlock LeanLargeElim QuotShape quotKindOf LevelPlain peelForalls)
open CLAccept (CBinds CHead CExpr LvCtx TrX TrL TrLs leanLv indHead ctorHead recrHeadL recrHead0 paramLs)
open EraseProof.ProgModel.SlowW (recSel)
open EraseProof.ProgModel.Gen (exprEqL)

variable {ζ : Sigs}

/-! ## The con-leche form of a term, computed -/

/-- The con-leche form in Metalean of a term without free variables and projections, with its derivation. -/
def trX? (B : CBinds ζ) (L : LvCtx) : (n : Nat) → (e : CExpr) → Option {x : Expr ζ L.ℓ n // TrX B L 0 n e x}
  | n, .bvar j => if h : 0 + j < n then some ⟨_, .bvar h⟩ else none
  | _, .fvar _ _ => none
  | _, .sort u => match h : TrL L u with
    | some l => some ⟨.sort l, .sort (Nat.zero_le _) h⟩
    | none => none
  | _, .const c us => match h : B.const c with
    | some hd => match h' : TrLs L us hd.nl with
      | some ls => some ⟨(hd.term ls).wkClosed, .const (Nat.zero_le _) h h'⟩
      | none => none
    | none => none
  | _, .lit l => match h : B.lit l with
    | some hd => some ⟨hd.term.wkClosed, .lit (Nat.zero_le _) h⟩
    | none => none
  | n, .app f a => match trX? B L n f, trX? B L n a with
    | some ⟨_, hf⟩, some ⟨_, ha⟩ => some ⟨_, .app hf ha⟩
    | _, _ => none
  | n, .lam A b => match trX? B L n A, trX? B L (n + 1) b with
    | some ⟨_, hA⟩, some ⟨_, hb⟩ => some ⟨_, .lam hA hb⟩
    | _, _ => none
  | n, .forallE A b => match trX? B L n A, trX? B L (n + 1) b with
    | some ⟨_, hA⟩, some ⟨_, hb⟩ => some ⟨_, .forallE hA hb⟩
    | _, _ => none
  | n, .letE T v b => match trX? B L n T, trX? B L n v, trX? B L (n + 1) b with
    | some ⟨_, hT⟩, some ⟨_, hv⟩, some ⟨_, hb⟩ => some ⟨_, .letE hT hv hb⟩
    | _, _, _ => none
  | _, .proj _ _ _ => none

/-! ## The relations -/

/-- The con-leche form of the declared type of `c` is a type of the head of `c`, at the level parameters of the declaration. -/
def DeclTyped (E : Env ζ) (B : CBinds ζ) (ci : ConstantInfo) : Prop :=
  ∃ (h : CHead ζ) (ls : Fin h.nl → Level ci.levelParams.length) (T : Expr ζ ci.levelParams.length 0),
    B.const (ConLeche.Name.ofLeanName ci.name) = some h ∧
    TrLs (leanLv ci.levelParams) ((ci.levelParams.map .param).map CLB.convLevel) h.nl = some ls ∧
    TrX B (leanLv ci.levelParams) 0 0 (CLB.conv ci.type) T ∧ E[.nil] ⊢ h.term ls : T

/-- `DeclTyped`, by the verified checker with the fuel `k`. -/
def declTypedB (k : Nat) (E : Env ζ) (hE : EnvWF E) (B : CBinds ζ) (ci : ConstantInfo) : Bool :=
  match B.const (ConLeche.Name.ofLeanName ci.name) with
  | none => false
  | some h => match TrLs (leanLv ci.levelParams) ((ci.levelParams.map .param).map CLB.convLevel) h.nl,
      trX? B (leanLv ci.levelParams) 0 (CLB.conv ci.type) with
    | some ls, some ⟨T, _⟩ =>
      (EraseProof.ProgModel.SlowF.checkTypedP (recSel k) hE EraseProof.ProgModel.SlowF.ctxWF_nil (h.term ls) T).toBool
    | _, _ => false

theorem declTyped_of {k : Nat} {E : Env ζ} {hE : EnvWF E} {B : CBinds ζ} {ci : ConstantInfo} (h : declTypedB k E hE B ci = true) :
    DeclTyped E B ci := by
  unfold declTypedB at h
  split at h
  · cases h
  rename_i hd hb
  split at h
  · rename_i ls T hT hl _
    exact ⟨hd, ls, T, hb, hl, hT, EraseProof.ProgModel.SlowF.holds_of_toBool h⟩
  · cases h

/-- The older names keep their heads. -/
def Keeps {sig : Metalean.Sig} (B : CBinds ζ) (B₂ : CBinds (ζ.snoc sig)) (names : List Lean.Name) : Prop :=
  ∀ c, c ∉ names.map ConLeche.Name.ofLeanName → B₂.const c = (B.map (.step .refl)).const c

/-- The newest entry, read at the signature of `Nat`. -/
def natHere {ι : IndSig} : ι = EraseProof.natSig → Head (ζ.snoc (.inductive ι)) (.inductive EraseProof.natSig)
  | rfl => .here

/-- The numerals after a block: those of `Nat` if the block is `Nat`, and the older ones for another block. -/
def LitsT {ι : IndSig} (B : CBinds ζ) (names : List Lean.Name) (B₂ : CBinds (ζ.snoc (.inductive ι))) : Prop :=
  (``Nat ∉ names ∧ B₂.lit = (B.map (.step .refl)).lit) ∨
    (∃ e : ι = EraseProof.natSig, [``Nat.zero, ``Nat.succ, ``Nat].Sublist names ∧
      ∀ k, B₂.lit (.natVal k) = some (CLAccept.natLitHead (natHere e) k))

/-- **A relation of the step for a block.** Structures are not bound for projections: the test has none. -/
def BlkT : BlockRel := fun {ζ ι} E B I lps Is Cs Rs B₂ =>
  let E₂ := E.snoc (.inductive I)
  let J : Inductive (ζ.snoc (.inductive ι)) ι := (E₂.get .here).block
  ∃ orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat,
    lps.length = ι.nlevels ∧
    (∀ s, B₂.const (ConLeche.Name.ofLeanName (Is s).name) = some (indHead J .here s) ∧ (Is s).levelParams = lps ∧
      (Is s).all = List.ofFn (fun t => (Is t).name) ∧ (Is s).numParams = ι.nparams ∧ (Is s).numIndices = ι.nindices s ∧
      (Is s).ctors = List.ofFn (fun c => (Cs s c).name)) ∧
    (∀ s c, (Cs s c).levelParams = lps ∧ (Cs s c).induct = (Is s).name ∧ (Cs s c).cidx = c.val ∧ (Cs s c).numParams = ι.nparams ∧
      (Cs s c).numFields = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields ∧
      ∃ (t : Expr _ ι.nlevels 0) (hok : Metalean.Frontend.ctorTerm J .here s c (paramLs ι.nlevels) (orders s c) = .ok t),
        B₂.const (ConLeche.Name.ofLeanName (Cs s c).name) = some (ctorHead J .here s c (orders s c) hok)) ∧
    LitsT B ((IndBlock.decls Is Cs Rs).map (·.name)) B₂ ∧ B₂.proj = (B.map (.step .refl)).proj ∧
    (∀ s, ((Rs s).name = Lean.mkRecName (Is s).name ∧ (Rs s).all = (Is s).all ∧ (Rs s).numParams = ι.nparams ∧
        (Rs s).numMotives = ι.nsorts ∧ (Rs s).numMinors = (List.ofFn fun t => ι.nctors t).sum ∧ (Rs s).numIndices = ι.nindices s) ∧
      (LeanLargeElim J → ∃ u, (Rs s).levelParams = u :: lps) ∧ (¬ LeanLargeElim J → (Rs s).levelParams = lps) ∧
      (LeanLargeElim J → ∃ (t : Expr _ (ι.nlevels + 1) 0) (hok : Metalean.Frontend.recrTerm J .here s
          (fun i => paramLs (ι.nlevels + 1) i.succ) (paramLs (ι.nlevels + 1) 0) orders = .ok t),
        B₂.const (ConLeche.Name.ofLeanName (Rs s).name) = some (recrHeadL J .here s orders hok)) ∧
      (¬ LeanLargeElim J → ∃ (t : Expr _ ι.nlevels 0) (hok : Metalean.Frontend.recrTerm J .here s (paramLs ι.nlevels) .zero orders = .ok t),
        B₂.const (ConLeche.Name.ofLeanName (Rs s).name) = some (recrHead0 J .here s orders hok))) ∧
    Keeps B B₂ ((IndBlock.decls Is Cs Rs).map (·.name)) ∧ ∀ ci ∈ IndBlock.decls Is Cs Rs, DeclTyped E₂ B₂ ci

/-- **A relation of the steps for `Quot`.** -/
def QtT : QuotRel := fun {ζ} E B η qs B₂ =>
  let E₂ := E.snoc (.quot η)
  B.const (ConLeche.Name.ofLeanName ``Eq) = some (indHead (E.get η).block η 0) ∧
    qs.map (·.name) = [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind] ∧ Keeps B B₂ (qs.map (·.name)) ∧
    B₂.lit = (B.map (.step .refl)).lit ∧ B₂.proj = (B.map (.step .refl)).proj ∧
    ∀ q ∈ qs, DeclTyped E₂ B₂ (.quotInfo q) ∧ ∃ h : CHead (ζ.snoc .quot), B₂.const (ConLeche.Name.ofLeanName q.name) = some h ∧
      ∀ {ℓ : Nat} (ls : Fin h.nl → Level ℓ),
        Metalean.Frontend.quotTerm (.here : Head (ζ.snoc .quot) _) (E₂.get .here).eqHead (quotKindOf q.kind) (List.ofFn ls) = .ok (h.term ls)

/-! ## The condition on the source, computed -/

def plainB : Lean.Expr → Bool
  | .fvar _ | .mvar _ | .lit (.strVal _) => false
  | .sort u => LevelPlain u
  | .const _ us => us.all LevelPlain
  | .app f a => plainB f && plainB a
  | .lam _ t b _ | .forallE _ t b _ => plainB t && plainB b
  | .letE _ t v b _ => plainB t && plainB v && plainB b
  | .mdata _ e | .proj _ _ e => plainB e
  | .bvar _ | .lit (.natVal _) => true

theorem plainB_ok : ∀ {e : Lean.Expr}, plainB e = true → PlainExpr cfgR e
  | .fvar _, h | .mvar _, h | .lit (.strVal _), h => by cases h
  | .bvar _, _ => trivial
  | .lit (.natVal _), _ => rfl
  | .sort _, h => h
  | .const _ us, h => ⟨fun u hu => List.all_eq_true.mp h u hu, fun h => nomatch h⟩
  | .app _ _, h | .lam _ _ _ _, h | .forallE _ _ _ _, h => by
    have h := Bool.and_eq_true_iff.mp h
    exact ⟨plainB_ok h.1, plainB_ok h.2⟩
  | .letE _ _ _ _ _, h => by
    have h := Bool.and_eq_true_iff.mp h
    have h' := Bool.and_eq_true_iff.mp h.1
    exact ⟨plainB_ok h'.1, plainB_ok h'.2, plainB_ok h.2⟩
  | .mdata _ e, h => plainB_ok (e := e) h
  | .proj _ _ e, h => plainB_ok (e := e) h

def constsB (p : Lean.Name → Bool) : Lean.Expr → Bool
  | .const c _ => p c
  | .app f a => constsB p f && constsB p a
  | .lam _ t b _ | .forallE _ t b _ => constsB p t && constsB p b
  | .letE _ t v b _ => constsB p t && constsB p v && constsB p b
  | .mdata _ e => constsB p e
  | .proj S _ e => p S && constsB p e
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => true

theorem constsB_ok {p : Lean.Name → Bool} {q : Lean.Name → Prop} (hp : ∀ c, p c = true → q c) :
    ∀ {e : Lean.Expr}, constsB p e = true → ConstsIn q e
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ | .lit _, _ => trivial
  | .const c _, h => hp c h
  | .app _ _, h | .lam _ _ _ _, h | .forallE _ _ _ _, h => by
    have h := Bool.and_eq_true_iff.mp h
    exact ⟨constsB_ok hp h.1, constsB_ok hp h.2⟩
  | .letE _ _ _ _ _, h => by
    have h := Bool.and_eq_true_iff.mp h
    have h' := Bool.and_eq_true_iff.mp h.1
    exact ⟨constsB_ok hp h'.1, constsB_ok hp h'.2, constsB_ok hp h.2⟩
  | .mdata _ e, h => constsB_ok hp (e := e) h
  | .proj S _ e, h => by
    have h := Bool.and_eq_true_iff.mp h
    exact ⟨hp S h.1, constsB_ok hp h.2⟩

def readableB (P : List ConstantInfo) (e : Lean.Expr) : Bool := plainB e && constsB (fun c => (findDecl P c).isSome) e

theorem readableB_ok {P : List ConstantInfo} {e : Lean.Expr} (h : readableB P e = true) : Readable P e := by
  have h := Bool.and_eq_true_iff.mp h
  exact ⟨plainB_ok h.1, constsB_ok (fun c hc => by intro h0; rw [h0] at hc; cases hc) h.2⟩

/-- The shape in which Lean's kernel generates the type of a constructor and of a recursor, computed: the result of a constructor is the
inductive type at its own levels and at the parameters (`IndBlock.ctorType`); a recursor ends in a motive at the indices and the major
premise (`recrType`), its major premise is of the type (`recMajor`), and `recShape` reads its minor premises (`recIHs`). -/
def shpB (P : List ConstantInfo) : ConstantInfo → Bool
  | .ctorInfo v => match findDecl P v.induct, peelForalls (v.numParams + v.numFields) v.type with
    | some (.inductInfo i), some body =>
      let as := body.getAppArgs.toList
      exprEqL body.getAppFn (.const i.name (v.levelParams.map .param)) && as.length == v.numParams + i.numIndices &&
        (as.zip ((List.range v.numParams).reverse.map fun j => .bvar (j + v.numFields))).all fun p => exprEqL p.1 p.2
    | _, _ => false
  | .recInfo v =>
    let k := v.numParams + v.numMotives + v.numMinors + v.numIndices + 1
    let nfs := v.all.flatMap fun t => match findDecl P t with
      | some (.inductInfo i) => i.ctors.map fun c => match findDecl P c with | some (.ctorInfo cv) => cv.numFields | _ => 0
      | _ => List.nil
    (match peelForalls k v.type with
      | some body => (List.range v.numMotives).any fun s =>
        exprEqL body (Lean.mkAppN (.bvar (k - 1 - (v.numParams + s))) ((List.range (v.numIndices + 1)).reverse.map .bvar).toArray)
      | none => false) &&
    (match peelForalls (k - 1) v.type with
      | some (.forallE _ dom _ _) => match dom.getAppFn with | .const I _ => v.all.contains I && v.name == Lean.mkRecName I | _ => false
      | _ => false) &&
    (Erasure.recShape v.numParams v.numMotives v.type nfs).isSome
  | _ => true

/-- The relation on shapes of the test. -/
def ShpT : ShapeRel := fun P ci => shpB P ci = true

def quotShapeB (q : QuotVal) : Bool :=
  (q.name == ``Quot && q.kind matches .type && match Erasure.arityShape q.type with | some (k, _) => k == 2 | none => false) ||
    (q.name == ``Quot.mk && q.kind matches .ctor && (peelForalls 3 q.type).isSome) ||
    (q.name == ``Quot.lift && q.kind matches .lift && (peelForalls 6 q.type).isSome) ||
    (q.name == ``Quot.ind && q.kind matches .ind)

/-- `DeclOK`, computed, for the declarations of the test (no theorem and no opaque constant). -/
def declB (P : List ConstantInfo) : ConstantInfo → Bool
  | .axiomInfo v => !v.isUnsafe && readableB P v.type
  | .defnInfo v => v.safety matches .safe && v.all.contains v.name && readableB P v.type && readableB P v.value
  | .thmInfo _ | .opaqueInfo _ => false
  | .inductInfo v => !v.isUnsafe && v.numNested == 0 && readableB P v.type
  | .ctorInfo v => !v.isUnsafe && readableB P v.type && shpB P (.ctorInfo v)
  | .recInfo v => !v.isUnsafe && readableB P v.type && shpB P (.recInfo v)
  | .quotInfo q => readableB P q.type && quotShapeB q

def nodupB : List Lean.Name → Bool
  | [] => true
  | a :: l => !l.contains a && nodupB l

/-- **`SourceOK ShpT`, computed.** -/
def sourceB : List ConstantInfo → Bool
  | [] => true
  | ci :: P => (findDecl P ci.name).isNone && nodupB ci.levelParams && declB P ci && sourceB P

theorem nodupB_ok : ∀ {l : List Lean.Name}, nodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodupB_ok h.2⟩

theorem quotShapeB_ok {q : QuotVal} (h : quotShapeB q = true) : QuotShape q := by
  unfold quotShapeB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨h1, h2⟩
  · refine .inl ⟨h1, by revert h2; cases q.kind <;> simp, ?_⟩
    revert h3
    cases Erasure.arityShape q.type with
    | none => intro h; cases h
    | some p => intro h; exact ⟨p.2, by rw [← (beq_iff_eq.mp h : p.1 = 2)]⟩
  · exact .inr (.inl ⟨h1, by revert h2; cases q.kind <;> simp, h3⟩)
  · exact .inr (.inr (.inl ⟨h1, by revert h2; cases q.kind <;> simp, h3⟩))
  · exact .inr (.inr (.inr ⟨h1, by revert h2; cases q.kind <;> simp⟩))

theorem declB_ok {P : List ConstantInfo} : ∀ {ci : ConstantInfo}, declB P ci = true → DeclOK ShpT P ci
  | .axiomInfo v, h => by
    simp only [declB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1, readableB_ok h.2⟩
  | .defnInfo v, h => by
    simp only [declB, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
    exact ⟨by have := h.1.1.1; revert this; cases v.safety <;> simp, h.1.1.2, readableB_ok h.1.2, readableB_ok h.2⟩
  | .thmInfo _, h | .opaqueInfo _, h => by cases h
  | .inductInfo v, h => by
    simp only [declB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    exact ⟨h.1.1, h.1.2, readableB_ok h.2⟩
  | .ctorInfo v, h => by
    simp only [declB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1.1, readableB_ok h.1.2, h.2⟩
  | .recInfo v, h => by
    simp only [declB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1.1, readableB_ok h.1.2, h.2⟩
  | .quotInfo q, h => by
    simp only [declB, Bool.and_eq_true] at h
    exact ⟨readableB_ok h.1, quotShapeB_ok h.2⟩

theorem sourceB_ok : ∀ {P : List ConstantInfo}, sourceB P = true → SourceOK ShpT P
  | [], _ => trivial
  | ci :: P, h => by
    simp only [sourceB, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    exact ⟨h.1.1.1, nodupB_ok h.1.1.2, declB_ok h.1.2, sourceB_ok h.2⟩

/-! ## The operations -/

/-- No operation of the table of Lean's kernel is declared. -/
def NoOps (P : List ConstantInfo) : Prop :=
  (Pipeline.Spec.kernelOps.all fun op => (findDecl P op.name).isNone) = true ∧ findDecl P ``Nat.add = none

/-- **Hole 5 for programs without the operations on `Nat`.** -/
theorem opsLink_noOps : OpsLink NoOps := by
  intro P ζ E B h hP _
  refine ⟨fun c op hc {_ _} η _ hb => ?_, fun _ _ hb => absurd (prog_none hP h.2) hb⟩
  have h1 := List.find?_some hc
  have h2 := List.all_eq_true.mp h.1 op (List.mem_of_find?_eq_some hc)
  rw [beq_iff_eq] at h1
  rw [h1, Option.isNone_iff_eq_none] at h2
  rw [prog_none hP h2] at hb
  cases hb

end TypingLink
