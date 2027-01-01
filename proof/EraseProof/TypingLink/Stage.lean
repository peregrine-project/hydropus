import EraseProof.TypingLink.EnvConv
import EraseProof.TypingLink.Normal

/-!
# The stage of typing, from the acceptance of the kernel

The statement is `TypingStage`, the skeleton `typingStage_of_accept`, the holes `TrMofTrX`, `BlockLink`, `QuotLink`, `AxLink`, `OpsLink`,
`NatLink` (hypotheses of the skeleton) and its hypothesis `h₀` (the theorem of conleche-metalean). `runs_of_typedMain` is the class
theorem from the stage. The attacks on the statements are in `Attack.lean`.
-/

set_option autoImplicit false

namespace TypingLink

open Metalean (Sigs Sig Env Ctx Head ConstKind Expr Defeq EnvWF EntryWF Level Inductive IndSig Entry)

variable {ζ : Sigs}

/-! ## The source -/

open Lean (ConstantInfo AxiomVal DefinitionVal TheoremVal OpaqueVal InductiveVal ConstructorVal RecursorVal QuotVal)
open EraseProof (TrM ProgEnv Binds MBinding findDecl PlainExpr ConstsIn IndBlock BindsExt ConstTyped QuotShape quotKindOf)
open CLAccept (CBinds CHead TrX leanLv BindsCorrI extendBindsK)

/-- The settings under which `PlainExpr` forbids only free variables, metavariables and strings. -/
def cfgR : Erasure.ErasureConfig := { nat := .peano }

/-- **A term that both translations read**: no free variable, metavariable or string literal, and its constants are declared. -/
def Readable (P : List ConstantInfo) (e : Lean.Expr) : Prop := PlainExpr cfgR e ∧ ConstsIn (fun c => findDecl P c ≠ none) e

/-- A condition on the Lean form of a constructor or recursor over the older declarations. `ProgEnv` asks one of a block
(`IndBlock.ctorType`, `recrType`, `recMajor`, `minors`, `recIHs`, `indexVars`): the shape in which Lean's kernel generates the types.
`TypedStream` gives the types up to conversion only. Lean's kernel guarantees it; for one program a walk over the types checks it.
For `indexVars` the relation has to ask more than Lean's kernel does: an index of the constructor's result whose normal form is a field
variable is this variable (`.bvar`). `mk : (n : Nat) → V ((fun x => x) n)` violates `indexVars` if the block of the stream has the
index in normal form. -/
abbrev ShapeRel : Type := List ConstantInfo → ConstantInfo → Prop

/-- What con-leche does not see of a declaration (`CLB.conv` and `entryOf` drop it), and `ProgEnv` asks. `numNested = 0` is asked as
long as `IndBlock` has no nested types (`numNested_of_prog`). `Readable` is asked of every type: without it `BlockLink` is false
(`blockLink₀_false` in `Attack.lean`). -/
def DeclOK (Shp : ShapeRel) (P : List ConstantInfo) : ConstantInfo → Prop
  | .axiomInfo v => v.isUnsafe = false ∧ Readable P v.type
  | .defnInfo v => v.safety = .safe ∧ v.name ∈ v.all ∧ Readable P v.type ∧ Readable P v.value
  | .thmInfo v => v.all = [v.name] ∧ ConstsIn (· ≠ v.name) v.value ∧ Readable P v.type
  | .opaqueInfo v => v.isUnsafe = false ∧ v.all = [v.name] ∧ Readable P v.type ∧ Readable P v.value
  | .inductInfo v => v.isUnsafe = false ∧ v.numNested = 0 ∧ Readable P v.type
  | .ctorInfo v => v.isUnsafe = false ∧ Readable P v.type ∧ Shp P (.ctorInfo v)
  | .recInfo v => v.isUnsafe = false ∧ Readable P v.type ∧ Shp P (.recInfo v)
  | .quotInfo q => Readable P q.type ∧ QuotShape q

/-- **The condition on the source**, newest declaration first. It speaks of the declarations only. -/
def SourceOK (Shp : ShapeRel) : List ConstantInfo → Prop
  | [] => True
  | ci :: P => findDecl P ci.name = none ∧ ci.levelParams.Nodup ∧ DeclOK Shp P ci ∧ SourceOK Shp P

theorem SourceOK.append {Shp : ShapeRel} : ∀ {L P : List ConstantInfo}, SourceOK Shp (L ++ P) → SourceOK Shp P
  | [], _, h => h
  | _ :: _, _, h => SourceOK.append h.2.2.2

theorem SourceOK.nodup {Shp : ShapeRel} : ∀ {P : List ConstantInfo}, SourceOK Shp P → (P.map (·.name)).Nodup
  | [], _ => List.nodup_nil
  | _ :: _, h => List.nodup_cons.mpr ⟨EraseProof.not_mem_of_findDecl_none h.1, h.2.2.2.nodup⟩

theorem SourceOK.fresh {Shp : ShapeRel} : ∀ {L P : List ConstantInfo}, SourceOK Shp (L ++ P) → ∀ ci ∈ L, findDecl P ci.name = none
  | _ :: L, P, h, ci, hci => by
    rcases List.mem_cons.mp hci with rfl | hci
    · have h1 : findDecl (L ++ P) ci.name = none := h.1
      rw [EraseProof.findDecl_append] at h1
      exact (Option.or_eq_none_iff.mp h1).2
    · exact SourceOK.fresh h.2.2.2 ci hci

theorem SourceOK.levels {Shp : ShapeRel} : ∀ {L P : List ConstantInfo}, SourceOK Shp (L ++ P) → ∀ ci ∈ L, ci.levelParams.Nodup
  | _ :: _, _, h, ci, hci => by
    rcases List.mem_cons.mp hci with rfl | hci
    · exact h.2.1
    · exact SourceOK.levels h.2.2.2 ci hci

/-! ## The bindings of the two sides -/

/-- **The bindings of the two sides agree, both ways.** `BindsCorrI` goes from Lean's names to con-leche's only. -/
structure LinkB (E : Env ζ) (B : Binds ζ) (B' : CBinds ζ) : Prop extends BindsCorrI E B B' where
  dom : ∀ {c : Lean.Name} {h : CHead ζ}, B'.const (ConLeche.Name.ofLeanName c) = some h → B c ≠ none
  litR : ∀ {k : Nat} {h}, B'.lit (.natVal k) = some h → ∃ (η : Head ζ (.inductive EraseProof.natSig)) (o₀ o₁ : List Nat),
    B ``Nat = some (.ind η 0) ∧ B ``Nat.zero = some (.ctor η 0 0 o₀) ∧ B ``Nat.succ = some (.ctor η 0 1 o₁)
  projR : ∀ {S : Lean.Name} {h}, B'.proj (ConLeche.Name.ofLeanName S) = some h →
    B S = some (.ind h.η h.s) ∧ (E.get h.η).block = h.I
  quot : ∀ {c : Lean.Name} {η : Head ζ .quot} {k}, B c = some (.quot η k) →
    ∃ h : CHead ζ, B'.const (ConLeche.Name.ofLeanName c) = some h ∧ ∀ {ℓ : Nat} (ls : Fin h.nl → Level ℓ),
      Metalean.Frontend.quotTerm η (E.get η).eqHead k (List.ofFn ls) = .ok (h.term ls)

theorem LinkB.nil : LinkB Env.nil (fun _ => none) (CBinds.empty .nil) where
  const h := nomatch h
  lit _ h := nomatch h
  ind0 h := nomatch h
  ind h := nomatch h
  ctor h := nomatch h
  recr h := nomatch h
  dom h := nomatch h
  litR h := nomatch h
  projR h := nomatch h
  quot h := nomatch h

/-! ## The typed stream, read at Lean's declarations -/

/-- The relation of a step for a block: Metalean's block `I` for Lean's `Is`, `Cs`, `Rs`, and the binding after it
(`BlockTrC`, `BlockLits`, `NewInfos` of conleche-metalean, which is on Lean 4.38). -/
abbrev BlockRel : Type := ∀ {ζ : Sigs} {ι : IndSig}, Env ζ → CBinds ζ → Inductive ζ ι → List Lean.Name →
  (Is : Fin ι.nsorts → InductiveVal) → ((s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal) →
  (Fin ι.nsorts → RecursorVal) → CBinds (ζ.snoc (.inductive ι)) → Prop

/-- The relation of the four steps for `Quot` (`ReachT.quotType` … `quotInd`). -/
abbrev QuotRel : Type := ∀ {ζ : Sigs}, Env ζ → CBinds ζ → Head ζ (.inductive Metalean.Eq.sig) → List QuotVal →
  CBinds (ζ.snoc .quot) → Prop

/-- **The typed trace `ReachT` of conleche-metalean, read at Lean's declarations** (newest first): the same steps with the same typing
statements, a declaration being the con-leche form (`CLB.conv`) of a Lean one. The steps for blocks and `Quot` are parameters, as
their relations are not in this checkout. -/
inductive TStream (Blk : BlockRel) (Qt : QuotRel) : List ConstantInfo → {ζ : Sigs} → Env ζ → CBinds ζ → Prop
  | nil : TStream Blk Qt List.nil Env.nil (CBinds.empty .nil)
  | ax {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B' : CBinds ζ} {v : AxiomVal} {t : Expr ζ v.levelParams.length 0} {u} :
      TStream Blk Qt P E B' → TrX B' (leanLv v.levelParams) 0 0 (CLB.conv v.type) t → E[.nil] ⊢ t : .sort u →
      TStream Blk Qt (.axiomInfo v :: P) (E.snoc (.axiom t))
        (extendBindsK B' (ConLeche.Name.ofLeanName v.name) .axiom v.levelParams.length)
  | defn {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B' : CBinds ζ} {v : DefinitionVal} {t e : Expr ζ v.levelParams.length 0} {u} :
      TStream Blk Qt P E B' → TrX B' (leanLv v.levelParams) 0 0 (CLB.conv v.type) t →
      TrX B' (leanLv v.levelParams) 0 0 (CLB.conv v.value) e → E[.nil] ⊢ t : .sort u → E[.nil] ⊢ e : t →
      TStream Blk Qt (.defnInfo v :: P) (E.snoc (.def t e))
        (extendBindsK B' (ConLeche.Name.ofLeanName v.name) .def v.levelParams.length)
  | thm {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B' : CBinds ζ} {v : TheoremVal} {t e : Expr ζ v.levelParams.length 0} :
      TStream Blk Qt P E B' → TrX B' (leanLv v.levelParams) 0 0 (CLB.conv v.type) t →
      TrX B' (leanLv v.levelParams) 0 0 (CLB.conv v.value) e → E[.nil] ⊢ t : .prop → E[.nil] ⊢ e : t →
      TStream Blk Qt (.thmInfo v :: P) (E.snoc (.opaque t))
        (extendBindsK B' (ConLeche.Name.ofLeanName v.name) .opaque v.levelParams.length)
  | opaq {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B' : CBinds ζ} {v : OpaqueVal} {t e : Expr ζ v.levelParams.length 0} {u} :
      TStream Blk Qt P E B' → TrX B' (leanLv v.levelParams) 0 0 (CLB.conv v.type) t →
      TrX B' (leanLv v.levelParams) 0 0 (CLB.conv v.value) e → E[.nil] ⊢ t : .sort u → E[.nil] ⊢ e : t →
      TStream Blk Qt (.opaqueInfo v :: P) (E.snoc (.opaque t))
        (extendBindsK B' (ConLeche.Name.ofLeanName v.name) .opaque v.levelParams.length)
  | block {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B' : CBinds ζ} {ι : IndSig} {I : Inductive ζ ι} {lps : List Lean.Name}
      {Is : Fin ι.nsorts → InductiveVal} {Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal}
      {Rs : Fin ι.nsorts → RecursorVal} {B₂' : CBinds (ζ.snoc (.inductive ι))} :
      TStream Blk Qt P E B' → Blk E B' I lps Is Cs Rs B₂' → Metalean.InductiveWF E I →
      TStream Blk Qt (IndBlock.decls Is Cs Rs ++ P) (E.snoc (.inductive I)) B₂'
  | quot {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B' : CBinds ζ} {η : Head ζ (.inductive Metalean.Eq.sig)} {qs : List QuotVal}
      {B₂' : CBinds (ζ.snoc .quot)} :
      TStream Blk Qt P E B' → Qt E B' η qs B₂' → (E.get η).block = Metalean.Eq.block →
      TStream Blk Qt (qs.reverse.map .quotInfo ++ P) (E.snoc (.quot η)) B₂'
  /-- Literals of strings and byte arrays are bound (`LitStep`); those of `Nat` are as before. -/
  | lits {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B' B₂' : CBinds ζ} :
      TStream Blk Qt P E B' → B₂'.const = B'.const → B₂'.proj = B'.proj → (∀ k, B₂'.lit (.natVal k) = B'.lit (.natVal k)) →
      TStream Blk Qt P E B₂'

/-! ## The holes -/

/-- **Hole 1: the con-leche form of a readable term, typed, has a Lean form**, convertible to it. `trM_trX_ind` is the other
direction, and assumes the Lean form. -/
def TrMofTrX : Prop :=
  ∀ {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {B' : CBinds ζ}, ProgEnv P ζ E B → EnvWF E → LinkB E B B' →
    ∀ {lps : List Lean.Name} {e : Lean.Expr} {x T : Expr ζ lps.length 0}, Readable P e →
      TrX B' (leanLv lps) 0 0 (CLB.conv e) x → E[.nil] ⊢ x : T → ∃ t, TrM E B lps .nil List.nil e t ∧ E[.nil] ⊢ t ≡ x : T

/-- **Hole 2: a block of the stream is a block of `ProgEnv`.** -/
def BlockLink (Shp : ShapeRel) (Blk : BlockRel) : Prop :=
  ∀ {P : List ConstantInfo} {ζ : Sigs} {ι : IndSig} {E₁ E₂ : Env ζ} {B : Binds ζ} {B' : CBinds ζ} {I : Inductive ζ ι}
    {lps : List Lean.Name} {Is : Fin ι.nsorts → InductiveVal} {Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal}
    {Rs : Fin ι.nsorts → RecursorVal} {B₂' : CBinds (ζ.snoc (.inductive ι))},
    Blk E₁ B' I lps Is Cs Rs B₂' → SourceOK Shp (IndBlock.decls Is Cs Rs ++ P) → EnvConv E₁ E₂ → ProgEnv P ζ E₂ B →
    EnvWF (E₂.snoc (.inductive I)) → LinkB E₂ B B' →
    ∃ (B₂ : Binds (ζ.snoc (.inductive ι))) (orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat),
      BindsExt B B₂ ((IndBlock.decls Is Cs Rs).map (·.name)) ∧ IndBlock (E₂.snoc (.inductive I)) B₂ .here lps Is Cs Rs orders ∧
      (∀ ci ∈ IndBlock.decls Is Cs Rs, ConstTyped (E₂.snoc (.inductive I)) B₂ ci) ∧ LinkB (E₂.snoc (.inductive I)) B₂ B₂'

/-- **Hole 3: the declarations of `Quot`.** -/
def QuotLink (Shp : ShapeRel) (Qt : QuotRel) : Prop :=
  ∀ {P : List ConstantInfo} {ζ : Sigs} {E₁ E₂ : Env ζ} {B : Binds ζ} {B' : CBinds ζ} {η : Head ζ (.inductive Metalean.Eq.sig)}
    {qs : List QuotVal} {B₂' : CBinds (ζ.snoc .quot)},
    Qt E₁ B' η qs B₂' → SourceOK Shp (qs.reverse.map .quotInfo ++ P) → EnvConv E₁ E₂ → ProgEnv P ζ E₂ B →
    EnvWF (E₂.snoc (.quot η)) → LinkB E₂ B B' →
    ∃ B₂ : Binds (ζ.snoc .quot), B ``Eq = some (.ind η 0) ∧ qs.map (·.name) = [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind] ∧
      BindsExt B B₂ (qs.map (·.name)) ∧
      (∀ q ∈ qs, B₂ q.name = some (.quot .here (quotKindOf q.kind)) ∧ ConstTyped (E₂.snoc (.quot η)) B₂ (.quotInfo q) ∧ QuotShape q) ∧
      LinkB (E₂.snoc (.quot η)) B₂ B₂'

/-! ## The skeleton -/

/-- The bindings after a constant. -/
theorem linkB_const {E : Env ζ} {B : Binds ζ} {B' : CBinds ζ} (h : LinkB E B B') {c : Lean.Name} (hc : B c = none) {k : ConstKind}
    {nl : Nat} (ent : Entry ζ (.const k nl)) :
    LinkB (E.snoc ent) (B.wk.set c (.const (.here : Head (ζ.snoc (.const k nl)) _)))
      (extendBindsK B' (ConLeche.Name.ofLeanName c) k nl) where
  toBindsCorrI := CLAccept.bindsCorrI_K h.toBindsCorrI c ent
  dom {c' h'} hb := by
    by_cases hn : c' = c
    · subst hn; simp [Binds.set]
    · rw [EraseProof.set_wk_ne hn]
      have hne : ConLeche.Name.ofLeanName c' ≠ ConLeche.Name.ofLeanName c := fun h => hn (CLAccept.ofLeanName_injective h)
      simp only [extendBindsK, hne, ite_false, CBinds.map, Option.map_eq_some_iff] at hb
      obtain ⟨h₀, hb₀, -⟩ := hb
      simpa using h.dom hb₀
  litR {k' h'} hb := by
    simp only [extendBindsK, CBinds.map, Option.map_eq_some_iff] at hb
    obtain ⟨h₀, hb₀, -⟩ := hb
    obtain ⟨η, o₀, o₁, h1, h2, h3⟩ := h.litR hb₀
    have hne : ∀ {n : Lean.Name} {b}, B n = some b → n ≠ c := fun h e => by rw [e, hc] at h; cases h
    exact ⟨η.there, o₀, o₁, by rw [EraseProof.set_wk_ne (hne h1), h1]; rfl, by rw [EraseProof.set_wk_ne (hne h2), h2]; rfl,
      by rw [EraseProof.set_wk_ne (hne h3), h3]; rfl⟩
  projR {S h'} hb := by
    simp only [extendBindsK, CBinds.map, Option.map_eq_some_iff] at hb
    obtain ⟨h₀, hb₀, rfl⟩ := hb
    obtain ⟨h1, h2⟩ := h.projR hb₀
    have hn : S ≠ c := fun e => by rw [e, hc] at h1; cases h1
    refine ⟨by rw [EraseProof.set_wk_ne hn, h1]; rfl, ?_⟩
    show ((E.get h₀.η).map _).block = h₀.I.map _
    rw [block_map, h2]
  quot {c' η k'} hb := by
    have hn : c' ≠ c := fun e => by subst e; simp [Binds.set] at hb
    rw [EraseProof.set_wk_ne hn] at hb
    obtain ⟨η₀, hb₀, rfl⟩ := EraseProof.Binds.wk_quot_inv hb
    obtain ⟨h₀, h1, h2⟩ := h.quot hb₀
    have hne : ConLeche.Name.ofLeanName c' ≠ ConLeche.Name.ofLeanName c := fun h => hn (CLAccept.ofLeanName_injective h)
    refine ⟨h₀.map (.step .refl), by simp only [extendBindsK, hne, ite_false, CBinds.map, h1, Option.map_some], fun {ℓ} ls => ?_⟩
    show Metalean.Frontend.quotTerm (η₀.map EraseProof.wkS) ((E.snoc ent).get (η₀.map EraseProof.wkS)).eqHead k' _ = _
    rw [EraseProof.get_there_eqHead]
    refine (EraseProof.quotTerm_map EraseProof.wkS η₀ _ _ _).trans ?_
    exact congrArg (Except.map _) (h2 ls)

theorem prog_none {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} (h : ProgEnv P ζ E B) {c : Lean.Name} (hc : findDecl P c = none) :
    B c = none := by
  by_contra hn
  exact EraseProof.not_mem_of_findDecl_none hc (h.bound hn)

/-- **The skeleton: the typed stream gives `ProgEnv`**, over an environment with convertible entries. -/
theorem link {Shp : ShapeRel} {Blk : BlockRel} {Qt : QuotRel} (h₁ : TrMofTrX) (h₂ : BlockLink Shp Blk) (h₃ : QuotLink Shp Qt)
    {P : List ConstantInfo} {ζ : Sigs} {E₁ : Env ζ} {B' : CBinds ζ} (S : TStream Blk Qt P E₁ B') (hs : SourceOK Shp P) :
    ∃ (E₂ : Env ζ) (B : Binds ζ), EnvConv E₁ E₂ ∧ ProgEnv P ζ E₂ B ∧ EnvWF E₂ ∧ LinkB E₂ B B' := by
  induction S with
  | nil => exact ⟨_, _, .refl_nil, .nil, .nil, .nil⟩
  | @ax _ _ _ _ v t u _ hT ht ih =>
    obtain ⟨hf, hnd, ⟨hu, hrT⟩, hs⟩ := hs
    obtain ⟨E₂, B, hc, hP, hE, hL⟩ := ih hs
    obtain ⟨t', hT', hd⟩ := h₁ hP hE hL hrT hT (hc.defeq ht)
    exact ⟨_, _, hc.snoc (.ax hd.symm), .axiom hP hf hnd hu hT', .snoc hE (.axiom ⟨_, hd.trans hd.symm⟩), linkB_const hL (prog_none hP hf) _⟩
  | @defn _ _ _ _ v t e u _ hT hV ht he ih =>
    obtain ⟨hf, hnd, ⟨hsf, hall, hrT, hrV⟩, hs⟩ := hs
    obtain ⟨E₂, B, hc, hP, hE, hL⟩ := ih hs
    obtain ⟨t', hT', hd⟩ := h₁ hP hE hL hrT hT (hc.defeq ht)
    obtain ⟨e', hV', hde⟩ := h₁ hP hE hL hrV hV (hc.defeq he)
    exact ⟨_, _, hc.snoc (.defn hd.symm hde.symm), .defn hP hf hnd hsf hall hT' hV',
      .snoc hE (.def ⟨_, hd.trans hd.symm⟩ (.defeqDF hd.symm (hde.trans hde.symm))), linkB_const hL (prog_none hP hf) _⟩
  | @thm _ _ _ _ v t e _ hT hV ht he ih =>
    obtain ⟨hf, hnd, ⟨hall, hself, hrT⟩, hs⟩ := hs
    obtain ⟨E₂, B, hc, hP, hE, hL⟩ := ih hs
    obtain ⟨t', hT', hd⟩ := h₁ hP hE hL hrT hT (hc.defeq ht)
    exact ⟨_, _, hc.snoc (.opaq hd.symm), .thm hP hf hnd hall hself hT' (hd.trans hd.symm),
      .snoc hE (.opaque (.defeqDF hd.symm (hc.defeq he)) ⟨_, hd.trans hd.symm⟩), linkB_const hL (prog_none hP hf) _⟩
  | @opaq _ _ _ _ v t e u _ hT hV ht he ih =>
    obtain ⟨hf, hnd, ⟨hu, hall, hrT, hrV⟩, hs⟩ := hs
    obtain ⟨E₂, B, hc, hP, hE, hL⟩ := ih hs
    obtain ⟨t', hT', hd⟩ := h₁ hP hE hL hrT hT (hc.defeq ht)
    obtain ⟨e', hV', hde⟩ := h₁ hP hE hL hrV hV (hc.defeq he)
    have he' := Defeq.defeqDF hd.symm (hde.trans hde.symm)
    exact ⟨_, _, hc.snoc (.opaq hd.symm), .opaque hP hf hnd hu hall hT' hV' he', .snoc hE (.opaque he' ⟨_, hd.trans hd.symm⟩),
      linkB_const hL (prog_none hP hf) _⟩
  | block _ hB hI ih =>
    obtain ⟨E₂, B, hc, hP, hE, hL⟩ := ih hs.append
    have hE' := EnvWF.snoc hE (.inductive (inductiveWF_conv hc hI))
    obtain ⟨B₂, o, h4, h5, h6, h7⟩ := h₂ hB hs hc hP hE' hL
    exact ⟨_, B₂, hc.snoc (.block _), .induct hP (by have := hs.nodup; rw [List.map_append] at this; exact this.of_append_left)
      hs.fresh hs.levels h4 h5 h6, hE', h7⟩
  | quot _ hQ hb ih =>
    obtain ⟨E₂, B, hc, hP, hE, hL⟩ := ih hs.append
    have hE' := EnvWF.snoc hE (.quot ((hc.block _).symm.trans hb))
    obtain ⟨B₂, h4, h5, h6, h7, h8⟩ := h₃ hQ hs hc hP hE' hL
    exact ⟨_, B₂, hc.snoc (.quot _), .quot hP h4 h5 (fun q hq => hs.fresh (.quotInfo q) (List.mem_map_of_mem (List.mem_reverse.mpr hq)))
      (fun q hq => hs.levels (.quotInfo q) (List.mem_map_of_mem (List.mem_reverse.mpr hq))) h6 h7, hE', h8⟩
  | lits _ e₁ e₂ e₃ ih =>
    obtain ⟨E₂, B, hc, hP, hE, hL⟩ := ih hs
    refine ⟨E₂, B, hc, hP, hE, ?_⟩
    exact {
      const := fun h => by rw [e₁]; exact hL.const h
      lit := fun k h1 h2 h3 => by rw [e₃]; exact hL.lit k h1 h2 h3
      ind0 := fun h hp hi => by rw [e₁]; exact hL.ind0 h hp hi
      ind := fun h => by rw [e₁]; exact hL.ind h
      ctor := fun h => by rw [e₁]; exact hL.ctor h
      recr := fun h => by rw [e₁]; exact hL.recr h
      dom := fun h => by rw [e₁] at h; exact hL.dom h
      litR := fun h => by rw [e₃] at h; exact hL.litR h
      projR := fun h => by rw [e₂] at h; exact hL.projR h
      quot := fun h => by rw [e₁]; exact hL.quot h }

/-! ## The premises of the class theorem -/

open NaturalModel.E4.Gen.Mach (StdEnv OpsSound stdShapeB stdEnv_of)
open NaturalModel.Tower.Cmp (AxOK)
open EraseProof.Test.NVL (nSig mN)

/-- **Hole 4: the axioms of the source are justified**, `Ax` being a condition on the declarations. The acceptance does not give it:
con-leche takes `axiom bad : False` like any other axiom. -/
def AxLink (Ax : List ConstantInfo → Prop) : Prop :=
  ∀ {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ}, Ax P → ProgEnv P ζ E B → EnvWF E → AxOK E

/-- **Hole 5: the operations on `Nat` compute**, `Ops` being a condition on the declarations. `TypedStream` does not say it;
the state of the pass does (`PState.ops : NatOpB`, on literals). -/
def OpsLink (Ops : List ConstantInfo → Prop) : Prop :=
  ∀ {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ}, Ops P → ProgEnv P ζ E B → EnvWF E → OpsSound E B

/-- The main term `e : Nat` as the last definition of the stream: con-leche checks it there. -/
def mainDefn (c : Lean.Name) (e : Lean.Expr) : DefinitionVal :=
  { name := c, levelParams := List.nil, type := .const ``Nat List.nil, value := e, hints := .abbrev, safety := .safe, all := [c] }

/-- What the class theorem takes from a typed environment (`KernelNatStd.typed`; `runs_of_acceptAllM_std` uses nothing else of it). -/
def TypedMain (P : List ConstantInfo) (e : Lean.Expr) : Prop :=
  ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (t : Expr ζ 0 0),
    StdEnv P E B ηN ∧ TrM E B List.nil .nil List.nil e t ∧ E[.nil] ⊢ t : mN ηN

/-- `Nat` is declared as in Lean's prelude. `stdShapeB` looks at its type only. -/
structure NatShape (P : List ConstantInfo) : Prop where
  std : stdShapeB P = true
  ctors : NaturalModel.E4.Gen.Mach.natCtorsB P = true
  ind : ∃ v, findDecl P ``Nat = some (.inductInfo v) ∧ v.all = [``Nat] ∧ v.ctors = [``Nat.zero, ``Nat.succ] ∧
    v.levelParams = List.nil ∧ v.numParams = 0 ∧ v.numIndices = 0
  zero : ∃ v, findDecl P ``Nat.zero = some (.ctorInfo v) ∧ v.type = .const ``Nat List.nil ∧ v.numFields = 0
  succ : ∃ v n bi, findDecl P ``Nat.succ = some (.ctorInfo v) ∧ v.numFields = 1 ∧
    v.type = .forallE n (.const ``Nat List.nil) (.const ``Nat List.nil) bi

/-- `NatShape` reads the declarations by lookup only. -/
theorem NatShape.normal {P : List ConstantInfo} (h : NatShape P) (hf : findDecl (normal P) = findDecl P) : NatShape (normal P) where
  std := by have := h.std; unfold NaturalModel.E4.Gen.Mach.stdShapeB NaturalModel.E4.Gen.Mach.natSortB
              NaturalModel.E4.Gen.Mach.quotDeclB at *; rw [hf]; exact this
  ctors := by have := h.ctors; unfold NaturalModel.E4.Gen.Mach.natCtorsB at *; rw [hf]; exact this
  ind := by rw [hf]; exact h.ind
  zero := by rw [hf]; exact h.zero
  succ := by rw [hf]; exact h.succ

/-- **The stage of typing.** `Acc Q`: con-leche accepts the declarations `Q` (newest first), and `checkNest` succeeds. `SourceOK` is a
premise. The conclusion is about `P`, the declarations without the main term `e`, which con-leche
checks as the last definition. `ProgEnv` has the declarations of a block in one order only, and an export need not have it
(`natural_order_untyped` in `Attack.lean`); so the conditions on the source and the conclusion are about `normal P`, and the acceptance
is about `P`. `normal P` has the declarations of `P` (first premise), hence the same lookup (`findDecl_normal`) and the same order of the
constants (`youngP_normal`). -/
def TypingStage (Shp : ShapeRel) (Acc Ax Ops : List ConstantInfo → Prop) : Prop :=
  ∀ (P : List ConstantInfo) (c : Lean.Name) (e : Lean.Expr), (normal P).Perm P → SourceOK Shp (.defnInfo (mainDefn c e) :: normal P) →
    NatShape P → Ax (normal P) → Ops (normal P) → Acc (.defnInfo (mainDefn c e) :: P) → TypedMain (normal P) e

/-- What `accept_typed_nestEnv` gives, read at Lean's declarations, every block in the order of `ProgEnv`. -/
def Typed (Blk : BlockRel) (Qt : QuotRel) (P : List ConstantInfo) : Prop :=
  ∃ (ζ : Sigs) (E : Env ζ) (B' : CBinds ζ), EnvWF E ∧ TStream Blk Qt (normal P) E B'

/-- **Hole 6: `Nat` is bound to a block with the signature of `Nat`.** It speaks of our side only. The binding of the numerals does not
give it: `TypedStream` says that a bound numeral is right (`BlockLits`), not that the numerals are bound. -/
def NatLink : Prop :=
  ∀ {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ}, ProgEnv P ζ E B → EnvWF E → NatShape P →
    ∃ ηN : Head ζ (.inductive nSig), B ``Nat = some (.ind ηN 0)

/-- The last definition of a stream. -/
theorem TStream.defn_inv {Blk : BlockRel} {Qt : QuotRel} {Q : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B' : CBinds ζ}
    (S : TStream Blk Qt Q E B') (hE : EnvWF E) {v : DefinitionVal} {P : List ConstantInfo} (hQ : Q = .defnInfo v :: P) :
    ∃ (ζ₀ : Sigs) (E₀ : Env ζ₀) (B₀ : CBinds ζ₀) (t e : Expr ζ₀ v.levelParams.length 0), EnvWF E₀ ∧ TStream Blk Qt P E₀ B₀ ∧
      TrX B₀ (leanLv v.levelParams) 0 0 (CLB.conv v.type) t ∧ TrX B₀ (leanLv v.levelParams) 0 0 (CLB.conv v.value) e ∧
      E₀[.nil] ⊢ e : t := by
  induction S with
  | nil => cases hQ
  | ax | thm | opaq => cases hQ
  | defn S hT hV _ he => cases hQ; exact ⟨_, _, _, _, _, Metalean.StructSemantics.envWF_of_snoc hE, S, hT, hV, he⟩
  | @block _ _ _ _ ι _ _ Is Cs Rs _ _ _ _ ih =>
    refine ih (Metalean.StructSemantics.envWF_of_snoc hE) ?_
    cases hD : IndBlock.decls Is Cs Rs with
    | nil => rw [hD] at hQ; exact hQ
    | cons d L =>
      rw [hD] at hQ
      have h1 : d ∈ IndBlock.decls Is Cs Rs := by rw [hD]; exact List.mem_cons_self
      cases hQ
      rcases EraseProof.IndBlock.mem_decls h1 with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  | @quot _ _ _ _ _ qs _ _ _ _ ih =>
    refine ih (Metalean.StructSemantics.envWF_of_snoc hE) ?_
    cases hD : qs.reverse with
    | nil => rw [hD] at hQ; exact hQ
    | cons q L => rw [hD] at hQ; cases hQ
  | lits _ _ _ _ ih => exact ih hE hQ

/-- The con-leche form of the type `Nat`. -/
theorem trX_nat {B' : CBinds ζ} {ηN : Head ζ (.inductive nSig)} {c : CLAccept.CName}
    (hb : B'.const c = some (CLAccept.indHead0 ηN 0 rfl rfl)) {L : CLAccept.LvCtx} {d n : Nat} {us : List CLAccept.CLevel}
    {t : Expr ζ L.ℓ n} (hT : TrX B' L d n (.const c us) t) : t = mN ηN := by
  cases hT with
  | const _ hb' _ =>
    cases hb.symm.trans hb'
    refine (CLAccept.indNode0_wkClosed (ι := nSig) ηN 0 rfl rfl _ _).trans ?_
    unfold CLAccept.indNode0 mN
    congr 1
    funext i; exact i.elim0

/-- **The stage from the holes.** -/
theorem typingStage {Shp : ShapeRel} {Blk : BlockRel} {Qt : QuotRel} {Ax Ops : List ConstantInfo → Prop} (h₁ : TrMofTrX)
    (h₂ : BlockLink Shp Blk) (h₃ : QuotLink Shp Qt) (h₄ : AxLink Ax) (h₅ : OpsLink Ops) (h₆ : NatLink) :
    TypingStage Shp (Typed Blk Qt) Ax Ops := by
  intro P c e hp hs hstd hax hops ⟨ζ', E', B'', hwf, S⟩
  have hf := findDecl_normal hp hs.2.2.2.nodup
  have hc : findDecl P c = none := by rw [← hf]; exact hs.1
  rw [normal_defn (d := mainDefn c e) hc] at S
  have hstd := hstd.normal hf
  obtain ⟨ζ, E₁, B', t, x, hE₁, S₁, hT, hV, hx⟩ := S.defn_inv hwf rfl
  obtain ⟨E₂, B, hc, hP, hE, hL⟩ := link h₁ h₂ h₃ S₁ hs.2.2.2
  obtain ⟨ηN, hN⟩ := h₆ hP hE hstd
  obtain ⟨t', ht', hd⟩ := h₁ hP hE hL hs.2.2.1.2.2.2 hV (hc.defeq hx)
  refine ⟨ζ, E₂, B, ηN, t', stdEnv_of hstd.std hP hE hN (h₄ hax hP hE) (h₅ hops hP hE), ht', ?_⟩
  have h7 : t = mN ηN := trX_nat (hL.ind0 hN rfl rfl) hT
  exact h7 ▸ hd.trans hd.symm

/-- **The stage for an acceptance**, from the theorem of conleche-metalean (`accept_typed_nestEnv`), whose hypothesis `Acc` is. -/
theorem typingStage_of_accept {Shp : ShapeRel} {Acc : List ConstantInfo → Prop} {Blk : BlockRel} {Qt : QuotRel}
    {Ax Ops : List ConstantInfo → Prop} (h₀ : ∀ Q, Acc Q → Typed Blk Qt Q) (h₁ : TrMofTrX) (h₂ : BlockLink Shp Blk)
    (h₃ : QuotLink Shp Qt) (h₄ : AxLink Ax) (h₅ : OpsLink Ops) (h₆ : NatLink) : TypingStage Shp Acc Ax Ops :=
  fun P c e hp a b d f g => typingStage h₁ h₂ h₃ h₄ h₅ h₆ P c e hp a b d f (h₀ _ g)

/-! ## The class theorem from the stage -/

section Class
open NaturalModel.E4.Gen.Mach NaturalModel.E4.Gen NaturalModel.E4 AsmNat Erasure
open NaturalModel.Tower.Cmp (towerModels_of_axOK)

universe u

/-- The constant `c` is newer than `Nat.add`, read off the positions in the program. -/
def youngP (P : List ConstantInfo) (c : Lean.Name) : Bool :=
  match posP P c, posP P ``Nat.add with
  | some a, some b => decide (a < b)
  | _, _ => false

/-- The comparison with `Nat.add` depends on the order only. -/
theorem young_congr {f g : Lean.Name → Option ℕ} (h : SameOrd f g) (c : Lean.Name) :
    (match f c, f ``Nat.add with | some a, some b => decide (a < b) | _, _ => false) =
      match g c, g ``Nat.add with | some a, some b => decide (a < b) | _, _ => false := by
  obtain ⟨s, o⟩ := h
  have s1 := s c
  have s2 := s ``Nat.add
  have o := o c ``Nat.add
  revert s1 s2 o
  generalize f c = x
  generalize f ``Nat.add = y
  generalize g c = x'
  generalize g ``Nat.add = y'
  intro s1 s2 o
  cases x <;> cases x' <;> cases y <;> cases y' <;>
    first
    | rfl
    | exact absurd s1 Bool.false_ne_true
    | exact absurd s1.symm Bool.false_ne_true
    | exact absurd s2 Bool.false_ne_true
    | exact absurd s2.symm Bool.false_ne_true
    | exact decide_eq_decide.2 (o _ _ _ _ rfl rfl rfl rfl)

theorem youngB_eq_youngP {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} (h : ProgEnv P ζ E B) : youngB B = youngP P := by
  funext c
  rw [youngB_pos]
  exact young_congr (sameOrd h) c

/-- **The order of `normal` does not change what the check of the ages reads.** -/
theorem youngP_normal {P : List ConstantInfo} (h : (normal P).Perm P) (hn : ((normal P).map (·.name)).Nodup) :
    youngP (normal P) = youngP P :=
  funext fun c => young_congr (sameOrd_normal h hn) c

/-- What stays computed of the class: nothing in it is a typed environment. -/
def classRun (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) :
    Except String (GlobalDeclarations × LBTerm) :=
  if natCtorsB P then if (findDecl P ``Nat.add).isSome then
    match acceptRunM (youngP P) P view cfg e with
    | .error m => .error m
    | .ok o => .ok o.1
  else .error "Nat.add" else .error "constructors of Nat"

/-- **`runs_of_acceptAllM_std` with the stage of typing in place of the generated environment.** -/
theorem runs_of_typedMain {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {P : List ConstantInfo}
    {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr} {lenv : GlobalDeclarations} {tb : LBTerm} (hT : TypedMain P e)
    (h : classRun P view cfg e = .ok (lenv, tb)) :
    (∃ decls, runM view cfg e = some (decls, lenv, tb)) ∧ ∃ n : ℕ, EvM lenv tb (enc n) ∧ KernelNatStd.{u} P e n := by
  unfold classRun at h
  split at h
  case isFalse => cases h
  rename_i hct
  split at h
  case isFalse => cases h
  rename_i had
  split at h
  · cases h
  rename_i o _
  simp only [Except.ok.injEq] at h
  obtain ⟨o, ho⟩ := o
  subst h
  obtain ⟨decls, ds, lu, ub, S₀, sws, hrun, hsub, EU, hub, hcl, h3, h4, h5⟩ := ho
  have key : ∀ {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)}, StdEnv P E B ηN →
      ∀ {t : Expr ζ 0 0}, TrM E B .nil .nil .nil e t → E[.nil] ⊢ t : mN ηN →
      ∃ n : ℕ, EvM lenv tb (enc n) ∧
        (∀ j : ℕ, E[.nil] ⊢ t ≡ EraseProof.natLitM ηN j : mN ηN → j = n) ∧ (∀ j : ℕ, ProvEq E ηN t j → j = n) ∧
          ∃ N : NaturalModel.Tower.Cmp.SetModelOf.{u} E, N.val t = N.val (EraseProof.natLitM ηN n) := by
    intro ζ E B ηN S' t ht hty
    have had' : (B ``Nat.add).isSome = true := by
      obtain ⟨ci, hf⟩ := Option.isSome_iff_exists.mp had
      obtain ⟨b, hb, -⟩ := S'.prog.lookup S'.wf hf
      rw [hb]; rfl
    exact program_value_model hm hi EU S'.prog S'.wf S'.eq (towerModels_of_axOK hm hi S'.ax S'.wf) S'.nat S'.block hct S'.ops had' hsub h3 h4 ht hty hub hcl
      (youngB_eq_youngP S'.prog ▸ h5)
  obtain ⟨ζ, E, B, ηN, t, S, ht, hty⟩ := hT
  obtain ⟨n, hn, -⟩ := key S ht hty
  refine ⟨⟨decls, hrun⟩, n, hn, ⟨ζ, E, B, ηN, t, S, ht, hty⟩, fun {ζ E B ηN} S' j hj => ?_, fun {ζ E B ηN} S' {t} ht hty => ?_⟩
  · obtain ⟨t, ht, hty, hj⟩ := hj
    obtain ⟨n', hn', h6, h7, -⟩ := key S' ht hty
    obtain rfl : n' = n := enc_injective (AsmNat.LBEvalD.deterministic hn'.toD hn.toD)
    exact hj.elim (h6 j) (h7 j)
  · obtain ⟨n', hn', -, -, h8⟩ := key S' ht hty
    obtain rfl : n' = n := enc_injective (AsmNat.LBEvalD.deterministic hn'.toD hn.toD)
    exact h8

end Class

end TypingLink

