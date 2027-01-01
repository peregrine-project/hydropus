import NaturalModel.Er.Gen.AccRen
import NaturalModel.Er.Gen.AccMod
import NaturalModel.Er.Gen.InClass
import EraseProof.Core.StepsCtor
import EraseProof.Core.CollectSpec

/-!
# The state of the traversal, for the theorem that a run is accepted

`Setting` lists the facts on the declarations of a run that the proof reads; `AccMain` proves them from the environment of the
program and from the class. `StOK` is the invariant of the state: what is declared belongs to something registered, the declared
bodies are closed and are those of the model (`srcBody`), and the walk accepts the body of a registered constant without a
pre-definition in every later list of declarations. `Ext` says how the state grows. `register_ok` is the step of
`register_inductive`, `register_block` that of a definition or of a block of recursive definitions.

The invariant without the converse direction (`entries`) is false.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open EraseProof.StateLemmas (find?_ext kername_eq_of_beq kername_beq_self)
open NaturalModel.Struct3.Anon (an)

variable (decls : List ConstantInfo) (S : List At) (view : EnvView) (cfg : ErasureConfig)

/-- The walk at a pattern `p` of the level parameters `lps`. -/
abbrev wAt (lenv : GlobalDeclarations) (lps : List Name) (p : List Bool) : WCtx := ⟨decls, lenv, S, lps, p, none⟩

/-- The walk through a source at a pattern: it reads no declarations of λ□ and no list `S`. -/
abbrev sAt (lps : List Name) (p : List Bool) : WCtx := ⟨decls, .nil, .nil, lps, p, none⟩

/-- The constants of a node: `own` has those that the traversal may declare there, `mem` the members of the block of recursive
definitions that is erased. The traversal gives a member a free variable, and declares it after the block. -/
structure Scp where
  own : Name → Prop
  mem : List Name

/-- All constants of a node. -/
def Scp.all (Sc : Scp) (c : Name) : Prop := Sc.own c ∨ c ∈ Sc.mem

/-- The set `own` is closed under the terms that the eraser reads for definitions, and under blocks. -/
def Scoped (Sc : Scp) : Prop := ∀ c d, Sc.own c → findConst decls c = some (.defnInfo d) →
  ConstsIn Sc.own (valOf view cfg d) ∧ ∀ m ∈ blockOf view cfg d, Sc.own m

/-- The kept constants are in `S`; the other entries are inductive types. -/
def InS (as : List At) : Prop := ∀ a ∈ as, (∃ iv, findConst decls a.1 = some (.inductInfo iv)) ∨ a ∈ S

/-- **What the proof reads of the declarations, the configuration and the class.** -/
structure Setting : Prop where
  nat : cfg.nat = .peano
  ext : cfg.extern = .preferLogical
  irr : cfg.remove_irrel_constr_args = false
  inj : KernameInj decls
  bn : BlockNamesInj decls
  closed : ClosedDecls decls
  /-- `Nat` is an inductive type with its two constructors. -/
  natInd : ∃ iv, findConst decls ``Nat = some (.inductInfo iv)
  natCtors : Steps.NatCtorNames decls
  /-- The members of a block have the same block. -/
  all : ∀ {T iv}, findConst decls T = some (.inductInfo iv) → iv.all.Nodup ∧ T ∈ iv.all ∧
    ∀ n ∈ iv.all, ∀ iv', findConst decls n = some (.inductInfo iv') → iv'.all = iv.all ∧ iv'.numParams = iv.numParams
  ctor : ∀ {T iv}, findConst decls T = some (.inductInfo iv) → ∀ {k c cv}, iv.ctors[k]? = some c →
    findConst decls c = some (.ctorInfo cv) → cv.cidx = k ∧ cv.numParams = iv.numParams ∧ cv.induct = T
  ctorOf : ∀ {c cv iv}, findConst decls c = some (.ctorInfo cv) → findConst decls cv.induct = some (.inductInfo iv) →
    iv.ctors[cv.cidx]? = some c
  /-- A definition without a pre-definition is in no block. -/
  single : ∀ {c d}, findConst decls c = some (.defnInfo d) → preDef? view cfg (.defnInfo d) = none → d.all = d.name :: .nil
  /-- The members of a block of recursive definitions have the same block, and each has a pre-definition. -/
  block : ∀ {c d e}, findConst decls c = some (.defnInfo d) → preDef? view cfg (.defnInfo d) = some e → d.all.Nodup ∧ c ∈ d.all ∧
    ∀ m ∈ d.all, ∃ dm em, findConst decls m = some (.defnInfo dm) ∧ dm.all = d.all ∧ preDef? view cfg (.defnInfo dm) = some em
  /-- The terms that the eraser reads have no free variables. -/
  valFV : ∀ {c d}, findConst decls c = some (.defnInfo d) → FVarsIn (fun _ => False) (valOf view cfg d)
  /-- Below a definition or a block there is a closed set without it. -/
  scope : ∀ {c d}, findConst decls c = some (.defnInfo d) → ∃ own, Scoped decls view cfg ⟨own, blockOf view cfg d⟩ ∧ ¬ own c ∧
    ∀ m dm, m = c ∨ m ∈ blockOf view cfg d → findConst decls m = some (.defnInfo dm) →
      ¬ own m ∧ ConstsIn (Scp.all ⟨own, blockOf view cfg d⟩) (valOf view cfg dm)
  /-- `S` has the kept constants of the terms of its constants, and the walk through the source accepts these terms. -/
  src : ∀ c p, (c, p) ∈ S → ∃ d as, findConst decls c = some (.defnInfo d) ∧ p.length = d.levelParams.length ∧
    srcOK (sAt decls d.levelParams p) travFuel true .nil 0 (valOf view cfg d) = .ok as ∧ InS decls S as ∧
    ∀ m ∈ blockOf view cfg d, ∃ p', (m, p') ∈ S

/-! ## The invariant -/

/-- What `l` declares is found in `lenv`. -/
def Later (l lenv : GlobalDeclarations) : Prop :=
  ∀ kn d, l.find? (·.1 == kn) = some d → lenv.find? (·.1 == kn) = some d

theorem Later.refl (l : GlobalDeclarations) : Later l l := fun _ _ h => h

theorem Later.trans {l₁ l₂ l₃ : GlobalDeclarations} (h : Later l₁ l₂) (h' : Later l₂ l₃) : Later l₁ l₃ :=
  fun kn d hd => h' kn d (h kn d hd)

theorem Later.cons {l : GlobalDeclarations} {d : Kername × GlobalDecl} (h : l.find? (·.1 == d.1) = none) : Later l (d :: l) := by
  intro kn x hx
  refine find?_ext ⟨[d], rfl, ?_⟩ hx
  intro kn' hk
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk
  rw [hk]; exact h

/-- The entries `as` are registered, but maybe not the members `mem` of the block that is erased. -/
def Reg (mem : List Name) (st : ErasureState) (as : List At) : Prop :=
  ∀ a ∈ as, (st.inductives[a.1]?).isSome = true ∨ a.1 ∈ mem ∨ (st.constants[a.1]?).isSome = true

/-- The declared block of `iv`, with the data that an evaluation reads. -/
def HasBlock (l : GlobalDeclarations) (iv : InductiveVal) : Prop :=
  ∃ bodies, l.find? (·.1 == mutualBlockKername iv.all) =
      some (mutualBlockKername iv.all, .inductiveDecl { npars := iv.numParams, bodies }) ∧
    List.Forall₂ (RegisterInd.BodyOK ⟨decls, fun _ => false, fun _ => none⟩) iv.all.zipIdx bodies

/-- The block of `iv` is declared, in every later list of declarations. -/
def Declared (l : GlobalDeclarations) (iv : InductiveVal) : Prop :=
  ∀ lenv, Later l lenv → ∀ prop, Src.ind (sAt decls .nil .nil) iv prop = .ok () → (wAt decls S lenv .nil .nil).declB iv prop = true

/-- All fields are kept. -/
def KeepAll (iv : InductiveVal) (masks : InductiveArgMasks) : Prop :=
  KeepMasks ⟨decls, fun _ => false, fun _ => none⟩ iv masks

/-- **The invariant of the state.** -/
structure StOK (st : ErasureState) : Prop where
  /-- A registered inductive type has its name, all fields are kept, its block is registered and declared. -/
  ind : ∀ (T : Name) (r : InductiveId × InductiveArgMasks), st.inductives[T]? = some r → ∃ iv, findConst decls T = some (.inductInfo iv) ∧ r.1 = WCtx.iid iv ∧
    KeepAll decls iv r.2 ∧ (∀ n ∈ iv.all, (st.inductives[n]?).isSome = true) ∧ Declared decls S st.gdecls iv
  /-- A registered constant is a definition with a declared body, that of the model, and its block is registered. At each pattern
  of `S` the walk accepts the body, if the definition has no pre-definition. -/
  cst : ∀ (c : Name) (kn : Kername), st.constants[c]? = some kn → kn = toKername c ∧ ∃ d b, findConst decls c = some (.defnInfo d) ∧
    st.gdecls.find? (·.1 == kn) = some (kn, .constantDecl ⟨some b⟩) ∧ an b = srcBody view cfg decls d ∧
    (∀ m ∈ blockOf view cfg d, (st.constants[m]?).isSome = true) ∧ ∀ p, (c, p) ∈ S →
      (∃ as, srcOK (sAt decls d.levelParams p) travFuel true .nil 0 (valOf view cfg d) = .ok as ∧ Reg .nil st as) ∧
      (preDef? view cfg (.defnInfo d) = none →
        ∀ lenv, Later st.gdecls lenv → walk (wAt decls S lenv d.levelParams p) travFuel .nil .nil 0 d.value b = true)
  /-- What is declared belongs to something registered. -/
  entries : ∀ d ∈ st.gdecls, (∃ c : Name, st.constants[c]? = some d.1) ∨
    ∃ (T : Name) (r : InductiveId × InductiveArgMasks), st.inductives[T]? = some r ∧ d.1 = r.1.mutualBlockName
  /-- The declared bodies are closed. -/
  bodies : ∀ kn b, (kn, GlobalDecl.constantDecl ⟨some b⟩) ∈ st.gdecls → closedn 0 b = true ∧ ∀ x, hasFVar x b = false
  /-- The block of a registered inductive type is declared with the data of the source. -/
  blk : ∀ (T : Name) (iv : InductiveVal), (st.inductives[T]?).isSome = true → findConst decls T = some (.inductInfo iv) →
    HasBlock decls st.gdecls iv

theorem StOK.empty : StOK decls S view cfg {} where
  blk T iv h := by simp at h
  ind T r h := by simp at h
  cst c kn h := by simp at h
  entries d h := nomatch h
  bodies kn b h := nomatch h

/-- **How the state grows.** New constants are in `Sc.own`. -/
structure Ext (Sc : Scp) (st st' : ErasureState) : Prop where
  later : Later st.gdecls st'.gdecls
  cst : ∀ (c : Name) (kn : Kername), st.constants[c]? = some kn → st'.constants[c]? = some kn
  ind : ∀ (T : Name) (r : InductiveId × InductiveArgMasks), st.inductives[T]? = some r → st'.inductives[T]? = some r
  new : ∀ (c : Name) (kn : Kername), st'.constants[c]? = some kn → st.constants[c]? = none → Sc.own c

variable {decls S view cfg}

theorem Ext.refl {Sc : Scp} (st : ErasureState) : Ext Sc st st :=
  ⟨.refl _, fun _ _ h => h, fun _ _ h => h, fun c kn h h' => by rw [h] at h'; cases h'⟩

theorem Ext.trans {Sc : Scp} {st₁ st₂ st₃ : ErasureState} (h : Ext Sc st₁ st₂) (h' : Ext Sc st₂ st₃) : Ext Sc st₁ st₃ :=
  ⟨h.later.trans h'.later, fun c kn hc => h'.cst c kn (h.cst c kn hc), fun T r hT => h'.ind T r (h.ind T r hT),
    fun c kn h3 h1 => by
      cases h2 : st₂.constants[c]? with
      | none => exact h'.new c kn h3 h2
      | some kn' => exact h.new c kn' h2 h1⟩

theorem Ext.isSome {Sc : Scp} {st st' : ErasureState} (hx : Ext Sc st st') {c : Name} (h : (st.constants[c]?).isSome = true) :
    (st'.constants[c]?).isSome = true := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
  rw [hx.cst _ r hr]; rfl

theorem Ext.isSomeI {Sc : Scp} {st st' : ErasureState} (hx : Ext Sc st st') {T : Name} (h : (st.inductives[T]?).isSome = true) :
    (st'.inductives[T]?).isSome = true := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
  rw [hx.ind _ r hr]; rfl

theorem HasBlock.mono {l l' : GlobalDeclarations} {iv : InductiveVal} (h : HasBlock decls l iv) (hx : Later l l') :
    HasBlock decls l' iv := let ⟨bodies, h1, h2⟩ := h; ⟨bodies, hx _ _ h1, h2⟩

variable {mem : List Name}

theorem Reg.mono {Sc : Scp} {st st' : ErasureState} {as : List At} (h : Reg mem st as) (hx : Ext Sc st st') : Reg mem st' as := by
  exact fun a ha => (h a ha).imp hx.isSomeI (·.imp id hx.isSome)

theorem Reg.append {st : ErasureState} {as bs : List At} (h : Reg mem st as) (h' : Reg mem st bs) : Reg mem st (as ++ bs) :=
  fun a ha => (List.mem_append.1 ha).elim (h a) (h' a)

theorem Reg.nil {st : ErasureState} : Reg mem st .nil := fun _ h => nomatch h

theorem Declared.mono {l l' : GlobalDeclarations} {iv : InductiveVal} (h : Declared decls S l iv) (hx : Later l l') :
    Declared decls S l' iv := fun lenv hl => h lenv (hx.trans hl)

theorem StOK.iidEq {st : ErasureState} (h : StOK decls S view cfg st) {T : Name} {r : InductiveId × InductiveArgMasks}
    (hr : st.inductives[T]? = some r) {iv : InductiveVal} (hT : findConst decls T = some (.inductInfo iv)) :
    r.1 = WCtx.iid iv ∧ KeepAll decls iv r.2 ∧ Declared decls S st.gdecls iv := by
  obtain ⟨iv', h1, h2, h3, -, h4⟩ := h.ind T r hr
  rw [hT] at h1; cases h1
  exact ⟨h2, h3, h4⟩

/-- The kername of a definition that is not registered is free. -/
theorem StOK.freshCst (hS : Setting decls S view cfg) {st : ErasureState} (h : StOK decls S view cfg st) {c : Name}
    {d : DefinitionVal} (hc : findConst decls c = some (.defnInfo d)) (hnew : st.constants[c]? = none) :
    st.gdecls.find? (·.1 == toKername c) = none := by
  rw [List.find?_eq_none]
  intro x hx hk
  have hk := kername_eq_of_beq hk
  rcases h.entries x hx with ⟨c', hc'⟩ | ⟨T, r, hT, hn⟩
  · obtain ⟨hk', d', b, hd', -⟩ := h.cst c' x.1 hc'
    have : c = c' := hS.inj c c' (by rw [show findDecl decls c = _ from hc]; rfl)
      (by rw [show findDecl decls c' = _ from hd']; rfl) (hk.symm.trans hk')
    rw [← this, hnew] at hc'
    cases hc'
  · obtain ⟨iv, h1, h2, -⟩ := h.ind T r hT
    have hm : ConstantInfo.inductInfo iv ∈ decls := List.mem_of_find?_eq_some h1
    refine ((hS.bn iv iv ⟨_, hm, rfl⟩ ⟨_, hm, rfl⟩).2 (.defnInfo d) (List.mem_of_find?_eq_some hc) rfl) ?_
    have hn' : (ConstantInfo.defnInfo d).name = c := (findDecl_eq_some hc).2
    rw [hn', ← hk, hn, h2]; rfl

/-- The name of a block that is not registered is free. -/
theorem StOK.freshInd (hS : Setting decls S view cfg) {st : ErasureState} (h : StOK decls S view cfg st) {T : Name}
    {iv : InductiveVal} (hT : findConst decls T = some (.inductInfo iv)) (hnew : st.inductives[T]? = none) :
    st.gdecls.find? (·.1 == mutualBlockKername iv.all) = none := by
  have hm : ConstantInfo.inductInfo iv ∈ decls := List.mem_of_find?_eq_some hT
  rw [List.find?_eq_none]
  intro x hx hk
  have hk := kername_eq_of_beq hk
  rcases h.entries x hx with ⟨c', hc'⟩ | ⟨T', r, hT', hn⟩
  · obtain ⟨hk', d', b, hd', -⟩ := h.cst c' x.1 hc'
    refine (hS.bn iv iv ⟨_, hm, rfl⟩ ⟨_, hm, rfl⟩).2 (.defnInfo d') (List.mem_of_find?_eq_some hd') rfl ?_
    rw [(findDecl_eq_some hd').2, ← hk', hk]
  · obtain ⟨iv', h1, h2, -, h3, -⟩ := h.ind T' r hT'
    have hm' : ConstantInfo.inductInfo iv' ∈ decls := List.mem_of_find?_eq_some h1
    have e : iv'.all = iv.all := (hS.bn iv' iv ⟨_, hm', rfl⟩ ⟨_, hm, rfl⟩).1 (by rw [← hk, hn, h2]; rfl)
    have := h3 T (by rw [e]; exact (hS.all hT).2.1)
    rw [hnew] at this
    cases this

/-! ## Registration of a block -/

/-- The block that `register_inductive` puts in front declares all constructors. -/
theorem declared_of_bodies (hS : Setting decls S view cfg) {T : Name} {iv : InductiveVal}
    (hT : findConst decls T = some (.inductInfo iv)) {l : GlobalDeclarations} {np : Nat} (hnp : np = iv.numParams)
    {bodies : List OneInductiveBody}
    (hb : List.Forall₂ (RegisterInd.BodyOK ⟨decls, fun _ => false, fun _ => none⟩) iv.all.zipIdx bodies)
    (hl : l.find? (·.1 == mutualBlockKername iv.all) =
      some (mutualBlockKername iv.all, .inductiveDecl { npars := np, bodies })) : Declared decls S l iv := by
  intro lenv hlenv prop hind
  have hfind := hlenv _ _ hl
  unfold Src.ind Src.need at hind
  split at hind
  case isFalse => cases hind
  clear hind
  rename_i hind
  rw [List.all_eq_true] at hind
  unfold WCtx.declB
  rw [List.all_eq_true]
  intro n hn
  have hin := hind n hn
  dsimp only at hin ⊢
  split at hin
  case h_2 => cases hin
  rename_i iv' hiv'
  rw [Bool.and_eq_true, List.all_eq_true] at hin
  obtain ⟨hprop, hctors⟩ := hin
  rw [hiv']
  dsimp only
  rw [List.all_eq_true]
  intro c hc
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hc
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 (hctors c hc)
  obtain ⟨e1, e2⟩ := (hS.all hT).2.2 n hn iv' hiv'
  have hnm : iv'.name = n := (findDecl_eq_some hiv').2
  -- the body of the type at its position
  have hidx : iv.all.zipIdx[iv.all.idxOf n]? = some (n, iv.all.idxOf n) := by
    rw [List.getElem?_zipIdx]
    have hlt : iv.all.idxOf n < iv.all.length := List.idxOf_lt_length_iff.2 hn
    rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
    simp
  obtain ⟨ob, hob, ivn, h1, h2, h3, h4⟩ := RegisterInd.forall₂_get hb hidx
  have h1' : findConst decls n = some (.inductInfo ivn) := h1
  rw [hiv'] at h1'
  cases h1'
  obtain ⟨cv, cb, h5, h6, h7⟩ := h3 k c hk
  have h5' : findConst decls c = some (.ctorInfo cv) := h5
  rw [h5']
  obtain ⟨g1, g2, -⟩ := hS.ctor hiv' hk h5'
  have hcp : ctorIsPropParsDecl lenv (WCtx.iid iv') cv.cidx = some (ob.propositional, np, cb) := by
    unfold ctorIsPropParsDecl lookupCtor lookupInd WCtx.iid
    dsimp only
    rw [e1, hfind, hnm]
    dsimp only
    rw [hob, g1]
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, h6]
    rfl
  dsimp only
  rw [hcp]
  dsimp only
  rw [hnp, g2, e2, h7]
  simp only [beq_self_eq_true, Bool.true_and]
  rw [Bool.or_eq_true] at hprop ⊢
  rcases hprop with hp | hp
  · exact .inr hp
  · have h4' : Pure.isPropFormerType ⟨decls⟩ oracleFuel .nil iv'.type = .ok ob.propositional := h4
    rw [h4'] at hp
    exact .inl hp

/-- **`register_inductive` keeps the invariant and declares the block.** -/
theorem register_ok (hS : Setting decls S view cfg) {Sc : Scp} {T : Name}
    {iv : InductiveVal} (hT : findConst decls T = some (.inductInfo iv)) {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : InductiveId × InductiveArgMasks} (hc : tc.config = cfg) (h : StOK decls S view cfg st)
    (hr : (register_inductive (m := PureM) iv).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps')) :
    StOK decls S view cfg st' ∧ Ext Sc st st' ∧ ps' = ps ∧ r.1 = WCtx.iid iv ∧ KeepAll decls iv r.2 ∧ st'.inductives[T]? = some r ∧
      Declared decls S st'.gdecls iv := by
  have hnm : iv.name = T := (findDecl_eq_some hT).2
  have hps : ps' = ps := Steps.KeepsPS.register_inductive (pc := ⟨decls, view⟩) iv _ _ _ _ _ _ hr
  have hrun := RegisterInd.register_inductive_run (σ := ⟨decls, fun _ => false, fun _ => none⟩) (tc := tc) (pc := ⟨decls, view⟩)
    (iv := iv) rfl (by rw [hc]; exact hS.irr) (fun _ _ _ hx => by
      have : tc.config.extern = .preferAxiom := hx
      rw [hc, hS.ext] at this; cases this) (hS.all hT).1 st st ps r st' ps' rfl hr
  rcases hrun with ⟨h1, rfl⟩ | ⟨h1, s₁, bodies, ⟨g1, g2, g3, g4⟩, h3, h4, rfl⟩
  · rw [hnm] at h1
    obtain ⟨e1, e2, e3⟩ := h.iidEq h1 hT
    exact ⟨h, .refl _, hps, e1, e2, h1, e3⟩
  · rw [hnm] at h1 h4
    have hfr := h.freshInd hS hT h1
    have hlat : Later st.gdecls ((mutualBlockKername iv.all, .inductiveDecl { npars := iv.numParams, bodies }) :: st.gdecls) :=
      .cons hfr
    have hdecl : Declared decls S ((mutualBlockKername iv.all, .inductiveDecl { npars := iv.numParams, bodies }) :: st.gdecls) iv :=
      declared_of_bodies hS hT rfl h3 (by rw [List.find?_cons, kername_beq_self])
    -- the members of the block
    have hmem : ∀ n ∈ iv.all, ∃ ivn masks, findConst decls n = some (.inductInfo ivn) ∧
        s₁.inductives[n]? = some (WCtx.iid ivn, masks) ∧ KeepAll decls ivn masks := by
      intro n hn
      have hlt : iv.all.idxOf n < iv.all.length := List.idxOf_lt_length_iff.2 hn
      have hm : (n, iv.all.idxOf n) ∈ iv.all.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]
        dsimp only
        rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
      obtain ⟨ivn, masks, f1, f2, f3⟩ := g4 _ hm
      refine ⟨ivn, masks, f1, ?_, f3⟩
      have f1' : findConst decls n = some (.inductInfo ivn) := f1
      have e : WCtx.iid ivn = ⟨mutualBlockKername iv.all, iv.all.idxOf n⟩ := by
        have hnm' : ivn.name = n := (findDecl_eq_some f1').2
        unfold WCtx.iid
        rw [((hS.all hT).2.2 n hn ivn f1').1, hnm']
      rw [e]; exact f2
    have hnot : ∀ n, n ∉ iv.all → s₁.inductives[n]? = st.inductives[n]? := by
      intro n hn
      refine g3 n fun p hp e => hn ?_
      rw [← e]
      exact List.fst_mem_of_mem_zipIdx hp
    have hold : ∀ n r', st.inductives[n]? = some r' → n ∉ iv.all := by
      intro n r' hr' hn
      obtain ⟨iv', k1, -, -, k3, -⟩ := h.ind n r' hr'
      have e := ((hS.all hT).2.2 n hn iv' k1).1
      have := k3 T (by rw [e]; exact (hS.all hT).2.1)
      rw [h1] at this; cases this
    have hext : Ext Sc st { s₁ with gdecls := (mutualBlockKername iv.all, .inductiveDecl { npars := iv.numParams, bodies }) :: s₁.gdecls } := by
      refine ⟨by dsimp only; rw [g2]; exact hlat, fun c kn hc => by dsimp only; rw [g1]; exact hc, fun n r' hr' => ?_,
        fun c kn hc hn => ?_⟩
      · dsimp only; rw [hnot n (hold n r' hr')]; exact hr'
      · dsimp only at hc; rw [g1, hn] at hc; cases hc
    obtain ⟨ivn, masks, f1, f2, f3⟩ := hmem T (hS.all hT).2.1
    rw [hT] at f1; cases f1
    rw [h4] at f2; cases f2
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hext, hps, rfl, f3, h4, by dsimp only; rw [g2]; exact hdecl⟩
    · intro n r' hr'
      dsimp only at hr' ⊢
      by_cases hn : n ∈ iv.all
      · obtain ⟨ivn, masks, f1, f2, f3⟩ := hmem n hn
        rw [f2] at hr'; cases hr'
        have e := ((hS.all hT).2.2 n hn ivn f1).1
        refine ⟨ivn, f1, rfl, f3, fun m hm => ?_, ?_⟩
        · rw [e] at hm
          obtain ⟨_, _, _, f2, _⟩ := hmem m hm
          rw [f2]; rfl
        · rw [g2]
          refine declared_of_bodies hS f1 ((hS.all hT).2.2 n hn ivn f1).2.symm (by rw [e]; exact h3) ?_
          rw [e, List.find?_cons, kername_beq_self]
      · rw [hnot n hn] at hr'
        obtain ⟨iv', k1, k2, k3, k4, k5⟩ := h.ind n r' hr'
        refine ⟨iv', k1, k2, k3, fun m hm => ?_, ?_⟩
        · obtain ⟨r'', hr''⟩ := Option.isSome_iff_exists.1 (k4 m hm)
          rw [hext.ind m r'' hr'']; rfl
        · exact k5.mono hext.later
    · intro c kn hc'
      dsimp only at hc'
      rw [g1] at hc'
      obtain ⟨k1, d, b, k2, k3, k8, k9, k4⟩ := h.cst c kn hc'
      refine ⟨k1, d, b, k2, hext.later _ _ k3, k8, fun m hm => hext.isSome (k9 m hm), fun p hp => ?_⟩
      obtain ⟨⟨as, k5, k6⟩, k7⟩ := k4 p hp
      exact ⟨⟨as, k5, k6.mono hext⟩, fun hn lenv hl => k7 hn lenv (hext.later.trans hl)⟩
    · intro d hd
      dsimp only at hd ⊢
      rcases List.mem_cons.1 hd with rfl | hd
      · exact .inr ⟨T, _, h4, rfl⟩
      · rw [g2] at hd
        rcases h.entries d hd with ⟨c, hc'⟩ | ⟨n, r', hr', hn⟩
        · exact .inl ⟨c, hext.cst c _ hc'⟩
        · exact .inr ⟨n, r', hext.ind n r' hr', hn⟩
    · intro kn b hb
      dsimp only at hb
      rcases List.mem_cons.1 hb with hb | hb
      · cases hb
      · rw [g2] at hb; exact h.bodies kn b hb
    · intro n iv' hr' hiv'
      dsimp only at hr' ⊢
      by_cases hn : n ∈ iv.all
      · obtain ⟨e1, e2⟩ := (hS.all hT).2.2 n hn iv' hiv'
        rw [g2]
        exact ⟨bodies, by rw [e1, e2, List.find?_cons, kername_beq_self], by rw [e1]; exact h3⟩
      · rw [hnot n hn] at hr'
        exact (h.blk n iv' hr' hiv').mono hext.later

/-- What the registration of the constants `cs` asks of `c`, with the declared body `b`. -/
structure NewCst (decls : List ConstantInfo) (S : List At) (view : EnvView) (cfg : ErasureConfig) (Sc : Scp) (cs : List Name)
    (st : ErasureState) (c : Name) (d : DefinitionVal) (b : LBTerm) : Prop where
  find : findConst decls c = some (.defnInfo d)
  own : Sc.own c
  new : st.constants[c]? = none
  closed : closedn 0 b = true
  fvs : ∀ x, hasFVar x b = false
  body : an b = srcBody view cfg decls d
  block : ∀ m ∈ blockOf view cfg d, m ∈ cs
  acc : ∀ p, (c, p) ∈ S →
    (∃ as, srcOK (sAt decls d.levelParams p) travFuel true .nil 0 (valOf view cfg d) = .ok as ∧ Reg cs st as) ∧
    (preDef? view cfg (.defnInfo d) = none →
      ∀ lenv, Later st.gdecls lenv → walk (wAt decls S lenv d.levelParams p) travFuel .nil .nil 0 d.value b = true)

/-- **The registration of the constants `cs`** with the bodies `bd`: a definition, or the members of a block. -/
theorem register_block (hS : Setting decls S view cfg) {Sc : Scp} {cs : List Name} {bd : Name → LBTerm} {st : ErasureState}
    (h : StOK decls S view cfg st) (hcs : ∀ c ∈ cs, ∃ d, NewCst decls S view cfg Sc cs st c d (bd c))
    {st' : ErasureState} (e1 : ∀ c, st'.constants[c]? = if c ∈ cs then some (toKername c) else st.constants[c]?)
    (e2 : st'.inductives = st.inductives) {new : GlobalDeclarations} (e3 : st'.gdecls = new ++ st.gdecls)
    (e4 : ∀ c ∈ cs, new.find? (·.1 == toKername c) = some (toKername c, .constantDecl ⟨some (bd c)⟩))
    (e5 : ∀ x ∈ new, ∃ c ∈ cs, x = (toKername c, .constantDecl ⟨some (bd c)⟩)) :
    StOK decls S view cfg st' ∧ Ext Sc st st' ∧ ∀ c ∈ cs, st'.constants[c]? = some (toKername c) := by
  have hself : ∀ c ∈ cs, st'.constants[c]? = some (toKername c) := fun c hc => by rw [e1, ite_eq_left hc]
  have hlat : Later st.gdecls st'.gdecls := by
    intro kn x hx
    rw [e3, List.find?_append]
    cases hn : new.find? (·.1 == kn) with
    | none => rw [hx]; rfl
    | some y =>
      exfalso
      obtain ⟨c, hc, rfl⟩ := e5 y (List.mem_of_find?_eq_some hn)
      have hk := kername_eq_of_beq (List.find?_some (p := fun x : Kername × GlobalDecl => x.1 == kn) hn)
      obtain ⟨d, hd⟩ := hcs c hc
      rw [← hk, h.freshCst hS hd.find hd.new] at hx
      cases hx
  have hext : Ext Sc st st' := by
    refine ⟨hlat, fun c' kn hk => ?_, fun T r hr => by rw [e2]; exact hr, fun c' kn hk hn => ?_⟩
    · rw [e1, ite_eq_right fun hc => ?_]
      · exact hk
      · obtain ⟨d, hd⟩ := hcs c' hc
        rw [hd.new] at hk; cases hk
    · rw [e1] at hk
      split at hk
      · rename_i hc; obtain ⟨d, hd⟩ := hcs c' hc; exact hd.own
      · rw [hn] at hk; cases hk
  have hreg : ∀ {as}, Reg cs st as → Reg .nil st' as := fun hr a ha =>
    (hr.mono hext a ha).imp id fun h => .inr (h.elim (fun hc => by rw [hself _ hc]; rfl) id)
  refine ⟨⟨fun T r hr => ?_, fun c' kn hk => ?_, fun x hx => ?_, fun kn b hb => ?_, fun T iv hr hT => ?_⟩, hext, hself⟩
  rotate_right
  · rw [e2] at hr
    exact (h.blk T iv hr hT).mono hext.later
  · rw [e2] at hr
    obtain ⟨iv', k1, k2, k3, k4, k5⟩ := h.ind T r hr
    exact ⟨iv', k1, k2, k3, by rw [e2]; exact k4, k5.mono hext.later⟩
  · rw [e1] at hk
    split at hk
    · rename_i hc
      cases hk
      obtain ⟨d, hd⟩ := hcs c' hc
      refine ⟨rfl, d, bd c', hd.find, by rw [e3, List.find?_append, e4 c' hc]; rfl, hd.body,
        fun m hm => by rw [hself m (hd.block m hm)]; rfl, fun p hp => ?_⟩
      obtain ⟨⟨as, k5, k6⟩, k7⟩ := hd.acc p hp
      exact ⟨⟨as, k5, hreg k6⟩, fun hn lenv hl => k7 hn lenv (hext.later.trans hl)⟩
    · obtain ⟨k1, d', b, k2, k3, k8, k9, k4⟩ := h.cst c' kn hk
      refine ⟨k1, d', b, k2, hext.later _ _ k3, k8, fun m hm => hext.isSome (k9 m hm), fun p hp => ?_⟩
      obtain ⟨⟨as, k5, k6⟩, k7⟩ := k4 p hp
      exact ⟨⟨as, k5, k6.mono hext⟩, fun hn lenv hl => k7 hn lenv (hext.later.trans hl)⟩
  · rw [e3] at hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨c, hc, rfl⟩ := e5 x hx
      exact .inl ⟨c, hself c hc⟩
    · rcases h.entries x hx with ⟨c', hc'⟩ | ⟨n, r', hr', hn⟩
      · exact .inl ⟨c', hext.cst c' _ hc'⟩
      · exact .inr ⟨n, r', hext.ind n r' hr', hn⟩
  · rw [e3] at hb
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨c, hc, e⟩ := e5 _ hb
      cases e
      obtain ⟨d, hd⟩ := hcs c hc
      exact ⟨hd.closed, hd.fvs⟩
    · exact h.bodies kn b hb

end NaturalModel.E4.Gen
