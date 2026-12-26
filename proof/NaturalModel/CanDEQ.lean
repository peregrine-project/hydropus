import MetaleanExt.Compat.Syntax.MotiveResult
import NaturalModel.CanMap
import NaturalModel.CanOpenEq
import NaturalModel.AsmEnvEQ

open Metalean.OldSet

/-!
# Environments of definitions, `Eq` blocks and quotients in the glued model

For a final environment `E` with `DEQ E` (the class: definitions, `Eq.block`, quotients),
the glued model `canZ E` is fixed, and the atoms of every prefix `E₁` of `E` are constructed by
induction (`CEQModel`, `ceq_model`): a definition denotes the denotation of its body, an `Eq`
head the code `eqCodeC E` of its image in `E`, a quotient head the code `qcodeC E`. The rules
`ZRules` hold for every prefix (`ceq_zrules`, `ceq_decls`), by induction with `zsoundness` in the
prefix, as in `deq_good`.
-/

namespace NaturalModel.Can

open CategoryTheory Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

section Functor

variable {ζ₀ ζ₁ ζ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E : Env ζ}

theorem sigs_comp (a : E₀.as ⟶ E₁.as) (b : E₁.as ⟶ E.as) :
    Env.Prefix.sigs (a ≫ b) = a.sigs ≫ b.sigs :=
  Env.forget.map_comp a b

theorem head_map_comp {sig : Sig} (a : E₀.as ⟶ E₁.as) (b : E₁.as ⟶ E.as) (η : Head ζ₀ sig) :
    η.map (a ≫ b).sigs = (η.map a.sigs).map b.sigs := by
  rw [sigs_comp]
  exact (Head.functor sig).map_comp_apply a.sigs b.sigs η

theorem atom_map_comp (a : E₀.as ⟶ E₁.as) (b : E₁.as ⟶ E.as) (x : Atom ζ₀ 0) :
    x.map (a ≫ b).sigs = (x.map a.sigs).map b.sigs := by
  rw [sigs_comp]
  exact (Atom.functor 0).map_comp_apply a.sigs b.sigs x

theorem expr_map_comp {ℓ n : Nat} (a : E₀.as ⟶ E₁.as) (b : E₁.as ⟶ E.as) (e : Expr ζ₀ ℓ n) :
    e.map (a ≫ b).sigs = (e.map a.sigs).map b.sigs := by
  rw [sigs_comp]
  exact (Expr.functor ℓ n).map_comp_apply a.sigs b.sigs e

end Functor

variable {ζ : Sigs} {E : Env ζ}

/-- The one-step prefix of environments. -/
abbrev stepE {ζ₀ : Sigs} (E₀ : Env ζ₀) {sig : Sig} (entry : Entry ζ₀ sig) :
    E₀.as ⟶ (E₀.snoc entry).as :=
  Env.Prefix.step Env.Prefix.refl

variable (E) in
/-- The atoms of a prefix `E₁` of `E` (`pre`) in the glued model of `E`. -/
structure CEQModel {ζ₁ : Sigs} {E₁ : Env ζ₁} (pre : E₁.as ⟶ E.as) (ε₁ : Atom ζ₁ 0 → ZFSet.{u}) :
    Prop where
  unfolds : ∀ {nl : Nat} (η : Head ζ₁ (.const .def nl)) (ls : Fin nl → Level 0),
    ε₁ (.const η ls) = zden (canZ E) ε₁ ![] ![] (E₁.get η).defValue{ls}
  eqAtoms : ∀ η : Head ζ₁ (.inductive Eq.sig), CanEqAtoms E ε₁ η (η.map pre.sigs)
  quotAtoms : ∀ η : Head ζ₁ .quot, CanQuotAtoms E ε₁ η (E₁.get η).eqHead (η.map pre.sigs)

/-- The fresh atoms of an `Eq` block. -/
noncomputable def freshEqC {ζ₀ : Sigs} (P : ζ₀.snoc (.inductive Eq.sig) ⟶ ζ) :
    Atom (ζ₀.snoc (.inductive Eq.sig)) 0 → ZFSet.{u}
  | .ind .here _ _ vps vis => eqCodeC E (Head.here.map P) (vps 1) (vis 0)
  | .ctor .here _ _ _ _ _ _ => proof
  | .recr .here s _ _ _ _ vmins _ _ => vmins s 0
  | _ => ∅

/-- The fresh atoms of a quotient. -/
noncomputable def freshQuotC {ζ₀ : Sigs} (P : ζ₀.snoc .quot ⟶ ζ) :
    Atom (ζ₀.snoc .quot) 0 → ZFSet.{u}
  | .quot .here l A R => qcodeC E (Head.here.map P) (l.eval ![]) A R
  | .quotMk .here l A R x => qmk (l.eval ![]) A R x
  | .quotLift .here l₁ l₂ _ _ _ f _ q => quotientLiftResult (l₁.eval ![]) (l₂.eval ![]) f q
  | .quotInd .here _ _ _ _ _ _ => proof
  | _ => ∅

theorem old_eqAtomsC {ζ₀ : Sigs} {sig : Sig} {ε' : Atom ζ₀ 0 → ZFSet.{u}}
    {fresh : Atom (ζ₀.snoc sig) 0 → ZFSet.{u}} {η : Head ζ₀ (.inductive Eq.sig)}
    {ηr : Head ζ (.inductive Eq.sig)}
    (A : CanEqAtoms E ε' η ηr) : CanEqAtoms E (atomBelow ε' fresh) (η.map (stepS ζ₀ sig)) ηr where
  ind s ls vps vis :=
    (congrFun (atomBelow.map ε' fresh) (.ind η s ls vps vis)).trans (A.ind s ls vps vis)
  ctor s c ls vps vfds vrec :=
    (congrFun (atomBelow.map ε' fresh) (.ctor η s c ls vps vfds vrec)).trans
      (A.ctor s c ls vps vfds vrec)
  recr s ls l vps vms vmins vis vmaj :=
    (congrFun (atomBelow.map ε' fresh) (.recr η s ls l vps vms vmins vis vmaj)).trans
      (A.recr s ls l vps vms vmins vis vmaj)

theorem old_quotAtomsC {ζ₀ : Sigs} {sig : Sig} {ε' : Atom ζ₀ 0 → ZFSet.{u}}
    {fresh : Atom (ζ₀.snoc sig) 0 → ZFSet.{u}} {η : Head ζ₀ .quot}
    {eqHead : Head ζ₀ (.inductive Eq.sig)} {ηr : Head ζ .quot}
    (Q : CanQuotAtoms E ε' η eqHead ηr) :
    CanQuotAtoms E (atomBelow ε' fresh) (η.map (stepS ζ₀ sig)) (eqHead.map (stepS ζ₀ sig)) ηr where
  quot l A R := (congrFun (atomBelow.map ε' fresh) (.quot η l A R)).trans (Q.quot l A R)
  quotMk l A R x := (congrFun (atomBelow.map ε' fresh) (.quotMk η l A R x)).trans (Q.quotMk l A R x)
  quotLift l₁ l₂ A R B f h q :=
    (congrFun (atomBelow.map ε' fresh) (.quotLift η l₁ l₂ A R B f h q)).trans
      (Q.quotLift l₁ l₂ A R B f h q)
  quotInd l A R M f q :=
    (congrFun (atomBelow.map ε' fresh) (.quotInd η l A R M f q)).trans (Q.quotInd l A R M f q)
  eqSep l B x y w hw := by
    rw [show atomBelow ε' fresh (.ind (eqHead.map (stepS ζ₀ sig)) 0 ![l] ![B, x] ![y]) =
      ε' (.ind eqHead 0 ![l] ![B, x] ![y]) from
        congrFun (atomBelow.map ε' fresh) (.ind eqHead 0 ![l] ![B, x] ![y])] at hw
    exact Q.eqSep l B x y w hw

/-- **The atoms of every prefix exist.** -/
theorem ceq_model {ζ₁ : Sigs} {E₁ : Env ζ₁} (hD : DEQ E₁) :
    ∀ pre : E₁.as ⟶ E.as, ∃ ε₁ : Atom ζ₁ 0 → ZFSet.{u}, CEQModel E pre ε₁ := by
  induction hD with
  | nil =>
    exact fun _ => ⟨fun _ => ∅, fun η => (nomatch η), fun η => (nomatch η), fun η => (nomatch η)⟩
  | @«def» ζ' E' ℓ t e _ ih =>
    intro pre
    obtain ⟨ε', hM'⟩ := ih (stepE E' (.def t e) ≫ pre)
    let F : (Fin ℓ → Level 0) → ZFSet.{u} := fun ls => zden (canZ E) ε' ![] ![] e{ls}
    let ε : Atom (ζ'.snoc (.const .def ℓ)) 0 → ZFSet.{u} := atomBelow ε' (freshDef F)
    have hmap : AtomsMap (stepS _ _) ε' ε := atomBelow.map ε' (freshDef F)
    refine ⟨ε, fun η ls => ?_, fun η => ?_, fun η => ?_⟩
    · cases η with
      | here =>
        show F ls = zden (canZ E) ε ![] ![] (e.map (stepS _ _)){ls}
        rw [← Expr.map_instL, zden_map _ hmap]
      | there η =>
        show ε' (.const η ls) =
          zden (canZ E) ε ![] ![] ((E'.get η).map (stepS _ _)).defValue{ls}
        rw [hM'.unfolds, defValue_map, ← Expr.map_instL, zden_map _ hmap]
    · cases η with
      | there η =>
        have := old_eqAtomsC (fresh := freshDef F) (hM'.eqAtoms η)
        rwa [head_map_comp] at this
    · cases η with
      | there η =>
        have := old_quotAtomsC (fresh := freshDef F) (hM'.quotAtoms η)
        rw [head_map_comp, ← eqHead_map] at this
        exact this
  | @eq ζ' E' _ ih =>
    intro pre
    obtain ⟨ε', hM'⟩ := ih (stepE E' (.inductive Eq.block) ≫ pre)
    let ε : Atom (ζ'.snoc (.inductive Eq.sig)) 0 → ZFSet.{u} :=
      atomBelow ε' (freshEqC (E := E) pre.sigs)
    have hmap : AtomsMap (stepS _ _) ε' ε := atomBelow.map ε' _
    refine ⟨ε, fun η ls => ?_, fun η => ?_, fun η => ?_⟩
    · cases η with
      | there η =>
        show ε' (.const η ls) =
          zden (canZ E) ε ![] ![] ((E'.get η).map (stepS _ _)).defValue{ls}
        rw [hM'.unfolds, defValue_map, ← Expr.map_instL, zden_map _ hmap]
    · cases η with
      | here => exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
      | there η =>
        have := old_eqAtomsC (fresh := freshEqC (E := E) pre.sigs) (hM'.eqAtoms η)
        rwa [head_map_comp] at this
    · cases η with
      | there η =>
        have := old_quotAtomsC (fresh := freshEqC (E := E) pre.sigs) (hM'.quotAtoms η)
        rw [head_map_comp, ← eqHead_map] at this
        exact this
  | @quot ζ' E' η₀ _ ih =>
    intro pre
    obtain ⟨ε', hM'⟩ := ih (stepE E' (.quot η₀) ≫ pre)
    let ε : Atom (ζ'.snoc .quot) 0 → ZFSet.{u} := atomBelow ε' (freshQuotC (E := E) pre.sigs)
    have hmap : AtomsMap (stepS _ _) ε' ε := atomBelow.map ε' _
    have hEq : ∀ η : Head (ζ'.snoc .quot) (.inductive Eq.sig), CanEqAtoms E ε η (η.map pre.sigs) :=
      fun η => by
        cases η with
        | there η =>
          have := old_eqAtomsC (fresh := freshQuotC (E := E) pre.sigs) (hM'.eqAtoms η)
          rwa [head_map_comp] at this
    refine ⟨ε, fun η ls => ?_, hEq, fun η => ?_⟩
    · cases η with
      | there η =>
        show ε' (.const η ls) =
          zden (canZ E) ε ![] ![] ((E'.get η).map (stepS _ _)).defValue{ls}
        rw [hM'.unfolds, defValue_map, ← Expr.map_instL, zden_map _ hmap]
    · cases η with
      | here =>
        exact ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl,
          fun _ _ _ _ _ _ => rfl, (hEq (η₀.map (stepS _ _))).sep⟩
      | there η =>
        have := old_quotAtomsC (fresh := freshQuotC (E := E) pre.sigs) (hM'.quotAtoms η)
        rw [head_map_comp, ← eqHead_map] at this
        exact this


/-- The atoms of the final environment, restricted to a prefix. -/
theorem CEQModel.restrict {ε : Atom ζ 0 → ZFSet.{u}} (hM : CEQModel E (𝟙 E.as) ε)
    {ζ₁ : Sigs} {E₁ : Env ζ₁} (pre : E₁.as ⟶ E.as) :
    CEQModel E pre (ε ∘ Atom.map pre.sigs) where
  unfolds η ls := by
    show ε (.const (η.map pre.sigs) ls) = _
    rw [hM.unfolds, Env.get_map, defValue_map, ← Expr.map_instL, zden_map _ (atomsMap_comp _ ε)]
  eqAtoms η :=
    have A := hM.eqAtoms (η.map pre.sigs)
    ⟨fun s ls vps vis => A.ind s ls vps vis, fun s c ls vps vfds vrec => A.ctor s c ls vps vfds vrec,
      fun s ls l vps vms vmins vis vmaj => A.recr s ls l vps vms vmins vis vmaj⟩
  quotAtoms η := by
    have Q := hM.quotAtoms (η.map pre.sigs)
    rw [Env.get_map, eqHead_map] at Q
    exact ⟨Q.quot, Q.quotMk, Q.quotLift, Q.quotInd, Q.eqSep⟩

theorem atomsMap_step {ε : Atom ζ 0 → ZFSet.{u}} {ζ₀ : Sigs} {E₀ : Env ζ₀} {sig : Sig}
    {entry : Entry ζ₀ sig} (pre : (E₀.snoc entry).as ⟶ E.as) :
    AtomsMap (stepS ζ₀ sig) (ε ∘ Atom.map (stepE E₀ entry ≫ pre).sigs) (ε ∘ Atom.map pre.sigs) := by
  funext x
  show ε ((x.map (stepS ζ₀ sig)).map pre.sigs) = ε (x.map (stepE E₀ entry ≫ pre).sigs)
  rw [atom_map_comp]
  rfl

/-- The environment's rules for a prefix, from the memberships of its constants. -/
theorem ceq_zrules {ζ₁ : Sigs} {E₁ : Env ζ₁} {pre : E₁.as ⟶ E.as} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}}
    (hD : DEQ E₁) (hM : CEQModel E pre ε₁)
    (G : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ₁ (.const kind nl)) (ls : Fin nl → Level 0),
      ε₁ (.const η ls) ∈ fst (zden (canZ E) ε₁ ![] ![] (E₁.get η).constType{ls})) :
    ZRules (canZ E) E₁ ε₁ ![] where
  decls η ls := G η ls
  inductiveRules _ := fun {ι} η ls => by
    obtain rfl := hD.sig η
    rw [hD.block η]
    exact zindRules_eqC (hM.eqAtoms η) ls
  quotientRules _ := fun η => zquotRules_can (hM.quotAtoms η)
  delta := fun {n γ nl η ls} _ => by
    refine ⟨?_, ?_⟩
    · show ε₁ (.const η ls) = _
      rw [hM.unfolds, zden_wkClosed]
    · show ε₁ (.const η ls) ∈ fst (zden (canZ E) ε₁ ![] γ (E₁.get η).constType{ls}.wkClosed)
      rw [zden_wkClosed]
      exact G η ls

/-- **The constants of every prefix denote elements of their types** (by induction over the
prefix, with `zsoundness` in the prefix). -/
theorem ceq_decls {ε : Atom ζ 0 → ZFSet.{u}} (hM : CEQModel E (𝟙 E.as) ε)
    {ζ₁ : Sigs} {E₁ : Env ζ₁} (hD : DEQ E₁) (hE : EnvWF E₁) :
    ∀ (pre : E₁.as ⟶ E.as) (kind : ConstKind) (nl : Nat) (η : Head ζ₁ (.const kind nl))
      (ls : Fin nl → Level 0),
      (ε ∘ Atom.map pre.sigs) (.const η ls) ∈
        fst (zden (canZ E) (ε ∘ Atom.map pre.sigs) ![] ![] (E₁.get η).constType{ls}) := by
  induction hD with
  | nil => exact fun _ _ _ η => (nomatch η)
  | @«def» ζ' E' ℓ t e hD' ih =>
    intro pre kind nl η ls
    obtain _ | ⟨hE', hentry⟩ := hE
    have he : E'[.nil] ⊢ e : t := by cases hentry with | «def» _ h => exact h
    have G' := ih hE' (stepE E' (.def t e) ≫ pre)
    have hrule' := ceq_zrules hD' (hM.restrict _) (fun η ls => G' _ _ η ls)
    have hmap := atomsMap_step (ε := ε) (entry := .def t e) pre
    cases η with
    | here =>
      have he' : E'[.nil] ⊢ e{ls} : t{ls} := Defeq.instLevel ls he
      have m := (zsoundness (canZ E) hrule' hE' he' ![] (fun v => v.elim0)).mem
      have hM₁ := hM.restrict pre
      show (ε ∘ Atom.map pre.sigs) (.const .here ls) ∈
        fst (zden (canZ E) (ε ∘ Atom.map pre.sigs) ![] ![] (t.map (stepS _ _)){ls})
      rw [hM₁.unfolds]
      show zden (canZ E) _ ![] ![] (e.map (stepS _ _)){ls} ∈ _
      rw [← Expr.map_instL, ← Expr.map_instL, zden_map _ hmap, zden_map _ hmap]
      exact m
    | there η =>
      show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) ∈
        fst (zden (canZ E) (ε ∘ Atom.map pre.sigs) ![] ![] ((E'.get η).map (stepS _ _)).constType{ls})
      rw [constType_map, ← Expr.map_instL, zden_map _ hmap,
        show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) =
          (ε ∘ Atom.map (stepE E' (.def t e) ≫ pre).sigs) (.const η ls) from congrFun hmap _]
      exact G' _ _ η ls
  | @eq ζ' E' hD' ih =>
    intro pre kind nl η ls
    obtain _ | ⟨hE', _⟩ := hE
    have G' := ih hE' (stepE E' (.inductive Eq.block) ≫ pre)
    have hmap := atomsMap_step (ε := ε) (entry := .inductive Eq.block) pre
    cases η with
    | there η =>
      show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) ∈
        fst (zden (canZ E) (ε ∘ Atom.map pre.sigs) ![] ![] ((E'.get η).map (stepS _ _)).constType{ls})
      rw [constType_map, ← Expr.map_instL, zden_map _ hmap,
        show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) =
          (ε ∘ Atom.map (stepE E' (.inductive Eq.block) ≫ pre).sigs) (.const η ls) from congrFun hmap _]
      exact G' _ _ η ls
  | @quot ζ' E' η₀ hD' ih =>
    intro pre kind nl η ls
    obtain _ | ⟨hE', _⟩ := hE
    have G' := ih hE' (stepE E' (.quot η₀) ≫ pre)
    have hmap := atomsMap_step (ε := ε) (entry := .quot η₀) pre
    cases η with
    | there η =>
      show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) ∈
        fst (zden (canZ E) (ε ∘ Atom.map pre.sigs) ![] ![] ((E'.get η).map (stepS _ _)).constType{ls})
      rw [constType_map, ← Expr.map_instL, zden_map _ hmap,
        show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) =
          (ε ∘ Atom.map (stepE E' (.quot η₀) ≫ pre).sigs) (.const η ls) from congrFun hmap _]
      exact G' _ _ η ls


theorem const_wkClosed {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl))
    (ls : Fin nl → Level 0) : ∀ {n : Nat}, (Expr.const η ls : Expr ζ 0 0).wkClosed (n := n) = .const η ls
  | 0 => rfl
  | n + 1 => by
    rw [Expr.wkClosed, const_wkClosed η ls]
    rfl

variable {ε : Atom ζ 0 → ZFSet.{u}}

/-- Weakening of the gluing judgement of a closed term to any context. -/
theorem cj_wkClosed {e A : Expr ζ 0 0} (h : CJ E ε .nil e A) {n : Nat} (Γ : Ctx ζ 0 0 n) :
    CJ E ε Γ e.wkClosed A.wkClosed := by
  intro γ σ _ _ _
  have r := h ![] Subst.id (fun v => v.elim0) (fun v => v.elim0) (fun v => v.elim0)
  rw [Expr.subst_id, Expr.subst_id] at r
  have e1 : cden E ε γ e.wkClosed = cden E ε ![] e := zden_wkClosed _ _
  have e2 : cden E ε γ A.wkClosed = cden E ε ![] A := zden_wkClosed _ _
  rw [e1, e2, Expr.wkClosed_subst, Expr.wkClosed_subst]
  exact r

/-- `ConstOK` for a definition whose body satisfies the gluing judgement. -/
theorem constOK_of_body (hrule : ZRules (canZ.{u} E) E ε ![]) (hE : EnvWF E) {nl : Nat}
    (η : Head ζ (.const .def nl))
    (hval : ∀ ls : Fin nl → Level 0, E[.nil] ⊢ (E.get η).defValue{ls} : (E.get η).constType{ls})
    (hbody : ∀ ls : Fin nl → Level 0,
      CJ E ε .nil (E.get η).defValue{ls} (E.get η).constType{ls}) :
    ConstOK E ε η := by
  intro n Γ ls l _
  obtain ⟨u, hu⟩ := (hval ls).regular
  have hdelta : E[.nil] ⊢ .const η ls ≡ (E.get η).defValue{ls}.wkClosed :
      (E.get η).constType{ls}.wkClosed := Defeq.delta hu (hval ls)
  have c₀ : CJ E ε .nil (.const η ls) (E.get η).constType{ls} := cr_expand hrule hE hdelta (hbody ls)
  have c := cj_wkClosed c₀ Γ
  rw [const_wkClosed] at c
  exact ⟨c, c⟩


section MapLemmas

variable {ζ₁ : Sigs} {n : Nat}

theorem relType_map (P : ζ₁ ⟶ ζ) (α : Expr ζ₁ 0 n) :
    (Quot.relType α).map P = Quot.relType (α.map P) := by simp [Quot.relType]

theorem minorType_map (P : ζ₁ ⟶ ζ) (η : Head ζ₁ .quot) (l : Level 0) (α r β : Expr ζ₁ 0 n) :
    (Quot.minorType η l α r β).map P =
      Quot.minorType (η.map P) l (α.map P) (r.map P) (β.map P) := by
  simp [Quot.minorType, Quot.minorQuotMk]

theorem compatType_map (P : ζ₁ ⟶ ζ) (eqH : Head ζ₁ (.inductive Eq.sig)) (l : Level 0)
    (α r β f : Expr ζ₁ 0 n) :
    (Quot.compatType eqH l α r β f).map P =
      Quot.compatType (eqH.map P) l (α.map P) (r.map P) (β.map P) (f.map P) := by
  simp [Quot.compatType, Quot.eqApp, Expr.appList]
  constructor <;> funext i <;> fin_cases i <;> simp

theorem forallE_wk_map (P : ζ₁ ⟶ ζ) (α β : Expr ζ₁ 0 n) :
    (Expr.forallE α β.wk).map P = .forallE (α.map P) (β.map P).wk := by simp

end MapLemmas

section Img

variable (hrule : ZRules (canZ.{u} E) E ε ![]) (hE : EnvWF E) (hM : CEQModel E (𝟙 E.as) ε)
include hrule hE hM

variable {ζ₁ : Sigs} {E₁ : Env ζ₁} (pre : E₁.as ⟶ E.as)

theorem img_quotMk {n : Nat} {Γ : Ctx ζ₁ 0 0 n} {η : Head ζ₁ .quot} {l : Level 0}
    {α₁ α₂ r₁ r₂ a₁ a₂ : Expr ζ₁ 0 n}
    (hα : (E₁[Γ] ⊢ α₁ ≡ α₂ : .sort l) ∧ CMotMap E ε pre Γ α₁ α₂ (.sort l))
    (hr : (E₁[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁) ∧ CMotMap E ε pre Γ r₁ r₂ (Quot.relType α₁))
    (ha : (E₁[Γ] ⊢ a₁ ≡ a₂ : α₁) ∧ CMotMap E ε pre Γ a₁ a₂ α₁) :
    CMotMap E ε pre Γ (.quotMk η l α₁ r₁ a₁) (.quotMk η l α₂ r₂ a₂) (.quot η l α₁ r₁) := by
  have Q := hM.quotAtoms (η.map pre.sigs)
  have dr := Defeq.map pre hr.1
  rw [relType_map] at dr
  exact cr_quotMk hrule hE Q (Defeq.map pre hα.1) dr (Defeq.map pre ha.1) hα.2.1 ha.2.1

theorem img_quotLift {n : Nat} {Γ : Ctx ζ₁ 0 0 n} {η : Head ζ₁ .quot} {l₁ l₂ : Level 0}
    {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ : Expr ζ₁ 0 n}
    (hα : (E₁[Γ] ⊢ α₁ ≡ α₂ : .sort l₁) ∧ CMotMap E ε pre Γ α₁ α₂ (.sort l₁))
    (hr : (E₁[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁) ∧ CMotMap E ε pre Γ r₁ r₂ (Quot.relType α₁))
    (hβ : (E₁[Γ] ⊢ β₁ ≡ β₂ : .sort l₂) ∧ CMotMap E ε pre Γ β₁ β₂ (.sort l₂))
    (hf : (E₁[Γ] ⊢ f₁ ≡ f₂ : .forallE α₁ β₁.wk) ∧ CMotMap E ε pre Γ f₁ f₂ (.forallE α₁ β₁.wk))
    (hh : (E₁[Γ] ⊢ h₁ ≡ h₂ : Quot.compatType (E₁.get η).eqHead l₂ α₁ r₁ β₁ f₁) ∧
      CMotMap E ε pre Γ h₁ h₂ (Quot.compatType (E₁.get η).eqHead l₂ α₁ r₁ β₁ f₁))
    (ha : (E₁[Γ] ⊢ a₁ ≡ a₂ : .quot η l₁ α₁ r₁) ∧ CMotMap E ε pre Γ a₁ a₂ (.quot η l₁ α₁ r₁)) :
    CMotMap E ε pre Γ (.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁) (.quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂)
      β₁ := by
  have Q := hM.quotAtoms (η.map pre.sigs)
  have dr := Defeq.map pre hr.1
  rw [relType_map] at dr
  have df := Defeq.map pre hf.1
  rw [forallE_wk_map] at df
  have dh := Defeq.map pre hh.1
  rw [compatType_map, ← eqHead_map, ← Env.get_map] at dh
  have if1 := hf.2.1
  unfold CMotMap at if1
  rw [forallE_wk_map] at if1
  exact cr_quotLift hrule hE Q (Defeq.map pre hα.1) dr (Defeq.map pre hβ.1) df dh
    (Defeq.map pre ha.1) hα.2.1 hβ.2.1 if1 ha.2.1

theorem img_quotInd {n : Nat} {Γ : Ctx ζ₁ 0 0 n} {η : Head ζ₁ .quot} {l : Level 0}
    {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂ : Expr ζ₁ 0 n}
    (hα : (E₁[Γ] ⊢ α₁ ≡ α₂ : .sort l) ∧ CMotMap E ε pre Γ α₁ α₂ (.sort l))
    (hr : (E₁[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁) ∧ CMotMap E ε pre Γ r₁ r₂ (Quot.relType α₁))
    (hβ : (E₁[Γ] ⊢ β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁) ∧
      CMotMap E ε pre Γ β₁ β₂ (Quot.motiveType η l α₁ r₁))
    (hf : (E₁[Γ] ⊢ f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁) ∧
      CMotMap E ε pre Γ f₁ f₂ (Quot.minorType η l α₁ r₁ β₁))
    (ha : (E₁[Γ] ⊢ a₁ ≡ a₂ : .quot η l α₁ r₁) ∧ CMotMap E ε pre Γ a₁ a₂ (.quot η l α₁ r₁))
    (hres : (E₁[Γ] ⊢ .app β₁ a₁ ≡ .app β₂ a₂ : .prop) ∧
      CMotMap E ε pre Γ (.app β₁ a₁) (.app β₂ a₂) .prop) :
    CMotMap E ε pre Γ (.quotInd η l α₁ r₁ β₁ f₁ a₁) (.quotInd η l α₂ r₂ β₂ f₂ a₂)
      (.app β₁ a₁) := by
  have Q := hM.quotAtoms (η.map pre.sigs)
  have dr := Defeq.map pre hr.1
  rw [relType_map] at dr
  have df := Defeq.map pre hf.1
  rw [minorType_map] at df
  have if1 := hf.2.1
  unfold CMotMap at if1
  rw [minorType_map] at if1
  exact cr_quotInd hrule hE Q (Defeq.map pre hα.1) dr (Defeq.map pre hβ.1) df
    (Defeq.map pre ha.1) (Defeq.map pre hres.1) hα.2.1 if1 ha.2.1

theorem img_eqCtor (hD₁ : DEQ E₁) {n : Nat} {Γ : Ctx ζ₁ 0 0 n} {ι : IndSig}
    {η : Head ζ₁ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ₁ 0 n}
    {fds₁ fds₂ : Fin (ι.ctors s c).nfields → Expr ζ₁ 0 n}
    {recFds₁ recFds₂ : Fin (ι.ctors s c).nrecFields → Expr ζ₁ 0 n}
    (D : E₁[Γ] ⊢ .ctor η s c ls ps₁ fds₁ recFds₁ ≡ .ctor η s c ls ps₂ fds₂ recFds₂ :
      .ind η s ls ps₁ (((E₁.get η).block.ctors s c).targetIndex ls ps₁ fds₁))
    (d0 : ∀ p, E₁[Γ] ⊢ ps₁ p ≡ ps₂ p : (E₁.get η).block.paramType ls ps₁ p) :
    CMotMap E ε pre Γ (.ctor η s c ls ps₁ fds₁ recFds₁) (.ctor η s c ls ps₂ fds₂ recFds₂)
      (.ind η s ls ps₁ (((E₁.get η).block.ctors s c).targetIndex ls ps₁ fds₁)) := by
  obtain rfl := hD₁.sig η
  obtain rfl := Fin.eq_zero s
  obtain rfl := Fin.eq_zero c
  have hB := hD₁.block η
  have htgt : ((E₁.get η).block.ctors 0 0).targetIndex ls ps₁ fds₁ = ![ps₁ 1] := by
    rw [hB]
    funext i
    fin_cases i
    simp! [Ctor.targetIndex, Eq.ctorDecl]
  have hp : E₁[Γ] ⊢ ps₁ 1 : ps₁ 0 := by
    have := (d0 1).left
    rw [hB] at this
    simpa! [Inductive.paramType] using this
  rw [htgt] at D ⊢
  have hv : (fun i => (![ps₁ 1] i).map pre.sigs) = ![(ps₁ 1).map pre.sigs] := by
    funext i; fin_cases i; rfl
  have DM : E[Γ.map pre.sigs] ⊢ .ctor (η.map pre.sigs) 0 0 ls (fun i => (ps₁ i).map pre.sigs)
      (fun i => (fds₁ i).map pre.sigs) (fun i => (recFds₁ i).map pre.sigs) ≡
      (Expr.ctor η 0 0 ls ps₂ fds₂ recFds₂).map pre.sigs :
      .ind (η.map pre.sigs) 0 ls (fun i => (ps₁ i).map pre.sigs) ![(ps₁ 1).map pre.sigs] := by
    have := Defeq.map pre D
    change E[Γ.map pre.sigs] ⊢ _ ≡ _ : .ind (η.map pre.sigs) 0 ls (fun i => (ps₁ i).map pre.sigs)
      (fun i => (![ps₁ 1] i).map pre.sigs) at this
    rwa [hv] at this
  have r := cr_eqCtor hrule hE (hM.eqAtoms (η.map pre.sigs)) DM (Defeq.map pre hp)
  unfold CMotMap
  change CMot E ε _ _ _ (.ind (η.map pre.sigs) 0 ls (fun i => (ps₁ i).map pre.sigs)
    (fun i => (![ps₁ 1] i).map pre.sigs))
  rw [hv]
  exact r

theorem img_eqRecr (hD₁ : DEQ E₁) {n : Nat} {Γ : Ctx ζ₁ 0 0 n} {ι : IndSig}
    {η : Head ζ₁ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0} {l : Level 0}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ₁ 0 n} {ms₁ ms₂ : Fin ι.nsorts → Expr ζ₁ 0 n}
    {mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₁ 0 n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ₁ 0 n} {maj₁ maj₂ : Expr ζ₁ 0 n}
    (hall : (E₁.get η).block.RecAllowed l)
    (hps : ∀ p, (E₁[Γ] ⊢ ps₁ p ≡ ps₂ p : (E₁.get η).block.paramType ls ps₁ p) ∧
      CMotMap E ε pre Γ (ps₁ p) (ps₂ p) ((E₁.get η).block.paramType ls ps₁ p))
    (hms : ∀ s, (E₁[Γ] ⊢ ms₁ s ≡ ms₂ s : (E₁.get η).block.motiveType η ls ps₁ l s) ∧
      CMotMap E ε pre Γ (ms₁ s) (ms₂ s) ((E₁.get η).block.motiveType η ls ps₁ l s))
    (hmins : ∀ s c, (E₁[Γ] ⊢ mins₁ s c ≡ mins₂ s c :
        (E₁.get η).block.caseFnType η ls ps₁ ms₁ s c) ∧
      CMotMap E ε pre Γ (mins₁ s c) (mins₂ s c) ((E₁.get η).block.caseFnType η ls ps₁ ms₁ s c))
    (his : ∀ i, (E₁[Γ] ⊢ is₁ i ≡ is₂ i : (E₁.get η).block.indexType ls s ps₁ is₁ i) ∧
      CMotMap E ε pre Γ (is₁ i) (is₂ i) ((E₁.get η).block.indexType ls s ps₁ is₁ i))
    (hmaj : (E₁[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁) ∧
      CMotMap E ε pre Γ maj₁ maj₂ (.ind η s ls ps₁ is₁))
    (hres : (E₁[Γ] ⊢ Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡
        Inductive.motiveResult (ms₂ s) is₂ maj₂ : .sort l) ∧
      CMotMap E ε pre Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁)
        (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort l)) :
    CMotMap E ε pre Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
      (Inductive.motiveResult (ms₁ s) is₁ maj₁) := by
  obtain rfl := hD₁.sig η
  obtain rfl := Fin.eq_zero s
  have hB₁ := hD₁.block η
  have hBf : (E.get (η.map pre.sigs)).block = Eq.block := by
    rw [Env.get_map, Entry.block_map, hB₁, Eq.block_map]
  have hall' : (E.get (η.map pre.sigs)).block.RecAllowed l := by
    rw [hB₁] at hall
    have := (Inductive.recAllowed_map Eq.block pre.sigs l).mpr hall
    rwa [Eq.block_map, ← hBf] at this
  have dps : ∀ p, E[Γ.map pre.sigs] ⊢ (ps₁ p).map pre.sigs ≡ (ps₂ p).map pre.sigs :
      (E.get (η.map pre.sigs)).block.paramType ls (fun i => (ps₁ i).map pre.sigs) p := fun p => by
    have := Defeq.map pre (hps p).1
    rw [hB₁, Inductive.paramType_map, Eq.block_map, ← hBf] at this
    exact this
  have dms : ∀ s, E[Γ.map pre.sigs] ⊢ (ms₁ s).map pre.sigs ≡ (ms₂ s).map pre.sigs :
      (E.get (η.map pre.sigs)).block.motiveType (η.map pre.sigs) ls
        (fun i => (ps₁ i).map pre.sigs) l s := fun s => by
    have := Defeq.map pre (hms s).1
    rw [hB₁, Inductive.motiveType_map, Eq.block_map, ← hBf] at this
    exact this
  have dmins : ∀ s c, E[Γ.map pre.sigs] ⊢ (mins₁ s c).map pre.sigs ≡ (mins₂ s c).map pre.sigs :
      (E.get (η.map pre.sigs)).block.caseFnType (η.map pre.sigs) ls
        (fun i => (ps₁ i).map pre.sigs) (fun s => (ms₁ s).map pre.sigs) s c := fun s c => by
    have := Defeq.map pre (hmins s c).1
    rw [hB₁, Inductive.caseFnType_map, Eq.block_map, ← hBf] at this
    exact this
  have dis : ∀ i, E[Γ.map pre.sigs] ⊢ (is₁ i).map pre.sigs ≡ (is₂ i).map pre.sigs :
      (E.get (η.map pre.sigs)).block.indexType ls 0 (fun i => (ps₁ i).map pre.sigs)
        (fun i => (is₁ i).map pre.sigs) i := fun i => by
    have := Defeq.map pre (his i).1
    rw [hB₁, Inductive.indexType_map, Eq.block_map, ← hBf] at this
    exact this
  have dres := Defeq.map pre hres.1
  rw [Inductive.motiveResult_map, Inductive.motiveResult_map] at dres
  have imins : CJ E ε (Γ.map pre.sigs) ((mins₁ 0 0).map pre.sigs)
      ((E.get (η.map pre.sigs)).block.caseFnType (η.map pre.sigs) ls
        (fun i => (ps₁ i).map pre.sigs) (fun s => (ms₁ s).map pre.sigs) 0 0) := by
    have := (hmins 0 0).2.1
    unfold CMotMap at this
    rw [hB₁, Inductive.caseFnType_map, Eq.block_map, ← hBf] at this
    exact this
  have r := cr_eqRecr hrule hE (hM.eqAtoms (η.map pre.sigs)) hBf hall' dps dms dmins dis
    (Defeq.map pre hmaj.1) dres imins hmaj.2.1
  unfold CMotMap
  rw [Inductive.motiveResult_map]
  exact r

/-- The closure conditions along a prefix, given the constants. -/
theorem copenImg_of_const (hD₁ : DEQ E₁)
    (hc : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ₁ (.const kind nl)),
      ConstOK E ε (η.map pre.sigs)) : COpenImg E ε pre where
  const η := hc η
  ctor h0 h1 h2 h3 h4 h5 :=
    img_eqCtor hrule hE hM pre hD₁
      (Defeq.ctorDF (fun p => (h0 p).1) (fun f => (h1 f).1) (fun f => (h2 f).1) (fun f => (h3 f).1)
        (fun f => (h4 f).1) h5.1) (fun p => (h0 p).1)
  recr hall h1 h2 h3 h4 h5 h6 := img_eqRecr hrule hE hM pre hD₁ hall h1 h2 h3 h4 h5 h6
  quotMk h0 h1 h2 := img_quotMk hrule hE hM pre h0 h1 h2
  quotLift h0 h1 h2 h3 h4 h5 := img_quotLift hrule hE hM pre h0 h1 h2 h3 h4 h5
  quotInd h0 h1 h2 h3 h4 h5 := img_quotInd hrule hE hM pre h0 h1 h2 h3 h4 h5

end Img

section Open

variable (hrule : ZRules (canZ.{u} E) E ε ![]) (hE : EnvWF E) (hM : CEQModel E (𝟙 E.as) ε)
include hrule hE hM

/-- **Every constant of a prefix satisfies `ConstOK`** (induction over the prefix; the body of a
definition is handled by the fundamental lemma along the prefix before it). -/
theorem ceq_constOK {ζ₁ : Sigs} {E₁ : Env ζ₁} (hD : DEQ E₁) (hE₁ : EnvWF E₁) :
    ∀ (pre : E₁.as ⟶ E.as) (kind : ConstKind) (nl : Nat) (η : Head ζ₁ (.const kind nl)),
      ConstOK E ε (η.map pre.sigs) := by
  induction hD with
  | nil => exact fun _ _ _ η => (nomatch η)
  | @«def» ζ' E' ℓ t e hD' ih =>
    intro pre kind nl η
    obtain _ | ⟨hE', hentry⟩ := hE₁
    have he : E'[.nil] ⊢ e : t := by cases hentry with | «def» _ h => exact h
    have ih' := ih hE' (stepE E' (.def t e) ≫ pre)
    cases η with
    | here =>
      have O := copenImg_of_const hrule hE hM (stepE E' (.def t e) ≫ pre) hD' (fun η => ih' _ _ η)
      have hval_eq : (E.get (Head.here.map pre.sigs)).defValue =
          e.map (stepE E' (.def t e) ≫ pre).sigs := by
        rw [Env.get_map, defValue_map, expr_map_comp]
        rfl
      have htype_eq : (E.get (Head.here.map pre.sigs)).constType =
          t.map (stepE E' (.def t e) ≫ pre).sigs := by
        rw [Env.get_map, constType_map, expr_map_comp]
        rfl
      have hval : ∀ ls : Fin ℓ → Level 0, E[.nil] ⊢ (E.get (Head.here.map pre.sigs)).defValue{ls} :
          (E.get (Head.here.map pre.sigs)).constType{ls} := fun ls => by
        have he' : E'[.nil] ⊢ e{ls} : t{ls} := Defeq.instLevel ls he
        have d := Defeq.map (stepE E' (.def t e) ≫ pre) he'
        rw [hval_eq, htype_eq, ← Expr.map_instL, ← Expr.map_instL]
        exact d
      have hbody : ∀ ls : Fin ℓ → Level 0, CJ E ε .nil (E.get (Head.here.map pre.sigs)).defValue{ls}
          (E.get (Head.here.map pre.sigs)).constType{ls} := fun ls => by
        have he' : E'[.nil] ⊢ e{ls} : t{ls} := Defeq.instLevel ls he
        have c := (can_fundamental_map hrule hE (stepE E' (.def t e) ≫ pre) O he').1
        rw [hval_eq, htype_eq, ← Expr.map_instL, ← Expr.map_instL]
        exact c
      intro n Γ ls l h
      exact constOK_of_body hrule hE _ hval hbody h
    | there η =>
      have key : ConstOK E ε (η.map (stepE E' (.def t e) ≫ pre).sigs) := ih' _ _ η
      rw [head_map_comp] at key
      intro n Γ ls l h
      exact key h
  | @eq ζ' E' hD' ih =>
    intro pre kind nl η
    obtain _ | ⟨hE', _⟩ := hE₁
    cases η with
    | there η =>
      have key : ConstOK E ε (η.map (stepE E' (.inductive Eq.block) ≫ pre).sigs) :=
        ih hE' (stepE E' (.inductive Eq.block) ≫ pre) _ _ η
      rw [head_map_comp] at key
      intro n Γ ls l h
      exact key h
  | @quot ζ' E' η₀ hD' ih =>
    intro pre kind nl η
    obtain _ | ⟨hE', _⟩ := hE₁
    cases η with
    | there η =>
      have key : ConstOK E ε (η.map (stepE E' (.quot η₀) ≫ pre).sigs) :=
        ih hE' (stepE E' (.quot η₀) ≫ pre) _ _ η
      rw [head_map_comp] at key
      intro n Γ ls l h
      exact key h

end Open

theorem expr_map_id {n : Nat} (t : Expr ζ 0 n) : t.map (Env.Prefix.sigs (𝟙 E.as)) = t :=
  (Expr.functor 0 n).map_id_apply (X := ζ) t

theorem atoms_map_id (ε : Atom ζ 0 → ZFSet.{u}) : ε ∘ Atom.map (Env.Prefix.sigs (𝟙 E.as)) = ε := by
  funext x; cases x <;> rfl

/-- **The glued model of an environment of definitions, `Eq` blocks and quotients**:
the atoms exist, the environment's rules hold, and every closed term `t : A` gives the realizer
`(A, t)` of `⟦t⟧` at `⟦A⟧`. No hypothesis beyond `DEQ E` and `EnvWF E`. -/
theorem can_closed_deq (hD : DEQ E) (hE : EnvWF E) :
    ∃ ε : Atom ζ 0 → ZFSet.{u}, CEQModel E (𝟙 E.as) ε ∧ ZRules (canZ E) E ε ![] ∧
      ∀ {t A : Expr ζ 0 0}, E[.nil] ⊢ t : A → RelC (cden E ε ![] A) (cden E ε ![] t) (A, t) := by
  obtain ⟨ε, hM⟩ := ceq_model (E := E) hD (𝟙 E.as)
  have decls := ceq_decls hM hD hE (𝟙 E.as)
  rw [atoms_map_id] at decls
  have hrule : ZRules (canZ E) E ε ![] := ceq_zrules hD hM (fun η ls => decls _ _ η ls)
  have hC := ceq_constOK hrule hE hM hD hE (𝟙 E.as)
  have O := copenImg_of_const hrule hE hM (𝟙 E.as) hD (fun η => hC _ _ η)
  refine ⟨ε, hM, hrule, fun {t A} ht => ?_⟩
  have c := (can_fundamental_map hrule hE (𝟙 E.as) O ht).1
  rw [expr_map_id, expr_map_id] at c
  have r := c ![] Subst.id (fun v => v.elim0) (fun v => v.elim0) (fun v => v.elim0)
  rwa [Expr.subst_id, Expr.subst_id] at r

/-- **Reflection of closed equality proofs over a `DEQ` environment**:
a closed `h : @Eq B a b` gives `a ≡ b : B`. -/
theorem can_eq_reflect_deq (hD : DEQ E) (hE : EnvWF E) {η : Head ζ (.inductive Eq.sig)}
    {l : Level 0} {B a b h : Expr ζ 0 0} (hh : E[.nil] ⊢ h : eqTy η l B a b)
    (ha : E[.nil] ⊢ a : B) : E[.nil] ⊢ a ≡ b : B := by
  obtain ⟨ε, hM, -, hcl⟩ := can_closed_deq.{0} hD hE
  have r := hcl hh
  have A := hM.eqAtoms η
  change RelC (ε (.ind η 0 ![l] _ _)) _ _ at r
  rw [A.ind, eqCodeC, relC_mkCodeC] at r
  obtain ⟨-, -, l', B₀, a₀, b₀, hT, hab⟩ := r
  obtain ⟨k, hk⟩ := hh.regular
  exact eq_reflect_core hE hk hT hab ha

/-- **Closed elements of quotients over a `DEQ` environment are classes**: a closed
`q : Quot r` (without `Quot.sound` in the environment) is `≡ Quot.mk r a` for a closed `a`. -/
theorem can_quot_deq (hD : DEQ E) (hE : EnvWF E) {η : Head ζ .quot} {l : Level 0}
    {α r q : Expr ζ 0 0} (hq : E[.nil] ⊢ q : .quot η l α r) :
    ∃ a, E[.nil] ⊢ a : α ∧ E[.nil] ⊢ q ≡ .quotMk η l α r a : .quot η l α r := by
  obtain ⟨ε, hM, hrule, hcl⟩ := can_closed_deq.{0} hD hE
  have rr := hcl hq
  have Q := hM.quotAtoms η
  change RelC (ε (.quot η l _ _)) _ _ at rr
  rw [Q.quot, qcodeC, relC_mkCodeC] at rr
  obtain ⟨-, -, l₀, α₀, r₀, a₀, x, hx, hxa, -, hT, htm⟩ := rr
  obtain ⟨hl, hα, hr⟩ := TypeEq.quot_inj hE ctxWF_nil hT
  subst hl
  obtain ⟨k, hk⟩ := hq.regular
  obtain ⟨hαty, -⟩ := Defeq.quot_formation_inv hk
  have hVA := den_mem_VC hrule hE hαty (γ := ![]) (fun v => v.elim0)
  have ha₀ : E[.nil] ⊢ a₀ : α₀ := ((sat_of_mem_VC E hVA) _ _ _ hxa).1
  have hαα : E[.nil] ⊢ α ≡ α₀ : .sort l := hα
  have ha : E[.nil] ⊢ a₀ : α := TypeEq.conv (TypeEq.ofDefEq hα.symm) ha₀
  exact ⟨a₀, ha, htm.trans (Defeq.quotMkDF hαα hr ha).symm⟩


end NaturalModel.Can
