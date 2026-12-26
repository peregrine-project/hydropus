import CaseTrees.Indexed.NatBlock

/-!
# A typed test: `Fin 0 → Nat`

In every well-formed environment whose heads `ηN`, `ηE`, `ηF` have the blocks of `Nat`, `Eq` and
`Fin` (`Fin : Nat → Type`, `fzero {m} : Fin (m+1)`, `fsucc {m} (i : Fin m) : Fin (m+1)`), the case
tree of `fun (x : Fin 0) => nomatch x` (both branches absurd: `m+1 = 0`) is typed
(`fin0_typed`, through `ITyped.split'`), hence its elaboration, a `Fin.rec` whose minor premises
are `noConfusion` terms, is well typed (`fin0_elab_typed`). It has no clause.
-/

namespace CaseTrees.Indexed.TestTyped

open Metalean EqBlock NatBlock

abbrev finSig : IndSig :=
  { nlevels := 0, nparams := 0, nsorts := 1, nindices := fun _ => 1, nctors := fun _ => 2,
    ctors := fun _ c => if c.val = 0 then NatBlock.csig 1 0 else NatBlock.csig 1 1 }

theorem fin_hidx : ∀ s', finSig.nindices s' = 1 := fun _ => rfl

variable {ζ : Sigs}

/-- `inductive Fin : Nat → Type | fzero {m} : Fin (m+1) | fsucc {m} (i : Fin m) : Fin (m+1)`. -/
@[reducible] def finBlock (ηN : Head ζ (.inductive natSig)) : Inductive ζ finSig where
  params := .nil
  indices _ := (Ctx.nil : Ctx ζ 0 0 0).snoc (natT ηN)
  level := .succ .zero
  ctors _ c := match c with
    | ⟨0, _⟩ => { ordinary := fun _ => ⟨natT ηN, .succ .zero⟩, recursive := fun f => f.elim0,
                  targetIndices := fun _ => succT ηN (.var ⟨0, by simp⟩) }
    | ⟨1, _⟩ => { ordinary := fun _ => ⟨natT ηN, .succ .zero⟩,
                  recursive := fun _ => ⟨.nil, fun _ => .var ⟨0, by simp⟩⟩,
                  targetIndices := fun _ => succT ηN (.var ⟨0, by simp⟩) }

variable {E : Env ζ} {ηN : Head ζ (.inductive natSig)} {ηE : Head ζ (.inductive eqSig)}
  {ηF : Head ζ (.inductive finSig)}

def finT (ηF : Head ζ (.inductive finSig)) {ℓ n : Nat} (i : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ind ηF 0 Fin.elim0 Fin.elim0 ![i]

theorem natT_wkN {ℓ n : Nat} (k : Nat) : (natT ηN : Expr ζ ℓ n).wkN k = natT ηN := by
  rw [Expr.wkN_eq_rename, ← Expr.subst_vars, natT_subst]

theorem zeroT_wkN {ℓ n : Nat} (k : Nat) : (zeroT ηN : Expr ζ ℓ n).wkN k = zeroT ηN := by
  rw [Expr.wkN_eq_rename, ← Expr.subst_vars, zeroT_subst]

theorem natT_instL {ℓ ℓ' n : Nat} (ls : Param ℓ → Level ℓ') :
    (natT ηN : Expr ζ ℓ n){ls} = natT ηN := by
  unfold natT
  simp only [Expr.inst_ind]
  congr 1 <;> funext i <;> exact i.elim0

theorem finIndexType (hbF : (E.get ηF).block = finBlock ηN) {ℓ n : Nat}
    (ls : Fin 0 → Level ℓ) (ps : Fin 0 → Expr ζ ℓ n) (is : Fin 1 → Expr ζ ℓ n) (i : Fin 1) :
    (E.get ηF).block.indexType ls 0 ps is i = natT ηN := by
  rw [hbF]
  fin_cases i
  show ((natT ηN : Expr ζ 0 0){ls}).subst _ = _
  rw [natT_instL, natT_subst]

theorem succT_instL {ℓ ℓ' n : Nat} (ls : Param ℓ → Level ℓ') (a : Expr ζ ℓ n) :
    (succT ηN a){ls} = succT ηN a{ls} := by
  unfold succT
  simp only [Expr.inst_ctor]
  congr 1 <;> funext i
  · exact i.elim0
  · exact i.elim0
  · exact i.elim0
  · fin_cases i; rfl

theorem finCtorIdx (hbF : (E.get ηF).block = finBlock ηN) {ℓ n : Nat} (c : Fin 2) :
    ctorIdx E ηF 0 fin_hidx c (Fin.elim0 : Fin 0 → Level ℓ) (Fin.elim0 : Fin 0 → Expr ζ ℓ n) =
      succT ηN ((finSig.ctors 0 c).fieldOrdinary ⟨0, by simp only [finSig]; split <;> simp⟩) := by
  unfold ctorIdx Ctor.targetIndex
  rw [hbF]
  match c with
  | ⟨0, _⟩ =>
    dsimp only [finBlock]
    rw [succT_instL, succT_subst]
    rfl
  | ⟨1, _⟩ =>
    dsimp only [finBlock]
    rw [succT_instL, succT_subst]
    rfl

theorem finRecAllowed (hbF : (E.get ηF).block = finBlock ηN) {ℓ : Nat} (w : Level ℓ) :
    (E.get ηF).block.RecAllowed w := by
  rw [hbF]
  exact Or.inl (Or.inr fun ν => by simp [Level.one])

/-- The field `m` of either constructor is a natural number. -/
theorem finField_typed (hE : EnvWF E) (hbF : (E.get ηF).block = finBlock ηN) {ℓ : Nat}
    (s' : Fin 1) (c : Fin 2) :
    E[(Ctx.nil : Ctx ζ ℓ 0 0) ++ ((E.get ηF).block.ctors s' c).fieldTele ηF
      (Fin.elim0 : Fin 0 → Level ℓ) (Fin.elim0 : Fin 0 → Expr ζ ℓ 0)] ⊢
      (finSig.ctors s' c).fieldOrdinary ⟨0, by simp only [finSig]; split <;> simp⟩ : natT ηN := by
  have hBlk := (hE.entryWF ηF).block
  have h := (hBlk.ctors s' c).fieldOrdinary ⟨0, by simp only [finSig]; split <;> simp⟩
    (Γ := (Ctx.nil : Ctx ζ ℓ 0 0)) (ls := (Fin.elim0 : Fin 0 → Level ℓ))
    (ps := (Fin.elim0 : Fin 0 → Expr ζ ℓ 0)) (fun p => p.elim0)
  obtain rfl : s' = 0 := Subsingleton.elim _ _
  rw [hbF] at h ⊢
  match c with
  | ⟨0, _⟩ =>
    dsimp only [finBlock] at h
    simpa [natT_instL, natT_subst, Ctor.ordinaryFieldExpr, Ctor.fieldType] using h
  | ⟨1, _⟩ =>
    dsimp only [finBlock] at h
    simpa [natT_instL, natT_subst, Ctor.ordinaryFieldExpr, Ctor.fieldType] using h

section Tree
variable (ηN ηE ηF) (Q : EqPkg E 0)

@[reducible] def fin0M : (s' : Fin finSig.nsorts) → Fin (finSig.nctors s') → Nat :=
  fun s' c => 0 + (finSig.ctors s' c).nfields + (finSig.ctors s' c).nrecFields + 1

/-- The absurd branch of constructor `c`: `noConfusion` on `succ m = 0` (through `Eq.symm`). -/
def fin0Absurd (s' : Fin finSig.nsorts) (c : Fin (finSig.nctors s')) : Expr ζ 0 (fin0M s' c) :=
  noConfZS ηN ηE (.succ .zero) (natT ηN)
    ((finSig.ctors s' c).fieldOrdinary ⟨0, by simp only [finSig]; split <;> simp⟩).wk
    (symmT ηE (.succ .zero) (natT ηN)
      (succT ηN ((finSig.ctors s' c).fieldOrdinary ⟨0, by simp only [finSig]; split <;> simp⟩).wk)
      (zeroT ηN) (.var (Fin.last _)))

/-- `fun (x : Fin 0) => (nomatch x : Nat)`. -/
def fin0Tree : ICT ζ 0 1 :=
  .split ηF 0 fin_hidx Fin.elim0 (.succ .zero) (.succ .zero) (.succ .zero) Fin.elim0
    ![zeroT ηN] (natT ηN)
    (imotive E Q ηF 0 fin_hidx Fin.elim0 (.succ .zero) Fin.elim0 (zeroT ηN) (natT ηN) (natT ηN))
    (natT ηN) (fin0M)
    (fun s' c => branchCtx E Q Ctx.nil ηF s' fin_hidx c Fin.elim0 (.succ .zero) Fin.elim0
      (zeroT ηN) (natT ηN))
    (fun _ _ => Unifier.id _)
    (fun s' c => .absurd (fin0Absurd ηN ηE s' c))

end Tree

section Typed
variable (hE : EnvWF E) (hbN : (E.get ηN).block = natBlock) (hbE : (E.get ηE).block = eqBlock)
  (hbF : (E.get ηF).block = finBlock ηN)
include hE hbN hbE hbF

/-- **The tree is typed**: `x : Fin 0 ⊢ fin0Tree : Nat`. -/
theorem fin0_typed :
    ITyped E (eqPkg hE hbE) (Ctx.nil.snoc (.ind ηF 0 Fin.elim0 Fin.elim0 ![zeroT ηN]))
      (fin0Tree ηN ηE ηF (eqPkg hE hbE)) (natT ηN).wk := by
  have hΓ : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ ok := .nil
  have hBlk := (hE.entryWF ηF).block
  have hN : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n}, E[Γ] ⊢ natT ηN : .sort (.succ .zero) :=
    natT_typed hbN
  refine ITyped.split' hE hΓ (fun s' => Subsingleton.elim _ _) (finRecAllowed hbF _)
    (fun p => p.elim0) ?his hN (zeroT_typed hbN) ?hAidx hN ?hcidx (fun _ _ => Unifier.id_ok)
    ?hunif ?hbr
  case his =>
    intro i
    rw [finIndexType hbF]
    fin_cases i
    exact zeroT_typed hbN
  case hAidx =>
    rw [finIndexType hbF]
    exact hN
  case hcidx =>
    intro s' c
    obtain rfl : s' = 0 := Subsingleton.elim _ _
    rw [natT_wkN, natT_wkN, finCtorIdx hbF]
    exact succT_typed hbN (finField_typed hE hbF 0 c)
  case hunif =>
    intro s' c h
    simp [ICT.isAbsurd] at h
  case hbr =>
    intro s' c
    obtain rfl : s' = 0 := Subsingleton.elim _ _
    refine ITyped.absurd ?_
    have hF := ((hBlk.ctors 0 c).fieldTele rfl hΓ (ls := Fin.elim0) (ps := Fin.elim0)
      (fun p => p.elim0)).appendCtxWF hΓ
    have ha := finField_typed (ℓ := 0) hE hbF 0 c
    have hctx : branchCtx E (eqPkg hE hbE) Ctx.nil ηF 0 fin_hidx c Fin.elim0 (.succ .zero)
        Fin.elim0 (zeroT ηN) (natT ηN) =
        Ctx.snoc ((Ctx.nil : Ctx ζ 0 0 0) ++ ((E.get ηF).block.ctors 0 c).fieldTele ηF
          (Fin.elim0 : Fin 0 → Level 0) (Fin.elim0 : Fin 0 → Expr ζ 0 0)) (eqT ηE (.succ .zero) (natT ηN)
          (succT ηN ((finSig.ctors 0 c).fieldOrdinary ⟨0, by simp only [finSig]; split <;> simp⟩))
          (zeroT ηN)) := by
      unfold branchCtx branchEq
      rw [natT_wkN, natT_wkN, zeroT_wkN, zeroT_wkN, finCtorIdx hbF]
      rfl
    have hP := eqT_congr hbE hN (succT_typed hbN ha) (zeroT_typed hbN)
    have hΔ := hF.snoc ⟨_, hP⟩
    have he := CtxWF.varLast hΔ
    rw [← Expr.subst_wk, eqT_subst, natT_subst, succT_subst, zeroT_subst, Expr.subst_wk] at he
    have haw := ha.wk (eqT ηE (.succ .zero) (natT ηN)
      (succT ηN ((finSig.ctors 0 c).fieldOrdinary ⟨0, by simp only [finSig]; split <;> simp⟩))
      (zeroT ηN))
    rw [natT_wk] at haw
    have hsymm := symmT_typed hE hbE hΔ hN (succT_typed hbN haw) (zeroT_typed hbN) he
    have h := noConfZS_typed hE hbN hbE hΔ hN haw hsymm
    show E[branchCtx E (eqPkg hE hbE) Ctx.nil ηF 0 fin_hidx c Fin.elim0 (.succ .zero)
        Fin.elim0 (zeroT ηN) (natT ηN)] ⊢ fin0Absurd ηN ηE 0 c : _
    rw [hctx]
    unfold branchType
    simp only [Unifier.id, Expr.subst_id]
    rw [natT_wkN, natT_wkN, natT_wk]
    exact h

/-- **Its elaboration is well typed**: a `Fin.rec` with motive `fun j y => j = 0 → Nat`,
minor premises `noConfusion` terms, applied to `refl 0`. -/
theorem fin0_elab_typed :
    E[Ctx.nil.snoc (.ind ηF 0 Fin.elim0 Fin.elim0 ![zeroT ηN])] ⊢
      ielab E (eqPkg hE hbE) (fin0Tree ηN ηE ηF (eqPkg hE hbE)) : (natT ηN).wk := by
  refine ielab_typed hE (fin0_typed hE hbN hbE hbF) ?_
  have hi : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ Expr.ind ηF 0 Fin.elim0 Fin.elim0 ![zeroT ηN] :
      .sort (E.get ηF).block.level{Fin.elim0} :=
    Defeq.indDF (fun p => p.elim0) (fun i => by
      rw [finIndexType hbF]; fin_cases i; exact zeroT_typed hbN)
  have hnil : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ ok := .nil
  exact hnil.snoc ⟨_, hi⟩

omit hbN hbF in
/-- It has no clause. -/
theorem fin0_clauses :
    iclauses E (Ctx.nil.snoc (.ind ηF 0 Fin.elim0 Fin.elim0 ![zeroT ηN]))
      (fin0Tree ηN ηE ηF (eqPkg hE hbE)) = [] := by
  simp only [fin0Tree, iclauses]
  rw [show List.finRange (finSig.nctors 0) = [0, 1] from rfl]
  simp

end Typed

end CaseTrees.Indexed.TestTyped
