import Middle.InstSpec.Prune
import Middle.Shrink.One.Sim

/-!
# Removal of the unreached declarations, for the strict binary semantics

`table` reads all declarations, and an unreached one can take a type out of the table (`instAddNat := ⟨Nat.add⟩`, or a constructor without arguments).
So the pass runs on `pruneC p` (`Middle/Shrink/One/Defs.lean`). `prune_evalS` is `Middle.InstSpec.prune_eval` for `LBEvalS`, with realised axioms.
-/

open Lean EraseProof
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS)
open AsmNat (isRAxApp)

namespace Middle.One

open Middle.InstSpec
open Middle.LBoxNat

variable {R : Realizer} {S : List Kername} {L : GlobalDeclarations}

/-- The encoding of a number has no constant. -/
theorem constsIn_enc (n : Nat) : constsIn L (AsmNat.enc n) = true := by
  simp only [AsmNat.enc]
  split
  · rfl
  · simp only [AsmNat.limbVal, constsIn]
    refine constsIn_mkApps.mpr ⟨rfl, fun a ha => ?_⟩
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp ha
    rfl

theorem constsIn_rval {I : InductiveId → Bool} {t : LBTerm} (h : RVal I t) : constsIn L t = true := by
  induction h with
  | prim | box => rfl
  | enc n => exact constsIn_enc n
  | ctor _ _ ih => exact constsIn_mkApps.mpr ⟨rfl, ih⟩

/-- **An evaluation of a term with reached constants is one in the pruned environment**, and the constants of the value are reached. -/
theorem prune_evalS [W : RealizerWF R] (hS : closedNames L S = true) {t v : LBTerm} (hev : LBEvalS R defaultFlags L t v)
    (h : constsIn (nameEnv S) t = true) : LBEvalS R defaultFlags (pruneEnv S L) t v ∧ constsIn (nameEnv S) v = true := by
  induction hev with
  | box h₁ h₂ ih₁ ih₂ =>
    simp only [constsIn, Bool.and_eq_true] at h
    exact ⟨.box (ih₁ h.1).1 (ih₂ h.2).1, rfl⟩
  | beta h₁ hn h₂ h₃ ih₁ ih₂ ih₃ =>
    simp only [constsIn, Bool.and_eq_true] at h
    obtain ⟨e₁, c₁⟩ := ih₁ h.1
    obtain ⟨e₂, c₂⟩ := ih₂ h.2
    obtain ⟨e₃, c₃⟩ := ih₃ (constsIn_csubst c₂ _ 0 c₁)
    exact ⟨.beta e₁ hn e₂ e₃, c₃⟩
  | zeta h₁ h₂ ih₁ ih₂ =>
    simp only [constsIn, Bool.and_eq_true] at h
    obtain ⟨e₁, c₁⟩ := ih₁ h.1
    obtain ⟨e₂, c₂⟩ := ih₂ (constsIn_csubst c₁ _ 0 h.2)
    exact ⟨.zeta e₁ e₂, c₂⟩
  | iota hf h₂ h₃ h₄ h₅ h₆ h₇ ihd ihr =>
    simp only [constsIn, Bool.and_eq_true] at h
    obtain ⟨e₁, c₁⟩ := ihd h.1
    have hargs := (constsIn_mkApps.mp c₁).2
    obtain ⟨e₂, c₂⟩ := ihr (constsIn_substl _ _ (fun u hu => hargs u (List.mem_of_mem_drop (List.mem_reverse.mp hu)))
      (constsInB_mem h.2 (List.mem_of_getElem? h₄)))
    exact ⟨.iota hf e₁ (ctorIsPropParsDecl_prune h₃) h₄ h₅ h₆ e₂, c₂⟩
  | iotaSing hf h₂ h₃ h₄ h₅ ihd ihr =>
    simp only [constsIn, Bool.and_eq_true] at h
    obtain ⟨e₁, -⟩ := ihd h.1
    subst h₄
    have hb := constsInB_mem h.2 (List.mem_cons_self ..)
    obtain ⟨e₂, c₂⟩ := ihr (constsIn_substl _ _ (fun u hu => by rw [List.eq_of_mem_replicate hu]; rfl) hb)
    exact ⟨.iotaSing hf e₁ (indIsPropAndPars_prune h₃) rfl e₂, c₂⟩
  | fix hf h₁ h₂ hunf h₃ ih₁ ih₂ ih₃ =>
    simp only [constsIn, Bool.and_eq_true] at h
    obtain ⟨e₁, c₁⟩ := ih₁ h.1
    obtain ⟨e₂, c₂⟩ := ih₂ h.2
    obtain ⟨cfix, cargs⟩ := constsIn_mkApps.mp c₁
    have cfn := constsIn_cunfoldFix (by simpa only [constsIn] using cfix) hunf
    obtain ⟨e₃, c₃⟩ := ih₃ (by
      simp only [constsIn, Bool.and_eq_true]
      exact ⟨constsIn_mkApps.mpr ⟨cfn, cargs⟩, c₂⟩)
    exact ⟨.fix hf e₁ e₂ hunf e₃, c₃⟩
  | fixValue hf h₁ h₂ hunf hlt ih₁ ih₂ =>
    simp only [constsIn, Bool.and_eq_true] at h
    obtain ⟨e₁, c₁⟩ := ih₁ h.1
    obtain ⟨e₂, c₂⟩ := ih₂ h.2
    refine ⟨.fixValue hf e₁ e₂ hunf hlt, ?_⟩
    simp only [constsIn, Bool.and_eq_true]
    exact ⟨c₁, c₂⟩
  | fix' hb => cases hb
  | @delta c decl body res hc hbody h₁ ih =>
    have hd : declared (nameEnv S) c = true := by simpa only [constsIn] using h
    have hcl := List.all_eq_true.mp hS c (declared_nameEnv hd)
    have hb : bodyOf L c = some body := by simp [bodyOf, hc, hbody]
    rw [hb] at hcl
    obtain ⟨e₁, c₁⟩ := ih hcl
    exact ⟨.delta (lookupConst_prune hd hc) hbody e₁, c₁⟩
  | proj hf h₁ h₂ h₃ hget h₄ ihd ihr =>
    simp only [constsIn] at h
    obtain ⟨e₁, c₁⟩ := ihd h
    obtain ⟨e₂, c₂⟩ := ihr ((constsIn_mkApps.mp c₁).2 _ (List.mem_of_getElem? hget))
    exact ⟨.proj hf e₁ (ctorIsPropParsDecl_prune h₂) h₃ hget e₂, c₂⟩
  | projProp hf h₁ h₂ ih =>
    simp only [constsIn] at h
    exact ⟨.projProp hf (ih h).1 (indIsPropAndPars_prune h₂), rfl⟩
  | construct hf hl h₁ hlt h₂ ih₁ ih₂ =>
    simp only [constsIn, Bool.and_eq_true] at h
    obtain ⟨e₁, c₁⟩ := ih₁ h.1
    obtain ⟨e₂, c₂⟩ := ih₂ h.2
    refine ⟨.construct hf (lookupCtor_prune hl) e₁ hlt e₂, ?_⟩
    simp only [constsIn, Bool.and_eq_true]
    exact ⟨c₁, c₂⟩
  | appCong h₁ hnot =>
    simp only [defaultFlags, ite_true] at hnot
    rw [evalS_shape h₁] at hnot; cases hnot
  | prim => exact ⟨.prim, h⟩
  | atom ha => exact ⟨.atom (lbAtom_prune ha), h⟩
  | axConst h₁ h₂ h₃ => exact ⟨.axConst (lookupConst_prune (by simpa only [constsIn] using h) h₁) h₂ h₃, h⟩
  | axPartial h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    simp only [constsIn, Bool.and_eq_true] at h
    obtain ⟨e₁, c₁⟩ := ih₁ h.1
    obtain ⟨e₂, c₂⟩ := ih₂ h.2
    obtain ⟨cc, cv⟩ := constsIn_mkApps.mp c₁
    refine ⟨.axPartial e₁ (lookupConst_prune (by simpa only [constsIn] using cc) h₂) h₃ h₄ e₂, constsIn_mkApps.mpr ⟨cc, fun x hx => ?_⟩⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact cv x hx
    · rw [List.mem_singleton.mp hx]; exact c₂
  | axFull h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    simp only [constsIn, Bool.and_eq_true] at h
    obtain ⟨e₁, c₁⟩ := ih₁ h.1
    obtain ⟨cc, -⟩ := constsIn_mkApps.mp c₁
    exact ⟨.axFull e₁ (lookupConst_prune (by simpa only [constsIn] using cc) h₂) h₃ h₄ (ih₂ h.2).1 h₆, constsIn_rval (W.res h₃ h₆)⟩

/-- **The pruned program has the strict values**, also for a term `t` over the environment whose constants the program reaches. -/
theorem pruneC_eval [RealizerWF R] {p : GlobalDeclarations × LBTerm} {t v : LBTerm}
    (ht : constsIn (nameEnv (reachNames p)) p.2 = true → constsIn (nameEnv (reachNames p)) t = true)
    (h : LBEvalS R defaultFlags p.1 t v) : LBEvalS R defaultFlags (pruneC p).1 t v := by
  unfold pruneC
  split
  · rename_i hc
    simp only [reachOK, Bool.and_eq_true] at hc
    exact (prune_evalS hc.1.2 h (ht hc.1.1)).1
  · exact h

/-- **The pruned program has the same types of data.** -/
theorem pruneC_data (p : GlobalDeclarations × LBTerm) {i : InductiveId} (hi : dataBlocks.contains i.mutualBlockName = true) :
    lookupInd (pruneC p).1 i = lookupInd p.1 i := by
  unfold pruneC
  split
  · rename_i hc
    simp only [reachOK, Bool.and_eq_true] at hc
    have hd := List.all_eq_true.mp hc.2 _ (List.contains_iff_mem.mp hi)
    have key : (pruneEnv (reachNames p) p.1).find? (·.1 == i.mutualBlockName) = p.1.find? (·.1 == i.mutualBlockName) ∨
        p.1.find? (·.1 == i.mutualBlockName) = none ∧ (pruneEnv (reachNames p) p.1).find? (·.1 == i.mutualBlockName) = none := by
      cases e : p.1.find? (·.1 == i.mutualBlockName) with
      | none =>
        refine .inr ⟨rfl, List.find?_eq_none.mpr fun x hx => List.find?_eq_none.mp e x (List.mem_filter.mp hx).1⟩
      | some d =>
        obtain ⟨kn, d⟩ := d
        cases d with
        | constantDecl _ => simp only [e] at hd; cases hd
        | inductiveDecl _ => exact .inl (find?_filter_of e rfl)
    show lookupInd (pruneEnv (reachNames p) p.1) i = lookupInd p.1 i
    unfold lookupInd
    rcases key with e | ⟨e, e'⟩
    · rw [e]
    · rw [e, e']
  · rfl

theorem pruneC_main (p : GlobalDeclarations × LBTerm) : (pruneC p).2 = p.2 := by
  unfold pruneC; split <;> rfl

theorem pruneC_length (p : GlobalDeclarations × LBTerm) : (pruneC p).1.length ≤ p.1.length := by
  unfold pruneC
  split
  · exact List.length_filter_le _ _
  · exact Nat.le_refl _

end Middle.One
