import Middle.FrontProg.Check

/-!
# λ□ evaluation under an extended environment

`LBEval.append`: an evaluation in `L` is one in `L ++ X`; the rules read the environment only
through lookups that succeed, and a lookup that succeeds in `L` returns the same entry in `L ++ X`.
The front theorem relates the binary environment to the unary one extended by the inductive blocks
that only the binary erasure declares (`extInds`: `Bool`, registered by the `.machine` erasure of
`Nat.casesOn`). Reference: `weakening_env_eval` (`MR E/EWcbvEval.v`), for an extension at the end.
-/

open Lean EraseProof

namespace Middle.FrontProg

variable {L X : GlobalDeclarations}

theorem find?_append_some {p : Kername × GlobalDecl → Bool} {e : Kername × GlobalDecl}
    (h : L.find? p = some e) : (L ++ X).find? p = some e := by
  rw [List.find?_append, h]; rfl

theorem lookupConst_append {c : Kername} {d : ConstantBody} (h : lookupConst L c = some d) :
    lookupConst (L ++ X) c = some d := by
  unfold lookupConst at h ⊢
  split at h
  · rename_i k cb hf
    cases h
    rw [find?_append_some hf]
  · cases h

theorem lookupInd_append {i : InductiveId} {r : MutualInductiveBody × OneInductiveBody}
    (h : lookupInd L i = some r) : lookupInd (L ++ X) i = some r := by
  unfold lookupInd at h ⊢
  split at h
  · rename_i k mib hf
    rw [find?_append_some hf]
    exact h
  · cases h

theorem lookupCtor_append {i : InductiveId} {c : Nat}
    {r : MutualInductiveBody × OneInductiveBody × ConstructorBody} (h : lookupCtor L i c = some r) :
    lookupCtor (L ++ X) i c = some r := by
  unfold lookupCtor at h ⊢
  cases hl : lookupInd L i with
  | none => rw [hl] at h; cases h
  | some x =>
    rw [hl] at h
    rw [lookupInd_append hl]
    exact h

theorem ctorIsPropParsDecl_append {i : InductiveId} {c : Nat} {r : Bool × Nat × ConstructorBody}
    (h : ctorIsPropParsDecl L i c = some r) : ctorIsPropParsDecl (L ++ X) i c = some r := by
  unfold ctorIsPropParsDecl at h ⊢
  cases hl : lookupCtor L i c with
  | none => rw [hl] at h; cases h
  | some x => rw [hl] at h; rw [lookupCtor_append hl]; exact h

theorem indIsPropAndPars_append {i : InductiveId} {r : Bool × Nat}
    (h : indIsPropAndPars L i = some r) : indIsPropAndPars (L ++ X) i = some r := by
  unfold indIsPropAndPars at h ⊢
  cases hl : lookupInd L i with
  | none => rw [hl] at h; cases h
  | some x => rw [hl] at h; rw [lookupInd_append hl]; exact h

theorem lbAtom_append {fl : WcbvFlags} {t : LBTerm} (h : lbAtom fl L t = true) :
    lbAtom fl (L ++ X) t = true := by
  cases t <;> simp only [lbAtom] at h ⊢ <;> try exact h
  rename_i ind c args
  cases args with
  | nil =>
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h ⊢
    obtain ⟨h1, r, hr⟩ := h
    exact ⟨h1, r, lookupCtor_append hr⟩
  | cons => exact h

/-- **An evaluation in `L` is one in `L ++ X`.** -/
theorem LBEval.append {fl : WcbvFlags} {t v : LBTerm} (h : LBEval fl L t v) :
    LBEval fl (L ++ X) t v := by
  induction h using EraseProof.LBEval.ind with
  | box _ _ ih1 ih2 => exact .box ih1 ih2
  | beta _ _ _ ih1 ih2 ih3 => exact .beta ih1 ih2 ih3
  | zeta _ _ ih1 ih2 => exact .zeta ih1 ih2
  | iota h1 _ h3 h4 h5 h6 _ ih1 ih2 =>
    exact .iota h1 ih1 (ctorIsPropParsDecl_append h3) h4 h5 h6 ih2
  | iotaBlock h1 _ h3 h4 h5 h6 _ ih1 ih2 =>
    exact .iotaBlock h1 ih1 (ctorIsPropParsDecl_append h3) h4 h5 h6 ih2
  | iotaSing h1 _ h3 h4 _ ih1 ih2 => exact .iotaSing h1 ih1 (indIsPropAndPars_append h3) h4 ih2
  | fix h1 _ _ h4 _ ih1 ih2 ih3 => exact .fix h1 ih1 ih2 h4 ih3
  | fixValue h1 _ _ h4 h5 ih1 ih2 => exact .fixValue h1 ih1 ih2 h4 h5
  | fix' h1 _ h3 _ _ ih1 ih2 ih3 => exact .fix' h1 ih1 h3 ih2 ih3
  | delta h1 h2 _ ih => exact .delta (lookupConst_append h1) h2 ih
  | proj h1 _ h3 h4 h5 _ ih1 ih2 => exact .proj h1 ih1 (ctorIsPropParsDecl_append h3) h4 h5 ih2
  | projBlock h1 _ h3 h4 h5 _ ih1 ih2 =>
    exact .projBlock h1 ih1 (ctorIsPropParsDecl_append h3) h4 h5 ih2
  | projProp h1 _ h3 ih => exact .projProp h1 ih (indIsPropAndPars_append h3)
  | construct h1 h2 _ h4 _ ih1 ih2 => exact .construct h1 (lookupCtor_append h2) ih1 h4 ih2
  | constructBlock h1 h2 h3 _ ih =>
    exact .constructBlock h1 (lookupCtor_append h2) h3 (ih.imp fun _ _ ⟨_, h⟩ => h)
  | appCong _ h2 _ ih1 ih2 => exact .appCong ih1 h2 ih2
  | prim => exact .prim
  | atom h => exact .atom (lbAtom_append h)

/-- The inductive blocks of `LM` whose kername `LP` does not have. -/
def extInds (LP LM : GlobalDeclarations) : GlobalDeclarations :=
  LM.filter fun e => (match e.2 with
    | .inductiveDecl _ => true
    | .constantDecl _ => false) && (LP.find? (·.1 == e.1)).isNone

end Middle.FrontProg
