import EraseProof.Machine.DepClosedA
import Pipeline.Spec.MachineA

/-!
# The value of a comparison at a dependency-closed sub-environment

The rule of `SrcEvalMA` for `Nat.decEq`, `Nat.decLt` and `Nat.decLe` gives a value that names
`Decidable`, `Decidable.intro`, `Nat` and the proposition of the comparison, when these are declared
(`decDeclB`). `decDeclB_down`: a sub-environment closed under dependencies (`DepClosedA`) that
declares the operation declares them as well: the type of the operation refers to them, directly or
through definitions that the closure reads. `decDeclB_up` is the other direction.
`resExprA_restrict`: the results of the table are the same in the sub-environment and their constants
lie in it.

Counterpart: weakening of the global environment for evaluation (MetaRocq's `eval_weakening`,
`MR E/EWcbvEval.v`), read in the restricting direction.
-/

open Lean Erasure EraseProof
open EraseProof.Extend EraseProof.Restrict
open Pipeline.Spec

namespace EraseProof.Machine

/-- A constant that occurs in a term satisfies what all its constants satisfy. -/
theorem constsIn_of_mentions {p : Name → Prop} {n : Name} :
    ∀ {e : Lean.Expr}, mentions n e = true → ConstsIn p e → p n
  | .const c _, h, hc => by
    simp only [mentions, beq_iff_eq] at h
    exact h ▸ hc
  | .app f a, h, hc => by
    simp only [mentions, Bool.or_eq_true] at h
    exact h.elim (constsIn_of_mentions · hc.1) (constsIn_of_mentions · hc.2)
  | .lam _ t b _, h, hc => by
    simp only [mentions, Bool.or_eq_true] at h
    exact h.elim (constsIn_of_mentions · hc.1) (constsIn_of_mentions · hc.2)
  | .forallE _ t b _, h, hc => by
    simp only [mentions, Bool.or_eq_true] at h
    exact h.elim (constsIn_of_mentions · hc.1) (constsIn_of_mentions · hc.2)
  | .letE _ t v b _, h, hc => by
    simp only [mentions, Bool.or_eq_true] at h
    exact h.elim (fun h => h.elim (constsIn_of_mentions · hc.1) (constsIn_of_mentions · hc.2.1))
      (constsIn_of_mentions · hc.2.2)
  | .mdata _ e, h, hc => by
    simp only [mentions] at h
    exact constsIn_of_mentions h hc
  | .proj S _ e, h, hc => by
    simp only [mentions, Bool.or_eq_true, beq_iff_eq] at h
    exact h.elim (fun h => h ▸ hc.1) (constsIn_of_mentions · hc.2)
  | .bvar _, h, _ => by simp [mentions] at h
  | .fvar _, h, _ => by simp [mentions] at h
  | .mvar _, h, _ => by simp [mentions] at h
  | .sort _, h, _ => by simp [mentions] at h
  | .lit _, h, _ => by simp [mentions] at h

/-- An atom is declared, and not as a recursor. -/
theorem isAtom_decl {σ : EvalEnv} {c : Name} (h : σ.isAtom c = true) :
    ∃ ci, findDecl σ.decls c = some ci ∧ ∀ rv, ci ≠ .recInfo rv := by
  unfold EvalEnv.isAtom at h
  split at h
  · rename_i ci hci
    refine ⟨ci, hci, ?_⟩
    rintro rv rfl
    simp [OwnRules] at h
  · cases h

variable {D P : List ConstantInfo} {ax a : ConstantInfo → Bool} {rp : ConstantInfo → Option Lean.Expr}

/-- The path of definitions from a type to the proposition of a comparison, from the sub-environment
to the program. -/
theorem viaB_up (hsub : SubEnv D P) (hcl : DepClosedA D ax) {h : Name} :
    ∀ {path : List Name} {e : Lean.Expr}, viaB ⟨D, a, rp⟩ h path e = true →
      viaB ⟨P, a, rp⟩ h path e = true
  | [], _, hv => hv
  | i :: is, e, hv => by
    simp only [viaB, Bool.and_eq_true] at hv ⊢
    refine ⟨hv.1, ?_⟩
    have h2 := hv.2
    split at h2
    · rename_i d hd
      have hiD : (findDecl D i).isSome := by rw [hd]; rfl
      rw [← findDecl_agree hsub hiD, hd]
      simp only [Bool.and_eq_true] at h2 ⊢
      refine ⟨⟨h2.1.1, ?_⟩, viaB_up hsub hcl h2.2⟩
      rw [← ExtA.casesOn?_agreeA hsub hcl hiD a a]
      exact h2.1.2
    · cases h2

/-- The path of definitions from a type of the sub-environment to the proposition of a comparison,
from the program to the sub-environment; the proposition's inductive lies in the sub-environment. The values of the definitions of the path are
read by the closure (`hax`). -/
theorem viaB_down (hsub : SubEnv D P) (hcl : DepClosedA D ax) {h : Name} :
    ∀ {path : List Name} {e : Lean.Expr}, (∀ ci : ConstantInfo, ci.name ∈ path → a ci = false → ax ci = false) →
      ConstsIn (fun c => (findDecl D c).isSome) e →
      viaB ⟨P, a, rp⟩ h path e = true →
      viaB ⟨D, a, rp⟩ h path e = true ∧ (findDecl D h).isSome
  | [], _, _, hc, hv => ⟨hv, constsIn_of_mentions (p := fun c => (findDecl D c).isSome) hv hc⟩
  | i :: is, e, hax, hc, hv => by
    simp only [viaB, Bool.and_eq_true] at hv ⊢
    have hiD : (findDecl D i).isSome :=
      constsIn_of_mentions (p := fun c => (findDecl D c).isSome) hv.1 hc
    have h2 := hv.2
    rw [← findDecl_agree hsub hiD] at h2
    split at h2
    · rename_i d hd
      simp only [Bool.and_eq_true] at h2
      have hcas := h2.1.2
      rw [← ExtA.casesOn?_agreeA hsub hcl hiD a a] at hcas
      have hval : ConstsIn (fun c => (findDecl D c).isSome) d.value := by
        refine (hcl _ (findDecl_eq_some hd).1).1 _ (.inr (.inl ⟨d, rfl, rfl, ?_⟩)) (.inl ?_)
        · have hn : d.name = i := (findDecl_eq_some hd).2
          rw [hn]
          exact hcas
        · exact hax _ (by rw [(findDecl_eq_some hd).2]; exact List.mem_cons_self) (by simpa using h2.1.1)
      obtain ⟨h3, h4⟩ := viaB_down hsub hcl (fun ci hci => hax ci (List.mem_cons_of_mem _ hci)) hval h2.2
      refine ⟨⟨hv.1, ?_⟩, h4⟩
      simp only [Bool.and_eq_true]
      exact ⟨⟨h2.1.1, hcas⟩, h3⟩
    · cases h2

/-- `decDeclB` from the sub-environment to the program. -/
theorem decDeclB_up (hsub : SubEnv D P) (hcl : DepClosedA D ax) {o : DecOp}
    (h : decDeclB ⟨D, a, rp⟩ o = true) : decDeclB ⟨P, a, rp⟩ o = true := by
  have hs := decDeclB_spec h
  obtain ⟨⟨ci, hci, -⟩, ⟨iv, hiv, -⟩, ⟨cv, hcv, -⟩, hN, hh⟩ := hs
  dsimp only at hci hiv hcv
  have e1 := findDecl_agree hsub (show (findDecl D o.op).isSome by rw [hci]; rfl)
  have e2 := findDecl_agree hsub (show (findDecl D ``Decidable).isSome by rw [hiv]; rfl)
  have e3 := findDecl_agree hsub (show (findDecl D ``Decidable.intro).isSome by rw [hcv]; rfl)
  obtain ⟨cN, hcN, -⟩ := isAtom_decl hN
  obtain ⟨ch, hch, -⟩ := isAtom_decl hh
  dsimp only at hcN hch
  rw [ExtA.isAtom_agreeA hsub hcl (by rw [hcN]; rfl)] at hN
  rw [ExtA.isAtom_agreeA hsub hcl (by rw [hch]; rfl)] at hh
  simp only [decDeclB, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩ := h
  rw [← e2, ← e3]
  refine ⟨⟨⟨⟨?_, h2⟩, h3⟩, hN⟩, hh⟩
  rw [← e1, hci]
  rw [hci] at h1
  simp only [Bool.and_eq_true] at h1 ⊢
  exact ⟨h1.1, viaB_up hsub hcl h1.2⟩

/-- **`decDeclB` from the program to a dependency-closed sub-environment that declares the
operation.** -/
theorem decDeclB_down (hsub : SubEnv D P) (hcl : DepClosedA D ax) {o : DecOp}
    (hax : ∀ ci : ConstantInfo, ci.name ∈ o.path → a ci = false → ax ci = false)
    (ho : (findDecl D o.op).isSome) (h : decDeclB ⟨P, a, rp⟩ o = true) :
    decDeclB ⟨D, a, rp⟩ o = true := by
  obtain ⟨⟨ci, hci, hD, hN', hv⟩, ⟨iv, hiv, -, hin⟩, ⟨cv, hcv, -⟩, hN, hh⟩ := decDeclB_spec h
  dsimp only at hci hiv hcv
  have hciD := (findDecl_agree hsub ho).trans hci
  have hty := (hcl _ (findDecl_eq_some hciD).1).1 ci.type (.inl rfl) (.inr (.inl rfl))
  have hDD : (findDecl D ``Decidable).isSome :=
    constsIn_of_mentions (p := fun c => (findDecl D c).isSome) hD hty
  have hND : (findDecl D ``Nat).isSome :=
    constsIn_of_mentions (p := fun c => (findDecl D c).isSome) hN' hty
  obtain ⟨hvD, hhD⟩ := viaB_down hsub hcl hax hty hv
  have hivD := (findDecl_agree hsub hDD).trans hiv
  have hID : (findDecl D ``Decidable.intro).isSome :=
    (hcl _ (findDecl_eq_some hivD).1).2.2.1 iv rfl _ hin
  rw [← ExtA.isAtom_agreeA hsub hcl hND] at hN
  rw [← ExtA.isAtom_agreeA hsub hcl hhD] at hh
  simp only [decDeclB, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨-, h2⟩, h3⟩, -⟩, -⟩ := h
  rw [findDecl_agree hsub hDD, findDecl_agree hsub hID, hciD]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨hD, hN'⟩, hvD⟩, h2⟩, h3⟩, hN⟩, hh⟩

/-- The constants of the value of a comparison lie in an environment with `decDeclB` that contains
the operation and the constructors of `Bool`. -/
theorem constsIn_decV {c : Name} {o : DecOp} {x y : Nat} {b : Bool} (ho : decOp? c = some o)
    (hd : decDeclB ⟨D, ax, rp⟩ o = true) (hc : SibIn D c) (hb : ConstsIn (SibIn D) (boolE b)) :
    ConstsIn (SibIn D) (decV c x y b) := by
  obtain ⟨-, ⟨iv, hiv, -⟩, ⟨cv, hcv, -⟩, hN, hh⟩ := decDeclB_spec hd
  have atom : ∀ {n}, EvalEnv.isAtom ⟨D, ax, rp⟩ n = true → SibIn D n := fun h => by
    obtain ⟨ci, hci, hnr⟩ := isAtom_decl h
    exact ⟨by rw [hci]; rfl, fun rv hrv => absurd (Option.some.inj (hci.symm.trans hrv)) (hnr rv)⟩
  have hD : SibIn D ``Decidable :=
    ⟨by rw [hiv]; rfl, fun rv hrv => by cases hiv.symm.trans hrv⟩
  have hI : SibIn D ``Decidable.intro :=
    ⟨by rw [hcv]; rfl, fun rv hrv => by cases hcv.symm.trans hrv⟩
  have hP : ConstsIn (SibIn D)
      (decProp c (.lit (.natVal x)) (.lit (.natVal (x + 1))) (.lit (.natVal y))) := by
    have hN' := atom hN
    have hh' := atom hh
    obtain ⟨hm, rfl⟩ := decOp?_spec ho
    simp only [decOps, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨⟨⟨hh', hN'⟩, trivial⟩, trivial⟩
    · exact ⟨⟨hh', trivial⟩, trivial⟩
    · exact ⟨⟨hh', trivial⟩, trivial⟩
  exact ⟨⟨⟨hI, hP⟩, hb⟩, hD, ⟨hc, trivial⟩, trivial⟩

/-- The paths of the comparisons consist of the definitions of `Erasure.comparisonPath`, whose values the closure reads. -/
theorem decOp?_path {c : Name} {o : DecOp} (ho : decOp? c = some o) : ∀ n ∈ o.path, n ∈ comparisonPath := by
  obtain ⟨hm, -⟩ := decOp?_spec ho
  simp only [decOps, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> simp [comparisonPath]

/-- **The results of the table at a dependency-closed sub-environment** that declares the operation:
the same, with their constants in it. -/
theorem resExprA_restrict (hsub : SubEnv D P) (hcl : DepClosedA D ax)
    (hax : ∀ ci : ConstantInfo, a ci = false → ci.name ∈ comparisonPath → ax ci = false)
    (hres : ∀ (r : AsmNat.NatRes) (w : Lean.Expr), resExpr r = some w → ConstsIn (SibIn D) w)
    {c : Name} {us : List Level} {xs : List Nat} {r : AsmNat.NatRes} {v : Lean.Expr}
    (hc : SibIn D c) (h : resExprA ⟨P, a, rp⟩ c us xs r = some v) :
    resExprA ⟨D, a, rp⟩ c us xs r = some v ∧ ConstsIn (SibIn D) v := by
  rcases resExprA_cases h with h' | ⟨b, o, x, y, rfl, ho, rfl, rfl, hd, rfl⟩
  · exact ⟨resExprA_of h', hres _ _ h'⟩
  · have hop : o.op = c := (decOp?_spec ho).2
    have hd' := decDeclB_down hsub hcl (fun ci hn ha => hax ci ha (decOp?_path ho _ hn))
      (by rw [hop]; exact hc.1) hd
    refine ⟨by simp [resExprA, decVal, ho, hd'], constsIn_decV ho hd' hc ?_⟩
    exact hres (.bool b) (boolE b) rfl

end EraseProof.Machine
