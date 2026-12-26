import Middle.FrontProg.Closed.BInv
import Middle.FrontProg.SimLem

/-!
# The environments and the lemmas of the simulation with builtins

`EnvRB T LP LM` is the relation `EnvR` of environments for `NRB`, with the builtins of the table `T`: each is an
axiom of the binary environment `LM` that `RNatS` realises at arity two, and a constant of the unary
environment `LP` whose body is `λ na. λ nb. b`, where `b` applied to two numerals evaluates to the
unary value of the operation's result (`implR`, `resU`: the numeral of a number result, the λ□
value of a `Bool` or `Decidable` result). The other lemmas state for `NRB` what `SimLem.lean`
states for the relation without builtins.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N

namespace Middle.FrontProg.Closed

open Middle (mkApps_snoc' BodiesClosed mkApps_eq_ctor0 mkApps_fix_ne_lambda mkApps_ctor_ne_lambda)
open Middle.LBoxNat (rNatS_closed evalS_closed closedn_mkApps_args)
open Middle.FrontProg

/-! ## The environments -/

/-- **The unary value of a result of a builtin**: the unary numeral of a number, and the λ□ value of
a `Bool` or `Decidable` result, which both programs represent alike. -/
def resU : NatRes → LBTerm
  | .nat n => numP n
  | .bool b => boolT b
  | .dec b => decT b

theorem boolInd_ne_natK : boolInd.mutualBlockName ≠ natK := by decide

theorem decInd_ne_natK : decInd.mutualBlockName ≠ natK := by decide

/-- The unary value of a result is related to its binary value. -/
theorem NRB.resU {T : ImplTab} {LM : GlobalDeclarations} : ∀ r : NatRes, NRB T LM (resU r) r.toLB
  | .nat n => .num n
  | .bool b => by
    simp only [Closed.resU, NatRes.toLB, boolT]
    exact .construct boolInd_ne_natK
  | .dec b => by
    simp only [Closed.resU, NatRes.toLB, decT, boolT, mkApps]
    exact .app (.app (.app (.construct decInd_ne_natK) .box) (.construct boolInd_ne_natK)) .box

/-- **The unary environment `LP` and the binary environment `LM` with the builtins of `T`.** -/
structure EnvRB (T : ImplTab) (LP LM : GlobalDeclarations) : Prop where
  body : ∀ c d b, lookupConst LM c = some d → d.cst_body = some b →
    ∃ d' b', lookupConst LP c = some d' ∧ d'.cst_body = some b' ∧ NRB T LM b' b
  /-- An inductive of the binary environment other than `Nat` is declared alike in the unary one
  (which may declare more: the inductives that only the unary bodies of the builtins use). -/
  ind : ∀ i x, i.mutualBlockName ≠ natK → lookupInd LM i = some x → lookupInd LP i = some x
  zero : ∃ mb ob cb, lookupCtor LP natIndP 0 = some (mb, ob, cb) ∧ mb.npars = 0 ∧
    ob.propositional = false ∧ cb.nargs = 0
  succ : ∃ mb ob cb, lookupCtor LP natIndP 1 = some (mb, ob, cb) ∧ mb.npars = 0 ∧
    ob.propositional = false ∧ cb.nargs = 1
  addAx : NoBody LM addK
  subAx : NoBody LM subK
  beqAx : NoBody LM beqK
  closedP : BodiesClosed LP
  closedM : BodiesClosed LM
  /-- A builtin of the table is an axiom of the binary environment. -/
  implAx : ∀ c, (T c).isSome = true → lookupConst LM c = some ⟨none⟩
  /-- A builtin of the table is realised at arity two by an operation that its unary body computes
  on numerals: the body evaluates to the unary value of the result (`resU`: a numeral, or the
  `Bool`/`Decidable` value), and the result's binary value evaluates to itself. -/
  implR : ∀ c, (T c).isSome = true → ∃ op, op.ar = 2 ∧ RNatS c = some (2, gS op) ∧
    ∀ na nb b x y, T c = some (na, nb, b) →
      LBEval defaultFlags LP (csubst (numP y) 0 (csubst (numP x) 1 b))
          (resU (op.f (List.cons x (List.cons y List.nil)))) ∧
        LBEvalS RNatS defaultFlags LM (op.f (List.cons x (List.cons y List.nil))).toLB
          (op.f (List.cons x (List.cons y List.nil))).toLB
  /-- The unary body of a builtin of the table: a unary value of the entry (`UVal`). -/
  implBody : ∀ c na nb b, T c = some (na, nb, b) →
    ∃ u, lookupConst LP c = some ⟨some u⟩ ∧ UVal u na nb b
  /-- The unary environment declares `Nat.rec` with the unary body `uRecBody`. -/
  recU : lookupConst LP natRecK = some ⟨some uRecBody⟩

variable {T : ImplTab} {LP LM : GlobalDeclarations}

/-- The `EnvR` part of `EnvRB`. -/
theorem EnvRB.toZero (E : EnvRB T LP LM) : ∃ mb ob cb, lookupCtor LP natIndP 0 = some (mb, ob, cb) ∧
    mb.npars = 0 ∧ ob.propositional = false ∧ cb.nargs = 0 := E.zero

theorem EnvRB.ctor (E : EnvRB T LP LM) {i : InductiveId} (hi : i.mutualBlockName ≠ natK) {c : Nat}
    {y : MutualInductiveBody × OneInductiveBody × ConstructorBody} (h : lookupCtor LM i c = some y) :
    lookupCtor LP i c = some y := by
  unfold lookupCtor at h ⊢
  cases hL : lookupInd LM i with
  | none => simp [hL] at h
  | some x =>
    rw [E.ind i x hi hL]
    rw [hL] at h
    exact h

theorem EnvRB.cpp (E : EnvRB T LP LM) {i : InductiveId} (hi : i.mutualBlockName ≠ natK) {c : Nat}
    {y : Bool × Nat × ConstructorBody} (h : ctorIsPropParsDecl LM i c = some y) :
    ctorIsPropParsDecl LP i c = some y := by
  unfold ctorIsPropParsDecl at h ⊢
  cases hL : lookupCtor LM i c with
  | none => simp [hL] at h
  | some x =>
    rw [E.ctor hi hL]
    rw [hL] at h
    exact h

theorem EnvRB.ipp (E : EnvRB T LP LM) {i : InductiveId} (hi : i.mutualBlockName ≠ natK)
    {y : Bool × Nat} (h : indIsPropAndPars LM i = some y) : indIsPropAndPars LP i = some y := by
  unfold indIsPropAndPars at h ⊢
  cases hL : lookupInd LM i with
  | none => simp [hL] at h
  | some x =>
    rw [E.ind i x hi hL]
    rw [hL] at h
    exact h

theorem EnvRB.cppZ (E : EnvRB T LP LM) : ∃ cb, ctorIsPropParsDecl LP natIndP 0 = some (false, 0, cb) ∧
    cb.nargs = 0 := by
  obtain ⟨mb, ob, cb, h, h1, h2, h3⟩ := E.zero
  exact ⟨cb, by simp [ctorIsPropParsDecl, h, h1, h2], h3⟩

theorem EnvRB.cppS (E : EnvRB T LP LM) : ∃ cb, ctorIsPropParsDecl LP natIndP 1 = some (false, 0, cb) ∧
    cb.nargs = 1 := by
  obtain ⟨mb, ob, cb, h, h1, h2, h3⟩ := E.succ
  exact ⟨cb, by simp [ctorIsPropParsDecl, h, h1, h2], h3⟩

/-- The unary numeral evaluates to itself. -/
theorem numP_evalB (E : EnvRB T LP LM) : ∀ n, LBEval defaultFlags LP (numP n) (numP n)
  | 0 => by
    obtain ⟨mb, ob, cb, h, -⟩ := E.zero
    exact .atom (by simp [numP, lbAtom, defaultFlags, h])
  | n + 1 => by
    obtain ⟨mb, ob, cb, h, h1, -, h3⟩ := E.succ
    exact LBEval.construct (args := List.nil) rfl h (.atom (by simp [lbAtom, defaultFlags, h]))
      (by simp [h1, h3]) (numP_evalB E n)

/-- The unary successor of an evaluated numeral. -/
theorem succP_evalB (E : EnvRB T LP LM) {pm : LBTerm} {x : Nat}
    (h : LBEval defaultFlags LP pm (numP x)) :
    LBEval defaultFlags LP (.app (.construct natIndP 1 List.nil) pm) (numP (x + 1)) := by
  obtain ⟨mb, ob, cb, hc, h1, -, h3⟩ := E.succ
  exact LBEval.construct (args := List.nil) rfl hc (.atom (by simp [lbAtom, defaultFlags, hc]))
    (by simp [h1, h3]) h

/-! ## `NRB` and the side condition of `appCong` -/

theorem NRB.peano_lam {v w : LBTerm} {na : BinderName} {b : LBTerm} (h : NRB T LM v w)
    (hv : v = .lambda na b) :
    (∃ na' b', w = .lambda na' b') ∨ ∃ c, headOf w = .const c ∧ (T c).isSome = true := by
  cases h with
  | lam _ _ => exact .inl ⟨_, _, rfl⟩
  | num n => exact absurd hv (numP_ne_lambda _ _ _)
  | bval0 ht _ _ => exact .inr ⟨_, rfl, by simp [ht]⟩
  | bval1 ht _ _ _ _ _ => exact .inr ⟨_, rfl, by simp [ht]⟩
  | _ => cases hv

theorem NRB.peano_box {v w : LBTerm} (h : NRB T LM v w) (hv : v = .box) : w = .box := by
  cases h with
  | box => rfl
  | num n => exact absurd hv (numP_ne_box _)
  | bval0 _ _ hu => subst hv; rcases hu with h | ⟨_, _, h, -⟩ <;> cases h
  | _ => cases hv

theorem NRB.sideP_false (E : EnvRB T LP LM) {v w : LBTerm} (h : NRB T LM v w)
    (hs : (isLambdaT w || (if defaultFlags.with_guarded_fix then isFixApp w else isFixT w) ||
      isBoxT w || isConstructApp w || isPrimApp w || isRAxApp RNatS LM w) = false)
    (hw : ∀ g x, w = .app g x → isLambdaT (headOf w) = false)
    (hwc : ∀ c, headOf w = .const c → lookupConst LM c = some ⟨none⟩) :
    (isLambdaT v || (if defaultFlags.with_guarded_fix then isFixApp v else isFixT v) ||
      isBoxT v || isConstructApp v || isPrimApp v) = false := by
  simp only [defaultFlags, if_true, Bool.or_eq_false_iff] at hs ⊢
  obtain ⟨⟨⟨⟨⟨hl, hf⟩, hb⟩, hc⟩, hp⟩, hr⟩ := hs
  obtain ⟨Hf, Hc, Hp⟩ := h.head
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases v with
    | lambda na b =>
      rcases h.peano_lam rfl with ⟨na', b', rfl⟩ | ⟨c, hc, ht⟩
      · simp [isLambdaT] at hl
      · obtain ⟨op, -, hR, -⟩ := E.implR c ht
        simp [isRAxApp, hc, E.implAx c ht, hR] at hr
    | _ => rfl
  · unfold isFixApp at hf ⊢
    cases e : isFixT (headOf v)
    · rfl
    · rcases Hf e with e' | ⟨c, hc, ht⟩
      · rw [e'] at hf; cases hf
      · obtain ⟨op, -, hR, -⟩ := E.implR c ht
        simp [isRAxApp, hc, E.implAx c ht, hR] at hr
  · cases v with
    | box => rw [h.peano_box rfl] at hb; cases hb
    | _ => rfl
  · unfold isConstructApp at hc ⊢
    cases e : headOf v with
    | construct ind c as =>
      rcases Hc ind c as e with ⟨ind', c', as', e'⟩ | ⟨pr, e'⟩ | ⟨na, b, e'⟩ | e'
      · rw [e'] at hc; cases hc
      · simp [isPrimApp, e'] at hp
      · cases w with
        | lambda na' b' => simp [isLambdaT] at hl
        | app g x => have := hw g x rfl; rw [e'] at this; cases this
        | _ => simp [headOf] at e'
      · simp [isRAxApp, e', hwc _ e', rnatS_add] at hr
    | _ => rfl
  · unfold isPrimApp
    cases e : headOf v with
    | prim pr => exact absurd e (Hp pr)
    | _ => rfl

/-! ## Spines and fixpoints -/

theorem NRB.mkApps {f f' : LBTerm} (hf : NRB T LM f f') :
    ∀ {as as' : List LBTerm}, List.Forall₂ (NRB T LM) as as' → NRB T LM (mkApps f as) (mkApps f' as') := by
  intro as as' h
  induction h generalizing f f' with
  | nil => exact hf
  | cons ha _ ih => exact ih (.app hf ha)

theorem forall₂_replicate_boxB (n : Nat) :
    List.Forall₂ (NRB T LM) (List.replicate n .box) (List.replicate n .box) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons .box ih

theorem fixSubst_NRB {pfix mfix : List (@FixDef LBTerm)} (hl : pfix.length = mfix.length)
    (hf : ∀ i, NRB T LM (.fix pfix i) (.fix mfix i)) :
    List.Forall₂ (NRB T LM) (fixSubst pfix) (fixSubst mfix) := by
  unfold fixSubst
  rw [hl]
  induction (List.range mfix.length).reverse with
  | nil => exact .nil
  | cons i is ih => exact .cons (hf i) ih

theorem NRB.fix_inv {v w : LBTerm} {pfix mfix : List (@FixDef LBTerm)} {idx : Nat} (h : NRB T LM v w)
    (hv : v = .fix pfix idx) (hw : w = .fix mfix idx) :
    pfix.length = mfix.length ∧
      (∀ (j : Nat) (x x' : @FixDef LBTerm), pfix[j]? = some x → mfix[j]? = some x' →
        x.principalArgIdx = x'.principalArgIdx) ∧
      (∀ (j : Nat) (x x' : @FixDef LBTerm), pfix[j]? = some x → mfix[j]? = some x' →
        NRB T LM x.body x'.body) := by
  cases h with
  | fix hl hra hb => cases hv; cases hw; exact ⟨hl, hra, hb⟩
  | num n => cases n <;> simp [numP] at hv
  | bval0 => cases hw
  | _ => cases hv

/-- **Related fixpoints unfold to related bodies.** -/
theorem cunfoldFix_NRB {pfix mfix : List (@FixDef LBTerm)} {idx : Nat}
    (h : NRB T LM (.fix pfix idx) (.fix mfix idx)) (hcp : closedn 0 (.fix pfix idx) = true)
    (hcm : closedn 0 (.fix mfix idx) = true) {r : Nat} {fn : LBTerm}
    (hu : cunfoldFix mfix idx = some (r, fn)) :
    ∃ pfn, cunfoldFix pfix idx = some (r, pfn) ∧ NRB T LM pfn fn ∧ closedn 0 pfn = true ∧
      closedn 0 fn = true := by
  obtain ⟨hl, hra, hb⟩ := h.fix_inv rfl rfl
  · unfold cunfoldFix at hu ⊢
    obtain ⟨d', hd', e⟩ := Option.map_eq_some_iff.mp hu
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hi : idx < pfix.length := by
      rw [hl]; exact (List.getElem?_eq_some_iff.mp hd').1
    obtain ⟨d, hd⟩ : ∃ d, pfix[idx]? = some d := ⟨_, List.getElem?_eq_getElem hi⟩
    have hfi : ∀ i, NRB T LM (.fix pfix i) (.fix mfix i) := fun i => .fix hl hra hb
    have hcp' : ∀ i, closedn 0 (.fix pfix i) = true := fun i => hcp
    have hcm' : ∀ i, closedn 0 (.fix mfix i) = true := fun i => hcm
    refine ⟨substl (fixSubst pfix) d.body, by rw [hd]; simp [hra idx d d' hd hd'], ?_, ?_, ?_⟩
    · exact NRB.substl (fixSubst_NRB hl hfi) (fixSubst_closed hcp') (fixSubst_closed hcm')
        (hb idx d d' hd hd')
    · refine closedn_substl _ _ 0 (fixSubst_closed hcp') ?_
      simp only [closedn] at hcp
      have := closednD_get hcp hd
      simpa [fixSubst] using this
    · refine closedn_substl _ _ 0 (fixSubst_closed hcm') ?_
      simp only [closedn] at hcm
      have := closednD_get hcm hd'
      simpa [fixSubst] using this

end Middle.FrontProg.Closed
