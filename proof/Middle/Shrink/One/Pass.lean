import Middle.Shrink.One.Prune

/-!
# The pass for types with one kept field preserves values

* `ofT_of`: the function is related by `OF` to its input;
* `ofProg_spec`: what the pass does: nothing, or a program related to the input;
* **`ofProg_eval`**: the pass keeps the strict value, if it is an argument value of kept types, in particular a number;
* `ofProg_length`: the number of declarations stays the same.

The step with the reducer and the guard is in `Middle/Shrink/Red/Opt.lean`.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS)

namespace Middle.One

open Middle.LBoxNat

variable {K : Keep} {T : Tab}

/-! ## The function is related to its input -/

theorem othersBox_sound : ∀ {k : Nat} {xs : List LBTerm}, othersBox k xs = true → OthersBox k xs
  | _, [], _ => fun j x h _ => by simp at h
  | 0, a :: as, h => fun j x hx hj => by
    cases j with
    | zero => exact absurd rfl hj
    | succ j =>
      simp only [List.getElem?_cons_succ] at hx
      have := List.all_eq_true.mp h x (List.mem_of_getElem? hx)
      cases x <;> simp_all [isBoxT]
  | k + 1, a :: as, h => fun j x hx hj => by
    simp only [othersBox, Bool.and_eq_true] at h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      have := h.1
      cases a <;> simp_all [isBoxT]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hx
      exact othersBox_sound h.2 j x hx (by omega)

section
set_option linter.unusedSectionVars false -- `ofB_of` and `ofD_of` use `hT` through `ofT_of`
variable (hT : ∀ i n k, T.get i = some (n, k) → k < n)
include hT

mutual
/-- **The function is related to its input.** -/
theorem ofT_of : ∀ (t : LBTerm) {as as' : List LBTerm} {r : LBTerm}, noLimbs t = true → OFL T as as' → ofT T as' t = some r →
    OF T (mkApps t as) r
  | .box, _, _, _, _, hs, h | .bvar _, _, _, _, _, hs, h | .fvar _, _, _, _, _, hs, h | .const _, _, _, _, _, hs, h
  | .prim _, _, _, _, _, hs, h => by
    simp only [ofT, Option.some.injEq] at h
    subst h
    exact OF.mkApps hs (by constructor)
  | .lambda _ b, _, _, _, hn, hs, h => by
    simp only [noLimbs, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hn
    simp only [ofT, Option.map_eq_some_iff] at h
    obtain ⟨b', hb, rfl⟩ := h
    exact OF.mkApps hs (.lambda (ofT_of b hn.2 .nil hb) hn.1)
  | .letIn _ b c, _, _, _, hn, hs, h => by
    simp only [noLimbs, Bool.and_eq_true] at hn
    simp only [ofT] at h
    split at h
    · rename_i b' c' hb hc
      simp only [Option.some.injEq] at h
      subst h
      exact OF.mkApps hs (.letIn (ofT_of b hn.1 .nil hb) (ofT_of c hn.2 .nil hc))
    · cases h
  | .app f a, as, _, _, hn, hs, h => by
    simp only [noLimbs, Bool.and_eq_true] at hn
    simp only [ofT] at h
    split at h
    · rename_i a' ha
      exact ofT_of f (as := a :: as) hn.1 (.cons (ofT_of a hn.2 .nil ha) hs) h
    · cases h
  | .construct i c .nil, _, _, _, _, hs, h => by
    simp only [ofT] at h
    split at h
    · rename_i hi
      simp only [Option.some.injEq] at h
      subst h
      exact OF.mkApps hs (.construct hi)
    · rename_i n k hi
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨rfl, hl⟩, ho⟩ := hc
        exact .ctorU hi hs hl h (othersBox_sound ho)
      · cases h
  | .construct _ _ (_ :: _), _, _, _, _, _, h => by simp [ofT] at h
  | .case (i, p) d bs, _, _, _, hn, hs, h => by
    simp only [noLimbs, Bool.and_eq_true] at hn
    simp only [ofT] at h
    split at h
    · rename_i d' bs' hd hbs
      have rd := ofT_of d hn.1 .nil hd
      have rb := ofB_of bs hn.2 hbs
      split at h
      · rename_i hi
        simp only [Option.some.injEq] at h
        subst h
        exact OF.mkApps hs (.case hi rd rb)
      · rename_i n k hi
        split at h
        · rename_i ns b'
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨rfl, hl⟩ := hc
            simp only [Option.some.injEq] at h
            subst h
            cases rb with
            | cons hb hnil =>
              cases hnil
              exact OF.mkApps hs (.caseU hi hl (hT i n k hi) rd hb)
          · cases h
        · cases h
    · cases h
  | .proj p d, _, _, _, hn, hs, h => by
    simp only [ofT] at h
    split at h
    · rename_i d' hd
      have rd := ofT_of d (by simpa [noLimbs] using hn) .nil hd
      split at h
      · rename_i hi
        simp only [Option.some.injEq] at h
        subst h
        exact OF.mkApps hs (.proj hi rd)
      · rename_i n k hi
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          split at h
          · rename_i hk
            simp only [beq_iff_eq] at hk
            subst hk
            simp only [Option.some.injEq] at h
            subst h
            exact OF.mkApps hs (.projU hi hc.1 rd)
          · rename_i hk
            simp only [beq_iff_eq] at hk
            simp only [Option.some.injEq] at h
            subst h
            exact OF.mkApps hs (.projB hi hc.1 hk rd)
        · cases h
    · cases h
  | .fix ds _, _, _, _, hn, hs, h => by
    simp only [ofT, Option.map_eq_some_iff] at h
    obtain ⟨ds', hd, rfl⟩ := h
    exact OF.mkApps hs (.fix (ofD_of ds (by simpa [noLimbs] using hn) hd))
theorem ofB_of : ∀ (bs : List (List BinderName × LBTerm)) {bs' : List (List BinderName × LBTerm)}, noLimbsB bs = true → ofB T bs = some bs' →
    OFB T bs bs'
  | [], _, _, h => by simp only [ofB, Option.some.injEq] at h; subst h; exact .nil
  | (_, b) :: bs, _, hn, h => by
    simp only [noLimbsB, Bool.and_eq_true] at hn
    simp only [ofB] at h
    split at h
    · rename_i b' bs' hb hbs
      simp only [Option.some.injEq] at h
      subst h
      exact .cons (ofT_of b hn.1 .nil hb) (ofB_of bs hn.2 hbs)
    · cases h
theorem ofD_of : ∀ (ds : List (@FixDef LBTerm)) {ds' : List (@FixDef LBTerm)}, noLimbsD ds = true → ofD T ds = some ds' → OFD T ds ds'
  | [], _, _, h => by simp only [ofD, Option.some.injEq] at h; subst h; exact .nil
  | ⟨_, b, _⟩ :: ds, _, hn, h => by
    simp only [noLimbsD, Bool.and_eq_true] at hn
    simp only [ofD] at h
    split at h
    · rename_i b' ds' hb hds
      simp only [Option.some.injEq] at h
      subst h
      exact .cons (ofT_of b hn.1 .nil hb) (ofD_of ds hn.2 hds)
    · cases h
end

end

/-! ## The table -/

/-- An entry that is found belongs to the inductive, and `entryOK` holds of it. -/
theorem tab_get {L : GlobalDeclarations} (h : tableOK K L T = true) {i : InductiveId} {n k : Nat} (hi : T.get i = some (n, k)) :
    entryOK K L (i, n, k) = true := by
  simp only [Tab.get, Option.map_eq_some_iff] at hi
  obtain ⟨⟨j, e⟩, hf, he⟩ := hi
  have hp := List.find?_some hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨jm, jx⟩ := j
  obtain ⟨im, ix⟩ := i
  simp only at hp he
  obtain ⟨rfl, rfl⟩ := hp
  subst he
  exact List.all_eq_true.mp h _ (List.mem_of_find?_eq_some hf)

/-- What `entryOK` says. -/
theorem entryOK_spec {L : GlobalDeclarations} {i : InductiveId} {n k : Nat} (h : entryOK K L (i, n, k) = true) :
    K i.mutualBlockName = false ∧ k < n ∧ ∃ mib oib cb, lookupInd L i = some (mib, oib) ∧ mib.npars = 0 ∧ oib.propositional = false ∧
      oib.ctors = cb :: .nil ∧ cb.nargs = n := by
  simp only [entryOK, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  split at h3
  · rename_i mib oib hl
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h3
    obtain ⟨⟨h4, h5⟩, h6⟩ := h3
    split at h6
    · rename_i cb hc
      exact ⟨mib, oib, cb, hl, h4, h5, hc, by simpa using h6⟩
    · cases h6
  · cases h3

/-! ## The environment -/

theorem mapM_forall₂ : ∀ {L L' : GlobalDeclarations}, L.mapM (ofDecl T) = some L' → List.Forall₂ (fun d d' => ofDecl T d = some d') L L'
  | [], L', h => by simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; exact .nil
  | d :: L, L', h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨d', hd, L'', hL, rfl⟩ := h
    exact .cons hd (mapM_forall₂ hL)

theorem ofDecl_fst {d d' : Kername × GlobalDecl} (h : ofDecl T d = some d') : d'.1 = d.1 := by
  obtain ⟨kn, d⟩ := d
  cases d with
  | inductiveDecl mib => simp only [ofDecl, Option.some.injEq] at h; subst h; rfl
  | constantDecl cb =>
    obtain ⟨b⟩ := cb
    cases b with
    | none => simp only [ofDecl, Option.some.injEq] at h; subst h; rfl
    | some b =>
      simp only [ofDecl, Option.map_eq_some_iff] at h
      obtain ⟨b', -, rfl⟩ := h; rfl

/-- The declaration of a name after the pass. -/
theorem find?_of (k : Kername) : ∀ {L L' : GlobalDeclarations}, List.Forall₂ (fun d d' => ofDecl T d = some d') L L' →
    (L.find? (·.1 == k) = none ∧ L'.find? (·.1 == k) = none) ∨
      ∃ d d', L.find? (·.1 == k) = some d ∧ L'.find? (·.1 == k) = some d' ∧ ofDecl T d = some d'
  | [], [], .nil => .inl ⟨rfl, rfl⟩
  | d :: L, d' :: L', .cons hd h => by
    have e := ofDecl_fst hd
    simp only [List.find?_cons, e]
    split
    · exact .inr ⟨d, d', rfl, rfl, hd⟩
    · exact find?_of k h

/-- **The environments before and after the pass are related.** -/
theorem envOF {L L' : GlobalDeclarations} (hT : tableOK K L T = true) (hn : EnvNoLimbs L) (h : L.mapM (ofDecl T) = some L') :
    EnvOF K T L L' where
  const c cb b hl hb := by
    have hk : ∀ i n k, T.get i = some (n, k) → k < n := fun i n k hi => (entryOK_spec (tab_get hT hi)).2.1
    have hnb := hn _ _ _ hl hb
    unfold lookupConst at hl ⊢
    rcases find?_of c (mapM_forall₂ h) with ⟨e, -⟩ | ⟨⟨kn, d⟩, d', e, e', hd⟩
    · rw [e] at hl; cases hl
    · rw [e] at hl
      rw [e']
      cases d with
      | inductiveDecl _ => cases hl
      | constantDecl cb' =>
        simp only [Option.some.injEq] at hl
        subst hl
        obtain ⟨body⟩ := cb'
        simp only at hb
        subst hb
        simp only [ofDecl, Option.map_eq_some_iff] at hd
        obtain ⟨b', hb', rfl⟩ := hd
        exact ⟨_, _, rfl, rfl, ofT_of hk b hnb .nil hb'⟩
  ind i := by
    unfold lookupInd
    rcases find?_of i.mutualBlockName (mapM_forall₂ h) with ⟨e, e'⟩ | ⟨⟨kn, d⟩, d', e, e', hd⟩
    · rw [e, e']
    · rw [e, e']
      cases d with
      | inductiveDecl _ => simp only [ofDecl, Option.some.injEq] at hd; subst hd; rfl
      | constantDecl cb =>
        obtain ⟨body⟩ := cb
        cases body with
        | none => simp only [ofDecl, Option.some.injEq] at hd; subst hd; rfl
        | some b =>
          simp only [ofDecl, Option.map_eq_some_iff] at hd
          obtain ⟨b', -, rfl⟩ := hd; rfl
  ax c := by
    unfold lookupConst
    rcases find?_of c (mapM_forall₂ h) with ⟨e, e'⟩ | ⟨⟨kn, d⟩, d', e, e', hd⟩
    · rw [e, e']
    · rw [e, e']
      cases d with
      | inductiveDecl _ => simp only [ofDecl, Option.some.injEq] at hd; subst hd; rfl
      | constantDecl cb =>
        obtain ⟨body⟩ := cb
        cases body with
        | none => simp only [ofDecl, Option.some.injEq] at hd; subst hd; rfl
        | some b =>
          simp only [ofDecl, Option.map_eq_some_iff] at hd
          obtain ⟨b', -, rfl⟩ := hd; rfl
  keep hi := (entryOK_spec (tab_get hT hi)).1
  noProp {i n k} hi m := by
    obtain ⟨-, -, mib, oib, cb, hl, -, hp, -⟩ := entryOK_spec (tab_get hT hi)
    simp [EraseProof.indIsPropAndPars, hl, hp]
  nargs {i n k} hi {c m o cb} hc := by
    obtain ⟨-, -, mib, oib, cb', hl, h0, -, h1, h2⟩ := entryOK_spec (tab_get hT hi)
    simp only [lookupCtor, hl, h1, bind, Option.bind_some] at hc
    cases c with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, -, rfl⟩ := hc
      omega
    | succ c => simp at hc

/-! ## Values -/

/-- **What the pass does**: nothing, or a program that is related to the input by a table that `tableOK` accepts. -/
theorem ofProg_spec (K : Keep) (p : GlobalDeclarations × LBTerm) :
    ofProg K p = p ∨ ∃ T : Tab, inv0 p = true ∧ EnvOF K T p.1 (ofProg K p).1 ∧ OF T p.2 (ofProg K p).2 := by
  unfold ofProg
  dsimp only
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    unfold ofTab
    split
    · rename_i L' t' hL ht
      have hn := inv0_spec hc.1.2
      simp only [noLimbsProg, Bool.and_eq_true] at hn
      exact .inr ⟨table K p, hc.1.2, envOF hc.2 (inv0_envNoLimbs hc.1.2) hL,
        ofT_of (fun i n k hi => (entryOK_spec (tab_get hc.2 hi)).2.1) p.2 hn.2.1 .nil ht⟩
    · exact .inl rfl
  · exact .inl rfl

/-- **The pass keeps the strict value**, if it is an argument value (a number, `□`, a primitive, or constructors of `I` applied to such values) and the keep
set has the types of `I` and of the operations. -/
theorem ofProg_eval {R : Realizer} [RealizerWF R] (hK : KeepsRes R K) {I : InductiveId → Bool}
    (hKI : ∀ i, I i = true → K i.mutualBlockName = true) {p : GlobalDeclarations × LBTerm} {w : LBTerm} (hw : RArg I w)
    (h : LBEvalS R defaultFlags p.1 p.2 w) : LBEvalS R defaultFlags (ofProg K p).1 (ofProg K p).2 w := by
  rcases ofProg_spec K p with e | ⟨T, h1, hE, hr⟩
  · rw [e]; exact h
  · have hc := inv0_spec h1
    simp only [Middle.shrinkCheck, Bool.and_eq_true] at hc
    obtain ⟨v', ev, sv⟩ := of_eval hK (inv0_bodiesClosed h1) hE h hc.1.1 hr
    have hI : ∀ i, I i = true → T.get i = none := fun i hi => by
      cases hg : T.get i with
      | none => rfl
      | some e => have := hE.keep (n := e.1) (k := e.2) hg; rw [hKI i hi] at this; cases this
    rw [rarg_of_eq hI hw sv] at ev
    exact ev

/-! ## The keep set with the types of data -/

theorem keepData_of {kn : Kername} (h : K kn = true) : keepData K kn = true := by simp [keepData, h]

theorem keepsRes_keepData {R : Realizer} [RealizerWF R] (hK : KeepsRes R K) : KeepsRes R (keepData K) := fun i hi => keepData_of (hK i hi)

/-- No type of data is in a table that the pass uses. -/
theorem EnvOF.get_data {L L' : GlobalDeclarations} (hE : EnvOF (keepData K) T L L') {i : InductiveId}
    (hi : dataBlocks.contains i.mutualBlockName = true) : T.get i = none := by
  cases h : T.get i with
  | none => rfl
  | some e =>
    have := hE.keep (n := e.1) (k := e.2) h
    simp only [keepData, hi, Bool.or_true] at this
    cases this

/-- **The number of declarations stays the same.** -/
theorem ofProg_length (K : Keep) (p : GlobalDeclarations × LBTerm) : (ofProg K p).1.length = p.1.length := by
  unfold ofProg
  dsimp only
  split
  · unfold ofTab
    split
    · rename_i L' t' hL ht
      exact (mapM_forall₂ hL).length_eq.symm
    · rfl
  · rfl

end Middle.One
