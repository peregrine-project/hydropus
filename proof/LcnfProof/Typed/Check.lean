import LcnfProof.Typed.Judgement

/-!
# The type checker

`checkCode S Δ B c : Bool` decides the judgement `CodeTy S Δ c B` (sound: `checkCode_sound`), and
`checkDecl` the judgement `DeclTy` of a declaration. Every function here is evaluated by the kernel
(`rfl`/`decide`) in `LcnfProof/Instance.lean`.
-/

open Lean Lean.Compiler.LCNF Erasure.FromLCNF

namespace LcnfProof.Typed

-- Lean v4.36.0 also derives `LawfulBEq Nat` from `Ord` (`Std.LawfulBEqOrd.lawfulBEq`, through
-- `Classical.not_not`); preferring the instance from `DecidableEq` keeps the proofs of this file
-- free of `Classical.choice`.
attribute [local instance high] instLawfulBEq

open Sim (ctorInduct inductOf propLike allErased)

section
variable (S : Sig)

def checkArg (Δ : TCtx) : Arg .pure → Ty → Bool
  | .fvar x, T =>
    match Δ.find? x with
    | some (.val A) => decide (Le A T)
    | _ => false
  | .erased, T => erasedOk S.F T
  | .type _ _, T => erasedOk S.F T

def checkArgs (Δ : TCtx) : List (Arg .pure) → List Ty → Bool
  | [], [] => true
  | a :: as, A :: As => checkArg S Δ a A && checkArgs Δ as As
  | _, _ => false

def checkApp (Δ : TCtx) : Ty → List (Arg .pure) → Ty → Bool
  | T, [], D => decide (Le T D)
  | .arr A T, a :: as, D => checkArg S Δ a A && checkApp Δ T as D
  | _, _ :: _, _ => false

def checkLes : List Ty → List Ty → Bool
  | [], [] => true
  | A :: As, B :: Bs => decide (Le A B) && checkLes As Bs
  | _, _ => false

def checkLet (Δ : TCtx) : LetValue .pure → Ty → Bool
  | .lit (.nat _), D => natOk D
  | .lit (.str _), _ => true
  | .lit _, _ => false
  | .erased, D => erasedOk S.F D
  | .proj s i x _, D =>
    match Δ.find? x, inductOf S.F s with
    | some (.val (.ind s' as)), some iv =>
      s' == s &&
      match iv.ctors with
      | [c] =>
        match S.P.ctor? c with
        | some (_, nf) =>
          decide (i < nf) && (ctorFields S.F c).length == nf &&
            decide (Le ((fieldTy S c as).getD i .top) D)
        | none => false
      | _ => false
    | _, _ => false
  | .const c _ args _, D =>
    match S.P.ctor? c with
    | some (np, nf) =>
      if c == ``Nat.zero then natOk D
      else if c == ``Nat.succ then false
      else
        match ctorInduct S.F c with
        | some t =>
          match inductOf S.F t with
          | some iv =>
            t != ``Nat && iv.ctors.contains c && (ctorFields S.F c).length == nf &&
              args.size == np + nf &&
              ((args.toList.drop np).all (fun a => !isFVarArg a) || !propLike S.F t) &&
              checkArgs S Δ (args.toList.drop np) (fieldTy S c (paramTys S args.toList np)) &&
              decide (Le (.ind t (paramTys S args.toList np)) D)
          | none => false
        | none => false
    | none =>
      match S.P.decl? c with
      | some d =>
        if d.params.isEmpty then checkApp S Δ (declRet S d) args.toList D
        else checkApp S Δ (arrows ((pTys S d.params).map (·.subst (instθ S (declParams d) args.toList)))
          ((declRet S d).subst (instθ S (declParams d) args.toList))) args.toList D
      | none =>
        match S.P.prim? c, primSig c with
        | some (ar, _), some (As, R) =>
          As.length == ar && decide (0 < ar) && checkApp S Δ (arrows As R) args.toList D
        | _, _ => false
  | .fvar f args, D =>
    match Δ.find? f with
    | some (.val T) => checkApp S Δ T args.toList D
    | _ => false

/-- The constructor name of an alternative (`some (some c)`), or a default alternative (`some none`). -/
def altKind : Alt .pure → Option (Option Name)
  | .alt c _ _ _ => some (some c)
  | .default _ => some none
  | _ => none

def checkCode : Nat → TCtx → Ty → Code .pure → Bool
  | 0, _, _, _ => false
  | n + 1, Δ, B, .let d k =>
    checkLet S Δ d.value (exprToTy S.F [] d.type) &&
      checkCode n ((d.fvarId, .val (exprToTy S.F [] d.type)) :: Δ) B k
  | n + 1, Δ, B, .fun d k _ =>
    !d.params.isEmpty &&
      checkCode n (bindTy Δ (funParams d) (pTys S d.params)) (funRet S d) d.value &&
      checkCode n ((d.fvarId, .val (arrows (pTys S d.params) (funRet S d))) :: Δ) B k
  | n + 1, Δ, B, .jp d k =>
    checkCode n (bindTy Δ (funParams d) (pTys S d.params)) B d.value &&
      checkCode n ((d.fvarId, .jp (pTys S d.params) B) :: Δ) B k
  | n + 1, Δ, B, .jmp j args =>
    match Δ.find? j with
    | some (.jp As Bj) => checkArgs S Δ args.toList As && decide (Le Bj B)
    | _ => false
  | n + 1, Δ, B, .return x =>
    match Δ.find? x with
    | some (.val A) => decide (Le A B)
    | _ => false
  | n + 1, Δ, B, .unreach _ => true
  | n + 1, Δ, B, .cases c =>
    match Δ.find? c.discr with
    | some (.val (.ind t as)) =>
      t == c.typeName &&
      if c.typeName == ``Nat then
        c.alts.attach.all fun ⟨alt, _⟩ =>
          match altKind alt with
          | some (some nm) =>
            if nm == ``Nat.zero then checkCode n Δ B (altParts alt).2
            else if nm == ``Nat.succ then
              (altParts alt).1.size == 1 && natOk ((pTys S (altParts alt).1).getD 0 .top) &&
                checkCode n (bindTy Δ (altPs (altParts alt).1) (pTys S (altParts alt).1)) B
                  (altParts alt).2
            else false
          | some none => checkCode n Δ B (altParts alt).2
          | none => false
      else c.typeName != ``Decidable &&
        match inductOf S.F c.typeName with
        | some iv =>
          c.alts.attach.all fun ⟨alt, _⟩ =>
            match altKind alt with
            | some (some c') =>
              match S.P.ctor? c' with
              | some (_, nf) =>
                iv.ctors.contains c' && (altParts alt).1.size == nf &&
                  (ctorFields S.F c').length == nf &&
                  checkLes (fieldTy S c' as) (pTys S (altParts alt).1) &&
                  ((pTys S (altParts alt).1).all (erasedOk S.F) || !propLike S.F c.typeName) &&
                  checkCode n (bindTy Δ (altPs (altParts alt).1) (pTys S (altParts alt).1)) B
                    (altParts alt).2
              | none => false
            | some none => checkCode n Δ B (altParts alt).2
            | none => false
        | none => false
    | _ => false

/-- The depth bound of `checkCode`. -/
def checkFuel : Nat := 100000

/-- The check of a declaration. -/
def checkDecl (d : Decl .pure) : Bool :=
  match d.value with
  | .code body => checkCode S checkFuel (bindTy [] (declParams d) (pTys S d.params)) (declRet S d) body
  | .extern _ => true

end

/-! ## Soundness of the checker -/

section
variable {S : Sig}

theorem checkArg_sound {Δ : TCtx} {a : Arg .pure} {T : Ty} (h : checkArg S Δ a T = true) :
    ArgTy S Δ a T := by
  unfold checkArg at h
  split at h
  · split at h
    · rename_i hx; exact .fvar hx (of_decide_eq_true h)
    · cases h
  · exact .erased h
  · exact .type h

theorem checkArgs_sound {Δ : TCtx} : ∀ {as : List (Arg .pure)} {As : List Ty},
    checkArgs S Δ as As = true → ArgsTy S Δ as As
  | [], [], _ => .nil
  | a :: as, A :: As, h => by
    simp only [checkArgs, Bool.and_eq_true] at h
    exact .cons (checkArg_sound h.1) (checkArgs_sound h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [checkArgs] at h

theorem checkApp_sound {Δ : TCtx} : ∀ {T : Ty} {as : List (Arg .pure)} {D : Ty},
    checkApp S Δ T as D = true → AppS S Δ T as D
  | T, [], D, h => .nil (of_decide_eq_true (by simpa [checkApp] using h))
  | .arr A T, a :: as, D, h => by
    simp only [checkApp, Bool.and_eq_true] at h
    exact .cons (checkArg_sound h.1) (checkApp_sound h.2)
  | .top, _ :: _, _, h | .var _, _ :: _, _, h | .ind _ _, _ :: _, _, h => by simp [checkApp] at h

theorem checkLes_sound : ∀ {As Bs : List Ty}, checkLes As Bs = true → List.Forall₂ Le As Bs
  | [], [], _ => .nil
  | A :: As, B :: Bs, h => by
    simp only [checkLes, Bool.and_eq_true] at h
    exact .cons (of_decide_eq_true h.1) (checkLes_sound h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [checkLes] at h

theorem checkLet_sound {Δ : TCtx} {v : LetValue .pure} {D : Ty} (h : checkLet S Δ v D = true) :
    LetTy S Δ v D := by
  unfold checkLet at h
  split at h
  · exact .nat h
  · exact .str
  · cases h
  · exact .erased h
  · rename_i s i x u
    split at h
    · rename_i s' as iv hx hiv
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      split at h
      · rename_i c hcs
        split at h
        · rename_i np nf hpc
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact .proj hx hiv hcs hpc (of_decide_eq_true h.1.1) h.1.2 (of_decide_eq_true h.2)
        · cases h
      · cases h
    · cases h
  · rename_i c us args u
    cases hpc : S.P.ctor? c with
    | some p =>
      obtain ⟨np, nf⟩ := p
      simp only [hpc] at h
      split at h
      · rename_i hz
        simp only [beq_iff_eq] at hz; subst hz
        exact .zero hpc h
      · split at h
        · cases h
        · rename_i hz hs
          simp only [beq_iff_eq] at hz hs
          split at h
          · rename_i t hci
            split at h
            · rename_i iv hiv
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem, beq_iff_eq,
                Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at h
              obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
              refine .ctor hpc hz hs hci h1 hiv h2 h3 h4 ?_ (checkArgs_sound h6) (of_decide_eq_true h7)
              intro hp a ha
              rcases h5 with h5 | h5
              · simpa using h5 a ha
              · rw [hp] at h5; cases h5
            · cases h
          · cases h
    | none =>
      simp only [hpc] at h
      split at h
      · rename_i d hd
        split at h
        · rename_i hpe
          exact .declNoParams hpc hd hpe (checkApp_sound h)
        · rename_i hpe
          exact .decl hpc hd (by simpa using hpe) (checkApp_sound h)
      · rename_i hd
        split at h
        · rename_i ar f As R hp hsig
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact .prim hpc hd hp hsig h.1.1 (of_decide_eq_true h.1.2) (checkApp_sound h.2)
        · cases h
  · split at h
    · rename_i T hx; exact .fvar hx (checkApp_sound h)
    · cases h

theorem checkCode_sound : ∀ (fuel : Nat) (Δ : TCtx) (B : Ty) (c : Code .pure),
    checkCode S fuel Δ B c = true → CodeTy S Δ c B
  | 0, _, _, _, h => by rw [checkCode] at h; cases h
  | n + 1, Δ, B, c, h => by
    cases c with
    | «let» d k =>
      rw [checkCode] at h
      simp only [Bool.and_eq_true] at h
      exact .let_ (checkLet_sound h.1) (checkCode_sound n _ _ _ h.2)
    | «fun» d k u =>
      rw [checkCode] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      refine .fun_ ?_ (checkCode_sound n _ _ _ h.1.2) (checkCode_sound n _ _ _ h.2)
      simp only [funParams, ne_eq, List.map_eq_nil_iff, Array.toList_eq_nil_iff]
      simpa using h.1.1
    | jp d k =>
      rw [checkCode] at h
      simp only [Bool.and_eq_true] at h
      exact .jp (checkCode_sound n _ _ _ h.1) (checkCode_sound n _ _ _ h.2)
    | jmp j args =>
      rw [checkCode] at h
      split at h
      · rename_i As Bj hj
        simp only [Bool.and_eq_true] at h
        exact .jmp hj (checkArgs_sound h.1) (of_decide_eq_true h.2)
      · cases h
    | «return» x =>
      rw [checkCode] at h
      split at h
      · rename_i A hx; exact .return_ hx (of_decide_eq_true h)
      · cases h
    | unreach _ => exact .unreach
    | cases cs =>
      rw [checkCode] at h
      split at h
      · rename_i t as hx
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h⟩ := h
        split at h
        · rename_i hN
          replace hN : cs.typeName = ``Nat := by simpa using hN
          rw [hN] at hx
          refine .casesNat hN hx ?_
          intro alt hmem
          have hmem' : alt ∈ cs.alts := by simpa using hmem
          have := Array.all_eq_true_iff_forall_mem.mp h ⟨alt, hmem'⟩ (Array.mem_attach _ _)
          cases alt with
          | alt nm ps k u =>
            try simp only [altKind, altParts] at this
            split at this
            · rename_i hz; replace hz : nm = ``Nat.zero := by simpa using hz
              subst hz
              exact .zero (checkCode_sound n _ _ _ this)
            · split at this
              · rename_i hz hs; replace hs : nm = ``Nat.succ := by simpa using hs
                subst hs
                simp only [Bool.and_eq_true, beq_iff_eq] at this
                exact .succ this.1.1 this.1.2 (checkCode_sound n _ _ _ this.2)
              · cases this
          | default k =>
            try simp only [altKind, altParts] at this
            exact .default (checkCode_sound n _ _ _ this)
          | ctorAlt _ _ u => cases u
        · rename_i hN
          replace hN : cs.typeName ≠ ``Nat := by simpa using hN
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
          obtain ⟨hD, h⟩ := h
          split at h
          · rename_i iv hiv
            refine .cases hN hD hx hiv ?_
            intro alt hmem
            have hmem' : alt ∈ cs.alts := by simpa using hmem
            have := Array.all_eq_true_iff_forall_mem.mp h ⟨alt, hmem'⟩ (Array.mem_attach _ _)
            cases alt with
            | ctorAlt _ _ u => cases u
            | default k =>
              try simp only [altKind, altParts] at this
              exact .default (checkCode_sound n _ _ _ this)
            | alt c' ps k u =>
              try simp only [altKind, altParts] at this
              split at this
              · rename_i np nf hpc
                simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, Bool.or_eq_true,
                  Bool.not_eq_true', List.all_eq_true] at this
                obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := this
                refine .alt h1 hpc h2 h3 (checkLes_sound h4) ?_ (checkCode_sound n _ _ _ h6)
                intro hp D hD
                rcases h5 with h5 | h5
                · exact h5 D hD
                · rw [hp] at h5; cases h5
              · cases this
          · cases h
      · cases h
    | oset _ _ _ _ hp | uset _ _ _ _ hp | sset _ _ _ _ _ _ hp | setTag _ _ _ hp | inc _ _ _ _ _ hp
    | dec _ _ _ _ _ _ hp | del _ _ hp => cases hp

theorem checkDecl_sound {d : Decl .pure} (h : checkDecl S d = true) : DeclTy S d := by
  intro body hb
  unfold checkDecl at h
  rw [hb] at h
  exact checkCode_sound _ _ _ _ h

end

end LcnfProof.Typed
