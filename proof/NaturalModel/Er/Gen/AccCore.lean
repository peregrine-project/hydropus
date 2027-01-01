import NaturalModel.Er.Gen.WalkProg

/-!
# The block of a definition has no effect on the oracle and on the walk

The program `P` of the kernel's type theory has no blocks of mutual definitions (`modelDecl` writes `all := [name]`), while the
eraser reads the declarations with their blocks. The two lists have the same lookups up to the field `all` of definitions, theorems
and opaque constants (`SameLk`). No function of the oracle and of the walk reads this field, so each has the same answer over both
lists: `walk_lk`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof

/-- The two answers are the same up to the block of a definition. -/
inductive SameD : Option ConstantInfo → Option ConstantInfo → Prop where
  | refl (o : Option ConstantInfo) : SameD o o
  | defn (d : DefinitionVal) (as : List Name) : SameD (some (.defnInfo d)) (some (.defnInfo { d with all := as }))
  | thm (d : TheoremVal) (as : List Name) : SameD (some (.thmInfo d)) (some (.thmInfo { d with all := as }))
  | opq (d : OpaqueVal) (as : List Name) : SameD (some (.opaqueInfo d)) (some (.opaqueInfo { d with all := as }))

/-- The two lists have the same lookups, up to the blocks of definitions. -/
def SameLk (d₁ d₂ : List ConstantInfo) : Prop := ∀ c, SameD (findConst d₁ c) (findConst d₂ c)

section lk

variable {d₁ d₂ : List ConstantInfo} (H : SameLk d₁ d₂)
include H

theorem SameLk.ind (c : Name) (iv : InductiveVal) :
    findConst d₁ c = some (.inductInfo iv) ↔ findConst d₂ c = some (.inductInfo iv) := by
  have h := H c
  generalize findConst d₁ c = o₁ at h ⊢
  generalize findConst d₂ c = o₂ at h ⊢
  cases h <;> simp

theorem ctorAlts_lk : ∀ cs, ctorAlts d₁ cs = ctorAlts d₂ cs
  | [] => rfl
  | c :: cs => by
    have h := H c
    unfold ctorAlts
    rw [ctorAlts_lk cs]
    generalize findConst d₁ c = o₁ at h ⊢
    generalize findConst d₂ c = o₂ at h ⊢
    cases h <;> rfl

theorem blockCtorCount_lk : ∀ cs, blockCtorCount d₁ cs = blockCtorCount d₂ cs
  | [] => rfl
  | c :: cs => by
    have h := H c
    unfold blockCtorCount
    rw [blockCtorCount_lk cs]
    generalize findConst d₁ c = o₁ at h ⊢
    generalize findConst d₂ c = o₂ at h ⊢
    cases h <;> rfl

theorem casesInfo_lk (n : Name) : casesInfo? d₁ n = casesInfo? d₂ n := by
  unfold casesInfo?
  split
  · rename_i T
    simp only [ctorAlts_lk H, blockCtorCount_lk H]
    have h1 := H (.str T "casesOn")
    have h2 := H T
    have h3 := H (mkRecName T)
    generalize findConst d₁ (.str T "casesOn") = o₁ at h1 ⊢
    generalize findConst d₂ (.str T "casesOn") = o₂ at h1 ⊢
    generalize findConst d₁ T = p₁ at h2 ⊢
    generalize findConst d₂ T = p₂ at h2 ⊢
    generalize findConst d₁ (mkRecName T) = q₁ at h3 ⊢
    generalize findConst d₂ (mkRecName T) = q₂ at h3 ⊢
    cases h1 <;> cases h2 <;> cases h3 <;> first
      | rfl
      | (rcases p₁ with _ | (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl)
      | (rcases o₁ with _ | (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl)
      | (rcases p₁ with _ | (_ | _ | _ | _ | _ | _ | _ | _) <;> rcases q₁ with _ | (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl)
      | (rcases o₁ with _ | (_ | _ | _ | _ | _ | _ | _ | _) <;> rcases p₁ with _ | (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl)
  · rfl

theorem iotaMinors_lk (rv : RecursorVal) : Pure.iotaMinors? d₁ rv = Pure.iotaMinors? d₂ rv := by
  unfold Pure.iotaMinors?
  split
  · rename_i T _
    have h := H T
    generalize findConst d₁ T = o₁ at h ⊢
    generalize findConst d₂ T = o₂ at h ⊢
    cases h <;> try rfl
    split
    · refine congrArg (· >>= _) (congrArg (List.mapM · _) (funext fun c => ?_))
      have h := H c
      generalize findConst d₁ c = o₁ at h ⊢
      generalize findConst d₂ c = o₂ at h ⊢
      cases h <;> rfl
    · rfl
  · rfl

theorem iotaRhs_lk : Pure.iotaRhs? d₁ = Pure.iotaRhs? d₂ := by
  funext r us rv minors args t
  unfold Pure.iotaRhs?
  split
  · rename_i c _ cargs _
    have h := H c
    generalize findConst d₁ c = o₁ at h ⊢
    generalize findConst d₂ c = o₂ at h ⊢
    cases h <;> rfl
  · rfl

theorem iotaApp_lk : Pure.iotaApp? d₁ = Pure.iotaApp? d₂ := by
  funext e
  unfold Pure.iotaApp?
  split
  · rename_i r us args _
    simp only [iotaMinors_lk H]
    have h := H r
    generalize findConst d₁ r = o₁ at h ⊢
    generalize findConst d₂ r = o₂ at h ⊢
    cases h <;> rfl
  · rfl

theorem whnf_lk : ∀ f, Pure.whnf ⟨d₁⟩ f = Pure.whnf ⟨d₂⟩ f
  | 0 => rfl
  | f + 1 => by
    have ih := whnf_lk f
    funext ls e
    cases e with
    | app g a => simp only [Pure.whnf, ih, iotaApp_lk H, iotaRhs_lk H]
    | letE => simp only [Pure.whnf, ih]
    | mdata => simp only [Pure.whnf, ih]
    | fvar => simp only [Pure.whnf, ih]
    | const c us =>
      simp only [Pure.whnf, ih]
      have h := H c
      generalize findConst d₁ c = o₁ at h ⊢
      generalize findConst d₂ c = o₂ at h ⊢
      cases h <;> rfl
    | proj S i s =>
      simp only [Pure.whnf, ih]
      refine bind_congr fun w => ?_
      split
      · rename_i c _ args _
        have h := H c
        generalize findConst d₁ c = o₁ at h ⊢
        generalize findConst d₂ c = o₂ at h ⊢
        cases h <;> rfl
      · rfl
    | _ => rfl

theorem instForalls_lk (f : Nat) (ls : List Local) : ∀ (as : List Expr) (r : Expr),
    Pure.instForalls ⟨d₁⟩ f ls r as = Pure.instForalls ⟨d₂⟩ f ls r as
  | [], _ => by simp only [Pure.instForalls]
  | a :: as, r => by
    simp only [Pure.instForalls, whnf_lk H]
    refine bind_congr fun w => ?_
    split
    · exact instForalls_lk f ls as _
    · rfl

theorem instProjs_lk (f : Nat) (ls : List Local) (S : Name) (s : Expr) : ∀ (n j : Nat) (r : Expr),
    Pure.instProjs ⟨d₁⟩ f ls S s n j r = Pure.instProjs ⟨d₂⟩ f ls S s n j r
  | 0, _, _ => by simp only [Pure.instProjs]
  | n + 1, j, r => by
    simp only [Pure.instProjs, whnf_lk H]
    refine bind_congr fun w => ?_
    split
    · exact instProjs_lk f ls S s n _ _
    · rfl

theorem inferType_lk : ∀ f, Pure.inferType ⟨d₁⟩ f = Pure.inferType ⟨d₂⟩ f
  | 0 => rfl
  | f + 1 => by
    have ih := inferType_lk f
    funext ls Γ e
    cases e with
    | const c us =>
      simp only [Pure.inferType]
      have h := H c
      generalize findConst d₁ c = o₁ at h ⊢
      generalize findConst d₂ c = o₂ at h ⊢
      cases h <;> rfl
    | proj S i s =>
      simp only [Pure.inferType, ih, whnf_lk H, instProjs_lk H, instForalls_lk H]
      refine bind_congr fun T => bind_congr fun w => ?_
      split
      · rename_i S' us args _
        have h2 := H S
        have h3 := H (mkRecName S)
        generalize findConst d₁ S = p₁ at h2 ⊢
        generalize findConst d₂ S = p₂ at h2 ⊢
        generalize findConst d₁ (mkRecName S) = q₁ at h3 ⊢
        generalize findConst d₂ (mkRecName S) = q₂ at h3 ⊢
        cases h2 <;> cases h3 <;> try first
          | (cases S' == S <;> rcases p₁ with _ | (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl)
          | (cases S' == S <;> rfl)
        split
        · rename_i I R _ _ _
          split
          · rfl
          split
          · rename_i c _ _
            have h := H c
            generalize findConst d₁ c = o₁ at h ⊢
            generalize findConst d₂ c = o₂ at h ⊢
            cases h <;> rfl
          · rfl
        · rfl
      · rfl
    | bvar i => simp only [Pure.inferType]
    | fvar i => simp only [Pure.inferType]
    | mvar i => simp only [Pure.inferType]
    | sort i => simp only [Pure.inferType]
    | lit l => cases l <;> simp only [Pure.inferType]
    | app => simp only [Pure.inferType, ih, whnf_lk H]
    | lam => simp only [Pure.inferType, ih]
    | forallE => simp only [Pure.inferType, ih, whnf_lk H]
    | letE => simp only [Pure.inferType, ih]
    | mdata => simp only [Pure.inferType, ih]

theorem isArity_lk : ∀ f, Pure.isArity ⟨d₁⟩ f = Pure.isArity ⟨d₂⟩ f
  | 0 => rfl
  | f + 1 => by funext ls T; simp only [Pure.isArity, whnf_lk H, isArity_lk f]

theorem typeLevel_lk (f : Nat) : Pure.typeLevel ⟨d₁⟩ f = Pure.typeLevel ⟨d₂⟩ f := by
  funext ls e; simp only [Pure.typeLevel, whnf_lk H, inferType_lk H]

theorem isErasable_lk (f : Nat) : Pure.isErasable ⟨d₁⟩ f = Pure.isErasable ⟨d₂⟩ f := by
  funext ls e
  unfold Pure.isErasable
  simp only [whnf_lk H, inferType_lk H, isArity_lk H]
  split
  · rename_i c _ _ _
    have h := H c
    generalize findConst d₁ c = o₁ at h ⊢
    generalize findConst d₂ c = o₂ at h ⊢
    cases h <;> rfl
  · rfl

/-! ## The walk -/

theorem recData_lk (r : RecursorVal) : recData d₁ r = recData d₂ r := by
  have h1 : (EvalEnv.mk d₁ (fun _ => false) fun _ => none).indOf? = (EvalEnv.mk d₂ (fun _ => false) fun _ => none).indOf? := by
    funext c
    have h : SameD (findDecl d₁ c) (findDecl d₂ c) := H c
    unfold EvalEnv.indOf?
    dsimp only
    generalize findDecl d₁ c = o₁ at h ⊢
    generalize findDecl d₂ c = o₂ at h ⊢
    cases h <;> rfl
  have h2 : (EvalEnv.mk d₁ (fun _ => false) fun _ => none).ctorOf? = (EvalEnv.mk d₂ (fun _ => false) fun _ => none).ctorOf? := by
    funext c
    have h : SameD (findDecl d₁ c) (findDecl d₂ c) := H c
    unfold EvalEnv.ctorOf?
    dsimp only
    generalize findDecl d₁ c = o₁ at h ⊢
    generalize findDecl d₂ c = o₂ at h ⊢
    cases h <;> rfl
  unfold recData EvalEnv.recBlock?
  rw [h1, h2]

variable {lenv : GlobalDeclarations} {S : List At} {lps : List Name} {p : List Bool} {self : Option SelfW}

theorem headW_lk (e : Expr) : headW ⟨d₁, lenv, S, lps, p, self⟩ e = headW ⟨d₂, lenv, S, lps, p, self⟩ e := by
  unfold headW
  split
  · rename_i c us
    dsimp only
    split
    · rfl
    rw [casesInfo_lk H]
    split
    · rename_i ci _
      have h := H ci.indName
      generalize findConst d₁ ci.indName = o₁ at h ⊢
      generalize findConst d₂ ci.indName = o₂ at h ⊢
      cases h <;> rfl
    · have h := H c
      generalize findConst d₁ c = o₁ at h ⊢
      generalize findConst d₂ c = o₂ at h ⊢
      cases h <;> try rfl
      cases o₁ with
      | none => rfl
      | some ci =>
        cases ci with
        | ctorInfo cv =>
          dsimp only [WCtx.indOf]
          have h := H cv.induct
          generalize findConst d₁ cv.induct = o₁ at h ⊢
          generalize findConst d₂ cv.induct = o₂ at h ⊢
          cases h <;> rfl
        | _ => rfl
  · rfl

theorem isData_lk (ls : List Local) (e : Expr) :
    WCtx.isData ⟨d₁, lenv, S, lps, p, self⟩ ls e = WCtx.isData ⟨d₂, lenv, S, lps, p, self⟩ ls e := by
  unfold WCtx.isData; rw [typeLevel_lk H]

theorem isBox_lk (ls : List Local) (e : Expr) :
    WCtx.isBox ⟨d₁, lenv, S, lps, p, self⟩ ls e = WCtx.isBox ⟨d₂, lenv, S, lps, p, self⟩ ls e := by
  unfold WCtx.isBox; rw [typeLevel_lk H, isErasable_lk H]

theorem declB_lk (iv : InductiveVal) (prop : Bool) :
    WCtx.declB ⟨d₁, lenv, S, lps, p, self⟩ iv prop = WCtx.declB ⟨d₂, lenv, S, lps, p, self⟩ iv prop := by
  unfold WCtx.declB
  refine congrArg (iv.all.all ·) (funext fun T => ?_)
  dsimp only
  have h := H T
  generalize findConst d₁ T = o₁ at h ⊢
  generalize findConst d₂ T = o₂ at h ⊢
  cases h <;> try rfl
  cases o₁ with
  | none => rfl
  | some ci =>
    cases ci with
    | inductInfo iv' =>
      refine congrArg (iv'.ctors.all ·) (funext fun c => ?_)
      have h := H c
      generalize findConst d₁ c = o₁ at h ⊢
      generalize findConst d₂ c = o₂ at h ⊢
      cases h <;> rfl
    | _ => rfl

theorem natId_lk : natId? d₁ lenv = natId? d₂ lenv := by
  unfold natId?
  simp only [declB_lk H]
  have h := H ``Nat
  generalize findConst d₁ ``Nat = o₁ at h ⊢
  generalize findConst d₂ ``Nat = o₂ at h ⊢
  cases h <;> rfl

theorem walkHead_lk (rec : WalkT) (h : HeadW) (hh : ∀ i sw us, h ≠ .slf i sw us) (ls : List Local) (xs : List Slot) (k : Nat) (e : Expr) (as : List Expr) (tb : LBTerm) :
    walkHead ⟨d₁, lenv, S, lps, p, none⟩ rec h ls xs k e as tb = walkHead ⟨d₂, lenv, S, lps, p, none⟩ rec h ls xs k e as tb := by
  have halt : ∀ (gs : List SlotTag) ls xs k e tb, walkAlt ⟨d₁, lenv, S, lps, p, none⟩ rec gs ls xs k e tb =
      walkAlt ⟨d₂, lenv, S, lps, p, none⟩ rec gs ls xs k e tb := by
    intro gs
    induction gs with
    | nil => intro ls xs k e tb; simp only [walkAlt]
    | cons g gs ih =>
      intro ls xs k e tb
      cases e <;> simp only [walkAlt, ih, inferType_lk H, whnf_lk H]
  have halts : ∀ ls k as ns bs, walkAlts ⟨d₁, lenv, S, lps, p, none⟩ rec ls k as ns bs =
      walkAlts ⟨d₂, lenv, S, lps, p, none⟩ rec ls k as ns bs := by
    intro ls k as
    induction as with
    | nil => intro ns bs; cases ns <;> cases bs <;> rfl
    | cons a as ih =>
      intro ns bs
      cases ns <;> cases bs <;> try rfl
      simp only [walkAlts, halt, ih]
  cases h with
  | slf i sw us => exact absurd rfl (hh i sw us)
  | cst c us => simp only [walkHead, isData_lk H]
  | ctor cv iv => simp only [walkHead, declB_lk H]
  | quotMk => rfl
  | quotLift => simp only [walkHead, isData_lk H]
  | bad => rfl
  | other => rfl
  | cases ci iv =>
    simp only [walkHead, walkCases, declB_lk H, isData_lk H, halts]
    rfl
  | recr r => simp only [walkHead, walkRec, walkEmpty, walkCast, walkRecD, declB_lk H, isData_lk H, recData_lk H]

/-- **The walk outside of a recursive definition does not read the blocks of definitions.** -/
theorem walk_lk : ∀ f, walk ⟨d₁, lenv, S, lps, p, none⟩ f = walk ⟨d₂, lenv, S, lps, p, none⟩ f
  | 0 => rfl
  | f + 1 => by
    have ih := walk_lk f
    funext ls xs k e tb
    have happs : ∀ e, walkApps ⟨d₁, lenv, S, lps, p, none⟩ (walk ⟨d₂, lenv, S, lps, p, none⟩ f) ls xs k e tb =
        walkApps ⟨d₂, lenv, S, lps, p, none⟩ (walk ⟨d₂, lenv, S, lps, p, none⟩ f) ls xs k e tb := by
      intro e
      show walkSpine _ _ _ _ _ _ _ = walkSpine _ _ _ _ _ _ _
      unfold walkSpine
      rw [headW_lk H]
      split
      · rfl
      · unfold walkApp; simp only [isData_lk H]
      · rename_i hw _ _
        unfold walkApp walkEta
        rw [walkHead_lk H _ _ fun i sw us h => by
          unfold headW at h
          dsimp only [Option.bind] at h
          repeat' split at h
          all_goals cases h]
        simp only [isData_lk H, inferType_lk H, whnf_lk H]
    show walkStep _ (walk _ f) ls xs k e tb = walkStep _ (walk _ f) ls xs k e tb
    rw [ih]
    cases tb with
    | box => cases e <;> simp only [walkStep] <;> exact isBox_lk H _ _
    | _ =>
      cases e with
      | app | const | bvar | sort | mvar | forallE => simp only [walkStep]; exact happs _
      | mdata | fvar | lam | letE => rfl
      | lit l =>
        cases l with
        | strVal => simp only [walkStep]; exact happs _
        | natVal n =>
          simp only [walkStep, declB_lk H]
          have h := H ``Nat
          generalize findConst d₁ ``Nat = o₁ at h ⊢
          generalize findConst d₂ ``Nat = o₂ at h ⊢
          cases h <;> rfl
      | proj T i e =>
        simp only [walkStep, declB_lk H, isData_lk H]
        all_goals
          have h := H T
          generalize findConst d₁ T = o₁ at h ⊢
          generalize findConst d₂ T = o₂ at h ⊢
          cases h <;> rfl

end lk

end NaturalModel.E4.Gen
