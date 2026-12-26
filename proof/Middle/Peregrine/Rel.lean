import Middle.Shrink.Eval
import LcnfProof.PassB.Check

/-!
# The relation of Peregrine's λ□ passes

`PS lenv lenv' t t'`: the term `t'` of the target environment `lenv'` is obtained from the term `t`
of the source environment `lenv` by rewriting subterms, at any depth, with

* `lift` (Peregrine's `ELiftConstants`): a closed constructor tree (`CT`: nested applications of
  constructors without block arguments) that is an application becomes a constant of `lenv'`
  whose body is that tree;
* `caseId` (Peregrine's `case_id` of `ELboxOpts`): a `case` on a non-propositional inductive
  without parameters all of whose branches rebuild the matched constructor from its fields
  (`IdBrs`) becomes its (related) scrutinee;
* `appLet` (the applied lets of Peregrine's `let_fun`): an application whose function is related
  to `let x := b' in f'` becomes `let x := b' in f' a'` (the argument lifted under the binder);
* `appCase` (the applied matches of `let_fun`): an application whose function is related to a
  `case` becomes the `case` with the argument applied in every branch (`pushB`);
* `deargC` (dead-argument elimination for constants, MetaRocq's `dearg`): the application of a
  constant `f := λ x. b` whose parameter is dead to an argument becomes a constant `g` of `lenv'`
  whose body is `b'` (related to `b`) with the parameter removed;
* `caseFun` (Peregrine's `case_fun` of `ELboxOpts`): a `case` on a non-propositional inductive
  without parameters whose branches bind no field and are λs becomes the λ of the `case` of their
  bodies; `lamCase` relates the values: the λ of a branch body to the λ of a `case` whose
  (closed) scrutinee evaluates, in `lenv'`, to the constructor of that branch;
* `cseArg` (common subexpression elimination, Peregrine's `ECommonSubexpr`, at the arguments of
  applications): `f s` where `f = F₁[s/0]` contains further occurrences of `s` becomes
  `let x := s' in F x` (the argument is computed once); `cseVal` relates a closed term to the
  target value of its evaluation (the occurrences of `s` in `F₁` are related to the value of `x`).

The other rules are the congruences. `PS` is closed under the closed substitution of related
closed terms whose target is a syntactic value or a λ□ value (`PS.csubst`) and preserves
closedness (`PS.closedn`). The relation of the passes on first-order results is the identity
(`PEval.lean`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift

namespace Middle.PG

/-- Closed constructor trees: constructors without block arguments and their applications. -/
def CT : LBTerm → Bool
  | .construct _ _ [] => true
  | .app f a => CT f && CT a
  | _ => false

/-- The body of the branch of constructor `c` of `ind` with `n` fields that rebuilds the value:
`C (bvar (n-1)) … (bvar 0)`. -/
def idBody (ind : InductiveId) (c n : Nat) : LBTerm :=
  mkApps (.construct ind c []) ((List.range n).reverse.map LBTerm.bvar)

/-- Every branch (the `i`-th one for constructor `c + i`) rebuilds its constructor. -/
def IdBrs (ind : InductiveId) : Nat → List (List BinderName × LBTerm) → Bool
  | _, [] => true
  | c, (ns, b) :: bs => LcnfProof.PassB.tEq b (idBody ind c ns.length) && IdBrs ind (c + 1) bs

/-- The argument pushed into every branch, lifted over the branch's binders. -/
def pushB (a : LBTerm) : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, .app b (lbLift ns.length 0 a)) :: pushB a bs

mutual
/-- The relation of the passes (see the module docstring). -/
inductive PS (lenv lenv' : GlobalDeclarations) : LBTerm → LBTerm → Prop
  | box : PS lenv lenv' .box .box
  | bvar (n : Nat) : PS lenv lenv' (.bvar n) (.bvar n)
  | fvar (x : FVarId) : PS lenv lenv' (.fvar x) (.fvar x)
  | lambda {na : BinderName} {b b' : LBTerm} : PS lenv lenv' b b' →
      PS lenv lenv' (.lambda na b) (.lambda na b')
  | letIn {na : BinderName} {b b' c c' : LBTerm} : PS lenv lenv' b b' → PS lenv lenv' c c' →
      PS lenv lenv' (.letIn na b c) (.letIn na b' c')
  | app {f f' a a' : LBTerm} : PS lenv lenv' f f' → PS lenv lenv' a a' →
      PS lenv lenv' (.app f a) (.app f' a')
  | const (kn : Kername) : PS lenv lenv' (.const kn) (.const kn)
  | construct {i : InductiveId} {c : Nat} {as as' : List LBTerm} : PSL lenv lenv' as as' →
      PS lenv lenv' (.construct i c as) (.construct i c as')
  | case {ip : InductiveId × Nat} {d d' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
      PS lenv lenv' d d' → PSB lenv lenv' bs bs' → PS lenv lenv' (.case ip d bs) (.case ip d' bs')
  | proj {p : ProjectionInfo} {d d' : LBTerm} : PS lenv lenv' d d' →
      PS lenv lenv' (.proj p d) (.proj p d')
  | fix {ds ds' : List (@FixDef LBTerm)} {i : Nat} : PSD lenv lenv' ds ds' →
      PS lenv lenv' (.fix ds i) (.fix ds' i)
  | prim (p : PrimVal) : PS lenv lenv' (.prim p) (.prim p)
  | lift {f a : LBTerm} {k : Kername} {cb : ConstantBody} : CT (.app f a) = true →
      lookupConst lenv' k = some cb → cb.cst_body = some (.app f a) →
      PS lenv lenv' (.app f a) (.const k)
  | caseId {ind : InductiveId} {d d' : LBTerm} {brs : List (List BinderName × LBTerm)} :
      indIsPropAndPars lenv ind = some (false, 0) → IdBrs ind 0 brs = true →
      PS lenv lenv' d d' → PS lenv lenv' (.case (ind, 0) d brs) d'
  | appLet {na : BinderName} {F b' f' a a' : LBTerm} : PS lenv lenv' F (.letIn na b' f') →
      PS lenv lenv' a a' → PS lenv lenv' (.app F a) (.letIn na b' (.app f' (lbLift 1 0 a')))
  | deargC {f g : Kername} {cb cb' : ConstantBody} {na : BinderName} {b b' a : LBTerm} :
      lookupConst lenv f = some cb → cb.cst_body = some (.lambda na b) →
      lookupConst lenv' g = some cb' → cb'.cst_body = some (csubst .box 0 b') →
      PS lenv lenv' b b' → noOcc 0 b' = true → PS lenv lenv' (.app (.const f) a) (.const g)
  | caseFun {ind : InductiveId} {d d' : LBTerm} {na : BinderName}
      {brs brs' : List (List BinderName × LBTerm)} :
      indIsPropAndPars lenv ind = some (false, 0) → PS lenv lenv' d d' →
      PSF lenv lenv' brs brs' →
      PS lenv lenv' (.case (ind, 0) d brs) (.lambda na (.case (ind, 0) (lbLift 1 0 d') brs'))
  | lamCase {ind : InductiveId} {c : Nat} {na na' : BinderName} {e e' d'' : LBTerm}
      {brs' : List (List BinderName × LBTerm)} {cdecl : ConstructorBody} :
      ctorIsPropParsDecl lenv ind c = some (false, 0, cdecl) → cdecl.nargs = 0 →
      brs'[c]? = some ([], e') → PS lenv lenv' e e' → closedn 0 d'' = true →
      LBEval defaultFlags lenv' d'' (.construct ind c []) →
      PS lenv lenv' (.lambda na e) (.lambda na' (.case (ind, 0) d'' brs'))
  | appCase {F d' a a' : LBTerm} {ip : InductiveId × Nat} {brs' : List (List BinderName × LBTerm)} :
      PS lenv lenv' F (.case ip d' brs') → brs' ≠ [] → PS lenv lenv' a a' →
      PS lenv lenv' (.app F a) (.case ip d' (pushB a' brs'))
  | cseVal {s w v : LBTerm} : closedn 0 s = true → closedn 0 w = true →
      LBEval defaultFlags lenv s v → PS lenv lenv' v w → HSame v w →
      LBEval defaultFlags lenv' w w → PS lenv lenv' s w
  | cseArg {na : BinderName} {F₁ F s s' : LBTerm} : PS lenv lenv' F₁ F → PS lenv lenv' s s' →
      PS lenv lenv' (.app (subst s 0 F₁) s) (.letIn na s' (.app F (.bvar 0)))
/-- The branches of `caseFun`: no fields, a λ in the source, its body in the target. -/
inductive PSF (lenv lenv' : GlobalDeclarations) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Prop
  | nil : PSF lenv lenv' [] []
  | cons {na : BinderName} {e e' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
      PS lenv lenv' e e' → PSF lenv lenv' bs bs' →
      PSF lenv lenv' (([], .lambda na e) :: bs) (([], e') :: bs')
/-- `PS` on argument lists. -/
inductive PSL (lenv lenv' : GlobalDeclarations) : List LBTerm → List LBTerm → Prop
  | nil : PSL lenv lenv' [] []
  | cons {a a' : LBTerm} {as as' : List LBTerm} : PS lenv lenv' a a' → PSL lenv lenv' as as' →
      PSL lenv lenv' (a :: as) (a' :: as')
/-- `PS` on case branches (same binders). -/
inductive PSB (lenv lenv' : GlobalDeclarations) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Prop
  | nil : PSB lenv lenv' [] []
  | cons {ns : List BinderName} {b b' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
      PS lenv lenv' b b' → PSB lenv lenv' bs bs' → PSB lenv lenv' ((ns, b) :: bs) ((ns, b') :: bs')
/-- `PS` on fixpoint bodies (same names and recursive-argument indices). -/
inductive PSD (lenv lenv' : GlobalDeclarations) :
    List (@FixDef LBTerm) → List (@FixDef LBTerm) → Prop
  | nil : PSD lenv lenv' [] []
  | cons {nm : BinderName} {b b' : LBTerm} {r : Nat} {ds ds' : List (@FixDef LBTerm)} :
      PS lenv lenv' b b' → PSD lenv lenv' ds ds' →
      PSD lenv lenv' (⟨nm, b, r⟩ :: ds) (⟨nm, b', r⟩ :: ds')
end

variable {lenv lenv' : GlobalDeclarations}

/-! ## Reflexivity -/

mutual
theorem PS.refl : ∀ t : LBTerm, PS lenv lenv' t t
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .lambda _ b => .lambda (PS.refl b)
  | .letIn _ b c => .letIn (PS.refl b) (PS.refl c)
  | .app f a => .app (PS.refl f) (PS.refl a)
  | .const kn => .const kn
  | .construct _ _ as => .construct (PSL.refl as)
  | .case _ d bs => .case (PS.refl d) (PSB.refl bs)
  | .proj _ d => .proj (PS.refl d)
  | .fix ds _ => .fix (PSD.refl ds)
  | .prim p => .prim p
theorem PSL.refl : ∀ as : List LBTerm, PSL lenv lenv' as as
  | [] => .nil
  | a :: as => .cons (PS.refl a) (PSL.refl as)
theorem PSB.refl : ∀ bs : List (List BinderName × LBTerm), PSB lenv lenv' bs bs
  | [] => .nil
  | (_, b) :: bs => .cons (PS.refl b) (PSB.refl bs)
theorem PSD.refl : ∀ ds : List (@FixDef LBTerm), PSD lenv lenv' ds ds
  | [] => .nil
  | ⟨_, b, _⟩ :: ds => .cons (PS.refl b) (PSD.refl ds)
end

/-! ## Constructor trees and identity branches -/

theorem CT.closedn : ∀ {t : LBTerm}, CT t = true → ∀ k, closedn k t = true
  | .construct _ _ [], _, _ => rfl
  | .app f a, h, k => by
    simp only [CT, Bool.and_eq_true] at h
    simp only [EraseProof.closedn, Bool.and_eq_true]
    exact ⟨CT.closedn h.1 k, CT.closedn h.2 k⟩
  | .construct _ _ (_ :: _), h, _ => by simp [CT] at h
  | .box, h, _ | .bvar _, h, _ | .fvar _, h, _ | .lambda .., h, _ | .letIn .., h, _
  | .const _, h, _ | .case .., h, _ | .proj .., h, _ | .fix .., h, _ | .prim _, h, _ => by
    simp [CT] at h

theorem closedn_mkApps_iff {k : Nat} : ∀ {f : LBTerm} {as : List LBTerm},
    closedn k (mkApps f as) = true ↔ closedn k f = true ∧ ∀ a ∈ as, closedn k a = true
  | f, [] => by simp [mkApps]
  | f, a :: as => by
    simp only [mkApps]
    rw [closedn_mkApps_iff]
    simp only [EraseProof.closedn, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    tauto

theorem idBody_closedn (ind : InductiveId) (c n : Nat) : closedn n (idBody ind c n) = true := by
  unfold idBody
  rw [closedn_mkApps_iff]
  refine ⟨rfl, fun a ha => ?_⟩
  simp only [List.mem_map, List.mem_reverse, List.mem_range] at ha
  obtain ⟨i, hi, rfl⟩ := ha
  simpa [EraseProof.closedn] using hi

theorem IdBrs.closedn {ind : InductiveId} : ∀ {c : Nat} {brs : List (List BinderName × LBTerm)},
    IdBrs ind c brs = true → ∀ k, closednB k brs = true
  | _, [], _, _ => rfl
  | c, (ns, b) :: bs, h, k => by
    simp only [IdBrs, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [LcnfProof.PassB.tEq_sound _ _ h1]
    simp only [closednB, Bool.and_eq_true]
    refine ⟨closedn_mono _ ns.length (k + ns.length) (idBody_closedn ind c ns.length) (by omega),
      IdBrs.closedn h2 k⟩

theorem IdBrs.get {ind : InductiveId} : ∀ {c0 : Nat} {brs : List (List BinderName × LBTerm)},
    IdBrs ind c0 brs = true → ∀ {c : Nat} {br : List BinderName × LBTerm}, brs[c]? = some br →
    br.2 = idBody ind (c0 + c) br.1.length
  | _, [], _, _, _, h => by simp at h
  | c0, (ns, b) :: bs, h, 0, br, hb => by
    simp only [IdBrs, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb
    simpa using LcnfProof.PassB.tEq_sound _ _ h.1
  | c0, (ns, b) :: bs, h, c + 1, br, hb => by
    simp only [IdBrs, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_succ] at hb
    rw [IdBrs.get h.2 hb]
    congr 1
    omega

/-! ## Lifts -/

mutual
/-- A closed substitution at the index of a lift cancels it (as
`NaturalModel.EraseSim2.csubst_lift1`). -/
theorem csubst_lift1' (u : LBTerm) : ∀ (t : LBTerm) (k : Nat), csubst u k (lbLift 1 k t) = t
  | .box, _ => rfl
  | .bvar i, k => by
    by_cases h : k ≤ i
    · simp only [lbLift, if_pos h, csubst]
      rw [if_neg (by omega), if_pos (by omega)]
      congr 1
    · simp only [lbLift, if_neg h, csubst]
      rw [if_neg (by omega), if_neg (by omega)]
  | .fvar _, _ => rfl
  | .lambda na b, k => by simp only [lbLift, csubst, csubst_lift1' u b (k + 1)]
  | .letIn na b b', k => by
    simp only [lbLift, csubst, csubst_lift1' u b k, csubst_lift1' u b' (k + 1)]
  | .app f a, k => by simp only [lbLift, csubst, csubst_lift1' u f k, csubst_lift1' u a k]
  | .const _, _ => rfl
  | .construct i c args, k => by simp only [lbLift, csubst, csubst_lift1'L u args k]
  | .case ip c brs, k => by simp only [lbLift, csubst, csubst_lift1' u c k, csubst_lift1'B u brs k]
  | .proj p c, k => by simp only [lbLift, csubst, csubst_lift1' u c k]
  | .fix defs i, k => by
    simp only [lbLift, csubst, EraseProof.TargetLift.length_lbLiftD, csubst_lift1'D u defs (k + defs.length)]
  | .prim _, _ => rfl
theorem csubst_lift1'L (u : LBTerm) : ∀ (as : List LBTerm) (k : Nat),
    csubstL u k (lbLiftL 1 k as) = as
  | [], _ => rfl
  | a :: as, k => by simp only [lbLiftL, csubstL, csubst_lift1' u a k, csubst_lift1'L u as k]
theorem csubst_lift1'B (u : LBTerm) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    csubstB u k (lbLiftB 1 k bs) = bs
  | [], _ => rfl
  | (ns, b) :: bs, k => by
    simp only [lbLiftB, csubstB, csubst_lift1' u b (k + ns.length), csubst_lift1'B u bs k]
theorem csubst_lift1'D (u : LBTerm) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    csubstD u k (lbLiftD 1 k ds) = ds
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, k => by
    simp only [lbLiftD, csubstD, csubst_lift1' u b k, csubst_lift1'D u ds k]
end


mutual
/-- A closed substitution at the index of a lift by `n + 1` leaves a lift by `n`. -/
theorem csubst_liftS (u : LBTerm) (n : Nat) : ∀ (t : LBTerm) (k : Nat),
    csubst u k (lbLift (n + 1) k t) = lbLift n k t
  | .box, _ => rfl
  | .bvar i, k => by
    by_cases h : k ≤ i
    · simp only [lbLift, if_pos h, csubst]
      rw [if_neg (by omega), if_pos (by omega)]
      congr 1
    · simp only [lbLift, if_neg h, csubst]
      rw [if_neg (by omega), if_neg (by omega)]
  | .fvar _, _ => rfl
  | .lambda na b, k => by simp only [lbLift, csubst, csubst_liftS u n b (k + 1)]
  | .letIn na b b', k => by
    simp only [lbLift, csubst, csubst_liftS u n b k, csubst_liftS u n b' (k + 1)]
  | .app f a, k => by simp only [lbLift, csubst, csubst_liftS u n f k, csubst_liftS u n a k]
  | .const _, _ => rfl
  | .construct i c args, k => by simp only [lbLift, csubst, csubst_liftSL u n args k]
  | .case ip c brs, k => by
    simp only [lbLift, csubst, csubst_liftS u n c k, csubst_liftSB u n brs k]
  | .proj p c, k => by simp only [lbLift, csubst, csubst_liftS u n c k]
  | .fix defs i, k => by
    simp only [lbLift, csubst, EraseProof.TargetLift.length_lbLiftD,
      csubst_liftSD u n defs (k + defs.length)]
  | .prim _, _ => rfl
theorem csubst_liftSL (u : LBTerm) (n : Nat) : ∀ (as : List LBTerm) (k : Nat),
    csubstL u k (lbLiftL (n + 1) k as) = lbLiftL n k as
  | [], _ => rfl
  | a :: as, k => by simp only [lbLiftL, csubstL, csubst_liftS u n a k, csubst_liftSL u n as k]
theorem csubst_liftSB (u : LBTerm) (n : Nat) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    csubstB u k (lbLiftB (n + 1) k bs) = lbLiftB n k bs
  | [], _ => rfl
  | (ns, b) :: bs, k => by
    simp only [lbLiftB, csubstB, csubst_liftS u n b (k + ns.length), csubst_liftSB u n bs k]
theorem csubst_liftSD (u : LBTerm) (n : Nat) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    csubstD u k (lbLiftD (n + 1) k ds) = lbLiftD n k ds
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, k => by
    simp only [lbLiftD, csubstD, csubst_liftS u n b k, csubst_liftSD u n ds k]
end

mutual
/-- A lift by `0` is the identity. -/
theorem lbLift_zero : ∀ (t : LBTerm) (k : Nat), lbLift 0 k t = t
  | .box, _ => rfl
  | .bvar i, k => by simp only [lbLift, Nat.add_zero]; split <;> rfl
  | .fvar _, _ => rfl
  | .lambda na b, k => by simp only [lbLift, lbLift_zero b (k + 1)]
  | .letIn na b b', k => by simp only [lbLift, lbLift_zero b k, lbLift_zero b' (k + 1)]
  | .app f a, k => by simp only [lbLift, lbLift_zero f k, lbLift_zero a k]
  | .const _, _ => rfl
  | .construct i c args, k => by simp only [lbLift, lbLiftL_zero args k]
  | .case ip c brs, k => by simp only [lbLift, lbLift_zero c k, lbLiftB_zero brs k]
  | .proj p c, k => by simp only [lbLift, lbLift_zero c k]
  | .fix defs i, k => by
    simp only [lbLift, lbLiftD_zero defs (k + defs.length)]
  | .prim _, _ => rfl
theorem lbLiftL_zero : ∀ (as : List LBTerm) (k : Nat), lbLiftL 0 k as = as
  | [], _ => rfl
  | a :: as, k => by simp only [lbLiftL, lbLift_zero a k, lbLiftL_zero as k]
theorem lbLiftB_zero : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat), lbLiftB 0 k bs = bs
  | [], _ => rfl
  | (ns, b) :: bs, k => by simp only [lbLiftB, lbLift_zero b (k + ns.length), lbLiftB_zero bs k]
theorem lbLiftD_zero : ∀ (ds : List (@FixDef LBTerm)) (k : Nat), lbLiftD 0 k ds = ds
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, k => by simp only [lbLiftD, lbLift_zero b k, lbLiftD_zero ds k]
end

/-- Substituting as many terms as a lift adds indices cancels it. -/
theorem substl_lift : ∀ (us : List LBTerm) (a : LBTerm), substl us (lbLift us.length 0 a) = a
  | [], a => by simp [substl, lbLift_zero]
  | u :: us, a => by
    show substl us (csubst u 0 (lbLift (us.length + 1) 0 a)) = a
    rw [csubst_liftS, substl_lift]

/-! ## Lengths and lookups -/

theorem PSL.length {as as' : List LBTerm} (h : PSL lenv lenv' as as') : as.length = as'.length := by
  induction as generalizing as' with
  | nil => cases h; rfl
  | cons a as ih => cases h with | cons _ h' => simp [ih h']

theorem PSD.length {ds ds' : List (@FixDef LBTerm)} (h : PSD lenv lenv' ds ds') :
    ds.length = ds'.length := by
  induction ds generalizing ds' with
  | nil => cases h; rfl
  | cons d ds ih => cases h with | cons _ h' => simp [ih h']

theorem PSL.get {as as' : List LBTerm} (h : PSL lenv lenv' as as') {i : Nat} {a : LBTerm}
    (hi : as[i]? = some a) : ∃ a', as'[i]? = some a' ∧ PS lenv lenv' a a' := by
  induction as generalizing as' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem PSB.get {bs bs' : List (List BinderName × LBTerm)} (h : PSB lenv lenv' bs bs') {i : Nat}
    {br : List BinderName × LBTerm} (hi : bs[i]? = some br) :
    ∃ b', bs'[i]? = some (br.1, b') ∧ PS lenv lenv' br.2 b' := by
  induction bs generalizing bs' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem PSD.get {ds ds' : List (@FixDef LBTerm)} (h : PSD lenv lenv' ds ds') {i : Nat}
    {d : @FixDef LBTerm} (hi : ds[i]? = some d) :
    ∃ b', ds'[i]? = some ⟨d.name, b', d.principalArgIdx⟩ ∧ PS lenv lenv' d.body b' := by
  induction ds generalizing ds' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem PSF.get {bs bs' : List (List BinderName × LBTerm)} (h : PSF lenv lenv' bs bs') {i : Nat}
    {br : List BinderName × LBTerm} (hi : bs[i]? = some br) :
    ∃ na e e', br = ([], .lambda na e) ∧ bs'[i]? = some ([], e') ∧ PS lenv lenv' e e' := by
  induction bs generalizing bs' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi; exact ⟨_, _, _, rfl, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem PSL.append : ∀ {as as' bs bs' : List LBTerm}, PSL lenv lenv' as as' →
    PSL lenv lenv' bs bs' → PSL lenv lenv' (as ++ bs) (as' ++ bs')
  | [], [], _, _, .nil, h' => h'
  | _ :: _, _ :: _, _, _, .cons ha h, h' => .cons ha (PSL.append h h')

theorem PSL.drop : ∀ {as as' : List LBTerm}, PSL lenv lenv' as as' → ∀ n : Nat,
    PSL lenv lenv' (as.drop n) (as'.drop n)
  | [], [], .nil, _ => by simp only [List.drop_nil]; exact .nil
  | _ :: _, _ :: _, .cons ha h, 0 => .cons ha h
  | _ :: _, _ :: _, .cons _ h, n + 1 => PSL.drop h n

theorem PSL.reverse : ∀ {as as' : List LBTerm}, PSL lenv lenv' as as' →
    PSL lenv lenv' as.reverse as'.reverse
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons ha h => by
    simp only [List.reverse_cons]
    exact (PSL.reverse h).append (.cons ha .nil)

/-- Related spines. -/
theorem PS.mkApps : ∀ {as as' : List LBTerm}, PSL lenv lenv' as as' → ∀ {f f' : LBTerm},
    PS lenv lenv' f f' → PS lenv lenv' (EraseProof.mkApps f as) (EraseProof.mkApps f' as')
  | [], [], .nil, _, _, hf => hf
  | _ :: _, _ :: _, .cons ha h, _, _, hf => PS.mkApps h (.app hf ha)

/-! ## Closed substitution -/

theorem csubstB_closed_eq {u : LBTerm} {k : Nat} : ∀ {brs : List (List BinderName × LBTerm)},
    closednB 0 brs = true → csubstB u k brs = brs
  | [], _ => rfl
  | (ns, b) :: bs, h => by
    simp only [closednB, Bool.and_eq_true, Nat.zero_add] at h
    simp only [csubstB, csubst_closedn u b ns.length (k + ns.length) h.1 (by omega),
      csubstB_closed_eq h.2]

theorem csubstB_pushB {u : LBTerm} (hu : EraseProof.closedn 0 u = true) {a : LBTerm} {k : Nat} :
    ∀ brs : List (List BinderName × LBTerm),
      csubstB u k (pushB a brs) = pushB (EraseProof.csubst u k a) (csubstB u k brs)
  | [] => rfl
  | (ns, b) :: bs => by
    simp only [pushB, csubstB, EraseProof.csubst]
    rw [EraseProof.TargetLift.csubst_lbLift hu ns.length a k 0 (Nat.zero_le _), csubstB_pushB hu bs]

theorem csubstB_ne_nil {u : LBTerm} {k : Nat} {brs : List (List BinderName × LBTerm)}
    (h : brs ≠ []) : csubstB u k brs ≠ [] := by
  cases brs with
  | nil => exact absurd rfl h
  | cons x xs => obtain ⟨_, _⟩ := x; simp [csubstB]

mutual
/-- **`PS` is closed under the closed substitution of related closed terms.** -/
theorem PS.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hu' : EraseProof.closedn 0 u' = true) (huu : PS lenv lenv' u u')
    {t t' : LBTerm} :
    PS lenv lenv' t t' → ∀ k, PS lenv lenv' (EraseProof.csubst u k t) (EraseProof.csubst u' k t')
  | .box, _ => .box
  | .bvar n, k => by
    simp only [EraseProof.csubst]
    split
    · exact huu
    · split
      · exact .bvar _
      · exact .bvar _
  | .fvar x, _ => .fvar x
  | .lambda hb, k => .lambda (PS.csubst hu hu' huu hb (k + 1))
  | .letIn hb hc, k => .letIn (PS.csubst hu hu' huu hb k) (PS.csubst hu hu' huu hc (k + 1))
  | .app hf ha, k => .app (PS.csubst hu hu' huu hf k) (PS.csubst hu hu' huu ha k)
  | .const kn, _ => .const kn
  | .construct has, k => .construct (PSL.csubst hu hu' huu has k)
  | .case hd hbs, k => .case (PS.csubst hu hu' huu hd k) (PSB.csubst hu hu' huu hbs k)
  | .proj hd, k => .proj (PS.csubst hu hu' huu hd k)
  | .fix hds, k => by
    simp only [EraseProof.csubst]
    rw [← PSD.length hds]
    exact .fix (PSD.csubst hu hu' huu hds _)
  | .prim p, _ => .prim p
  | @PS.lift _ _ f a _ _ hct hl hb, k => by
    have hc : EraseProof.closedn 0 (.app f a) = true := CT.closedn hct 0
    rw [csubst_closedn u _ 0 k hc (Nat.zero_le _)]
    exact .lift hct hl hb
  | @PS.caseId _ _ _ _ _ brs hi hid hd, k => by
    simp only [EraseProof.csubst]
    rw [csubstB_closed_eq (IdBrs.closedn hid 0)]
    exact .caseId hi hid (PS.csubst hu hu' huu hd k)
  | .deargC hl hb hl' hb' sb hn, k => .deargC hl hb hl' hb' sb hn
  | .appCase hF hne ha, k => by
    simp only [EraseProof.csubst]
    rw [csubstB_pushB hu']
    have h1 := PS.csubst hu hu' huu hF k
    simp only [EraseProof.csubst] at h1
    exact .appCase h1 (csubstB_ne_nil hne) (PS.csubst hu hu' huu ha k)
  | .cseVal hs hw hv hp hh hww, k => by
    rw [csubst_closedn u _ 0 k hs (Nat.zero_le _), csubst_closedn u' _ 0 k hw (Nat.zero_le _)]
    exact .cseVal hs hw hv hp hh hww
  | .cseArg hF hs, k => by
    simp only [EraseProof.csubst]
    rw [csubst_subst hu _ _ 0 k (Nat.zero_le _), Nat.sub_zero]
    have hb : (if k + 1 = 0 then u' else if k + 1 < 0 then LBTerm.bvar (0 - 1) else LBTerm.bvar 0) =
        LBTerm.bvar 0 := by simp
    rw [hb]
    exact .cseArg (PS.csubst hu hu' huu hF (k + 1)) (PS.csubst hu hu' huu hs k)
  | .caseFun hi hd hbs, k => by
    simp only [EraseProof.csubst]
    rw [EraseProof.TargetLift.csubst_lbLift hu' 1 _ k 0 (Nat.zero_le _)]
    exact .caseFun hi (PS.csubst hu hu' huu hd k)
      (PSF.csubst hu hu' huu hbs k)
  | .lamCase hc hn hb he hd hev, k => by
    simp only [EraseProof.csubst]
    rw [csubst_closedn u' _ 0 (k + 1) hd (Nat.zero_le _)]
    have h2 := csubstB_get (u := u') (k := k + 1) hb
    simp only [List.length_nil, Nat.add_zero] at h2
    exact .lamCase hc hn h2 (PS.csubst hu hu' huu he (k + 1)) hd hev
  | .appLet hF ha, k => by
    simp only [EraseProof.csubst]
    rw [EraseProof.TargetLift.csubst_lbLift hu' 1 _ k 0 (Nat.zero_le _)]
    have h1 := PS.csubst hu hu' huu hF k
    simp only [EraseProof.csubst] at h1
    exact .appLet h1 (PS.csubst hu hu' huu ha k)
theorem PSL.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hu' : EraseProof.closedn 0 u' = true) (huu : PS lenv lenv' u u') {as as' : List LBTerm} :
    PSL lenv lenv' as as' → ∀ k, PSL lenv lenv' (csubstL u k as) (csubstL u' k as')
  | .nil, _ => .nil
  | .cons ha has, k => .cons (PS.csubst hu hu' huu ha k) (PSL.csubst hu hu' huu has k)
theorem PSB.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hu' : EraseProof.closedn 0 u' = true) (huu : PS lenv lenv' u u')
    {bs bs' : List (List BinderName × LBTerm)} :
    PSB lenv lenv' bs bs' → ∀ k, PSB lenv lenv' (csubstB u k bs) (csubstB u' k bs')
  | .nil, _ => .nil
  | .cons hb hbs, k => .cons (PS.csubst hu hu' huu hb _) (PSB.csubst hu hu' huu hbs k)
theorem PSD.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hu' : EraseProof.closedn 0 u' = true) (huu : PS lenv lenv' u u')
    {ds ds' : List (@FixDef LBTerm)} :
    PSD lenv lenv' ds ds' → ∀ k, PSD lenv lenv' (csubstD u k ds) (csubstD u' k ds')
  | .nil, _ => .nil
  | .cons hb hds, k => .cons (PS.csubst hu hu' huu hb k) (PSD.csubst hu hu' huu hds k)
theorem PSF.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hu' : EraseProof.closedn 0 u' = true) (huu : PS lenv lenv' u u')
    {bs bs' : List (List BinderName × LBTerm)} :
    PSF lenv lenv' bs bs' → ∀ k, PSF lenv lenv' (csubstB u k bs) (csubstB u' (k + 1) bs')
  | .nil, _ => .nil
  | .cons he hbs, k => by
    simp only [csubstB, List.length_nil, Nat.add_zero, EraseProof.csubst]
    exact .cons (PS.csubst hu hu' huu he (k + 1)) (PSF.csubst hu hu' huu hbs k)
end

/-- `PS` is closed under `substl` of related closed terms. -/
theorem PS.substl : ∀ {us us' : List LBTerm}, PSL lenv lenv' us us' →
    (∀ u ∈ us, EraseProof.closedn 0 u = true) → (∀ u ∈ us', EraseProof.closedn 0 u = true) →
    ∀ {t t' : LBTerm}, PS lenv lenv' t t' →
      PS lenv lenv' (EraseProof.substl us t) (EraseProof.substl us' t')
  | [], [], _, _, _, _, _, h => h
  | u :: us, u' :: us', .cons hu hus, hc, hc', t, t', h => by
    show PS lenv lenv' (EraseProof.substl us (EraseProof.csubst u 0 t))
      (EraseProof.substl us' (EraseProof.csubst u' 0 t'))
    exact PS.substl hus (fun v hv => hc v (List.mem_cons_of_mem _ hv))
      (fun v hv => hc' v (List.mem_cons_of_mem _ hv))
      (PS.csubst (hc u List.mem_cons_self) (hc' u' List.mem_cons_self) hu h 0)

end Middle.PG
