import Middle.HeadlineL.RunE
import LcnfProof.Init.LocInl
import Middle.Inline.Hyd.Fast.Scope
import Middle.Inline.Hyd.Fast.Tab

/-!
# The checks of the LCNF program with maps

`Typed.checkCode` (the typing of the code of Lean's compiler) and `scopedC` (its scopes) keep the variables in a list and look up each operand in it:
quadratic in the length of a body. `checkCodeT` and `scopedCT` keep them in a map; a value is checked in the list of the bindings of its operands (`fewB`).
`checkCodeT_eq`, `scopedCT_eq`: they are the functions of the theorems. `checkDecl_csimp` … `lcnfCheckT_csimp`: the callers.
-/

open Lean Lean.Compiler.LCNF Erasure.FromLCNF

namespace Middle.Inline.Hyd.Fast.LcnfT

open LcnfProof LcnfProof.Typed LcnfProof.Sim LcnfProof.Sim.Adequacy LcnfProof.Checked Middle.HeadlineL

/-! ## The operands -/

def argFV : Arg .pure → List FVarId
  | .fvar x => [x]
  | _ => []

def argsFV (as : List (Arg .pure)) : List FVarId := as.flatMap argFV

def letFV : LetValue .pure → List FVarId
  | .proj _ _ x _ => [x]
  | .const _ _ args _ => argsFV args.toList
  | .fvar f args => f :: argsFV args.toList
  | _ => []

section
variable (S : Sig)

theorem checkArg_congr {Δ Δ' : TCtx} (a : Arg .pure) (T : Ty) (h : ∀ x ∈ argFV a, Δ.find? x = Δ'.find? x) :
    checkArg S Δ a T = checkArg S Δ' a T := by
  cases a with
  | fvar x => simp only [checkArg, h x (by simp [argFV])]
  | _ => rfl

theorem checkArgs_congr {Δ Δ' : TCtx} : ∀ (as : List (Arg .pure)) (As : List Ty), (∀ x ∈ argsFV as, Δ.find? x = Δ'.find? x) →
    checkArgs S Δ as As = checkArgs S Δ' as As
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: as, A :: As, h => by
    rw [checkArgs, checkArgs, checkArg_congr S a A fun x hx => h x (List.mem_flatMap.2 ⟨a, List.mem_cons_self, hx⟩),
      checkArgs_congr as As fun x hx => h x (by simp only [argsFV, List.flatMap_cons, List.mem_append]; exact .inr hx)]

theorem checkApp_congr {Δ Δ' : TCtx} : ∀ (T : Ty) (as : List (Arg .pure)) (D : Ty), (∀ x ∈ argsFV as, Δ.find? x = Δ'.find? x) →
    checkApp S Δ T as D = checkApp S Δ' T as D
  | _, [], _, _ => by simp only [checkApp]
  | .arr A T, a :: as, D, h => by
    rw [checkApp, checkApp, checkArg_congr S a A fun x hx => h x (List.mem_flatMap.2 ⟨a, List.mem_cons_self, hx⟩),
      checkApp_congr T as D fun x hx => h x (by simp only [argsFV, List.flatMap_cons, List.mem_append]; exact .inr hx)]
  | .top, _ :: _, _, _ => by simp only [checkApp]
  | .var _, _ :: _, _, _ => by simp only [checkApp]
  | .ind _ _, _ :: _, _, _ => by simp only [checkApp]

/-- The check of a value depends only on the bindings of its operands. -/
theorem checkLet_congr {Δ Δ' : TCtx} (v : LetValue .pure) (D : Ty) (h : ∀ x ∈ letFV v, Δ.find? x = Δ'.find? x) :
    checkLet S Δ v D = checkLet S Δ' v D := by
  cases v with
  | const c us args _ =>
    have hA : ∀ k As, checkArgs S Δ (args.toList.drop k) As = checkArgs S Δ' (args.toList.drop k) As := fun k As =>
      checkArgs_congr S _ As fun x hx => h x (by
        obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
        exact List.mem_flatMap.2 ⟨a, List.mem_of_mem_drop ha, hx⟩)
    have hP : ∀ T D, checkApp S Δ T args.toList D = checkApp S Δ' T args.toList D := fun T D => checkApp_congr S T _ D h
    simp only [checkLet, hA, hP]
  | fvar f args =>
    have hP : ∀ T D, checkApp S Δ T args.toList D = checkApp S Δ' T args.toList D := fun T D =>
      checkApp_congr S T _ D fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [checkLet, hP, h f List.mem_cons_self]
  | proj s i x _ => simp only [checkLet, h x List.mem_cons_self]
  | lit l => cases l <;> rfl
  | erased => rfl
  | _ => contradiction

/-! ## The map and the list -/

/-- The map `m` gives the bindings of `Δ`. -/
def SameB (m : PM FVarId Bnd) (Δ : TCtx) : Prop := ∀ x, m.get x = Δ.find? x

theorem find?_consB (y : FVarId) (b : Bnd) (Δ : TCtx) (x : FVarId) : TCtx.find? ((y, b) :: Δ) x = if y = x then some b else Δ.find? x := by
  unfold TCtx.find?
  rw [List.find?_cons]
  by_cases h : y = x
  · simp [h]
  · simp [h, beq_eq_false_iff_ne.2 h]

/-- The bindings that `m` gives to `xs`. -/
def fewB (m : PM FVarId Bnd) (xs : List FVarId) : TCtx := xs.filterMap fun x => (m.get x).map fun b => (x, b)

theorem find?_fewB (m : PM FVarId Bnd) (x : FVarId) {xs : List FVarId} (h : x ∈ xs) : (fewB m xs).find? x = m.get x := by
  have key : ∀ xs : List FVarId, (fewB m xs).find? x = if x ∈ xs then m.get x else none := by
    intro xs
    induction xs with
    | nil => rfl
    | cons y xs ih =>
      unfold fewB at ih ⊢
      rw [List.filterMap_cons]
      cases hy : m.get y with
      | none =>
        simp only [Option.map_none, ih, List.mem_cons]
        by_cases e : x = y
        · subst e; simp [hy]
        · simp [e]
      | some t =>
        simp only [Option.map_some]
        rw [find?_consB, ih]
        by_cases e : y = x
        · subst e; simp [hy]
        · simp [e, Ne.symm e]
  rw [key, ite_eq_left h]

variable {S}

theorem SameB.insert {m : PM FVarId Bnd} {Δ : TCtx} (h : SameB m Δ) (y : FVarId) (b : Bnd) : SameB (m.insert y b) ((y, b) :: Δ) := by
  intro x; rw [PM.get_insert, find?_consB, h]

/-- `bindTy` for the map. -/
def bindT (m : PM FVarId Bnd) (ps : List FVarId) (As : List Ty) : PM FVarId Bnd := (ps.zip (As.map Bnd.val)).foldl (fun m q => m.insert q.1 q.2) m

theorem SameB.bind {m : PM FVarId Bnd} {Δ : TCtx} (h : SameB m Δ) (ps : List FVarId) (As : List Ty) : SameB (bindT m ps As) (bindTy Δ ps As) := by
  unfold bindT bindTy
  generalize ps.zip (As.map Bnd.val) = l
  induction l generalizing m Δ with
  | nil => exact h
  | cons q l ih =>
    rw [List.foldl_cons, List.reverse_cons, List.append_assoc]
    exact ih (h.insert q.1 q.2)

theorem SameB.checkLet {m : PM FVarId Bnd} {Δ : TCtx} (h : SameB m Δ) (v : LetValue .pure) (D : Ty) :
    Typed.checkLet S (fewB m (letFV v)) v D = Typed.checkLet S Δ v D :=
  checkLet_congr S v D fun x hx => by rw [find?_fewB m x hx, h]

theorem SameB.checkArgs {m : PM FVarId Bnd} {Δ : TCtx} (h : SameB m Δ) (as : List (Arg .pure)) (As : List Ty) :
    Typed.checkArgs S (fewB m (argsFV as)) as As = Typed.checkArgs S Δ as As :=
  checkArgs_congr S as As fun x hx => by rw [find?_fewB m x hx, h]

end

/-! ## The typing -/

/-- `checkCode` with a map. -/
def checkCodeT (S : Sig) : Nat → PM FVarId Bnd → Ty → Code .pure → Bool
  | 0, _, _, _ => false
  | n + 1, m, B, .let d k =>
    let T := exprToTy S.F List.nil d.type
    checkLet S (fewB m (letFV d.value)) d.value T && checkCodeT S n (m.insert d.fvarId (.val T)) B k
  | n + 1, m, B, .fun d k _ =>
    !d.params.isEmpty &&
      checkCodeT S n (bindT m (funParams d) (pTys S d.params)) (funRet S d) d.value &&
      checkCodeT S n (m.insert d.fvarId (.val (arrows (pTys S d.params) (funRet S d)))) B k
  | n + 1, m, B, .jp d k =>
    checkCodeT S n (bindT m (funParams d) (pTys S d.params)) B d.value &&
      checkCodeT S n (m.insert d.fvarId (.jp (pTys S d.params) B)) B k
  | n + 1, m, B, .jmp j args =>
    match m.get j with
    | some (.jp As Bj) => checkArgs S (fewB m (argsFV args.toList)) args.toList As && decide (Le Bj B)
    | _ => false
  | n + 1, m, B, .return x =>
    match m.get x with
    | some (.val A) => decide (Le A B)
    | _ => false
  | n + 1, m, B, .unreach _ => true
  | n + 1, m, B, .cases c =>
    match m.get c.discr with
    | some (.val (.ind t as)) =>
      t == c.typeName &&
      if c.typeName == ``Nat then
        c.alts.attach.all fun ⟨alt, _⟩ =>
          match altKind alt with
          | some (some nm) =>
            if nm == ``Nat.zero then checkCodeT S n m B (altParts alt).2
            else if nm == ``Nat.succ then
              (altParts alt).1.size == 1 && natOk ((pTys S (altParts alt).1).getD 0 .top) &&
                checkCodeT S n (bindT m (Typed.altPs (altParts alt).1) (pTys S (altParts alt).1)) B
                  (altParts alt).2
            else false
          | some none => checkCodeT S n m B (altParts alt).2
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
                  (Typed.ctorFields S.F c').length == nf &&
                  checkLes (fieldTy S c' as) (pTys S (altParts alt).1) &&
                  ((pTys S (altParts alt).1).all (erasedOk S.F) || !propLike S.F c.typeName) &&
                  checkCodeT S n (bindT m (Typed.altPs (altParts alt).1) (pTys S (altParts alt).1)) B
                    (altParts alt).2
              | none => false
            | some none => checkCodeT S n m B (altParts alt).2
            | none => false
        | none => false
    | _ => false

/-- **The typing with a map is `checkCode`.** -/
theorem checkCodeT_eq (S : Sig) : ∀ (n : Nat) (c : Code .pure) (B : Ty) {m : PM FVarId Bnd} {Δ : TCtx}, SameB m Δ →
    checkCodeT S n m B c = checkCode S n Δ B c
  | 0, _, _, _, _, _ => by rw [checkCodeT, checkCode]
  | n + 1, c, B, m, Δ, h => by
    have k0 : ∀ B c, checkCodeT S n m B c = checkCode S n Δ B c := fun B c => checkCodeT_eq S n c B h
    have k1 : ∀ ps As B c, checkCodeT S n (bindT m ps As) B c = checkCode S n (bindTy Δ ps As) B c := fun ps As B c =>
      checkCodeT_eq S n c B (h.bind ps As)
    have k2 : ∀ x b B c, checkCodeT S n (m.insert x b) B c = checkCode S n ((x, b) :: Δ) B c := fun x b B c =>
      checkCodeT_eq S n c B (h.insert x b)
    cases c with
    | «let» d k => rw [checkCodeT, checkCode]; simp only [h.checkLet, k2]
    | «fun» d k _ => rw [checkCodeT, checkCode]; simp only [k1, k2]
    | jp d k => rw [checkCodeT, checkCode]; simp only [k1, k2]
    | jmp j args => rw [checkCodeT, checkCode, h j]; simp only [h.checkArgs]; rfl
    | «return» x => rw [checkCodeT, checkCode, h x]; rfl
    | unreach _ => rw [checkCodeT, checkCode]
    | cases c => rw [checkCodeT, checkCode, h c.discr]; simp only [k0, k1]; rfl
    | oset _ _ _ _ hp | uset _ _ _ _ hp | sset _ _ _ _ _ _ hp | setTag _ _ _ hp | inc _ _ _ _ _ hp
    | dec _ _ _ _ _ _ hp | del _ _ hp => cases hp

/-- `checkDecl` with a map. -/
def checkDeclT (S : Sig) (d : Decl .pure) : Bool :=
  match d.value with
  | .code body => checkCodeT S checkFuel (bindT .empty (declParams d) (pTys S d.params)) (declRet S d) body
  | .extern _ => true

@[csimp] theorem checkDecl_csimp : @checkDecl = @checkDeclT := by
  funext S d
  have h0 : SameB PM.empty List.nil := fun x => by rw [PM.get_empty]; rfl
  unfold checkDecl checkDeclT
  split
  · rename_i b hb
    rw [hb]
    dsimp only
    rw [checkCodeT_eq S _ b _ (h0.bind _ _)]
  · rename_i h; rw [h]

/-! ## The scopes -/

/-- The set `m` is that of the variables in `xs`. -/
def SameS (m : PM FVarId Unit) (xs : List FVarId) : Prop := ∀ x, (m.get x).isSome = xs.contains x

def addS (m : PM FVarId Unit) (ps : List FVarId) : PM FVarId Unit := ps.foldl (fun m x => m.insert x ()) m

theorem SameS.insert {m : PM FVarId Unit} {xs : List FVarId} (h : SameS m xs) (y : FVarId) : SameS (m.insert y ()) (y :: xs) := by
  intro x
  rw [PM.get_insert, List.contains_cons, ← h x]
  by_cases e : y = x
  · subst e; simp
  · simp [e, beq_eq_false_iff_ne.2 (Ne.symm e)]

/-- A set with the same members. -/
theorem SameS.of_mem {m : PM FVarId Unit} {xs ys : List FVarId} (h : SameS m xs) (e : ∀ x, x ∈ xs ↔ x ∈ ys) : SameS m ys := by
  intro x
  rw [h x, Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  exact e x

theorem SameS.add : ∀ (ps : List FVarId) {m : PM FVarId Unit} {xs : List FVarId}, SameS m xs → SameS (addS m ps) (ps ++ xs)
  | [], _, _, h => h
  | p :: ps, _, _, h => ((h.insert p).add ps).of_mem fun x => by simp only [List.mem_append, List.mem_cons]; tauto

def argScopedT (m : PM FVarId Unit) : Arg .pure → Bool
  | .fvar x => (m.get x).isSome
  | _ => true

theorem SameS.arg {m : PM FVarId Unit} {xs : List FVarId} (h : SameS m xs) : argScopedT m = argScoped xs := by
  funext a
  cases a with
  | fvar x => exact h x
  | _ => rfl

def scopedLT (m : PM FVarId Unit) : LetValue .pure → Bool
  | .proj _ _ x _ => (m.get x).isSome
  | .const _ _ args _ => args.all (argScopedT m)
  | .fvar f args => (m.get f).isSome && args.all (argScopedT m)
  | _ => true

theorem SameS.val {m : PM FVarId Unit} {xs : List FVarId} (h : SameS m xs) (v : LetValue .pure) : scopedLT m v = scopedL xs v := by
  cases v <;> simp only [scopedLT, scopedL, h.arg, h _]

/-- `scopedC` with a set. -/
def scopedCT (m : PM FVarId Unit) : Code .pure → Bool
  | .let d k => scopedLT m d.value && scopedCT (m.insert d.fvarId ()) k
  | .fun d k _ => scopedCT (addS m (funParams d)) d.value && scopedCT (m.insert d.fvarId ()) k
  | .jp d k => scopedCT (addS m (funParams d)) d.value && scopedCT (m.insert d.fvarId ()) k
  | .jmp j args => (m.get j).isSome && args.all (argScopedT m)
  | .cases c => (m.get c.discr).isSome && c.alts.attach.all fun ⟨alt, _⟩ =>
      scopedCT (addS m ((altParts alt).1.toList.map (·.fvarId))) (altParts alt).2
  | .return x => (m.get x).isSome
  | .unreach _ => true
  | _ => true
termination_by c => sizeOf c
decreasing_by all_goals inl_decreasing

/-- **The scopes with a set are `scopedC`.** -/
theorem scopedCT_eq (c : Code .pure) : ∀ {m : PM FVarId Unit} {xs : List FVarId}, SameS m xs → scopedCT m c = scopedC xs c := by
  intro m xs h
  match c with
  | .let d k => rw [scopedCT, scopedC, h.val, scopedCT_eq k (h.insert _)]
  | .fun d k _ => rw [scopedCT, scopedC, scopedCT_eq d.value (h.add _), scopedCT_eq k (h.insert _)]
  | .jp d k => rw [scopedCT, scopedC, scopedCT_eq d.value (h.add _), scopedCT_eq k (h.insert _)]
  | .jmp j args => rw [scopedCT, scopedC, h j, h.arg]
  | .cases c =>
    rw [scopedCT, scopedC, h c.discr]
    congr 2
    funext ⟨alt, ha⟩
    exact scopedCT_eq (altParts alt).2 (h.add _)
  | .return x => rw [scopedCT, scopedC, h x]
  | .unreach _ => rw [scopedCT, scopedC]
  | .oset _ _ _ _ hp | .uset _ _ _ _ hp | .sset _ _ _ _ _ _ hp | .setTag _ _ _ hp | .inc _ _ _ _ _ hp
  | .dec _ _ _ _ _ _ hp | .del _ _ hp => cases hp
termination_by sizeOf c
decreasing_by all_goals inl_decreasing

def scopedC' (xs : List FVarId) (c : Code .pure) : Bool := scopedCT (addS .empty xs) c

@[csimp] theorem scopedC_csimp : @scopedC = @scopedC' := by
  funext xs c
  have h0 : SameS PM.empty List.nil := fun x => by rw [PM.get_empty]; rfl
  have h := h0.add xs
  rw [List.append_nil] at h
  exact (scopedCT_eq c h).symm

/-! ## The callers -/

def typeCheckT := value_of% LcnfProof.Typed.typeCheck
@[csimp] theorem typeCheck_csimp : @typeCheck = @typeCheckT := rfl

def compEntryT := value_of% LcnfProof.Checked.compEntry
@[csimp] theorem compEntry_csimp : @compEntry = @compEntryT := rfl

def checkCompsT := value_of% LcnfProof.Checked.checkComps
@[csimp] theorem checkComps_csimp : @checkComps = @checkCompsT := rfl

def checkAllT := value_of% LcnfProof.Checked.checkAll
@[csimp] theorem checkAll_csimp : @checkAll = @checkAllT := rfl

def lcnfCheckT' := value_of% Middle.HeadlineL.lcnfCheckT
@[csimp] theorem lcnfCheckT_csimp : @lcnfCheckT = @lcnfCheckT' := rfl

end Middle.Inline.Hyd.Fast.LcnfT
