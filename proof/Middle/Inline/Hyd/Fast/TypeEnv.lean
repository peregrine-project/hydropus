import Middle.Inline.Hyd.Fast.Scope
import Middle.Inline.Hyd.Fast.Tab
import PureVeir.Proof.Gate.EmitProg
import PureVeir.Proof.Gate.ArrCode
import PureVeir.Proof.Gate.TextOk

/-!
# The typing of the class with a map

`tyB` of pure-veir (the part of `classS` that types the code) keeps the types of the variables in a list and looks up each operand in it: quadratic in the
length of a body. `tyBT` keeps them in a map; the type of a value is computed in the list of the types of its operands (`few`).
`tyBT_eq`: it is `tyB`. `tyD_csimp`, `classX_csimp`, `classS_csimp`, `classR_csimp`: the callers.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Gate
open PureVeir.Compiler.RC (letVars argsVars argVars)

namespace Middle.Inline.Hyd.Fast

/-! ## The type of a value from the types of its operands -/

theorem find_cons (y : FVarId) (t : RTy) (Γ : TEnv) (x : FVarId) : TEnv.find ((y, t) :: Γ) x = if y = x then some t else Γ.find x := by
  unfold TEnv.find
  rw [List.find?_cons]
  by_cases h : y = x
  · simp [h]
  · simp [h, beq_eq_false_iff_ne.2 h]

theorem argTy_congr {Γ Γ' : TEnv} : ∀ {a : Arg .impure}, (∀ x ∈ argVars a, Γ.find x = Γ'.find x) → argTy Γ a = argTy Γ' a := by
  intro a h
  cases a with
  | fvar x => exact h x (by simp [argVars])
  | _ => rfl

theorem args_congr {Γ Γ' : TEnv} {as : Array (Arg .impure)} (h : ∀ x ∈ argsVars as, Γ.find x = Γ'.find x) :
    ∀ a ∈ as.toList, argTy Γ a = argTy Γ' a :=
  fun a ha => argTy_congr fun x hx => h x (List.mem_flatMap.2 ⟨a, ha, hx⟩)

theorem allObj_congr {Γ Γ' : TEnv} {as : Array (Arg .impure)} (h : ∀ x ∈ argsVars as, Γ.find x = Γ'.find x) : allObj Γ as = allObj Γ' as := by
  unfold allObj
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact forall₂_congr fun a ha => by rw [args_congr h a ha]

/-- The type of a value depends only on the types of its operands. -/
theorem valTy_congr (P : IProg) (Bs : List Name) {Γ Γ' : TEnv} (v : LetValue .impure) (h : ∀ x ∈ letVars v, Γ.find x = Γ'.find x) :
    valTy P Bs Γ v = valTy P Bs Γ' v := by
  cases v with
  | fap f as _ =>
    have h : ∀ x ∈ argsVars as, Γ.find x = Γ'.find x := fun x hx => h x (by rw [letVars]; exact hx)
    unfold valTy
    rw [allObj_congr h, List.map_congr_left (args_congr h)]
  | pap f as _ =>
    have h : ∀ x ∈ argsVars as, Γ.find x = Γ'.find x := fun x hx => h x (by rw [letVars]; exact hx)
    unfold valTy
    rw [allObj_congr h]
  | ctor i as _ =>
    have h : ∀ x ∈ argsVars as, Γ.find x = Γ'.find x := fun x hx => h x (by rw [letVars]; exact hx)
    unfold valTy
    rw [allObj_congr h]
  | fvar f as =>
    have h1 := h f (by rw [letVars]; exact List.mem_cons_self)
    have h : ∀ x ∈ argsVars as, Γ.find x = Γ'.find x := fun x hx => h x (by rw [letVars]; exact List.mem_cons_of_mem _ hx)
    unfold valTy
    rw [allObj_congr h, h1]
  | oproj i x _ =>
    have h1 := h x (by rw [letVars]; exact List.mem_cons_self)
    unfold valTy
    rw [h1]
  | _ => rfl

/-- The types that `m` gives to `xs`. -/
def few (m : PM FVarId RTy) (xs : List FVarId) : TEnv := xs.filterMap fun x => (m.get x).map fun t => (x, t)

theorem find_few (m : PM FVarId RTy) (x : FVarId) : ∀ {xs : List FVarId}, x ∈ xs → (few m xs).find x = m.get x := by
  have key : ∀ xs : List FVarId, (few m xs).find x = if x ∈ xs then m.get x else none := by
    intro xs
    induction xs with
    | nil => rfl
    | cons y xs ih =>
      unfold few at ih ⊢
      rw [List.filterMap_cons]
      cases hy : m.get y with
      | none =>
        simp only [Option.map_none, ih, List.mem_cons]
        by_cases e : x = y
        · subst e; simp [hy]
        · simp [e]
      | some t =>
        simp only [Option.map_some]
        rw [find_cons, ih]
        by_cases e : y = x
        · subst e; simp [hy]
        · simp [e, Ne.symm e]
  intro xs h
  rw [key, ite_eq_left h]

/-! ## The map and the list -/

/-- The map `m` gives the types of `Γ`. -/
def SameE (m : PM FVarId RTy) (Γ : TEnv) : Prop := ∀ x, m.get x = Γ.find x

theorem SameE.insert {m : PM FVarId RTy} {Γ : TEnv} (h : SameE m Γ) (y : FVarId) (t : RTy) : SameE (m.insert y t) ((y, t) :: Γ) := by
  intro x; rw [PM.get_insert, find_cons, h]

theorem SameE.erase {m : PM FVarId RTy} {Γ : TEnv} (h : SameE m Γ) (j : FVarId) : SameE (m.erase j) (Γ.filter fun q => q.1 != j) := by
  intro x
  rw [PM.get_erase, h]
  clear h
  induction Γ with
  | nil => simp [TEnv.find]
  | cons q Γ ih =>
    obtain ⟨y, t⟩ := q
    rw [List.filter_cons]
    by_cases hy : y = j
    · subst hy
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
      rw [← ih, find_cons]
      split <;> rfl
    · have e : (y != j) = true := by simpa using hy
      simp only [e, ite_true]
      rw [find_cons, find_cons, ← ih]
      by_cases hx : y = x
      · subst hx; simp [Ne.symm hy]
      · simp [hx]

/-- The parameters, all objects. -/
def parT (m : PM FVarId RTy) (xs : List FVarId) : PM FVarId RTy := xs.foldl (fun m x => m.insert x .obj) m

theorem SameE.params : ∀ (xs : List FVarId) {m : PM FVarId RTy} {Γ : TEnv}, SameE m Γ → SameE (parT m xs) (tParams Γ xs)
  | [], _, _, h => h
  | x :: xs, m, Γ, h => by
    have := (h.insert x .obj).params xs
    unfold tParams at this ⊢
    rw [List.map_cons, List.reverse_cons, List.append_assoc]
    exact this

theorem SameE.valTy {m : PM FVarId RTy} {Γ : TEnv} (h : SameE m Γ) (P : IProg) (Bs : List Name) (v : LetValue .impure) :
    Gate.valTy P Bs (few m (letVars v)) v = Gate.valTy P Bs Γ v :=
  valTy_congr P Bs v fun x hx => by rw [find_few m x hx, h]

theorem SameE.allObj {m : PM FVarId RTy} {Γ : TEnv} (h : SameE m Γ) (as : Array (Arg .impure)) :
    Gate.allObj (few m (argsVars as)) as = Gate.allObj Γ as :=
  allObj_congr fun x hx => by rw [find_few m x hx, h]

/-! ## The typing -/

mutual
/-- `tyB` with a map. -/
def tyBT (P : IProg) (Bs : List Name) (m : PM FVarId RTy) : Code .impure → Bool
  | .return x => decide (m.get x = some .obj)
  | .let d k => match Gate.valTy P Bs (few m (letVars d.value)) d.value, rtyOf d.type with
    | some t, .ok t' => decide (t = t') && tyBT P Bs (m.insert d.fvarId t) k
    | _, _ => false
  | .cases (.mk _ _ x alts) => (match m.get x with
      | some .obj => tagsB (2 ^ 64) alts.toList
      | some (.u w) => tagsB (2 ^ w) alts.toList
      | none => false) && tyAsT P Bs m alts
  | .jp (.mk j _ ps _ v) k => (ps.toList.all fun p => Live.Reu.isObjTy p.type) && tyBT P Bs (parT m (ps.toList.map (·.fvarId))) v &&
      tyBT P Bs (m.erase j) k
  | .jmp _ as => Gate.allObj (few m (argsVars as)) as
  | .unreach _ => true
  | _ => false

def tyAsT (P : IProg) (Bs : List Name) (m : PM FVarId RTy) : Array (Alt .impure) → Bool
  | ⟨l⟩ => tyAlT P Bs m l

def tyAlT (P : IProg) (Bs : List Name) (m : PM FVarId RTy) : List (Alt .impure) → Bool
  | [] => true
  | a :: l => tyAT P Bs m a && tyAlT P Bs m l

def tyAT (P : IProg) (Bs : List Name) (m : PM FVarId RTy) : Alt .impure → Bool
  | .ctorAlt _ c _ => tyBT P Bs m c
  | .default c => tyBT P Bs m c
  | .alt .. => false
end

mutual
/-- **The typing with a map is `tyB`.** -/
theorem tyBT_eq (P : IProg) (Bs : List Name) : ∀ (c : Code .impure) {m : PM FVarId RTy} {Γ : TEnv}, SameE m Γ → tyBT P Bs m c = tyB P Bs Γ c
  | .return x, m, Γ, h => by rw [tyBT, tyB, h]
  | .let d k, m, Γ, h => by
    rw [tyBT, tyB, h.valTy]
    cases Gate.valTy P Bs Γ d.value with
    | none => rfl
    | some t =>
      cases rtyOf d.type <;> first | (dsimp only; rw [tyBT_eq P Bs k (h.insert _ _)]) | rfl
  | .cases (.mk _ _ x alts), m, Γ, h => by rw [tyBT, tyB, h, tyAsT_eq P Bs alts h]; rfl
  | .jp (.mk j _ ps _ v) k, m, Γ, h => by rw [tyBT, tyB, tyBT_eq P Bs v (h.params _), tyBT_eq P Bs k (h.erase j)]
  | .jmp _ as, m, Γ, h => by rw [tyBT, tyB, h.allObj]
  | .unreach _, _, _, _ => by rw [tyBT, tyB]
  | .oset .., _, _, _ => by simp only [tyBT, tyB]
  | .uset .., _, _, _ => by simp only [tyBT, tyB]
  | .sset .., _, _, _ => by simp only [tyBT, tyB]
  | .inc .., _, _, _ => by simp only [tyBT, tyB]
  | .dec .., _, _, _ => by simp only [tyBT, tyB]
  | .setTag .., _, _, _ => by simp only [tyBT, tyB]
  | .del .., _, _, _ => by simp only [tyBT, tyB]

theorem tyAsT_eq (P : IProg) (Bs : List Name) : ∀ (l : Array (Alt .impure)) {m : PM FVarId RTy} {Γ : TEnv}, SameE m Γ → tyAsT P Bs m l = tyAs P Bs Γ l
  | ⟨l⟩, _, _, h => by rw [tyAsT, tyAs, tyAlT_eq P Bs l h]

theorem tyAlT_eq (P : IProg) (Bs : List Name) : ∀ (l : List (Alt .impure)) {m : PM FVarId RTy} {Γ : TEnv}, SameE m Γ → tyAlT P Bs m l = tyAl P Bs Γ l
  | [], _, _, _ => by rw [tyAlT, tyAl]
  | a :: l, _, _, h => by rw [tyAlT, tyAl, tyAT_eq P Bs a h, tyAlT_eq P Bs l h]

theorem tyAT_eq (P : IProg) (Bs : List Name) : ∀ (a : Alt .impure) {m : PM FVarId RTy} {Γ : TEnv}, SameE m Γ → tyAT P Bs m a = tyA P Bs Γ a
  | .ctorAlt _ c _, _, _, h => by rw [tyAT, tyA, tyBT_eq P Bs c h]
  | .default c, _, _, h => by rw [tyAT, tyA, tyBT_eq P Bs c h]
  | .alt .., _, _, _ => by rw [tyAT.eq_def, tyA.eq_def]
end

/-! ## The callers -/

/-- `tyD` with a map. -/
def tyDT (P : IProg) (Bs : List Name) (d : Decl .impure) : Bool := match d.value with
  | .code b => (d.params.toList.all fun p => Live.Reu.isObjTy p.type) && Live.Reu.isObjTy d.type && tyBT P Bs (parT .empty (declParams d)) b && distC b
  | .extern _ => false

@[csimp] theorem tyD_csimp : @tyD = @tyDT := by
  funext P Bs d
  have h0 : SameE .empty List.nil := fun x => by rw [PM.get_empty]; rfl
  unfold tyD tyDT
  split
  · rename_i b hb
    rw [hb]
    dsimp only
    rw [tyBT_eq P Bs b (h0.params _)]
  · rename_i h; rw [h]

def classXT := unfolded% classX []
@[csimp] theorem classX_csimp : @classX = @classXT := rfl

def classST := unfolded% classS []
@[csimp] theorem classS_csimp : @classS = @classST := rfl

def classRT := unfolded% classR []
@[csimp] theorem classR_csimp : @classR = @classRT := rfl

end Middle.Inline.Hyd.Fast
