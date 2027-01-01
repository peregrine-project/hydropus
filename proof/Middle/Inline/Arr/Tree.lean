import Middle.Inline.Arr.Check

/-!
# λpure code as a tree without variable names

`ListOK` has to be proved for the code that the front makes of an array function. The names of variables in that code differ from program to
program, and it has join points. `treeC` computes a normal form: variables are numbers, join points are inlined. So the code can be compared with a
fixed tree by evaluation, and the theorem on lists is proved once, for the tree.

* `T`, `T.Sem`: trees and their meaning. A call is given by a relation.
* `treeC`, `treeD`: the tree of a code and of a declaration.
* **`tree_run`**: a call that returns a value returns one that the tree of its declaration allows; the calls in it have less fuel.
-/

open Lean Lean.Compiler.LCNF
open PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain

namespace Middle.Inline.Arr

deriving instance DecidableEq for CtorInfo

/-- An argument: erased, or the variable of a number. -/
inductive Ar
  | er
  | v (k : Nat)
  deriving DecidableEq, Repr

/-- The value of a `let`. -/
inductive Op
  | nat (n : Nat)
  | ctor (i : CtorInfo) (as : List Ar)
  | proj (i : Nat) (x : Ar)
  | call (g : Name) (as : List Ar)
  | pap (g : Name) (as : List Ar)
  deriving DecidableEq

/-- **Trees.** `ite x t₀ t₁` reads the tag of `x`: `t₀` for 0, `t₁` for 1. `no` has no result. -/
inductive T
  | no
  | ret (x : Ar)
  | bind (o : Op) (k : T)
  | ite (x : Ar) (t₀ t₁ : T)
  deriving DecidableEq

/-! ## The meaning -/

def Ar.val (vs : List IVal) : Ar → Option IVal
  | .er => some .erased
  | .v k => vs[k]?

/-- The field `i` of an object. -/
def fld (i : Nat) : IVal → Option IVal
  | .ctor _ os _ => os[i]?
  | _ => none

/-- The value of a `let` can be `u`. `C g us u`: the call of `g` with `us` can return `u`. -/
def Op.Sem (C : Name → List IVal → IVal → Prop) (vs : List IVal) : Op → IVal → Prop
  | .nat n, u => u = .num n
  | .ctor i as, u => ∃ us, as.mapM (Ar.val vs) = some us ∧ u = .ctor i us []
  | .proj i x, u => ∃ v, x.val vs = some v ∧ fld i v = some u
  | .call g as, u => ∃ us, as.mapM (Ar.val vs) = some us ∧ C g us u
  | .pap g as, u => ∃ us, as.mapM (Ar.val vs) = some us ∧ u = .pap g us

/-- **The tree can return `w`** when its variables have the values `vs`. -/
def T.Sem (C : Name → List IVal → IVal → Prop) : T → List IVal → IVal → Prop
  | .no, _, _ => False
  | .ret x, vs, w => x.val vs = some w
  | .bind o k, vs, w => ∃ u, o.Sem C vs u ∧ k.Sem C (vs ++ [u]) w
  | .ite x t₀ t₁, vs, w => ∃ u, x.val vs = some u ∧ ((tagOf u = some 0 ∧ t₀.Sem C vs w) ∨ (tagOf u = some 1 ∧ t₁.Sem C vs w))

/-! ## The tree of a code -/

/-- What a variable stands for: an argument, or a join point with its variables. -/
inductive Bd
  | a (x : Ar)
  | j (env : List (FVarId × Bd)) (ps : List FVarId) (b : Code .impure)

abbrev BEnv := List (FVarId × Bd)

def BEnv.find (e : BEnv) (x : FVarId) : Option Bd := (List.find? (·.1 == x) e).map (·.2)

def treeA (e : BEnv) : Arg .impure → Option Ar
  | .fvar x => match e.find x with
    | some (.a y) => some y
    | _ => none
  | _ => some .er

def treeV (e : BEnv) (x : FVarId) : Option Ar := treeA e (.fvar x)

def treeL (e : BEnv) : LetValue .impure → Option Op
  | .lit (.nat n) => some (.nat n)
  | .ctor i as _ => (as.toList.mapM (treeA e)).map (.ctor i)
  | .oproj i x _ => (treeV e x).map (.proj i)
  | .fap g as _ => (as.toList.mapM (treeA e)).map (.call g)
  | .pap g as _ => (as.toList.mapM (treeA e)).map (.pap g)
  | _ => none

/-- The variables that hold a known closure: the number of the variable, the function and its arguments. -/
abbrev Clos := List (Nat × Name × List Ar)

def Clos.get (κ : Clos) (k : Nat) : Option (Name × List Ar) := (κ.find? (·.1 == k)).map (·.2)

/-- The closures after a `let` of the variable `l`. -/
def Clos.add (κ : Clos) (l : Nat) : Op → Clos
  | .pap g as => (l, g, as) :: κ
  | _ => κ

/-- The value of a `let`. A known closure that gets exactly the arguments it waits for is a call. -/
def treeO' (P : IProg) (κ : Clos) (e : BEnv) : LetValue .impure → Option Op
  | .fvar f as => match treeV e f with
    | some (.v k) => (κ.get k).bind fun q => (as.toList.mapM (treeA e)).bind fun bs =>
        if P.arity? q.1 = some (q.2.length + bs.length) ∧ bs ≠ [] then some (.call q.1 (q.2 ++ bs)) else none
    | _ => none
  | l => treeL e l

/-- **The tree of a code.** `l` is the number of variables so far. A `cases` with one branch, the match on `Array.mk`, is only the branch: the tree allows
more. -/
def treeC (P : IProg) : Nat → Nat → Clos → BEnv → Code .impure → Option T
  | n + 1, l, κ, e, .let d k => do
    let o ← treeO' P κ e d.value
    let t ← treeC P n (l + 1) (κ.add l o) ((d.fvarId, .a (.v l)) :: e) k
    some (.bind o t)
  | n + 1, l, κ, e, .jp d k => treeC P n l κ ((d.fvarId, .j e (jpParams d) d.value) :: e) k
  | n + 1, l, κ, e, .jmp j as => match e.find j with
    | some (.j e' ps b) => do
      let us ← as.toList.mapM (treeA e)
      treeC P n l κ ((ps.zip (us.map Bd.a)).reverse ++ e') b
    | _ => none
  | n + 1, l, κ, e, .cases cs => match cs.alts.toList with
    | [.ctorAlt i₀ c₀ _, .ctorAlt i₁ c₁ _] =>
      if i₀.cidx = 0 ∧ i₁.cidx = 1 then do
        let x ← treeV e cs.discr
        let t₀ ← treeC P n l κ e c₀
        let t₁ ← treeC P n l κ e c₁
        some (.ite x t₀ t₁)
      else none
    | [.ctorAlt _ c _] => treeC P n l κ e c
    | _ => none
  | _ + 1, _, _, e, .return x => (treeV e x).map .ret
  | _ + 1, _, _, _, .unreach _ => some .no
  | _, _, _, _, _ => none

/-- The tree of the declaration `g`, with its number of parameters. -/
def treeD (P : IProg) (fuel : Nat) (g : Name) : Option (Nat × T) :=
  match P.decl? g with
  | some d => match d.value with
    | .code c => let ps := declParams d
        (treeC P fuel ps.length [] (ps.zip ((List.range ps.length).map fun i => Bd.a (.v i))).reverse c).map (ps.length, ·)
    | .extern _ => none
  | none => none

/-! ## The tree says what a run returns -/

/-- The variables of the normal form stand for the values of the environment. -/
inductive BOK (vs : List IVal) : BEnv → IEnv → Prop
  | nil : BOK vs [] []
  | a (x : FVarId) (y : Ar) (u : IVal) {e : BEnv} {ρ : IEnv} : y.val vs = some u → BOK vs e ρ → BOK vs ((x, .a y) :: e) ((x, u) :: ρ)
  | j (x : FVarId) (ps : List FVarId) (b : Code .impure) {e' e : BEnv} {ρ' ρ : IEnv} : BOK vs e' ρ' → BOK vs e ρ →
      BOK vs ((x, .j e' ps b) :: e) ((x, .jp ρ' ps b) :: ρ)

theorem Ar.val_app {vs : List IVal} {y : Ar} {u : IVal} (h : y.val vs = some u) (us : List IVal) : y.val (vs ++ us) = some u := by
  cases y with
  | er => exact h
  | v k =>
    simp only [Ar.val] at h ⊢
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h

theorem BOK.app {vs : List IVal} {e : BEnv} {ρ : IEnv} (h : BOK vs e ρ) (us : List IVal) : BOK (vs ++ us) e ρ := by
  induction h with
  | nil => exact .nil
  | a x y u h1 _ ih => exact .a x y u (Ar.val_app h1 us) ih
  | j x ps b _ _ ih1 ih2 => exact .j x ps b ih1 ih2

theorem BOK.find_a {vs : List IVal} {e : BEnv} {ρ : IEnv} (h : BOK vs e ρ) {x : FVarId} {y : Ar} (hx : e.find x = some (.a y)) :
    ∃ u, ρ.find? x = some u ∧ y.val vs = some u := by
  induction h with
  | nil => cases hx
  | a z y' u h1 _ ih =>
    unfold BEnv.find at hx
    rw [IEnv.find?_cons]
    rw [List.find?_cons] at hx
    cases hz : (z == x) with
    | true => simp only [hz, Option.map_some, Option.some.injEq, Bd.a.injEq] at hx; subst hx; exact ⟨u, by simp, h1⟩
    | false => simp only [hz] at hx; simpa using ih hx
  | j z ps b _ _ _ ih =>
    unfold BEnv.find at hx
    rw [IEnv.find?_cons]
    rw [List.find?_cons] at hx
    cases hz : (z == x) with
    | true => simp [hz] at hx
    | false => simp only [hz] at hx; simpa using ih hx

theorem BOK.find_j {vs : List IVal} {e : BEnv} {ρ : IEnv} (h : BOK vs e ρ) {x : FVarId} {e' : BEnv} {ps : List FVarId} {b : Code .impure}
    (hx : e.find x = some (.j e' ps b)) : ∃ ρ', ρ.find? x = some (.jp ρ' ps b) ∧ BOK vs e' ρ' := by
  induction h with
  | nil => cases hx
  | a z y' u h1 _ ih =>
    unfold BEnv.find at hx
    rw [IEnv.find?_cons]
    rw [List.find?_cons] at hx
    cases hz : (z == x) with
    | true => simp [hz] at hx
    | false => simp only [hz] at hx; simpa using ih hx
  | @j z ps' b' e₀ _ ρ₀ _ h1 _ _ ih =>
    unfold BEnv.find at hx
    rw [IEnv.find?_cons]
    rw [List.find?_cons] at hx
    cases hz : (z == x) with
    | true =>
      simp only [hz, Option.map_some, Option.some.injEq, Bd.j.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      exact ⟨ρ₀, by simp, h1⟩
    | false => simp only [hz] at hx; simpa using ih hx

theorem BOK.arg {vs : List IVal} {e : BEnv} {ρ : IEnv} (h : BOK vs e ρ) {a : Arg .impure} {y : Ar} (hy : treeA e a = some y) {u : IVal}
    (hu : argVal ρ a = .ok u) : y.val vs = some u := by
  cases a with
  | fvar x =>
    simp only [treeA] at hy
    split at hy
    · rename_i z hz
      cases hy
      obtain ⟨u', h1, h2⟩ := h.find_a hz
      simp only [argVal] at hu
      cases h1.symm.trans (ofOption_ok hu); exact h2
    · cases hy
  | erased => simp only [treeA] at hy; cases hy; simp only [argVal] at hu; cases hu; rfl
  | type => simp only [treeA] at hy; cases hy; simp only [argVal] at hu; cases hu; rfl

theorem BOK.args {vs : List IVal} {e : BEnv} {ρ : IEnv} (h : BOK vs e ρ) : ∀ {as : List (Arg .impure)} {ys : List Ar} {us : List IVal},
    as.mapM (treeA e) = some ys → as.mapM (argVal ρ) = .ok us → ys.mapM (Ar.val vs) = some us ∧ ys.length = us.length
  | [], ys, us, hy, hu => by
    simp only [List.mapM_nil] at hy hu; cases hy; cases hu; exact ⟨rfl, rfl⟩
  | _ :: as, ys, us, hy, hu => by
    rw [List.mapM_cons] at hy hu
    obtain ⟨y, hy1, hy⟩ := Option.bind_eq_some_iff.1 hy
    obtain ⟨ys', hy2, hy⟩ := Option.bind_eq_some_iff.1 hy
    obtain ⟨u, hu1, hu⟩ := bind_ok_inv hu
    obtain ⟨us', hu2, hu⟩ := bind_ok_inv hu
    cases hy; cases hu
    obtain ⟨h1, h2⟩ := BOK.args h hy2 hu2
    exact ⟨by rw [List.mapM_cons, h.arg hy1 hu1, h1]; rfl, by simp [h2]⟩

/-- Parameters bound to arguments. -/
theorem BOK.bind {vs : List IVal} {e : BEnv} {ρ : IEnv} (h : BOK vs e ρ) : ∀ {ps : List FVarId} {ys : List Ar} {us : List IVal},
    ys.mapM (Ar.val vs) = some us → BOK vs ((ps.zip (ys.map Bd.a)).reverse ++ e) (bindParams ρ ps us) := by
  intro ps
  induction ps generalizing e ρ with
  | nil => intro ys us _; simpa [bindParams] using h
  | cons p ps ih =>
    intro ys us hy
    cases ys with
    | nil => simp only [List.mapM_nil] at hy; cases hy; simpa [bindParams] using h
    | cons y ys =>
      rw [List.mapM_cons] at hy
      obtain ⟨u, h1, hy⟩ := Option.bind_eq_some_iff.1 hy
      obtain ⟨us', h2, hy⟩ := Option.bind_eq_some_iff.1 hy
      cases hy
      have := ih (.a p y u h1 h) h2
      simpa [bindParams] using this

/-- The value of a `let`. -/
theorem tree_let {P : IProg} {n : Nat} {vs : List IVal} {e : BEnv} {ρ : IEnv} (h : BOK vs e ρ) {l : LetValue .impure} {o : Op}
    (ho : treeL e l = some o) {u : IVal} (hu : evalLet P n ρ l = .ok u) :
    o.Sem (fun g us w => ∃ m, m < n ∧ callDecl P m g us = .ok w) vs u := by
  cases n with
  | zero => simp [evalLet] at hu
  | succ n =>
  cases l with
  | lit l =>
    cases l with
    | nat k => cases ho; rw [Impure.evalLet_lit] at hu; cases hu; rfl
    | _ => cases ho
  | ctor i as =>
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 ho
    rw [Impure.evalLet_ctor] at hu
    obtain ⟨us, hus, hu⟩ := bind_ok_inv hu
    split at hu
    · cases hu; exact ⟨us, (h.args hy hus).1, rfl⟩
    · cases hu
  | oproj i x =>
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ho
    rw [Impure.evalLet_oproj] at hu
    split at hu
    · rename_i ci os sc hx
      exact ⟨.ctor ci os sc, h.arg hy (by simp only [argVal, hx]; rfl), ofOption_ok hu⟩
    · cases hu
  | fap g as =>
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 ho
    rw [Impure.evalLet_fap] at hu
    obtain ⟨us, hus, hu⟩ := bind_ok_inv hu
    exact ⟨us, (h.args hy hus).1, n, Nat.lt_succ_self n, hu⟩
  | pap g as =>
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 ho
    rw [Impure.evalLet_pap] at hu
    obtain ⟨us, hus, hu⟩ := bind_ok_inv hu
    split at hu
    · split at hu
      · cases hu; exact ⟨us, (h.args hy hus).1, rfl⟩
      · cases hu
    · cases hu
  | _ => cases ho

theorem vals_app {vs : List IVal} : ∀ {ys : List Ar} {us : List IVal}, ys.mapM (Ar.val vs) = some us → ∀ ws, ys.mapM (Ar.val (vs ++ ws)) = some us
  | [], us, h, ws => by simp only [List.mapM_nil] at h ⊢; exact h
  | y :: ys, us, h, ws => by
    rw [List.mapM_cons] at h
    obtain ⟨u, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨us', h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [List.mapM_cons, Ar.val_app h1, vals_app h2]; rfl

theorem vals_length {vs : List IVal} : ∀ {ys : List Ar} {us : List IVal}, ys.mapM (Ar.val vs) = some us → ys.length = us.length
  | [], us, h => by simp only [List.mapM_nil] at h; cases h; rfl
  | y :: ys, us, h => by
    rw [List.mapM_cons] at h
    obtain ⟨u, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨us', h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    simp [vals_length h2]

theorem vals_append {vs : List IVal} {zs : List Ar} {ws : List IVal} (hz : zs.mapM (Ar.val vs) = some ws) : ∀ {ys : List Ar} {us : List IVal},
    ys.mapM (Ar.val vs) = some us → (ys ++ zs).mapM (Ar.val vs) = some (us ++ ws)
  | [], us, h => by simp only [List.mapM_nil] at h; cases h; exact hz
  | y :: ys, us, h => by
    rw [List.mapM_cons] at h
    obtain ⟨u, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨us', h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [List.cons_append, List.mapM_cons, h1, vals_append hz h2]; rfl

/-- The known closures are the values of their variables. -/
def Clos.OK (vs : List IVal) (κ : Clos) : Prop :=
  ∀ k g as, (k, g, as) ∈ κ → ∃ us, as.mapM (Ar.val vs) = some us ∧ vs[k]? = some (.pap g us)

theorem Clos.OK.app {vs : List IVal} {κ : Clos} (h : κ.OK vs) (ws : List IVal) : κ.OK (vs ++ ws) := by
  intro k g as hm
  obtain ⟨us, h1, h2⟩ := h k g as hm
  exact ⟨us, vals_app h1 ws, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1]; exact h2⟩

theorem Clos.OK.add {C : Name → List IVal → IVal → Prop} {vs : List IVal} {κ : Clos} (h : κ.OK vs) {o : Op} {u : IVal} (hu : o.Sem C vs u) :
    (κ.add vs.length o).OK (vs ++ [u]) := by
  cases o with
  | pap g as =>
    obtain ⟨us, h1, rfl⟩ := hu
    intro k g' as' hm
    rcases List.mem_cons.1 hm with hm | hm
    · cases hm; exact ⟨us, vals_app h1 _, by simp⟩
    · exact h.app _ k g' as' hm
  | _ => exact h.app _

/-- The value of a `let`, with the known closures. -/
theorem tree_let' {P : IProg} {n : Nat} {vs : List IVal} {e : BEnv} {ρ : IEnv} {κ : Clos} (h : BOK vs e ρ) (hκ : κ.OK vs) {l : LetValue .impure}
    {o : Op} (ho : treeO' P κ e l = some o) {u : IVal} (hu : evalLet P n ρ l = .ok u) :
    o.Sem (fun g us w => ∃ m, m < n ∧ callDecl P m g us = .ok w) vs u := by
  unfold treeO' at ho
  split at ho
  · rename_i f as
    split at ho
    · rename_i k hf
      obtain ⟨⟨g, ys⟩, h1, ho⟩ := Option.bind_eq_some_iff.1 ho
      obtain ⟨bs, h2, ho⟩ := Option.bind_eq_some_iff.1 ho
      split at ho
      · rename_i har
        cases ho
        obtain ⟨har, hne⟩ := har
        simp only at har
        unfold Clos.get at h1
        obtain ⟨⟨k', q⟩, h3, h4⟩ := Option.map_eq_some_iff.1 h1
        have hk : k' = k := by simpa using List.find?_some h3
        subst hk
        simp only at h4; subst h4
        obtain ⟨us, h5, h6⟩ := hκ _ _ _ (List.mem_of_find?_eq_some h3)
        cases n with
        | zero => simp [evalLet] at hu
        | succ n =>
        rw [Impure.evalLet_fvar] at hu
        obtain ⟨ws, h7, hu⟩ := bind_ok_inv hu
        split at hu
        · rename_i v hv
          have h8 := h.arg (a := .fvar f) hf (u := v) (by simp only [argVal, hv]; rfl)
          simp only [Ar.val] at h8
          cases h6.symm.trans h8
          obtain ⟨h9, h10⟩ := h.args h2 h7
          have h11 : ys.length = us.length := vals_length h5
          cases ws with
          | nil => exact absurd (List.length_eq_zero_iff.1 h10) hne
          | cons w ws =>
            cases n with
            | zero => simp [applyVal] at hu
            | succ n =>
            rw [applyVal_cons, har] at hu
            have hl : (us ++ w :: ws).length = ys.length + bs.length := by rw [List.length_append, h11, h10]
            simp only at hu
            rw [ite_eq_right (by omega), ← hl, List.take_length, List.drop_length] at hu
            obtain ⟨r, h12, h13⟩ := bind_ok_inv hu
            cases n with
            | zero => simp [callDecl] at h12
            | succ n =>
            rw [applyVal_nil] at h13
            cases h13
            exact ⟨us ++ w :: ws, vals_append h9 h5, n + 1, by omega, h12⟩
        · cases hu
      · cases ho
    · cases ho
  · exact tree_let h ho hu

/-- More calls allow more. -/
theorem Op.Sem.mono {C C' : Name → List IVal → IVal → Prop} (hC : ∀ g us w, C g us w → C' g us w) {vs : List IVal} {o : Op} {u : IVal}
    (h : o.Sem C vs u) : o.Sem C' vs u := by
  cases o with
  | call g as => obtain ⟨us, h1, h2⟩ := h; exact ⟨us, h1, hC _ _ _ h2⟩
  | _ => exact h

theorem T.Sem.mono {C C' : Name → List IVal → IVal → Prop} (hC : ∀ g us w, C g us w → C' g us w) : ∀ {t : T} {vs : List IVal} {w : IVal},
    t.Sem C vs w → t.Sem C' vs w
  | .no, _, _, h => h
  | .ret _, _, _, h => h
  | .bind _ _, _, _, ⟨u, h1, h2⟩ => ⟨u, h1.mono hC, T.Sem.mono hC h2⟩
  | .ite _ _ _, _, _, ⟨u, h1, h2⟩ => ⟨u, h1, h2.imp (fun h => ⟨h.1, T.Sem.mono hC h.2⟩) fun h => ⟨h.1, T.Sem.mono hC h.2⟩⟩

/-- **A run of the code returns what its tree allows.** -/
theorem tree_code {P : IProg} : ∀ {n fuel : Nat} {vs : List IVal} {κ : Clos} {e : BEnv} {ρ : IEnv} {c : Code .impure} {t : T} {w : IVal},
    BOK vs e ρ → κ.OK vs → treeC P fuel vs.length κ e c = some t → evalCode P n ρ c = .ok w →
      t.Sem (fun g us w => ∃ m, m < n ∧ callDecl P m g us = .ok w) vs w := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h; simp [evalCode] at h
  | succ n ih =>
  intro fuel vs κ e ρ c t w h hκ ht hev
  have up : ∀ {t : T} {vs : List IVal} {w : IVal}, t.Sem (fun g us w => ∃ m, m < n ∧ callDecl P m g us = .ok w) vs w →
      t.Sem (fun g us w => ∃ m, m < n + 1 ∧ callDecl P m g us = .ok w) vs w :=
    fun h => h.mono fun _ _ _ ⟨m, h1, h2⟩ => ⟨m, Nat.lt_succ_of_lt h1, h2⟩
  cases fuel with
  | zero => simp [treeC] at ht
  | succ fuel =>
  cases c with
  | «let» d k =>
    simp only [treeC] at ht
    obtain ⟨o, ho, ht⟩ := Option.bind_eq_some_iff.1 ht
    obtain ⟨t', ht', ht⟩ := Option.bind_eq_some_iff.1 ht
    cases ht
    rw [evalCode_let] at hev
    obtain ⟨u, hu, hev⟩ := bind_ok_inv hev
    have h1 := tree_let' h hκ ho hu
    have h2 : BOK (vs ++ [u]) ((d.fvarId, .a (.v vs.length)) :: e) ((d.fvarId, u) :: ρ) := .a _ _ _ (by simp [Ar.val]) (h.app [u])
    have h3 := ih h2 (hκ.add h1) (by simpa using ht') hev
    exact ⟨u, h1.mono fun _ _ _ ⟨m, h1, h2⟩ => ⟨m, Nat.lt_succ_of_lt h1, h2⟩, up h3⟩
  | jp d k =>
    simp only [treeC] at ht
    rw [evalCode_jp] at hev
    exact up (ih (.j d.fvarId (jpParams d) d.value h h) hκ ht hev)
  | jmp j as =>
    simp only [treeC] at ht
    split at ht
    · rename_i e' ps b hj
      obtain ⟨ys, hy, ht⟩ := Option.bind_eq_some_iff.1 ht
      obtain ⟨ρ', h1, h2⟩ := h.find_j hj
      rw [evalCode_jmp] at hev
      obtain ⟨us, hus, hev⟩ := bind_ok_inv hev
      rw [h1] at hev
      simp only at hev
      split at hev
      · exact up (ih (h2.bind (h.args hy hus).1) hκ ht hev)
      · cases hev
    · cases ht
  | cases cs =>
    simp only [treeC] at ht
    split at ht
    · rename_i i₀ c₀ _ i₁ c₁ _ hal
      split at ht
      · rename_i hi
        obtain ⟨x, hx, ht⟩ := Option.bind_eq_some_iff.1 ht
        obtain ⟨t₀, h₀, ht⟩ := Option.bind_eq_some_iff.1 ht
        obtain ⟨t₁, h₁, ht⟩ := Option.bind_eq_some_iff.1 ht
        cases ht
        rw [evalCode_cases, hal] at hev
        split at hev
        · rename_i tg htg
          obtain ⟨u, hu, hu'⟩ := Option.bind_eq_some_iff.1 htg
          refine ⟨u, h.arg hx (by simp only [argVal, hu]; rfl), ?_⟩
          simp only [altForTag, List.findSome?_cons, List.findSome?_nil, hi.1, hi.2] at hev
          match tg, hev with
          | 0, hev => exact .inl ⟨hu', up (ih h hκ h₀ (by simpa using hev))⟩
          | 1, hev => exact .inr ⟨hu', up (ih h hκ h₁ (by simpa using hev))⟩
          | tg + 2, hev => simp at hev
        · cases hev
      · cases ht
    · rename_i i c _ hal
      rw [evalCode_cases, hal] at hev
      split at hev
      · rename_i tg _
        by_cases hi : i.cidx = tg
        · simp only [altForTag, List.findSome?_cons, List.findSome?_nil, hi] at hev
          exact up (ih h hκ ht (by simpa using hev))
        · simp [altForTag, hi] at hev
      · cases hev
    · cases ht
  | «return» x =>
    simp only [treeC] at ht
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ht
    rw [evalCode_return] at hev
    exact h.arg hy (by simpa only [argVal] using hev)
  | unreach _ => simp [evalCode] at hev
  | _ => simp [treeC] at ht

/-- The numbers of the parameters. -/
theorem range_val (vs : List IVal) : ((List.range vs.length).map Ar.v).mapM (Ar.val vs) = some vs := by
  have h : ∀ (us vs : List IVal), ((List.range' us.length vs.length).map Ar.v).mapM (Ar.val (us ++ vs)) = some vs := by
    intro us vs
    induction vs generalizing us with
    | nil => rfl
    | cons v vs ih =>
      have := ih (us ++ [v])
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, List.append_assoc, List.cons_append, List.nil_append] at this
      rw [List.length_cons, List.range'_succ, List.map_cons, List.mapM_cons, this]
      simp [Ar.val]
  simpa [List.range_eq_range'] using h [] vs

/-- **A call returns what the tree of the declaration allows**, and it has the right number of arguments. -/
theorem tree_run {P : IProg} {fuel : Nat} {g : Name} {ar : Nat} {t : T} (h : treeD P fuel g = some (ar, t)) {n : Nat} {vs : List IVal}
    {w : IVal} (hev : callDecl P n g vs = .ok w) :
    vs.length = ar ∧ t.Sem (fun g us w => ∃ m, m < n ∧ callDecl P m g us = .ok w) vs w := by
  unfold treeD at h
  split at h
  · rename_i d hd
    split at h
    · rename_i c hc
      obtain ⟨t', ht, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      have hl := call_len hd hev
      refine ⟨hl, ?_⟩
      cases n with
      | zero => simp [callDecl] at hev
      | succ n =>
      rw [callDecl_succ, hd] at hev
      simp only [hc] at hev
      split at hev
      · have h1 : BOK vs ((((declParams d).zip ((List.range (declParams d).length).map fun i => Bd.a (.v i))).reverse ++ [])) (bindParams [] (declParams d) vs) := by
          have := (BOK.nil (vs := vs)).bind (ps := declParams d) (range_val vs)
          rw [hl] at this
          simpa [Function.comp_def] using this
        rw [List.append_nil] at h1
        rw [← hl] at ht h1
        exact (tree_code h1 (fun _ _ _ hm => by cases hm) ht hev).mono fun _ _ _ ⟨m, h1, h2⟩ => ⟨m, Nat.lt_succ_of_lt h1, h2⟩
      · cases hev
    · cases h
  · cases h

end Middle.Inline.Arr
