import LeanToLambdaBox.Erasure.Pure
import Std.Data.DHashMap

/-!
# Substitution in shared terms

`Pure.inferType` types a `let` by the substitution of its value. The substituted term shares the value in memory, but `instantiate1'` and
`liftLooseBVars'` walk through it as a tree: in a row of `let`s each of which mentions the one before three times, the tree has `3 ^ n` nodes.

`mapM` visits each shared subterm once for each number of binders above it, with a table of the results. It returns a subterm that does not change
as it is, so the result shares what the argument shares. The table holds each result with a proof (`Val`), so nothing has to be proved about the
table.

* `instantiate1_csimp`, `lift_csimp`: the two functions.
-/

open Lean

namespace Middle.Inline.Hyd.Fast.Inst

/-! ## Equality of terms, with a short cut for equal pointers -/

deriving instance DecidableEq for Substring.Raw
deriving instance DecidableEq for SourceInfo
deriving instance DecidableEq for Syntax.Preresolved

mutual
/-- The equality of syntax. -/
def decS : (a b : Syntax) → Decidable (a = b)
  | .missing, .missing => isTrue rfl
  | .node i k ⟨as⟩, .node j l ⟨bs⟩ =>
    if h : i = j ∧ k = l then match decSs as bs with
      | isTrue h' => isTrue (by rw [h.1, h.2, h'])
      | isFalse h' => isFalse (by intro e; cases e; exact h' rfl)
    else isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)
  | .atom i s, .atom j t => if h : i = j ∧ s = t then isTrue (by rw [h.1, h.2]) else isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)
  | .ident i r v p, .ident j s w q =>
    if h : i = j ∧ r = s ∧ v = w ∧ p = q then isTrue (by rw [h.1, h.2.1, h.2.2.1, h.2.2.2])
    else isFalse (by intro e; cases e; exact h ⟨rfl, rfl, rfl, rfl⟩)
  | .missing, .node .. => isFalse nofun
  | .missing, .atom .. => isFalse nofun
  | .missing, .ident .. => isFalse nofun
  | .node .., .missing => isFalse nofun
  | .node .., .atom .. => isFalse nofun
  | .node .., .ident .. => isFalse nofun
  | .atom .., .missing => isFalse nofun
  | .atom .., .node .. => isFalse nofun
  | .atom .., .ident .. => isFalse nofun
  | .ident .., .missing => isFalse nofun
  | .ident .., .node .. => isFalse nofun
  | .ident .., .atom .. => isFalse nofun
/-- The equality of lists of syntax. -/
def decSs : (as bs : List Syntax) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | a :: as, b :: bs => match decS a b, decSs as bs with
    | isTrue h, isTrue h' => isTrue (by rw [h, h'])
    | isFalse h, _ => isFalse (by intro e; cases e; exact h rfl)
    | _, isFalse h => isFalse (by intro e; cases e; exact h rfl)
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun
end

instance : DecidableEq Syntax := decS
deriving instance DecidableEq for DataValue
deriving instance DecidableEq for KVMap
deriving instance DecidableEq for LevelMVarId
deriving instance DecidableEq for Level
deriving instance DecidableEq for MVarId
deriving instance DecidableEq for FVarId
deriving instance DecidableEq for Literal
deriving instance DecidableEq for BinderInfo

/-- `k ()`, but true at once if the pointers are equal, and false at once if the hashes differ. -/
@[inline] def ptrDec (a b : Lean.Expr) (k : Unit → Decidable (a = b)) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    if h : a.hash = b.hash then k () else isFalse (by rintro rfl; exact h rfl)

/-- The decision of `p` by its instance. -/
@[inline] def dec (p : Prop) [d : Decidable p] : Decidable p := d

/-- The decision for an injective constructor, from that of a part. -/
@[inline] def decOf {p q : Prop} (d : Decidable p) (h : p ↔ q) : Decidable q :=
  match d with
  | isTrue hp => isTrue (h.1 hp)
  | isFalse hp => isFalse fun hq => hp (h.2 hq)

/-- `p ∧ q`, where `q` is asked only if `p` holds. -/
@[inline] def decAnd {p q : Prop} (d : Decidable p) (d' : Unit → Decidable q) : Decidable (p ∧ q) :=
  match d with
  | isTrue hp => match d' () with
    | isTrue hq => isTrue ⟨hp, hq⟩
    | isFalse hq => isFalse fun h => hq h.2
  | isFalse hp => isFalse fun h => hp h.1

/-- The equality of terms. -/
def decE (a : Lean.Expr) : (b : Lean.Expr) → Decidable (a = b) := fun b => ptrDec a b fun _ =>
  if hc : a.ctorIdx = b.ctorIdx then
    match a, b, hc with
    | .bvar i, .bvar j, _ => decOf (dec ((i = j))) (by simp)
    | .fvar i, .fvar j, _ => decOf (dec ((i = j))) (by simp)
    | .mvar i, .mvar j, _ => decOf (dec ((i = j))) (by simp)
    | .sort i, .sort j, _ => decOf (dec ((i = j))) (by simp)
    | .const c us, .const d vs, _ => decOf (dec ((c = d ∧ us = vs))) (by simp)
    | .app f x, .app g y, _ => decOf (decAnd (decE f g) fun _ => decE x y) (by simp)
    | .lam n t b i, .lam n' t' b' i', _ =>
      decOf (decAnd (dec ((n = n' ∧ i = i'))) fun _ => decAnd (decE t t') fun _ => decE b b') (by grind)
    | .forallE n t b i, .forallE n' t' b' i', _ =>
      decOf (decAnd (dec ((n = n' ∧ i = i'))) fun _ => decAnd (decE t t') fun _ => decE b b') (by grind)
    | .letE n t v b i, .letE n' t' v' b' i', _ =>
      decOf (decAnd (dec ((n = n' ∧ i = i'))) fun _ => decAnd (decE t t') fun _ =>
        decAnd (decE v v') fun _ => decE b b') (by grind)
    | .lit i, .lit j, _ => decOf (dec ((i = j))) (by simp)
    | .mdata m e, .mdata m' e', _ => decOf (decAnd (decE e e') fun _ => dec ((m = m'))) (by grind)
    | .proj s i e, .proj s' i' e', _ => decOf (decAnd (decE e e') fun _ => dec ((s = s' ∧ i = i'))) (by grind)
  else isFalse (by rintro rfl; exact hc rfl)

/-! ## The two functions in one -/

/-- `e` with `g i s` for the variable `i` under `s` binders. -/
def mapB (g : Nat → Nat → Lean.Expr) (e : Lean.Expr) (s : Nat) : Lean.Expr :=
  match e with
  | .bvar i => g i s
  | .mdata m e => .mdata m (mapB g e s)
  | .proj n i e => .proj n i (mapB g e s)
  | .app f a => .app (mapB g f s) (mapB g a s)
  | .lam n t b bi => .lam n (mapB g t s) (mapB g b (s + 1)) bi
  | .forallE n t b bi => .forallE n (mapB g t s) (mapB g b (s + 1)) bi
  | .letE n t v b bi => .letE n (mapB g t s) (mapB g v s) (mapB g b (s + 1)) bi
  | .const c us => .const c us
  | .sort u => .sort u
  | .fvar x => .fvar x
  | .mvar x => .mvar x
  | .lit l => .lit l

/-- The variables of `liftLooseBVars'`. -/
def gLift (d i s : Nat) : Lean.Expr := .bvar (if i < s then i else i + d)

theorem lift_eq (d : Nat) : ∀ (e : Lean.Expr) (s : Nat), e.liftLooseBVars' s d = mapB (gLift d) e s := by
  intro e
  induction e <;> intro s <;> simp_all [Expr.liftLooseBVars', mapB, gLift]

/-- The variables of `instantiate1'`. -/
def gInst (subst : Lean.Expr) (i d : Nat) : Lean.Expr :=
  if i < d then .bvar i else if i = d then subst.liftLooseBVars' 0 d else .bvar (i - 1)

theorem inst_eq (subst : Lean.Expr) : ∀ (e : Lean.Expr) (d : Nat), e.instantiate1' subst d = mapB (gInst subst) e d := by
  intro e
  induction e <;> intro s <;> simp_all [Expr.instantiate1', mapB, gInst]

/-! ## With a table -/

/-- A subterm under a number of binders. -/
structure Key where
  e : Lean.Expr
  s : Nat

instance : DecidableEq Key := fun ⟨a, s⟩ ⟨b, t⟩ => decOf (decAnd (dec ((s = t))) fun _ => decE a b) (by grind)
instance : Hashable Key := ⟨fun k => mixHash k.e.hash (hash k.s)⟩

/-- The result for a key, and whether it is the term itself. -/
abbrev Val (g : Nat → Nat → Lean.Expr) (k : Key) := {r : Lean.Expr × Bool // r.1 = mapB g k.e k.s ∧ (r.2 = true → r.1 = k.e)}

/-- The result for a key. -/
abbrev Res (g : Nat → Nat → Lean.Expr) (k : Key) := {r : Lean.Expr // r = mapB g k.e k.s}

/-- The nodes of the results. Each is there once, so two of them are equal only if their parts have the same addresses. -/
abbrev Can := Std.DHashMap Key fun n => {r : Lean.Expr // r = n.e}

/-- The results so far. -/
structure Tb (g : Nat → Nat → Lean.Expr) where
  /-- The result of a subterm, at the address of the subterm and the number of binders above it. -/
  adr : Std.HashMap (USize × Nat) ((k : Key) × Res g k) := {}
  can : Can := {}
  /-- The results of the variables. -/
  var : Std.DHashMap (Nat × Nat) fun p => {r : Lean.Expr // r = g p.1 p.2} := {}

variable {g : Nat → Nat → Lean.Expr}

/-- The result of a term that does not change. -/
@[inline] def keep (e : Lean.Expr) (s : Nat) (h : mapB g e s = e) : Val g ⟨e, s⟩ := ⟨(e, true), h.symm, fun _ => rfl⟩

/-- `r`, or `e` if the parts have not changed. -/
@[inline] def node (e : Lean.Expr) (s : Nat) (same : Bool) (r : Unit → Lean.Expr) (h : r () = mapB g e s) (h' : same = true → r () = e) : Val g ⟨e, s⟩ :=
  if hs : same = true then ⟨(e, true), (h' hs).symm.trans h, fun _ => rfl⟩ else ⟨(r (), false), h, fun h => nomatch h⟩

/-- A variable. -/
@[inline] def varV (i s : Nat) : Val g ⟨.bvar i, s⟩ :=
  let r := g i s
  match h : r with
  | .bvar j => if hj : j = i then ⟨(.bvar i, true), by subst hj; exact h.symm, fun _ => rfl⟩ else ⟨(r, false), rfl, fun h => nomatch h⟩
  | _ => ⟨(r, false), rfl, fun h => nomatch h⟩

/-- What a visit gives. The tables depend on addresses, so the pair is in `Squash`: no definition can depend on them. -/
abbrev Out (g : Nat → Nat → Lean.Expr) (k : Key) := Squash (Res g k × Tb g)

/-- The next step of a visit. -/
@[inline] def Out.then {k k' : Key} (x : Out g k) (f : Res g k → Tb g → Out g k') : Out g k' :=
  Squash.lift x (fun p => f p.1 p.2)

/-- The node `r` of the result, from the table if it is there. -/
@[inline] def fin {k : Key} (r : Lean.Expr) (h : r = mapB g k.e k.s) (t : Tb g) : Out g k :=
  match t.can.get? ⟨r, 0⟩ with
  | some r' => Squash.mk (⟨r'.1, r'.2.trans h⟩, t)
  | none => Squash.mk (⟨r, h⟩, { t with can := t.can.insert ⟨r, 0⟩ ⟨r, rfl⟩ })

/-- The result of the subterm at the address `u`. -/
@[inline] def look (t : Tb g) (u : USize) (e : Lean.Expr) (s : Nat) : Option (Res g ⟨e, s⟩) :=
  match t.adr[(u, s)]? with
  | some ⟨k, r⟩ => match decE k.e e, Nat.decEq k.s s with
    | isTrue h, isTrue h' => some ⟨r.1, by rw [r.2, h, h']⟩
    | isFalse _, _ => none
    | _, isFalse _ => none
  | none => none

/-- The result of a variable, with its nodes in the table. -/
abbrev Leaf (g : Nat → Nat → Lean.Expr) := (i s : Nat) → Can → Squash ({r : Lean.Expr // r = g i s} × Can)

/-- `mapB` with tables. -/
def mapM (G : Leaf g) (e : Lean.Expr) (s : Nat) (t : Tb g) : Out g ⟨e, s⟩ :=
  withPtrAddr e (fun u => match look t u e s with
    | some r => Squash.mk (r, t)
    | none =>
      let x : Out g ⟨e, s⟩ := match e with
        | .bvar i => match t.var.get? (i, s) with
          | some r => Squash.mk (⟨r.1, r.2⟩, t)
          | none =>
            let ⟨adr, can, var⟩ := t
            Squash.lift (G i s can) fun q => Squash.mk (⟨q.1.1, q.1.2⟩, ⟨adr, q.2, var.insert (i, s) q.1⟩)
        | .mdata m e => (mapM G e s t).then fun r t => fin (.mdata m r.1) (by rw [r.2]; rfl) t
        | .proj n i e => (mapM G e s t).then fun r t => fin (.proj n i r.1) (by rw [r.2]; rfl) t
        | .app f a => (mapM G f s t).then fun r t => (mapM G a s t).then fun q t => fin (.app r.1 q.1) (by rw [r.2, q.2]; rfl) t
        | .lam n ty b bi => (mapM G ty s t).then fun r t => (mapM G b (s + 1) t).then fun q t =>
          fin (.lam n r.1 q.1 bi) (by rw [r.2, q.2]; rfl) t
        | .forallE n ty b bi => (mapM G ty s t).then fun r t => (mapM G b (s + 1) t).then fun q t =>
          fin (.forallE n r.1 q.1 bi) (by rw [r.2, q.2]; rfl) t
        | .letE n ty v b bi => (mapM G ty s t).then fun r t => (mapM G v s t).then fun p t => (mapM G b (s + 1) t).then fun q t =>
          fin (.letE n r.1 p.1 q.1 bi) (by rw [r.2, p.2, q.2]; rfl) t
        | .const c us => fin (.const c us) rfl t
        | .sort u => fin (.sort u) rfl t
        | .fvar x => fin (.fvar x) rfl t
        | .mvar x => fin (.mvar x) rfl t
        | .lit l => fin (.lit l) rfl t
      x.then fun r t => Squash.mk (r, { t with adr := t.adr.insert (u, s) ⟨⟨e, s⟩, r⟩ }))
    fun _ _ => Subsingleton.elim _ _

/-- `mapB` without a table, for small terms. -/
def mapS (e : Lean.Expr) (s : Nat) : Val g ⟨e, s⟩ :=
  match e with
  | .bvar i => varV i s
  | .mdata m e =>
    let ⟨r, h, h'⟩ := mapS e s
    node _ _ r.2 (fun _ => .mdata m r.1) (by simp_all [mapB]) (by simp_all)
  | .proj n i e =>
    let ⟨r, h, h'⟩ := mapS e s
    node _ _ r.2 (fun _ => .proj n i r.1) (by simp_all [mapB]) (by simp_all)
  | .app f a =>
    let ⟨r, h, h'⟩ := mapS f s
    let ⟨q, k, k'⟩ := mapS a s
    node _ _ (r.2 && q.2) (fun _ => .app r.1 q.1) (by simp_all [mapB]) (by simp_all)
  | .lam n t b bi =>
    let ⟨r, h, h'⟩ := mapS t s
    let ⟨q, k, k'⟩ := mapS b (s + 1)
    node _ _ (r.2 && q.2) (fun _ => .lam n r.1 q.1 bi) (by simp_all [mapB]) (by simp_all)
  | .forallE n t b bi =>
    let ⟨r, h, h'⟩ := mapS t s
    let ⟨q, k, k'⟩ := mapS b (s + 1)
    node _ _ (r.2 && q.2) (fun _ => .forallE n r.1 q.1 bi) (by simp_all [mapB]) (by simp_all)
  | .letE n t v b bi =>
    let ⟨r, h, h'⟩ := mapS t s
    let ⟨p, l, l'⟩ := mapS v s
    let ⟨q, k, k'⟩ := mapS b (s + 1)
    node _ _ (r.2 && (p.2 && q.2)) (fun _ => .letE n r.1 p.1 q.1 bi) (by simp_all [mapB]) (by simp_all)
  | .const c us => keep _ _ rfl
  | .sort u => keep _ _ rfl
  | .fvar x => keep _ _ rfl
  | .mvar x => keep _ _ rfl
  | .lit l => keep _ _ rfl

/-- What is left of `n` steps after a walk through the tree of the term: 0 if it is larger. -/
def left (e : Lean.Expr) (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => match e with
    | .mdata _ e => left e n
    | .proj _ _ e => left e n
    | .app f a => left a (left f n)
    | .lam _ t b _ => left b (left t n)
    | .forallE _ t b _ => left b (left t n)
    | .letE _ t v b _ => left b (left v (left t n))
    | _ => n

/-- The size from which a term gets a table. -/
def bound : Nat := 200

instance {k : Key} : Subsingleton (Res g k) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩

/-- The result of a visit. It is the same for all tables. -/
def Out.res {k : Key} (x : Out g k) : Res g k := Squash.lift x (·.1)

/-- `mapB` with tables if the tree is large. -/
def mapF (g : Nat → Nat → Lean.Expr) (G : Leaf g) (e : Lean.Expr) (s : Nat) : Lean.Expr :=
  if left e bound = 0 then (mapM G e s {}).res.1 else (mapS (g := g) e s).1.1

theorem mapF_eq (g : Nat → Nat → Lean.Expr) (G : Leaf g) (e : Lean.Expr) (s : Nat) : mapF g G e s = mapB g e s := by
  unfold mapF; split
  · exact (mapM G e s {}).res.2
  · exact (mapS (g := g) e s).2.1

/-- The variables of `liftLooseBVars'`. -/
def lLift (d : Nat) : Leaf (gLift d) := fun i s c => Squash.mk (⟨gLift d i s, rfl⟩, c)

theorem mapB_lift0 : ∀ (e : Lean.Expr) (s : Nat), mapB (gLift 0) e s = e := by
  intro e
  induction e <;> intro s <;> simp_all [mapB, gLift]

/-- `liftLooseBVars'` that visits each shared subterm once. -/
def liftF (e : Lean.Expr) (s d : Nat) : Lean.Expr := if d = 0 then e else mapF (gLift d) (lLift d) e s
@[csimp] theorem lift_csimp : @Expr.liftLooseBVars' = @liftF := by
  funext e s d
  unfold liftF
  split
  · rename_i h; rw [lift_eq, h, mapB_lift0]
  · rw [mapF_eq, lift_eq]

/-- `gInst` with the fast lifting. -/
def gInstF : Lean.Expr → Nat → Nat → Lean.Expr := fun subst i d =>
  if i < d then .bvar i else if i = d then subst.liftLooseBVars' 0 d else .bvar (i - 1)

/-- The variables of `instantiate1'`: the nodes of the substituted term get into the table too. -/
def lInst (subst : Lean.Expr) : Leaf (gInstF subst) := fun i d c =>
  if h : i < d then Squash.mk (⟨.bvar i, by rw [gInstF, ite_eq_left h]⟩, c)
  else if h' : i = d then Squash.lift (mapM (lLift d) subst 0 { can := c }) fun q =>
    Squash.mk (⟨q.1.1, by rw [gInstF, ite_eq_right h, ite_eq_left h', lift_eq]; exact q.1.2⟩, q.2.can)
  else Squash.mk (⟨.bvar (i - 1), by rw [gInstF, ite_eq_right h, ite_eq_right h']⟩, c)

/-- `instantiate1'` that visits each shared subterm once. -/
def instF (e subst : Lean.Expr) (d : Nat := 0) : Lean.Expr := mapF (gInstF subst) (lInst subst) e d
@[csimp] theorem inst_csimp : @Expr.instantiate1' = @instF := by funext e subst d; rw [instF, mapF_eq, inst_eq]; rfl

/-! ## The values of a row of `let`s, substituted together

Each value is substituted in the ones after it. With the substitution of one value at a time, all that was substituted before is visited again. A
value with a proof that it is closed is not visited: only the text of the `let`s is. -/

/-- `e` has no loose variable from `k` on. -/
def clB : Lean.Expr → Nat → Bool
  | .bvar i, k => decide (i < k)
  | .mdata _ e, k => clB e k
  | .proj _ _ e, k => clB e k
  | .app f a, k => clB f k && clB a k
  | .lam _ t b _, k => clB t k && clB b (k + 1)
  | .forallE _ t b _, k => clB t k && clB b (k + 1)
  | .letE _ t v b _, k => clB t k && (clB v k && clB b (k + 1))
  | .const .., _ => true
  | .sort _, _ => true
  | .fvar _, _ => true
  | .mvar _, _ => true
  | .lit _, _ => true

theorem clB_mono : ∀ {e : Lean.Expr} {k k' : Nat}, clB e k = true → k ≤ k' → clB e k' = true := by
  intro e
  induction e with
  | bvar i => intro k k' h hk; simp only [clB, decide_eq_true_eq] at h ⊢; omega
  | lam _ _ _ _ i₁ i₂ | forallE _ _ _ _ i₁ i₂ =>
    intro k k' h hk
    simp only [clB, Bool.and_eq_true] at h ⊢
    exact ⟨i₁ h.1 hk, i₂ h.2 (Nat.succ_le_succ hk)⟩
  | letE _ _ _ _ _ i₁ i₂ i₃ =>
    intro k k' h hk
    simp only [clB, Bool.and_eq_true] at h ⊢
    exact ⟨i₁ h.1 hk, i₂ h.2.1 hk, i₃ h.2.2 (Nat.succ_le_succ hk)⟩
  | _ => intro k k' h hk; simp only [clB, Bool.and_eq_true] at h ⊢ <;> grind

/-- A term without loose variables does not change. -/
theorem mapB_cl {g : Nat → Nat → Lean.Expr} (hg : ∀ i s, i < s → g i s = .bvar i) : ∀ {e : Lean.Expr} {s : Nat}, clB e s = true → mapB g e s = e := by
  intro e
  induction e <;> intro s h <;> simp only [clB, Bool.and_eq_true, decide_eq_true_eq] at h <;> simp only [mapB] <;> grind

theorem gInst_lt {w : Lean.Expr} (i s : Nat) (h : i < s) : gInst w i s = .bvar i := by unfold gInst; rw [ite_eq_left h]
theorem gLift_lt {d : Nat} (i s : Nat) (h : i < s) : gLift d i s = .bvar i := by unfold gLift; rw [ite_eq_left h]

/-- A closed term. -/
abbrev Closed := {w : Lean.Expr // clB w 0 = true}

/-- The variables of the substitution of `σ`. -/
def gMany (σ : List Closed) (i s : Nat) : Lean.Expr :=
  if i < s then .bvar i else match σ[i - s]? with
    | some w => w.1
    | none => .bvar (i - σ.length)

/-- One more value. -/
theorem many_cons (σ : List Closed) (w : Closed) : ∀ (b : Lean.Expr) (s : Nat), (mapB (gMany σ) b (s + 1)).instantiate1' w.1 s = mapB (gMany (w :: σ)) b s := by
  intro b
  induction b with
  | bvar i =>
    intro s
    simp only [mapB]
    rcases Nat.lt_trichotomy i s with h | h | h
    · simp [gMany, h, Nat.lt_succ_of_lt h, Expr.instantiate1']
    · subst h
      simp only [gMany, Nat.lt_irrefl, Nat.lt_succ_self, ite_true, ite_false, Nat.sub_self, List.getElem?_cons_zero, Expr.instantiate1', lift_eq]
      exact mapB_cl gLift_lt w.2
    · have h1 : ¬ i < s + 1 := by omega
      have h2 : ¬ i < s := by omega
      have h3 : i - s = i - (s + 1) + 1 := by omega
      simp only [gMany, h1, h2, ite_false, h3, List.getElem?_cons_succ]
      cases hu : σ[i - (s + 1)]? with
      | some u => dsimp only; rw [inst_eq]; exact mapB_cl gInst_lt (clB_mono u.2 (Nat.zero_le s))
      | none =>
        have := List.getElem?_eq_none_iff.1 hu
        have h4 : ¬ i - σ.length < s := by omega
        have h5 : ¬ i - σ.length = s := by omega
        simp only [Expr.instantiate1', h4, h5, ite_false, List.length_cons]
        congr 1
  | _ => intro s; simp_all [mapB, Expr.instantiate1']

theorem many_nil : ∀ (e : Lean.Expr) (s : Nat), mapB (gMany List.nil) e s = e := by
  intro e
  induction e <;> intro s <;> simp_all [mapB, gMany]

/-- The substitution of `σ`, and whether the result is closed. -/
def manyS (σ : List Closed) (e : Lean.Expr) (s : Nat) : {r : Lean.Expr × Bool // r.1 = mapB (gMany σ) e s ∧ (r.2 = true → clB r.1 s = true)} :=
  match e with
  | .bvar i =>
    if h : i < s then ⟨(.bvar i, true), by simp [mapB, gMany, h], fun _ => by simp [clB, h]⟩
    else match h' : σ[i - s]? with
      | some w => ⟨(w.1, true), by simp [mapB, gMany, h, h'], fun _ => clB_mono w.2 (Nat.zero_le s)⟩
      | none => ⟨(.bvar (i - σ.length), false), by simp [mapB, gMany, h, h'], fun h => nomatch h⟩
  | .mdata m e =>
    let ⟨r, h, h'⟩ := manyS σ e s
    ⟨(.mdata m r.1, r.2), by simp_all [mapB], fun k => by simp_all [clB]⟩
  | .proj n i e =>
    let ⟨r, h, h'⟩ := manyS σ e s
    ⟨(.proj n i r.1, r.2), by simp_all [mapB], fun k => by simp_all [clB]⟩
  | .app f a =>
    let ⟨r, h, h'⟩ := manyS σ f s
    let ⟨q, l, l'⟩ := manyS σ a s
    ⟨(.app r.1 q.1, r.2 && q.2), by simp_all [mapB], fun k => by simp_all [clB]⟩
  | .lam n t b bi =>
    let ⟨r, h, h'⟩ := manyS σ t s
    let ⟨q, l, l'⟩ := manyS σ b (s + 1)
    ⟨(.lam n r.1 q.1 bi, r.2 && q.2), by simp_all [mapB], fun k => by simp_all [clB]⟩
  | .forallE n t b bi =>
    let ⟨r, h, h'⟩ := manyS σ t s
    let ⟨q, l, l'⟩ := manyS σ b (s + 1)
    ⟨(.forallE n r.1 q.1 bi, r.2 && q.2), by simp_all [mapB], fun k => by simp_all [clB]⟩
  | .letE n t v b bi =>
    let ⟨r, h, h'⟩ := manyS σ t s
    let ⟨p, j, j'⟩ := manyS σ v s
    let ⟨q, l, l'⟩ := manyS σ b (s + 1)
    ⟨(.letE n r.1 p.1 q.1 bi, r.2 && (p.2 && q.2)), by simp_all [mapB], fun k => by simp_all [clB]⟩
  | .const c us => ⟨(.const c us, true), rfl, fun _ => rfl⟩
  | .sort u => ⟨(.sort u, true), rfl, fun _ => rfl⟩
  | .fvar x => ⟨(.fvar x, true), rfl, fun _ => rfl⟩
  | .mvar x => ⟨(.mvar x, true), rfl, fun _ => rfl⟩
  | .lit l => ⟨(.lit l, true), rfl, fun _ => rfl⟩

/-- The variables of the substitution of `σ`: the nodes of a value get into the table. -/
def lMany (σ : List Closed) : Leaf (gMany σ) := fun i s c =>
  match gMany σ i s with
  | .bvar j => Squash.mk (⟨.bvar j, rfl⟩, c)
  | r => Squash.lift (mapM (lLift 0) r 0 { can := c }) fun q => Squash.mk (⟨q.1.1, q.1.2.trans (mapB_lift0 _ _)⟩, q.2.can)

/-- The size up to which a term is visited as a tree if the values are not visited. -/
def boundV : Nat := 20000

/-- `e` with the values `σ`. -/
def manyF (σ : List Closed) (e : Lean.Expr) (s : Nat) : Lean.Expr :=
  if σ.isEmpty then e else if left e boundV = 0 then mapF (gMany σ) (lMany σ) e s else (manyS σ e s).1.1

theorem manyF_eq (σ : List Closed) (e : Lean.Expr) (s : Nat) : manyF σ e s = mapB (gMany σ) e s := by
  unfold manyF
  split
  · rename_i h; rw [List.isEmpty_iff.1 h, many_nil]
  · split
    · exact mapF_eq _ _ _ _
    · exact (manyS σ e s).2.1

/-- The value of a `let` after the values `σ`, if it is closed. -/
def closedV (σ : List Closed) (v : Lean.Expr) : Option {w : Closed // w.1 = mapB (gMany σ) v 0} :=
  if left v boundV = 0 then none else
    match manyS σ v 0 with
    | ⟨(w, true), h, h'⟩ => some ⟨⟨w, h' rfl⟩, h⟩
    | ⟨(_, false), _, _⟩ => none

/-! ## Values that are not closed

Under a `λ` the values of a row of `let`s have the variable of the `λ`. Such a value is lifted where it occurs under a binder; where it does not, the
value itself is the result and is not visited. -/

/-- The variables of the substitution of `σ`, whose terms may have loose variables. -/
def gOpen (σ : List Lean.Expr) (i s : Nat) : Lean.Expr :=
  if i < s then .bvar i else match σ[i - s]? with
    | some w => w.liftLooseBVars' 0 s
    | none => .bvar (i - σ.length)

/-- For closed terms it is `gMany`. -/
theorem gOpen_closed (σ : List Closed) : gOpen (σ.map (·.1)) = gMany σ := by
  funext i s
  unfold gOpen gMany
  rw [List.getElem?_map, List.length_map]
  split
  · rfl
  · cases σ[i - s]? with
    | none => rfl
    | some w => exact (lift_eq s w.1 0).trans (mapB_cl gLift_lt w.2)

/-- A substitution takes back one step of a lifting. -/
theorem lift_inst (w : Lean.Expr) (s : Nat) : ∀ (e : Lean.Expr) (k : Nat), (e.liftLooseBVars' k (s + 1)).instantiate1' w (k + s) = e.liftLooseBVars' k s := by
  intro e
  induction e with
  | bvar i =>
    intro k
    simp only [Expr.liftLooseBVars']
    by_cases h : i < k
    · simp only [h, ite_true, Expr.instantiate1', Nat.lt_add_right s h]
    · have h1 : ¬ i + (s + 1) < k + s := by omega
      have h2 : ¬ i + (s + 1) = k + s := by omega
      simp only [h, ite_false, Expr.instantiate1', h1, h2]
      rfl
  | lam _ _ _ _ i₁ i₂ | forallE _ _ _ _ i₁ i₂ =>
    intro k
    have := i₂ (k + 1)
    rw [Nat.add_right_comm] at this
    simp only [Expr.liftLooseBVars', Expr.instantiate1', i₁, this]
  | letE _ _ _ _ _ i₁ i₂ i₃ =>
    intro k
    have := i₃ (k + 1)
    rw [Nat.add_right_comm] at this
    simp only [Expr.liftLooseBVars', Expr.instantiate1', i₁, i₂, this]
  | _ => intro k; simp_all [Expr.liftLooseBVars', Expr.instantiate1']

/-- One more value. -/
theorem open_cons (σ : List Lean.Expr) (w : Lean.Expr) : ∀ (b : Lean.Expr) (s : Nat),
    (mapB (gOpen σ) b (s + 1)).instantiate1' w s = mapB (gOpen (w :: σ)) b s := by
  intro b
  induction b with
  | bvar i =>
    intro s
    simp only [mapB]
    rcases Nat.lt_trichotomy i s with h | h | h
    · simp [gOpen, h, Nat.lt_succ_of_lt h, Expr.instantiate1']
    · subst h
      simp only [gOpen, Nat.lt_irrefl, Nat.lt_succ_self, ite_true, ite_false, Nat.sub_self, List.getElem?_cons_zero, Expr.instantiate1']
    · have h1 : ¬ i < s + 1 := by omega
      have h2 : ¬ i < s := by omega
      have h3 : i - s = i - (s + 1) + 1 := by omega
      simp only [gOpen, h1, h2, ite_false, h3, List.getElem?_cons_succ]
      cases hu : σ[i - (s + 1)]? with
      | some u => have := lift_inst w s u 0; rw [Nat.zero_add] at this; exact this
      | none =>
        have := List.getElem?_eq_none_iff.1 hu
        have h4 : ¬ i - σ.length < s := by omega
        have h5 : ¬ i - σ.length = s := by omega
        simp only [Expr.instantiate1', h4, h5, ite_false, List.length_cons]
        congr 1
  | _ => intro s; simp_all [mapB, Expr.instantiate1']

/-- The substitution of `σ` where no value of `σ` is under a binder. -/
def openS (σ : List Lean.Expr) (e : Lean.Expr) (s : Nat) : Option {r : Lean.Expr // r = mapB (gOpen σ) e s} :=
  match e with
  | .bvar i =>
    if h : i < s then some ⟨.bvar i, by simp [mapB, gOpen, h]⟩
    else match h' : σ[i - s]? with
      | some w => if h0 : s = 0 then some ⟨w, by subst h0; simp only [mapB, gOpen, h, h', ite_false]; rw [lift_eq, mapB_lift0]⟩ else none
      | none => some ⟨.bvar (i - σ.length), by simp [mapB, gOpen, h, h']⟩
  | .mdata m e => do
    let r ← openS σ e s
    return ⟨.mdata m r.1, by rw [r.2]; rfl⟩
  | .proj n i e => do
    let r ← openS σ e s
    return ⟨.proj n i r.1, by rw [r.2]; rfl⟩
  | .app f a => do
    let r ← openS σ f s
    let q ← openS σ a s
    return ⟨.app r.1 q.1, by rw [r.2, q.2]; rfl⟩
  | .lam n t b bi => do
    let r ← openS σ t s
    let q ← openS σ b (s + 1)
    return ⟨.lam n r.1 q.1 bi, by rw [r.2, q.2]; rfl⟩
  | .forallE n t b bi => do
    let r ← openS σ t s
    let q ← openS σ b (s + 1)
    return ⟨.forallE n r.1 q.1 bi, by rw [r.2, q.2]; rfl⟩
  | .letE n t v b bi => do
    let r ← openS σ t s
    let p ← openS σ v s
    let q ← openS σ b (s + 1)
    return ⟨.letE n r.1 p.1 q.1 bi, by rw [r.2, p.2, q.2]; rfl⟩
  | .const c us => some ⟨.const c us, rfl⟩
  | .sort u => some ⟨.sort u, rfl⟩
  | .fvar x => some ⟨.fvar x, rfl⟩
  | .mvar x => some ⟨.mvar x, rfl⟩
  | .lit l => some ⟨.lit l, rfl⟩

/-- The variables of the substitution of `σ`: the nodes of a value get into the table. -/
def lOpen (σ : List Lean.Expr) : Leaf (gOpen σ) := fun i s c =>
  if h : i < s then Squash.mk (⟨.bvar i, by rw [gOpen, ite_eq_left h]⟩, c)
  else match h' : σ[i - s]? with
    | some w => Squash.lift (mapM (lLift s) w 0 { can := c }) fun q =>
      Squash.mk (⟨q.1.1, by rw [gOpen, ite_eq_right h, h']; dsimp only; rw [lift_eq]; exact q.1.2⟩, q.2.can)
    | none => Squash.mk (⟨.bvar (i - σ.length), by rw [gOpen, ite_eq_right h, h']⟩, c)

/-- `e` with the values `σ`, which may have loose variables. -/
def openF (σ : List Lean.Expr) (e : Lean.Expr) (s : Nat) : Lean.Expr :=
  if left e boundV = 0 then mapF (gOpen σ) (lOpen σ) e s else match openS σ e s with
    | some r => r.1
    | none => mapF (gOpen σ) (lOpen σ) e s

theorem openF_eq (σ : List Lean.Expr) (e : Lean.Expr) (s : Nat) : openF σ e s = mapB (gOpen σ) e s := by
  unfold openF
  split
  · exact mapF_eq _ _ _ _
  · split
    · rename_i r _; exact r.2
    · exact mapF_eq _ _ _ _

end Middle.Inline.Hyd.Fast.Inst
