import Middle.Inline.Hyd.Cut
import Middle.Inline.Hyd.Rel

/-!
# A function that another one calls at its end becomes a join point

`ctDs s j ds`: where the selection `s` says `f` for the function `g`, the new body of `g` has `jp j ps := B; b'` at the innermost place with all these calls (`putC`). `ps` and `B` are the parameters and the code of `f`, and `b'` is the
body of `g` with a jump `j as` for each call `f as` in tail position, also if the `return` is behind a jump to a join point that only returns its argument (`Cut.retOf`). The other
calls of `f` stay, and so does `f`. In compilers with continuations this is contification.

Three calls of `f` at the ends of the branches of `g` become three jumps to one copy of `f`. `inline` would make three copies.

A parameter of `f` that gets the same variable at every jump is no parameter of `j` (`maskOf`): two copies, before the join point and at the beginning of `B`, give it its value.

**The selection is not trusted**: `ct_all` holds for every `s` and every name `j`. The selection of the pass is in `Pass/Contify.lean`.

The simulation: the environment of the target has more names than that of the source (`Up`), since the code of `f` runs inside of `g`. The target needs one step more for the new
join point, so the statements are about some fuel.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd.Contify

open LcnfProof (Res)
open LcnfProof.Impure
open Middle.LPure (V VL EnvV eqP)
open Middle.M4 (Prims NumPrims progP ofOption_eq_ok)
open Middle.Known (find?_cons_eq find?_cons_ne)
open Middle.M4.Known (altForTag_eq ctorSel defSel)
open Cut (retOf retJp drop Inv ret_val)

abbrev C := Code .impure

/-! ## The pass -/

/-- The parameters that the join point does not take: `some y` at the place of a parameter that has the value of `y` at every jump. After the end of the list, all are taken. -/
abbrev Mask := List (Option FVarId)

/-- The parameters, arguments or values that stay. -/
def keepL {α : Type} : Mask → List α → List α
  | [], l => l
  | _ :: _, [] => []
  | none :: m, a :: l => a :: keepL m l
  | some _ :: m, _ :: l => keepL m l

/-- The arguments `as` have the variables of the mask at their places. -/
def fits : Mask → List (Arg .impure) → Bool
  | [], _ => true
  | none :: m, _ :: as => fits m as
  | some y :: m, .fvar x :: as => x == y && fits m as
  | _ :: _, _ => false

/-- The function whose calls become jumps, the join point, and the parameters that it does not take. -/
abbrev To := Option (Name × FVarId × Mask)

/-- Nothing, if the name of the join point or a variable of the mask is bound again. -/
def To.drop (xs : List FVarId) (o : To) : To := o.filter fun p => !xs.contains p.2.1 && p.2.2.all fun
  | some y => !xs.contains y
  | none => true

/-- The jump for `let d; k`, if this is a call in tail position of the function of `o`. -/
def tailAt (o : To) (rj : List FVarId) (d : LetDecl .impure) (k : C) : Option (FVarId × Array (Arg .impure)) :=
  match o, d.value with
  | some (f, j, m), .fap g as _ => if g == f && retOf rj d.fvarId k && fits m as.toList then some (j, ⟨keepL m as.toList⟩) else none
  | _, _ => none

mutual
/-- The calls in tail position of the function of `o` become jumps. `rj`: join points in scope that return their argument. -/
def ctC : To → List FVarId → C → C
  | o, rj, .let d k => match tailAt o rj d k with
    | some (j, as) => .jmp j as
    | none => .let d (ctC (o.drop [d.fvarId]) (drop [d.fvarId] rj) k)
  | o, rj, .jp (.mk x n ps t v) k => .jp (.mk x n ps t (ctC (o.drop (ps.toList.map (·.fvarId))) (drop (ps.toList.map (·.fvarId)) rj) v))
      (ctC (o.drop [x]) (if retJp (ps.toList.map (·.fvarId)) v then x :: drop [x] rj else drop [x] rj) k)
  | o, rj, .cases (.mk tn rt d alts) => .cases (.mk tn rt d (ctAs o rj alts))
  | o, rj, .uset x i y k h => .uset x i y (ctC (o.drop [x]) (drop [x] rj) k) h
  | o, rj, .sset x i off y ty k h => .sset x i off y ty (ctC (o.drop [x]) (drop [x] rj) k) h
  | _, _, c => c

def ctAs : To → List FVarId → Array (Alt .impure) → Array (Alt .impure)
  | o, rj, ⟨l⟩ => ⟨ctAl o rj l⟩

def ctAl : To → List FVarId → List (Alt .impure) → List (Alt .impure)
  | _, _, [] => []
  | o, rj, a :: l => ctA o rj a :: ctAl o rj l

def ctA : To → List FVarId → Alt .impure → Alt .impure
  | o, rj, .alt n ps c h => .alt n ps (ctC o rj c) h
  | o, rj, .ctorAlt i c h => .ctorAlt i (ctC o rj c) h
  | o, rj, .default c => .default (ctC o rj c)
end

theorem To.drop_none (xs : List FVarId) : To.drop xs none = none := rfl

theorem tailAt_none (rj : List FVarId) (d : LetDecl .impure) (k : C) : tailAt none rj d k = none := rfl

mutual
/-- Without a function nothing changes. -/
theorem ctC_off : ∀ (rj : List FVarId) (c : C), ctC none rj c = c
  | rj, .let d k => by simp only [ctC, tailAt_none, To.drop_none, ctC_off _ k]
  | rj, .jp (.mk x n ps t v) k => by simp only [ctC, To.drop_none, ctC_off _ v, ctC_off _ k]
  | rj, .cases (.mk tn rt d ⟨l⟩) => by simp only [ctC, ctAs, ctAl_off rj l]
  | rj, .uset x i y k h => by simp only [ctC, To.drop_none, ctC_off _ k]
  | rj, .sset x i off y ty k h => by simp only [ctC, To.drop_none, ctC_off _ k]
  | _, .jmp .. => rfl
  | _, .return _ => rfl
  | _, .unreach _ => rfl
  | _, .oset .. => rfl
  | _, .setTag .. => rfl
  | _, .inc .. => rfl
  | _, .dec .. => rfl
  | _, .del .. => rfl

theorem ctAl_off (rj : List FVarId) : ∀ l : List (Alt .impure), ctAl none rj l = l
  | [] => rfl
  | a :: l => by simp only [ctAl, ctA_off rj a, ctAl_off rj l]

theorem ctA_off (rj : List FVarId) : ∀ a : Alt .impure, ctA none rj a = a
  | .alt n ps c h => by simp only [ctA, ctC_off _ c]
  | .ctorAlt i c h => by simp only [ctA, ctC_off _ c]
  | .default c => by simp only [ctA, ctC_off _ c]
end

/-- The function `f` with its code. -/
def codeOf (ds : Array (Decl .impure)) (f : Name) : Option (Decl .impure × C) :=
  (ds.find? (·.name == f)).bind fun e => match e.value with
    | .code b => some (e, b)
    | .extern _ => none

/-! ### The join point

A parameter that gets the same variable `y` at every jump is no parameter of the join point: `let cᵢ := y` stands before the join point, and `let p := cᵢ` at the beginning of its code, and `shrink` removes both. A
parameter of a join point owns its argument in the text. So a list that `g` only reads would be counted at each step, only because it went through the join point (`nextRow` of `lcss`: two `inc` and two `dec` for each entry
of the table). The name `cᵢ` is new, because the code of `f` can have a parameter with the name `y`. -/

/-- The name for the variable of the parameter `i`. -/
def cn (j : FVarId) (i : Nat) : FVarId := ⟨.num j.name i⟩

/-- The names that the pass makes. -/
def isNew (j x : FVarId) : Bool := x == j || match x.name with
  | .num p _ => p == j.name
  | _ => false

/-- `let cᵢ := y` for each `some y` of the mask, before the join point. -/
def preL (j : FVarId) : Nat → Mask → List (Param .impure) → C → C
  | i, some y :: m, p :: ps, k => .let { fvarId := cn j i, binderName := p.binderName, type := p.type, value := .fvar y #[] } (preL j (i + 1) m ps k)
  | i, none :: m, _ :: ps, k => preL j (i + 1) m ps k
  | _, _ :: _, [], k => k
  | _, [], _, k => k

/-- `let p := cᵢ` for each parameter `p` that the join point does not take, before its code. -/
def lets (j : FVarId) : Nat → Mask → List (Param .impure) → C → C
  | i, some _ :: m, p :: ps, k => .let { fvarId := p.fvarId, binderName := p.binderName, type := p.type, value := .fvar (cn j i) #[] } (lets j (i + 1) m ps k)
  | i, none :: m, _ :: ps, k => lets j (i + 1) m ps k
  | _, _ :: _, [], k => k
  | _, [], _, k => k

/-- The arguments of the calls of `f`. -/
partial def callArgs (f : Name) : C → List (List (Arg .impure))
  | .let d k => match d.value with
    | .fap g as _ => if g == f then as.toList :: callArgs f k else callArgs f k
    | _ => callArgs f k
  | .jp d k => callArgs f d.value ++ callArgs f k
  | .cases cs => cs.alts.toList.flatMap fun a => callArgs f (Opt.altCode a)
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => callArgs f k
  | _ => []

/-- For each parameter the variable that all calls have there. Not trusted. -/
def sameArgs (bs : List FVarId) (n : Nat) : List (List (Arg .impure)) → Mask
  | [] => []
  | as :: l =>
    let at? (as : List (Arg .impure)) (i : Nat) : Option FVarId := match as[i]? with
      | some (.fvar y) => some y
      | _ => none
    (List.range n).map fun i => (at? as i).filter fun y => bs.contains y && l.all fun as => at? as i == some y

def nodupB : List FVarId → Bool
  | [] => true
  | x :: l => !l.contains x && nodupB l

/-- What the proof needs of a mask: a place for each parameter, parameters with different names that are not new, and variables of `bs`, which are in scope. -/
def okMask (j : FVarId) (bs ps : List FVarId) (m : Mask) : Bool := m.length == ps.length && nodupB ps && ps.all (fun p => !isNew j p) && m.all fun
  | some y => bs.contains y
  | none => true

/-- The mask for the calls of `f` in `c`. -/
def maskOf (f : Name) (j : FVarId) (ps bs : List FVarId) (c : C) : Mask :=
  let m := sameArgs bs ps.length (callArgs f c)
  if okMask j bs ps m then m else []

/-- The join point with the code `bf` of `f`, whose parameters are `ps`, and the code `c` with jumps. -/
def mkJp (f : Name) (j : FVarId) (ty : Lean.Expr) (ps : List (Param .impure)) (bf : C) (m : Mask) (c : C) : C :=
  preL j 0 m ps (.jp (.mk j j.name ⟨keepL m ps⟩ ty (lets j 0 m ps (ctC none List.nil bf))) (ctC (some (f, j, m)) List.nil c))

mutual
/-- `mk` at the innermost place that has all calls in tail position of `f`: behind the `let`s, and in the one branch of a `cases` that has calls of `f`. A join point at the beginning of the
function would be outside of the `cases` of its arguments, and then its code could not use the memory of a dead argument again. The place is not trusted. `mk` also gets the variables in scope. -/
def putC (f : Name) (j : FVarId) (mk : List FVarId → C → C) : List FVarId → C → C
  | bs, .let d k => if isNew j d.fvarId || (tailAt (some (f, j, [])) List.nil d k).isSome then mk bs (.let d k) else .let d (putC f j mk (d.fvarId :: bs) k)
  | bs, .cases (.mk tn rt x alts) => if (alts.toList.countP fun a => (Opt.callees (Opt.altCode a)).contains f) == 1 then .cases (.mk tn rt x (putAs f j mk bs alts))
    else mk bs (.cases (.mk tn rt x alts))
  | bs, c => mk bs c

def putAs (f : Name) (j : FVarId) (mk : List FVarId → C → C) : List FVarId → Array (Alt .impure) → Array (Alt .impure)
  | bs, ⟨l⟩ => ⟨putAl f j mk bs l⟩

def putAl (f : Name) (j : FVarId) (mk : List FVarId → C → C) : List FVarId → List (Alt .impure) → List (Alt .impure)
  | _, [] => []
  | bs, a :: l => putA f j mk bs a :: putAl f j mk bs l

def putA (f : Name) (j : FVarId) (mk : List FVarId → C → C) : List FVarId → Alt .impure → Alt .impure
  | _, .alt n ps c h => .alt n ps c h
  | bs, .ctorAlt i c h => .ctorAlt i (if (Opt.callees c).contains f then putC f j mk bs c else c) h
  | bs, .default c => .default (if (Opt.callees c).contains f then putC f j mk bs c else c)
end

/-- The new body of a function with the parameters `ps` and the body `b`, for the selected `f`. -/
def ctBody (ds : Array (Decl .impure)) (j : FVarId) (ps : List FVarId) (ty : Lean.Expr) (f : Option Name) (b : C) : C :=
  match f with
  | none => ctC none List.nil b
  | some f => match codeOf ds f with
    | none => ctC none List.nil b
    | some (e, bf) => if ps.any (isNew j) then ctC none List.nil b else
      putC f j (fun bs c => mkJp f j ty e.params.toList bf (maskOf f j (declParams e) bs c) c) ps b

def ctDecl (s : Name → Option Name) (j : FVarId) (ds : Array (Decl .impure)) (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
    | .code b => .code (ctBody ds j (declParams d) d.type (s d.name) b)
    | .extern e => .extern e }

/-- A function without a selection stays. -/
theorem ctDecl_off {s : Name → Option Name} {j : FVarId} {ds : Array (Decl .impure)} {d : Decl .impure} (h : s d.name = none) : ctDecl s j ds d = d := by
  obtain ⟨_, v, _⟩ := d
  cases v <;> simp_all [ctDecl, ctBody, ctC_off]

/-- **The pass.** -/
def ctDs (s : Name → Option Name) (j : FVarId) (ds : Array (Decl .impure)) : Array (Decl .impure) := ds.map (ctDecl s j ds)

/-! ## The relation of values -/

variable {ds : Array (Decl .impure)}

/-- What is known of the parameters `ps` if the join point does not take all of them. -/
def Good (j : FVarId) (ps : List FVarId) (m : Mask) : Prop := m = [] ∨ (m.length = ps.length ∧ ps.Nodup ∧ ∀ p ∈ ps, isNew j p = false)

/-- `env` has the values of the variables of the mask. -/
def Cap (j : FVarId) (m : Mask) (env ρ' : IEnv) : Prop := ∀ k y, m[k]? = some (some y) → ∃ u, env.find? (cn j k) = some u ∧ ρ'.find? y = some u

/-- In the target, the join point of `o` is the code of its function. -/
def InvF (ds : Array (Decl .impure)) (o : To) (ρ' : IEnv) : Prop :=
  ∀ f j m, o = some (f, j, m) → ∃ env e b, codeOf ds f = some (e, b) ∧ Good j (declParams e) m ∧ Cap j m env ρ' ∧
    ρ'.find? j = some (.jp env (keepL m (declParams e)) (lets j 0 m e.params.toList (ctC none List.nil b)))

/-- A join point: the target knows more names, and the body is translated. -/
def JT (ds : Array (Decl .impure)) : LPure.JInv := fun G env env' ps body body' =>
  (∀ x, G x ↔ env.find? x = none) ∧ ∃ o rj, Inv rj env ∧ InvF ds o env' ∧ body' = ctC (o.drop ps) (drop ps rj) body

abbrev W (ds : Array (Decl .impure)) : IVal → IVal → Prop := V eqP (JT ds)
abbrev WL (ds : Array (Decl .impure)) : List IVal → List IVal → Prop := VL eqP (JT ds)

/-- Every name of the source has a related value in the target. -/
def Up (ds : Array (Decl .impure)) (ρ ρ' : IEnv) : Prop := EnvV eqP (JT ds) (fun x => ρ.find? x = none) ρ ρ'

variable {ρ ρ' : IEnv}

theorem Up.of (h : ∀ x v, ρ.find? x = some v → ∃ v', ρ'.find? x = some v' ∧ W ds v v') : Up ds ρ ρ' := by
  intro x hx
  cases e : ρ.find? x with
  | none => exact absurd e hx
  | some v =>
    obtain ⟨v', e', hv⟩ := h x v e
    rw [e']; exact .some hv

theorem Up.find (h : Up ds ρ ρ') {x : FVarId} {v : IVal} (e : ρ.find? x = some v) : ∃ v', ρ'.find? x = some v' ∧ W ds v v' :=
  h.find_some (by simp [e]) e

theorem Up.nil (ρ' : IEnv) : Up ds List.nil ρ' := .of fun _ _ h => by simp [IEnv.find?] at h

theorem Up.cons (h : Up ds ρ ρ') {x : FVarId} {v v' : IVal} (hv : W ds v v') : Up ds ((x, v) :: ρ) ((x, v') :: ρ') := .of fun y u e => by
  by_cases hy : x = y
  · subst hy; rw [find?_cons_eq] at e ⊢; cases e; exact ⟨_, rfl, hv⟩
  · rw [find?_cons_ne hy] at e ⊢; exact h.find e

/-- A name that only the target has. -/
theorem Up.skip (h : Up ds ρ ρ') {x : FVarId} (hx : ρ.find? x = none) (v' : IVal) : Up ds ρ ((x, v') :: ρ') := .of fun y u e => by
  have hy : x ≠ y := by rintro rfl; rw [hx] at e; cases e
  rw [find?_cons_ne hy]; exact h.find e

theorem Up.bind (h : Up ds ρ ρ') {ps : List FVarId} {vs vs' : List IVal} (hv : WL ds vs vs') : Up ds (bindParams ρ ps vs) (bindParams ρ' ps vs') :=
  .of fun x u e => by
    unfold bindParams at e ⊢
    rw [LPure.find?_append] at e ⊢
    have hz := LPure.zip_rev_rel (ps := ps) hv x
    generalize IEnv.find? (ps.zip vs).reverse x = a at hz e
    generalize IEnv.find? (ps.zip vs').reverse x = a' at hz ⊢
    cases hz with
    | none => exact h.find (by simpa using e)
    | some hv => simp only [Option.some_or, Option.some.injEq] at e ⊢; subst e; exact ⟨_, rfl, hv⟩

theorem Up.args (h : Up ds ρ ρ') {as : List (Arg .impure)} {vs : List IVal} (e : as.mapM (argVal ρ) = .ok vs) :
    ∃ vs', as.mapM (argVal ρ') = .ok vs' ∧ WL ds vs vs' := LPure.argVals_relS h (fun _ h => h) e

theorem InvF.none (ρ' : IEnv) : InvF ds none ρ' := fun _ _ _ h => by cases h

/-- A name that is no parameter has the value it had before. -/
theorem find_bind {ps : List FVarId} {j : FVarId} (hj : j ∉ ps) (vs : List IVal) (ρ : IEnv) : (bindParams ρ ps vs).find? j = ρ.find? j := by
  have hn : IEnv.find? (ps.zip vs).reverse j = Option.none := by
    unfold IEnv.find?
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro q hq
    have : q.1 ∈ ps := (List.of_mem_zip (List.mem_reverse.1 hq)).1
    simp only [beq_iff_eq]
    rintro rfl
    exact hj this
  unfold bindParams
  rw [LPure.find?_append, hn]
  rfl

/-- Names that are bound again, one or several. -/
theorem InvF.bind {o : To} (h : InvF ds o ρ') (ps : List FVarId) (vs : List IVal) : InvF ds (o.drop ps) (bindParams ρ' ps vs) := by
  intro f j m e
  obtain ⟨rfl, hj⟩ := Option.filter_eq_some_iff.1 e
  obtain ⟨env, d, b, h1, h2, h3, h4⟩ := h f j m rfl
  obtain ⟨hj, hm⟩ := Bool.and_eq_true_iff.1 hj
  refine ⟨env, d, b, h1, h2, fun k y hk => ?_, (find_bind (by simpa using hj) ..).trans h4⟩
  obtain ⟨u, h5, h6⟩ := h3 k y hk
  have hy := List.all_eq_true.1 hm _ (List.mem_of_getElem? hk)
  exact ⟨u, h5, (find_bind (by simpa using hy) ..).trans h6⟩

theorem InvF.cons {o : To} (h : InvF ds o ρ') (x : FVarId) (v : IVal) : InvF ds (o.drop [x]) ((x, v) :: ρ') := h.bind ([x]) ([v])

/-! ## The parameters that the join point does not take -/

theorem isNew_cn (j : FVarId) (i : Nat) : isNew j (cn j i) = true := by simp [isNew, cn]

theorem cn_inj {j : FVarId} {i k : Nat} (h : cn j i = cn j k) : i = k := by simpa [cn] using h

theorem nodupB_nodup : ∀ {l : List FVarId}, nodupB l = true → l.Nodup
  | [], _ => .nil
  | x :: l, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.2 ⟨h.1, nodupB_nodup h.2⟩

theorem maskOf_good (f : Name) (j : FVarId) (ps bs : List FVarId) (c : C) :
    Good j ps (maskOf f j ps bs c) ∧ ∀ y, some y ∈ maskOf f j ps bs c → y ∈ bs := by
  unfold maskOf
  dsimp only
  split
  · rename_i h
    simp only [okMask, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨.inr ⟨h1, nodupB_nodup h2, fun p hp => by simpa using List.all_eq_true.1 h3 p hp⟩, fun y hy => ?_⟩
    simpa using List.all_eq_true.1 h4 _ hy
  · exact ⟨.inl rfl, fun _ h => by cases h⟩

theorem keepL_map {α β : Type} (g : α → β) : ∀ (m : Mask) (l : List α), (keepL m l).map g = keepL m (l.map g)
  | [], _ => rfl
  | none :: _, [] => rfl
  | some _ :: _, [] => rfl
  | none :: m, a :: l => by simp only [keepL, List.map_cons, keepL_map g m l]
  | some _ :: m, _ :: l => by simp only [keepL, List.map_cons, keepL_map g m l]

theorem keepL_sub {α : Type} : ∀ (m : Mask) (l : List α), (keepL m l).Sublist l
  | [], l => List.Sublist.refl l
  | none :: _, [] => .slnil
  | some _ :: _, [] => .slnil
  | none :: m, _ :: l => (keepL_sub m l).cons_cons _
  | some _ :: m, _ :: l => (keepL_sub m l).cons _

theorem keepL_length {α β : Type} : ∀ (m : Mask) (l : List α) (l' : List β), l.length = l'.length → (keepL m l).length = (keepL m l').length
  | [], _, _, h => h
  | none :: _, [], [], _ => rfl
  | some _ :: _, [], [], _ => rfl
  | none :: m, _ :: l, _ :: l', h => by simp only [keepL, List.length_cons, keepL_length m l l' (by simpa using h)]
  | some _ :: m, _ :: l, _ :: l', h => by simp only [keepL, keepL_length m l l' (by simpa using h)]
  | _ :: _, [], _ :: _, h => by cases h
  | _ :: _, _ :: _, [], h => by cases h

/-- What stays at a place keeps its partner. -/
theorem keepL_get {α β : Type} : ∀ (m : Mask) (l : List α) (l' : List β) (k : Nat) (a : α) (b : β), (∀ y, m[k]? ≠ some (some y)) → l[k]? = some a → l'[k]? = some b →
    ∃ i : Nat, (keepL m l)[i]? = some a ∧ (keepL m l')[i]? = some b
  | [], _, _, k, _, _, _, h1, h2 => ⟨k, h1, h2⟩
  | none :: m, a :: l, b :: l', 0, _, _, _, h1, h2 => ⟨0, by simpa [keepL] using h1, by simpa [keepL] using h2⟩
  | some y :: _, _, _, 0, _, _, hm, _, _ => absurd rfl (hm y)
  | none :: m, _ :: l, _ :: l', k + 1, a, b, hm, h1, h2 => by
    obtain ⟨i, h3, h4⟩ := keepL_get m l l' k a b (by simpa using hm) (by simpa using h1) (by simpa using h2)
    exact ⟨i + 1, by simpa [keepL] using h3, by simpa [keepL] using h4⟩
  | some _ :: m, _ :: l, _ :: l', k + 1, a, b, hm, h1, h2 => by
    obtain ⟨i, h3, h4⟩ := keepL_get m l l' k a b (by simpa using hm) (by simpa using h1) (by simpa using h2)
    exact ⟨i, by simpa [keepL] using h3, by simpa [keepL] using h4⟩
  | _ :: _, [], _, _, _, _, _, h1, _ => by simp at h1
  | _ :: _, _ :: _, [], _, _, _, _, _, h2 => by simp at h2

/-- The value of a parameter, if the parameters have different names. -/
theorem find_zip : ∀ {ps : List FVarId} {vs : List IVal} {k : Nat} {p : FVarId} {v : IVal}, ps.Nodup → ps[k]? = some p → vs[k]? = some v →
    IEnv.find? (ps.zip vs).reverse p = some v
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, h => by simp at h
  | q :: ps, w :: vs, k, p, v, hn, h1, h2 => by
    obtain ⟨hq, hn⟩ := List.nodup_cons.1 hn
    rw [List.zip_cons_cons, List.reverse_cons, LPure.find?_append]
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1 h2
      have := (find_bind hq vs List.nil).trans (by simp [IEnv.find?] : IEnv.find? List.nil q = none)
      simp only [bindParams, List.append_nil] at this
      rw [this, find?_cons_eq]; rfl
    | succ k =>
      rw [find_zip hn (by simpa using h1) (by simpa using h2)]; rfl

/-- The other direction. -/
theorem zip_get : ∀ {ps : List FVarId} {vs : List IVal} {p : FVarId} {v : IVal}, IEnv.find? (ps.zip vs).reverse p = some v → ∃ k : Nat, ps[k]? = some p ∧ vs[k]? = some v := by
  intro ps vs p v h
  unfold IEnv.find? at h
  obtain ⟨⟨q, w⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain rfl : q = p := by simpa using List.find?_some h1
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem (List.mem_reverse.1 (List.mem_of_find?_eq_some h1))
  rw [List.getElem_zip] at e
  cases e
  simp only [List.length_zip] at hk
  exact ⟨k, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)⟩

theorem mapM_get {ρ : IEnv} : ∀ {as : List (Arg .impure)} {vs : List IVal} {m : Mask}, as.mapM (argVal ρ) = .ok vs → fits m as = true →
    (keepL m as).mapM (argVal ρ) = .ok (keepL m vs) ∧ ∀ (k : Nat) (y : FVarId) (v : IVal), m[k]? = some (some y) → vs[k]? = some v → ρ.find? y = some v
  | as, vs, [], h, _ => ⟨h, fun _ _ _ h => by simp at h⟩
  | [], _, none :: _, _, h => by simp [fits] at h
  | [], _, some _ :: _, _, h => by simp [fits] at h
  | a :: as, vs, o :: m, h, hf => by
    rw [List.mapM_cons] at h
    obtain ⟨u, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    cases o with
    | none =>
      obtain ⟨h5, h6⟩ := mapM_get h3 (by simpa [fits] using hf)
      refine ⟨?_, fun k y v hk hv => ?_⟩
      · simp only [keepL]
        rw [List.mapM_cons, h1]
        show (do let b ← List.mapM (argVal ρ) (keepL m as); pure (u :: b)) = _
        rw [h5]; rfl
      · cases k with
        | zero => simp at hk
        | succ k => exact h6 k y v (by simpa using hk) (by simpa using hv)
    | some z =>
      cases a with
      | fvar x =>
        simp only [fits, Bool.and_eq_true, beq_iff_eq] at hf
        obtain ⟨rfl, hf⟩ := hf
        obtain ⟨h5, h6⟩ := mapM_get h3 hf
        refine ⟨by simpa only [keepL] using h5, fun k y v hk hv => ?_⟩
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk hv
          subst hk hv
          exact ofOption_eq_ok h1
        | succ k => exact h6 k y v (by simpa using hk) (by simpa using hv)
      | _ => simp [fits] at hf

theorem TL.copy {P : IProg} {ρ : IEnv} {y : FVarId} {u : IVal} (h : ρ.find? y = some u) : TL P ρ (.fvar y #[]) u :=
  ⟨2, by simp only [evalLet, argVals, List.mapM_nil, h]; exact applyVal_nil P 0 u⟩

/-- The bindings before the join point. -/
theorem run_pre {P : IProg} {j : FVarId} : ∀ (m : Mask) (ps : List (Param .impure)) (i : Nat) (ρ : IEnv), m.length ≤ ps.length →
    (∀ y, some y ∈ m → isNew j y = false ∧ ∃ u, ρ.find? y = some u) →
    ∃ ρ₂, (∀ k v, T P ρ₂ k v → T P ρ (preL j i m ps k) v) ∧ (∀ z, isNew j z = false → ρ₂.find? z = ρ.find? z) ∧
      (∀ k, k < i → ρ₂.find? (cn j k) = ρ.find? (cn j k)) ∧ ∀ k y, m[k]? = some (some y) → ∃ u, ρ₂.find? (cn j (i + k)) = some u ∧ ρ.find? y = some u
  | [], _, _, ρ, _, _ => ⟨ρ, fun _ _ h => by simpa only [preL] using h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => by simp at h⟩
  | _ :: _, [], _, _, h, _ => by simp at h
  | none :: m, _ :: ps, i, ρ, hl, hm => by
    obtain ⟨ρ₂, h1, h2, h3, h4⟩ := run_pre m ps (i + 1) ρ (by simpa using hl) fun y hy => hm y (List.mem_cons_of_mem _ hy)
    refine ⟨ρ₂, fun k v h => by simpa only [preL] using h1 k v h, h2, fun k hk => h3 k (by omega), fun k y hk => ?_⟩
    cases k with
    | zero => simp at hk
    | succ k => rw [show i + (k + 1) = i + 1 + k by omega]; exact h4 k y (by simpa using hk)
  | some y :: m, p :: ps, i, ρ, hl, hm => by
    obtain ⟨hy, u, hu⟩ := hm y List.mem_cons_self
    have ne : ∀ z, isNew j z = false → cn j i ≠ z := by rintro z hz rfl; rw [isNew_cn] at hz; cases hz
    obtain ⟨ρ₂, h1, h2, h3, h4⟩ := run_pre m ps (i + 1) ((cn j i, u) :: ρ) (by simpa using hl) fun z hz => by
      obtain ⟨h5, h6⟩ := hm z (List.mem_cons_of_mem _ hz)
      exact ⟨h5, by rw [find?_cons_ne (ne z h5)]; exact h6⟩
    refine ⟨ρ₂, fun k v h => by simp only [preL]; exact T.let (TL.copy hu) (h1 k v h), fun z hz => (h2 z hz).trans (find?_cons_ne (ne z hz)),
      fun k hk => (h3 k (by omega)).trans (find?_cons_ne fun e => by have := cn_inj e; omega), fun k z hk => ?_⟩
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact ⟨u, (h3 i (by omega)).trans find?_cons_eq, hu⟩
    | succ k =>
      obtain ⟨w, h5, h6⟩ := h4 k z (by simpa using hk)
      rw [find?_cons_ne (ne z (hm z (List.mem_cons_of_mem _ (List.mem_of_getElem? (by simpa using hk)))).1)] at h6
      exact ⟨w, by rw [show i + (k + 1) = i + 1 + k by omega]; exact h5, h6⟩

/-- The bindings at the beginning of the join point: then every parameter has its value. -/
theorem run_lets {P : IProg} {j : FVarId} : ∀ (ps : List (Param .impure)) (m : Mask) (vs : List IVal) (i : Nat) (ρ : IEnv), ps.length = vs.length → (ps.map (·.fvarId)).Nodup →
    (∀ p ∈ ps.map (·.fvarId), isNew j p = false) →
    (∀ k y v, m[k]? = some (some y) → vs[k]? = some v → ρ.find? (cn j (i + k)) = some v) →
    (∀ (k : Nat) p v, (∀ y, m[k]? ≠ some (some y)) → (ps.map (·.fvarId))[k]? = some p → vs[k]? = some v → ρ.find? p = some v) →
    ∃ ρ₂, (∀ k v, T P ρ₂ k v → T P ρ (lets j i m ps k) v) ∧ (∀ z, z ∉ ps.map (·.fvarId) → ρ₂.find? z = ρ.find? z) ∧
      ∀ (k : Nat) p v, (ps.map (·.fvarId))[k]? = some p → vs[k]? = some v → ρ₂.find? p = some v
  | ps, [], _, _, ρ, _, _, _, _, h => ⟨ρ, fun _ _ ht => by cases ps <;> simpa only [lets] using ht, fun _ _ => rfl, fun k p v => h k p v (by simp)⟩
  | [], _ :: _, _, _, ρ, _, _, _, _, _ => ⟨ρ, fun _ _ h => by simpa only [lets] using h, fun _ _ => rfl, fun _ _ _ h => by simp at h⟩
  | _ :: _, _ :: _, [], _, _, hl, _, _, _, _ => by simp at hl
  | p :: ps, none :: m, v :: vs, i, ρ, hl, hn, hq, hc, hk => by
    obtain ⟨hp, hn⟩ := List.nodup_cons.1 hn
    obtain ⟨ρ₂, h1, h2, h3⟩ := run_lets ps m vs (i + 1) ρ (by simpa using hl) hn (fun q hq' => hq q (List.mem_cons_of_mem _ hq'))
      (fun k y w hy hw => by rw [show i + 1 + k = i + (k + 1) by omega]; exact hc (k + 1) y w (by simpa using hy) (by simpa using hw))
      (fun k q w hy h hw => hk (k + 1) q w (by simpa using hy) (by simpa using h) (by simpa using hw))
    refine ⟨ρ₂, fun k w h => by simpa only [lets] using h1 k w h, fun z hz => h2 z fun h => hz (List.mem_cons_of_mem _ h), fun k q w h hw => ?_⟩
    cases k with
    | zero =>
      have e := hk 0 q w (by simp) h hw
      simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact (h2 _ hp).trans e
    | succ k => exact h3 k q w (by simpa using h) (by simpa using hw)
  | p :: ps, some y :: m, v :: vs, i, ρ, hl, hn, hq, hc, hk => by
    obtain ⟨hp, hn⟩ := List.nodup_cons.1 hn
    have hv : ρ.find? (cn j i) = some v := hc 0 y v (by simp) (by simp)
    have ne : ∀ k, p.fvarId ≠ cn j k := fun k e => by have : isNew j p.fvarId = false := hq _ List.mem_cons_self; rw [e, isNew_cn] at this; cases this
    obtain ⟨ρ₂, h1, h2, h3⟩ := run_lets ps m vs (i + 1) ((p.fvarId, v) :: ρ) (by simpa using hl) hn (fun q hq' => hq q (List.mem_cons_of_mem _ hq'))
      (fun k z w hz hw => by rw [find?_cons_ne (ne _), show i + 1 + k = i + (k + 1) by omega]; exact hc (k + 1) z w (by simpa using hz) (by simpa using hw))
      (fun k q w hz h hw => by
        rw [find?_cons_ne (by rintro rfl; exact hp (List.mem_of_getElem? h))]
        exact hk (k + 1) q w (by simpa using hz) (by simpa using h) (by simpa using hw))
    refine ⟨ρ₂, fun k w h => by simp only [lets]; exact T.let (TL.copy hv) (h1 k w h), fun z hz => ?_, fun k q w h hw => ?_⟩
    · exact (h2 z fun h => hz (List.mem_cons_of_mem _ h)).trans (find?_cons_ne fun e => hz (e ▸ List.mem_cons_self))
    · cases k with
      | zero =>
        simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at h hw
        subst h hw
        exact (h2 _ hp).trans find?_cons_eq
      | succ k => exact h3 k q w (by simpa using h) (by simpa using hw)

/-- **The jump**: with the arguments that stay, the code of the join point runs in an environment where every parameter has its value. -/
theorem run_jump {P : IProg} {j : FVarId} {m : Mask} {ps : List (Param .impure)} {env ρ : IEnv} {as : List (Arg .impure)} {vs : List IVal}
    (hg : Good j (ps.map (·.fvarId)) m) (hc : Cap j m env ρ) (ha : as.mapM (argVal ρ) = .ok vs) (hf : fits m as = true) (hl : ps.length = vs.length) :
    ∃ ρ₂, (∀ c v, T P ρ₂ c v → T P (bindParams env (keepL m (ps.map (·.fvarId))) (keepL m vs)) (lets j 0 m ps c) v) ∧
      ∀ z v, IEnv.find? ((ps.map (·.fvarId)).zip vs).reverse z = some v → ρ₂.find? z = some v := by
  obtain ⟨-, hd⟩ := mapM_get ha hf
  rcases hg with rfl | ⟨_, hn, hq⟩
  · refine ⟨bindParams env (ps.map (·.fvarId)) vs, fun c v h => by cases ps <;> simpa only [lets, keepL] using h, fun z v h => ?_⟩
    unfold bindParams
    rw [LPure.find?_append, h]; rfl
  · obtain ⟨ρ₂, h1, _, h3⟩ := run_lets (P := P) (j := j) ps m vs 0 (bindParams env (keepL m (ps.map (·.fvarId))) (keepL m vs)) hl hn hq
      (fun k y v hy hv => by
        obtain ⟨u, h4, h5⟩ := hc k y hy
        rw [Nat.zero_add, find_bind (fun h => by have := hq _ ((keepL_sub _ _).subset h); rw [isNew_cn] at this; cases this), h4, ← h5]
        exact hd k y v hy hv)
      (fun k p v hy hp hv => by
        obtain ⟨i, h4, h5⟩ := keepL_get m _ _ k p v hy hp hv
        unfold bindParams
        rw [LPure.find?_append, find_zip ((keepL_sub _ _).nodup hn) h4 h5]; rfl)
    exact ⟨ρ₂, h1, fun z v h => by obtain ⟨k, h4, h5⟩ := zip_get h; exact h3 k z v h4 h5⟩

/-! ## The translated program -/

variable {s : Name → Option Name} {j : FVarId} {pr : Prims}

theorem decl?_ct (f : Name) : (progP pr (ctDs s j ds)).decl? f = ((progP pr ds).decl? f).map (ctDecl s j ds) := by
  simp only [progP, ctDs, Array.find?_map]
  congr 1

theorem arity?_ct (f : Name) : (progP pr (ctDs s j ds)).arity? f = (progP pr ds).arity? f := by
  unfold IProg.arity?
  rw [decl?_ct]
  cases (progP pr ds).decl? f <;> rfl

theorem ctorSel_ct (o : To) (rj : List FVarId) (t : Nat) : ∀ l : List (Alt .impure),
    (ctAl o rj l).findSome? (ctorSel t) = (l.findSome? (ctorSel t)).map (ctC o rj)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [ctAl, ctA, List.findSome?_cons, ctorSel]
      by_cases e : (i.cidx == t) = true
      · simp [e]
      · simp only [e]; exact ctorSel_ct o rj t l
    | default c =>
      simp only [ctAl, ctA, List.findSome?_cons, ctorSel]
      exact ctorSel_ct o rj t l

theorem defSel_ct (o : To) (rj : List FVarId) : ∀ l : List (Alt .impure),
    (ctAl o rj l).findSome? defSel = (l.findSome? defSel).map (ctC o rj)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [ctAl, ctA, List.findSome?_cons, defSel]
      exact defSel_ct o rj l
    | default c => simp only [ctAl, ctA, List.findSome?_cons, defSel, Option.map_some]

theorem altForTag_ct (o : To) (rj : List FVarId) (l : List (Alt .impure)) (t : Nat) :
    altForTag (ctAl o rj l) t = (altForTag l t).map (ctC o rj) := by
  rw [altForTag_eq, altForTag_eq, ctorSel_ct, defSel_ct]
  cases l.findSome? (ctorSel t) <;> rfl

theorem altForTag_put (f : Name) (j : FVarId) (mk : List FVarId → C → C) (bs : List FVarId) (l : List (Alt .impure)) (t : Nat) :
    altForTag (putAl f j mk bs l) t = (altForTag l t).map fun c => if (Opt.callees c).contains f then putC f j mk bs c else c := by
  have h1 : ∀ l : List (Alt .impure), (putAl f j mk bs l).findSome? (ctorSel t) =
      (l.findSome? (ctorSel t)).map fun c => if (Opt.callees c).contains f then putC f j mk bs c else c := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      cases a with
      | alt n ps c h => cases h
      | ctorAlt i c h =>
        simp only [putAl, putA, List.findSome?_cons, ctorSel]
        by_cases e : (i.cidx == t) = true
        · simp [e]
        · simp only [e]; exact ih
      | default c => simp only [putAl, putA, List.findSome?_cons, ctorSel]; exact ih
  have h2 : ∀ l : List (Alt .impure), (putAl f j mk bs l).findSome? defSel =
      (l.findSome? defSel).map fun c => if (Opt.callees c).contains f then putC f j mk bs c else c := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      cases a with
      | alt n ps c h => cases h
      | ctorAlt i c h => simp only [putAl, putA, List.findSome?_cons, defSel]; exact ih
      | default c => simp only [putAl, putA, List.findSome?_cons, defSel, Option.map_some]
  rw [altForTag_eq, altForTag_eq, h1, h2]
  cases l.findSome? (ctorSel t) <;> rfl

/-! ## The simulation -/

section
variable (P P' : IProg) (ds : Array (Decl .impure)) (n : Nat)

def CtC : Prop := ∀ o rj ρ ρ' c v, Inv rj ρ → InvF ds o ρ' → Up ds ρ ρ' → evalCode P n ρ c = .ok v → ∃ v', T P' ρ' (ctC o rj c) v' ∧ W ds v v'
def CtL : Prop := ∀ ρ ρ' e v, Up ds ρ ρ' → evalLet P n ρ e = .ok v → ∃ v', TL P' ρ' e v' ∧ W ds v v'
def CtF : Prop := ∀ f vs vs' v, WL ds vs vs' → callDecl P n f vs = .ok v → ∃ v', (∃ m, callDecl P' m f vs' = .ok v') ∧ W ds v v'
def CtA : Prop := ∀ u u' vs vs' v, W ds u u' → WL ds vs vs' → applyVal P n u vs = .ok v → ∃ v', (∃ m, applyVal P' m u' vs' = .ok v') ∧ W ds v v'
end

abbrev PS (pr : Prims) (ds : Array (Decl .impure)) : IProg := progP pr ds
abbrev PT (s : Name → Option Name) (j : FVarId) (pr : Prims) (ds : Array (Decl .impure)) : IProg := progP pr (ctDs s j ds)

/-- The code with the join point at the place that `putC` finds. The source has no variable with a name that the pass makes yet, and the variables of `bs` are in scope. -/
def CtP (P P' : IProg) (ds : Array (Decl .impure)) (j : FVarId) (n : Nat) : Prop := ∀ f e bf ty bs ρ ρ' c v, codeOf ds f = some (e, bf) → (∀ x, isNew j x = true → ρ.find? x = none) →
  (∀ x ∈ bs, ∃ u, ρ.find? x = some u) → Up ds ρ ρ' → evalCode P n ρ c = .ok v →
  ∃ v', T P' ρ' (putC f j (fun bs c => mkJp f j ty e.params.toList bf (maskOf f j (declParams e) bs c) c) bs c) v' ∧ W ds v v'

theorem put_ct {n : Nat} (ihC : CtC (PS pr ds) (PT s j pr ds) ds n) (ihC' : CtC (PS pr ds) (PT s j pr ds) ds (n + 1)) (ihL : CtL (PS pr ds) (PT s j pr ds) ds n)
    (ihP : CtP (PS pr ds) (PT s j pr ds) ds j n) : CtP (PS pr ds) (PT s j pr ds) ds j (n + 1) := by
  intro f e bf ty bs ρ ρ' c v hf hn hb hu h
  -- the join point here
  have here : ∃ v', T (PT s j pr ds) ρ' (mkJp f j ty e.params.toList bf (maskOf f j (declParams e) bs c) c) v' ∧ W ds v v' := by
    obtain ⟨hg, hm⟩ := maskOf_good f j (declParams e) bs c
    generalize maskOf f j (declParams e) bs c = m at hg hm ⊢
    have old : ∀ y, (∃ u, ρ.find? y = some u) → isNew j y = false := fun y ⟨u, hy⟩ => by
      cases hj : isNew j y with
      | false => rfl
      | true => rw [hn y hj] at hy; cases hy
    obtain ⟨ρ₂, r1, r2, _, r4⟩ := run_pre (P := PT s j pr ds) (j := j) m e.params.toList 0 ρ'
      (by rcases hg with rfl | ⟨hl, _⟩
          · exact Nat.zero_le _
          · simpa [declParams] using Nat.le_of_eq hl)
      (fun y hy => by
        have hy := hb y (hm y hy)
        obtain ⟨u, hy'⟩ := hy
        obtain ⟨u', h1, _⟩ := hu.find hy'
        exact ⟨old y ⟨u, hy'⟩, u', h1⟩)
    have hu₂ : Up ds ρ ρ₂ := .of fun x u e => by
      obtain ⟨u', h1, h2⟩ := hu.find e
      exact ⟨u', (r2 x (old x ⟨u, e⟩)).trans h1, h2⟩
    obtain ⟨v', h1, h2⟩ := ihC' (some (f, j, m)) List.nil ρ ((j, .jp ρ₂ (keepL m (declParams e)) (lets j 0 m e.params.toList (ctC none List.nil bf))) :: ρ₂) c v
      (Inv.nil _) (fun _ _ _ e' => by
        cases e'
        refine ⟨_, _, _, hf, hg, fun k y hk => ?_, find?_cons_eq⟩
        obtain ⟨u, h1, h2⟩ := r4 k y hk
        have hy := old y (hb y (hm y (List.mem_of_getElem? hk)))
        refine ⟨u, by simpa using h1, ?_⟩
        rw [find?_cons_ne (by rintro rfl; simp [isNew] at hy), r2 y hy]; exact h2)
      (hu₂.skip (hn j (by simp [isNew])) _) h
    refine ⟨v', r1 _ _ (T.jp ?_), h2⟩
    show T _ ((j, .jp ρ₂ ((keepL m e.params.toList).map (·.fvarId)) _) :: ρ₂) _ v'
    rw [keepL_map]
    exact h1
  cases c with
  | «let» d k =>
    simp only [putC]
    split
    · exact here
    · rename_i hd
      have hd : isNew j d.fvarId = false := by
        cases e : isNew j d.fvarId with
        | false => rfl
        | true => exact absurd (by simp [e]) hd
      simp only [evalCode] at h
      obtain ⟨u, h1, h2⟩ := bind_eq_ok.mp h
      obtain ⟨u', h3, h4⟩ := ihL _ _ _ _ hu h1
      obtain ⟨v', h5, h6⟩ := ihP _ _ _ ty (d.fvarId :: bs) _ _ _ _ hf
        (fun x hx => by rw [find?_cons_ne (by rintro rfl; rw [hd] at hx; cases hx)]; exact hn x hx)
        (fun x hx => by
          by_cases e : d.fvarId = x
          · subst e; exact ⟨u, find?_cons_eq⟩
          · rw [find?_cons_ne e]; exact hb x ((List.mem_cons.1 hx).resolve_left (Ne.symm e)))
        (hu.cons h4) h2
      exact ⟨v', T.let h3 h5, h6⟩
  | cases cs =>
    obtain ⟨tn, rt, z, alts⟩ := cs
    obtain ⟨l⟩ := alts
    simp only [putC]
    split
    · simp only [evalCode] at h
      split at h
      · rename_i t ht
        obtain ⟨u, hz, ht⟩ := Option.bind_eq_some_iff.mp ht
        split at h
        · rename_i code ha
          obtain ⟨u', h2, h3⟩ := hu.find hz
          have ha' := (altForTag_put f j (fun bs c => mkJp f j ty e.params.toList bf (maskOf f j (declParams e) bs c) c) bs l t).trans (congrArg _ ha)
          simp only [Option.map_some] at ha'
          split at ha'
          · obtain ⟨v', h4, h5⟩ := ihP _ _ _ ty bs _ _ _ _ hf hn hb hu h
            exact ⟨v', by simp only [putAs]; exact T.cases h2 (h3.tagOf.trans ht) ha' h4, h5⟩
          · obtain ⟨v', h4, h5⟩ := ihC none List.nil _ _ _ _ (Inv.nil _) (InvF.none _) hu h
            rw [ctC_off] at h4
            exact ⟨v', by simp only [putAs]; exact T.cases h2 (h3.tagOf.trans ht) ha' h4, h5⟩
        · cases h
      · cases h
    · exact here
  | _ => simpa only [putC] using here

/-- Every parameter has a value. -/
theorem find_param {ρ : IEnv} : ∀ {ps : List FVarId} {vs : List IVal}, ps.length = vs.length → ∀ x ∈ ps, ∃ u, (bindParams ρ ps vs).find? x = some u := by
  intro ps vs hl x hx
  cases h : (bindParams ρ ps vs).find? x with
  | some u => exact ⟨u, rfl⟩
  | none =>
    exfalso
    unfold bindParams at h
    rw [LPure.find?_append, Option.or_eq_none_iff] at h
    have h := h.1
    unfold IEnv.find? at h
    rw [Option.map_eq_none_iff, List.find?_eq_none] at h
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem hx
    have hm : (ps[k], vs[k]'(hl ▸ hk)) ∈ ps.zip vs := by
      rw [← List.getElem_zip (h := by simp; omega)]; exact List.getElem_mem _
    exact h _ (List.mem_reverse.2 hm) (by simp [e])

/-- The body of a declaration, with the parameters bound. -/
theorem body_ct {n : Nat} (ih : CtC (PS pr ds) (PT s j pr ds) ds n) (ihP : CtP (PS pr ds) (PT s j pr ds) ds j n) {ps : List FVarId} {ty : Lean.Expr} {f : Option Name} {b : C} {vs vs' : List IVal} {v : IVal}
    (hv : WL ds vs vs') (hl : ps.length = vs.length) (h : evalCode (PS pr ds) n (bindParams [] ps vs) b = .ok v) :
    ∃ v', T (PT s j pr ds) (bindParams [] ps vs') (ctBody ds j ps ty f b) v' ∧ W ds v v' := by
  have hu : Up ds (bindParams [] ps vs) (bindParams [] ps vs') := (Up.nil []).bind hv
  have plain := ih none List.nil _ _ b v (Inv.nil _) (InvF.none _) hu h
  unfold ctBody
  split
  · exact plain
  · rename_i f
    split
    · exact plain
    · rename_i e bf hf
      split
      · exact plain
      · rename_i hj
        have hn : ∀ x, isNew j x = true → (bindParams [] ps vs).find? x = none := fun x hx =>
          (find_bind (fun hp => hj (List.any_eq_true.2 ⟨x, hp, hx⟩)) ..).trans rfl
        exact ihP _ _ _ ty ps _ _ _ _ hf hn (find_param hl) hu h

theorem call_ct (hpr : NumPrims pr) {n : Nat} (ih : CtC (PS pr ds) (PT s j pr ds) ds n) (ihP : CtP (PS pr ds) (PT s j pr ds) ds j n) : CtF (PS pr ds) (PT s j pr ds) ds (n + 1) := by
  intro f vs vs' v hvs h
  simp only [callDecl] at h
  cases hd : (PS pr ds).decl? f with
  | none =>
    rw [hd] at h
    have hd' : (PT s j pr ds).decl? f = none := by rw [decl?_ct, hd]; rfl
    simp only at h
    split at h
    · rename_i ar g hp
      split at h
      · rename_i hl
        have hg := ofOption_eq_ok h
        obtain ⟨⟨ns, rfl⟩, m, rfl⟩ := hpr f ar g hp _ _ hg
        obtain rfl := LPure.VL.nums hvs
        refine ⟨_, ⟨1, ?_⟩, .num m⟩
        have hp' : (PT s j pr ds).prim? f = some (ar, g) := hp
        simp only [callDecl, hd', hp', hl, ite_true]
        exact h
      · cases h
    · cases h
  | some d =>
    rw [hd] at h
    have hd' : (PT s j pr ds).decl? f = some (ctDecl s j ds d) := by rw [decl?_ct, hd]; rfl
    simp only at h
    split at h
    · rename_i b hb
      split at h
      · rename_i hl
        obtain ⟨v', ⟨m, hm⟩, hv⟩ := body_ct ih ihP (ty := d.type) (f := s d.name) hvs (by simpa [declParams] using hl) h
        refine ⟨v', ⟨m + 1, ?_⟩, hv⟩
        have hb' : (ctDecl s j ds d).value = .code (ctBody ds j (declParams d) d.type (s d.name) b) := by simp [ctDecl, hb]
        have hl' : (d.params.size == vs'.length) = true := by rw [← LPure.VL.length hvs]; exact hl
        simp only [callDecl, hd', hb']
        show (if (d.params.size == vs'.length) = true then _ else _) = _
        rw [hl']
        exact hm
      · cases h
    · cases h

theorem app_ct {n : Nat} (ihF : CtF (PS pr ds) (PT s j pr ds) ds n) (ihA : CtA (PS pr ds) (PT s j pr ds) ds n) :
    CtA (PS pr ds) (PT s j pr ds) ds (n + 1) := by
  intro u u' vs vs' v hu hvs h
  cases hvs with
  | nil => rw [applyVal_nil] at h; cases h; exact ⟨u', ⟨1, by rw [applyVal_nil]⟩, hu⟩
  | cons ha has =>
    cases hu with
    | @pap f as as' _ has' e =>
      cases e
      simp only [applyVal] at h
      have hall := has'.append (.cons ha has)
      split at h
      · rename_i ar har
        have har' : (PT s j pr ds).arity? f = some ar := by rw [arity?_ct]; exact har
        split at h
        · rename_i hl
          cases h
          refine ⟨_, ⟨1, ?_⟩, .pap hall rfl⟩
          rw [LPure.VL.length hall] at hl
          simp only [applyVal, har', hl, ite_true]
        · rename_i hl
          obtain ⟨r, h1, h2⟩ := bind_eq_ok.mp h
          obtain ⟨r', ⟨m1, h3⟩, hr⟩ := ihF _ _ _ _ (hall.take ar) h1
          obtain ⟨v', ⟨m2, h4⟩, hv⟩ := ihA _ _ _ _ _ hr (hall.drop ar) h2
          refine ⟨v', ⟨max m1 m2 + 1, ?_⟩, hv⟩
          rw [LPure.VL.length hall] at hl
          simp only [applyVal, har', hl, ite_false]
          rw [callDecl_mono h3 (Nat.le_max_left ..)]
          exact applyVal_mono h4 (Nat.le_max_right ..)
      · cases h
    | _ => simp only [applyVal] at h; cases h

theorem let_ct {n : Nat} (ihF : CtF (PS pr ds) (PT s j pr ds) ds n) (ihA : CtA (PS pr ds) (PT s j pr ds) ds n) :
    CtL (PS pr ds) (PT s j pr ds) ds (n + 1) := by
  intro ρ ρ' e v hρ h
  cases e with
  | lit l => simp only [evalLet] at h; cases h; exact ⟨_, ⟨1, by simp only [evalLet]⟩, LPure.V.litVal l⟩
  | erased => simp only [evalLet] at h; cases h; exact ⟨_, ⟨1, by simp only [evalLet]⟩, .erased⟩
  | ctor i as _ =>
    simp only [evalLet, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    split at h2
    · rename_i hl
      cases h2
      obtain ⟨vs', h3, h4⟩ := hρ.args h1
      refine ⟨_, ⟨1, ?_⟩, .ctor h4⟩
      simp only [evalLet, argVals]
      rw [h3]
      have hl' : (vs'.length == i.size) = true := by rw [← LPure.VL.length h4]; exact hl
      simp only [bind, Res.bind, hl', ite_true]
    · cases h2
  | oproj i x _ =>
    simp only [evalLet] at h
    split at h
    · rename_i hx
      obtain ⟨u', h1, h2⟩ := hρ.find hx
      cases h2 with
      | ctor h3 =>
        obtain ⟨v', h4, h5⟩ := h3.get (ofOption_eq_ok h)
        refine ⟨v', ⟨1, ?_⟩, h5⟩
        simp only [evalLet, h1]
        exact ofOption_some h4
    · cases h
  | uproj i x _ =>
    simp only [evalLet] at h
    have hx : ρ.find? x ≠ none := fun e => by rw [e] at h; cases h
    obtain ⟨v', h1, h2⟩ := LPure.scalarAt_rel hρ hx h
    exact ⟨v', ⟨1, by simp only [evalLet]; exact h1⟩, h2⟩
  | sproj m o x _ =>
    simp only [evalLet] at h
    have hx : ρ.find? x ≠ none := fun e => by rw [e] at h; cases h
    obtain ⟨v', h1, h2⟩ := LPure.scalarAt_rel hρ hx h
    exact ⟨v', ⟨1, by simp only [evalLet]; exact h1⟩, h2⟩
  | fap f as _ =>
    simp only [evalLet, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', h3, h4⟩ := hρ.args h1
    obtain ⟨v', ⟨m, h5⟩, h6⟩ := ihF _ _ _ _ h4 h2
    exact ⟨v', ⟨m + 1, by simp only [evalLet, argVals]; rw [h3]; exact h5⟩, h6⟩
  | pap f as _ =>
    simp only [evalLet, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', h3, h4⟩ := hρ.args h1
    split at h2
    · rename_i ar har
      have har' : (PT s j pr ds).arity? f = some ar := by rw [arity?_ct]; exact har
      split at h2
      · rename_i hl
        cases h2
        refine ⟨_, ⟨1, ?_⟩, .pap h4 rfl⟩
        rw [LPure.VL.length h4] at hl
        simp only [evalLet, argVals]
        rw [h3]
        simp only [bind, Res.bind, har', hl, ite_true]
      · cases h2
    · cases h2
  | fvar x as =>
    simp only [evalLet, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', h3, h4⟩ := hρ.args h1
    split at h2
    · rename_i u hx
      obtain ⟨u', h5, h6⟩ := hρ.find hx
      obtain ⟨v', ⟨m, h7⟩, h8⟩ := ihA _ _ _ _ _ h6 h4 h2
      refine ⟨v', ⟨m + 1, ?_⟩, h8⟩
      simp only [evalLet, argVals]
      rw [h3]
      show (match ρ'.find? x with | some v => applyVal (PT s j pr ds) m v vs' | none => .stuck) = _
      rw [h5]
      exact h7
    · cases h2
  | _ => simp only [evalLet] at h; cases h

/-- What a call of a function of the program does. -/
theorem call_inv {n : Nat} {f : Name} {as : Array (Arg .impure)} {hh : _} {v : IVal} (h : evalLet (PS pr ds) n ρ (.fap f as hh) = .ok v) {e : Decl .impure} {b : C}
    (hf : codeOf ds f = some (e, b)) :
    ∃ vs, as.toList.mapM (argVal ρ) = .ok vs ∧ (declParams e).length = vs.length ∧ evalCode (PS pr ds) n (bindParams [] (declParams e) vs) b = .ok v := by
  obtain ⟨m, rfl⟩ := Cut.fuel_of_call h
  simp only [evalLet, argVals] at h
  obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
  obtain ⟨e', he, h3⟩ := Option.bind_eq_some_iff.1 hf
  have hb : e' = e ∧ e.value = .code b := by
    split at h3
    · rename_i b' hb; cases h3; exact ⟨rfl, hb⟩
    · cases h3
  obtain ⟨rfl, hb⟩ := hb
  have hd : (PS pr ds).decl? f = some e' := he
  simp only [callDecl, hd, hb] at h2
  split at h2
  · rename_i hl
    exact ⟨vs, h1, by simpa [declParams] using hl, evalCode_mono h2 (by omega)⟩
  · cases h2

theorem scalar_bound {x y : FVarId} {i : Nat} {ρ1 : IEnv} (h : setScalar ρ x y i = .ok ρ1) : ρ.find? x ≠ none ∧ ρ.find? y ≠ none := by
  unfold setScalar at h
  split at h
  · rename_i ex ey
    simp [ex, ey]
  · cases h

theorem code_ct {n : Nat} (ihC : CtC (PS pr ds) (PT s j pr ds) ds n) (ihL : CtL (PS pr ds) (PT s j pr ds) ds n) :
    CtC (PS pr ds) (PT s j pr ds) ds (n + 1) := by
  intro o rj ρ ρ' c v hi hf hρ h
  cases c with
  | «let» d k =>
    simp only [evalCode] at h
    obtain ⟨u, h1, h2⟩ := bind_eq_ok.mp h
    simp only [ctC]
    split
    · -- a call in tail position: the jump runs the code of the function
      rename_i i as ht
      unfold tailAt at ht
      split at ht
      · rename_i f i' m g as' hh hv
        split at ht
        · rename_i hc
          cases ht
          obtain ⟨hc, hft⟩ := Bool.and_eq_true_iff.1 hc
          obtain ⟨hg, hr⟩ := Bool.and_eq_true_iff.1 hc
          obtain rfl := beq_iff_eq.1 hg
          obtain rfl := ret_val hi hr h2
          obtain ⟨env, e, b, he, hgd, hcp, hj⟩ := hf _ _ _ rfl
          rw [hv] at h1
          obtain ⟨vs, h3, hl, h4⟩ := call_inv h1 he
          obtain ⟨vs', h5, h6⟩ := hρ.args h3
          have hl' := hl.trans (LPure.VL.length h6)
          obtain ⟨ρ₂, r1, r2⟩ := run_jump (P := PT s j pr ds) (ps := e.params.toList) hgd hcp h5 hft (by simpa [declParams] using hl')
          have hu : Up ds (bindParams [] (declParams e) vs) ρ₂ := .of fun x u hx => by
            unfold bindParams at hx
            rw [List.append_nil] at hx
            have hz := LPure.zip_rev_rel (ps := declParams e) h6 x
            rw [hx] at hz
            generalize hx' : IEnv.find? ((declParams e).zip vs').reverse x = a' at hz
            cases hz with
            | some hv => exact ⟨_, r2 x _ hx', hv⟩
          obtain ⟨v', h7, h8⟩ := ihC none List.nil _ _ _ _ (Inv.nil _) (InvF.none _) hu h4
          exact ⟨v', T.jmp hj (mapM_get h5 hft).1 (keepL_length _ _ _ hl') (r1 _ _ h7), h8⟩
        · cases ht
      · cases ht
    · obtain ⟨u', h3, h4⟩ := ihL _ _ _ _ hρ h1
      obtain ⟨v', h5, h6⟩ := ihC _ _ _ _ _ _ (hi.cons d.fvarId u) (hf.cons d.fvarId u') (hρ.cons h4) h2
      exact ⟨v', T.let h3 h5, h6⟩
  | jp d k =>
    obtain ⟨x, nm, ps, t, b⟩ := d
    simp only [evalCode] at h
    obtain ⟨v', h1, h2⟩ := ihC (o.drop [x]) _ _ _ _ _ (hi.jp x ρ _ b) (hf.cons x _)
      (hρ.cons (LPure.V.jp (G := fun x => ρ.find? x = none) hρ ⟨fun _ => Iff.rfl, o, rj, hi, hf, rfl⟩)) h
    exact ⟨v', by simp only [ctC]; exact T.jp h1, h2⟩
  | jmp i as =>
    simp only [evalCode, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', h3, h4⟩ := hρ.args h1
    split at h2
    · rename_i ρj ps b hj
      split at h2
      · rename_i hl
        obtain ⟨u', h5, h6⟩ := hρ.find hj
        cases h6 with
        | jp hE hJ =>
          obtain ⟨hG, o', rj', hi', hf', rfl⟩ := hJ
          have hE' : Up ds ρj _ := .of fun x u e => EnvV.find_some hE (fun g => by rw [(hG x).1 g] at e; cases e) e
          obtain ⟨v', h7, h8⟩ := ihC _ _ _ _ _ _ (hi'.bind ps vs) (hf'.bind ps vs') (hE'.bind h4) h2
          exact ⟨v', by simp only [ctC]; exact T.jmp h5 h3 ((eq_of_beq hl).trans (LPure.VL.length h4)) h7, h8⟩
      · cases h2
    · cases h2
  | cases cs =>
    obtain ⟨tn, rt, z, alts⟩ := cs
    obtain ⟨l⟩ := alts
    simp only [evalCode] at h
    split at h
    · rename_i t ht
      obtain ⟨u, hz, ht⟩ := Option.bind_eq_some_iff.mp ht
      split at h
      · rename_i code ha
        obtain ⟨u', h2, h3⟩ := hρ.find hz
        obtain ⟨v', h4, h5⟩ := ihC _ _ _ _ _ _ hi hf hρ h
        have ha' : altForTag (ctAl o rj l) t = some (ctC o rj code) := by rw [altForTag_ct]; exact congrArg _ ha
        exact ⟨v', by simp only [ctC, ctAs]; exact T.cases h2 (h3.tagOf.trans ht) ha' h4, h5⟩
      · cases h
    · cases h
  | «return» x =>
    rw [evalCode_return] at h
    obtain ⟨v', h1, h2⟩ := hρ.find (ofOption_eq_ok h)
    exact ⟨v', by simp only [ctC]; exact T.return h1, h2⟩
  | uset x i y k hh =>
    simp only [evalCode] at h
    obtain ⟨ρ1, h1, h2⟩ := bind_eq_ok.mp h
    have hb := scalar_bound h1
    obtain ⟨ρ1', u, u', h3, h4, rfl, rfl⟩ := LPure.setScalar_rel hρ hb.1 hb.2 h1
    obtain ⟨v', ⟨m, h5⟩, h6⟩ := ihC _ _ _ _ _ _ (hi.cons x u) (hf.cons x u') (hρ.cons h4) h2
    exact ⟨v', by simp only [ctC]; exact ⟨m + 1, by simp only [evalCode]; rw [h3]; exact h5⟩, h6⟩
  | sset x i off y ty k hh =>
    simp only [evalCode] at h
    obtain ⟨ρ1, h1, h2⟩ := bind_eq_ok.mp h
    have hb := scalar_bound h1
    obtain ⟨ρ1', u, u', h3, h4, rfl, rfl⟩ := LPure.setScalar_rel hρ hb.1 hb.2 h1
    obtain ⟨v', ⟨m, h5⟩, h6⟩ := ihC _ _ _ _ _ _ (hi.cons x u) (hf.cons x u') (hρ.cons h4) h2
    exact ⟨v', by simp only [ctC]; exact ⟨m + 1, by simp only [evalCode]; rw [h3]; exact h5⟩, h6⟩
  | _ => simp only [evalCode] at h; cases h

/-- The five statements together. -/
theorem ct_allP (hpr : NumPrims pr) : ∀ n, CtP (PS pr ds) (PT s j pr ds) ds j n ∧ CtC (PS pr ds) (PT s j pr ds) ds n ∧ CtL (PS pr ds) (PT s j pr ds) ds n ∧
    CtF (PS pr ds) (PT s j pr ds) ds n ∧ CtA (PS pr ds) (PT s j pr ds) ds n
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp only [evalCode] at h; cases h
    · intro _ _ _ _ _ _ _ _ _ h; simp only [evalCode] at h; cases h
    · intro _ _ _ _ _ h; simp only [evalLet] at h; cases h
    · intro _ _ _ _ _ h; simp only [callDecl] at h; cases h
    · intro _ _ _ _ _ _ _ h; simp only [applyVal] at h; cases h
  | n + 1 => by
    obtain ⟨h0, h1, h2, h3, h4⟩ := ct_allP hpr n
    exact ⟨put_ct h1 (code_ct h1 h2) h2 h0, code_ct h1 h2, let_ct h3 h4, call_ct hpr h1 h0, app_ct h3 h4⟩

/-- **The simulation** at every fuel, for every selection. -/
theorem ct_all (hpr : NumPrims pr) : ∀ n, CtC (PS pr ds) (PT s j pr ds) ds n ∧ CtL (PS pr ds) (PT s j pr ds) ds n ∧ CtF (PS pr ds) (PT s j pr ds) ds n ∧
    CtA (PS pr ds) (PT s j pr ds) ds n := fun n => (ct_allP hpr n).2

/-- The value of a declaration without parameters. -/
theorem evalDecl_ct (hpr : NumPrims pr) {k : Nat} {f : Name} {v : IVal} (h : evalDecl (PS pr ds) k f = .ok v) :
    ∃ m v', evalDecl (PT s j pr ds) m f = .ok v' ∧ W ds v v' := by
  unfold evalDecl at h
  split at h
  · rename_i d hd
    have hd' : (PT s j pr ds).decl? f = some (ctDecl s j ds d) := by rw [decl?_ct, hd]; rfl
    split at h
    · rename_i b hb
      have hb' : (ctDecl s j ds d).value = .code (ctBody ds j (declParams d) d.type (s d.name) b) := by simp [ctDecl, hb]
      have hp : (ctDecl s j ds d).params = d.params := rfl
      split at h
      · rename_i he
        obtain ⟨v', ⟨m, h1⟩, h2⟩ := body_ct (ps := declParams d) (ty := d.type) (f := s d.name) (ct_allP (s := s) (j := j) hpr k).2.1 (ct_allP hpr k).1 (LPure.VL.nil (pp := eqP) (J := JT ds))
          (by simpa [declParams] using he) (by rw [bindParams_nil']; exact h)
        rw [bindParams_nil'] at h1
        exact ⟨m, v', by simp only [evalDecl, hd', hb', hp, he, ite_true]; exact h1, h2⟩
      · rename_i he
        cases h
        exact ⟨1, _, by simp only [evalDecl, hd', hb', hp]; rw [ite_eq_right he], .pap .nil rfl⟩
    · cases h
  · cases h

end Middle.Inline.Hyd.Contify
