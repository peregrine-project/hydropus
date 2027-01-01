import PureVeir.Proof.RcFront.Prog
import Middle.RouteRR.Rc0.Fast

/-!
# Every variable bound once

The specialiser gives functions with a parameter that the body binds again (`v_quicksort`: the parameter
`_pb.3` and `let _pb.3 := pap passB.fix.0`). This is shadowing, not a second binding in a disjoint branch
(`dsynB` accepts that already: it looks at the variables in scope only). So the program is renamed.

* `renDecl`: the pass: every parameter, `let` variable and join point gets a new name, numbered from 0 in
  each declaration.
* `alphaD d d'`: a computed check that `d'` is `d` up to the names of its variables. The pass is not trusted:
  `renP` compares its output with its input.
* `callDecl_alpha`: **programs that are equal up to the names of the variables return the same numbers**, with
  the same fuel.
* `renP root ds`: the renamed program, if the comparison succeeds and `ds` calls no builtin outside
  `natPrimsC`; `ds` otherwise. `srcRC e root ds`: `ds` if it passes `rcCheckB`, else `renP root ds`.
* `callDecl_srcRC`: the number that the front's run of `ds` returns is returned by `srcRC e root ds`, if that
  program passes `rcCheckB`.
-/

namespace Middle.RouteRR.Rc0

open Lean Lean.Compiler.LCNF PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.RcFront

/-! ## The pass -/

/-- A renaming: the innermost binding first. -/
abbrev Ren := List (FVarId × FVarId)

/-- The `n`-th new variable. -/
def nv (n : Nat) : FVarId := ⟨.num `rcRen n⟩

def renV (σ : Ren) (x : FVarId) : FVarId :=
  match σ.find? (·.1 == x) with
  | some p => p.2
  | none => x

def renA (σ : Ren) : Arg .impure → Arg .impure
  | .fvar x => .fvar (renV σ x)
  | a => a

def renL (σ : Ren) : LetValue .impure → LetValue .impure
  | .fap f args h => .fap f (args.map (renA σ)) h
  | .pap f args h => .pap f (args.map (renA σ)) h
  | .ctor c args h => .ctor c (args.map (renA σ)) h
  | .fvar f args => .fvar (renV σ f) (args.map (renA σ))
  | .oproj i x h => .oproj i (renV σ x) h
  | .uproj i x h => .uproj i (renV σ x) h
  | .sproj m o x h => .sproj m o (renV σ x) h
  | v => v

/-- New names for parameters: the parameters, the renaming and the next number. -/
def renPs (σ : Ren) (n : Nat) : List (Param .impure) → List (Param .impure) × Ren × Nat
  | [] => ([], σ, n)
  | p :: ps =>
    let r := renPs ((p.fvarId, nv n) :: σ) (n + 1) ps
    ({ p with fvarId := nv n } :: r.1, r.2)

mutual
/-- The pass on code, from the number `n`; it returns the next number. -/
def renC (σ : Ren) (n : Nat) : Code .impure → Code .impure × Nat
  | .let d k =>
    let r := renC ((d.fvarId, nv n) :: σ) (n + 1) k
    (.let { d with fvarId := nv n, value := renL σ d.value } r.1, r.2)
  | .jp (.mk x b ps t v) k =>
    let q := renPs σ (n + 1) ps.toList
    let v' := renC q.2.1 q.2.2 v
    let r := renC ((x, nv n) :: σ) v'.2 k
    (.jp (.mk (nv n) b q.1.toArray t v'.1) r.1, r.2)
  | .jmp j args => (.jmp (renV σ j) (args.map (renA σ)), n)
  | .cases (.mk tn rt d alts) =>
    let r := renAs σ n alts
    (.cases (.mk tn rt (renV σ d) r.1), r.2)
  | .return x => (.return (renV σ x), n)
  | c => (c, n)

def renAs (σ : Ren) (n : Nat) : Array (Alt .impure) → Array (Alt .impure) × Nat
  | ⟨l⟩ => let r := renAl σ n l; (⟨r.1⟩, r.2)

def renAl (σ : Ren) (n : Nat) : List (Alt .impure) → List (Alt .impure) × Nat
  | [] => ([], n)
  | a :: l =>
    let a' := renAlt σ n a
    let r := renAl σ a'.2 l
    (a'.1 :: r.1, r.2)

def renAlt (σ : Ren) (n : Nat) : Alt .impure → Alt .impure × Nat
  | .alt c ps k h => (.alt c ps k h, n)
  | .ctorAlt i k h => let r := renC σ n k; (.ctorAlt i r.1 h, r.2)
  | .default k => let r := renC σ n k; (.default r.1, r.2)
end

/-- **The pass on a declaration.** -/
def renDecl (d : Decl .impure) : Decl .impure :=
  match d.value with
  | .code b =>
    let q := renPs [] 0 d.params.toList
    { d with params := q.1.toArray, value := .code (renC q.2.1 q.2.2 b).1 }
  | .extern _ => d

/-! ## Equality up to the names of the variables -/

/-- `x` and `y` are bound by the same binder: the innermost pair with one of them has both. -/
def relV : Ren → FVarId → FVarId → Bool
  | [], _, _ => false
  | (a, b) :: σ, x, y => if a == x then b == y else !(b == y) && relV σ x y

def alphaA (σ : Ren) : Arg .impure → Arg .impure → Bool
  | .fvar x, .fvar y => relV σ x y
  | .erased, .erased => true
  | .type _ _, .type _ _ => true
  | _, _ => false

def alphaAs (σ : Ren) : List (Arg .impure) → List (Arg .impure) → Bool
  | [], [] => true
  | a :: l, a' :: l' => alphaA σ a a' && alphaAs σ l l'
  | _, _ => false

def litB : LitValue → LitValue → Bool
  | .nat n, .nat m => n == m
  | .str s, .str t => s == t
  | .uint8 v, .uint8 w => v == w
  | .uint16 v, .uint16 w => v == w
  | .uint32 v, .uint32 w => v == w
  | .uint64 v, .uint64 w => v == w
  | .usize v, .usize w => v == w
  | _, _ => false

theorem litB_eq {l l' : LitValue} (h : litB l l' = true) : l = l' := by
  cases l <;> cases l' <;> simp_all [litB]

def ciB (i i' : CtorInfo) : Bool :=
  i.name == i'.name && i.cidx == i'.cidx && i.size == i'.size && i.usize == i'.usize && i.ssize == i'.ssize

theorem ciB_eq {i i' : CtorInfo} (h : ciB i i' = true) : i = i' := by
  cases i; cases i'; simp_all [ciB]

/-- `let` values up to names; scalar projections and memory operations are not in the domain. -/
def alphaL (σ : Ren) : LetValue .impure → LetValue .impure → Bool
  | .lit l, .lit l' => litB l l'
  | .erased, .erased => true
  | .ctor i as _, .ctor i' as' _ => ciB i i' && alphaAs σ as.toList as'.toList
  | .oproj i x _, .oproj i' x' _ => i == i' && relV σ x x'
  | .fap f as _, .fap f' as' _ => f == f' && alphaAs σ as.toList as'.toList
  | .pap f as _, .pap f' as' _ => f == f' && alphaAs σ as.toList as'.toList
  | .fvar f as, .fvar f' as' => relV σ f f' && alphaAs σ as.toList as'.toList
  | _, _ => false

/-- The pairs of the parameters, the last one innermost (as `bindParams`). -/
def pairs (σ : Ren) (ps ps' : List FVarId) : Ren := (ps.zip ps').reverse ++ σ

mutual
/-- **Code up to the names of its variables.** -/
def alphaC (σ : Ren) : Code .impure → Code .impure → Bool
  | .let d k, c' => match c' with
    | .let d' k' => alphaL σ d.value d'.value && alphaC ((d.fvarId, d'.fvarId) :: σ) k k'
    | _ => false
  | .jp (.mk x _ ps _ v) k, c' => match c' with
    | .jp (.mk x' _ ps' _ v') k' => ps.size == ps'.size &&
        alphaC (pairs σ (ps.toList.map (·.fvarId)) (ps'.toList.map (·.fvarId))) v v' &&
        alphaC ((x, x') :: σ) k k'
    | _ => false
  | .jmp j as, c' => match c' with
    | .jmp j' as' => relV σ j j' && alphaAs σ as.toList as'.toList
    | _ => false
  | .cases (.mk _ _ d alts), c' => match c' with
    | .cases (.mk _ _ d' alts') => relV σ d d' && alphaAr σ alts alts'.toList
    | _ => false
  | .return x, c' => match c' with
    | .return x' => relV σ x x'
    | _ => false
  | _, _ => false

def alphaAr (σ : Ren) : Array (Alt .impure) → List (Alt .impure) → Bool
  | ⟨l⟩, l' => alphaAl σ l l'

def alphaAl (σ : Ren) : List (Alt .impure) → List (Alt .impure) → Bool
  | [], l' => match l' with
    | [] => true
    | _ => false
  | a :: l, l' => match l' with
    | a' :: l' => alphaAlt σ a a' && alphaAl σ l l'
    | [] => false

def alphaAlt (σ : Ren) : Alt .impure → Alt .impure → Bool
  | .ctorAlt i k _, a' => match a' with
    | .ctorAlt i' k' _ => i.cidx == i'.cidx && alphaC σ k k'
    | _ => false
  | .default k, a' => match a' with
    | .default k' => alphaC σ k k'
    | _ => false
  | .alt _ _ _ _, _ => false
end

/-- **Declarations up to the names of their variables.** -/
def alphaD (d d' : Decl .impure) : Bool :=
  d.name == d'.name && d.params.size == d'.params.size &&
  match d.value, d'.value with
  | .code b, .code b' => alphaC (pairs [] (declParams d) (declParams d')) b b'
  | .extern _, .extern _ => true
  | _, _ => false

/-- Lists of declarations up to the names of their variables. -/
def alphaDs : List (Decl .impure) → List (Decl .impure) → Bool
  | [], [] => true
  | d :: ds, d' :: ds' => alphaD d d' && alphaDs ds ds'
  | _, _ => false

/-! ## The relation of values -/

/-- Values up to the names of the variables in the code of their join points. -/
inductive AR : IVal → IVal → Prop
  | num (n : Nat) : AR (.num n) (.num n)
  | str (s : String) : AR (.str s) (.str s)
  | erased : AR .erased .erased
  | ctor (ci : CtorInfo) (os os' : List IVal) (sc : List (Nat × Nat)) :
      ListRel AR os os' → AR (.ctor ci os sc) (.ctor ci os' sc)
  | pap (f : Name) (us us' : List IVal) : ListRel AR us us' → AR (.pap f us) (.pap f us')
  | jp (σ : Ren) (ρ ρ' : List (FVarId × IVal)) (ps ps' : List FVarId) (c c' : Code .impure)
      (g : FVarId → FVarId → IVal) : ps.length = ps'.length → alphaC (pairs σ ps ps') c c' = true →
      (∀ x y v, relV σ x y = true → IEnv.find? ρ x = some v → IEnv.find? ρ' y = some (g x y)) →
      (∀ x y v, relV σ x y = true → IEnv.find? ρ x = some v → AR v (g x y)) →
      AR (.jp ρ ps c) (.jp ρ' ps' c')

/-- Environments along a renaming. -/
def EA (σ : Ren) (ρ ρ' : IEnv) : Prop :=
  ∀ x y v, relV σ x y = true → ρ.find? x = some v → ∃ v', ρ'.find? y = some v' ∧ AR v v'

variable {σ : Ren} {ρ ρ' : IEnv}

theorem EA.nil : EA [] [] [] := fun _ _ _ h => by simp [relV] at h

theorem EA.insert (h : EA σ ρ ρ') {a b : FVarId} {v v' : IVal} (hv : AR v v') :
    EA ((a, b) :: σ) ((a, v) :: ρ) ((b, v') :: ρ') := by
  intro x y u hr hu
  rw [IEnv.find?_cons] at hu ⊢
  simp only [relV] at hr
  cases hax : a == x with
  | true => rw [hax] at hr hu; simp only [ite_true] at hr; rw [hr]; cases hu; exact ⟨v', rfl, hv⟩
  | false =>
    rw [hax] at hr hu
    simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.not_eq_true'] at hr
    rw [hr.1]
    exact h x y u hr.2 hu

theorem EA.params : ∀ {ps ps' : List FVarId} {vs vs' : List IVal} {σ : Ren} {ρ ρ' : IEnv}, EA σ ρ ρ' →
    ps.length = ps'.length → ps.length = vs.length → ListRel AR vs vs' →
    EA (pairs σ ps ps') (bindParams ρ ps vs) (bindParams ρ' ps' vs')
  | [], [], _, _, _, _, _, h, _, _, _ => by simpa [bindParams, pairs] using h
  | [], _ :: _, _, _, _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _, _ :: _, _, _, _, _, _, _, _, hv, .nil => by simp at hv
  | p :: ps, p' :: ps', _, _, σ, _, _, h, hl, hv, .cons h1 h2 => by
    rw [RcMain.bindParams_cons, RcMain.bindParams_cons]
    have e : pairs σ (p :: ps) (p' :: ps') = pairs ((p, p') :: σ) ps ps' := by simp [pairs]
    rw [e]
    exact EA.params (h.insert h1) (by simpa using hl) (by simpa using hv) h2

theorem EA.jp (h : EA σ ρ ρ') {ps ps' : List FVarId} {c c' : Code .impure} (hl : ps.length = ps'.length)
    (hc : alphaC (pairs σ ps ps') c c' = true) : AR (.jp ρ ps c) (.jp ρ' ps' c') := by
  refine .jp σ ρ ρ' ps ps' c c' (fun _ y => (IEnv.find? ρ' y).getD .erased) hl hc
    (fun x y v hr hv => ?_) (fun x y v hr hv => ?_)
  · obtain ⟨v', h1, -⟩ := h x y v hr hv
    rw [h1]; rfl
  · obtain ⟨v', h1, h2⟩ := h x y v hr hv
    rw [h1]; exact h2

theorem ar_len {l l' : List IVal} (h : ListRel AR l l') : l'.length = l.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem ar_app {l l' m m' : List IVal} (h : ListRel AR l l') (hm : ListRel AR m m') :
    ListRel AR (l ++ m) (l' ++ m') := by
  induction h with
  | nil => exact hm
  | cons hv _ ih => exact .cons hv ih

theorem ar_take {l l' : List IVal} (h : ListRel AR l l') : ∀ k, ListRel AR (l.take k) (l'.take k) := by
  induction h with
  | nil => intro k; simp; exact .nil
  | cons hv _ ih => intro k; cases k with
    | zero => exact .nil
    | succ k => exact .cons hv (ih k)

theorem ar_drop {l l' : List IVal} (h : ListRel AR l l') : ∀ k, ListRel AR (l.drop k) (l'.drop k) := by
  induction h with
  | nil => intro k; simp; exact .nil
  | cons hv hl ih => intro k; cases k with
    | zero => exact .cons hv hl
    | succ k => exact ih k

theorem ar_at {l l' : List IVal} (h : ListRel AR l l') :
    ∀ {i : Nat} {v : IVal}, l[i]? = some v → ∃ v', l'[i]? = some v' ∧ AR v v' := by
  induction h with
  | nil => intro i v hi; simp at hi
  | cons hv _ ih => intro i v hi; cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hv⟩
    | succ i => simpa using ih (by simpa using hi)

theorem ar_nums {l l' : List IVal} (h : ListRel AR l l') : (∀ v ∈ l, ∃ n, v = .num n) → l' = l := by
  induction h with
  | nil => intro _; rfl
  | cons hv _ ih =>
    intro hn
    obtain ⟨n, rfl⟩ := hn _ List.mem_cons_self
    cases hv
    rw [ih fun v hv => hn v (List.mem_cons_of_mem _ hv)]

theorem tagOf_ar {v v' : IVal} (h : AR v v') : tagOf v' = tagOf v := by cases h <;> rfl

/-! ## Arguments and alternatives -/

theorem argVals_alpha (h : EA σ ρ ρ') {args args' : Array (Arg .impure)}
    (ha : alphaAs σ args.toList args'.toList = true) {vs : List IVal} (hv : argVals ρ args = .ok vs) :
    ∃ vs', argVals ρ' args' = .ok vs' ∧ ListRel AR vs vs' := by
  unfold argVals at hv ⊢
  generalize args.toList = l at hv ha
  generalize args'.toList = l' at ha
  induction l generalizing vs l' with
  | nil =>
    cases l' with
    | nil => rw [List.mapM_nil] at hv ⊢; cases hv; exact ⟨[], rfl, .nil⟩
    | cons _ _ => simp [alphaAs] at ha
  | cons a l ih =>
    cases l' with
    | nil => simp [alphaAs] at ha
    | cons a' l' =>
      simp only [alphaAs, Bool.and_eq_true] at ha
      rw [List.mapM_cons] at hv
      obtain ⟨v, hv1, hv2⟩ := RCPass.Res.bind_eq_ok' hv
      obtain ⟨vs1, hv3, hv4⟩ := RCPass.Res.bind_eq_ok' hv2
      cases hv4
      obtain ⟨vs', h1, h2⟩ := ih hv3 l' ha.2
      have key : ∃ v', argVal ρ' a' = .ok v' ∧ AR v v' := by
        cases a with
        | fvar x =>
          cases a' with
          | fvar y =>
            simp only [argVal] at hv1
            cases hx : IEnv.find? ρ x with
            | none => rw [hx] at hv1; cases hv1
            | some u =>
              rw [hx] at hv1; cases hv1
              obtain ⟨v', h1, h2⟩ := h x y _ ha.1 hx
              exact ⟨v', by simp only [argVal, h1]; rfl, h2⟩
          | erased => simp [alphaA] at ha
          | type _ => simp [alphaA] at ha
        | erased => cases hv1; cases a' with
          | fvar y => simp [alphaA] at ha
          | erased => exact ⟨.erased, rfl, .erased⟩
          | type _ => exact ⟨.erased, rfl, .erased⟩
        | type t => cases hv1; cases a' with
          | fvar y => simp [alphaA] at ha
          | erased => exact ⟨.erased, rfl, .erased⟩
          | type _ => exact ⟨.erased, rfl, .erased⟩
      obtain ⟨v', h3, h4⟩ := key
      refine ⟨v' :: vs', ?_, .cons h4 h2⟩
      rw [List.mapM_cons, h3, Res.bind_ok, h1, Res.bind_ok]; rfl

theorem alphaAlt_inv {a a' : Alt .impure} (h : alphaAlt σ a a' = true) :
    (∃ i k h0 i' k' h0', a = .ctorAlt i k h0 ∧ a' = .ctorAlt i' k' h0' ∧ i.cidx = i'.cidx ∧
      alphaC σ k k' = true) ∨
    ∃ k k', a = .default k ∧ a' = .default k' ∧ alphaC σ k k' = true := by
  cases a with
  | alt _ _ _ h0 => cases h0
  | ctorAlt i k h0 =>
    cases a' with
    | alt _ _ _ h0 => cases h0
    | ctorAlt i' k' h0' =>
      rw [alphaAlt] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .inl ⟨i, k, h0, i', k', h0', rfl, rfl, h.1, h.2⟩
    | default _ => simp [alphaAlt] at h
  | default k =>
    cases a' with
    | alt _ _ _ h0 => cases h0
    | ctorAlt _ _ _ => simp [alphaAlt] at h
    | default k' => rw [alphaAlt] at h; exact .inr ⟨k, k', rfl, rfl, h⟩

/-- The alternative of a tag, up to names. -/
theorem altForTag_alpha {t : Nat} {l l' : List (Alt .impure)} {c : Code .impure}
    (h : alphaAl σ l l' = true) (hc : altForTag l t = some c) :
    ∃ c', altForTag l' t = some c' ∧ alphaC σ c c' = true := by
  let F : Alt .impure → Option (Code .impure) := fun
    | .ctorAlt i code _ => if i.cidx == t then some code else none
    | _ => none
  let D : Alt .impure → Option (Code .impure) := fun
    | .default code => some code
    | _ => none
  have key : ∀ (G : Alt .impure → Option (Code .impure)),
      (∀ a a', alphaAlt σ a a' = true → (G a = none ∧ G a' = none) ∨
        ∃ c c', G a = some c ∧ G a' = some c' ∧ alphaC σ c c' = true) →
      ∀ l l', alphaAl σ l l' = true → (l.findSome? G = none ∧ l'.findSome? G = none) ∨
        ∃ c c', l.findSome? G = some c ∧ l'.findSome? G = some c' ∧ alphaC σ c c' = true := by
    intro G hG l
    induction l with
    | nil => intro l' h; cases l' with
      | nil => exact .inl ⟨rfl, rfl⟩
      | cons _ _ => simp [alphaAl] at h
    | cons a l ih => intro l' h; cases l' with
      | nil => simp [alphaAl] at h
      | cons a' l' =>
        simp only [alphaAl, Bool.and_eq_true] at h
        rw [List.findSome?_cons, List.findSome?_cons]
        rcases hG a a' h.1 with ⟨h1, h2⟩ | ⟨c, c', h1, h2, h3⟩
        · rw [h1, h2]; exact ih l' h.2
        · rw [h1, h2]; exact .inr ⟨c, c', rfl, rfl, h3⟩
  have hF := key F (fun a a' h => by
    rcases alphaAlt_inv h with ⟨i, k, h0, i', k', h0', rfl, rfl, h1, h2⟩ | ⟨k, k', rfl, rfl, h2⟩
    · simp only [F, h1]
      split
      · exact .inr ⟨_, _, rfl, rfl, h2⟩
      · exact .inl ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩) l l' h
  have hD := key D (fun a a' h => by
    rcases alphaAlt_inv h with ⟨i, k, h0, i', k', h0', rfl, rfl, h1, h2⟩ | ⟨k, k', rfl, rfl, h2⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨_, _, rfl, rfl, h2⟩) l l' h
  change (l.findSome? F).orElse (fun _ => l.findSome? D) = some c at hc
  change ∃ c', (l'.findSome? F).orElse (fun _ => l'.findSome? D) = some c' ∧ _
  rcases hF with ⟨h1, h2⟩ | ⟨c1, c1', h1, h2, h3⟩
  · rw [h1] at hc
    rw [h2]
    rcases hD with ⟨h4, -⟩ | ⟨c1, c1', h4, h5, h6⟩
    · rw [h4] at hc; cases hc
    · rw [h4] at hc; cases hc; exact ⟨c1', h5, h6⟩
  · rw [h1] at hc; cases hc
    rw [h2]; exact ⟨c1', rfl, h3⟩

/-! ## The simulation -/

/-- Two programs with the same builtins whose declarations are equal up to names. -/
structure AlphaP (P P' : IProg) : Prop where
  prim : P'.prim? = P.prim?
  none : ∀ f, P.decl? f = none → P'.decl? f = none
  some : ∀ f d, P.decl? f = some d → ∃ d', P'.decl? f = some d' ∧ alphaD d d' = true

theorem AlphaP.arity {P P' : IProg} (h : AlphaP P P') (f : Name) : P'.arity? f = P.arity? f := by
  unfold IProg.arity?
  cases hd : P.decl? f with
  | none => rw [h.none f hd, h.prim]
  | some d =>
    obtain ⟨d', h1, h2⟩ := h.some f d hd
    rw [h1]
    simp only [alphaD, Bool.and_eq_true, beq_iff_eq] at h2
    simp only [h2.1.2]

theorem alpha_aux {P P' : IProg} (hP : AlphaP P P') (hnum : PrimNum P) : ∀ n,
    (∀ σ ρ ρ' c c' v, EA σ ρ ρ' → alphaC σ c c' = true → evalCode P n ρ c = .ok v →
      ∃ v', evalCode P' n ρ' c' = .ok v' ∧ AR v v') ∧
    (∀ σ ρ ρ' l l' v, EA σ ρ ρ' → alphaL σ l l' = true → evalLet P n ρ l = .ok v →
      ∃ v', evalLet P' n ρ' l' = .ok v' ∧ AR v v') ∧
    (∀ f vs vs' v, ListRel AR vs vs' → callDecl P n f vs = .ok v →
      ∃ v', callDecl P' n f vs' = .ok v' ∧ AR v v') ∧
    (∀ u u' vs vs' v, AR u u' → ListRel AR vs vs' → applyVal P n u vs = .ok v →
      ∃ v', applyVal P' n u' vs' = .ok v' ∧ AR v v') := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ h; simp [evalCode] at h
    · intro _ _ _ _ _ _ _ _ h; simp [evalLet] at h
    · intro _ _ _ _ _ h; simp [callDecl] at h
    · intro _ _ _ _ _ _ _ h; simp [applyVal] at h
  | succ n ih =>
    obtain ⟨ihC, ihL, ihD, ihA⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro σ ρ ρ' c c' v hE hc h
      cases c with
      | «let» d k =>
        cases c' <;> simp only [alphaC, Bool.and_eq_true, Bool.false_eq_true] at hc
        rename_i d' k'
        rw [evalCode_let] at h
        obtain ⟨a, ha, hk⟩ := RCPass.Res.bind_eq_ok' h
        obtain ⟨a', h1, h2⟩ := ihL σ ρ ρ' _ _ _ hE hc.1 ha
        rw [evalCode_let, h1, Res.bind_ok]
        exact ihC _ _ _ k k' v (hE.insert h2) hc.2 hk
      | jp d k =>
        obtain ⟨x, b, ps, t, w⟩ := d
        cases c' <;> try simp only [alphaC, Bool.false_eq_true] at hc
        rename_i d' k'
        obtain ⟨x', b', ps', t', w'⟩ := d'
        simp only [alphaC, Bool.and_eq_true, beq_iff_eq] at hc
        rw [evalCode_jp] at h ⊢
        exact ihC _ _ _ k k' v (hE.insert (hE.jp (by simp [jpParams, FunDecl.params, hc.1.1]) hc.1.2)) hc.2 h
      | jmp j args =>
        cases c' <;> simp only [alphaC, Bool.and_eq_true, Bool.false_eq_true] at hc
        rename_i j' args'
        rw [evalCode_jmp] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        obtain ⟨vs', h1, h2⟩ := argVals_alpha hE hc.2 hvs
        rw [evalCode_jmp, h1, Res.bind_ok]
        cases hj : IEnv.find? ρ j with
        | none => rw [hj] at hb; cases hb
        | some w =>
          obtain ⟨w', hw1, hw2⟩ := hE j j' w hc.1 hj
          rw [hj] at hb
          rw [hw1]
          cases hw2 with
          | jp σ1 ρ1 ρ1' ps ps' c c' g hl hc' hg1 hg2 =>
            simp only at hb ⊢
            split at hb
            · rename_i hl'
              rw [ite_eq_left (by rw [ar_len h2, ← hl]; exact hl')]
              have hE' : EA σ1 ρ1 ρ1' := fun x y v hr hx => ⟨g x y, hg1 x y v hr hx, hg2 x y v hr hx⟩
              exact ihC _ _ _ c c' v (hE'.params hl (by simpa using hl') h2) hc' hb
            · cases hb
          | _ => cases hb
      | cases cs =>
        obtain ⟨tn, rt, x, alts⟩ := cs
        cases c' <;> try simp only [alphaC, Bool.false_eq_true] at hc
        rename_i cs'
        obtain ⟨tn', rt', x', alts'⟩ := cs'
        obtain ⟨l⟩ := alts
        simp only [alphaC, alphaAr, Bool.and_eq_true] at hc
        rw [evalCode_cases] at h ⊢
        simp only [Cases.discr, Cases.alts] at h ⊢
        cases hx : IEnv.find? ρ x with
        | none => rw [hx] at h; cases h
        | some w =>
          obtain ⟨w', hw1, hw2⟩ := hE _ _ w hc.1 hx
          rw [hx] at h
          rw [hw1]
          simp only [Option.bind_some, tagOf_ar hw2] at h ⊢
          cases ht : tagOf w with
          | none => rw [ht] at h; cases h
          | some t =>
            rw [ht] at h
            simp only at h ⊢
            cases ha : altForTag l t with
            | none => rw [ha] at h; cases h
            | some code =>
              rw [ha] at h
              obtain ⟨code', h1, h2⟩ := altForTag_alpha hc.2 ha
              rw [h1]
              exact ihC _ _ _ code code' v hE h2 h
      | «return» x =>
        cases c' <;> simp only [alphaC, Bool.false_eq_true] at hc
        rw [evalCode_return] at h ⊢
        cases hx : IEnv.find? ρ x with
        | none => rw [hx] at h; cases h
        | some w =>
          rw [hx] at h; cases h
          obtain ⟨w', hw1, hw2⟩ := hE _ _ _ hc hx
          exact ⟨w', by rw [hw1]; rfl, hw2⟩
      | _ => simp [alphaC] at hc
    · intro σ ρ ρ' l l' v hE hl h
      cases l with
      | lit l =>
        cases l' <;> simp only [alphaL, Bool.false_eq_true] at hl
        cases litB_eq hl
        rw [Impure.evalLet_lit] at h ⊢; cases h
        exact ⟨_, rfl, by cases l <;> constructor⟩
      | erased =>
        cases l' <;> simp only [alphaL, Bool.false_eq_true] at hl
        rw [Impure.evalLet_erased] at h ⊢; cases h
        exact ⟨_, rfl, .erased⟩
      | ctor i args =>
        cases l' <;> simp only [alphaL, Bool.and_eq_true, Bool.false_eq_true] at hl
        cases ciB_eq hl.1
        rw [Impure.evalLet_ctor] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        obtain ⟨vs', h1, h2⟩ := argVals_alpha hE hl.2 hvs
        rw [Impure.evalLet_ctor, h1, Res.bind_ok, ar_len h2]
        split at hb
        · cases hb; rw [ite_eq_left ‹_›]; exact ⟨_, rfl, .ctor i vs vs' [] h2⟩
        · cases hb
      | oproj i x =>
        cases l' <;> simp only [alphaL, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at hl
        obtain ⟨rfl, hr⟩ := hl
        rw [Impure.evalLet_oproj] at h ⊢
        cases hx : IEnv.find? ρ x with
        | none => rw [hx] at h; cases h
        | some w =>
          obtain ⟨w', hw1, hw2⟩ := hE _ _ _ hr hx
          rw [hx] at h
          rw [hw1]
          cases hw2 with
          | ctor ci os os' sc hos =>
            simp only at h ⊢
            cases ho : os[i]? with
            | none => rw [ho] at h; cases h
            | some u =>
              rw [ho] at h; cases h
              obtain ⟨u', hu1, hu2⟩ := ar_at hos ho
              exact ⟨u', by rw [hu1]; rfl, hu2⟩
          | _ => cases h
      | fap f args =>
        cases l' <;> simp only [alphaL, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at hl
        obtain ⟨rfl, hr⟩ := hl
        rw [Impure.evalLet_fap] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        obtain ⟨vs', h1, h2⟩ := argVals_alpha hE hr hvs
        rw [Impure.evalLet_fap, h1, Res.bind_ok]
        exact ihD f vs vs' v h2 hb
      | pap f args =>
        cases l' <;> simp only [alphaL, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at hl
        obtain ⟨rfl, hr⟩ := hl
        rw [Impure.evalLet_pap] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        obtain ⟨vs', h1, h2⟩ := argVals_alpha hE hr hvs
        rw [Impure.evalLet_pap, h1, Res.bind_ok, hP.arity, ar_len h2]
        cases ha : P.arity? f with
        | none => rw [ha] at hb; cases hb
        | some ar =>
          rw [ha] at hb
          simp only at hb ⊢
          split at hb
          · cases hb; rw [ite_eq_left ‹_›]; exact ⟨_, rfl, .pap f vs vs' h2⟩
          · cases hb
      | fvar f args =>
        cases l' <;> simp only [alphaL, Bool.and_eq_true, Bool.false_eq_true] at hl
        rw [Impure.evalLet_fvar] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        obtain ⟨vs', h1, h2⟩ := argVals_alpha hE hl.2 hvs
        rw [Impure.evalLet_fvar, h1, Res.bind_ok]
        cases hx : IEnv.find? ρ f with
        | none => rw [hx] at hb; cases hb
        | some u =>
          obtain ⟨u', hu1, hu2⟩ := hE _ _ _ hl.1 hx
          rw [hx] at hb
          rw [hu1]
          exact ihA u u' vs vs' v hu2 h2 hb
      | _ => simp [alphaL] at hl
    · intro f vs vs' v hvs h
      rw [callDecl_succ] at h ⊢
      cases hdf : P.decl? f with
      | some d =>
        rw [hdf] at h
        obtain ⟨d', hd', ha⟩ := hP.some f d hdf
        rw [hd']
        simp only [alphaD, Bool.and_eq_true, beq_iff_eq] at ha
        obtain ⟨⟨-, hsz⟩, ha⟩ := ha
        cases hv : d.value with
        | extern _ => simp only [hv] at h; cases h
        | code body =>
          cases hv' : d'.value with
          | extern _ => simp only [hv, hv', Bool.false_eq_true] at ha
          | code body' =>
            simp only [hv, hv'] at h ha ⊢
            split at h
            · rename_i hl
              rw [ite_eq_left (by rw [ar_len hvs, ← hsz]; exact hl)]
              exact ihC _ _ _ body body' v (EA.nil.params (by simp [declParams, hsz])
                (by simpa [declParams] using hl) hvs) ha h
            · cases h
      | none =>
        rw [hdf] at h
        rw [hP.none f hdf, hP.prim]
        simp only at h ⊢
        cases hpf : P.prim? f with
        | none => rw [hpf] at h; cases h
        | some p =>
          obtain ⟨ar, g⟩ := p
          rw [hpf] at h
          simp only at h ⊢
          split at h
          · cases hg : g vs with
            | none => rw [hg] at h; cases h
            | some w =>
              rw [hg] at h; cases h
              obtain ⟨h1, m, rfl⟩ := hnum f ar g hpf vs _ hg
              rw [ar_nums hvs h1, ite_eq_left ‹_›, hg]
              exact ⟨_, rfl, .num m⟩
          · cases h
    · intro u u' vs vs' v hu hvs h
      cases hvs with
      | nil => rw [applyVal_nil] at h ⊢; cases h; exact ⟨u', rfl, hu⟩
      | cons hw hws =>
        cases hu with
        | pap f us us' hus =>
          rw [applyVal_cons] at h
          rw [applyVal_cons, hP.arity]
          have hall := ar_app hus (.cons hw hws)
          cases ha : P.arity? f with
          | none => rw [ha] at h; cases h
          | some ar =>
            rw [ha] at h
            simp only [ar_len hall] at h ⊢
            split at h
            · cases h; rw [ite_eq_left ‹_›]; exact ⟨_, rfl, .pap f _ _ hall⟩
            · rw [ite_eq_right ‹_›]
              obtain ⟨r, hr, hk⟩ := RCPass.Res.bind_eq_ok' h
              obtain ⟨r', h1, h2⟩ := ihD f _ _ r (ar_take hall ar) hr
              rw [h1, Res.bind_ok]
              exact ihA r r' _ _ v h2 (ar_drop hall ar) hk
        | _ => simp [applyVal] at h

/-! ## Programs -/

theorem alphaDs_decl : ∀ {ds ds' : List (Decl .impure)}, alphaDs ds ds' = true → ∀ f,
    (ds.find? (fun d => d.name == f) = none ∧ ds'.find? (fun d => d.name == f) = none) ∨
    ∃ d d', ds.find? (fun d => d.name == f) = some d ∧ ds'.find? (fun d => d.name == f) = some d' ∧
      alphaD d d' = true
  | [], [], _, _ => .inl ⟨rfl, rfl⟩
  | [], _ :: _, h, _ => by simp [alphaDs] at h
  | _ :: _, [], h, _ => by simp [alphaDs] at h
  | d :: ds, d' :: ds', h, f => by
    simp only [alphaDs, Bool.and_eq_true] at h
    have hn : d.name = d'.name := by
      have := h.1
      simp only [alphaD, Bool.and_eq_true, beq_iff_eq] at this
      exact this.1.1
    rw [List.find?_cons, List.find?_cons, ← hn]
    cases d.name == f with
    | true => exact .inr ⟨d, d', rfl, rfl, h.1⟩
    | false => exact alphaDs_decl h.2 f

theorem alphaP_progC {ds ds' : List (Decl .impure)} (h : alphaDs ds ds' = true) :
    AlphaP (progC ds) (progC ds') where
  prim := rfl
  none f hn := by
    rcases alphaDs_decl h f with ⟨-, h2⟩ | ⟨d, _, h1, -, -⟩
    · exact h2
    · have : ds.find? (fun d => d.name == f) = none := hn
      rw [h1] at this; cases this
  some f d hd := by
    rcases alphaDs_decl h f with ⟨h1, -⟩ | ⟨d1, d1', h1, h2, h3⟩
    · have : ds.find? (fun d => d.name == f) = some d := hd
      rw [h1] at this; cases this
    · have : ds.find? (fun d => d.name == f) = some d := hd
      rw [h1] at this; cases this
      exact ⟨d1', h2, h3⟩

/-- **Programs that are equal up to the names of their variables return the same numbers.** -/
theorem callDecl_alpha {ds ds' : List (Decl .impure)} (h : alphaDs ds ds' = true) {n k : Nat} {f : Name}
    (hr : callDecl (progC ds) n f [] = .ok (.num k)) : callDecl (progC ds') n f [] = .ok (.num k) := by
  obtain ⟨v', h1, h2⟩ := (alpha_aux (alphaP_progC h) (primNum_progC ds) n).2.2.1 f [] [] _ .nil hr
  cases h2
  exact h1

/-! ## The program that is emitted -/

/-- The names that `root` reaches are closed, and those without a declaration are builtins of `natPrimsC`:
the part of `rcCheckB` that the run needs before the renaming. -/
def refsB (root : Name) (ds : List (Decl .impure)) : Bool :=
  let R := reachD root ds
  closedB root R ds && (bsOf R ds).all fun f => decide (f ∈ natPrimsC)

/-- **The renamed program**, compared with `ds`; `ds` if the comparison fails. -/
def renP (root : Name) (ds : List (Decl .impure)) : List (Decl .impure) :=
  let ds' := ds.map renDecl
  if refsB root ds && alphaDs ds ds' then ds' else ds

/-- **The program that the counted emitter gets**: `ds` if it passes the check, else the renamed one. -/
def srcRC (e : FVarId) (root : Name) (ds : List (Decl .impure)) : List (Decl .impure) :=
  if rcCheckB e root ds then ds else renP root ds

variable {e : FVarId} {root : Name} {ds : List (Decl .impure)}

/-- A program that passes the check is not changed. -/
theorem srcRC_of_check (h : rcCheckB e root ds = true) : srcRC e root ds = ds := by
  unfold srcRC; rw [ite_eq_left h]

/-- The run of the front, in the program with the builtins `natPrimsC`. -/
theorem callDecl_of_refsB (h : refsB root ds = true) {n k : Nat}
    (hr : evalDecl (IProg.ofDeclsP ds) n root = .ok (.num k)) :
    callDecl (progC ds) (n + 1) root [] = .ok (.num k) := by
  simp only [refsB, closedB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hb : ∀ f, f ∈ reachD root ds → (progC ds).decl? f = none → f ∈ natPrimsC := fun f hf hn =>
    h3 f (List.mem_filter.2 ⟨hf, by rw [hn]; rfl⟩)
  have hA : Agree (· ∈ reachD root ds) (progFull ds) (progC ds) :=
    agree_progC (fun _ _ => rfl) (fun f d b hf hd hv g hg => by
      have := h2 f hf g (by unfold refsN; rw [hd]; exact (mem_refsD hv).2 hg)
      simpa using this) hb
  have hp : ∀ f, f ∈ reachD root ds → (progC ds).decl? f = none →
      (IProg.ofDeclsP ds).prim? f = (progFull ds).prim? f := fun f hf hn => by
    simp only [IProg.ofDeclsP, primsP, natPrimsC_spec f (hb f hf hn), ite_true, progFull]
  refine callDecl_agree (S := (· ∈ reachD root ds)) (P := IProg.ofDeclsP ds) (Q := progC ds)
    { decl := fun _ _ => rfl, prim := fun f hf hn => (hp f hf hn).trans (hA.prim f hf hn),
      closed := hA.closed,
      res := fun f hf hn ar g hg vs w hw =>
        hA.res f hf hn ar g (by rw [← hp f hf hn]; exact hg) vs w hw } (by simpa using h1)
    (callDecl_of_evalDecl hr)

/-- A run with the builtins `natPrimsC` is a run with the full table. -/
theorem callDecl_full (h : rcCheckB e root ds = true) {n k : Nat}
    (hr : callDecl (progC ds) n root [] = .ok (.num k)) :
    callDecl (progFull ds) n root [] = .ok (.num k) := by
  have G := gateR_sound h
  have hfr := G.frag
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfr
  have hb : ∀ f, f ∈ reachD root ds → (progC ds).decl? f = none → f ∈ natPrimsC := fun f hf hn =>
    hfr.1.1.2 f (List.mem_filter.2 ⟨hf, by rw [hn]; rfl⟩)
  have hA : Agree (· ∈ reachD root ds) (progFull ds) (progC ds) :=
    agree_progC (fun _ _ => rfl) (fun f d b hf hd hv g hg => G.closed f hf g (by
      unfold refsN; rw [hd]; exact (mem_refsD hv).2 hg)) hb
  exact callDecl_agree (S := (· ∈ reachD root ds)) (P := progC ds) (Q := progFull ds)
    { decl := fun _ _ => rfl, prim := fun f hf hn => (hA.prim f hf hn).symm, closed := hA.closed,
      res := fun f hf hn ar g hg vs w hw =>
        hA.res f hf hn ar g (by rw [hA.prim f hf hn]; exact hg) vs w hw } G.root_in hr

/-- **From the front's run of `ds` to the run of the emitted program.** -/
theorem callDecl_srcRC (h : rcCheckB e root (srcRC e root ds) = true) {n k : Nat}
    (hr : evalDecl (IProg.ofDeclsP ds) n root = .ok (.num k)) :
    callDecl (progFull (srcRC e root ds)) (n + 1) root [] = .ok (.num k) := by
  by_cases h0 : rcCheckB e root ds = true
  · rw [srcRC_of_check h0]; exact callDecl_of_evalP h0 hr
  · have e1 : srcRC e root ds = renP root ds := by unfold srcRC; rw [ite_eq_right h0]
    rw [e1] at h ⊢
    unfold renP at h ⊢
    simp only at h ⊢
    split at h
    · rename_i hc
      rw [ite_eq_left hc]
      simp only [Bool.and_eq_true] at hc
      exact callDecl_full h (callDecl_alpha hc.2 (callDecl_of_refsB hc.1 hr))
    · exact absurd h h0

end Middle.RouteRR.Rc0
