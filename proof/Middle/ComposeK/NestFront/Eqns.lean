import Middle.ComposeK.NestFront.Conv

/-!
# Each compiled body is the right side of the equation of its function

The evaluation of a source replaces a call of a recursive function `f` by a compiled body, which the view has at the name `f._unsafe_rec`. The view can hold any
term there. `eqnsB s` checks for each such function of the source that the body comes from Lean's logic: the view has the theorem
`f.eq_def : ∀ xs, f xs = rhs`, and the body is convertible to `fun xs => rhs` (`Conv`).

`Conv` (`Conv.lean`) has the steps δ for definitions, β, ζ and η, and does not tell two proofs apart. Convertible terms have a common reduct without their types and proofs
(`Conv.common`). The front changes a body by such steps only: a panic becomes `default`, the script of a default proof goes away, `@[macro_inline]` functions are unfolded, and a use
with too few arguments is η-expanded.

**What the check does not see**: that `f.eq_def` in the view is a theorem of Lean's environment, with a statement that the kernel has typed and a proof that it has checked. The view is
a function, and `eqnsB_sound` is about every view. `eqnNames` are the names, and `validate` asks Lean's kernel about their proofs and names their axioms.

There is no list of functions. `eqnsB_sound` is what the check says.
-/

open Lean Erasure EraseProof
open EraseProof.ProgModel.Gen (exprEqL exprEqL_sound)
open Middle.Feat.Rec.WFCheck (thmB headThm bvarsDesc)
open Middle.FrontProg.Closed (FrontSrc)

namespace Middle.NestFront

/-! ## The check of a conversion -/

/-- One step at the head of the application spine. -/
def headStep? (v : EnvView) : Lean.Expr → Option Lean.Expr
  | .app (.lam _ _ b _) a => some (b.instantiate1' a)
  | .app f a => (headStep? v f).map (.app · a)
  | .letE _ _ x b _ => some (b.instantiate1' x)
  | .mdata _ e => some e
  | .const c us => (deltaValue? v c).map fun (ps, x) => Pure.instLevels ps us x
  | _ => none

/-- Which of two terms makes a step first: a β or ζ step before a δ step, and a definition before those that it is made from. -/
def headRank (v : EnvView) (e : Lean.Expr) : Nat := match e.getAppFn with
  | .const c _ => match v.find? c with
    | some (.defnInfo d) => match d.hints with
      | .abbrev => 2 ^ 40
      | .regular h => h.toNat + 1
      | .opaque => 1
    | _ => 0
  | _ => 2 ^ 41

/-- The spines `a` and `b` have the same head, and `r` holds for their arguments. -/
def spineB (r : Lean.Expr → Lean.Expr → Bool) : Lean.Expr → Lean.Expr → Bool
  | .app f a, .app g b => spineB r f g && r a b
  | .proj S i a, .proj S' i' b => S == S' && i == i' && r a b
  | a, b => exprEqL a b

/-- **The check of a conversion**, with a bound on its depth. -/
def convB (v : EnvView) : Nat → Lean.Expr → Lean.Expr → Bool
  | 0, a, b => exprEqL a b
  | k + 1, a, b =>
    if exprEqL a b || (headThm (thmB v) a && headThm (thmB v) b) then true else
    match a, b with
    | .lam _ t x _, .lam _ s y _ => convB v k t s && convB v k x y
    | .forallE _ t x _, .forallE _ s y _ => convB v k t s && convB v k x y
    | .letE _ t p x _, .letE _ s q y _ => (convB v k t s && convB v k p q && convB v k x y) || convB v k (x.instantiate1' p) (y.instantiate1' q)
    | a, b =>
      if spineB (convB v k) a b then true else
      match headStep? v a, headStep? v b with
      | some a', some b' =>
        if headRank v a < headRank v b then convB v k a b' else if headRank v b < headRank v a then convB v k a' b else convB v k a' b'
      | some a', none => convB v k a' b
      | none, some b' => convB v k a b'
      | none, none => match a, b with
        | .lam _ _ x _, b => convB v k x (.app (b.liftLooseBVars' 0 1) (.bvar 0))
        | a, .lam _ _ y _ => convB v k (.app (a.liftLooseBVars' 0 1) (.bvar 0)) y
        | _, _ => false

theorem headStep?_sound {v : EnvView} : ∀ {a a' : Lean.Expr}, headStep? v a = some a' → Conv v a a' := by
  intro a
  fun_induction headStep? v a with
  | case1 => intro a' h; cases h; exact .beta
  | case2 f a _ ih =>
    intro a' h
    obtain ⟨f', hf, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .app (ih hf) (.refl _)
  | case3 => intro a' h; cases h; exact .zeta
  | case4 => intro a' h; cases h; exact .mdata
  | case5 c us =>
    intro a' h
    obtain ⟨⟨ps, x⟩, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .delta hx
  | case6 => intro a' h; cases h

theorem spineB_sound {v : EnvView} {r : Lean.Expr → Lean.Expr → Bool} (hr : ∀ a b, r a b = true → Conv v a b) :
    ∀ {a b : Lean.Expr}, spineB r a b = true → Conv v a b := by
  intro a b
  fun_induction spineB r a b with
  | case1 f a g b ih =>
    intro h
    rw [Bool.and_eq_true] at h
    exact .app (ih h.1) (hr _ _ h.2)
  | case2 S i a S' i' b =>
    intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    exact .proj (hr _ _ h)
  | case3 => intro h; exact exprEqL_sound h ▸ .refl _

theorem convB_sound {v : EnvView} : ∀ {k : Nat} {a b : Lean.Expr}, convB v k a b = true → Conv v a b := by
  intro k
  induction k with
  | zero => intro a b h; exact exprEqL_sound h ▸ .refl _
  | succ k ih =>
    intro a b h
    unfold convB at h
    split at h
    · rename_i h0
      rw [Bool.or_eq_true, Bool.and_eq_true] at h0
      rcases h0 with h0 | h0
      · exact exprEqL_sound h0 ▸ .refl _
      · exact .proof h0.1 h0.2
    split at h
    · rw [Bool.and_eq_true] at h; exact .lam (ih h.1) (ih h.2)
    · rw [Bool.and_eq_true] at h; exact .pi (ih h.1) (ih h.2)
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
      · exact .letE (ih h1) (ih h2) (ih h3)
      · exact .trans .zeta (.trans (ih h) (.symm .zeta))
    · split at h
      · rename_i h1; exact spineB_sound (fun _ _ => ih) h1
      split at h
      · rename_i ha hb
        split at h
        · exact .trans (ih h) (.symm (headStep?_sound hb))
        split at h
        · exact .trans (headStep?_sound ha) (ih h)
        · exact .trans (headStep?_sound ha) (.trans (ih h) (.symm (headStep?_sound hb)))
      · rename_i ha _; exact .trans (headStep?_sound ha) (ih h)
      · rename_i _ hb; exact .trans (ih h) (.symm (headStep?_sound hb))
      · split at h
        · exact .trans (.lam (m := .anonymous) (j := .default) (.refl _) (ih h)) .eta
        · exact .symm (.trans (.lam (m := .anonymous) (j := .default) (.refl _) (.symm (ih h))) .eta)
        · cases h

/-! ## The equations -/

/-- The name of the equation theorem of the function `f`. -/
def eqnName (f : Name) : Name := f.str "eq_def"

/-- `fun xs => rhs` for the statement `∀ xs, f xs = rhs`, after `k` binders. -/
def eqnBody? (f : Lean.Expr) : Nat → Lean.Expr → Option Lean.Expr
  | k, .forallE n t b i => (eqnBody? f (k + 1) b).map (.lam n t · i)
  | k, .app (.app (.app (.const c _) _) lhs) rhs => if c == ``Eq && exprEqL lhs (mkAppN f (bvarsDesc k).toArray) then some rhs else none
  | _, _ => none

/-- `t` is an equation theorem of the function `ci`, `∀ xs, f xs = rhs`, and `body` is `fun xs => rhs`. -/
def IsEqn (v : EnvView) (ci : ConstantInfo) (body : Lean.Expr) : Prop :=
  ∃ t : TheoremVal, v.find? (eqnName ci.name) = some (.thmInfo t) ∧
    eqnBody? (.const ci.name (ci.levelParams.map .param)) 0 (Pure.instLevels t.levelParams (ci.levelParams.map .param) t.type) = some body

/-- **The body `pre` of the function `ci` is the right side of its equation**: the view has the theorem `f.eq_def : ∀ xs, f xs = rhs`, and `pre` is convertible to
`fun xs => rhs`.

**Two premises stand outside the statement**: that Lean's kernel has typed `rhs`, and that it has checked the proof of the theorem. `validate` asks the kernel for both (`eqnNames`).
Without the first the relation is too weak: for terms without a type it relates matches on two proofs of a disjunction. -/
def EqnOK (v : EnvView) (ci : ConstantInfo) (pre : Lean.Expr) : Prop := ∃ body : Lean.Expr, IsEqn v ci body ∧ Conv v body pre

/-- **The right side of the equation and the body do not give two literals** for the same arguments, where the results come by the steps of `Conv`: without a match, a projection
or a recursive call. -/
theorem EqnOK.same_lit {v : EnvView} {ci : ConstantInfo} {pre : Lean.Expr} (h : EqnOK v ci pre) :
    ∃ body, IsEqn v ci body ∧ ∀ (as : List Lean.Expr) (l l' : Literal), Conv v (as.foldl .app body) (.lit l) → Conv v (as.foldl .app pre) (.lit l') → l = l' :=
  let ⟨b, hb, h⟩ := h
  ⟨b, hb, fun as _ _ => h.same_lit as⟩

/-- **The right side of the equation and the body do not give two constructors** for the same arguments, with the limits of `EqnOK.same_lit`. -/
theorem EqnOK.same_head {v : EnvView} {ci : ConstantInfo} {pre : Lean.Expr} (h : EqnOK v ci pre) :
    ∃ body, IsEqn v ci body ∧ ∀ (as : List Lean.Expr) (a b : Lean.Expr) (c d : Name), Conv v (as.foldl .app body) a → Conv v (as.foldl .app pre) b →
      headConst? a = some c → headConst? b = some d → Rigid v c → Rigid v d → c = d :=
  let ⟨b, hb, h⟩ := h
  ⟨b, hb, fun as _ _ _ _ => h.same_head as⟩

/-- The bound on the depth of the conversion. -/
def eqnFuel : Nat := 1000

def bodyEqB (v : EnvView) (ci : ConstantInfo) (pre : Lean.Expr) : Bool := match v.find? (eqnName ci.name) with
  | some (.thmInfo t) =>
    match eqnBody? (.const ci.name (ci.levelParams.map .param)) 0 (Pure.instLevels t.levelParams (ci.levelParams.map .param) t.type) with
    | some body => convB v eqnFuel body pre
    | none => false
  | _ => false

theorem bodyEqB_ok {v : EnvView} {ci : ConstantInfo} {pre : Lean.Expr} (h : bodyEqB v ci pre = true) : EqnOK v ci pre := by
  unfold bodyEqB at h
  split at h
  · rename_i t ht
    split at h
    · rename_i body hb
      exact ⟨body, ⟨t, ht, hb⟩, convB_sound h⟩
    · cases h
  · cases h

/-- **The check of a source**: every compiled body with which the evaluation unfolds a function is the right side of the equation of this function. -/
def eqnsB (s : FrontSrc) : Bool := s.P.all fun ci => match recBody? (envOf s) ci.name with
  | some (ci', pre) => bodyEqB s.view ci' pre
  | none => true

/-- The equation theorems that `eqnsB` reads. Their proofs are for Lean's kernel, and `validate` checks that it has them (`Report.more`). -/
def eqnNames (s : FrontSrc) : List Name := s.P.filterMap fun ci => (recBody? (envOf s) ci.name).map fun p => eqnName p.1.name

/-- The source with Lean's theorems and definitions at the names that are not in the program. The kernel front makes axioms of them (`Prep.userOf`), and the check
of the equations reads `f.eq_def` and what a body has unfolded. The declarations of the program, and the compiled bodies, stay as they are. -/
def withLean (env : Environment) (s : FrontSrc) : FrontSrc :=
  let own : NameSet := s.names.foldl (·.insert ·) {}
  let find (n : Name) : Option ConstantInfo :=
    if own.contains n || (Compiler.isUnsafeRecName? n).isSome then s.view.find? n else match env.find? n with
      | some (.thmInfo t) => some (.thmInfo t)
      | some (.defnInfo d) => some (.defnInfo d)
      | _ => s.view.find? n
  { s with view := { s.view with find? := find } }

/-- The functions whose body is not the right side of their equation, for a message. -/
def eqnFailures (s : FrontSrc) : List Name := s.P.filterMap fun ci => match recBody? (envOf s) ci.name with
  | some (ci', pre) => if bodyEqB s.view ci' pre then none else some ci'.name
  | none => none

/-- The message where `eqnsB` fails. -/
def eqnsWhy (s : FrontSrc) : String :=
  s!"eqnsB: the compiled body of {", ".intercalate ((eqnFailures s).map (s!"`{·}`"))} is not the right side of its equation theorem `eq_def`"

theorem eqnsB_sound {s : FrontSrc} (h : eqnsB s = true) {c : Name} {ci : ConstantInfo} {pre : Lean.Expr} (hb : recBody? (envOf s) c = some (ci, pre)) :
    EqnOK s.view ci pre := by
  have hd : findDecl s.P c = some ci := by
    unfold recBody? at hb
    split at hb
    · rename_i ci' hd
      split at hb
      · split at hb
        · cases hb; exact hd
        · cases hb
      · cases hb
    · cases hb
  have hn : ci.name = c := (findDecl_eq_some hd).2
  have := List.all_eq_true.1 h ci (findDecl_eq_some hd).1
  rw [hn, hb] at this
  exact bodyEqB_ok this

end Middle.NestFront
