import Middle.ComposeK.NestFront.Join
import Middle.ComposeK.NestFront.Typed
import MetaleanExt.Compat.Semantics.Inversion

/-!
# The equation of a recursive function, checked on open terms

A function `f` by structural recursion is equal to its compiled body at arguments `ws`, if the arguments that the recursion takes apart are
constructors. `STree` says which these are: a tree of case distinctions. `Fits` says that values have the constructors that the tree asks for.

`treeB` checks the equation once, on variables: at a node of the tree a variable becomes each of the constructors of its type, applied to new
variables; at a leaf both sides must have a common reduct (`join`). `treeB_sound`: then the two sides have a common reduct at all typed values that
fit. The universe levels and the parameters of a constructor are new variables too, since a reduction does not compare them.
-/

open Lean Erasure EraseProof EraseProof.Machine
open Metalean (EnvWF Sigs Env Param Subst IndSig Defeq)
open EraseProof.ProgModel (hidx)
open EraseProof.ProgModel.SlowC
open EraseProof.Partial (ind_head_eq7)

namespace Middle.NestFront

/-- **The case distinctions of a recursive function**: position `i` among the values, and a tree for each constructor. The fields of the constructor
stand after the values so far. `eval` is a leaf at which both sides are reduced before they are compared (`joinV`). `stop` makes no claim: no values
fit it. The tree of a function by well-founded recursion has it at each constructor that no call of the program has there. -/
inductive STree where
  | leaf
  | eval
  | stop
  | split (i : Nat) (brs : Nat → STree)

/-- **The values have the constructors that the tree asks for.** -/
def Fits (ds : List ConstantInfo) : STree → List Lean.Expr → Prop
  | .leaf, _ => True
  | .eval, _ => True
  | .stop, _ => False
  | .split i brs, vs => ∃ v, vs[i]? = some v ∧
    ((∃ (C : Name) (us : List Level) (xs : List Lean.Expr) (cv : ConstructorVal), v= mkAppN (.const C us) xs.toArray ∧ findDecl ds C = some (.ctorInfo cv) ∧ xs.length = cv.numParams + cv.numFields ∧
        Fits ds (brs cv.cidx) (vs ++ xs.drop cv.numParams)) ∨
      (v = .lit (.natVal 0) ∧ Fits ds (brs 0) vs) ∨
      ∃ k, v = .lit (.natVal (k + 1)) ∧ Fits ds (brs 1) (vs ++ [.lit (.natVal k)]))

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ}

/-! ## Weak head reduction of a type -/

/-- Steps at the head until `p` holds. -/
def whTo (E : Env ζ) {ℓ n : Nat} (p : Metalean.Expr ζ ℓ n → Bool) : Nat → (e : Metalean.Expr ζ ℓ n) → {e₂ : Metalean.Expr ζ ℓ n // E ⊢ e ⤳* e₂}
  | 0, e => ⟨e, .refl⟩
  | k + 1, e =>
    if p e then ⟨e, .refl⟩ else
    let ⟨e₁, h₁⟩ := (whnfC (E := E) stepDepth e).2
    if p e₁ then ⟨e₁, h₁⟩ else
    match deltaC? (E := E) e₁ with
    | some ⟨e₂, h₂⟩ =>
      let ⟨e₃, h₃⟩ := whTo E p k e₂
      ⟨e₃, h₁.trans (h₂.trans h₃)⟩
    | none => ⟨e₁, h₁⟩

def isIndB {ℓ n : Nat} : Metalean.Expr ζ ℓ n → Bool
  | .ind .. => true
  | _ => false

def isPiB {ℓ n : Nat} : Metalean.Expr ζ ℓ n → Bool
  | .forallE .. => true
  | _ => false

/-! ## A variable becomes a constructor -/

/-- A term with its type, if the type is known. -/
abbrev Slot (ζ : Sigs) (ℓ n : Nat) := Metalean.Expr ζ ℓ n × Option (Metalean.Expr ζ ℓ n)

section split
variable {ℓ n : Nat} {ι : IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))

/-- The number of fields. -/
abbrev NF {ι : IndSig} (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Nat := (ι.ctors s c).nfields + (ι.ctors s c).nrecFields

/-- The number of variables after the step: the old ones, the parameters and the fields. -/
abbrev NV (n : Nat) {ι : IndSig} (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Nat := n + ι.nparams + NF s c

def lvOld (ℓ : Nat) (ι : IndSig) : Param ℓ → Metalean.Level (ℓ + ι.nlevels) := fun p => .param (Fin.castAdd _ p)
def lvNew (ℓ : Nat) (ι : IndSig) : Fin ι.nlevels → Metalean.Level (ℓ + ι.nlevels) := fun p => .param (Fin.natAdd ℓ p)

def vOld (v : Fin n) : Metalean.Expr ζ (ℓ + ι.nlevels) (NV n s c) := .var (Fin.castAdd _ (Fin.castAdd _ v))
def vPar (p : Fin ι.nparams) : Metalean.Expr ζ (ℓ + ι.nlevels) (NV n s c) := .var (Fin.castAdd _ (Fin.natAdd n p))
def vFld (o : Fin (NF s c)) : Metalean.Expr ζ (ℓ + ι.nlevels) (NV n s c) := .var (Fin.natAdd _ o)

/-- The constructor at new variables. -/
def ctorV : Metalean.Expr ζ (ℓ + ι.nlevels) (NV n s c) :=
  .ctor η s c (lvNew ℓ ι) (vPar s c) (fun f => vFld s c (Fin.castAdd _ f)) (fun f => vFld s c (Fin.natAdd _ f))

/-- A term of the old variables, with the constructor for the variable `j`. -/
def up (j : Fin n) (e : Metalean.Expr ζ ℓ n) : Metalean.Expr ζ (ℓ + ι.nlevels) (NV n s c) :=
  Metalean.Expr.subst (fun v => if v = j then ctorV η s c else vOld s c v) e{lvOld ℓ ι}

def upSlot (j : Fin n) (x : Slot ζ ℓ n) : Slot ζ (ℓ + ι.nlevels) (NV n s c) := (up η s c j x.1, x.2.map (up η s c j))

/-- The type of a field, at the levels `l₀` and the parameters `p₀` of the type of the variable `j`. The constructor itself has new variables for its
parameters, but a type that is such a variable would allow no further case distinction. -/
def fldTy (E : Env ζ) (j : Fin n) (l₀ : Fin ι.nlevels → Metalean.Level ℓ) (p₀ : Fin ι.nparams → Metalean.Expr ζ ℓ n) :
    Fin (NF s c) → Metalean.Expr ζ (ℓ + ι.nlevels) (NV n s c) :=
  Fin.addCases (fun f => ((E.get η).block.ctors s c).ordinaryFieldExpr l₀{lvOld ℓ ι} (fun p => up η s c j (p₀ p)) (fun f => vFld s c (Fin.castAdd _ f)) f)
    (fun f => ((E.get η).block.ctors s c).recursiveFieldExpr η l₀{lvOld ℓ ι} (fun p => up η s c j (p₀ p)) (fun f => vFld s c (Fin.castAdd _ f)) f)

/-- The fields, in the order of the source. -/
def fldSlots (E : Env ζ) (j : Fin n) (l₀ : Fin ι.nlevels → Metalean.Level ℓ) (p₀ : Fin ι.nparams → Metalean.Expr ζ ℓ n) (order : List Nat) :
    List (Slot ζ (ℓ + ι.nlevels) (NV n s c)) :=
  (List.range (NF s c)).map fun p =>
    if h : order.idxOf p < NF s c then (vFld s c ⟨_, h⟩, some (fldTy η s c E j l₀ p₀ ⟨_, h⟩)) else (.sort .zero, none)

end split

/-- A family on `Fin k` as one on `Fin m`. It is used at `k = m`. -/
def reFin {α : Type} {k : Nat} (d : α) (f : Fin k → α) (m : Nat) : Fin m → α := fun i => if h : i.val < k then f ⟨i.val, h⟩ else d

theorem reFin_eq {α : Type} {k : Nat} (d : α) (f : Fin k → α) : reFin d f k = f := by
  funext i
  simp [reFin]

/-! ## The check -/

/-- The budget of one search. -/
def joinWork (k : Nat) : Nat := 200 * k

def joinB (E : Env ζ) (k : Nat) {ℓ n : Nat} (a b : Metalean.Expr ζ ℓ n) : Bool := match join E k a b (joinWork k) with
  | .ok _ _ => true
  | .error _ _ => false

/-- The search that first reduces both sides to weak head normal form. It ends where the values of the arguments are known, as in a call by
well-founded recursion: `join` would compare `List.map f l` with `List.map g l` argument by argument, and unfold the recursion in the body of `f`. -/
def joinV (E : Env ζ) {ℓ : Nat} (w : Nat) : Nat → {n : Nat} → (a b : Metalean.Expr ζ ℓ n) → JM (PLift (J E a b))
  | 0, _, _, _ => failure
  | k + 1, _, a, b => do
    let b₀ ← get
    if b₀ == 0 then failure
    set (b₀ - 1)
    -- a comparison of the whole terms is much more work than their reduction: they share most of their parts
    if h : EraseProof.ProgModel.exprEqRB 6 a b = true then return ⟨EraseProof.ProgModel.exprEqRB_sound 6 h ▸ .refl _⟩
    let ⟨u₁, r₁⟩ := whTo E (fun _ => false) w a
    let ⟨u₂, r₂⟩ := whTo E (fun _ => false) w b
    let ⟨h⟩ ← joinCongr (joinV E w k) u₁ u₂
    return ⟨.redl r₁ (.redr r₂ h)⟩

/-- The unfoldings of one reduction to weak head normal form in `joinV`, for each unit of the fuel. -/
def evalWork (k : Nat) : Nat := 20 * k

def joinVB (E : Env ζ) (k : Nat) {ℓ n : Nat} (a b : Metalean.Expr ζ ℓ n) : Bool := match joinV E (evalWork k) k a b (joinWork k) with
  | .ok _ _ => true
  | .error _ _ => false

theorem joinVB_sound {k ℓ n : Nat} {a b : Metalean.Expr ζ ℓ n} (h : joinVB E k a b = true) : J E a b := by
  unfold joinVB at h
  split at h
  · rename_i r _ _
    exact r.down
  · cases h

theorem joinB_sound {k ℓ n : Nat} {a b : Metalean.Expr ζ ℓ n} (h : joinB E k a b = true) : J E a b := by
  unfold joinB at h
  split at h
  · rename_i r _ _
    exact r.down
  · cases h

/-- **The check of the equation `a = b`** along the tree. `ns` has the names of the constructors. -/
def treeB (E : Env ζ) (B : Binds ζ) (ns : List Name) (k : Nat) : STree → {ℓ n : Nat} → List (Slot ζ ℓ n) → (a b : Metalean.Expr ζ ℓ n) → Bool
  | .leaf, _, _, _, a, b => joinB E k a b
  | .eval, _, _, _, a, b => joinVB E k a b
  | .stop, _, _, _, _, _ => true
  | .split i brs, _, _, sl, a, b => match sl[i]? with
    | some (.var j, some T) => match (whTo E isIndB k T).1 with
      | .ind η s l₀ p₀ _ => ns.all fun C => match B C with
        | some (.ctor η' s' c o) => !(hidx η == hidx η' && s.val == s'.val) ||
            treeB E B ns k (brs c.val) (sl.map (upSlot η' s' c j) ++ fldSlots η' s' c E j (reFin .zero l₀ _) (reFin (.sort .zero) p₀ _) o)
              (up η' s' c j a) (up η' s' c j b)
        | _ => true
      | _ => false
    | _ => false

/-! ## Soundness -/

section sound
variable {lps : List Name} {P : List ConstantInfo} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- A slot at levels `L` and terms `ρ` is a translation of `v`, and has its type. -/
structure SlotOK {ζ : Sigs} (E : Env ζ) (B : Binds ζ) (lps : List Name) {ℓ n : Nat} (L : Param ℓ → Metalean.Level lps.length) (ρ : Subst ζ lps.length n 0)
    (v : Lean.Expr) (x : Slot ζ ℓ n) : Prop where
  tr : TrM E B lps .nil List.nil v (x.1{L}.subst ρ)
  ty : ∀ T, x.2 = some T → E[.nil] ⊢ x.1{L}.subst ρ : T{L}.subst ρ

section
variable {ℓ n : Nat} {ι : IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {L : Param ℓ → Metalean.Level lps.length} {ρ : Subst ζ lps.length n 0} {ls : Fin ι.nlevels → Metalean.Level lps.length}
  {ps : Fin ι.nparams → Metalean.Expr ζ lps.length 0} {fds : Fin (ι.ctors s c).nfields → Metalean.Expr ζ lps.length 0}
  {rs : Fin (ι.ctors s c).nrecFields → Metalean.Expr ζ lps.length 0}

/-- The levels and the terms for the new variables. -/
def newL (L : Param ℓ → Metalean.Level lps.length) (ls : Fin ι.nlevels → Metalean.Level lps.length) : Param (ℓ + ι.nlevels) → Metalean.Level lps.length := Fin.append L ls

def newS (ρ : Subst ζ lps.length n 0) (ps : Fin ι.nparams → Metalean.Expr ζ lps.length 0)
    (fds : Fin (ι.ctors s c).nfields → Metalean.Expr ζ lps.length 0) (rs : Fin (ι.ctors s c).nrecFields → Metalean.Expr ζ lps.length 0) :
    Subst ζ lps.length (NV n s c) 0 := Fin.append (Fin.append ρ ps) (Fin.append fds rs)

theorem lvOld_inst : (lvOld ℓ ι){newL L ls} = L := by
  funext p; exact (Metalean.Level.inst_param _ _).trans (Fin.append_left _ _ _)

theorem lvNew_inst : (lvNew ℓ ι){newL L ls} = ls := by
  funext p; exact (Metalean.Level.inst_param _ _).trans (Fin.append_right _ _ _)

theorem vOld_inst (v : Fin n) : (vOld (ζ := ζ) (ℓ := ℓ) s c v){newL L ls}.subst (newS ρ ps fds rs) = ρ v := by
  simp [vOld, newS]

theorem vPar_inst (p : Fin ι.nparams) : (vPar (ζ := ζ) (ℓ := ℓ) (n := n) s c p){newL L ls}.subst (newS ρ ps fds rs) = ps p := by
  simp [vPar, newS]

theorem vFld_inst (o : Fin (NF s c)) : (vFld (ζ := ζ) (ℓ := ℓ) (n := n) s c o){newL L ls}.subst (newS ρ ps fds rs) = Fin.append fds rs o := by
  simp [vFld, newS]

theorem vParF_inst : (fun i => ((vPar (ζ := ζ) (ℓ := ℓ) (n := n) s c){newL L ls} i).subst (newS ρ ps fds rs)) = ps :=
  funext fun i => vPar_inst i

theorem vOrdF_inst : (fun i => ((fun f => vFld (ζ := ζ) (ℓ := ℓ) (n := n) s c (Fin.castAdd _ f)){newL L ls} i).subst (newS ρ ps fds rs)) = fds :=
  funext fun i => (vFld_inst (Fin.castAdd _ i)).trans (Fin.append_left _ _ _)

theorem vRecF_inst : (fun i => ((fun f => vFld (ζ := ζ) (ℓ := ℓ) (n := n) s c (Fin.natAdd _ f)){newL L ls} i).subst (newS ρ ps fds rs)) = rs :=
  funext fun i => (vFld_inst (Fin.natAdd _ i)).trans (Fin.append_right _ _ _)

theorem ctorV_inst : (ctorV (ℓ := ℓ) (n := n) η s c){newL L ls}.subst (newS ρ ps fds rs) = .ctor η s c ls ps fds rs := by
  have h1 : (lvNew ℓ ι){newL L ls} = ls := lvNew_inst
  have h2 := vParF_inst (ζ := ζ) (ℓ := ℓ) (n := n) (L := L) (ρ := ρ) (ls := ls) (ps := ps) (fds := fds) (rs := rs)
  have h3 := vOrdF_inst (ζ := ζ) (ℓ := ℓ) (n := n) (L := L) (ρ := ρ) (ls := ls) (ps := ps) (fds := fds) (rs := rs)
  have h4 := vRecF_inst (ζ := ζ) (ℓ := ℓ) (n := n) (L := L) (ρ := ρ) (ls := ls) (ps := ps) (fds := fds) (rs := rs)
  simp only [ctorV, Metalean.Expr.inst_ctor, Metalean.Expr.subst, h1, h2, h3, h4]

/-- **The new variables at the fields of the value of `j` give the old term.** -/
theorem up_inst {j : Fin n} (hj : ρ j = .ctor η s c ls ps fds rs) (e : Metalean.Expr ζ ℓ n) :
    (up η s c j e){newL L ls}.subst (newS ρ ps fds rs) = e{L}.subst ρ := by
  unfold up
  rw [Metalean.Expr.instL_subst, Metalean.Expr.instL_instL, lvOld_inst, Metalean.Expr.subst_subst]
  congr 1
  funext v
  show Metalean.Expr.subst _ ((if v = j then ctorV η s c else vOld s c v : Metalean.Expr ζ (ℓ + ι.nlevels) (NV n s c)){newL L ls}) = ρ v
  by_cases h : v = j
  · subst h; rw [if_pos rfl, ctorV_inst, hj]
  · rw [if_neg h, vOld_inst]

/-- The type of a constructor with its arguments has the levels of the constructor, and parameters equal to those of the constructor. -/
theorem ctor_pars (hE : EnvWF E) {l₁ : Fin ι.nlevels → Metalean.Level lps.length} {p₁ : Fin ι.nparams → Metalean.Expr ζ lps.length 0}
    {i₁ : Fin (ι.nindices s) → Metalean.Expr ζ lps.length 0} (hT : E[.nil] ⊢ .ctor η s c ls ps fds rs : .ind η s l₁ p₁ i₁) :
    l₁ = ls ∧ ∀ p, E[.nil] ⊢ ps p ≡ p₁ p : (E.get η).block.paramType ls ps p := by
  have hp := (Defeq.ctor_typed hE hT).1
  obtain ⟨ps', _, _, h1, -, -, -, h2⟩ := Defeq.ctor_inv hT
  obtain ⟨_, h2⟩ := h2.sort_uniq hE SrcDefeq.nil_ok
  obtain ⟨h3, h4, -⟩ := Defeq.ind_model_inv hE SrcDefeq.nil_ok h2
  refine ⟨h3, fun p => ?_⟩
  have h5 : Cv E .nil (ps p) (ps' p) := ⟨_, Defeq.symm (h1 p)⟩
  have h6 : Cv E .nil (ps' p) (p₁ p) := Cv.symm (h4 p)
  exact (h5.trans hE SrcDefeq.nil_ok h6).at hE SrcDefeq.nil_ok (hp p)

theorem fldTy_inst (hE : EnvWF E) {j : Fin n} (hj : ρ j = .ctor η s c ls ps fds rs) {l₀ : Fin ι.nlevels → Metalean.Level ℓ}
    {p₀ : Fin ι.nparams → Metalean.Expr ζ ℓ n} {i₁ : Fin (ι.nindices s) → Metalean.Expr ζ lps.length 0}
    (hT : E[.nil] ⊢ .ctor η s c ls ps fds rs : .ind η s l₀{L} (fun p => (p₀ p){L}.subst ρ) i₁) (o : Fin (NF s c)) :
    E[.nil] ⊢ Fin.append fds rs o : (fldTy (ℓ := ℓ) (n := n) η s c E j l₀ p₀ o){newL L ls}.subst (newS ρ ps fds rs) := by
  obtain ⟨-, h1, h2⟩ := Defeq.ctor_typed hE hT
  obtain ⟨hl, hp⟩ := ctor_pars hE hT
  have hi := (hE.entryWF η).block
  have e1 := fun f => (hi.ctors s c).ordinaryFieldExpr_congr hi.params f hp fun g _ => h1 g
  have e2 := fun f => ((hi.ctors s c).recursiveFieldExpr_congr hi.params rfl f hp h1).choose_spec
  have h1 := fun f => (Metalean.TypeEq.ofDefEq (e1 f)).conv (h1 f)
  have h2 := fun f => (Metalean.TypeEq.ofDefEq (e2 f)).conv (h2 f)
  have h3 : l₀{lvOld ℓ ι}{newL L ls} = ls := by
    refine Eq.trans (funext fun i => ?_) hl
    show (l₀ i){lvOld ℓ ι}{newL L ls} = (l₀ i){L}
    rw [Metalean.Level.inst_inst]
    exact congrArg (fun q => (l₀ i){q}) (lvOld_inst (L := L) (ls := ls))
  have h4 : (fun i => ((fun p => up η s c j (p₀ p)){newL L ls} i).subst (newS ρ ps fds rs)) = fun p => (p₀ p){L}.subst ρ :=
    funext fun i => up_inst hj (p₀ i)
  have h5 := vOrdF_inst (ζ := ζ) (ℓ := ℓ) (n := n) (L := L) (ρ := ρ) (ls := ls) (ps := ps) (fds := fds) (rs := rs)
  refine Fin.addCases (fun f => ?_) (fun f => ?_) o
  · simp only [fldTy, Fin.addCases_left, Fin.append_left, Metalean.Ctor.ordinaryFieldExpr_instL, Metalean.Ctor.ordinaryFieldExpr_subst, h3,
      h4, h5]
    exact h1 f
  · simp only [fldTy, Fin.addCases_right, Fin.append_right, Metalean.Ctor.recursiveFieldExpr_instL, Metalean.Ctor.recursiveFieldExpr_subst, h3,
      h4, h5]
    exact h2 f

/-- **The slots after the step.** -/
theorem slots_step (hE : EnvWF E) {j : Fin n} (hj : ρ j = .ctor η s c ls ps fds rs) {l₀ : Fin ι.nlevels → Metalean.Level ℓ}
    {p₀ : Fin ι.nparams → Metalean.Expr ζ ℓ n} {i₁ : Fin (ι.nindices s) → Metalean.Expr ζ lps.length 0}
    (hT : E[.nil] ⊢ .ctor η s c ls ps fds rs : .ind η s l₀{L} (fun p => (p₀ p){L}.subst ρ) i₁) {o : List Nat}
    (ho : MetaOrderOK o (ι.ctors s c).nfields (ι.ctors s c).nrecFields)
    {vs : List Lean.Expr} {sl : List (Slot ζ ℓ n)} (hs : List.Forall₂ (SlotOK E B lps L ρ) vs sl) {fs : List Lean.Expr} (hl : fs.length = NF s c)
    (hf : ∀ (q : Fin (NF s c)) p v, o[q.val]? = some p → fs[p]? = some v → TrM E B lps .nil List.nil v (Fin.append fds rs q)) :
    List.Forall₂ (SlotOK E B lps (newL L ls) (newS ρ ps fds rs)) (vs ++ fs) (sl.map (upSlot η s c j) ++ fldSlots η s c E j l₀ p₀ o) := by
  refine List.rel_append ?_ ?_
  · rw [List.forall₂_map_right_iff]
    refine hs.imp fun v x h => ⟨?_, ?_⟩
    · simp only [upSlot, up_inst hj]; exact h.tr
    · intro T' hT'
      simp only [upSlot, Option.map_eq_some_iff] at hT'
      obtain ⟨T₀, h0, rfl⟩ := hT'
      simp only [upSlot, up_inst hj]; exact h.ty _ h0
  · obtain ⟨ords, recs, h1, h2, h3, -, -, hp⟩ := ho
    have hol : o.length = NF s c := by rw [h1, List.length_append, h2, h3]
    refine CasesWhred.forall₂_of_getElem? (by simp [fldSlots, hl]) fun p v x hv hx => ?_
    have hpl : p < NF s c := hl ▸ (List.getElem?_eq_some_iff.1 hv).1
    have hmem : p ∈ o := hp.mem_iff.2 (List.mem_range.2 hpl)
    have hi : o.idxOf p < NF s c := hol ▸ List.idxOf_lt_length_of_mem hmem
    simp only [fldSlots, List.getElem?_map, List.getElem?_range hpl, Option.map_some, Option.some.injEq, dif_pos hi] at hx
    subst hx
    refine ⟨?_, ?_⟩
    · rw [vFld_inst]
      exact hf ⟨_, hi⟩ p v (List.getElem?_idxOf hmem) hv
    · intro T' hT'
      cases hT'
      rw [vFld_inst]
      exact fldTy_inst hE hj hT _

end

theorem j_inst {ℓ n : Nat} {a b : Metalean.Expr ζ ℓ n} (h : J E a b) (L : Param ℓ → Metalean.Level lps.length) (ρ : Subst ζ lps.length n 0) :
    J E (a{L}.subst ρ) (b{L}.subst ρ) := (h.instL L).subst ρ

/-- **The check is sound**: at typed values that fit the tree, both sides have a common reduct. -/
theorem treeB_sound {u : Bool} (S : Tgt u E B P lps σ) {ns : List Name} {k : Nat} (hz : ``Nat.zero ∈ ns) (hsu : ``Nat.succ ∈ ns)
    (hns : ∀ C cv, findDecl σ.decls C = some (.ctorInfo cv) → C ∈ ns) : ∀ (tr : STree) {ℓ n : Nat} (sl : List (Slot ζ ℓ n))
    (a b : Metalean.Expr ζ ℓ n) (L : Param ℓ → Metalean.Level lps.length) (ρ : Subst ζ lps.length n 0) (vs : List Lean.Expr),
    treeB E B ns k tr sl a b = true → List.Forall₂ (SlotOK E B lps L ρ) vs sl → Fits σ.decls tr vs → J E (a{L}.subst ρ) (b{L}.subst ρ)
  | .leaf, _, _, _, _, _, L, ρ, _, h, _, _ => j_inst (joinB_sound h) L ρ
  | .eval, _, _, _, _, _, L, ρ, _, h, _, _ => j_inst (joinVB_sound h) L ρ
  | .stop, _, _, _, _, _, _, _, _, _, _, hf => hf.elim
  | .split i brs, ℓ, n, sl, a, b, L, ρ, vs, h, hs, hf => by
    unfold treeB at h
    split at h
    swap
    · cases h
    rename_i j T hsl
    split at h
    swap
    · cases h
    rename_i ι η s ls₀ ps₀ is₀ hw
    have hred := (whTo E isIndB k T).2
    rw [hw] at hred
    obtain ⟨v, hv, hf⟩ := hf
    have hx : SlotOK E B lps L ρ v (.var j, some T) := by
      obtain ⟨x, h1, h2⟩ := CasesWhred.forall₂_getElem? hs hv
      rw [hsl] at h1; cases h1; exact h2
    have hty := hx.ty _ rfl
    have htr := hx.tr
    have e0 : (Metalean.Expr.var j : Metalean.Expr ζ ℓ n){L}.subst ρ = ρ j := by simp
    simp only [e0] at hty htr
    -- the type of the value
    have hT : ∃ is : Fin (ι.nindices s) → Metalean.Expr ζ lps.length 0, E[.nil] ⊢ ρ j : .ind η s ls₀{L} (fun p => (ps₀ p){L}.subst ρ) is := by
      have h1 := EraseProof.CongRed.WHRedS.subst (whredS_instL L hred) ρ
      obtain ⟨l, h2⟩ := hty.regular
      exact ⟨_, (Metalean.TypeEq.ofDefEq (Metalean.WHRedS.defeq S.wf SrcDefeq.nil_ok h1 h2)).conv hty⟩
    obtain ⟨is₁, hT⟩ := hT
    -- the step at one constructor
    have step : ∀ {C : Name} {ι' : IndSig} {η' : Metalean.Head ζ (.inductive ι')} {s' : Fin ι'.nsorts} {c : Fin (ι'.nctors s')} {o : List Nat}
        {ls : Fin ι'.nlevels → Metalean.Level lps.length} {ps : Fin ι'.nparams → Metalean.Expr ζ lps.length 0}
        {fds : Fin (ι'.ctors s' c).nfields → Metalean.Expr ζ lps.length 0} {rs : Fin (ι'.ctors s' c).nrecFields → Metalean.Expr ζ lps.length 0}
        {fs : List Lean.Expr}, C ∈ ns → B C = some (.ctor η' s' c o) → ρ j = .ctor η' s' c ls ps fds rs → fs.length = NF s' c →
        (∀ (q : Fin (NF s' c)) p v, o[q.val]? = some p → fs[p]? = some v → TrM E B lps .nil List.nil v (Fin.append fds rs q)) →
        Fits σ.decls (brs c.val) (vs ++ fs) → J E (a{L}.subst ρ) (b{L}.subst ρ) := by
      intro C ι' η' s' c o ls ps fds rs fs hC hBC hj hl hfs hfit
      have h1 := List.all_eq_true.1 h C hC
      simp only [hBC] at h1
      rw [hj] at hT
      obtain ⟨_, _, _, -, -, -, -, hT'⟩ := Defeq.ctor_inv hT
      have hh := ind_head_eq7 S.wf .nil hT'
      cases hh
      simp only [beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, reFin_eq] at h1
      have := treeB_sound S hz hsu hns (brs c.val) _ _ _ (newL L ls) (newS ρ ps fds rs) (vs ++ fs) h1
        (slots_step S.wf hj hT (S.env.metaOrderOK _ _ _ _ _ hBC) hs hl hfs) hfit
      rwa [up_inst hj, up_inst hj] at this
    rcases hf with ⟨C, us, xs, cv, rfl, hC, hlen, hfit⟩ | ⟨rfl, hfit⟩ | ⟨m, rfl, hfit⟩
    · obtain ⟨ι', η', s', c, o, hB, hcx, hnp, hnf, hmo, -⟩ := S.env.lookup_ctor (SrcDefeq.findDecl_sub S.sub hC)
      obtain ⟨bs', hlb, hbs, hsat⟩ := TrM.special_inv hB rfl htr
      generalize hg : ρ j = t at hsat
      cases hsat with
      | ctorSat ps fs rest fds rs hls hfs hord hperm =>
        have hr : rest = [] := by
          apply List.eq_nil_of_length_eq_zero
          simp only [List.length_append, List.length_ofFn] at hlb
          omega
        subst hr
        simp only [Metalean.Expr.appList, List.foldl_nil] at hg
        rw [hcx] at hfit
        refine step (hns _ _ hC) hB hg (by simp only [List.length_drop, NF]; omega) (fun q p v hq hv => ?_) hfit
        obtain ⟨p', a', h1, h2, h3⟩ := hperm q
        rw [hq] at h1; cases h1
        rw [h3]
        rw [List.getElem?_drop, hnp] at hv
        refine hbs _ _ _ hv ?_
        rw [List.append_nil, List.getElem?_append_right (by simp)]
        simpa using h2
      | ctorEta _ hlt _ => omega
    · obtain ⟨ηN, o₀, o₁, hN, h0, h1⟩ := CasesWhred.trM_lit_ctors htr
      obtain ⟨η', hN', hg⟩ := CasesWhred.trM_lit_inv htr
      rw [hN] at hN'; cases hN'
      exact step hz h0 hg (fs := List.nil) rfl (fun q => q.elim0) (by simpa using hfit)
    · obtain ⟨ηN, o₀, o₁, hN, h0, h1⟩ := CasesWhred.trM_lit_ctors htr
      obtain ⟨η', hN', hg⟩ := CasesWhred.trM_lit_inv htr
      rw [hN] at hN'; cases hN'
      refine step hsu h1 hg rfl (fun q p v hq hv => ?_) hfit
      have hp : p = 0 := by
        have := (List.getElem?_eq_some_iff.1 hv).1
        simpa using this
      subst hp
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
      subst hv
      match q with
      | ⟨0, _⟩ => exact .lit hN h0 h1

end sound

end Middle.NestFront
