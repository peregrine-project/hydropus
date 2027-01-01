import Middle.ComposeK.NestFront.Takes

/-!
# The trees of the recursive functions. Not trusted.

`treesOf`: for each recursive function of the source, the case distinctions after which the function and its compiled body have a common reduct. The
search follows Lean's reduction: where the function is stuck at a recursor on a variable, the variable becomes each constructor of its type.
The check of the result is `recsB`.
-/

open Lean Erasure EraseProof EraseProof.Machine
open Pipeline.Spec
open Metalean (EnvWF Sigs Env)

namespace Middle.NestFront

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ}

/-- The variable at which the head is stuck. -/
def stuckVar? {ℓ n : Nat} : Metalean.Expr ζ ℓ n → Option (Fin n)
  | .app f _ => stuckVar? f
  | .recr _ _ _ _ _ _ _ _ maj => stuckVar? maj
  | .var j => some j
  | _ => none

/-- A tree with its branches as a list, for messages. -/
inductive LTree where
  | leaf
  | eval
  | stop
  | split (i : Nat) (brs : List LTree)
  deriving Repr, Inhabited

/-- For messages: `[i: t₀ t₁]` is a case distinction on the value at position `i`, `=` a leaf with both sides reduced, and `-` a branch without a claim. -/
partial def LTree.toString : LTree → String
  | .leaf => "·"
  | .eval => "="
  | .stop => "-"
  | .split i brs => s!"[{i}: {" ".intercalate (brs.map (·.toString))}]"

mutual
/-- The tree with its branches as a function. -/
def LTree.tree : LTree → STree
  | .leaf => .leaf
  | .eval => .eval
  | .stop => .stop
  | .split i brs => .split i (branch brs)
/-- The branch of the constructor with the index `c`. -/
def branch : List LTree → Nat → STree
  | [], _ => .leaf
  | t :: _, 0 => t.tree
  | _ :: ts, c + 1 => branch ts c
end

/-- The search, with at most `d` case distinctions on a path. -/
def findTree (E : Env ζ) (B : Binds ζ) (ns : List Name) (k : Nat) : Nat → {ℓ n : Nat} → List (Slot ζ ℓ n) → (a b : Metalean.Expr ζ ℓ n) → Option LTree
  | d, _, _, sl, a, b =>
    if joinB E k a b then some .leaf else
    match d with
    | 0 => none
    | d + 1 => do
      let j ← stuckVar? (whTo E (fun _ => false) k a).1
      let i ← sl.findIdx? fun
        | (.var j', _) => j == j'
        | _ => false
      let some (_, some T) := sl[i]? | none
      match (whTo E isIndB k T).1 with
      | .ind η s l₀ p₀ _ =>
        let brs ← ns.filterMapM fun C => match B C with
          | some (.ctor η' s' c o) =>
            if ProgModel.hidx η == ProgModel.hidx η' && s.val == s'.val then do
              let t ← findTree E B ns k d (sl.map (upSlot η' s' c j) ++ fldSlots η' s' c E j (reFin .zero l₀ _) (reFin (.sort .zero) p₀ _) o)
                (up η' s' c j a) (up η' s' c j b)
              return some (c.val, t)
            else return none
          | _ => return none
        return .split i ((List.range brs.length).map fun c => (brs.lookup c).getD .leaf)
      | _ => none

/-- The tree of the constant `c` with the translated body `v`. -/
def findT (E : Env ζ) (B : Binds ζ) (ns : List Name) (k d : Nat) (c : Name) (nl : Nat) (v : Metalean.Expr ζ nl 0) (m : Nat) : Except String LTree :=
  match B c with
  | some (.const (nl := nl') η) =>
    if h : nl' = nl then
      let η := h ▸ η
      let xs := varList ζ nl m
      match findTree E B ns k d (argSlots E k xs (E.get η).constType.wkClosed) ((Metalean.Expr.const η Metalean.Level.param).appList xs)
          (v.wkClosed.appList xs) with
      | some t => .ok t
      | none => .error "the function and its compiled body have no common reduct after the case distinctions that its recursion makes"
    else .error "levels"
  | _ => .error "no constant"

/-- The tree of one function with its compiled body `pre` at `m` arguments. -/
def findRec {P : List ConstantInfo} (henv : ProgEnv P ζ E B) (hE : EnvWF E) (fs : List Nat) (ns : List Name) (k d : Nat) (ci : ConstantInfo)
    (pre : Lean.Expr) (m : Nat) : Except String LTree :=
  match fs.findSome? fun f => MachineEnv.Lazy.declAt henv hE f ci.levelParams ci.type pre with
  | some r => findT E B ns k d ci.name ci.levelParams.length r.1.2.1 m
  | none => .error "the compiled body is not translated"

/-- The value of a function is that of a number of unfoldings (`unfoldedValues`, `Gen.lean`). On open terms the search would unfold it to the end. -/
def isUnfolded (v : Lean.Expr) : Bool := match v with
  | .app _ a => match v.getAppFn with
    | .const ``Nat.rec _ => (a matches .lit (.natVal _))
    | .const ``PProd.fst _ | .const ``PProd.snd _ => isUnfolded a
    | _ => false
  | _ => false

/-- **The trees**, by the names of the source, and the functions for which there is none. `traced f m` has the trees to try if the search finds none:
those of the run of the program (`tracedTrees`, `Trace.lean`). -/
def treesOf (u : Bool) {P : List ConstantInfo} (henv : ProgEnv P ζ E B) (hE : EnvWF E) (fs : List Nat) (k d : Nat) (T : Tab) (σ' : EvalEnv)
    (traced : Name → Nat → List LTree := fun _ _ => []) : List (Name × Nat × LTree) × List (Name × String) := Id.run do
  let ns := ctorNames σ'.decls
  let mut good := []
  let mut bad := []
  for h in T.heads do
    if (kop u h.c).isNone && !(good.any (·.1 == h.c)) then
      if let some (ci, pre) := recBody? σ' h.c' then
        let m := lamArity pre
        let found := if (ci.value?.map isUnfolded).getD false then .error "no tree of the run of the program passes the check"
          else findRec henv hE fs ns k d ci pre m
        match found with
        | .ok t => good := (h.c, m, t) :: good
        | .error e => match (traced h.c m).find? fun t => recB henv hE fs ns k ci pre m t.tree with
          | some t => good := (h.c, m, t) :: good
          | none => bad := (h.c, e) :: bad
  return (good, bad)

/-- The trees as a function. -/
def treesFn (l : List (Name × Nat × LTree)) : Trees :=
  fun c => (l.lookup c).map fun (m, t) => (m, t.tree)

end Middle.NestFront
