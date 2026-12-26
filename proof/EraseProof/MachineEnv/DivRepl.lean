import Middle.FrontProg.Closed.InstData

/-!
# Proofs by structural recursion replaced by recursor proofs

The runs of `buildEnv` over a program with `Nat.div` are dominated by theorems that Lean compiles by
structural recursion: their values go through `Nat.brecOn` or `Nat.le.brecOn`, a `_f` function
and matchers over `Nat.le.below` with `HEq` (`Nat.ble_eq_true_of_le.match_1_7`,
`Nat.le_of_ble_eq_true._f`). This file proves such theorems by `Nat.rec`, `Nat.le.rec` or
`Nat.casesOn` (`zero_le` … `div_rec_lemma`). `replDecls R drop P` is the program `P` with the
theorem values of the table `R` and without the declarations named in `drop`; each of its
declarations is one of `P`, or a theorem of `P` with the same statement and another value
(`mem_replDecls`). The command `#repl_prog` computes the table and the list at elaboration.

Counterpart: none.
-/

open Lean Elab Command

namespace EraseProof.MachineEnv.DivRepl

open Nat

/-! ## The replacement proofs -/

theorem zero_le (n : Nat) : 0 ≤ n :=
  Nat.rec (motive := fun n => 0 ≤ n) Nat.le.refl (fun _ ih => Nat.le.step ih) n

theorem succ_le_succ {n m : Nat} (h : n ≤ m) : succ n ≤ succ m :=
  Nat.le.rec (motive := fun m _ => succ n ≤ succ m) Nat.le.refl (fun _ ih => Nat.le.step ih) h

theorem le_of_ble_eq_true {n m : Nat} (h : Nat.ble n m = true) : n ≤ m :=
  Nat.rec (motive := fun n => ∀ m, Nat.ble n m = true → n ≤ m) (fun m _ => Nat.zero_le m)
    (fun n ih m => Nat.casesOn (motive := fun m => Nat.ble (succ n) m = true → succ n ≤ m) m
      (fun h => False.elim
        (Eq.rec (motive := fun b _ => Bool.rec (motive := fun _ => Prop) True False b) True.intro h))
      (fun m h => Nat.succ_le_succ (ih m h))) n m h

theorem ble_self_eq_true (n : Nat) : Nat.ble n n = true :=
  Nat.rec (motive := fun n => Nat.ble n n = true) rfl (fun _ ih => ih) n

theorem ble_succ_eq_true {n m : Nat} (h : Nat.ble n m = true) : Nat.ble n (succ m) = true :=
  Nat.rec (motive := fun n => ∀ m, Nat.ble n m = true → Nat.ble n (succ m) = true) (fun _ _ => rfl)
    (fun n ih m => Nat.casesOn
      (motive := fun m => Nat.ble (succ n) m = true → Nat.ble (succ n) (succ m) = true) m
      (fun h => False.elim
        (Eq.rec (motive := fun b _ => Bool.rec (motive := fun _ => Prop) True False b) True.intro h))
      (fun m h => ih m h)) n m h

theorem ble_eq_true_of_le {n m : Nat} (h : n ≤ m) : Nat.ble n m = true :=
  Nat.le.rec (motive := fun m _ => Nat.ble n m = true) (Nat.ble_self_eq_true n)
    (fun _ ih => Nat.ble_succ_eq_true ih) h

theorem le_trans {n m k : Nat} (h₁ : n ≤ m) (h₂ : m ≤ k) : n ≤ k :=
  Nat.le.rec (motive := fun k _ => n ≤ k) h₁ (fun _ ih => Nat.le.step ih) h₂

theorem pred_le_pred {n m : Nat} (h : n ≤ m) : pred n ≤ pred m :=
  Nat.le.rec (motive := fun m _ => pred n ≤ pred m) Nat.le.refl
    (fun {m} _ ih => Nat.le_trans ih (Nat.casesOn (motive := fun m => pred m ≤ m) m Nat.le.refl
      (fun _ => Nat.le.step Nat.le.refl))) h

theorem pred_le (n : Nat) : pred n ≤ n :=
  Nat.casesOn (motive := fun n => pred n ≤ n) n Nat.le.refl (fun _ => Nat.le.step Nat.le.refl)

theorem not_succ_le_self (n : Nat) : ¬ succ n ≤ n :=
  Nat.rec (motive := fun n => ¬ succ n ≤ n) (Nat.not_succ_le_zero 0)
    (fun _ ih h => ih (Nat.le_of_succ_le_succ h)) n

theorem sub_lt {n m : Nat} : 0 < n → 0 < m → n - m < n :=
  Nat.casesOn (motive := fun n => 0 < n → 0 < m → n - m < n) n
    (fun h₁ _ => absurd h₁ (Nat.lt_irrefl 0))
    (fun n _ => Nat.casesOn (motive := fun m => 0 < m → succ n - m < succ n) m
      (fun h₂ => absurd h₂ (Nat.lt_irrefl 0))
      (fun m _ => Eq.rec (motive := fun x _ => x < succ n) (Nat.lt_succ_of_le (Nat.sub_le n m))
        (Eq.symm (Nat.succ_sub_succ_eq_sub n m))))

theorem div_rec_lemma {x y : Nat} (h : 0 < y ∧ y ≤ x) : x - y < x :=
  And.casesOn (motive := fun _ => x - y < x) h
    (fun ypos ylex => Nat.sub_lt (Nat.lt_of_lt_of_le ypos ylex) ypos)

/-- The statement of the private `noConfusion_of_Nat.aux` of `Init.Prelude`. -/
theorem noConfusion_aux (a : Nat) : Bool.rec False True (Nat.beq a a) :=
  Nat.rec (motive := fun a => Bool.rec False True (Nat.beq a a)) True.intro (fun _ ih => ih) a

/-! ## The replaced program -/

/-- A theorem's value replaced from the table `R`; every other declaration unchanged. -/
def replThm (R : List (Name × Lean.Expr)) : ConstantInfo → ConstantInfo
  | .thmInfo v => match R.lookup v.name with
    | some e => .thmInfo { v with value := e }
    | none => .thmInfo v
  | ci => ci

/-- The program `P` without the declarations named in `drop`, with the theorem values of `R`. -/
def replDecls (R : List (Name × Lean.Expr)) (drop : List Name) (P : List ConstantInfo) :
    List ConstantInfo :=
  (P.filter fun ci => !drop.contains ci.name).map (replThm R)

/-- **Every declaration of a replaced program is one of the original**, or a theorem of the
original with another value (same name, level parameters and statement). -/
theorem mem_replDecls {R : List (Name × Lean.Expr)} {drop : List Name} {P : List ConstantInfo}
    {ci : ConstantInfo} (h : ci ∈ replDecls R drop P) :
    ci ∈ P ∨ ∃ v ∈ P.filterMap (fun c => match c with | .thmInfo v => some v | _ => none),
      ∃ e, ci = .thmInfo { v with value := e } := by
  simp only [replDecls, List.mem_map, List.mem_filter] at h
  obtain ⟨c, ⟨hc, -⟩, rfl⟩ := h
  cases c with
  | thmInfo v =>
    simp only [replThm]
    split
    · exact .inr ⟨v, List.mem_filterMap.mpr ⟨_, hc, rfl⟩, _, rfl⟩
    · exact .inl hc
  | _ => exact .inl hc

/-! ## The closure with the replaced values (elaboration time, not trusted) -/

open Middle.FrontProg.Closed.Inst in
/-- `visit` of `#fh_prog` with the values of `R` in place of the theorems' values. -/
partial def visitR (env : Erasure.EnvView) (R : List (Name × Lean.Expr)) (n : Name) :
    StateM (NameSet × Array Name) Unit := do
  let n := (blockOf env n).getD n
  if (← get).1.contains n then return
  modify fun (s, a) => (s.insert n, a)
  match env.find? n with
  | some (.inductInfo iv) =>
    let members : List Name := iv.name :: iv.ctors ++ [mkRecName iv.name]
    for m in members do
      if let some ci := env.find? m then
        for d in depsOf env ci do
          if !members.contains d then visitR env R d
    modify fun (s, a) => (s, (a.push iv.name).append iv.ctors.reverse.toArray |>.push (mkRecName iv.name))
  | some ci =>
    let ds := match R.lookup n with
      | some e => (ci.type.getUsedConstants.toList ++ e.getUsedConstants.toList).filter (· != n)
      | none => depsOf env ci
    for d in ds do
      if d != n then visitR env R d
    modify fun (s, a) => (s, a.push n)
  | none => pure ()

/-- `#repl_prog x := c (old₁ new₁) …`: the table `x_R` of the values of the theorems `newᵢ` for
the declarations `oldᵢ`, and `x_drop`, the names of the closure of `c` that the closure with these
values does not reach. -/
elab "#repl_prog " x:ident " := " c:ident ps:(ppSpace "(" ident ident ")")* : command => do
  let env ← getEnv
  let cn ← liftCoreM <| realizeGlobalConstNoOverload c
  let mut R : List (Name × Lean.Expr) := []
  for p in ps do
    let oid : Lean.Ident := TSyntax.mk p.raw[1]
    let priv := Name.mkNum `_private.Init.Prelude 0 ++ oid.getId
    let old ← if (env.find? priv).isSome then pure priv
      else liftCoreM <| realizeGlobalConstNoOverload oid
    let new ← liftCoreM <| realizeGlobalConstNoOverload (TSyntax.mk p.raw[2] : Lean.Ident)
    match env.find? new with
    | some (.thmInfo v) => R := R ++ [(old, v.value)]
    | _ => throwError "repl_prog: {new} is not a theorem"
  -- the view of `#fh_prog`: the bodies of the recursive definitions are those of the rule of `EqDef.lean`
  let view ← liftTermElabM <| Middle.FrontProg.Closed.Inst.visitView cn
  let ((), (_, order0)) := (Middle.FrontProg.Closed.Inst.visit view cn).run ({}, #[])
  let ((), (_, order1)) := (visitR view R cn).run ({}, #[])
  let drop := order0.toList.filter fun n => !order1.contains n
  let ns ← getCurrNamespace
  let mk (suffix : String) (ty val : Lean.Expr) : CommandElabM Unit :=
    liftCoreM <| addAndCompile <| .defnDecl
      { name := ns ++ x.getId.appendAfter suffix, levelParams := List.nil, type := ty, value := val,
        hints := .abbrev, safety := .safe }
  mk "_R" (toTypeExpr (List (Name × Lean.Expr))) (toExpr R)
  mk "_drop" (toTypeExpr (List Name)) (toExpr drop)
  logInfo m!"{R.length} values replaced, {drop.length} declarations dropped: {drop}"

end EraseProof.MachineEnv.DivRepl
