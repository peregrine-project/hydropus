import ConLeche.OleanInput
import Middle.ComposeK.Iface18.Ckpt

/-!
# The run of the source evaluator with its conversion checks proved apart

`evalOn` (`Iface18/Ckpt.lean`) runs `evalMA` with the oracle `cvOf`, which decides a conversion of the
generated environment at every call of a function that is compiled through its pre-definition. In one kernel
evaluation all these checks stay in memory together. Here each check is a theorem of its own, and the run
looks the answers up in a table.

* `Query`: the arguments of one call of the oracle; `tabOrc T orc`: the oracle `orc` with the queries of `T`
  answered by the table. If `orc` accepts the queries of `T`, then `tabOrc T orc = orc` (`tabOrc_eq`), so the
  run with the table is the run without it (`evalOn_of_tab`), at the same statement;
* `#orc_tab T : s, fuel`: the queries of the run of `s`, computed by compiled code. Not trusted: a query that
  is missing is computed by `orc`, and one that is wrong has no theorem.

Counterpart: none.
-/

open Lean Elab Command Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed
open Middle.FrontProg.EnvLit EraseProof.Machine EraseProof.ProgModel.Gen
open Metalean (EnvWF Env Sigs)

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface18

/-- The arguments of a call of the conversion oracle: the function, its levels, its evaluated arguments. -/
abbrev Query := Name × List Level × List Lean.Expr

/-- Structural equality of lists of terms. -/
def exprsEqL : List Lean.Expr → List Lean.Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => exprEqL a b && exprsEqL as bs
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem exprsEqL_sound : ∀ {as bs : List Lean.Expr}, exprsEqL as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    rw [exprEqL_sound h1, exprsEqL_sound h2]
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h

/-- Structural equality of queries. -/
def qEqB (p q : Query) : Bool := p.1 == q.1 && (levelsEqL p.2.1 q.2.1 && exprsEqL p.2.2 q.2.2)

theorem qEqB_sound {p q : Query} (h : qEqB p q = true) : p = q := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.1 h2
  exact Prod.ext (eq_of_beq h1) (Prod.ext (levelsEqL_sound h2) (exprsEqL_sound h3))

/-- The oracle `orc` with the queries of `T` answered `true`. -/
def tabOrc (T : List Query) (orc : Name → List Level → List Lean.Expr → Bool) :
    Name → List Level → List Lean.Expr → Bool :=
  fun c us as => T.any (fun q => qEqB q (c, us, as)) || orc c us as

/-- **The table does not change the oracle** when the oracle accepts its queries. -/
theorem tabOrc_eq {T : List Query} {orc : Name → List Level → List Lean.Expr → Bool}
    (h : ∀ q ∈ T, orc q.1 q.2.1 q.2.2 = true) : tabOrc T orc = orc := by
  funext c us as
  unfold tabOrc
  by_cases ht : T.any (fun q => qEqB q (c, us, as)) = true
  · obtain ⟨q, hq, he⟩ := List.any_eq_true.1 ht
    obtain rfl := qEqB_sound he
    rw [ht, h _ hq]; rfl
  · rw [Bool.eq_false_iff.2 ht, Bool.false_or]

/-- The oracle of `evalOn`. -/
def orcOn (s : FrontSrc) {ζ : Sigs} (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) :
    Name → List Level → List Lean.Expr → Bool :=
  cvOf 300 300 E B hE (evalEnvOf s.view s.cfg s.P)

/-- The oracle at the query `i` of `T`. -/
def askAt (s : FrontSrc) (T : List Query) {ζ : Sigs} (E : Env ζ) (hE : EnvWF E) (B : Binds ζ)
    (i : Nat) : Bool :=
  match T[i]? with
  | some q => orcOn s E hE B q.1 q.2.1 q.2.2
  | none => true

/-- `evalOn` with the table `T`. -/
def evalOnT (s : FrontSrc) (T : List Query) (fuel n : Nat) {ζ : Sigs} (E : Env ζ) (hE : EnvWF E)
    (B : Binds ζ) : Bool :=
  runsTo (evalMA (evalEnvOf s.view s.cfg s.P) (tabOrc T (orcOn s E hE B)) fuel s.e) n

/-- **The run of the source from the run with the table**, the queries proved apart. -/
theorem evalOn_of_tab {s : FrontSrc} {T : List Query} {fuel n : Nat} {ζ : Sigs} {E : Env ζ}
    {hE : EnvWF E} {B : Binds ζ} (hq : ∀ i < T.length, askAt s T E hE B i = true)
    (hr : evalOnT s T fuel n E hE B = true) : evalOn s fuel n ζ E hE B = true := by
  unfold evalOnT at hr
  rw [tabOrc_eq (fun q h => ?_)] at hr
  · exact hr
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
    have := hq i hi
    unfold askAt at this
    rwa [List.getElem?_eq_getElem hi] at this

/-! ## The queries of a run -/

unsafe def queriesImpl (s : FrontSrc) (fuel : Nat) : IO (List Query) := do
  let ref ← IO.mkRef (List.nil : List Query)
  let orc := fun c us as =>
    match unsafeIO (ref.modify fun l =>
      if l.any (fun q => qEqB q (c, us, as)) then l else (c, us, as) :: l) with
    | .ok _ => true
    | .error _ => false
  if (evalMA (evalEnvOf s.view s.cfg s.P) orc fuel s.e).isSome then return (← ref.get).reverse
  else throw (IO.userError "orc_tab: the run gives no value")

/-- The queries of the run of `s`, in the order of the run, with every query accepted. -/
@[implemented_by queriesImpl]
opaque queries (s : FrontSrc) (fuel : Nat) : IO (List Query)

unsafe def evalQsImpl (e : Lean.Expr) : MetaM (IO (List Query)) :=
  Meta.evalExpr (IO (List Query)) (.app (mkConst ``IO) (toTypeExpr (List Query))) e

@[implemented_by evalQsImpl]
opaque evalQs (e : Lean.Expr) : MetaM (IO (List Query))

/-- `#orc_tab T : s, fuel`: the definition `T : List Query` of the queries of the run of `s`. -/
elab "#orc_tab " x:ident " : " s:ident ", " fuel:num : command => do
  let ns ← getCurrNamespace
  liftTermElabM do
    let e ← Term.elabTermEnsuringType (← `(queries $s $fuel)) none
    Term.synthesizeSyntheticMVarsNoPostponing
    let T ← (← evalQs (← instantiateMVars e))
    addDecl <| .defnDecl
      { name := ns ++ x.getId, levelParams := List.nil, type := toTypeExpr (List Query),
        value := toExpr T, hints := .abbrev, safety := .safe }
    logInfo m!"{T.length} queries: {T.map (·.1)}"

end Middle.ComposeK.Iface19
