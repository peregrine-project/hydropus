import Middle.LcnfCert.Lit.Run
import EraseProof.MachineEnv.EnvBuildD

/-!
# The run for large literals, computed

`litRun? fs p H nm ks` computes a `LitRun` of the program `p` (`Run.lean`), or names the step that fails. `ks` are the large literals; the
program has the definitions `nm K := K`.
-/

open Lean Erasure EraseProof
open Metalean (Defeq EnvWF)
open EraseProof.MachineEnv.Lazy
open EraseProof.MachineEnv.Lit (bigLits)
open Middle.AllProg
open NaturalModel.AdeqUni.Eval (natDeclB natIndE)

namespace LcnfGen.Lit

local notation "[]" => List.nil

/-- The large literals of a term. -/
def litsOf (e : Lean.Expr) : List Nat := bigLits peanoMaxLiteral e []

/-! ## The definitions of the literals -/

/-- The name of the definition whose value is the literal `K`; not `_hydropus_lit.K`, which the proofs of replacements declare (`Inline/Hyd/Repl.lean`). -/
def litName (K : Nat) : Name := .str (.str .anonymous "_hydropus_largeLit") (toString K)

/-- The definition whose value is the literal `K`. -/
def litDef (K : Nat) : ConstantInfo :=
  .defnInfo { name := litName K, levelParams := [], type := .const ``Nat [], value := .lit (.natVal K), hints := .abbrev, safety := .safe }

/-- The large literals in the definitions of a source, in the terms that the eraser reads. -/
def sourceLits (s : Middle.FrontProg.Closed.FrontSrc) : List Nat :=
  s.names.foldl (init := []) fun acc n => match s.view.find? n with
    | some (.defnInfo d) => bigLits peanoMaxLiteral ((preDef? s.view s.cfg (.defnInfo d)).getD d.value) acc
    | _ => acc

/-- `new` after the block of `Nat` in the names of a source, which are in the order of the checker, the last declaration first. -/
def afterNat (names new : List Name) : List Name :=
  let nat (n : Name) : Bool := n == ``Nat || n == ``Nat.zero || n == ``Nat.succ || n == ``Nat.rec
  names.takeWhile (!nat ·) ++ new ++ names.dropWhile (!nat ·)

/-- **The source with a definition for each large literal**, after the block of `Nat`. The source itself, if it has no large literal, or if a
declaration has the name of such a definition. -/
def withLits (s : Middle.FrontProg.Closed.FrontSrc) : Middle.FrontProg.Closed.FrontSrc :=
  let ks := sourceLits s
  if ks.isEmpty || ks.any (fun K => (s.view.find? (litName K)).isSome) then s else
  let new := ks.map litName
  let tbl : Std.HashMap Name ConstantInfo := ks.foldl (fun m K => m.insert (litName K) (litDef K)) {}
  { s with
    names := afterNat s.names new
    view := { s.view with find? := fun n => match tbl[n]? with
      | some ci => some ci
      | none => s.view.find? n } }

/-! ## The run -/

/-- What an item is in the program. -/
def ItemSrc (p : AdeqProg) (it : Item) : Prop :=
  findDecl p.P it.c = some (.defnInfo it.d) ∧ it.d.levelParams = [] ∧
    ((it.rc = false ∧ preDef? p.view p.cfg (.defnInfo it.d) = none ∧ it.b = it.d.value) ∨
      (it.rc = true ∧ preDef? p.view p.cfg (.defnInfo it.d) = some it.b))

/-- The item of a definition, `none` if the eraser reads no large literal in it. -/
def itemOf (p : AdeqProg) (c : Name) : Except String (Option {it : Item // ItemSrc p it}) :=
  match hc : findDecl p.P c with
  | some (.defnInfo d) => match hp : preDef? p.view p.cfg (.defnInfo d) with
    | some b =>
      let ks := litsOf b
      if ks.isEmpty then .ok none else
      if hl : d.levelParams = [] then .ok (some ⟨⟨c, ks, d, true, b⟩, hc, hl, .inr ⟨rfl, hp⟩⟩)
      else .error s!"`{c}` has universe parameters and a large literal"
    | none =>
      let ks := litsOf d.value
      if ks.isEmpty then .ok none else
      if hl : d.levelParams = [] then .ok (some ⟨⟨c, ks, d, false, d.value⟩, hc, hl, .inl ⟨rfl, hp, rfl⟩⟩)
      else .error s!"`{c}` has universe parameters and a large literal"
  | _ => .ok none

/-- What the constant of a literal is in the program. -/
def LitSrc (p : AdeqProg) (nm : Nat → Name) (K : Nat) : Prop :=
  ∃ d : DefinitionVal, findDecl p.P (nm K) = some (.defnInfo d) ∧ d.value = .lit (.natVal K) ∧ preDef? p.view p.cfg (.defnInfo d) = none

def litSrc? (p : AdeqProg) (nm : Nat → Name) (K : Nat) : Option (PLift (LitSrc p nm K)) :=
  match hc : findDecl p.P (nm K) with
  | some (.defnInfo d) => match hv : d.value with
    | .lit (.natVal k) => match hp : preDef? p.view p.cfg (.defnInfo d) with
      | none => if h : k = K then some ⟨d, hc, by rw [hv, h], hp⟩ else none
      | some _ => none
    | _ => none
  | _ => none

/-- A list of proofs for all members. -/
def forAll? {α : Type} {Q : α → Prop} (f : (a : α) → Option (PLift (Q a))) : (l : List α) → Option (PLift (∀ a ∈ l, Q a))
  | [] => some ⟨fun _ h => nomatch h⟩
  | a :: l => match f a, forAll? f l with
    | some ⟨h⟩, some ⟨h'⟩ => some ⟨fun b hb => by
        cases hb with
        | head => exact h
        | tail _ hb => exact h' b hb⟩
    | _, _ => none

/-- Two parts of the program with the same names are the same. -/
theorem subEnv_eq {P : List ConstantInfo} : ∀ {a b : List ConstantInfo}, SubEnv a P → SubEnv b P → a.map (·.name) = b.map (·.name) → a = b
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp at h
  | x :: a, y :: b, ha, hb, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have h1 := ha x (.head _)
    have h2 := hb y (.head _)
    rw [h.1, h2] at h1
    cases h1
    rw [subEnv_eq (fun c hc => ha c (.tail _ hc)) (fun c hc => hb c (.tail _ hc)) h.2]

theorem closureX_eq {p : AdeqProg} (H : AdeqHypB p) {ext : List Name} {e : Lean.Expr} (ht : ∃ t T, TrM p.E p.B [] .nil [] e t ∧ p.E[.nil] ⊢ t : T)
    {decls decls' : List ConstantInfo} (h : collectDeps p.view p.cfg e = .ok decls)
    (h' : collectDeps (viewX p.view ext) (cfgX p.cfg) e = .ok decls') (hn : decls'.map (·.name) = decls.map (·.name)) :
    collectDeps (viewX p.view ext) (cfgX p.cfg) e = .ok decls := by
  obtain ⟨t, T, ht, -⟩ := ht
  have hpreX := preDefsB_viewX H.henv H.hpre ext
  rw [← subEnv_eq (collectDeps_sub H.henv (view := viewX p.view ext) (cfg := cfgX p.cfg) H.hview hpreX ht h') (collectDeps_sub H.henv H.hview H.hpre ht h) hn]
  exact h'

theorem itemOK_of {p : AdeqProg} {decls : List ConstantInfo} {ks : List Nat} {it : Item} (hsub : SubEnv decls p.P) (hs : ItemSrc p it)
    (h1 : (findDecl decls it.c).isSome = true) (h2 : ∀ K ∈ it.ks, K ∈ ks) (h3 : (evalEnvOf p.view p.cfg decls).isAtom it.c = false)
    (h4 : (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ it.c).isNone = true) : ItemOK p decls ks it :=
  ⟨by rw [Extend.findDecl_agree hsub h1]; exact hs.1, hs.2.1, h2, hs.2.2, h3, h4⟩

theorem litOK_of {p : AdeqProg} {decls : List ConstantInfo} {nm : Nat → Name} {K : Nat} (hsub : SubEnv decls p.P) (hs : LitSrc p nm K)
    (h1 : (findDecl decls (nm K)).isSome = true) (h2 : ((evalEnvOf p.view p.cfg decls).casesOn? (nm K)).isNone = true) : LitOK p decls nm K := by
  obtain ⟨d, a, b, c⟩ := hs
  exact ⟨⟨d, by rw [Extend.findDecl_agree hsub h1]; exact a, b, c⟩, h2⟩

/-- The positions of the program's constants, the oldest first. -/
def rankOf (P : List ConstantInfo) : Std.HashMap Kername Nat :=
  P.reverse.zipIdx.foldl (fun m (ci, i) => m.insert (toKername ci.name) i) {}

/-- **The run, computed.** `fs`: the fuels of the type checker. -/
def litRun? (fs : List Nat) (p : AdeqProg) (H : AdeqHypB p) (nm : Nat → Name) : Except String (LitRun p) := do
  let decls₀ ← match collectDeps p.view p.cfg p.e with
    | .ok ds => .ok ds
    | .error e => .error s!"frontCompile: {e.describe}"
  let its ← decls₀.filterMapM fun ci => itemOf p ci.name
  let ks := (its.flatMap (·.1.ks)).eraseDups
  let is := its.map (·.1)
  let some ⟨hks⟩ := forAll? (Q := LitSrc p nm) (litSrc? p nm) ks | .error "large literals: a constant for a literal is not in the program"
  let e := runTerm p nm is
  let some ⟨hty⟩ := fs.findSome? (fun f => (declAt H.henv H.hwf f [] (.const ``Nat []) e).map fun r =>
      (⟨r.1.2.1, r.1.1, r.2.2.1, r.2.2.2.2⟩ : PLift (∃ t T, TrM p.E p.B [] .nil [] e t ∧ p.E[.nil] ⊢ t : T)))
    | .error "large literals: the term with the literals as variables is not typed"
  let ext := is.map (·.c) ++ ks.map nm
  match hc : collectDeps p.view p.cfg e, hcX : collectDeps (viewX p.view ext) (cfgX p.cfg) e with
  | .error e, _ => .error s!"frontCompile: {e.describe}"
  | _, .error e => .error s!"frontCompile: {e.describe}"
  | .ok decls, .ok decls' =>
  if hn : decls'.map (·.name) = decls.map (·.name) then
  match he : erasePure (viewX p.view ext) (cfgX p.cfg) decls e with
  | .error e => .error s!"frontCompile: {e.describe}"
  | .ok (.untyped _ none, _) => .error "frontCompile: no main term"
  | .ok (.untyped L (some main), inl) =>
  match hs : splitR (is.length + 1) main with
  | none => .error "large literals: the main term of the run"
  | some (_, []) => .error "large literals: the arguments of the run's term"
  | some (hd, tb :: rs) =>
  match hz : zeroUnder hd with
  | none => .error "large literals: the head of the run's term"
  | some i =>
  if hi : i = natIndE then
  match hT : itemTbl nm (is.zip rs) with
  | none => .error "large literals: the body of a definition"
  | some tbl =>
  let rk := rankOf p.P
  let bound := p.P.length + 1
  let rank : Kername → Nat := fun k => (rk[k]?).getD bound
  match hlog : p.cfg.extern with
  | .preferAxiom => .error "large literals: configuration"
  | .preferLogical =>
  if hl : (ks.all fun K => (findDecl decls (nm K)).isSome && ((evalEnvOf p.view p.cfg decls).casesOn? (nm K)).isNone &&
      (lookupConst L (toKername (nm K))).isSome) = true then
  if hit : (is.all fun it => (findDecl decls it.c).isSome && it.ks.all (fun K => ks.contains K) &&
      !(evalEnvOf p.view p.cfg decls).isAtom it.c && (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ it.c).isNone) = true then
  if hd' : ((is.zip rs).all fun e => letDepth e.1.ks.length e.2 &&
      constsOK (fun k => decide (rank k < rank (toKername e.1.c))) (if e.1.rc = true then constF (some (toKername e.1.c)) fixV e.2 else e.2)) = true then
  if hr : rankB rank (ofTbl (litTbl nm ks tbl)) L = true then
  if hm : constsOK (fun k => decide (rank k < bound)) tb = true then
  if hct : natCtorsB L natIndE = true then
  if hN : natDeclB decls = true then
    have hsub : SubEnv decls p.P := by
      obtain ⟨t, T, ht, -⟩ := hty
      exact collectDeps_sub H.henv H.hview H.hpre ht hc
    .ok {
      nm, ks, its := is, decls, L, main, hd, tb, rs, inl, tbl, rank, bound
      logical := hlog, typed := hty, closure := hc, closureX := closureX_eq H hty hc hcX hn, erased := he, split := hs, zero := by rw [hz, hi]
      litsOK := fun K hK => by
        have h := List.all_eq_true.1 hl K hK
        simp only [Bool.and_eq_true] at h
        exact litOK_of hsub (hks K hK) h.1.1 h.1.2
      itemsOK := fun it hi => by
        have h := List.all_eq_true.1 hit it hi
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.contains_iff_mem] at h
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hi
        exact itemOK_of hsub a.2 h.1.1.1 h.1.1.2 h.1.2 h.2
      depth := fun e he => by
        have h := List.all_eq_true.1 hd' e he
        rwa [Bool.and_eq_true] at h
      table := hT, ranks := hr, rankMain := hm, ctors := hct, natD := hN
      declared := fun K hK => by
        have h := List.all_eq_true.1 hl K hK
        simp only [Bool.and_eq_true] at h
        exact h.2 }
  else .error "large literals: Nat in the closure"
  else .error "large literals: Nat in the λ□ environment"
  else .error "large literals: the order of the constants in the main term"
  else .error "large literals: the order of the constants in a body"
  else .error "large literals: the term of a definition"
  else .error "large literals: a definition is no function or value that the eraser keeps"
  else .error "large literals: a literal is not in the λ□ environment"
  else .error "large literals: Nat"
  else .error "large literals: the closures of the two configurations differ"

end LcnfGen.Lit
