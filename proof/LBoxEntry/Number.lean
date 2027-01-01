import Middle.Inline.Hyd.Fast.Red
import LBoxEntry.FoTree
import Middle.LPure.Link.Correct
import Middle.Shrink.Red.Opt
import Middle.Shrink.Unrec.Files

/-!
# The number that a λ□ program computes, in λpure

`routeLB` ends in the emitter without reference counts. This file goes from a λ□ program to the λpure program that the route with
counts takes (`Middle.Inline.Hyd.Route`), which asks for a program whose entry returns a number.

* `pureLB k p bo`: the first half of `routeLB`: the source checks, the λ□ passes, `natChecks`, pass B and the λpure passes. Before the λ□ passes
  recursors that do not use their induction hypotheses become case distinctions (`Middle.Unrec.unrecProg`), and after them come the optional ones
  that `bo` selects (`Middle/Shrink/Red/Box.lean`). Other than `routeLB` it removes the type parameters of constructors (`keepPar`).
* `LRes`: how the result is a number: a machine integer (`.value`), a number of a type like Rocq's `nat` (`.unary`), a Boolean, with
  `true` as 1 (`.bool`), or the program is a function on such unary numbers, applied to `m` (`.apply m`). `LBComputes p r n` says this for a
  program `p` of λ□, with MetaRocq's evaluation.
* `inputLB r p`: the λ□ program that is compiled: `p`, `p` applied to a number, or a `case` on `p`.
* `unaryDs ds`: the entry of `ds` with the reader `LP.toNat` of unary numbers around it, and the declarations that it reaches.
* `numLB k r p bo`: these together. **`numLB_correct`**: if `numLB k r p bo = .ok ds` and `p` computes `n`, then the entry of `ds` returns `n`.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open LcnfProof.Impure
open LcnfProof.PassB (mainName)
open LcnfProof.PassB.N (LBEvalS RNatS natPrimsB)
open Middle.LPure.Link

namespace LBoxEntry

/-! ## From λ□ to λpure -/

/-- **The keep set for λ□ files**: the constructors lose their type parameters, which are `□` and would fill a field of every cell of a list or a
pair. The blocks of `natKeep` stay as they are, and so do those without parameters, where there is nothing to remove. The type of a number in
unary is one of these (`keepPar_of_isNatB`), so the number that is read at the end does not change. -/
def keepPar (L : GlobalDeclarations) : Middle.LBoxNat.Keep := fun kn =>
  Middle.LBoxNat.natKeep kn || match L.find? (·.1 == kn) with
    | some (_, .inductiveDecl m) => m.npars == 0
    | _ => true

theorem keepsRes_keepPar (L : GlobalDeclarations) : Middle.LBoxNat.KeepsRes RNatS (keepPar L) := fun i h => by
  simp [keepPar, Middle.LBoxNat.keepsRes_natKeep i h]

/-- The first half of `routeLB`, up to the λpure passes, with the keep set `K` for the parameters of constructors and with the optional λ□ passes
`bo` after those of `routeLB`; the output of the λ□ passes is returned too. -/
def pureLBK (K : Middle.LBoxNat.Keep) (k : Nat) (p : GlobalDeclarations × LBTerm) (bo : Middle.Red.BoxOpts) :
    Except String ((GlobalDeclarations × LBTerm) × Array (Decl .impure)) :=
  if srcOK p.1 p.2 = false then .error "source: check srcOK is false" else
  if Middle.LBoxNat.frontCheckR RNatS p = false then .error "source: check frontCheckR is false" else
  match (Middle.LBoxNat.m4ProgK K k (Middle.Unrec.unrecProg k p)).map (Middle.Red.optBoxK K bo k) with
  | none => .error "λ□ passes: no program"
  | some q =>
    if LcnfProof.PassB.N.natChecks q.1 q.2 = false then .error "check natChecks is false" else
    match LcnfProof.PassB.N.passBOut q.1 q.2 with
    | .error _ => .error "pass B failed"
    | .ok out => .ok (q, Middle.M4.m4Ds out.decls)

/-- `pureLBK` without the type parameters of constructors (`keepPar`). A program that is refused so, such as one with a constructor that is
applied to only a part of its parameters, is compiled with them (`keepAll`). Without `bo` there are no optional passes. -/
def pureLB (k : Nat) (p : GlobalDeclarations × LBTerm) (bo : Middle.Red.BoxOpts := .off) :
    Except String ((GlobalDeclarations × LBTerm) × Array (Decl .impure)) :=
  match pureLBK (keepPar p.1) k p bo with
  | .ok r => .ok r
  | .error _ => pureLBK keepAll k p bo

/-! ## Numbers in λ□ -/

/-- The number `n` of the inductive type `i`, with the constructors 0 for zero and 1 for the successor. -/
def unaryT (i : InductiveId) : Nat → LBTerm
  | 0 => .construct i 0 List.nil
  | n + 1 => .app (.construct i 1 List.nil) (unaryT i n)

/-- The number of parameters and fields of a constructor. -/
def arityLB (L : GlobalDeclarations) (i : InductiveId) (c : Nat) : Option Nat :=
  (lookupCtor L i c).map fun (m, _, b) => m.npars + b.nargs

/-- The type `i` has the shape of Rocq's `nat`: the constructor 0 has no argument, and the constructor 1 has one. -/
def isNatB (L : GlobalDeclarations) (i : InductiveId) : Bool :=
  arityLB L i 0 == some 0 && arityLB L i 1 == some 1

/-- A type with the shape of Rocq's `nat` has no parameters. -/
theorem isNatB_npars {L : GlobalDeclarations} {i : InductiveId} (hi : isNatB L i = true) :
    ∃ m, L.find? (·.1 == i.mutualBlockName) = some (i.mutualBlockName, .inductiveDecl m) ∧ m.npars = 0 := by
  simp only [isNatB, Bool.and_eq_true, beq_iff_eq] at hi
  have h := hi.1
  unfold arityLB lookupCtor lookupInd at h
  cases hf : L.find? (·.1 == i.mutualBlockName) with
  | none => simp [hf] at h
  | some e =>
    obtain ⟨k, d⟩ := e
    have hk : k = i.mutualBlockName := by simpa using List.find?_some hf
    subst hk
    cases d with
    | constantDecl _ => simp [hf] at h
    | inductiveDecl m =>
      refine ⟨m, rfl, ?_⟩
      rw [hf] at h
      cases ho : m.bodies[i.idx]? with
      | none => simp [ho] at h
      | some o =>
        cases hc : o.ctors[0]? with
        | none => simp [ho, hc] at h
        | some b => simp [ho, hc] at h; exact h.1

theorem keepPar_of_isNatB {L : GlobalDeclarations} {i : InductiveId} (hi : isNatB L i = true) :
    keepPar L i.mutualBlockName = true := by
  obtain ⟨m, hf, h0⟩ := isNatB_npars hi
  simp [keepPar, hf, h0]

/-- The types of a program with the name `nat` and the shape of Rocq's `nat`. -/
def natsOf (L : GlobalDeclarations) : List InductiveId :=
  L.filterMap fun (k, _) =>
    if k.id.toLower == "nat" && isNatB L ⟨k, 0⟩ then some ⟨k, 0⟩ else none

/-- The type `nat` of a program, if there is exactly one. -/
def natOf? (L : GlobalDeclarations) : Option InductiveId :=
  match natsOf L with
  | .cons i .nil => some i
  | _ => none

/-- Two constructors `true` and `false` without arguments, of a type that is not a proposition; the result says whether `true` is the
first. -/
def boolShape? (L : GlobalDeclarations) (i : InductiveId) : Option Bool :=
  match lookupInd L i with
  | some (m, o) => match o.ctors with
    | [a, b] =>
      if m.npars = 0 ∧ o.propositional = false ∧ a.nargs = 0 ∧ b.nargs = 0 then
        if a.name = "true" ∧ b.name = "false" then some true
        else if a.name = "false" ∧ b.name = "true" then some false else none
      else none
    | _ => none
  | none => none

/-- The types of a program with the name `bool` and a shape. -/
def boolsOf (L : GlobalDeclarations) : List (InductiveId × Bool) :=
  L.filterMap fun (k, _) =>
    if k.id.toLower == "bool" then (boolShape? L ⟨k, 0⟩).map (Prod.mk ⟨k, 0⟩) else none

/-- The type `bool` of a program and its shape, if there is exactly one. -/
def boolOf? (L : GlobalDeclarations) : Option (InductiveId × Bool) :=
  match boolsOf L with
  | .cons x .nil => some x
  | _ => none

/-- Why there is not exactly one type `s`, if `n` were found. -/
def typeMsg (s : String) (n : Nat) : String :=
  if n = 0 then s!"the program has no type `{s}`" else s!"the program has {n} types `{s}`, and the option `result` does not say which"

/-- How the result of a λ□ program is a number. -/
inductive LRes where
  /-- A machine integer. -/
  | value
  /-- A number of a type like Rocq's `nat`. -/
  | unary
  /-- A Boolean: `true` is 1. -/
  | bool
  /-- The program is a function from and to unary numbers; the result is its value at `m`. -/
  | apply (m : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- **What a λ□ program computes**: the number `n`, read from its value as `r` says. The evaluation is the transcription of MetaRocq's. -/
def LBComputes (p : GlobalDeclarations × LBTerm) : LRes → Nat → Prop
  | .value, n => n ≤ smallMax ∧ LBEval defaultFlags p.1 p.2 (primN n)
  | .unary, n => ∃ i, isNatB p.1 i = true ∧ LBEval defaultFlags p.1 p.2 (unaryT i n)
  | .bool, n => ∃ i t b, boolOf? p.1 = some (i, t) ∧
      LBEval defaultFlags p.1 p.2 (.construct i (if b = t then 0 else 1) List.nil) ∧ n = b.toNat
  | .apply m, n => ∃ i j, natOf? p.1 = some i ∧ isNatB p.1 j = true ∧
      LBEval defaultFlags p.1 (.app p.2 (unaryT i m)) (unaryT j n)

/-- `case e of | c₀ => t | c₁ => 1 - t`, for a Boolean `e` whose first constructor is `t`. -/
def boolCase (i : InductiveId) (t : Bool) (e : LBTerm) : LBTerm :=
  .case (i, 0) e (.cons (.nil, primN t.toNat) (.cons (.nil, primN (!t).toNat) .nil))

/-- The program that is compiled, and whether its value is a unary number (`true`) or a machine integer. -/
def inputLB (p : GlobalDeclarations × LBTerm) : LRes → Except String ((GlobalDeclarations × LBTerm) × Bool)
  | .value => .ok (p, false)
  | .unary => .ok (p, true)
  | .bool => match boolOf? p.1 with
    | some (i, t) => .ok ((p.1, boolCase i t p.2), false)
    | none => .error (typeMsg "bool" (boolsOf p.1).length)
  | .apply m => match natOf? p.1 with
    | some i => .ok ((p.1, .app p.2 (unaryT i m)), true)
    | none => .error (typeMsg "nat" (natsOf p.1).length)

/-- The inductive types of `L'` are those of `L`, with the same numbers of fields. A type without parameters in `L` has none in `L'`; the
parameters of another type may be gone (`keepPar`). -/
def sameArB (L L' : GlobalDeclarations) : Bool :=
  L'.all fun (k, d) => match d with
    | .inductiveDecl m' => match L.find? (·.1 == k) with
      | some (_, .inductiveDecl m) => (m.npars != 0 || m'.npars == 0) &&
          m.bodies.map (·.ctors.map (·.nargs)) == m'.bodies.map (·.ctors.map (·.nargs))
      | _ => false
    | .constantDecl _ => true

/-! ## The entry -/

/-- The name of the old entry. -/
def rootName : Name := `LB.main

/-- **The entry reads a unary number.** The declarations that the entry of `ds` reaches, translated by `boxDecl` as in
`Middle.LPure.Link.toHyd`; the old entry with the name `LB.main`; and the entry of `Middle.LPure.Link` for a unary result. -/
def unaryDs (ds : Array (Decl .impure)) : Except String (Array (Decl .impure)) :=
  match ds.find? (·.name == mainName) with
  | none => .error "no entry"
  | some d => match d.value with
    | .extern _ => .error "the entry has no code"
    | .code b =>
      let S := (reach ds mainName).filter (· != mainName)
      if d.params.size = 0 ∧ (refsC b).all S.contains = true ∧ closedB ds S = true ∧
          ds.all (fun e => (natPrimsB e.name).isNone && e.name != toNatName && e.name != rootName) = true then
        .ok ((ds.filter fun e => S.contains e.name).map boxDecl ++
          (mkDecl rootName .nil tobj (boxC .nil b) :: mainOf rootName .unary).toArray)
      else .error "the names that the program reaches were not found, or one is reserved"

/-- **From λ□ to a λpure program that returns a number**, with the optional λ□ passes `bo`. -/
def numLB (k : Nat) (r : LRes) (p : GlobalDeclarations × LBTerm) (bo : Middle.Red.BoxOpts := {}) : Except String (Array (Decl .impure)) :=
  match inputLB p r with
  | .error e => .error e
  | .ok (p', u) => match pureLB k p' bo with
    | .error e => .error e
    | .ok (q, ds) =>
      if u = true then
        if sameArB p'.1 q.1 = true then unaryDs ds else .error "the λ□ passes changed an inductive type"
      else .ok ds

/-! ## The first half -/

/-- `pureLB` is `pureLBK` for a keep set that keeps the blocks of the realizer and all blocks without parameters. -/
theorem pureLB_K {k : Nat} {p q : GlobalDeclarations × LBTerm} {bo : Middle.Red.BoxOpts} {ds : Array (Decl .impure)}
    (h : pureLB k p bo = .ok (q, ds)) :
    ∃ K, pureLBK K k p bo = .ok (q, ds) ∧ Middle.LBoxNat.KeepsRes RNatS K ∧ ∀ kn, keepPar p.1 kn = true → K kn = true := by
  unfold pureLB at h
  split at h
  · rename_i r hr
    exact ⟨_, hr.trans h, keepsRes_keepPar p.1, fun _ h => h⟩
  · exact ⟨_, h, keepsRes_keepAll, fun _ _ => rfl⟩

theorem pureLBK_ok {K : Middle.LBoxNat.Keep} {k : Nat} {p q : GlobalDeclarations × LBTerm} {bo : Middle.Red.BoxOpts}
    {ds : Array (Decl .impure)} (h : pureLBK K k p bo = .ok (q, ds)) :
    srcOK p.1 p.2 = true ∧ Middle.LBoxNat.frontCheckR RNatS p = true ∧
      (∃ q₀, Middle.LBoxNat.m4ProgK K k (Middle.Unrec.unrecProg k p) = some q₀ ∧ Middle.Red.optBoxK K bo k q₀ = q) ∧
      LcnfProof.PassB.N.natChecks q.1 q.2 = true ∧
      ∃ out, LcnfProof.PassB.N.passBOut q.1 q.2 = .ok out ∧ ds = Middle.M4.m4Ds out.decls := by
  unfold pureLBK at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      split at h
      · cases h
      · rename_i q' hm
        split at h
        · cases h
        · rename_i h3
          split at h
          · cases h
          · rename_i out ho
            cases h
            exact ⟨by simpa using h1, by simpa using h2, Option.map_eq_some_iff.mp hm, by simpa using h3, out, ho, rfl⟩

/-- The λ□ passes of `pureLBK K` keep the values that are numbers, or constructor trees of types whose blocks `K` keeps. -/
theorem pureLBK_eval {K : Middle.LBoxNat.Keep} (hK : Middle.LBoxNat.KeepsRes RNatS K) {I : InductiveId → Bool}
    (hKI : ∀ i, I i = true → K i.mutualBlockName = true) {k : Nat} {p q : GlobalDeclarations × LBTerm} {bo : Middle.Red.BoxOpts}
    {w : LBTerm} (hw : Middle.LBoxNat.RArg I w) (hS : LBEvalS RNatS defaultFlags p.1 p.2 w)
    (hc : Middle.LBoxNat.frontCheckR RNatS p = true)
    (hm : ∃ q₀, Middle.LBoxNat.m4ProgK K k (Middle.Unrec.unrecProg k p) = some q₀ ∧ Middle.Red.optBoxK K bo k q₀ = q) :
    LBEvalS RNatS defaultFlags q.1 q.2 w := by
  obtain ⟨q₀, hm, rfl⟩ := hm
  have hU := Middle.Unrec.unrecProg_eval (I := I) k hc w hw hS
  exact Middle.Red.optBoxK_eval hK hKI hw (Middle.LBoxNat.lboxHypV hK hKI k hw hU hm (Middle.Unrec.frontCheckR_unrecProg k hc) w hU)

/-- A first-order value of λ□ is a constructor tree in λpure, if `K` keeps the blocks of its types. With `keepAll` these are all first-order
values (`FoVal.rarg`). -/
theorem pureLBK_fo {K : Middle.LBoxNat.Keep} (hK : Middle.LBoxNat.KeepsRes RNatS K) {I : InductiveId → Bool}
    (hKI : ∀ i, I i = true → K i.mutualBlockName = true) {k : Nat} {p q : GlobalDeclarations × LBTerm} {bo : Middle.Red.BoxOpts}
    {ds : Array (Decl .impure)} {v : LBTerm} (h : pureLBK K k p bo = .ok (q, ds)) (hev : LBEval defaultFlags p.1 p.2 v)
    (hfo : FoVal v) (hw : Middle.LBoxNat.RArg I v) :
    ∃ m w, evalDecl (LcnfProof.PassB.N.progOfDecls ds) m mainName = .ok w ∧ FoTree q.1 v w := by
  obtain ⟨hs, hc, hm, hk, out, hout, rfl⟩ := pureLBK_ok h
  have hS := lbeval_toS hs hev hfo
  have hL := pureLBK_eval hK hKI hw hS hc hm
  have hcomp : E2E.NatE2E.passBN.compile q = .ok out.decls := by
    show (LcnfProof.PassB.N.passBOut q.1 q.2).map (·.decls) = _
    rw [hout]; rfl
  obtain ⟨u, ⟨n, hu⟩, ⟨out', hout', rv, hr, hW⟩, -⟩ := E2E.NatE2E.passBN.correct (p := q) hk hcomp hL
  rw [hout] at hout'
  cases hout'
  obtain ⟨w, ⟨m, hw⟩, hrel⟩ :=
    Middle.M4.pureM4.correct (Middle.M4.pureM4_check _) (Middle.M4.pureM4_compile _) ⟨n, hu⟩
  exact ⟨m, w, hw, fotree_of_reprLB (p := q) ⟨out, u, hout, rfl, ⟨rv, hr, hW⟩, Middle.M4.pureM4_rel hrel⟩ hfo⟩

/-- A first-order value whose types have no parameters is a constructor tree in λpure. -/
theorem pureLB_fo {k : Nat} {p q : GlobalDeclarations × LBTerm} {bo : Middle.Red.BoxOpts} {ds : Array (Decl .impure)} {v : LBTerm}
    (h : pureLB k p bo = .ok (q, ds)) (hev : LBEval defaultFlags p.1 p.2 v) (hfo : FoVal v)
    (hw : Middle.LBoxNat.RArg (fun i => keepPar p.1 i.mutualBlockName) v) :
    ∃ m w, evalDecl (LcnfProof.PassB.N.progOfDecls ds) m mainName = .ok w ∧ FoTree q.1 v w := by
  obtain ⟨K, h, hK, hP⟩ := pureLB_K h
  exact pureLBK_fo hK (fun i => hP i.mutualBlockName) h hev hfo hw

/-- A machine integer is a number in λpure. -/
theorem pureLB_num {k n : Nat} {p q : GlobalDeclarations × LBTerm} {bo : Middle.Red.BoxOpts} {ds : Array (Decl .impure)}
    (h : pureLB k p bo = .ok (q, ds)) (hn : n ≤ smallMax) (hev : LBEval defaultFlags p.1 p.2 (primN n)) :
    Pipeline.Spec.PureN.Eval ds n := by
  obtain ⟨K, h, hK, -⟩ := pureLB_K h
  obtain ⟨hs, hc, hm, hk, out, hout, rfl⟩ := pureLBK_ok h
  have hlt : n < 2 ^ 63 := by rw [smallMax_eq] at hn; omega
  have hsm : LcnfProof.Init.smallLits (primN n) = true := by
    simp only [LcnfProof.Init.smallLits, primN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hn, decide_true]
  have hS : LBEvalS RNatS defaultFlags p.1 p.2 (enc n) := by
    simp only [srcOK, Bool.and_eq_true] at hs
    obtain ⟨⟨⟨hax, hb⟩, hs⟩, hl⟩ := hs
    have h1 := (LcnfProof.Init.bridge (realCorr_none hax) (envOK_of hb) (lbeval_toPD rfl hev) hl).1
    rw [LcnfProof.Init.encT_of_small hs, LcnfProof.Init.encT_of_small hsm] at h1
    rw [enc_small hn]
    exact h1
  have hL := pureLBK_eval hK (I := fun _ => false) (fun _ h => by cases h) (Middle.LBoxNat.rarg_enc n) hS hc hm
  obtain ⟨-, m, hw⟩ := LcnfProof.PassB.N.lbox_to_pure_nat_num hL hk hout
  obtain ⟨w, ⟨m', hw'⟩, hrel⟩ :=
    Middle.M4.pureM4.correct (Middle.M4.pureM4_check _) (Middle.M4.pureM4_compile _) ⟨m, hw⟩
  rw [(Middle.M4.pureM4_rel hrel).num] at hw'
  exact ⟨m', hw'⟩

/-! ## Unary numbers -/

theorem unaryT_fo (i : InductiveId) : ∀ n, FoVal (unaryT i n)
  | 0 => .ctor (xs := .nil) (fun _ h => by cases h)
  | n + 1 => .ctor (xs := [unaryT i n]) (fun x h => by
      rw [List.mem_singleton] at h; subst h; exact unaryT_fo i n)

/-- A number in unary is a tree of constructors of the type `i`. -/
theorem unaryT_rarg {I : InductiveId → Bool} {i : InductiveId} (hi : I i = true) : ∀ n, Middle.LBoxNat.RArg I (unaryT i n)
  | 0 => .ctor (xs := .nil) hi (fun _ h => by cases h)
  | n + 1 => .ctor (xs := [unaryT i n]) hi (fun x h => by
      rw [List.mem_singleton] at h; subst h; exact unaryT_rarg hi n)

theorem sameArB_arity {L L' : GlobalDeclarations} (h : sameArB L L' = true) {i : InductiveId} (hi : isNatB L i = true) {c a : Nat}
    (ha : arityLB L' i c = some a) : arityLB L i c = some a := by
  obtain ⟨m₀, hm₀, h0⟩ := isNatB_npars hi
  unfold arityLB lookupCtor lookupInd at ha ⊢
  cases hf : L'.find? (·.1 == i.mutualBlockName) with
  | none => simp [hf] at ha
  | some e =>
    obtain ⟨k, d⟩ := e
    have hk : k = i.mutualBlockName := by simpa using List.find?_some hf
    subst hk
    have := List.all_eq_true.mp h _ (List.mem_of_find?_eq_some hf)
    cases d with
    | constantDecl _ => simp [hf] at ha
    | inductiveDecl m' =>
      simp only at this
      split at this
      · rename_i k' m hm
        rw [hm₀] at hm
        cases hm
        simp only [Bool.and_eq_true, beq_iff_eq, h0, bne_self_eq_false, Bool.false_or] at this
        obtain ⟨h1, h2⟩ := this
        have h3 := congrArg (fun l => (l[i.idx]?).bind (·[c]?)) h2
        simp only [List.getElem?_map] at h3
        rw [hf] at ha
        rw [hm₀]
        cases ho' : m'.bodies[i.idx]? <;> cases ho : m₀.bodies[i.idx]? <;> simp_all
        rename_i o' o
        cases hc' : o'.ctors[c]? <;> cases hc : o.ctors[c]? <;> simp_all
      · cases this

/-- The tree of a unary number is a unary number of λpure. -/
theorem unary_of_foTree {L L' : GlobalDeclarations} (hs : sameArB L L' = true) {i : InductiveId} (hi : isNatB L i = true) :
    ∀ {n : Nat} {w : IVal}, FoTree L' (unaryT i n) w → Unary w n := by
  have har := fun {c a : Nat} => sameArB_arity (c := c) (a := a) hs hi
  simp only [isNatB, Bool.and_eq_true, beq_iff_eq] at hi
  intro n
  induction n with
  | zero =>
    intro w h
    generalize e : unaryT i 0 = t at h
    cases h with
    | box => cases e
    | @ctor ind c xs ws mib oib cb hl hlen hl2 hz =>
      obtain ⟨rfl, rfl, rfl⟩ := Middle.PG.mkApps_ctor_inj (show mkApps (.construct i 0 List.nil) List.nil = _ from e)
      obtain rfl : ws = List.nil := List.length_eq_zero_iff.mp hl2.symm
      exact .zero rfl
    | @part ind c xs ws mib oib cb hl hlen =>
      obtain ⟨rfl, rfl, rfl⟩ := Middle.PG.mkApps_ctor_inj (show mkApps (.construct i 0 List.nil) List.nil = _ from e)
      have := har (c := 0) (a := mib.npars + cb.nargs) (by simp [arityLB, hl])
      rw [hi.1, Option.some.injEq] at this
      simp at hlen; omega
  | succ n ih =>
    intro w h
    generalize e : unaryT i (n + 1) = t at h
    cases h with
    | box => cases e
    | @ctor ind c xs ws mib oib cb hl hlen hl2 hz =>
      obtain ⟨rfl, rfl, rfl⟩ := Middle.PG.mkApps_ctor_inj (show mkApps (.construct i 1 List.nil) (.cons (unaryT i n) .nil) = _ from e)
      match ws, hl2 with
      | .cons w' .nil, _ => exact .succ rfl (ih (hz _ _ (by simp)))
    | @part ind c xs ws mib oib cb hl hlen =>
      obtain ⟨rfl, rfl, rfl⟩ := Middle.PG.mkApps_ctor_inj (show mkApps (.construct i 1 List.nil) (.cons (unaryT i n) .nil) = _ from e)
      have := har (c := 1) (a := mib.npars + cb.nargs) (by simp [arityLB, hl])
      rw [hi.2, Option.some.injEq] at this
      simp at hlen; omega

/-! ## The entry -/

/-- The declarations before the new ones are found first; a name that they do not have is looked up in the new ones. -/
theorem find_unary {ds : Array (Decl .impure)} {S : List Name} {l : List (Decl .impure)} {f : Name}
    (hf : ∀ d ∈ ds, S.contains d.name = true → d.name ≠ f) :
    ((ds.filter fun e => S.contains e.name).map boxDecl ++ l.toArray).find? (·.name == f) = l.find? (·.name == f) := by
  rw [Array.find?_append, Array.find?_map]
  have : (ds.filter fun d => S.contains d.name).find? ((fun d => d.name == f) ∘ boxDecl) = none := by
    rw [Array.find?_eq_none]
    intro d hd
    have := Array.mem_filter.mp hd
    simpa [boxDecl] using hf d this.1 this.2
  rw [this]
  simp

theorem unaryDs_correct {ds ds' : Array (Decl .impure)} (h : unaryDs ds = .ok ds') {m n : Nat} {w : IVal}
    (hv : evalDecl (LcnfProof.PassB.N.progOfDecls ds) m mainName = .ok w) (hu : Unary w n) :
    Pipeline.Spec.PureN.Eval ds' n := by
  unfold unaryDs at h
  split at h
  · cases h
  · rename_i d hd
    split at h
    · cases h
    · rename_i b hb
      dsimp only at h
      split at h
      · rename_i hc
        cases h
        obtain ⟨hp, hr, hcl, hn⟩ := hc
        generalize hS : (reach ds mainName).filter (· != mainName) = S at *
        have hSm : mainName ∉ S := by rw [← hS]; simp
        have hn : ∀ e ∈ ds, natPrimsB e.name = none ∧ e.name ≠ toNatName ∧ e.name ≠ rootName := by
          intro e he
          have := Array.all_eq_true_iff_forall_mem.mp hn e he
          simpa [and_assoc] using this
        -- the declarations of the names in `S` are kept
        have hK : Kept ds ((ds.filter fun e => S.contains e.name).map boxDecl ++
            (mkDecl rootName .nil tobj (boxC .nil b) :: mainOf rootName .unary).toArray) S := by
          refine ⟨?_, ?_, ?_⟩
          · intro f hf d hd
            rw [Array.find?_append, Array.find?_map]
            have : (ds.filter fun d => S.contains d.name).find? ((fun d => d.name == f) ∘ boxDecl) = Option.some d := by
              rw [Array.find?_filter, ← hd]
              congr 1
              funext e
              by_cases he : e.name = f
              · subst he; simp [boxDecl, hf]
              · simp [boxDecl, he]
            rw [this]
            rfl
          · intro f hf
            have h1 : ∀ d ∈ ds, d.name ≠ f := fun d hd e => by
              have := (hn d hd).1
              rw [e] at this; rw [this] at hf; cases hf
            refine ⟨Array.find?_eq_none.mpr fun d hd => by simpa using h1 d hd, ?_⟩
            rw [find_unary fun d hd _ => h1 d hd, List.find?_eq_none]
            intro d hd e
            have e : d.name = f := by simpa using e
            have : d.name = rootName ∨ d.name = mainName ∨ d.name = toNatName := by
              simp only [mainOf, List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with rfl | rfl | rfl
              · exact .inl rfl
              · exact .inr (.inl rfl)
              · exact .inr (.inr rfl)
            clear hv hu hr hcl hd
            rw [e] at this
            rcases this with rfl | rfl | rfl <;> exact absurd hf (by decide)
          · intro f hf d hd g hg
            have hm : d ∈ ds := Array.mem_of_find?_eq_some hd
            have he : d.name = f := by simpa using Array.find?_some hd
            have := Array.all_eq_true_iff_forall_mem.mp hcl d hm
            simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq,
              decide_eq_false_iff_not] at this
            rcases this with h | h
            · exact absurd (he ▸ hf) h
            · exact h g hg
        -- the run of the old entry
        have hv' : evalCode (Middle.M4.progP natPrimsB ds) m .nil b = .ok w := by
          unfold evalDecl at hv
          rw [show (LcnfProof.PassB.N.progOfDecls ds).decl? mainName = some d from hd] at hv
          simp only [hb, Array.size_eq_zero_iff.mp hp] at hv
          exact hv
        obtain ⟨m₁, w', e₁, hw⟩ := (stmt_all hK m).1 .nil .nil .nil b w Middle.LPure.EnvV.nil
          (by simpa using hr) hv'
        generalize hds : ((ds.filter fun e => S.contains e.name).map boxDecl ++
            (mkDecl rootName .nil tobj (boxC .nil b) :: mainOf rootName .unary).toArray) = ds' at *
        have hroot : (LcnfProof.PassB.N.progOfDecls ds').decl? rootName = some (mkDecl rootName .nil tobj (boxC .nil b)) := by
          subst hds
          refine (find_unary fun d hd _ => (hn d hd).2.2).trans ?_
          simp [mkDecl]
        have hnat : (LcnfProof.PassB.N.progOfDecls ds').decl? toNatName = some toNatDecl := by
          subst hds
          refine (find_unary fun d hd _ => (hn d hd).2.1).trans ?_
          simp [mainOf, mkDecl, toNatDecl, show (mainName == toNatName) = false by decide,
            show (rootName == toNatName) = false by decide]
        have hmain : (LcnfProof.PassB.N.progOfDecls ds').decl? mainName = (mainOf rootName .unary).head? := by
          subst hds
          refine (find_unary fun d _ hs e => hSm (by simpa [e] using hs)).trans ?_
          simp [mainOf, mkDecl, show (rootName == mainName) = false by decide]
        obtain ⟨j, ej⟩ := toNat_eval hnat (hK.prim _ (by decide)).2 rfl (hu.rel hw)
        have er : callDecl (LcnfProof.PassB.N.progOfDecls ds') (m₁ + 1) rootName .nil = .ok w' := by
          simp only [callDecl, hroot]
          exact e₁
        refine ⟨m₁ + j + 5, ?_⟩
        unfold evalDecl
        rw [hmain]
        have e1 := callDecl_mono er (show m₁ + 1 ≤ m₁ + j + 3 by omega)
        have e2 := callDecl_mono ej (show j ≤ m₁ + j + 2 by omega)
        simp [mainOf, mkDecl, letO, Middle.LPure.Link.mkLet, evalCode, evalLet, argVals, argVal, e1, e2, Middle.Known.find?_cons_eq, bind,
          LcnfProof.Res.bind, pure, LcnfProof.Res.ofOption]
      · cases h

/-! ## Booleans -/

theorem boolOf?_shape {L : GlobalDeclarations} {i : InductiveId} {t : Bool} (h : boolOf? L = some (i, t)) :
    boolShape? L i = some t := by
  unfold boolOf? at h
  split at h
  · rename_i x hx
    cases h
    have hm : (i, t) ∈ boolsOf L := by rw [hx]; exact List.mem_singleton.mpr rfl
    obtain ⟨⟨k, d⟩, -, h⟩ := List.mem_filterMap.mp hm
    dsimp only at h
    split at h
    · obtain ⟨t', h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      exact h1
    · cases h
  · cases h

/-- The `case` of `inputLB` on a Boolean. -/
theorem bool_case {L : GlobalDeclarations} {i : InductiveId} {t b : Bool} (hs : boolShape? L i = some t) {e : LBTerm}
    (h : LBEval defaultFlags L e (.construct i (if b = t then 0 else 1) List.nil)) :
    LBEval defaultFlags L (boolCase i t e) (primN b.toNat) := by
  unfold boolShape? at hs
  split at hs
  · rename_i m o hl
    split at hs
    · rename_i c₀ c₁ hc
      split at hs
      · rename_i hp
        obtain ⟨h1, h2, h3, h4⟩ := hp
        have key : ∀ (c : Nat) (cb : ConstructorBody) (x : LBTerm), o.ctors[c]? = some cb → cb.nargs = 0 →
            (List.cons (List.nil, primN t.toNat) (.cons (.nil, primN (!t).toNat) .nil))[c]? =
              some ((List.nil : List BinderName), primN b.toNat) →
            LBEval defaultFlags L e (.construct i c List.nil) → LBEval defaultFlags L (boolCase i t e) (primN b.toNat) := by
          intro c cb _ hcb hz hbr hev
          exact .iota (args := .nil) (br := (.nil, primN b.toNat)) rfl hev
            (show _ = some (false, 0, cb) by simp [ctorIsPropParsDecl, lookupCtor, hl, hcb, h1, h2]) hbr
            (by simp [hz]) rfl .prim
        cases b <;> cases t <;> simp at h
        · exact key 0 c₀ .box (by simp [hc]) h3 rfl h
        · exact key 1 c₁ .box (by simp [hc]) h4 rfl h
        · exact key 1 c₁ .box (by simp [hc]) h4 rfl h
        · exact key 0 c₀ .box (by simp [hc]) h3 rfl h
      · cases hs
    · cases hs
  · cases hs

/-! ## The number -/

/-- **The number of a λ□ program.** If `numLB` accepts `p` for the result `r` and `p` computes `n`, then the entry of the λpure
program returns `n`, for every choice `bo` of the optional λ□ passes. -/
theorem numLB_correct {k : Nat} {r : LRes} {p : GlobalDeclarations × LBTerm} {bo : Middle.Red.BoxOpts} {ds : Array (Decl .impure)}
    (h : numLB k r p bo = .ok ds) {n : Nat} (hv : LBComputes p r n) : Pipeline.Spec.PureN.Eval ds n := by
  have unary : ∀ {p' q : GlobalDeclarations × LBTerm} {ds₀ : Array (Decl .impure)} {i : InductiveId}, isNatB p'.1 i = true →
      LBEval defaultFlags p'.1 p'.2 (unaryT i n) → pureLB k p' bo = .ok (q, ds₀) → sameArB p'.1 q.1 = true → unaryDs ds₀ = .ok ds →
      Pipeline.Spec.PureN.Eval ds n := by
    intro p' q ds₀ i hi hev hp hs hu
    obtain ⟨m, w, hw, ht⟩ := pureLB_fo hp hev (unaryT_fo i n) (unaryT_rarg (keepPar_of_isNatB hi) n)
    exact unaryDs_correct hu hw (unary_of_foTree hs hi ht)
  unfold numLB at h
  cases r with
  | value =>
    simp only [inputLB] at h
    split at h
    · cases h
    · rename_i q ds₀ hp
      simp only [Bool.false_eq_true, ite_false] at h
      cases h
      exact pureLB_num hp hv.1 hv.2
  | unary =>
    obtain ⟨i, hi, hev⟩ := hv
    simp only [inputLB, ite_true] at h
    split at h
    · cases h
    · rename_i q ds₀ hp
      split at h
      · rename_i hs
        exact unary hi hev hp hs h
      · cases h
  | bool =>
    obtain ⟨i, t, b, hb, hev, rfl⟩ := hv
    simp only [inputLB, hb] at h
    split at h
    · cases h
    · rename_i q ds₀ hp
      simp only [Bool.false_eq_true, ite_false] at h
      cases h
      exact pureLB_num hp (by cases b <;> decide) (bool_case (boolOf?_shape hb) hev)
  | apply m =>
    obtain ⟨i, j, hi, hj, hev⟩ := hv
    simp only [inputLB, hi, ite_true] at h
    split at h
    · cases h
    · rename_i q ds₀ hp
      split at h
      · rename_i hs
        exact unary (p' := (p.1, .app p.2 (unaryT i m))) hj hev hp hs h
      · cases h

/-- A program that `numLB` accepts computes at most one number. -/
theorem LBComputes.unique {k : Nat} {r : LRes} {p : GlobalDeclarations × LBTerm} {bo : Middle.Red.BoxOpts} {ds : Array (Decl .impure)}
    (h : numLB k r p bo = .ok ds) {m n : Nat} (hm : LBComputes p r m) (hn : LBComputes p r n) : m = n := by
  obtain ⟨a, ha⟩ := numLB_correct h hm
  obtain ⟨b, hb⟩ := numLB_correct h hn
  exact IVal.num.inj (E2E.NatE2E.evalDecl_unique ha hb)

end LBoxEntry
