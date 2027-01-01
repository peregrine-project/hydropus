import EraseProof.FirstOrder
import LcnfProof.Checked.KernelValue

/-!
# The target statement against the source evaluation

The source evaluation is the big-step evaluation of kernel terms of the `#erase` proof; `erase_correct_firstorder` (`proof/EraseProof/FirstOrder.lean`)
reads a first-order result `v` back as the λ□ term `foErase σ v []`. The first-order results of the
semantics of LCNF are read back by `readback` (`LcnfProof/Sim/Fragment.lean`).

The two readbacks differ only on natural numbers. The source side has three forms of a number: the
raw literal `.lit (.natVal n)` (which `FirstOrderValue` excludes and `foErase` maps to `□`),
`Nat.zero`, and `Nat.succ a`, which `foErase` reads as the λ□ constructors of `Nat`. LCNF has one,
`Val.nat n`, read back as `natTerm n`. `srcErase` is `foErase` with the numbers
read in LCNF's representation; on first-order values that contain no number it is `foErase`
(`srcErase_eq_foErase`), and on values related by `VRel` to an LCNF value `w` it is `readback w`
(`srcErase_readback`).

The target (`KernelAgrees`): for a parameterless declaration `f` whose kernel value `v` (by
the source evaluation) is first-order, the LCNF semantics of `f` in the program `P` returns a value `w` with
`srcErase σ v [] = readback F w`. `P` is the program of `f`'s `init`-stage code, which
`Erasure.FromLCNF.initDecl?` replays (option `erase_lcnf.init`). A simulation is to prove
it from `Impl` (`LcnfProof/Keq/Impl.lean`); `target_of_sim` reduces it to the relation `VRel` of
the two results.
-/

open Lean Erasure EraseProof Erasure.FromLCNF

namespace LcnfProof.Keq

/-- The successor of the λ□ value of a number (`natTerm`). `Nat.succ` applied to one argument whose reading
is not a number (a term of another type) is read as the number `0`, so that the reading of
`Nat.succ a` is never `□`: a kernel value `Nat.succ a` is then related only to a number
(`VRel`), which `cases` on `Nat` uses. -/
def natSuccTerm : List LBTerm → LBTerm
  | [.prim ⟨.primInt, b⟩] => natTerm (b.toNat + 1)
  | [.fix [] n] => natTerm (n + 1)
  | [_] => natTerm 0
  | _ => .box

/-- `foErase` with numbers in LCNF's representation: a raw literal `n`, `Nat.zero` and `Nat.succ a`
are the λ□ values `natTerm n`, `natTerm 0` and the successor of the reading of `a`. Every other
node is read as `foErase` reads it. -/
def srcErase (σ : EvalEnv) : Expr → List LBTerm → LBTerm
  | .lit (.natVal n), [] => natTerm n
  | .app f a, acc => srcErase σ f (srcErase σ a [] :: acc)
  | .const c us, acc =>
    if c = ``Nat.zero then (if acc = [] then natTerm 0 else .box)
    else if c = ``Nat.succ then natSuccTerm acc
    else foErase σ (.const c us) acc
  | _, _ => .box

theorem srcErase_foldl (σ : EvalEnv) :
    ∀ (as : List Expr) (f : Expr) (acc : List LBTerm),
      srcErase σ (as.foldl .app f) acc = srcErase σ f (as.map (srcErase σ · []) ++ acc)
  | [], _, _ => rfl
  | a :: as, f, acc => by
    rw [List.foldl_cons, srcErase_foldl σ as (.app f a) acc, List.map_cons, srcErase]
    rfl

theorem natTerm_succ (n : Nat) : natSuccTerm [natTerm n] = natTerm (n + 1) := by
  by_cases h : n < natBound
  · rw [natTerm_lt h]
    simp only [natSuccTerm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 63 from h)]
  · rw [natTerm_ge h]
    rfl

/-! ## `srcErase` is `foErase` on terms without numbers -/

/-- No raw literal, `Nat.zero` or `Nat.succ` occurs in the term (outside binders, which
`foErase` does not read). -/
def NoNat : Expr → Prop
  | .const c _ => c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ
  | .app f a => NoNat f ∧ NoNat a
  | .lit _ => False
  | _ => True

/-- On terms without numbers the two readings agree. -/
theorem srcErase_eq_foErase (σ : EvalEnv) :
    ∀ (e : Expr) (acc : List LBTerm), NoNat e → srcErase σ e acc = foErase σ e acc
  | .const c us, acc, h => by
    obtain ⟨h0, h1⟩ := h
    rw [srcErase, if_neg h0, if_neg h1]
  | .app f a, acc, h => by
    obtain ⟨hf, ha⟩ := h
    rw [srcErase, foErase, srcErase_eq_foErase σ a [] ha, srcErase_eq_foErase σ f _ hf]
  | .lit _, _, h => absurd h id
  | .bvar _, _, _ | .fvar _, _, _ | .mvar _, _, _ | .sort _, _, _ | .lam .., _, _
  | .forallE .., _, _ | .letE .., _, _ | .mdata .., _, _ | .proj .., _, _ => rfl

/-! ## The readback correspondence -/

/-- What the readback of a constructor needs of `σ`: the inductive of a constructor is declared
and is a member of its own block (`InductiveVal.all`), so that `IndIdOf` (of `foErase`) and
`ctorTab` (of `readback`) name the same λ□ inductive. -/
def CtorsWF (σ : EvalEnv) : Prop :=
  ∀ c cv, findDecl σ.decls c = some (.ctorInfo cv) →
    ∃ iv, findDecl σ.decls cv.induct = some (.inductInfo iv) ∧ cv.induct ∈ iv.all

theorem idxOf?_eq_some_idxOf {l : List Name} {a : Name} (h : a ∈ l) :
    l.idxOf? a = some (l.idxOf a) := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.idxOf?_cons, List.idxOf_cons]
    by_cases hb : (b == a) = true
    · simp [hb]
    · have hb' : b ≠ a := fun e => hb (by simp [e])
      have ha : a ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hb'
        · exact h
      simp only [hb, Bool.false_eq_true, if_false, ih ha, Option.map_some]

/-- The constructor case: `foErase` and `ctorTab` agree on a constructor of an inductive not
declared in `Prop`. -/
theorem foErase_ctor_eq {σ : EvalEnv} (hwf : CtorsWF σ) {c : Name} {cv : ConstructorVal}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) (hp : σ.propInd cv.induct = false)
    (us : List Level) (acc : List LBTerm) :
    ∃ ind cidx np nf, ctorTab (findDecl σ.decls) c = some (ind, cidx, np, nf) ∧
      foErase σ (.const c us) acc = mkApps (.construct ind cidx []) acc := by
  obtain ⟨iv, hiv, hmem⟩ := hwf c cv hc
  refine ⟨⟨mutualBlockKername iv.all, iv.all.idxOf cv.induct⟩, cv.cidx, cv.numParams,
    cv.numFields, ?_, ?_⟩
  · simp only [ctorTab, hc, hiv]
  · rw [foErase, hc]
    simp only [hp, Bool.false_eq_true, if_false, IndIdOf, hiv, idxOf?_eq_some_idxOf hmem,
      Option.map_some, blockKername]

/-! ## Inductives with value parameters -/

/-- The binder type of a parameter is a type former: `∀ xs, Sort u`. -/
def paramIsType : Expr → Bool
  | .sort _ => true
  | .forallE _ _ b _ => paramIsType b
  | .mdata _ e => paramIsType e
  | _ => false

/-- Among the first `k` binders of the type `t` one is not a type former. -/
def valParamsT : Nat → Expr → Bool
  | 0, _ => false
  | k + 1, .forallE _ d b _ => !paramIsType d || valParamsT k b
  | k + 1, .mdata _ e => valParamsT (k + 1) e
  | _ + 1, _ => true

/-- The inductive `I` has a parameter that is not a type former (`OfNat α n`, `Fin n`): at the
`init` stage LCNF passes such a parameter of a constructor as a value. For the other inductives the
run-time parameters of a constructor value are erased. -/
def valParams (σ : EvalEnv) (I : Name) : Bool :=
  match findDecl σ.decls I with
  | some (.inductInfo iv) => valParamsT iv.numParams iv.type
  | _ => false

mutual
/-- `e` is a source value whose reading is the LCNF value `w`: numbers in their three source forms,
constructor spines of inductives not declared in `Prop` (other than `Nat`'s) argument by argument,
with the parameters erased at run time (LCNF passes type arguments as `◾`) unless the inductive
has a value parameter (`valParams`), and any term read as
`□` for an erased value. -/
inductive VRel (σ : EvalEnv) : Expr → Val → Prop
  | lit (n : Nat) : VRel σ (.lit (.natVal n)) (.nat n)
  | zero {us : List Level} : VRel σ (.const ``Nat.zero us) (.nat 0)
  | succ {us : List Level} {a : Expr} {n : Nat} :
      VRel σ a (.nat n) → VRel σ (.app (.const ``Nat.succ us) a) (.nat (n + 1))
  | ctor {c : Name} {cv : ConstructorVal} {us : List Level} {as : List Expr} {ws : List Val} :
      findDecl σ.decls c = some (.ctorInfo cv) → c ≠ ``Nat.zero → c ≠ ``Nat.succ →
      σ.propInd cv.induct = false →
      VRelL σ as ws → (valParams σ cv.induct = true ∨ ∀ w ∈ ws.take cv.numParams, w = .erased) →
      VRel σ (as.foldl .app (.const c us)) (.ctor c ws)
  | erased {e : Expr} : srcErase σ e [] = .box → VRel σ e .erased
/-- Argument by argument. -/
inductive VRelL (σ : EvalEnv) : List Expr → List Val → Prop
  | nil : VRelL σ [] []
  | cons {e : Expr} {w : Val} {es : List Expr} {ws : List Val} :
      VRel σ e w → VRelL σ es ws → VRelL σ (e :: es) (w :: ws)
end

mutual
/-- The readback correspondence: the reading of a source value is the readback of the LCNF value
it is related to. -/
theorem srcErase_readback {σ : EvalEnv} (hwf : CtorsWF σ) :
    ∀ {e : Expr} {w : Val}, VRel σ e w → srcErase σ e [] = readback (findDecl σ.decls) w
  | _, _, .lit n => by rw [srcErase, readback]
  | _, _, .zero => by rw [srcErase, if_pos rfl, if_pos rfl, readback]
  | _, _, .succ h => by
    rw [srcErase, srcErase, if_neg (by decide), if_pos rfl, srcErase_readback hwf h, readback,
      readback, natTerm_succ]
  | _, _, .erased h => by rw [h, readback]
  | _, _, @VRel.ctor _ c cv us as ws hc h0 h1 hp hl _ => by
    obtain ⟨ind, cidx, np, nf, ht, hf⟩ := foErase_ctor_eq hwf hc hp us
      (as.map (srcErase σ · []))
    rw [srcErase_foldl, List.append_nil, srcErase, if_neg h0, if_neg h1, hf, readback, ht,
      srcEraseL_readbackL hwf hl]
theorem srcEraseL_readbackL {σ : EvalEnv} (hwf : CtorsWF σ) :
    ∀ {es : List Expr} {ws : List Val}, VRelL σ es ws →
      es.map (srcErase σ · []) = readbackL (findDecl σ.decls) ws
  | _, _, .nil => by rw [List.map_nil, readbackL]
  | _, _, .cons h hs => by
    rw [List.map_cons, srcErase_readback hwf h, srcEraseL_readbackL hwf hs, readbackL]
end

/-! ## The target -/

/-- **The target of the equivalence proof.** For the parameterless declaration `f` with kernel
value `v` (`SrcEval σ C (.const f []) v`, the evaluation of the `#erase` proof) that is first-order,
the LCNF semantics of `f` in the program `P` (the `init`-stage code of `f` and its dependencies)
returns a value `w` whose readback is the reading of `v`. -/
def KernelAgrees (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (f : Name) : Prop :=
  ∀ v, SrcEval σ C (.const f []) v → FirstOrderValue σ v →
    ∃ fuel w, evalDecl P fuel f = .ok w ∧ srcErase σ v [] = readback (findDecl σ.decls) w

/-- On a value without numbers the target speaks of `foErase`, the λ□ value of
`erase_correct_firstorder`. -/
theorem KernelAgrees.foErase {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog} {f : Name}
    (h : KernelAgrees σ C P f) {v : Expr} (hev : SrcEval σ C (.const f []) v)
    (hfo : FirstOrderValue σ v) (hn : NoNat v) :
    ∃ fuel w, evalDecl P fuel f = .ok w ∧ EraseProof.foErase σ v [] = readback (findDecl σ.decls) w := by
  obtain ⟨fuel, w, hw, he⟩ := h v hev hfo
  exact ⟨fuel, w, hw, srcErase_eq_foErase σ v [] hn ▸ he⟩

/-- The target follows from a simulation that relates the two results by `VRel`. -/
theorem target_of_sim {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog} {f : Name}
    (hwf : CtorsWF σ)
    (hsim : ∀ v, SrcEval σ C (.const f []) v → FirstOrderValue σ v →
      ∃ fuel w, evalDecl P fuel f = .ok w ∧ VRel σ v w) :
    KernelAgrees σ C P f := by
  intro v hev hfo
  obtain ⟨fuel, w, hw, hr⟩ := hsim v hev hfo
  exact ⟨fuel, w, hw, srcErase_readback hwf hr⟩

end LcnfProof.Keq
