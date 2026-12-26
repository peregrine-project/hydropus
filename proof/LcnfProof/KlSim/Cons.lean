import LcnfProof.KlSim.Plan
import LcnfProof.KlSim.Sim
import LcnfProof.Init.FrontS

/-!
# The value relations of the two fronts, and the plan without deep recursion

* `vrel_of_vrelE`: on the values of `Nat` (the root's type of the routes), the value relation
  `VRelE` between the kernel front's λ□ value and an LCNF value gives KEQ's `VRel` between the
  kernel value and the LCNF value.
* `planRoundT`: `planRound` as a left fold (no recursion on the list of candidates), with
  `planRoundT_eq`.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.KlSim
open EraseProof Erasure LcnfProof.Keq

/-! ## Values -/

/-- KEQ's `VRel` between a kernel value read by `natOfE?` and the LCNF number. -/
theorem vrel_natOfE {σ : EvalEnv} :
    ∀ {v : Expr} {n : Nat}, LcnfProof.Init.natOfE? v = some n → VRel σ v (.nat n)
  | .lit (.natVal m), n, h => by
    simp only [LcnfProof.Init.natOfE?, Option.some.injEq] at h
    subst h
    exact .lit _
  | .const c us, n, h => by
    simp only [LcnfProof.Init.natOfE?] at h
    split at h
    · rename_i hc
      subst hc
      simp only [Option.some.injEq] at h
      subst h
      exact .zero
    · cases h
  | .app (.const c us) e, n, h => by
    simp only [LcnfProof.Init.natOfE?] at h
    split at h
    · rename_i hc
      subst hc
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .succ (vrel_natOfE hm)
    · cases h
  | .lit (.strVal _), _, h => by simp [LcnfProof.Init.natOfE?] at h
  | .bvar _, _, h => by simp [LcnfProof.Init.natOfE?] at h
  | .fvar _, _, h => by simp [LcnfProof.Init.natOfE?] at h
  | .mvar _, _, h => by simp [LcnfProof.Init.natOfE?] at h
  | .sort _, _, h => by simp [LcnfProof.Init.natOfE?] at h
  | .app (.bvar _) _, _, h => by simp [LcnfProof.Init.natOfE?] at h
  | .app (.fvar _) _, _, h => by simp [LcnfProof.Init.natOfE?] at h
  | .app (.mvar _) _, _, h => by simp [LcnfProof.Init.natOfE?] at h
  | .app (.sort _) _, _, h => by simp [LcnfProof.Init.natOfE?] at h
  | .app (.app _ _) _, _, h => by simp [LcnfProof.Init.natOfE?] at h
  | .app (.lam ..) _, _, h => by simp [LcnfProof.Init.natOfE?] at h
  | .app (.forallE ..) _, _, h => by simp [LcnfProof.Init.natOfE?] at h
  | .app (.letE ..) _, _, h => by simp [LcnfProof.Init.natOfE?] at h
  | .app (.lit _) _, _, h => by simp [LcnfProof.Init.natOfE?] at h
  | .app (.mdata ..) _, _, h => by simp [LcnfProof.Init.natOfE?] at h
  | .app (.proj ..) _, _, h => by simp [LcnfProof.Init.natOfE?] at h
  | .lam .., _, h => by simp [LcnfProof.Init.natOfE?] at h
  | .forallE .., _, h => by simp [LcnfProof.Init.natOfE?] at h
  | .letE .., _, h => by simp [LcnfProof.Init.natOfE?] at h
  | .mdata .., _, h => by simp [LcnfProof.Init.natOfE?] at h
  | .proj .., _, h => by simp [LcnfProof.Init.natOfE?] at h

/-- **`VRelE` of the erasure of a number gives `VRel`.** A kernel value `v` of `Nat`
(`natOfE?`: a literal, `Nat.zero` or `Nat.succ` of a number) erases to the unary numeral of its
number; an LCNF value related to that numeral by `VRelE` is related to `v` by `VRel`.
Counterpart: CertiRocq's value relation `cps_cvt_val`/`anf_val_rel` on constructor values,
composed with MetaRocq's `erases` on first-order values (`firstorder_erases_deterministic`). -/
theorem vrel_of_vrelE {T : Tab} {σ : EvalEnv} {v : Expr} {n : Nat} {w : Val}
    (hv : LcnfProof.Init.natOfE? v = some n) (h : VRelE T (LM.Init.numL T.iid n) w) :
    VRel σ v w := by
  rw [h.numL_inv n rfl]
  exact vrel_natOfE hv

/-! ## First-order values -/

/-- **The correspondence of constructors of `T` agrees with the evaluation environment `σ`** on
the λ□ constructors that the structural erasure `foErase` builds: a constructor whose λ□ inductive
is `T.iid` is `Nat.zero` (index 0) or `Nat.succ` (index 1); for another constructor, a name that
`T.cn` gives is the constructor's, with the same numbers of parameters and fields in the LCNF
program (a constructor that `T.cn` does not name is related to no LCNF value by `VRelE`);
`Nat`'s constructors are not proofs and erase to `T.iid`; they are not atoms. -/
structure CnAgree (T : Tab) (σ : EvalEnv) : Prop where
  nat : ∀ c cv, findDecl σ.decls c = some (.ctorInfo cv) → IndIdOf σ cv.induct = some T.iid →
    (c = ``Nat.zero ∧ cv.cidx = 0) ∨ (c = ``Nat.succ ∧ cv.cidx = 1)
  ctor : ∀ c cv iid, findDecl σ.decls c = some (.ctorInfo cv) → IndIdOf σ cv.induct = some iid →
    iid ≠ T.iid → ∀ name, T.cn iid cv.cidx = some name →
      name = c ∧ T.P.ctor? c = some (cv.numParams, cv.numFields)
  natInd : ∀ c cv, (c = ``Nat.zero ∨ c = ``Nat.succ) → findDecl σ.decls c = some (.ctorInfo cv) →
    σ.propInd cv.induct = false ∧ IndIdOf σ cv.induct = some T.iid
  natAtom : σ.isAtom ``Nat.zero = false ∧ σ.isAtom ``Nat.succ = false

/-- `CnAgree` is satisfiable: it holds for an environment without declarations. -/
theorem cnAgree_nil (T : Tab) (ax : ConstantInfo → Bool) (pre : ConstantInfo → Option Expr) :
    CnAgree T ⟨List.nil, ax, pre⟩ where
  nat := fun _ _ h => by simp [findDecl] at h
  ctor := fun _ _ _ h => by simp [findDecl] at h
  natInd := fun _ _ _ h => by simp [findDecl] at h
  natAtom := by simp [EvalEnv.isAtom, findDecl]

theorem vrelE_box_inv {T : Tab} {w : Val} (h : VRelE T .box w) : w = .erased := by
  generalize hv : (LBTerm.box) = v at h
  cases h with
  | box => rfl
  | zero => cases hv
  | succ _ => cases hv
  | ctor _ _ _ _ _ _ _ _ _ _ _ _ =>
    have := congrArg spine hv
    rw [spine_mkApps_construct] at this
    simp [spine] at this

/-- The inversion of `VRelE` at a constructor application. -/
theorem vrelE_construct_inv {T : Tab} {ind : InductiveId} {c : Nat} {args : List LBTerm} {w : Val}
    (h : VRelE T (mkApps (.construct ind c List.nil) args) w) :
    (ind = T.iid ∧ c = 0 ∧ args = List.nil ∧ w = .nat 0) ∨
    (ind = T.iid ∧ c = 1 ∧ ∃ a m, args = [a] ∧ w = .nat (m + 1) ∧ VRelE T a (.nat m)) ∨
    (ind ≠ T.iid ∧ ∃ name np nf ws, w = .ctor name ws ∧ T.cn ind c = some name ∧
      name ≠ ``Nat.zero ∧ name ≠ ``Nat.succ ∧ T.P.ctor? name = some (np, nf) ∧
      VRelEL T args ws ∧ ∀ a ∈ args.take np, a = .box) := by
  generalize hv : mkApps (.construct ind c List.nil) args = v at h
  have hs := congrArg spine hv
  rw [spine_mkApps_construct] at hs
  cases h with
  | box => simp [spine] at hs
  | zero =>
    simp [spine] at hs
    exact .inl ⟨hs.1.1, hs.1.2, hs.2, rfl⟩
  | @succ a m ha =>
    simp [spine] at hs
    exact .inr (.inl ⟨hs.1.1, hs.1.2, a, m, hs.2, rfl, ha⟩)
  | @ctor ind' c' name np nf args' ws md id cd hne hcn h0 h1 hct _ _ _ _ _ hws hbox =>
    obtain ⟨rfl, rfl, rfl⟩ := mkApps_construct_inj hv
    exact .inr (.inr ⟨hne, name, np, nf, ws, rfl, hcn, h0, h1, hct, hws, hbox⟩)

theorem vrelEL_take_box {T : Tab} : ∀ {args : List LBTerm} {ws : List Val}, VRelEL T args ws →
    ∀ k, (∀ a ∈ args.take k, a = .box) → ∀ w ∈ ws.take k, w = .erased
  | _, _, .nil, _, _, w, hw => by simp at hw
  | _, _, .cons _ _, 0, _, w, hw => by simp at hw
  | _, _, .cons (v := a) (w := w0) h hl, k + 1, hb, w, hw => by
    simp only [List.take_succ_cons, List.mem_cons] at hw hb
    rcases hw with rfl | hw
    · rw [hb a (.inl rfl)] at h
      exact vrelE_box_inv h
    · exact vrelEL_take_box hl k (fun a ha => hb a (.inr ha)) w hw

/-- `srcErase` of an atom spine is `□`. -/
theorem srcErase_atomSpine {σ : EvalEnv} (hz : σ.isAtom ``Nat.zero = false)
    (hs : σ.isAtom ``Nat.succ = false) {e : Expr} (h : AtomSpine σ e) :
    ∀ acc, srcErase σ e acc = .box := by
  induction h with
  | @const c us ha =>
    intro acc
    have h0 : c ≠ ``Nat.zero := fun h => by rw [h, hz] at ha; cases ha
    have h1 : c ≠ ``Nat.succ := fun h => by rw [h, hs] at ha; cases ha
    simp only [srcErase, h0, h1, ite_false]
    exact foErase_atomSpine (.const ha) acc
  | app _ ih => intro acc; exact ih _

/-- **`VRelE` of the structural erasure of a first-order value gives `VRel`** (the
general form): under `CnAgree`, a first-order value `v` (`FirstOrderValue`: constructor spines,
proofs and atoms; no literal) and an LCNF value related to `foErase σ v []` by `VRelE` are related
by KEQ's `VRel`. The kernel front's theorem gives `foErase σ v []` as the λ□ value of a
first-order source value (`erase_correct_firstorder`). Counterpart: CertiRocq's value relation
on constructor values composed with MetaRocq's `firstorder_erases_deterministic`. -/
theorem vrel_of_vrelE_fo {T : Tab} {σ : EvalEnv} (hT : CnAgree T σ) {v : Expr}
    (hv : FirstOrderValue σ v) : ∀ {w : Val}, VRelE T (foErase σ v List.nil) w → VRel σ v w := by
  induction hv with
  | @ctor c us as cv iv n u hc hiv har hnz hlen hfo ih =>
    intro w h
    have hprop : σ.propInd cv.induct = false := by
      cases hz : EvidentZero u
      · simp only [EvalEnv.propInd, hiv, har, hz]
      · rw [SimInd.isNeverZero_of_evidentZero hz] at hnz; cases hnz
    rw [mkAppN_toArray, foErase_foldl, List.append_nil, foErase, hc] at h
    simp only [hprop, Bool.false_eq_true, ite_false] at h
    rw [mkAppN_toArray]
    cases hid : IndIdOf σ cv.induct with
    | none =>
      rw [hid] at h
      obtain rfl := vrelE_box_inv h
      apply VRel.erased
      have h0 : c ≠ ``Nat.zero := fun h0 => by
        have := (hT.natInd c cv (.inl h0) hc).2
        rw [hid] at this; cases this
      have h1 : c ≠ ``Nat.succ := fun h1 => by
        have := (hT.natInd c cv (.inr h1) hc).2
        rw [hid] at this; cases this
      rw [srcErase_foldl, List.append_nil]
      simp only [srcErase, h0, h1, ite_false]
      rw [foErase, hc]
      simp only [hprop, hid, Bool.false_eq_true, ite_false]
    | some iid =>
      rw [hid] at h
      rcases vrelE_construct_inv h with ⟨hi, hci, has, rfl⟩ | ⟨hi, hci, a, m, has, rfl, ha⟩ |
        ⟨hi, name, np, nf, ws, rfl, hcn, h0, h1, hct, hws, hbox⟩
      · subst hi
        rcases hT.nat c cv hc hid with ⟨rfl, -⟩ | ⟨rfl, hc1⟩
        · rw [List.map_eq_nil_iff] at has
          subst has
          exact .zero
        · rw [hc1] at hci; cases hci
      · subst hi
        rcases hT.nat c cv hc hid with ⟨rfl, hc0⟩ | ⟨rfl, -⟩
        · rw [hc0] at hci; cases hci
        · obtain ⟨a', rfl, rfl⟩ : ∃ a', as = [a'] ∧ foErase σ a' List.nil = a := by
            cases as with
            | nil => cases has
            | cons a' rest =>
              simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at has
              exact ⟨a', by rw [has.2], has.1⟩
          exact .succ (ih a' (by simp) ha)
      · obtain ⟨hcn', hct'⟩ := hT.ctor c cv iid hc hid hi name hcn
        subst hcn'
        rw [hct'] at hct
        cases hct
        refine VRel.ctor hc h0 h1 hprop ?_ (.inr (vrelEL_take_box hws _ hbox))
        clear hbox hlen hct' hcn h
        induction as generalizing ws with
        | nil => cases hws; exact .nil
        | cons a rest ihl =>
          cases hws with
          | cons hw hl =>
            exact .cons (ih a (by simp) hw)
              (ihl (fun x hx => hfo x (by simp [hx])) (fun x hx => ih x (by simp [hx])) _ hl)
  | @proof c us as cv hc hp hlen =>
    intro w h
    rw [mkAppN_toArray, foErase_foldl, List.append_nil, foErase, hc] at h
    simp only [hp, ite_true] at h
    obtain rfl := vrelE_box_inv h
    apply VRel.erased
    have h0 : c ≠ ``Nat.zero := fun h0 => by
      rw [(hT.natInd c cv (.inl h0) hc).1] at hp; cases hp
    have h1 : c ≠ ``Nat.succ := fun h1 => by
      rw [(hT.natInd c cv (.inr h1) hc).1] at hp; cases hp
    rw [mkAppN_toArray, srcErase_foldl, List.append_nil]
    simp only [srcErase, h0, h1, ite_false]
    rw [foErase, hc]
    simp only [hp, ite_true]
  | atom hsp =>
    intro w h
    rw [foErase_atomSpine hsp] at h
    obtain rfl := vrelE_box_inv h
    exact .erased (srcErase_atomSpine hT.natAtom.1 hT.natAtom.2 hsp List.nil)

/-! ## `vcode_sim` for open terms, from `ecode_sim` -/

/-- Two substitutions related pointwise by `rel` (a kernel value and its λ□ erasure): the same
variables, related values. -/
def SubstRelE (rel : Expr → LBTerm → Prop) (θ : List (FVarId × Expr))
    (θ' : List (FVarId × LBTerm)) : Prop :=
  ∀ x, (sfind θ x = none ∧ tfind θ' x = none) ∨
    ∃ a b, sfind θ x = some a ∧ tfind θ' x = some b ∧ rel a b

/-- **The kernel front's erasure of an open term at `Nat`, as an open step.** The kernel term `e`,
open in LCNF's variables, erases to the λ□ term `t`: under substitutions related by `rel`, a source
evaluation of `substF θ 0 e` to a number `n` gives a λ□ evaluation of `fsub θ' t` to the unary
numeral of `n`. The closed case is the kernel front's theorem (`erase_correct` with
`erases_natVal`; `Middle.KlSim.eraseOpenNat_root`). MetaRocq: `erases_correct` for an open term
with the substitution lemma `erases_subst` (`ErasureProperties.v`). -/
def EraseOpenNat (σ : EvalEnv) (Cs : Expr → Expr → Prop) (lenv : GlobalDeclarations)
    (iid : InductiveId) (rel : Expr → LBTerm → Prop) (e : Expr) (t : LBTerm) : Prop :=
  ∀ (θ : List (FVarId × Expr)) (θ' : List (FVarId × LBTerm)) (v : Expr) (n : Nat),
    SubstRelE rel θ θ' → SrcEval σ Cs (substF θ 0 e) v → LcnfProof.Init.natOfE? v = some n →
    LBEval defaultFlags lenv (fsub θ' t) (LM.Init.numL iid n)

/-- **`vcode_sim`'s conclusion for open terms at `Nat`, from `ecode_sim`.** If the LCNF code `c`
is related to the λ□ term `t` by `ECode` and the kernel term `e` erases to `t` (`EraseOpenNat`),
then for a run-time environment `ρ` related to a λ□ substitution `θ'` (`Inv`, as in `ecode_sim`)
that is the erasure of the kernel substitution `θ`, a source evaluation of `substF θ 0 e` to a
number gives a run of `c` to a value related to it by KEQ's `VRel`. Counterpart: KEQ's
`vcode_sim` (premise `VCode` on kernel terms) with the premise `ECode` on λ□ terms and the
erasure; CertiRocq composes `erase_correct` and `anf_correct_top` the same way, through the
λ□ term. -/
theorem vcode_sim_open_of_ecode {T : Tab} {C : List (LBTerm × Name × Bool × List Bool)}
    (hN : NatOK T) {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm}
    {c : Code .pure} (hc : ECode T C R D N K t c) {σ : EvalEnv} {Cs : Expr → Expr → Prop}
    {rel : Expr → LBTerm → Prop} {e : Expr} (hE : EraseOpenNat σ Cs T.lenv T.iid rel e t)
    (θ : List (FVarId × Expr)) (θ' : List (FVarId × LBTerm)) (ρ : Env)
    (hθ : SubstRelE rel θ θ') (hI : Inv T D N θ' ρ) (hT : TInv T D ρ) (hcl : ClosedS θ')
    (hK : KInv T K θ') (hC : ∀ e ∈ C, CallOK T (fsub θ' e.1) e.2.1 e.2.2.1 e.2.2.2)
    {v : Expr} {n : Nat} (hev : SrcEval σ Cs (substF θ 0 e) v)
    (hn : LcnfProof.Init.natOfE? v = some n) :
    ∃ k w, evalCode T.P k ρ c = .ok w ∧ VRel σ v w := by
  obtain ⟨k, w, h1, h2, -⟩ := ecode_sim hN hc θ' ρ _ hI hT hcl hK hC (hE θ θ' v n hθ hev hn)
  exact ⟨k, w, h1, vrel_of_vrelE hn h2⟩

/-! ## The plan -/

/-- **One round of the plan as a left fold**: `planRound` on the candidates `es`, folded with the
accumulator `(acc, rej)`. -/
def planRoundT (T : Tab) (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat)
    (C0 : List (LBTerm × Name × Bool × List Bool)) (acc rej es : List Entry) :
    List Entry × List Entry :=
  let r := es.foldl (fun (s : List Entry × List Entry) e =>
    if s.1.any (·.g == e.g) then s
    else if entryB T cinv fuel (C0 ++ s.1.map Entry.call) e then (s.1 ++ List.cons e List.nil, s.2)
    else (s.1, e :: s.2)) (acc, rej)
  (r.1, r.2.reverse)

/-- `planRoundT` computes `planRound`. -/
theorem planRoundT_eq (T : Tab) (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat)
    (C0 : List (LBTerm × Name × Bool × List Bool)) (acc rej es : List Entry) :
    planRoundT T cinv fuel C0 acc rej es = planRound T cinv fuel C0 acc rej es := by
  induction es generalizing acc rej with
  | nil => rfl
  | cons e es ih =>
    simp only [planRoundT, List.foldl_cons] at ih ⊢
    unfold planRound
    by_cases h1 : acc.any (·.g == e.g) = true
    · simp only [h1, ite_true]
      exact ih acc rej
    · by_cases h2 : entryB T cinv fuel (C0 ++ acc.map Entry.call) e = true
      · simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true]
        exact ih _ _
      · simp only [h1, h2, ite_false, Bool.false_eq_true]
        exact ih _ _

end LcnfProof.KlSim
