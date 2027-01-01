import EraseProof.Machine.Trav.ToM
import EraseProof.Core.Steps

/-!
# `Erases` derivations on `Nat`-plain terms are `.machine` derivations
`Trav/ToM.lean` translates `Erases` into `ErasesMR` on closures without the inductive `Nat`. Here
the condition is on the erased term instead: a predicate `P` on Lean expressions that is closed
under the subterms the rules of `Erases` erase and that excludes the `Nat` nodes of the rules
(`ToMHyp`: no literal, no constructor or `casesOn` of `Nat` and no recursor of `Nat` at the head of
a spine, closed under η-expansion and the pre-definitions of `constFix`). Under it, a derivation of
`Erases` whose subject satisfies `P` is one of `ErasesMR` (`Erases.toMR_of`), so of `ErasesM`.
The intended `P` is the fragment test of the `.peano` proof at `nat := .machine` (the test for
plain naturals and `MachineFree`, which exclude literals and the constants `Nat.zero`, `Nat.succ`, `Nat.casesOn`),
with the closure conditions of `NatPlainHyp`.

Counterpart: none (one erasure relation in MetaRocq; the `.machine` encoding has none).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Trav


/-- **The closure conditions of a term predicate for the translation** of `Erases` into
`ErasesMR`: `P` passes to the subterms that the rules erase, excludes the literal rules, and at
the head of a spine excludes `Nat`'s constructors, `casesOn` and recursor. -/
structure ToMHyp (σ : EvalEnv) (P : Lean.Expr → Prop) : Prop where
  lam : ∀ {x : Name} {A b : Lean.Expr} {bi : BinderInfo}, P (.lam x A b bi) → P b
  letE : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool}, P (.letE x T v b nd) → P v ∧ P b
  app : ∀ {f a : Lean.Expr}, P (.app f a) → P f ∧ P a
  args : ∀ {c : Name} {us : List Level} {as : List Lean.Expr},
    P (mkAppN (.const c us) as.toArray) → ∀ a ∈ as, P a
  ctor : ∀ {c : Name} {us : List Level} {as : List Lean.Expr} {cv : ConstructorVal},
    P (mkAppN (.const c us) as.toArray) → findDecl σ.decls c = some (.ctorInfo cv) →
    cv.induct ≠ ``Nat
  cases : ∀ {c : Name} {us : List Level} {as : List Lean.Expr} {iv : InductiveVal},
    P (mkAppN (.const c us) as.toArray) → σ.casesOn? c = some iv → iv.name ≠ ``Nat
  natRec : ∀ {c : Name} {us : List Level} {as : List Lean.Expr} {rv : RecursorVal},
    P (mkAppN (.const c us) as.toArray) → findDecl σ.decls c = some (.recInfo rv) →
    rv.all ≠ [``Nat]
  eta : ∀ {c : Name} {us : List Level} {as : List Lean.Expr} {e' : Lean.Expr},
    P (mkAppN (.const c us) as.toArray) → σ.etaSpine? c us as = some e' → P e'
  constFix : ∀ {c : Name} {ps : List Name} {us : List Level} {ci : ConstantInfo} {pre : Lean.Expr},
    findDecl σ.decls c = some ci → σ.recPre? ci = some pre → P (Pure.instLevels ps us pre)
  noSplit : NoSplitPre σ
  proj : ∀ {S : Name} {i : Nat} {e : Lean.Expr}, P (.proj S i e) → P e
  mdata : ∀ {d : MData} {e : Lean.Expr}, P (.mdata d e) → P e
  lit : ∀ k, ¬ P (.lit (.natVal k))
  intro : ∀ {e : Lean.Expr}, P e → P (.app (e.liftLooseBVars' 0 1) (.bvar 0))

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {σ : EvalEnv}
  {P : Lean.Expr → Prop}

theorem Erases.toMR_of_and (H : ToMHyp σ P) :
    (∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
      {t : LBTerm}, Erases E B lps σ Γ Δ e t → P e → ErasesMR E B lps σ Γ Δ e t) ∧
    (∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {k : Nat}
      {e : Lean.Expr} {r : List BinderName × LBTerm},
      ErasesAlt E B lps σ Γ Δ k e r → P e → ErasesAltMR E B lps σ Γ Δ k e r) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine Erases.rec (motive_1 := fun Γ Δ e t _ => P e → ErasesMR E B lps σ Γ Δ e t)
      (motive_2 := fun Γ Δ k e r _ => P e → ErasesAltMR E B lps σ Γ Δ k e r) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    all_goals intros
    · exact .bvar
    · exact .fvar
    · rename_i hA hT _ ih hp
      exact .lam hA hT (ih (H.lam hp))
    · rename_i hv hT _ _ ihv ihb hp
      exact .letE hv hT (ihv (H.letE hp).1) (ihb (H.letE hp).2)
    · rename_i hns _ _ ihf iha hp
      exact .app hns (ihf (H.app hp).1) (iha (H.app hp).2)
    · rename_i h1 h2 h3 _
      exact .const h1 h2 h3
    · rename_i h1 h2 h3 _
      exact .fixVar h1 h2 h3
    · rename_i hc hdef hco hat hax hpre hB hi hn _ hcl hfv ih hp
      refine .constFix hc hdef hco hat hax hpre (hB.toBlock H.noSplit) hi hn (fun m' hm' => ?_) hcl hfv
      obtain ⟨ci', h1, h2, -⟩ := hB.decl m' hm'
      exact ih m' hm' (H.constFix h1 h2)
    · rename_i hc hprop hiid hle hlen _ ih hp
      exact .ctor hc (H.ctor hp hc) hprop hiid hle hlen
        (fun i a a' h1 h2 => ih i a a' h1 h2 (H.args hp a (List.mem_of_getElem? h1)))
    · rename_i hco hnr hsub hiid hpre halts _ hbrs hcf _ hext _ ihm iha ihx hp
      refine .cases hco (H.cases hp hco) hnr hsub hiid hpre halts (ihm (H.args hp _ (by simp)))
        hbrs hcf (fun i cn alt br k h1 h2 h3 h4 => iha i cn alt br k h1 h2 h3 h4
          (H.args hp alt (by simp [List.mem_of_getElem? h2]))) hext
        (fun i a a' h1 h2 => ihx i a a' h1 h2 (H.args hp a (by simp [List.mem_of_getElem? h1])))
    · rename_i hco hfe hctors hcn hidx hpre _ hext _ iha ihx hp
      exact .casesReduced hco hfe hctors hcn hidx hpre (iha (H.args hp _ (by simp))) hext
        (fun i a a' h1 h2 => ihx i a a' h1 h2 (H.args hp a (by simp [List.mem_of_getElem? h1])))
    · rename_i hes _ ih hp
      exact .eta hes (ih (H.eta hp hes))
    · rename_i hS hiid hiv hor _ ih hp
      exact .proj hS hiid hiv hor (ih (H.proj hp))
    · rename_i hp
      exact absurd hp (H.lit 0)
    · rename_i hp
      exact absurd hp (H.lit _)
    · rename_i hq hk _ hext _ iha ihx hp
      exact .quotMk hq hk (iha (H.args hp _ (by simp))) hext
        (fun i a a' h1 h2 => ihx i a a' h1 h2 (H.args hp a (by simp [List.mem_of_getElem? h1])))
    · rename_i hq hk _ _ hext _ ihf ihq ihx hp
      exact .quotLift hq hk (ihf (H.args hp _ (by simp))) (ihq (H.args hp _ (by simp))) hext
        (fun i a a' h1 h2 => ihx i a a' h1 h2 (H.args hp a (by simp [List.mem_of_getElem? h1])))
    · rename_i hrv hRF hps hms hmins his hlm _ hil _ _ hext _ ihm ihi ihj ihx hp
      exact .recLet hrv (H.natRec hp hrv) hRF hps hms hmins his hlm
        (fun i a a' h1 h2 => ihm i a a' h1 h2 (H.args hp a (by simp [List.mem_of_getElem? h1])))
        hil
        (fun i a a' h1 h2 => ihi i a a' h1 h2 (H.args hp a (by simp [List.mem_of_getElem? h1])))
        (ihj (H.args hp _ (by simp))) hext
        (fun i a a' h1 h2 => ihx i a a' h1 h2 (H.args hp a (by simp [List.mem_of_getElem? h1])))
    · rename_i hrv hRF hps hms hmins his hlw _ hws hil _ _ hext _ ihm ihi ihj ihx hp
      exact .recFix hrv (H.natRec hp hrv) hRF hps hms hmins his hlw
        (fun i a a' h1 h2 => ihm i a a' h1 h2 (H.args hp a (by simp [List.mem_of_getElem? h1])))
        hws hil
        (fun i a a' h1 h2 => ihi i a a' h1 h2 (H.args hp a (by simp [List.mem_of_getElem? h1])))
        (ihj (H.args hp _ (by simp))) hext
        (fun i a a' h1 h2 => ihx i a a' h1 h2 (H.args hp a (by simp [List.mem_of_getElem? h1])))
    · rename_i _ ih hp
      exact .mdata (ih (H.mdata hp))
    · rename_i hb _
      exact .box hb
    · rename_i _ ih hp
      exact .done (ih hp)
    · rename_i hA hT _ ih hp
      exact .lam hA hT (ih (H.lam hp))
    · rename_i htr hty _ ih hp
      exact .intro htr hty (ih (H.intro hp))
  · refine ErasesAlt.rec (motive_1 := fun Γ Δ e t _ => P e → ErasesMR E B lps σ Γ Δ e t)
      (motive_2 := fun Γ Δ k e r _ => P e → ErasesAltMR E B lps σ Γ Δ k e r) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    all_goals intros
    · exact .bvar
    · exact .fvar
    · rename_i hA hT _ ih hp
      exact .lam hA hT (ih (H.lam hp))
    · rename_i hv hT _ _ ihv ihb hp
      exact .letE hv hT (ihv (H.letE hp).1) (ihb (H.letE hp).2)
    · rename_i hns _ _ ihf iha hp
      exact .app hns (ihf (H.app hp).1) (iha (H.app hp).2)
    · rename_i h1 h2 h3 _
      exact .const h1 h2 h3
    · rename_i h1 h2 h3 _
      exact .fixVar h1 h2 h3
    · rename_i hc hdef hco hat hax hpre hB hi hn _ hcl hfv ih hp
      refine .constFix hc hdef hco hat hax hpre (hB.toBlock H.noSplit) hi hn (fun m' hm' => ?_) hcl hfv
      obtain ⟨ci', h1, h2, -⟩ := hB.decl m' hm'
      exact ih m' hm' (H.constFix h1 h2)
    · rename_i hc hprop hiid hle hlen _ ih hp
      exact .ctor hc (H.ctor hp hc) hprop hiid hle hlen
        (fun i a a' h1 h2 => ih i a a' h1 h2 (H.args hp a (List.mem_of_getElem? h1)))
    · rename_i hco hnr hsub hiid hpre halts _ hbrs hcf _ hext _ ihm iha ihx hp
      refine .cases hco (H.cases hp hco) hnr hsub hiid hpre halts (ihm (H.args hp _ (by simp)))
        hbrs hcf (fun i cn alt br k h1 h2 h3 h4 => iha i cn alt br k h1 h2 h3 h4
          (H.args hp alt (by simp [List.mem_of_getElem? h2]))) hext
        (fun i a a' h1 h2 => ihx i a a' h1 h2 (H.args hp a (by simp [List.mem_of_getElem? h1])))
    · rename_i hco hfe hctors hcn hidx hpre _ hext _ iha ihx hp
      exact .casesReduced hco hfe hctors hcn hidx hpre (iha (H.args hp _ (by simp))) hext
        (fun i a a' h1 h2 => ihx i a a' h1 h2 (H.args hp a (by simp [List.mem_of_getElem? h1])))
    · rename_i hes _ ih hp
      exact .eta hes (ih (H.eta hp hes))
    · rename_i hS hiid hiv hor _ ih hp
      exact .proj hS hiid hiv hor (ih (H.proj hp))
    · rename_i hp
      exact absurd hp (H.lit 0)
    · rename_i hp
      exact absurd hp (H.lit _)
    · rename_i hq hk _ hext _ iha ihx hp
      exact .quotMk hq hk (iha (H.args hp _ (by simp))) hext
        (fun i a a' h1 h2 => ihx i a a' h1 h2 (H.args hp a (by simp [List.mem_of_getElem? h1])))
    · rename_i hq hk _ _ hext _ ihf ihq ihx hp
      exact .quotLift hq hk (ihf (H.args hp _ (by simp))) (ihq (H.args hp _ (by simp))) hext
        (fun i a a' h1 h2 => ihx i a a' h1 h2 (H.args hp a (by simp [List.mem_of_getElem? h1])))
    · rename_i hrv hRF hps hms hmins his hlm _ hil _ _ hext _ ihm ihi ihj ihx hp
      exact .recLet hrv (H.natRec hp hrv) hRF hps hms hmins his hlm
        (fun i a a' h1 h2 => ihm i a a' h1 h2 (H.args hp a (by simp [List.mem_of_getElem? h1])))
        hil
        (fun i a a' h1 h2 => ihi i a a' h1 h2 (H.args hp a (by simp [List.mem_of_getElem? h1])))
        (ihj (H.args hp _ (by simp))) hext
        (fun i a a' h1 h2 => ihx i a a' h1 h2 (H.args hp a (by simp [List.mem_of_getElem? h1])))
    · rename_i hrv hRF hps hms hmins his hlw _ hws hil _ _ hext _ ihm ihi ihj ihx hp
      exact .recFix hrv (H.natRec hp hrv) hRF hps hms hmins his hlw
        (fun i a a' h1 h2 => ihm i a a' h1 h2 (H.args hp a (by simp [List.mem_of_getElem? h1])))
        hws hil
        (fun i a a' h1 h2 => ihi i a a' h1 h2 (H.args hp a (by simp [List.mem_of_getElem? h1])))
        (ihj (H.args hp _ (by simp))) hext
        (fun i a a' h1 h2 => ihx i a a' h1 h2 (H.args hp a (by simp [List.mem_of_getElem? h1])))
    · rename_i _ ih hp
      exact .mdata (ih (H.mdata hp))
    · rename_i hb _
      exact .box hb
    · rename_i _ ih hp
      exact .done (ih hp)
    · rename_i hA hT _ ih hp
      exact .lam hA hT (ih (H.lam hp))
    · rename_i htr hty _ ih hp
      exact .intro htr hty (ih (H.intro hp))

/-- **An `Erases` derivation of a term satisfying `P` is an `ErasesMR` derivation**, for a
predicate `P` with the closure conditions `ToMHyp`. -/
theorem Erases.toMR_of (H : ToMHyp σ P) {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {t : LBTerm} (h : Erases E B lps σ Γ Δ e t)
    (hp : P e) : ErasesMR E B lps σ Γ Δ e t :=
  (Erases.toMR_of_and H).1 h hp

/-- The same, into `ErasesM`. -/
theorem Erases.toM_of (H : ToMHyp σ P) {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {t : LBTerm} (h : Erases E B lps σ Γ Δ e t)
    (hp : P e) : ErasesM E B lps σ Γ Δ e t :=
  ErasesMR.toM (Erases.toMR_of H h hp)

/-! ## The fragment test of the `.peano` proof at `.machine` -/

/-- The test for plain naturals and `MachineFree` together (at `nat := .machine`: no literal, no `Nat.zero`,
`Nat.succ`, `Nat.casesOn`, `Int.casesOn` constant). -/
def NatPlainM (cfg : ErasureConfig) (e : Lean.Expr) : Prop :=
  EraseProof.Steps.NatPlain cfg e ∧ MachineFree cfg e

theorem mkAppN_cons' (F a : Lean.Expr) (as : List Lean.Expr) :
    mkAppN F (a :: as).toArray = mkAppN (.app F a) as.toArray := by
  rw [mkAppN_eq_foldl, mkAppN_eq_foldl]; rfl

theorem natPlainM_mkAppN {cfg : ErasureConfig} :
    ∀ (as : List Lean.Expr) (f : Lean.Expr),
      NatPlainM cfg (mkAppN f as.toArray) ↔ NatPlainM cfg f ∧ ∀ a ∈ as, NatPlainM cfg a
  | [], f => by simp [mkAppN]
  | a :: as, f => by
    rw [mkAppN_cons', natPlainM_mkAppN as]
    simp only [NatPlainM, EraseProof.Steps.NatPlain, MachineFree, List.mem_cons, forall_eq_or_imp]
    tauto

theorem natPlainM_instLevels {cfg : ErasureConfig} {ps : List Name} {us : List Level} :
    ∀ {e : Lean.Expr}, NatPlainM cfg e → NatPlainM cfg (Pure.instLevels ps us e) := by
  intro e
  induction e <;> intro h <;>
    simp_all [Pure.instLevels, NatPlainM, EraseProof.Steps.NatPlain, MachineFree]

/-- **The closure conditions for the fragment test at `.machine`**: the closure's constructors of
`Nat` are `Nat.zero` and `Nat.succ`, its `casesOn` of `Nat` is `Nat.casesOn`, it has no recursor of
`Nat`, its compiled pre-definitions pass the test, and η-expanding a spine that passes the test
gives a term that passes it. -/
structure NatPlainHyp (σ : EvalEnv) (cfg : ErasureConfig) : Prop where
  machine : cfg.nat = .machine
  ctorNames : ∀ c cv, findDecl σ.decls c = some (.ctorInfo cv) → cv.induct = ``Nat →
    c = ``Nat.zero ∨ c = ``Nat.succ
  casesName : ∀ c iv, σ.casesOn? c = some iv → iv.name = ``Nat → c = ``Nat.casesOn
  noNatRec : ∀ c rv, findDecl σ.decls c = some (.recInfo rv) → rv.all ≠ [``Nat]
  pre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → NatPlainM cfg pre
  eta : ∀ c us as e', NatPlainM cfg (mkAppN (.const c us) as.toArray) →
    σ.etaSpine? c us as = some e' → NatPlainM cfg e'
  noSplit : NoSplitPre σ

/-- `NatPlainHyp` gives the closure conditions `ToMHyp` for `NatPlainM`. -/
theorem NatPlainHyp.toMHyp {cfg : ErasureConfig} (H : NatPlainHyp σ cfg) :
    ToMHyp σ (NatPlainM cfg) where
  lam h := ⟨h.1.2, h.2.2⟩
  letE h := ⟨⟨h.1.2.1, h.2.2.1⟩, ⟨h.1.2.2, h.2.2.2⟩⟩
  app h := ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
  args h := ((natPlainM_mkAppN _ _).1 h).2
  ctor {c us as cv} h hc hn := by
    have hh := ((natPlainM_mkAppN _ _).1 h).1
    rcases H.ctorNames c cv hc hn with rfl | rfl
    · exact (hh.1 H.machine).1 rfl
    · exact (hh.2 H.machine).1 rfl
  cases {c us as iv} h hc hn := by
    have hh := ((natPlainM_mkAppN _ _).1 h).1
    obtain rfl := H.casesName c iv hc hn
    exact (hh.1 H.machine).2 rfl
  natRec {c us as rv} _ hc := H.noNatRec c rv hc
  eta {c us as e'} h he := H.eta c us as e' h he
  constFix {c ps us ci pre} hc hp := natPlainM_instLevels (H.pre c ci pre hc hp)
  noSplit := H.noSplit
  proj h := h
  mdata h := h
  lit k h := by
    have : cfg.nat = .peano := h.1
    rw [H.machine] at this
    cases this
  intro {e} h := ⟨⟨EraseProof.Steps.np_lift h.1, trivial⟩, ⟨TravFrame.mf_lift h.2, trivial⟩⟩

/-- **An `Erases` derivation of a term that passes the fragment test at `.machine` is an `ErasesM`
derivation**, under the closure conditions `NatPlainHyp`. -/
theorem Erases.toM_natPlain {cfg : ErasureConfig} (H : NatPlainHyp σ cfg) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {t : LBTerm}
    (h : Erases E B lps σ Γ Δ e t) (hp : NatPlainM cfg e) : ErasesM E B lps σ Γ Δ e t :=
  Erases.toM_of H.toMHyp h hp

end EraseProof.Machine.Trav
