import LcnfProof.PassBN.Mor
import LcnfProof.PassBN.Fuel
import Asm.Nat.EvalD

/-!
# From λ□ to λpure through λ□env, with `Nat` primitives

The λ□ semantics with realised `Nat` axioms is `LBEvalD RNat defaultFlags`; the λ□env semantics is
`PassB.N.EvalEnv`; `ReprG v t` says that the λ□env value `v` denotes the λ□ term `t`.

* `reprG_resV`: the λ□env result of an operation on numbers denotes its λ□ result.
* `substlAt_spine`: substitution leaves the body of the encoding of a large number unchanged.
* `EnvStep lenv t v`: the λ□env evaluation of `t` has a value that denotes `v`. The theorems below
  take it as a hypothesis on the program.
* `lbox_to_pure`: if `t` has the λ□ value `v` and `EnvStep lenv t v` holds, then the program that
  pass B compiles from `t`, under `inputCheck`, evaluates to a value related by `W` to a λ□env value
  that denotes `v`. If the value is a number, the program returns this number (`lbox_to_pure_num`).
-/

open Lean EraseProof LcnfProof.LBEnv LcnfProof.Impure LcnfProof.PassB AsmNat LcnfProof.Sim

namespace LcnfProof.PassB.N

/-- `RNat` realises the axiom of `natOpOf`. -/
theorem RNat_of_natOpOf {c : Kername} {op : NatOp} (h : natOpOf c = some op) :
    RNat c = some (op.ar, op.g) := by
  unfold RNat
  rw [show natOps.find? (fun op => toKername op.name == c) = natOpOf c from rfl, h]
  rfl

/-- **Fewer arguments than the arity in λ□**: a realised axiom applied to them evaluates to its
application to their values. -/
theorem natPartial_lbevalD {fl : WcbvFlags} {lenv : GlobalDeclarations} {c : Kername} {op : NatOp}
    (hl : lookupConst lenv c = some ⟨none⟩) (hop : natOpOf c = some op) (as : List LBTerm) :
    ∀ {ts : List LBTerm}, List.Forall₂ (LBEvalD RNat fl lenv) as ts → as.length < op.ar →
      LBEvalD RNat fl lenv (mkApps (.const c) as) (mkApps (.const c) ts) := by
  induction as using List.reverseRecOn with
  | nil =>
    intro ts h hlt
    cases h
    exact .axConst hl (RNat_of_natOpOf hop) (by simpa using hlt)
  | append_singleton as a ih =>
    intro ts h hlt
    obtain ⟨ts', t, rfl, h1, h2⟩ := G0.forall₂_snoc_inv h.flip
    replace h1 := h1.flip
    have hlen := forall₂_length h1
    simp only [List.length_append, List.length_cons, List.length_nil] at hlt
    rw [NaturalModel.LBEvalFuel.mkApps_append_single]
    exact .axPartial (ih h1 (by omega)) hl (RNat_of_natOpOf hop) (by omega) h2

/-- **`natOp` in λ□**: a realised axiom applied to as many arguments as its arity evaluates under
`LBEvalD RNat` to the λ□ result. -/
theorem natOp_lbevalD {fl : WcbvFlags} {lenv : GlobalDeclarations} {c : Kername} {op : NatOp}
    {as ts : List LBTerm} {a t : LBTerm} {xs : List Nat}
    (hl : lookupConst lenv c = some ⟨none⟩) (hop : natOpOf c = some op)
    (har : op.ar = as.length + 1) (h : List.Forall₂ (LBEvalD RNat fl lenv) as ts)
    (ha : LBEvalD RNat fl lenv a t) (hx : (ts ++ [t]).mapM dec = some xs) :
    LBEvalD RNat fl lenv (.app (mkApps (.const c) as) a) ((op.f xs).toLB) := by
  have hlen := forall₂_length h
  refine .axFull (natPartial_lbevalD hl hop as h (by omega)) hl (RNat_of_natOpOf hop) (by omega)
    ha ?_
  rw [NatOp.g, if_pos (by simp; omega), hx]
  rfl

/-- The λ□env result of an operation represents its λ□ result. -/
theorem reprG_resV (r : NatRes) : G0.ReprG (resV r) r.toLB := by
  cases r with
  | nat n => exact reprG_encV n
  | bool b => exact G0.ReprG.con (ts := []) .nil
  | dec b => exact G0.ReprG.con (.cons .box (.cons (G0.ReprG.con (ts := []) .nil) (.cons .box .nil)))

/-- A limb spine is closed above index `0`: substitution at index `k ≥ 1` leaves it. -/
theorem csubst_spine {u : LBTerm} {k : Nat} (hk : 1 ≤ k) :
    ∀ {b : LBTerm} {ds : List Nat}, spine b = some ds → csubst u k b = b
  | .bvar 0, _, _ => by simp [csubst]; omega
  | .app f a, ds, h => by
    simp only [spine] at h
    split at h
    · rename_i ds' d hf ha
      cases a <;> simp [primVal?] at ha
      rename_i p
      simp [csubst, csubst_spine hk hf]
    · cases h

theorem substlAt_spine {b : LBTerm} {ds : List Nat} (h : spine b = some ds) :
    ∀ ts : List LBTerm, NaturalModel.LBEvalFuel.substlAt 1 ts b = b
  | [] => rfl
  | t :: ts => by
    simp only [NaturalModel.LBEvalFuel.substlAt, List.foldl_cons]
    rw [csubst_spine (le_refl 1) h]
    exact substlAt_spine h ts

theorem dec_lambda_substl {na : BinderName} {b : LBTerm} {x : Nat}
    (h : encLit? (.lambda na b) = some x) (ts : List LBTerm) :
    dec (.lambda na (NaturalModel.LBEvalFuel.substlAt 1 ts b)) = some x := by
  cases hs : spine b with
  | none =>
    cases na with
    | anon => simp [encLit?] at h
    | named s => simp [encLit?, hs] at h
  | some ds =>
    rw [substlAt_spine hs]
    cases na with
    | anon => simp [encLit?] at h
    | named s =>
      simp only [encLit?, hs] at h
      split at h
      · split at h
        · rename_i d ds' he
          cases he
          cases h
          simp [dec, hs]
        · cases h
      · cases h

/-- **A λ□ value represented by an encoding decodes to its number** (a partially applied fixpoint
whose remaining body is a limb spine is excluded by `ht`). -/
theorem dec_of_reprG {v : EVal} {t : LBTerm} {x : Nat} (hr : G0.ReprG v t) (hd : decV v = some x)
    (ht : ∀ mfix idx as, t ≠ mkApps (.fix mfix idx) as) : dec t = some x := by
  cases hr with
  | box => simp [decV] at hd
  | prim p =>
    obtain ⟨tg, b⟩ := p
    cases tg
    simpa [decV, dec] using hd
  | clos _ _ _ => exact dec_lambda_substl hd _
  | cfix => simp [decV] at hd
  | fixApp => exact absurd rfl (ht _ _ _)
  | con => simp [decV] at hd

/-- The step from λ□ to λ□env for one program: the λ□env evaluation of `t` to a value that
represents the λ□ result `v`. -/
def EnvStep (lenv : GlobalDeclarations) (t v : LBTerm) : Prop :=
  ∃ rv, EvalEnv lenv [] t rv ∧ G0.ReprG rv v

/-- **λ□ to λpure through λ□env with `Nat` primitives**: if `t` evaluates in λ□ (`LBEvalD RNat`)
to `v`, its λ□env evaluation represents `v` (`EnvStep`), and pass B compiles the program under
`inputCheck`, then the λpure program evaluates to a value related to a representation of `v`. -/
theorem lbox_to_pure {lenv : GlobalDeclarations} {t v : LBTerm} {out : PassBOut}
    (_h : LBEvalD RNat defaultFlags lenv t v) (henv : EnvStep lenv t v)
    (hout : passBOut lenv t = .ok out) (hin : inputCheck lenv t = true) :
    ∃ n w rv, Impure.evalDecl (progOfDecls out.decls) n mainName = .ok w ∧
      G0.ReprG rv v ∧ W lenv (originOf out) rv w := by
  obtain ⟨rv, hrv, hr⟩ := henv
  obtain ⟨n, w, hn, hW⟩ := passB_correct3 hrv hout hin
  exact ⟨n, w, rv, hn, hr, hW⟩

/-- On a number: the λpure program returns `num x` when the λ□ result is `enc x`. -/
theorem lbox_to_pure_num {lenv : GlobalDeclarations} {t : LBTerm} {x : Nat} {out : PassBOut}
    (h : LBEvalD RNat defaultFlags lenv t (enc x)) (henv : ∃ rv, EvalEnv lenv [] t rv ∧ decV rv = some x)
    (hout : passBOut lenv t = .ok out) (hin : inputCheck lenv t = true) :
    ∃ n, Impure.evalDecl (progOfDecls out.decls) n mainName = .ok (.num x) := by
  obtain ⟨rv, hrv, hd⟩ := henv
  obtain ⟨n, w, hn, hW⟩ := passB_correct3 hrv hout hin
  exact ⟨n, (W_decV hW hd) ▸ hn⟩

end LcnfProof.PassB.N
