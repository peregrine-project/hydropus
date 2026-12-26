import LcnfProof.Init.FunChk
import LcnfProof.Init.CloData

/-!
# Partial application and over-application of function-typed variables

`KVal` and `LamOK` record that the kernel λ of a function-typed variable has at least as many
leading binders as its run-time type has arrows (`arrArity`). With it the value of an application
`let r := f y₁ … yⱼ` of a variable `f` of `Φ` to fewer arguments than its type has arrows is again
a λ of sufficient arity, related at the remaining type:

* `spine_lam`, `kval_app_lam`: β on a λ of sufficient arity gives a λ of the remaining arity;
* `vsemF_over`: `f` at `data ⇒ … ⇒ data ⇒ (a ⇒ b)` applied to its data arguments is related at
  `a ⇒ b` (`LRel.appN` for the value, `kval_app_lam` for `KVal`);
* the cases of the checker `fchkR` (`Init/FunChkR.lean`): `papA` (`f` at `data ⇒ … ⇒ data` with
  more arrows than arguments, the result at the remaining `data ⇒ … ⇒ data`) and `overA` (`f` at
  `data ⇒ … ⇒ data ⇒ t` with `t` an arrow type, the result at `t`), with their soundness given
  the soundness of the recursive call (`papA_sound`, `overA_sound`).

Counterpart: CertiRocq's closure conversion (`closure_conversion_correct`,
`LambdaANF/closure_conversion_correct.v:648`; `cc_approx_val` at `Vfun`,
`LambdaANF/logical_relations_cc.v:53`), where a partial application of a closure is a closure; rule
`anf_App` of `anf_cvt_rel` (`LambdaBox_to_LambdaANF/anf.v:447`) applies one argument per call, so
an application whose result is a function is again a function value.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF EraseProof.Nest

namespace LcnfProof.Init.FunPap

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloVar LcnfProof.Init.FunParam
  LcnfProof.Init.FunRec LcnfProof.Init.FunCall LcnfProof.Init.FunSplit Front.Lcnf.Check
  LcnfProof.Init.FunChk LcnfProof.Init.FunAppN LcnfProof.Init.CloData LcnfProof.Init.CloSim

variable {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop}

/-! ## The value of a partial application -/

variable {P : Prog}

/-- The value of a spine on a λ with more binders than arguments is a λ with the remaining
binders. -/
theorem spine_lam {f : Lean.Expr} {xs : List Lean.Expr} {v : Lean.Expr}
    (hs : SpineEval σ C f xs v) : ∀ m, 0 < m → IsLam f → xs.length + m ≤ lamArity f →
      IsLam v ∧ m ≤ lamArity v := by
  induction hs with
  | nil => intro m _ hl hm; exact ⟨hl, by simpa using hm⟩
  | @cons f x g v xs h1 _ _ ih =>
    intro m hm hl ha
    obtain ⟨n, T, b, bi, rfl⟩ := hl
    obtain ⟨s', -, hb⟩ := srcEval_app_lam_inv h1
    simp only [lamArity, List.length_cons] at ha
    have hb0 : 0 < lamArity b := by omega
    cases b with
    | lam n' T' b' bi' =>
      simp only [Lean.Expr.instantiate1'] at hb
      have hg := srcEval_lam_inv hb
      subst hg
      refine ih m hm ⟨_, _, _, _, rfl⟩ ?_
      have := lamArity_inst s' (.lam n' T' b' bi') 0
      simp only [Lean.Expr.instantiate1'] at this
      omega
    | _ => simp [lamArity] at hb0

/-- **`kval_app_lam`**: the application of a λ with at least
`xs.length + arrArity t` binders, `t` an arrow type, evaluates to a λ with at least `arrArity t` binders (by β, `spine_lam`). -/
theorem kval_app_lam {lam : Lean.Expr} {xs : List Lean.Expr} {a b : FTy} {va : Lean.Expr}
    (hlen : xs.length + arrArity (.arr a b) ≤ lamArity lam) (hlam : IsLam lam)
    (hev : SrcEval σ C (mkAppN lam xs.toArray) va) : KVal σ C (.arr a b) va := by
  obtain ⟨n0, T0, b0, bi0, rfl⟩ := hlam
  rw [mkAppN_eq_foldl] at hev
  obtain ⟨hsp, -⟩ := spineEval_of_eval (fun g h => srcEval_lam_inv h) (fun c us h => by cases h)
    xs va hev
  exact spine_lam hsp (arrArity (.arr a b)) (by simp [arrArity]) ⟨_, _, _, _, rfl⟩ hlen

/-- **The value of an application of a function-typed variable with an arrow result**: `f` of
`Φ` at `data ⇒ … ⇒ data ⇒ (a ⇒ b)` applied to as many data variables as it has data arrows; the
value is related at `a ⇒ b`, and its kernel value is a λ of sufficient arity (`kval_app_lam`,
from the arity that `KVal` records of `f`'s λ). Counterpart: rule `anf_App` of `anf_cvt_rel`
(CertiRocq `LambdaBox_to_LambdaANF/anf.v:447`), whose result is again a closure. -/
theorem vsemF_over {H : Nat → Prop} {Φ : List (FVarId × FTy × Lean.Expr)}
    {N : List FVarId} {R : RCtx} {val : LetValue .pure} {f y : FVarId} {ys : List FVarId}
    {a b : FTy} {lam : Lean.Expr}
    (hval : val = .fvar f ((List.cons y ys).map Arg.fvar).toArray) (hnd : (dom Φ).Nodup)
    (hm : (f, FTy.arrs ((List.cons y ys).map fun _ => FTy.data none) (.arr a b), lam) ∈ Φ)
    (hy : ∀ z ∈ List.cons y ys, z ∉ dom Φ) :
    VSemF σ C P H Φ N R (.arr a b) val
      (mkAppN (.fvar f) ((List.cons y ys).map Lean.Expr.fvar).toArray) := by
  intro θ ρ B va _ _ hsr _ _ hΦ hev
  obtain ⟨hkv, fv, hfv, hlr⟩ := hΦ f _ lam hm
  have hlam : IsLam lam := hkv.isLam (by intro c fs h; simp [FTy.arrs] at h)
  have harl := hkv.arity
  have hf : substF (phiSubst Φ ++ θ) 0 (.fvar f) = lam := substF_fvar_some (sfind_phi_fun hnd hm)
  rw [substF_mkAppN, hf] at hev
  have hkA : KVal σ C (.arr a b) va := by
    refine kval_app_lam ?_ hlam (by simpa using hev)
    rw [arrArity_arrs, List.length_map] at harl
    simpa using harl
  rw [mkAppN_eq_foldl, List.map_map] at hev
  obtain ⟨n0, T0, b0, bi0, rfl⟩ := hlam
  obtain ⟨hsp, hargs⟩ := spineEval_of_eval (fun g h => srcEval_lam_inv h)
    (fun c us h => by cases h) _ va hev
  have hb : ∀ z ∈ List.cons y ys, ∃ b, sfind θ z = some b := by
    intro z hz
    obtain ⟨a', ha'⟩ := hargs _ (List.mem_map.mpr ⟨z, hz, rfl⟩)
    change SrcEval σ C (substF (phiSubst Φ ++ θ) 0 (.fvar z)) a' at ha'
    cases hs : sfind θ z with
    | some b => exact ⟨b, rfl⟩
    | none =>
      rw [substF_fvar_none (by rw [sfind_phi_data (hy z hz)]; exact hs)] at ha'
      exact (srcEval_fvar_inv ha').elim
  obtain ⟨ws, hmw, hl⟩ := argRel (P := P) (Φ := Φ) hsr (List.cons y ys) hy hb
  obtain ⟨n, r, hap, hvr⟩ := LRel.appN hlr hl hsp
  refine ⟨n + 1, r, ?_, hkA, hvr⟩
  subst hval
  simp only [evalLet, argVals, hmw, hfv]
  exact hap

/-! ## The checker cases -/

/-- `some m` when `t` is `data ⇒ … ⇒ data` with `m` arrows. -/
def dataArity : FTy → Option Nat
  | .data none => some 0
  | .arr (.data none) b => (dataArity b).map (· + 1)
  | _ => none

/-- The number of arrows left after applying the variable `f` of `Ft` to `k` arguments, when its
type is `data ⇒ … ⇒ data` with more than `k` arrows. -/
def papRest (Ft : List (FVarId × FTy)) (f : FVarId) (k : Nat) : Option Nat :=
  match Ft.find? (fun p => p.1 == f) with
  | some p => (dataArity p.2).bind fun m => if k < m then some (m - k) else none
  | none => none

/-- **The partial-application case** of `fchkR`, with `go` the checker at the next fuel. -/
def papA (σ : EvalEnv) (go : List (FVarId × FTy) → List FVarId → RCtx → Lean.Expr → Code .pure → Bool)
    (Ft : List (FVarId × FTy)) (N : List FVarId) (R : RCtx) (e : Lean.Expr) (c : Code .pure) : Bool :=
  match c with
  | .let d k =>
    match d.value with
    | .fvar f args =>
      match Init.argVars? args with
      | some ys =>
        match papRest Ft f ys.length with
        | some m =>
          !ys.isEmpty && ys.all (fun y => !inFt Ft y) && !inFt Ft d.fvarId &&
            match splitFind σ d.fvarId (appTgtN f ys) e with
            | some (_, e') =>
              go ((d.fvarId, FTy.arrs (List.replicate m (.data none)) (.data none)) :: Ft) N R e' k
            | none => false
        | none => false
      | none => false
    | _ => false
  | _ => false

/-- `some t'` when `t` is `data ⇒ … ⇒ data ⇒ t'` with `k` data arrows and `t'` an arrow type. -/
def overRest : Nat → FTy → Option FTy
  | 0, .arr a b => some (.arr a b)
  | k + 1, .arr (.data none) b => overRest k b
  | _, _ => none

/-- **The over-application case** of `fchkR`: `let r := f y₁ … yⱼ` with `f` of `Ft` at
`data ⇒ … ⇒ data ⇒ t` (`j` data arrows), `t` an arrow type; the continuation is checked with `r`
in `Ft` at `t`. -/
def overA (σ : EvalEnv) (go : List (FVarId × FTy) → List FVarId → RCtx → Lean.Expr → Code .pure → Bool)
    (Ft : List (FVarId × FTy)) (N : List FVarId) (R : RCtx) (e : Lean.Expr) (c : Code .pure) : Bool :=
  match c with
  | .let d k =>
    match d.value with
    | .fvar f args =>
      match Init.argVars? args with
      | some ys =>
        match Ft.find? (fun p => p.1 == f) with
        | some p =>
          match overRest ys.length p.2 with
          | some t =>
            !ys.isEmpty && ys.all (fun y => !inFt Ft y) && !inFt Ft d.fvarId &&
              match splitFind σ d.fvarId (appTgtN f ys) e with
              | some (_, e') => go ((d.fvarId, t) :: Ft) N R e' k
              | none => false
          | none => false
        | none => false
      | none => false
    | _ => false
  | _ => false

/-! ## Soundness of the cases -/

theorem dataArity_spec : ∀ {t : FTy} {m : Nat}, dataArity t = some m →
    t = FTy.arrs (List.replicate m (.data none)) (.data none)
  | .data none, m, h => by simp only [dataArity, Option.some.injEq] at h; subst h; rfl
  | .arr (.data none) b, m, h => by
    simp only [dataArity, Option.map_eq_some_iff] at h
    obtain ⟨m', h', rfl⟩ := h
    rw [dataArity_spec h']
    rfl
  | .data (some _), _, h | .ctor _ _, _, h => by simp [dataArity] at h
  | .arr (.data (some _)) _, _, h | .arr (.arr _ _) _, _, h | .arr (.ctor _ _) _, _, h => by
    simp [dataArity] at h

theorem arrs_append : ∀ (as bs : List FTy) (b : FTy),
    FTy.arrs (as ++ bs) b = FTy.arrs as (FTy.arrs bs b)
  | List.nil, _, _ => rfl
  | a :: as, bs, b => by simp only [List.cons_append, FTy.arrs, arrs_append as bs b]

/-- **Soundness of the partial-application case**, given the soundness of `go`. -/
theorem papA_sound {P : Prog} {H : Nat → Prop}
    {go : List (FVarId × FTy) → List FVarId → RCtx → Lean.Expr → Code .pure → Bool}
    {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {e : Lean.Expr} {c : Code .pure}
    {Φ : List (FVarId × FTy × Lean.Expr)} (hsh : shapeOf Φ = Ft) (hnd : (Ft.map (·.1)).Nodup)
    (hdnd : (dom Φ).Nodup) (h : papA σ go Ft N R e c = true)
    (ih : ∀ (Ft' : List (FVarId × FTy)) (e' : Lean.Expr) (k : Code .pure)
      (Φ' : List (FVarId × FTy × Lean.Expr)), shapeOf Φ' = Ft' → (Ft'.map (·.1)).Nodup →
      go Ft' N R e' k = true → FSem σ C P H Φ' N R e' k) :
    FSem σ C P H Φ N R e c := by
  unfold papA at h
  split at h
  swap; · cases h
  rename_i d k
  split at h
  swap; · cases h
  rename_i f args hv
  split at h
  swap; · cases h
  rename_i ys hys
  split at h
  swap; · cases h
  rename_i m hm
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨hne, hy⟩, hdF⟩, h⟩ := h
  split at h
  swap; · cases h
  rename_i a e' hsp
  obtain ⟨ha, hsplit⟩ := splitFind_sound (C := C) hsp
  have ha' := appTgtN_eq ha
  subst ha'
  -- the entry of `f`
  unfold papRest at hm
  split at hm
  swap; · cases hm
  rename_i p hp
  simp only [Option.bind_eq_some_iff] at hm
  obtain ⟨M, hM, hlt⟩ := hm
  split at hlt
  swap; · cases hlt
  rename_i hlt'
  cases hlt
  have hpm := List.mem_of_find?_eq_some hp
  have hpf : p.1 = f := by simpa using List.find?_some hp
  rw [← hsh] at hpm
  simp only [shapeOf, List.mem_map] at hpm
  obtain ⟨⟨f', t', lam⟩, hmΦ, hpe⟩ := hpm
  rw [← hpe] at hpf hM
  simp only at hpf hM
  subst hpf
  have ht := dataArity_spec hM
  subst ht
  obtain ⟨y, ys', rfl⟩ := List.exists_cons_of_ne_nil (by simpa using hne)
  have hrest : List.replicate (M - (y :: ys').length) (FTy.data none) ≠ List.nil := by
    simp only [ne_eq, List.replicate_eq_nil_iff]; omega
  have htype : FTy.arrs (List.replicate M (.data none)) (.data none) =
      FTy.arrs ((y :: ys').map fun _ => FTy.data none)
        (FTy.arrs (List.replicate (M - (y :: ys').length) (.data none)) (.data none)) := by
    rw [← arrs_append, List.map_const', ← List.replicate_add]
    congr 2; omega
  rw [htype] at hmΦ
  have hy' : ∀ z ∈ y :: ys', inFt Ft z = false := fun z hz => by
    simpa using List.all_eq_true.mp hy z hz
  have hval : d.value = .fvar f' ((y :: ys').map Arg.fvar).toArray := by
    rw [hv]
    have hargs := argVars?_spec hys
    cases args with
    | mk l => simp only at hargs; subst hargs; rfl
  have hnd2 : (((d.fvarId, FTy.arrs (List.replicate (M - (y :: ys').length) (.data none))
      (.data none)) :: Ft).map (·.1)).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, hnd⟩
    have : inFt Ft d.fvarId = true := by
      simp only [List.mem_map] at hmem
      obtain ⟨q, hq, hqe⟩ := hmem
      exact List.any_eq_true.mpr ⟨q, hq, by simp [hqe]⟩
    rw [hdF] at this; cases this
  obtain ⟨r, rs, hrs⟩ := List.exists_cons_of_ne_nil hrest
  refine fsem_letF (t := FTy.arrs (List.replicate (M - (y :: ys').length) (.data none)) (.data none))
    ?_ hsplit (fun va => ih _ _ k _ (by rw [shapeOf_cons, hsh]) hnd2 h)
  rw [hrs] at hmΦ ⊢
  exact vsemF_over hval hdnd hmΦ (fun z hz => not_dom_of hsh (hy' z hz))

theorem overRest_spec : ∀ {k : Nat} {t t' : FTy}, overRest k t = some t' →
    ∃ a b, t' = .arr a b ∧ t = FTy.arrs (List.replicate k (.data none)) t'
  | 0, .arr a b, t', h => by
    simp only [overRest, Option.some.injEq] at h; subst h; exact ⟨a, b, rfl, rfl⟩
  | k + 1, .arr (.data none) b, t', h => by
    simp only [overRest] at h
    obtain ⟨a', b', rfl, ht⟩ := overRest_spec h
    exact ⟨a', b', rfl, by rw [ht]; rfl⟩
  | 0, .data _, _, h | 0, .ctor _ _, _, h => by simp [overRest] at h
  | k + 1, .data _, _, h | k + 1, .ctor _ _, _, h => by simp [overRest] at h
  | k + 1, .arr (.data (some _)) _, _, h | k + 1, .arr (.arr _ _) _, _, h
  | k + 1, .arr (.ctor _ _) _, _, h => by simp [overRest] at h

/-- **Soundness of the over-application case**, given the soundness of `go`. -/
theorem overA_sound {P : Prog} {H : Nat → Prop}
    {go : List (FVarId × FTy) → List FVarId → RCtx → Lean.Expr → Code .pure → Bool}
    {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {e : Lean.Expr} {c : Code .pure}
    {Φ : List (FVarId × FTy × Lean.Expr)} (hsh : shapeOf Φ = Ft) (hnd : (Ft.map (·.1)).Nodup)
    (hdnd : (dom Φ).Nodup) (h : overA σ go Ft N R e c = true)
    (ih : ∀ (Ft' : List (FVarId × FTy)) (e' : Lean.Expr) (k : Code .pure)
      (Φ' : List (FVarId × FTy × Lean.Expr)), shapeOf Φ' = Ft' → (Ft'.map (·.1)).Nodup →
      go Ft' N R e' k = true → FSem σ C P H Φ' N R e' k) :
    FSem σ C P H Φ N R e c := by
  unfold overA at h
  split at h
  swap; · cases h
  rename_i d k
  split at h
  swap; · cases h
  rename_i f args hv
  split at h
  swap; · cases h
  rename_i ys hys
  split at h
  swap; · cases h
  rename_i p hp
  split at h
  swap; · cases h
  rename_i t hot
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨hne, hy⟩, hdF⟩, h⟩ := h
  split at h
  swap; · cases h
  rename_i a e' hsp
  obtain ⟨ha, hsplit⟩ := splitFind_sound (C := C) hsp
  have ha' := appTgtN_eq ha
  subst ha'
  have hpm := List.mem_of_find?_eq_some hp
  have hpf : p.1 = f := by simpa using List.find?_some hp
  rw [← hsh] at hpm
  simp only [shapeOf, List.mem_map] at hpm
  obtain ⟨⟨f', t', lam⟩, hmΦ, hpe⟩ := hpm
  rw [← hpe] at hpf hot
  simp only at hpf hot
  subst hpf
  obtain ⟨a0, b0, rfl, ht⟩ := overRest_spec hot
  subst ht
  obtain ⟨y, ys', rfl⟩ := List.exists_cons_of_ne_nil (by simpa using hne)
  have htype : FTy.arrs (List.replicate (y :: ys').length (.data none)) (.arr a0 b0) =
      FTy.arrs ((y :: ys').map fun _ => FTy.data none) (.arr a0 b0) := by
    rw [List.map_const']
  rw [htype] at hmΦ
  have hy' : ∀ z ∈ y :: ys', inFt Ft z = false := fun z hz => by
    simpa using List.all_eq_true.mp hy z hz
  have hval : d.value = .fvar f' ((y :: ys').map Arg.fvar).toArray := by
    rw [hv]
    have hargs := argVars?_spec hys
    cases args with
    | mk l => simp only at hargs; subst hargs; rfl
  have hnd2 : (((d.fvarId, FTy.arr a0 b0) :: Ft).map (·.1)).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, hnd⟩
    have : inFt Ft d.fvarId = true := by
      simp only [List.mem_map] at hmem
      obtain ⟨q, hq, hqe⟩ := hmem
      exact List.any_eq_true.mpr ⟨q, hq, by simp [hqe]⟩
    rw [hdF] at this; cases this
  exact fsem_letF (vsemF_over hval hdnd hmΦ (fun z hz => not_dom_of hsh (hy' z hz))) hsplit
    (fun va => ih _ _ k _ (by rw [shapeOf_cons, hsh]) hnd2 h)

end LcnfProof.Init.FunPap
