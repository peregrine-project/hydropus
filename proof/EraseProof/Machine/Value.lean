import EraseProof.Machine.Closed

/-!
# The shapes of the source values at `nat := .machine`

`ValueM.DeepM`: the source values whose constructor arguments are values themselves. Compared with
`SrcValue`, they include the spines of constants of the kernel table (`TableSpine`) and of the
proof field of a comparison on literals (`DecPfSpine`). `ValueM.DeepM.ctor_notNat`: a constructor
spine among them is of an inductive other than `Nat`, when the table constants have no arity
(`TablePlain`). `ShapeM`: the shape of a saturated constructor spine or a `Quot.mk` spine.

Counterpart: the values of MetaRocq's `eval_to_value` (`MR P/PCUICWcbvEval.v:570`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine

/-- Spines headed by a constant of the kernel table. -/
inductive TableSpine : Lean.Expr → Prop
  | const {c : Name} {us : List Level} {op : NatOp} : kernelOp? c = some op →
      TableSpine (.const c us)
  | app {f : Lean.Expr} (a : Lean.Expr) : TableSpine f → TableSpine (.app f a)

theorem TableSpine.head {e : Lean.Expr} (h : TableSpine e) :
    ∃ c us op, e.getAppFn = .const c us ∧ kernelOp? c = some op := by
  induction h with
  | const hk => exact ⟨_, _, _, rfl, hk⟩
  | app _ _ ih => exact ih

/-- Spines headed by the proof field of a comparison on literals (`decPf`), the second field of the
value of a comparison (`decV`). -/
inductive DecPfSpine : Lean.Expr → Prop
  | base (c : Name) (x y : Nat) : DecPfSpine (decPf c (.lit (.natVal x)) (.lit (.natVal y)))
  | app {f : Lean.Expr} (a : Lean.Expr) : DecPfSpine f → DecPfSpine (.app f a)

theorem DecPfSpine.head {e : Lean.Expr} (h : DecPfSpine e) :
    ∃ S i x, e.getAppFn = .proj S i x := by
  induction h with
  | base => exact ⟨_, _, _, rfl⟩
  | app _ _ ih => exact ih

/-- A neutral proof projection and the proof field of a comparison are headed by a projection. -/
theorem projSpine_head {σ : EvalEnv} {e : Lean.Expr} (h : PropProj σ e ∨ DecPfSpine e) :
    ∃ S i x, e.getAppFn = .proj S i x :=
  h.elim RelInst.propProj_head DecPfSpine.head

namespace ValueM

/-- `SrcValue`, with the arguments of constructor values values themselves. -/
inductive DeepM (σ : EvalEnv) : Lean.Expr → Prop
  | lam : DeepM σ (.lam n A b bi)
  | sort : DeepM σ (.sort u)
  | forallE : DeepM σ (.forallE n A B bi)
  | spine : AtomSpine σ e → DeepM σ e
  | propProj : PropProj σ e → DeepM σ e
  | ctor {args : List Lean.Expr} : findDecl σ.decls c = some (.ctorInfo cv) → cv.induct ≠ ``Nat →
      args.length = cv.numParams + cv.numFields → (∀ a ∈ args, DeepM σ a) →
      DeepM σ (mkAppN (.const c us) args.toArray)
  | lit : DeepM σ (.lit (.natVal k))
  | quotMk : findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .ctor → DeepM σ a →
      DeepM σ (mkAppN (.const c us) ([α, r, a] : List Lean.Expr).toArray)
  | table : TableSpine e → DeepM σ e
  | decPf : DecPfSpine e → DeepM σ e

private theorem getAppFn_mkAppN_const (c : Name) (us : List Level) (as : List Lean.Expr) :
    (mkAppN (.const c us) as.toArray).getAppFn = .const c us := by
  rw [mkAppN_eq_foldl, foldl_app_getAppFn]; rfl

private theorem AtomSpine.head {σ : EvalEnv} {e : Lean.Expr} (h : AtomSpine σ e) :
    ∃ c us, e.getAppFn = .const c us ∧ σ.isAtom c = true := by
  induction h with
  | const ha => exact ⟨_, _, rfl, ha⟩
  | app _ ih => exact ih

private theorem PropProj.head {σ : EvalEnv} {e : Lean.Expr} (h : PropProj σ e) :
    ∃ S i x, e.getAppFn = .proj S i x := by
  induction h with
  | proj => exact ⟨_, _, _, rfl⟩
  | projProj => exact ⟨_, _, _, rfl⟩
  | app _ ih => exact ih

private theorem isAtom_ctor {σ : EvalEnv} {c : Name} {cv : ConstructorVal}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) : σ.isAtom c = false := by
  unfold EvalEnv.isAtom; rw [hc]; simp [OwnRules]

/-- The arguments of a constructor value are values. -/
private theorem DeepM.ctor_args {σ : EvalEnv} (hT : TablePlain σ) {c : Name} {us : List Level} {cv : ConstructorVal}
    {args : List Lean.Expr} (hc : findDecl σ.decls c = some (.ctorInfo cv))
    (h : DeepM σ (mkAppN (.const c us) args.toArray)) : ∀ a ∈ args, DeepM σ a := by
  have hfn := getAppFn_mkAppN_const c us args
  generalize hx : mkAppN (.const c us) args.toArray = x at h hfn
  cases h with
  | lam | sort | forallE | lit => cases hfn
  | spine hs =>
    obtain ⟨c', us', h1, h2⟩ := AtomSpine.head hs
    rw [hfn] at h1; cases h1
    rw [isAtom_ctor hc] at h2; cases h2
  | propProj hp =>
    obtain ⟨_, _, _, h1⟩ := PropProj.head hp
    rw [hfn] at h1; cases h1
  | decPf hp =>
    obtain ⟨_, _, _, h1⟩ := hp.head
    rw [hfn] at h1; cases h1
  | table ht =>
    obtain ⟨c', us', op, h1, h2⟩ := TableSpine.head ht
    rw [hfn] at h1; cases h1
    exact absurd (specialArity_isSome_ctor hc) (by rw [(hT _ _ h2).arity]; simp)
  | ctor _ _ _ hargs =>
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    obtain ⟨-, -, rfl⟩ := foldl_app_const_inj hx
    exact hargs
  | quotMk hq =>
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    obtain ⟨rfl, -, -⟩ := foldl_app_const_inj hx
    rw [hc] at hq; cases hq

/-- A constructor value is a value of an inductive other than `Nat`. -/
theorem DeepM.ctor_notNat {σ : EvalEnv} (hT : TablePlain σ) {c : Name} {us : List Level}
    {cv : ConstructorVal} {args : List Lean.Expr} (hc : findDecl σ.decls c = some (.ctorInfo cv))
    (h : DeepM σ (mkAppN (.const c us) args.toArray)) : cv.induct ≠ ``Nat := by
  have hfn := getAppFn_mkAppN_const c us args
  generalize hx : mkAppN (.const c us) args.toArray = x at h hfn
  cases h with
  | lam | sort | forallE | lit => cases hfn
  | spine hs =>
    obtain ⟨c', us', h1, h2⟩ := AtomSpine.head hs
    rw [hfn] at h1; cases h1
    rw [isAtom_ctor hc] at h2; cases h2
  | propProj hp =>
    obtain ⟨_, _, _, h1⟩ := PropProj.head hp
    rw [hfn] at h1; cases h1
  | decPf hp =>
    obtain ⟨_, _, _, h1⟩ := hp.head
    rw [hfn] at h1; cases h1
  | table ht =>
    obtain ⟨c', us', op, h1, h2⟩ := TableSpine.head ht
    rw [hfn] at h1; cases h1
    exact absurd (specialArity_isSome_ctor hc) (by rw [(hT _ _ h2).arity]; simp)
  | ctor hc' hnN _ _ =>
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    obtain ⟨rfl, -, -⟩ := foldl_app_const_inj hx
    rw [hc] at hc'; cases hc'
    exact hnN
  | quotMk hq =>
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    obtain ⟨rfl, -, -⟩ := foldl_app_const_inj hx
    rw [hc] at hq; cases hq

/-- The η-expansion of a short spine is a λ. -/
private theorem etaSpine?_lam {σ : EvalEnv} {c : Name} {us : List Level} {as : List Lean.Expr}
    {e' : Lean.Expr} (h : σ.etaSpine? c us as = some e') : ∃ n A b bi, e' = .lam n A b bi := by
  unfold EvalEnv.etaSpine? at h
  split at h
  next ci ar _ _ =>
    split at h
    · obtain ⟨ty, -, hl⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨k, hk⟩ : ∃ k, ar - as.length = k + 1 := ⟨ar - as.length - 1, by omega⟩
      rw [hk] at hl
      cases ty with
      | forallE n d b bi =>
        obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hl
        exact ⟨_, _, _, _, rfl⟩
      | _ => cases hl
    · cases h
  · cases h

private theorem BlocksCong_ctor {σ : EvalEnv} {e : Lean.Expr} {c : Name} {us : List Level}
    {cv : ConstructorVal} (he : e.getAppFn = .const c us)
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) : BlocksCong σ e := by
  cases e with
  | app f a => exact .inl ⟨c, us, cv, he, hc⟩
  | const => exact .inl ⟨c, us, cv, he, hc⟩
  | _ => cases he

private theorem BlocksCong_quot {σ : EvalEnv} {e : Lean.Expr} {c : Name} {us : List Level}
    {qv : QuotVal} (he : e.getAppFn = .const c us)
    (hc : findDecl σ.decls c = some (.quotInfo qv)) (hk : qv.kind = .ctor) : BlocksCong σ e := by
  cases e with
  | app f a => exact .inr (.inr ⟨c, us, qv, he, hc, hk⟩)
  | const => exact .inr (.inr ⟨c, us, qv, he, hc, hk⟩)
  | _ => cases he

variable {C : Lean.Expr → Lean.Expr → Prop}

/-- The value of a kernel operation is a literal or a `Bool` constructor value. -/
private theorem resExpr_deep {σ : EvalEnv} (hB : BoolDecl σ) {r : NatRes} {v : Lean.Expr}
    (hres : resExpr r = some v) : DeepM σ v := by
  cases r with
  | nat m => cases hres; exact .lit
  | bool b =>
    cases hres
    obtain ⟨-, ⟨cf, hf, -, hfi, hfp, hff⟩, ⟨ct, ht, -, hti, htp, htf⟩⟩ := hB
    cases b
    · exact .ctor (args := List.nil) hf (by rw [hfi]; decide) (by simp [hfp, hff]) (by simp)
    · exact .ctor (args := List.nil) ht (by rw [hti]; decide) (by simp [htp, htf]) (by simp)
  | dec b => cases hres

/-- Every evaluation result is a value whose constructor arguments are values. -/
theorem deepM {σ : EvalEnv} (hT : TablePlain σ) (hB : BoolDecl σ) {e v : Lean.Expr} (hev : SrcEvalM σ C e v) : DeepM σ v := by
  induction hev with
  | beta _ _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | delta _ _ _ ih => exact ih
  | deltaRec => rename_i ih; exact ih
  | constAtom h => exact .spine (.const h)
  | eta h =>
    obtain ⟨_, _, _, _, rfl⟩ := etaSpine?_lam h
    exact .lam
  | @ctor c cv us as vs hc hnN hl hlv _ ih =>
    refine .ctor hc hnN (hlv ▸ hl) fun a ha => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨a', ha'⟩ : ∃ a', as[i]? = some a' := ⟨as[i], List.getElem?_eq_getElem (by omega)⟩
    exact ih i a' _ ha' (List.getElem?_eq_getElem hi)
  | casesIota _ _ _ _ _ _ _ _ ih => exact ih
  | casesLitZero _ _ _ _ _ _ _ _ ih => exact ih
  | casesLitSucc _ _ _ _ _ _ _ _ ih => exact ih
  | casesProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | quotMk hc hk _ ih => exact .quotMk hc hk ih
  | quotLift _ _ _ _ _ _ _ _ _ ih => exact ih
  | recIota => rename_i ih; exact ih
  | recIotaMut => rename_i ih; exact ih
  | recIotaNested => rename_i ih; exact ih
  | proj _ hcv hfs ihm =>
    obtain ⟨C, us, cv, ps, hC, -, -, -, -, rfl⟩ := hcv
    exact DeepM.ctor_args hT hC ihm _ (List.mem_append_right _ (List.mem_of_getElem? hfs))
  | projProp hS _ hm _ =>
    rcases hm with hm | hm
    · exact .propProj (.proj hS hm)
    · exact .propProj (.projProj hS hm)
  | lit => exact .lit
  | appCong _ _ _ hb _ ihf _ =>
    cases ihf with
    | table ht => exact .table (.app _ ht)
    | lam | sort | forallE | lit => exact absurd trivial hb
    | spine hs => exact .spine (.app hs)
    | propProj hp => exact .propProj (.app hp)
    | decPf hp => exact .decPf (.app _ hp)
    | ctor hc _ _ _ => exact absurd (BlocksCong_ctor (getAppFn_mkAppN_const _ _ _) hc) hb
    | quotMk hc hk _ => exact absurd (BlocksCong_quot (getAppFn_mkAppN_const _ _ _) hc hk) hb
  | mdata _ ih => exact ih
  | kernelConst hk => exact .table (.const hk)
  | kernelOp _ _ _ _ hres _ => exact resExpr_deep hB hres
  | natZero => exact .lit
  | natSucc => exact .lit
  | atom h =>
    rename_i e
    cases e <;> first | exact .lam | exact .sort | exact .forallE | exact absurd h id


end ValueM

/-- The shape of a source value with a special head: a saturated constructor spine or a `Quot.mk`
spine. -/
def ShapeM (σ : EvalEnv) (a : Lean.Expr) : Prop :=
  (∃ C us args cv, a = mkAppN (.const C us) (args : List Lean.Expr).toArray ∧
      findDecl σ.decls C = some (.ctorInfo cv) ∧ args.length = cv.numParams + cv.numFields) ∨
    ∃ C us α r x qv, a = mkAppN (.const C us) ([α, r, x] : List Lean.Expr).toArray ∧
      findDecl σ.decls C = some (.quotInfo qv) ∧ qv.kind = .ctor

/-- The values of `SrcEvalM` that are special spines have the shape of a constructor or `Quot.mk`
value. -/
def ValueSpecial (σ : EvalEnv) (C : Lean.Expr → Lean.Expr → Prop) : Prop :=
  ∀ {e v : Lean.Expr}, SrcEvalM σ C e v → SpecialSpine σ v → ShapeM σ v

/-- **The values of `SrcEvalM` that are special spines are constructor or `Quot.mk` values.** -/
theorem valueSpecial {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop} (hT : TablePlain σ)
    (hB : BoolDecl σ) : ValueSpecial σ C := by
  intro e v hev hs
  have hd := ValueM.deepM hT hB hev
  obtain ⟨c, us, hc, hsp⟩ := hs
  cases hd with
  | ctor hC _ hlen _ => exact .inl ⟨_, _, _, _, rfl, hC, hlen⟩
  | quotMk hC hk _ => exact .inr ⟨_, _, _, _, _, _, rfl, hC, hk⟩
  | spine hsp' =>
    obtain ⟨c', us', hc', hat⟩ := RelInst.atomSpine_head hsp'
    rw [hc] at hc'
    cases hc'
    exfalso
    unfold EvalEnv.isAtom at hat
    rcases hsp with ⟨cv, hcv⟩ | hco | ⟨qv, hqv, hqa⟩ | ⟨rv, hrv⟩
    · simp [hcv, OwnRules] at hat
    · split at hat
      · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hat
        rw [hat.1.1.2] at hco
        cases hco
      · cases hat
    · cases hk : qv.kind <;> simp [hqv, OwnRules, hk, quotEvalArity] at hat hqa
    · simp [hrv, OwnRules] at hat
  | propProj hp =>
    obtain ⟨S, i, e₀, he⟩ := RelInst.propProj_head hp
    rw [he] at hc
    cases hc
  | decPf hp =>
    obtain ⟨S, i, e₀, he⟩ := hp.head
    rw [he] at hc
    cases hc
  | table ht =>
    exfalso
    obtain ⟨c', us', op, h1, h2⟩ := ht.head
    rw [hc] at h1; cases h1
    have har := (hT _ _ h2).arity
    rcases hsp with ⟨cv, hcv⟩ | hco | ⟨qv, hqv, hqa⟩ | ⟨rv, hrv⟩
    · have := Pipeline.Spec.specialArity_isSome_ctor hcv; rw [har] at this; cases this
    · have := Pipeline.Spec.specialArity_isSome_casesOn (Option.isSome_iff_exists.1 hco).choose_spec
      rw [har] at this; cases this
    · have : specialArity σ c = quotEvalArity qv.kind := by unfold specialArity; rw [hqv]
      rw [har] at this; rw [← this] at hqa; cases hqa
    · have := Pipeline.Spec.specialArity_isSome_rec hrv; rw [har] at this; cases this
  | lam | sort | forallE | lit => simp [Lean.Expr.getAppFn] at hc

end EraseProof.Machine
