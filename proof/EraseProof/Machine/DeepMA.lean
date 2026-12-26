import EraseProof.Machine.Value
import EraseProof.Machine.AppCongSat

/-!
# The values of `SrcEvalMA` satisfy `DeepM`

`DeepM` says that a term is a value whose constructor arguments are values. `deepMA`: every value of
the source evaluation `SrcEvalMA` satisfies it. The private helpers of `Value.lean` are repeated here.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine

namespace ValueM

variable {C : Lean.Expr → Lean.Expr → Prop}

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

/-- A `Bool` constructor is a value. -/
private theorem boolE_deep {σ : EvalEnv} (hB : BoolDecl σ) (b : Bool) : DeepM σ (boolE b) := by
  obtain ⟨-, ⟨cf, hf, -, hfi, hfp, hff⟩, ⟨ct, ht, -, hti, htp, htf⟩⟩ := hB
  cases b
  · exact .ctor (args := List.nil) hf (by rw [hfi]; decide) (by simp [hfp, hff]) (by simp)
  · exact .ctor (args := List.nil) ht (by rw [hti]; decide) (by simp [htp, htf]) (by simp)

/-- The proposition of a comparison is a spine of its inductive, which is no table constant. -/
theorem decProp_spine {c : Name} {o : DecOp} (ho : decOp? c = some o) (a a' b : Lean.Expr) :
    kernelOp? o.head = none ∧
      ∃ us, ∃ as : List Lean.Expr, decProp c a a' b = mkAppN (.const o.head us) as.toArray := by
  obtain ⟨hm, rfl⟩ := decOp?_spec ho
  simp only [decOps, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact ⟨by decide, List.cons (.succ .zero) List.nil,
      List.cons (.const ``Nat List.nil) (List.cons a (List.cons b List.nil)), rfl⟩
  · exact ⟨by decide, List.nil, List.cons a' (List.cons b List.nil), rfl⟩
  · exact ⟨by decide, List.nil, List.cons a (List.cons b List.nil), rfl⟩

/-- The proposition of a comparison is an atom spine. -/
theorem decProp_atomSpine {σ : EvalEnv} {c : Name} {o : DecOp} (ho : decOp? c = some o)
    (hd : decDeclB σ o = true) (a a' b : Lean.Expr) : AtomSpine σ (decProp c a a' b) := by
  obtain ⟨-, -, -, -, hat⟩ := decDeclB_spec hd
  obtain ⟨hm, rfl⟩ := decOp?_spec ho
  simp only [decOps, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact .app (.app (.app (.const hat)))
  · exact .app (.app (.const hat))
  · exact .app (.app (.const hat))

/-- The value of a table operation is a literal, a `Bool` constructor value or the constructor value
of `Decidable`. -/
private theorem resExpr_deep {σ : EvalEnv} (hB : BoolDecl σ) {c : Name} {us : List Level}
    {xs : List Nat} {r : NatRes} {v : Lean.Expr}
    (hres : resExprA σ c us xs r = some v) : DeepM σ v := by
  rcases resExprA_cases hres with h | ⟨b, o, x, y, -, ho, -, -, hd, rfl⟩
  · cases r with
    | nat m => cases h; exact .lit
    | bool b => cases h; exact boolE_deep hB b
    | dec b => cases h
  · obtain ⟨-, -, ⟨cv, hcv, hi, -, hp, hf⟩, -, -⟩ := decDeclB_spec hd
    unfold decV decE
    refine .ctor hcv (by rw [hi]; decide) (by simp [hp, hf]) fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact .spine (decProp_atomSpine ho hd _ _ _)
    · exact boolE_deep hB b
    · exact .decPf (.base c x y)

/-- Every value of `SrcEvalMA` is a value whose constructor arguments are values. -/
theorem deepMA {σ : EvalEnv} (hT : TablePlain σ) (hB : BoolDecl σ) {e v : Lean.Expr} (hev : SrcEvalMA σ C e v) : DeepM σ v := by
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
  | recProof => rename_i ih; exact ih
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
  | kernelOpApp _ _ _ _ _ hres => exact resExpr_deep hB hres
  | natZero => exact .lit
  | natSucc => exact .lit
  | atom h =>
    rename_i e
    cases e <;> first | exact .lam | exact .sort | exact .forallE | exact absurd h id


end ValueM

end EraseProof.Machine
