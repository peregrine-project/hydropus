import EraseProof.Machine.FixedMA

/-!
# Evaluation results of the machine evaluation `SrcEvalMA`

`resMA_of_eval`: every value of `SrcEvalMA` is a `ResMA`, a value (`ValueMA`) that evaluates to
itself only, is no saturated table application, and whose arguments are results when it is a
constructor spine. `fieldsMA_of_eval`: so the fields of a constructor value are values that evaluate
to themselves only, as the cases `casesIota`, `recIota` and `recIotaMut` need. The values add the
partial table spines (`ValueMA.table`) to `SrcValue`; the environment satisfies `TableOK`: the table constants have no arity, `Nat.zero` and `Nat.succ` are
constructors of `Nat`, and `Bool` is declared (`BoolDecl`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open EraseProof.SrcDefeq

namespace EraseProof.Machine

variable {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop}

/-- The values of `SrcEvalMA`: those of `SrcValue` (constructor spines of inductives other than
`Nat`, `Quot.mk` spines of any element) and the table constants applied to fewer arguments than
their operation's arity. -/
inductive ValueMA (σ : EvalEnv) : Lean.Expr → Prop
  | lam {n : Name} {A b : Lean.Expr} {bi : BinderInfo} : ValueMA σ (.lam n A b bi)
  | sort {u : Level} : ValueMA σ (.sort u)
  | forallE {n : Name} {A B : Lean.Expr} {bi : BinderInfo} : ValueMA σ (.forallE n A B bi)
  | spine {e : Lean.Expr} : AtomSpine σ e → ValueMA σ e
  | propProj {e : Lean.Expr} : PropProj σ e → ValueMA σ e
  | ctor {c : Name} {us : List Level} {cv : ConstructorVal} {args : List Lean.Expr} :
      findDecl σ.decls c = some (.ctorInfo cv) → cv.induct ≠ ``Nat →
      args.length = cv.numParams + cv.numFields → ValueMA σ (mkAppN (.const c us) args.toArray)
  | lit {k : Nat} : ValueMA σ (.lit (.natVal k))
  | quotMk {c : Name} {us : List Level} {qv : QuotVal} {α r a : Lean.Expr} :
      findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .ctor →
      ValueMA σ (mkAppN (.const c us) ([α, r, a] : List Lean.Expr).toArray)
  | table {c : Name} {us : List Level} {op : NatOp} {bs : List Lean.Expr} :
      kernelOp? c = some op → bs.length < op.ar → ValueMA σ (mkAppN (.const c us) bs.toArray)
  | decPf {e : Lean.Expr} : DecPfSpine e → ValueMA σ e

/-- An evaluation result of `SrcEvalMA`. -/
inductive ResMA (σ : EvalEnv) (C : Lean.Expr → Lean.Expr → Prop) : Lean.Expr → Prop
  | mk {v : Lean.Expr} : ValueMA σ v → FixedMA σ C v → ¬ KernelFull v →
      (∀ c us cv (as : List Lean.Expr), findDecl σ.decls c = some (.ctorInfo cv) →
        v = mkAppN (.const c us) as.toArray → ∀ a ∈ as, ResMA σ C a) → ResMA σ C v

/-- The environment's side of the kernel table: the table constants have no arity, `Nat.zero` and
`Nat.succ` are constructors of `Nat`, and `Bool` is declared. -/
structure TableOK (σ : EvalEnv) : Prop where
  noArity : ∀ c op, kernelOp? c = some op → specialArity σ c = none
  zero : ∃ cv, findDecl σ.decls ``Nat.zero = some (.ctorInfo cv) ∧ cv.induct = ``Nat
  succ : ∃ cv, findDecl σ.decls ``Nat.succ = some (.ctorInfo cv) ∧ cv.induct = ``Nat
  bool : BoolDecl σ

/-- The table constants are neither `Nat.zero` nor `Nat.succ`. -/
theorem kernelOp_ne {c : Name} {op : NatOp} (hk : kernelOp? c = some op) :
    c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ := by
  have h1 := List.find?_some hk
  have h := List.mem_of_find?_eq_some hk
  simp only [kernelOps, List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [beq_iff_eq] at h1
  subst h1
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

/-- A constant with an arity is outside the kernel table. -/
theorem kernelOp_none_of_arity (hT : TableOK σ) {c : Name} {ar : Nat}
    (har : specialArity σ c = some ar) : kernelOp? c = none := by
  cases hk : kernelOp? c with
  | none => rfl
  | some op => rw [hT.noArity c op hk] at har; cases har

/-- A constructor of an inductive other than `Nat` is neither `Nat.zero` nor `Nat.succ`. -/
theorem ctor_ne_zero_succ (hT : TableOK σ) {c : Name} {cv : ConstructorVal}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) (hnN : cv.induct ≠ ``Nat) :
    c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ := by
  obtain ⟨cz, hz, hzN⟩ := hT.zero
  obtain ⟨cs, hs, hsN⟩ := hT.succ
  constructor
  · rintro rfl; rw [hz] at hc; cases hc; exact hnN hzN
  · rintro rfl; rw [hs] at hc; cases hc; exact hnN hsN

/-- An atom constant is neither `Nat.zero` nor `Nat.succ`. -/
theorem atom_ne_zero_succ (hT : TableOK σ) {c : Name} (ha : σ.isAtom c = true) :
    c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ := by
  have hsa := (SimIota.isAtom_spec ha).2
  obtain ⟨cz, hz, -⟩ := hT.zero
  obtain ⟨cs, hs, -⟩ := hT.succ
  constructor
  · rintro rfl; unfold specialArity at hsa; rw [hz] at hsa; cases hsa
  · rintro rfl; unfold specialArity at hsa; rw [hs] at hsa; cases hsa

/-- A term whose head is no constant is no saturated table application. -/
theorem not_kernelFull_of_head {e : Lean.Expr} (h : ∀ c us, e.getAppFn ≠ .const c us) :
    ¬ KernelFull e := by
  rintro ⟨c, us, as, op, rfl, -, -⟩
  exact h c us (SrcDefeq.getAppFn_mkAppN_const c us as)

/-- A spine of a constant with an arity is no saturated table application. -/
theorem not_kernelFull_of_arity (hT : TableOK σ) {c : Name} {us : List Level} {as : List Lean.Expr}
    {ar : Nat} (har : specialArity σ c = some ar) :
    ¬ KernelFull (mkAppN (.const c us) as.toArray) := by
  rintro ⟨c', us', as', op, hx, hk, -⟩
  obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
  rw [hT.noArity _ _ hk] at har; cases har

/-- A constant is no saturated table application. -/
theorem not_kernelFull_const {c : Name} {us : List Level} : ¬ KernelFull (.const c us) := by
  rintro ⟨c', us', as', op, hx, hk, hlen⟩
  obtain ⟨rfl, -, -⟩ := SrcDefeq.spine_const hx.symm
  have := (kernelOp_ar hk).1
  simp at hlen; omega

/-- A value that blocks no congruence is headed by no constant with an arity. -/
theorem valueMA_noArity (hT : TableOK σ) {e : Lean.Expr} (hv : ValueMA σ e)
    (hnb : ¬ BlocksCong σ e) {c : Name} {us : List Level} {ar : Nat}
    (hfn : e.getAppFn = .const c us) : specialArity σ c ≠ some ar := by
  intro har
  cases hv with
  | lam | sort | forallE | lit => simp [Lean.Expr.getAppFn] at hfn
  | spine hsp =>
    obtain ⟨c', us', hc', hat⟩ := RelInst.atomSpine_head hsp
    rw [hfn] at hc'; cases hc'
    rw [(SimIota.isAtom_spec hat).2] at har; cases har
  | propProj hp =>
    obtain ⟨S, i, e₀, he⟩ := RelInst.propProj_head hp
    rw [he] at hfn; cases hfn
  | decPf hp =>
    obtain ⟨S, i, e₀, he⟩ := hp.head
    rw [he] at hfn; cases hfn
  | ctor hc _ _ => exact hnb (SrcDefeq.blocksCong_ctor (SrcDefeq.getAppFn_mkAppN_const _ _ _) hc)
  | quotMk hc hk =>
    exact hnb (SrcDefeq.blocksCong_quot (SrcDefeq.getAppFn_mkAppN_const _ _ _) hc hk)
  | table hk _ =>
    rw [SrcDefeq.getAppFn_mkAppN_const] at hfn; cases hfn
    rw [hT.noArity _ _ hk] at har; cases har

/-- A value that blocks no congruence has no δ at its head. -/
theorem valueMA_noDelta {e : Lean.Expr} (hv : ValueMA σ e) (hnb : ¬ BlocksCong σ e)
    {c : Name} {us : List Level} {ci : ConstantInfo} (hfn : e.getAppFn = .const c us)
    (_hfd : findDecl σ.decls c = some ci) (_hdef : ci.isDefinition = true)
    (hat : σ.isAtom c = false) (hk : kernelOp? c = none) : False := by
  cases hv with
  | lam | sort | forallE | lit => simp [Lean.Expr.getAppFn] at hfn
  | spine hsp =>
    obtain ⟨c', us', hc', hat'⟩ := RelInst.atomSpine_head hsp
    rw [hfn] at hc'; cases hc'
    rw [hat'] at hat; cases hat
  | propProj hp =>
    obtain ⟨S, i, e₀, he⟩ := RelInst.propProj_head hp
    rw [he] at hfn; cases hfn
  | decPf hp =>
    obtain ⟨S, i, e₀, he⟩ := hp.head
    rw [he] at hfn; cases hfn
  | ctor hc _ _ => exact hnb (SrcDefeq.blocksCong_ctor (SrcDefeq.getAppFn_mkAppN_const _ _ _) hc)
  | quotMk hc hk' =>
    exact hnb (SrcDefeq.blocksCong_quot (SrcDefeq.getAppFn_mkAppN_const _ _ _) hc hk')
  | table hk' _ =>
    rw [SrcDefeq.getAppFn_mkAppN_const] at hfn; cases hfn
    rw [hk] at hk'; cases hk'

/-- A `Prop` projection of a fixed neutral proof evaluates to itself only
under `SrcEvalMA`. -/
theorem fixedMA_projProp {S : Name} {i : Nat} {m : Lean.Expr} (hm : FixedMA σ C m)
    (hv : AtomSpine σ m ∨ PropProj σ m) : FixedMA σ C (.proj S i m) := by
  intro w h
  generalize hx : Lean.Expr.proj S i m = x at h
  cases h with
  | proj hm' hcv =>
    cases hx
    have := hm _ hm'
    subst this
    obtain ⟨C, us, cv, ps, hC, -, -, -, -, rfl⟩ := hcv
    exfalso
    rcases hv with hv | hv
    · obtain ⟨c', us', hfn, hat⟩ := RelInst.atomSpine_head hv
      rw [SrcDefeq.getAppFn_mkAppN_const] at hfn
      cases hfn
      rw [SimIota.special_not_atom (by unfold specialArity; rw [hC])] at hat
      cases hat
    · obtain ⟨S', i', e₀, hfn⟩ := RelInst.propProj_head hv
      rw [SrcDefeq.getAppFn_mkAppN_const] at hfn
      cases hfn
  | projProp _ hm' =>
    cases hx
    rw [hm _ hm']
  | eta | ctor | casesIota | casesLitZero | casesLitSucc | casesProof | quotMk | quotLift | recIota
  | recIotaMut | recIotaNested | recProof | deltaRec | kernelOp =>
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | atom ha' => subst hx; simp [SrcAtom] at ha'
  | beta | zeta | delta | constAtom | lit | appCong | mdata | kernelConst | natZero | natSucc
  | kernelOpApp => cases hx

/-- A saturated binary table application on literals evaluates only to the result of its operation. -/
theorem evalMA_table2 (hT : TableOK σ) {c : Name} {op : NatOp} {x y : Nat} {w : Lean.Expr}
    (hk : kernelOp? c = some op) (har : op.ar = 2)
    (h : SrcEvalMA σ C (decApp c (.lit (.natVal x)) (.lit (.natVal y))) w) :
    resExprA σ c List.nil ([x, y]) (op.f ([x, y])) = some w := by
  have hna := hT.noArity _ _ hk
  obtain ⟨hz, hsu⟩ := kernelOp_ne hk
  have hf : FixedMA σ C (mkAppN (.const c List.nil)
      (([x] : List Nat).map fun y => Lean.Expr.lit (.natVal y)).toArray) :=
    fixedMA_tableSpine hk hna hz hsu ([x]) (by simp [har])
  have e1 : mkAppN (.const c List.nil)
      (([x] : List Nat).map fun y => Lean.Expr.lit (.natVal y)).toArray =
      .app (.const c List.nil) (.lit (.natVal x)) := rfl
  have e2 : decApp c (.lit (.natVal x)) (.lit (.natVal y)) =
      .app (.app (.const c List.nil) (.lit (.natVal x))) (.lit (.natVal y)) := rfl
  rw [e1] at hf
  have hsp : ∀ {c' us'} {as : List Lean.Expr} {ar : Nat},
      decApp c (.lit (.natVal x)) (.lit (.natVal y)) = mkAppN (.const c' us') as.toArray →
      specialArity σ c' = some ar → False := by
    intro c' us' as ar hx har'
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    rw [hna] at har'; cases har'
  generalize hx : decApp c (.lit (.natVal x)) (.lit (.natVal y)) = e at h
  cases h with
  | beta _ hf' =>
    rw [e2] at hx; cases hx
    cases hf _ hf'
  | appCong _ hnk hf' _ ha' =>
    rw [e2] at hx; cases hx
    rw [hf _ hf', fixedMA_lit _ ha'] at hnk
    exact (hnk ⟨c, List.nil, [.lit (.natVal x), .lit (.natVal y)], op, rfl, hk, by simp [har]⟩).elim
  | eta he =>
    obtain ⟨ar, har', -⟩ := SimCases.etaSpine?_lt he
    exact (hsp hx har').elim
  | ctor hc => exact (hsp hx (by unfold specialArity; rw [hc])).elim
  | casesIota hcs | casesLitZero hcs | casesLitSucc hcs | casesProof hcs =>
    exact (hsp hx (SimCases.specialArity_casesOn hcs)).elim
  | quotMk hc hk' => exact (hsp (ar := 3) hx (by simp [specialArity, hc, hk', quotEvalArity])).elim
  | quotLift hc hk' => exact (hsp (ar := 6) hx (by simp [specialArity, hc, hk', quotEvalArity])).elim
  | recIota hcr => exact (hsp hx (by unfold specialArity; rw [hcr])).elim
  | recIotaMut hcr => exact (hsp hx (by unfold specialArity; rw [hcr])).elim
  | recIotaNested hcr => exact (hsp hx (by unfold specialArity; rw [hcr])).elim
  | recProof hcr => exact (hsp hx (by unfold specialArity; rw [hcr])).elim
  | deltaRec hk' =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    rw [hk] at hk'; cases hk'
  | kernelOp hk' hlen hlx hargs hres =>
    rename_i as xs
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hk] at hk'; cases hk'
    match xs, hlx with
    | [x', y'], _ =>
      have h0 := fixedMA_lit _ (hargs 0 _ _ rfl rfl)
      have h1 := fixedMA_lit _ (hargs 1 _ _ rfl rfl)
      cases h0; cases h1
      exact hres
  | natSucc => rw [e2] at hx; cases hx
  | kernelOpApp _ hk' hlen hf' ha' hres =>
    rename_i ys _
    rw [e2] at hx; cases hx
    have h1 := hf _ hf'
    rw [← e1] at h1
    obtain ⟨rfl, rfl, h2⟩ := SimIota.mkAppN_inj h1
    rw [hk] at hk'; cases hk'
    cases fixedMA_lit _ ha'
    match ys, h2 with
    | [x'], h2 => cases h2; exact hres
  | atom ha' => subst hx; simp [e2, SrcAtom] at ha'
  | zeta | delta | constAtom | proj | projProp | lit | mdata | kernelConst | natZero =>
    rw [e2] at hx; cases hx

/-- **The proof field of a comparison on literals evaluates to itself only**: the comparison
evaluates to its constructor value, whose second field is this projection. -/
theorem fixedMA_decPf (hT : TableOK σ) {c : Name} {op : NatOp} {o : DecOp} {x y : Nat} {b : Bool}
    (hk : kernelOp? c = some op) (har : op.ar = 2) (ho : decOp? c = some o)
    (hd : decDeclB σ o = true) (hr : op.f ([x, y]) = .dec b) :
    FixedMA σ C (decPf c (.lit (.natVal x)) (.lit (.natVal y))) := by
  obtain ⟨-, -, ⟨cv, hcv, -, -, hp, hf⟩, -, -⟩ := decDeclB_spec hd
  have hval : ∀ {m}, SrcEvalMA σ C (decApp c (.lit (.natVal x)) (.lit (.natVal y))) m →
      m = decV c x y b := by
    intro m hm
    have h := evalMA_table2 hT hk har hm
    rw [hr] at h
    simp only [resExprA, decVal, ho, hd, if_true, Option.some.injEq] at h
    exact h.symm
  intro w h
  generalize hx : decPf c (.lit (.natVal x)) (.lit (.natVal y)) = e at h
  cases h with
  | proj hm hcv' hfs =>
    cases hx
    obtain rfl := hval hm
    obtain ⟨C', us, cv', ps, hC, -, -, hps, -, he⟩ := hcv'
    unfold decV decE at he
    obtain ⟨rfl, -, hl⟩ := SimIota.mkAppN_inj he
    rw [hcv] at hC; cases hC
    rw [hp] at hps
    match ps, hps with
    | [p], _ =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl
      obtain ⟨-, rfl⟩ := hl
      cases hfs
      rfl
  | projProp _ hm hv =>
    cases hx
    obtain rfl := hval hm
    exfalso
    have hfn : (decV c x y b).getAppFn = .const ``Decidable.intro List.nil := rfl
    rcases hv with hv | hv
    · obtain ⟨c', us', hc', hat⟩ := RelInst.atomSpine_head hv
      rw [hfn] at hc'; cases hc'
      rw [SimIota.special_not_atom (by unfold specialArity; rw [hcv])] at hat
      cases hat
    · obtain ⟨S', i', e₀, hc'⟩ := RelInst.propProj_head hv
      rw [hfn] at hc'; cases hc'
  | eta | ctor | casesIota | casesLitZero | casesLitSucc | casesProof | quotMk | quotLift | recIota
  | recIotaMut | recIotaNested | recProof | deltaRec | kernelOp =>
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | atom ha' => subst hx; simp [decPf, SrcAtom] at ha'
  | beta | zeta | delta | constAtom | lit | appCong | mdata | kernelConst | natZero | natSucc
  | kernelOpApp => cases hx

/-- An atom spine applied to a literal is a result, when its head is no table constant. -/
theorem resMA_atomApp (hT : TableOK σ) {f : Lean.Expr} {c : Name} {us : List Level}
    (hfn : f.getAppFn = .const c us) (hko : kernelOp? c = none) (hat : σ.isAtom c = true)
    (hs : AtomSpine σ f) (hf : FixedMA σ C f) {a : Lean.Expr} (ha : FixedMA σ C a) :
    ResMA σ C (.app f a) := by
  have hsa := (SimIota.isAtom_spec hat).2
  have hfn' : (Lean.Expr.app f a).getAppFn = .const c us := hfn
  have hnk : ¬ KernelFull (.app f a) := by
    rintro ⟨c', us', as, op, hx, hk, -⟩
    rw [hx, SrcDefeq.getAppFn_mkAppN_const] at hfn'
    cases hfn'
    rw [hko] at hk; cases hk
  refine .mk (.spine (.app hs)) (fixedMA_app hf ha (not_blocksCong_of_noArity hfn hsa) hnk
    (fun c' us' ar h har => ?_) (fun us' h => ?_) (fun c' us' ci h _ _ hna _ => ?_)) hnk ?_
  · rw [hfn] at h; cases h; rw [hsa] at har; cases har
  · subst h; cases hfn; exact (atom_ne_zero_succ hT hat).2 rfl
  · rw [hfn] at h; cases h; rw [hat] at hna; cases hna
  · intro c' us' cv as hc hx
    rw [hx, SrcDefeq.getAppFn_mkAppN_const] at hfn'
    cases hfn'
    unfold specialArity at hsa; rw [hc] at hsa; cases hsa

/-- The proposition of a comparison on literals is a result. -/
theorem resMA_decProp (hT : TableOK σ) {c : Name} {o : DecOp} (ho : decOp? c = some o)
    (hd : decDeclB σ o = true) (x x' y : Nat) :
    ResMA σ C (decProp c (.lit (.natVal x)) (.lit (.natVal x')) (.lit (.natVal y))) := by
  obtain ⟨-, -, -, hN, hat⟩ := decDeclB_spec hd
  obtain ⟨hm, rfl⟩ := decOp?_spec ho
  have fx : ∀ {e}, ResMA σ C e → FixedMA σ C e := fun h => by obtain ⟨-, h, -, -⟩ := h; exact h
  have hfN : FixedMA σ C (.const ``Nat List.nil) := fixedMA_const hN (by decide)
  simp only [decOps, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · have h0 : FixedMA σ C (.const ``Eq ([.succ .zero])) := fixedMA_const hat (by decide)
    have h1 := resMA_atomApp hT rfl (by decide) hat (.const hat) h0 hfN
    have h2 := resMA_atomApp hT rfl (by decide) hat (.app (.const hat)) (fx h1)
      (fixedMA_lit (k := x))
    exact resMA_atomApp hT rfl (by decide) hat (.app (.app (.const hat))) (fx h2)
      (fixedMA_lit (k := y))
  · have h0 : FixedMA σ C (.const ``Nat.le List.nil) := fixedMA_const hat (by decide)
    have h1 := resMA_atomApp hT rfl (by decide) hat (.const hat) h0 (fixedMA_lit (k := x'))
    exact resMA_atomApp hT rfl (by decide) hat (.app (.const hat)) (fx h1)
      (fixedMA_lit (k := y))
  · have h0 : FixedMA σ C (.const ``Nat.le List.nil) := fixedMA_const hat (by decide)
    have h1 := resMA_atomApp hT rfl (by decide) hat (.const hat) h0 (fixedMA_lit (k := x))
    exact resMA_atomApp hT rfl (by decide) hat (.app (.const hat)) (fx h1)
      (fixedMA_lit (k := y))

/-- The result of a kernel operation is a result (literals and `Bool` constructors). -/
theorem resMA_resExpr (hT : TableOK σ) {r : NatRes} {v : Lean.Expr} (h : resExpr r = some v) :
    ResMA σ C v := by
  have nonspine : ∀ {x : Lean.Expr}, (∀ c us, x.getAppFn ≠ .const c us) →
      ∀ c us cv (as : List Lean.Expr), findDecl σ.decls c = some (.ctorInfo cv) →
        x = mkAppN (.const c us) as.toArray → ∀ a ∈ as, ResMA σ C a :=
    fun hfn _ _ _ _ _ hx => absurd hx (CasesWhred.ne_mkAppN_const hfn)
  cases r with
  | dec _ => cases h
  | nat n =>
    cases h
    exact .mk .lit fixedMA_lit (not_kernelFull_of_head fun _ _ h => by cases h)
      (nonspine fun _ _ h => by cases h)
  | bool b =>
    cases h
    obtain ⟨-, ⟨cf, hf, -, hfB, hfp, hff⟩, ⟨ct, ht, -, htB, htp, htf⟩⟩ := hT.bool
    have key : ∀ (c : Name) (cv : ConstructorVal), findDecl σ.decls c = some (.ctorInfo cv) →
        cv.induct = ``Bool → cv.numParams = 0 → cv.numFields = 0 →
        ResMA σ C (mkAppN (.const c List.nil) (List.nil : List Lean.Expr).toArray) := by
      intro c cv hc hB hp hf0
      have hnN : cv.induct ≠ ``Nat := by rw [hB]; decide
      have har : specialArity σ c = some 0 := by simp [specialArity, hc, hp, hf0]
      obtain ⟨hz, hs⟩ := ctor_ne_zero_succ hT hc hnN
      have hv : ValueMA σ (mkAppN (.const c List.nil) (List.nil : List Lean.Expr).toArray) :=
        .ctor hc hnN (by simp [hp, hf0])
      have hfx : FixedMA σ C (mkAppN (.const c List.nil) (List.nil : List Lean.Expr).toArray) :=
        fixedMA_ctor hc (by simp [hp, hf0]) (kernelOp_none_of_arity hT har) hz hs (by simp)
      refine .mk hv hfx (not_kernelFull_of_arity hT har) ?_
      intro c' us' cv' as _ hx
      obtain ⟨-, -, rfl⟩ := SimIota.mkAppN_inj hx
      simp
    cases b
    · exact key _ _ hf hfB hfp hff
    · exact key _ _ ht htB htp htf

/-- **The result of a table operation is a result**, with the constructor value of a comparison. -/
theorem resMA_resExprA (hT : TableOK σ) {c : Name} {us : List Level} {op : NatOp} {xs : List Nat}
    {v : Lean.Expr} (hk : kernelOp? c = some op) (hlen : xs.length = op.ar)
    (h : resExprA σ c us xs (op.f xs) = some v) : ResMA σ C v := by
  rcases resExprA_cases h with h | ⟨b, o, x, y, hr, ho, rfl, rfl, hd, rfl⟩
  · exact resMA_resExpr hT h
  obtain ⟨-, -, ⟨cv, hcv, hi, -, hp, hf⟩, -, -⟩ := decDeclB_spec hd
  have hnN : cv.induct ≠ ``Nat := by rw [hi]; decide
  have har : specialArity σ ``Decidable.intro = some (cv.numParams + cv.numFields) := by
    unfold specialArity; rw [hcv]
  have hargs : ∀ a ∈ ([decProp c (.lit (.natVal x)) (.lit (.natVal (x + 1))) (.lit (.natVal y)),
      boolE b, decPf c (.lit (.natVal x)) (.lit (.natVal y))] : List Lean.Expr), ResMA σ C a := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact resMA_decProp hT ho hd x (x + 1) y
    · exact resMA_resExpr hT (r := .bool b) rfl
    · exact .mk (.decPf (.base c x y)) (fixedMA_decPf hT hk hlen.symm ho hd hr)
        (not_kernelFull_of_head fun _ _ h => by cases h)
        (fun _ _ _ _ _ hx => absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h))
  obtain ⟨hz, hs⟩ := ctor_ne_zero_succ hT hcv hnN
  unfold decV decE
  refine .mk (.ctor hcv hnN (by simp [hp, hf])) (fixedMA_ctor hcv (by simp [hp, hf])
    (kernelOp_none_of_arity hT har) hz hs fun a ha => ?_) (not_kernelFull_of_arity hT har) ?_
  · obtain ⟨-, hfx, -, -⟩ := hargs a ha; exact hfx
  · intro c' us' cv' as' _ hx
    obtain ⟨-, -, rfl⟩ := SimIota.mkAppN_inj hx
    exact hargs

/-- **Every value of `SrcEvalMA` is a result** (`ResMA`). -/
theorem resMA_of_eval (hT : TableOK σ) {e v : Lean.Expr} (hev : SrcEvalMA σ C e v) :
    ResMA σ C v := by
  have nonspine : ∀ {x : Lean.Expr}, (∀ c us, x.getAppFn ≠ .const c us) →
      ∀ c us cv (as : List Lean.Expr), findDecl σ.decls c = some (.ctorInfo cv) →
        x = mkAppN (.const c us) as.toArray → ∀ a ∈ as, ResMA σ C a :=
    fun hfn _ _ _ _ _ hx => absurd hx (CasesWhred.ne_mkAppN_const hfn)
  induction hev with
  | beta _ _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | delta _ _ _ ih => exact ih
  | deltaRec => rename_i ih; exact ih
  | @constAtom c us h =>
    refine .mk (.spine (.const h)) (fixedMA_const h (atom_ne_zero_succ hT h).1)
      not_kernelFull_const ?_
    intro c' us' cv as _ hx
    obtain ⟨rfl, -, -⟩ := SrcDefeq.spine_const hx.symm
    simp
  | @kernelConst c op us hk =>
    have hv : ValueMA σ (mkAppN (.const c us) (List.nil : List Lean.Expr).toArray) :=
      .table hk (by have := (kernelOp_ar hk).1; simp; omega)
    refine .mk hv (fixedMA_kernelConst hk (hT.noArity _ _ hk) (kernelOp_ne hk).1)
      not_kernelFull_const ?_
    intro c' us' cv as hc hx
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    have := hT.noArity _ _ hk
    unfold specialArity at this; rw [hc] at this; cases this
  | eta h =>
    obtain ⟨x, A, b, bi, rfl⟩ := SimInd.etaSpine?_lam h
    exact .mk .lam (fixedMA_atom trivial) (not_kernelFull_of_head fun _ _ h => by cases h)
      (nonspine fun _ _ h => by cases h)
  | @ctor c cv us as vs hc hnN hl hlv hev ih =>
    have hres : ∀ a ∈ vs, ResMA σ C a := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact ih i as[i] _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hi)
    have har : specialArity σ c = some (cv.numParams + cv.numFields) := by
      unfold specialArity; rw [hc]
    obtain ⟨hz, hs⟩ := ctor_ne_zero_succ hT hc hnN
    refine .mk (.ctor hc hnN (hlv ▸ hl))
      (fixedMA_ctor hc (hlv ▸ hl) (kernelOp_none_of_arity hT har) hz hs fun a ha => ?_)
      (not_kernelFull_of_arity hT har) ?_
    · obtain ⟨-, hf, -⟩ := hres a ha; exact hf
    · intro c' us' cv' as' _ hx
      obtain ⟨-, -, rfl⟩ := SimIota.mkAppN_inj hx
      exact hres
  | casesIota _ _ _ _ _ _ _ _ ih => exact ih
  | casesLitZero _ _ _ _ _ _ _ _ ih => exact ih
  | casesLitSucc _ _ _ _ _ _ _ _ ih => exact ih
  | casesProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | @quotMk c qv us a a' α r hc hk _ ih =>
    obtain ⟨-, hf, -, -⟩ := ih
    have har : specialArity σ c = some 3 := by simp [specialArity, hc, hk, quotEvalArity]
    refine .mk (.quotMk hc hk) (fixedMA_quotMk hc hk (kernelOp_none_of_arity hT har) hf)
      (not_kernelFull_of_arity hT har) ?_
    intro c' us' cv as hc' hx
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hc'; cases hc'
  | quotLift _ _ _ _ _ _ _ _ _ ih => exact ih
  | recIota => rename_i ih; exact ih
  | recIotaMut => rename_i ih; exact ih
  | recIotaNested => rename_i ih; exact ih
  | recProof => rename_i ih; exact ih
  | proj _ hcv hfs ihm =>
    obtain ⟨C, us, cv, ps, hC, -, -, -, -, rfl⟩ := hcv
    obtain ⟨-, -, -, hargs⟩ := ihm
    exact hargs _ _ _ _ hC rfl _ (List.mem_append_right _ (List.mem_of_getElem? hfs))
  | projProp hS _ hm ihm =>
    obtain ⟨-, hfm, -, -⟩ := ihm
    refine .mk ?_ (fixedMA_projProp hfm hm) (not_kernelFull_of_head fun _ _ h => by cases h)
      (nonspine fun _ _ h => by cases h)
    rcases hm with hm | hm
    · exact .propProj (.proj hS hm)
    · exact .propProj (.projProj hS hm)
  | lit =>
    exact .mk .lit fixedMA_lit (not_kernelFull_of_head fun _ _ h => by cases h)
      (nonspine fun _ _ h => by cases h)
  | @appCong f a f' a' hns hnk hf hb ha ihf iha =>
    obtain ⟨hvf, hff, hkf, -⟩ := ihf
    obtain ⟨-, hfa, -, -⟩ := iha
    have hns' : ∀ us, f' ≠ .const ``Nat.succ us := by
      rintro us rfl
      obtain ⟨cs, hs, -⟩ := hT.succ
      exact hb (SrcDefeq.blocksCong_ctor rfl hs)
    have hfx : FixedMA σ C (.app f' a') :=
      fixedMA_app hff hfa hb hnk (fun _ _ _ h => valueMA_noArity hT hvf hb h) hns'
        (fun _ _ _ h hfd hdef hat hk => valueMA_noDelta hvf hb h hfd hdef hat hk)
    refine .mk ?_ hfx hnk ?_
    · cases hvf with
      | lam | sort | forallE | lit => exact absurd trivial hb
      | spine hsp => exact .spine (.app hsp)
      | propProj hp => exact .propProj (.app hp)
      | decPf hp => exact .decPf (.app _ hp)
      | ctor hc => exact absurd (SrcDefeq.blocksCong_ctor (SrcDefeq.getAppFn_mkAppN_const _ _ _) hc) hb
      | quotMk hc hk =>
        exact absurd (SrcDefeq.blocksCong_quot (SrcDefeq.getAppFn_mkAppN_const _ _ _) hc hk) hb
      | @table c us op bs hk hlt =>
        rw [← SrcDefeq.mkAppN_snoc]
        refine .table hk ?_
        rcases Nat.lt_or_ge (bs.length + 1) op.ar with h | h
        · simpa using h
        · exfalso
          apply hnk
          refine ⟨c, us, bs ++ [a'], op, by rw [SrcDefeq.mkAppN_snoc], hk, by simp; omega⟩
    · intro c us cv as hc hx
      obtain ⟨bs, -, rfl⟩ := SrcDefeq.spine_app hx.symm
      exact absurd (SrcDefeq.blocksCong_ctor (SrcDefeq.getAppFn_mkAppN_const c us bs) hc) hb
  | mdata _ ih => exact ih
  | atom h =>
    rename_i e
    have hfn : ∀ c us, e.getAppFn ≠ .const c us := by
      intro c us h'; cases e <;> simp [SrcAtom, Lean.Expr.getAppFn] at h h'
    have hv : ValueMA σ e := by
      cases e <;> simp [SrcAtom] at h
      all_goals first | exact .forallE | exact .lam | exact .sort
    exact .mk hv (fixedMA_atom h) (not_kernelFull_of_head hfn) (nonspine hfn)
  | kernelOp hk hlen hlx _ hres => exact resMA_resExprA hT hk (hlx.symm.trans hlen) hres
  | natZero =>
    exact .mk .lit fixedMA_lit (not_kernelFull_of_head fun _ _ h => by cases h)
      (nonspine fun _ _ h => by cases h)
  | natSucc =>
    exact .mk .lit fixedMA_lit (not_kernelFull_of_head fun _ _ h => by cases h)
      (nonspine fun _ _ h => by cases h)
  | kernelOpApp _ hk hlen _ _ hres => exact resMA_resExprA hT hk (by simpa using hlen) hres

/-- The fields of a constructor value that is a value of `SrcEvalMA` are values that evaluate to
themselves only. -/
theorem fieldsMA_of_eval (hT : TableOK σ) {m mv : Lean.Expr} {T : Name} {i : Nat}
    {fs : List Lean.Expr} (hm : SrcEvalMA σ C m mv) (hcv : CtorValue σ T mv i fs) :
    ∀ f ∈ fs, ValueMA σ f ∧ FixedMA σ C f := by
  obtain ⟨C', us, cv, ps, hC, -, -, -, -, rfl⟩ := hcv
  obtain ⟨-, -, -, hargs⟩ := resMA_of_eval hT hm
  intro f hf
  obtain ⟨hv, hfx, -, -⟩ := hargs _ _ _ _ hC rfl f (List.mem_append_right _ hf)
  exact ⟨hv, hfx⟩

end EraseProof.Machine
