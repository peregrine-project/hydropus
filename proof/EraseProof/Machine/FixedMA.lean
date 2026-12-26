import EraseProof.Machine.AppCongSat
import EraseProof.Simulation.Iota

/-!
# Fixed values of the machine evaluation `SrcEvalMA`

`FixedMA σ C a`: `a` evaluates under `SrcEvalMA` to itself only. Literals and atoms are
fixed (`fixedMA_lit`, `fixedMA_atom`, `fixedMA_const`), the value of the rule `appCong` is
fixed when its head and argument are (`fixedMA_app`), and so are a constant of the kernel table and
its partial spines of literals, the values of `kernelConst` and of `appCong` below the operation's
arity (`fixedMA_kernelConst`, `fixedMA_tableSpine`), and a saturated constructor spine of fixed
arguments outside the kernel table (`evalMA_spine_inv`, `fixedMA_ctor`), and a `Quot.mk` spine of a
fixed element (`fixedMA_quotMk`). The statement on `appCong` fails under `SrcEvalM`, whose `appCong` tests
`KernelFull` on the unevaluated application: an application `.app f 2` whose head `f` is no table
spine but evaluates to `Nat.add 1` has the value `Nat.add 1 2`, which evaluates further by
`kernelOp`. Under `SrcEvalMA` the cases `kernelOp` and `kernelOpApp` of the value's
evaluation contradict the premise `¬ KernelFull` of `appCong`.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open EraseProof.SrcDefeq

namespace EraseProof.Machine

variable {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop}

/-- `a` evaluates under the corrected machine rules to itself only. -/
def FixedMA (σ : EvalEnv) (C : Lean.Expr → Lean.Expr → Prop) (a : Lean.Expr) : Prop :=
  ∀ w, SrcEvalMA σ C a w → w = a

/-- Nat literals evaluate to themselves only. -/
theorem fixedMA_lit {k : Nat} : FixedMA σ C (.lit (.natVal k)) := by
  intro w h
  generalize hx : Lean.Expr.lit (.natVal k) = x at h
  cases h with
  | lit => cases hx; rfl
  | eta | ctor | casesIota | casesLitZero | casesLitSucc | casesProof | quotMk | quotLift | recIota
  | recIotaMut | recIotaNested | recProof | deltaRec | kernelOp =>
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | atom ha => subst hx; simp [SrcAtom] at ha
  | beta | zeta | delta | constAtom | proj | projProp | appCong | mdata | kernelConst | natZero
  | natSucc | kernelOpApp => cases hx

/-- λ, sort and Π evaluate to themselves only. -/
theorem fixedMA_atom {e : Lean.Expr} (ha : SrcAtom e) : FixedMA σ C e := by
  intro w h
  have hfn : ∀ c us, e.getAppFn ≠ .const c us := by
    intro c us h'; cases e <;> simp [SrcAtom, Lean.Expr.getAppFn] at ha h'
  generalize hx : e = x at h
  cases h with
  | atom => rfl
  | eta | ctor | casesIota | casesLitZero | casesLitSucc | casesProof | quotMk | quotLift | recIota
  | recIotaMut | recIotaNested | recProof | deltaRec | kernelOp =>
    exact absurd hx (CasesWhred.ne_mkAppN_const hfn)
  | beta | zeta | delta | constAtom | proj | projProp | lit | appCong | mdata | kernelConst
  | natZero | natSucc | kernelOpApp =>
    subst hx; simp [SrcAtom] at ha

/-- **The value of the corrected `appCong` is fixed**: an application that is no saturated table
application, whose head is a fixed term that blocks no congruence, is headed by no constant with
an arity, is not `Nat.succ` and has no δ at its head, of a fixed argument, evaluates to itself
only. -/
theorem fixedMA_app {f a : Lean.Expr} (hf : FixedMA σ C f) (ha : FixedMA σ C a)
    (hnb : ¬ BlocksCong σ f) (hnk : ¬ KernelFull (.app f a))
    (hna : ∀ c us ar, f.getAppFn = .const c us → specialArity σ c ≠ some ar)
    (hns : ∀ us, f ≠ .const ``Nat.succ us)
    (hnδ : ∀ c us ci, f.getAppFn = .const c us → findDecl σ.decls c = some ci →
      ci.isDefinition = true → σ.isAtom c = false → kernelOp? c = none → False) :
    FixedMA σ C (.app f a) := by
  intro w h
  have hsp : ∀ {c us} {as : List Lean.Expr} {ar : Nat},
      Lean.Expr.app f a = mkAppN (.const c us) as.toArray → specialArity σ c = some ar → False := by
    intro c us as ar hx har
    obtain ⟨bs, -, rfl⟩ := SrcDefeq.spine_app hx.symm
    exact hna _ _ _ (SrcDefeq.getAppFn_mkAppN_const c us bs) har
  generalize hx : Lean.Expr.app f a = x at h
  cases h with
  | beta _ hf' =>
    cases hx
    have := hf _ hf'
    subst this
    exact absurd trivial hnb
  | appCong _ _ hf' _ ha' =>
    cases hx
    rw [hf _ hf', ha _ ha']
  | eta he =>
    obtain ⟨ar, har, -⟩ := SimCases.etaSpine?_lt he
    exact (hsp hx har).elim
  | ctor hc => exact (hsp hx (by unfold specialArity; rw [hc])).elim
  | casesIota hcs | casesLitZero hcs | casesLitSucc hcs | casesProof hcs =>
    exact (hsp hx (SimCases.specialArity_casesOn hcs)).elim
  | quotMk hc hk => exact (hsp (ar := 3) hx (by simp [specialArity, hc, hk, quotEvalArity])).elim
  | quotLift hc hk => exact (hsp (ar := 6) hx (by simp [specialArity, hc, hk, quotEvalArity])).elim
  | recIota hcr => exact (hsp hx (by unfold specialArity; rw [hcr])).elim
  | recIotaMut hcr => exact (hsp hx (by unfold specialArity; rw [hcr])).elim
  | recIotaNested hcr => exact (hsp hx (by unfold specialArity; rw [hcr])).elim
  | recProof hcr => exact (hsp hx (by unfold specialArity; rw [hcr])).elim
  | deltaRec hk hfd hdef _ hat =>
    obtain ⟨bs, -, hf'⟩ := SrcDefeq.spine_app hx.symm
    exact (hnδ _ _ _ (by rw [hf']; exact SrcDefeq.getAppFn_mkAppN_const _ _ bs) hfd hdef hat hk).elim
  | kernelOp hk hlen => exact (hnk ⟨_, _, _, _, hx, hk, hlen⟩).elim
  | natSucc =>
    cases hx
    exact (hns _ rfl).elim
  | kernelOpApp _ hk hlen hf' ha' =>
    cases hx
    have e1 := hf _ hf'
    rw [← e1] at hnk
    exact (hnk (kernelFull_app_of_table (SrcDefeq.getAppFn_mkAppN_const _ _ _) hk
      (by rw [SrcDefeq.getAppNumArgs_mkAppN_const]; simpa using hlen))).elim
  | atom ha' => subst hx; simp [SrcAtom] at ha'
  | zeta | delta | constAtom | proj | projProp | lit | mdata | kernelConst | natZero => cases hx

/-- A term headed by a constant without an arity blocks no congruence. -/
theorem not_blocksCong_of_noArity {x : Lean.Expr} {c : Name} {us : List Level}
    (hx : x.getAppFn = .const c us) (hsa : specialArity σ c = none) : ¬ BlocksCong σ x := by
  have key : ¬ ((∃ c us cv, x.getAppFn = .const c us ∧ findDecl σ.decls c = some (.ctorInfo cv)) ∨
      (∃ c us iv, x.getAppFn = .const c us ∧ σ.casesOn? c = some iv) ∨
      (∃ c us qv, x.getAppFn = .const c us ∧ findDecl σ.decls c = some (.quotInfo qv) ∧
        qv.kind = .ctor)) := by
    rintro (⟨c', us', cv, hc, hcv⟩ | ⟨c', us', iv, hc, hiv⟩ | ⟨c', us', qv, hc, hqv, hk⟩) <;>
      rw [hx] at hc <;> cases hc
    · unfold specialArity at hsa; rw [hcv] at hsa; cases hsa
    · rw [SimCases.specialArity_casesOn hiv] at hsa; cases hsa
    · simp [specialArity, hqv, hk, quotEvalArity] at hsa
  cases x with
  | const => exact key
  | app => exact key
  | _ => simp [Lean.Expr.getAppFn] at hx

/-- An atom constant evaluates to itself only. -/
theorem fixedMA_const {c : Name} {us : List Level} (ha : σ.isAtom c = true)
    (hz : c ≠ ``Nat.zero) :
    FixedMA σ C (.const c us) := by
  intro w h
  obtain ⟨hu, hsa⟩ := SimIota.isAtom_spec ha
  generalize hx : Lean.Expr.const c us = x at h
  cases h with
  | constAtom => cases hx; rfl
  | kernelConst => cases hx; rfl
  | delta _ hu' => cases hx; rw [hu] at hu'; cases hu'
  | natZero => cases hx; exact absurd rfl hz
  | eta he =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    obtain ⟨ar, har, -⟩ := SimCases.etaSpine?_lt he
    rw [hsa] at har; cases har
  | ctor hc =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    unfold specialArity at hsa; rw [hc] at hsa; cases hsa
  | casesIota hcs | casesLitZero hcs | casesLitSucc hcs | casesProof hcs =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    rw [SimCases.specialArity_casesOn hcs] at hsa; cases hsa
  | quotMk | quotLift | recIota | recIotaMut | recIotaNested | recProof =>
    exact absurd (SrcDefeq.spine_const hx.symm).1 (by simp)
  | deltaRec _ _ _ _ _ _ _ hpos hlen =>
    obtain ⟨rfl, -, -⟩ := SrcDefeq.spine_const hx.symm
    simp only [List.length_nil] at hlen
    omega
  | kernelOp hk hlen =>
    obtain ⟨rfl, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    have := (kernelOp_ar hk).1
    simp at hlen; omega
  | atom ha' => subst hx; simp [SrcAtom] at ha'
  | beta | zeta | proj | projProp | lit | appCong | mdata | natSucc | kernelOpApp => cases hx

/-- A constant of the kernel table without an arity evaluates to itself only. -/
theorem fixedMA_kernelConst {c : Name} {us : List Level} {op : NatOp} (hk : kernelOp? c = some op)
    (hsa : specialArity σ c = none) (hz : c ≠ ``Nat.zero) : FixedMA σ C (.const c us) := by
  intro w h
  generalize hx : Lean.Expr.const c us = x at h
  cases h with
  | constAtom => cases hx; rfl
  | kernelConst => cases hx; rfl
  | delta hk' => cases hx; rw [hk] at hk'; cases hk'
  | natZero => cases hx; exact absurd rfl hz
  | eta he =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    obtain ⟨ar, har, -⟩ := SimCases.etaSpine?_lt he
    rw [hsa] at har; cases har
  | ctor hc =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    unfold specialArity at hsa; rw [hc] at hsa; cases hsa
  | casesIota hcs | casesLitZero hcs | casesLitSucc hcs | casesProof hcs =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    rw [SimCases.specialArity_casesOn hcs] at hsa; cases hsa
  | quotMk | quotLift | recIota | recIotaMut | recIotaNested | recProof =>
    exact absurd (SrcDefeq.spine_const hx.symm).1 (by simp)
  | deltaRec hk' =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    rw [hk] at hk'; cases hk'
  | kernelOp hk' hlen =>
    obtain ⟨rfl, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    rw [hk] at hk'; cases hk'
    have := (kernelOp_ar hk).1
    simp at hlen; omega
  | atom ha' => subst hx; simp [SrcAtom] at ha'
  | beta | zeta | proj | projProp | lit | appCong | mdata | natSucc | kernelOpApp => cases hx

/-- **A partial table spine of literals is fixed**: a constant of the kernel table without an
arity, other than `Nat.zero` and `Nat.succ`, applied to fewer literals than its operation's arity
evaluates to itself only (by `fixedMA_app`, one literal at a time). -/
theorem fixedMA_tableSpine {c : Name} {us : List Level} {op : NatOp} (hk : kernelOp? c = some op)
    (hsa : specialArity σ c = none) (hz : c ≠ ``Nat.zero) (hsu : c ≠ ``Nat.succ) :
    ∀ ys : List Nat, ys.length < op.ar →
      FixedMA σ C (mkAppN (.const c us) (ys.map fun y => Lean.Expr.lit (.natVal y)).toArray) := by
  intro ys
  induction ys using List.reverseRecOn with
  | nil => intro _; exact fixedMA_kernelConst hk hsa hz
  | append_singleton ys y ih =>
    intro hlt
    simp only [List.length_append, List.length_singleton] at hlt
    have hfn := SrcDefeq.getAppFn_mkAppN_const c us (ys.map fun y => Lean.Expr.lit (.natVal y))
    rw [List.map_append, List.map_singleton, SrcDefeq.mkAppN_snoc]
    refine fixedMA_app (ih (by omega)) fixedMA_lit (not_blocksCong_of_noArity hfn hsa) ?_ ?_ ?_ ?_
    · rintro ⟨c', us', as, op', hx, hk', hlen⟩
      rw [← SrcDefeq.mkAppN_snoc] at hx
      obtain ⟨rfl, -, rfl⟩ := SimIota.mkAppN_inj hx
      rw [hk] at hk'; cases hk'
      simp at hlen; omega
    · intro c' us' ar h; rw [hfn] at h; cases h; rw [hsa]; simp
    · intro us' h
      exact hsu (SrcDefeq.spine_const h).2.1
    · intro c' us' ci h _ _ _ hk'
      rw [hfn] at h; cases h; rw [hk] at hk'; cases hk'

/-- **A spine at most saturated, of a constant with an arity, outside the kernel table**, evaluates
by `eta`, `ctor`, a `casesOn` rule, a quotient rule or a recursor rule. -/
theorem evalMA_spine_inv {c : Name} {us : List Level} {as : List Lean.Expr} {w : Lean.Expr}
    {ar : Nat} (h : SrcEvalMA σ C (mkAppN (.const c us) as.toArray) w)
    (har : specialArity σ c = some ar) (hle : as.length ≤ ar) (hko : kernelOp? c = none)
    (hz : c ≠ ``Nat.zero) (hsu : c ≠ ``Nat.succ) :
    σ.etaSpine? c us as = some w ∨
    (∃ cv, ∃ vs : List Lean.Expr, findDecl σ.decls c = some (.ctorInfo cv) ∧
      as.length = cv.numParams + cv.numFields ∧ as.length = vs.length ∧
      (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEvalMA σ C a v) ∧
      w = mkAppN (.const c us) vs.toArray) ∨
    (∃ iv, σ.casesOn? c = some iv ∧ as.length = casesArity iv) ∨
    (∃ qv, findDecl σ.decls c = some (.quotInfo qv) ∧ quotEvalArity qv.kind = some as.length) ∨
    (∃ rv, findDecl σ.decls c = some (.recInfo rv) ∧
      as.length = rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) := by
  have hfn := SrcDefeq.getAppFn_mkAppN_const c us as
  generalize hx : mkAppN (.const c us) as.toArray = x at h hfn
  cases h with
  | beta hns => exact absurd (SimCases.shortSpine_of hx.symm har hle) hns
  | appCong hns => exact absurd (SimCases.shortSpine_of hx.symm har hle) hns
  | kernelOpApp hns => exact absurd (SimCases.shortSpine_of hx.symm har hle) hns
  | delta _ hu =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    rw [SimIota.unfold_not_special hu] at har; cases har
  | constAtom ha =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    rw [SimIota.special_not_atom har] at ha; cases ha
  | kernelConst hk =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    rw [hko] at hk; cases hk
  | natZero =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    exact absurd rfl hz
  | natSucc =>
    obtain ⟨bs, -, hf⟩ := SrcDefeq.spine_app hx
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hf.symm
    exact absurd rfl hsu
  | kernelOp hk =>
    obtain ⟨h1, -, -⟩ := SimIota.mkAppN_inj hx
    subst h1
    simp_all
  | eta he =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    exact .inl he
  | ctor hc _ hlen hl hev =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    exact .inr (.inl ⟨_, _, hc, hlen, hl, hev, rfl⟩)
  | casesIota hcs hlen | casesLitZero hcs _ hlen | casesLitSucc hcs _ hlen
  | casesProof hcs hlen =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    exact .inr (.inr (.inl ⟨_, hcs, hlen⟩))
  | quotMk hc hk | quotLift hc hk =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    exact .inr (.inr (.inr (.inl ⟨_, hc, by rw [hk]; rfl⟩)))
  | recIota hcr _ _ _ hni _ _ hps hms hmins =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr (.inr (.inr (.inr ⟨_, hcr, ?_⟩)))
    simp only [List.length_append, List.length_singleton, hps, hms, hmins, hni]
  | recIotaMut hcr _ _ _ hni _ _ _ _ _ _ _ hps hms hmins =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr (.inr (.inr (.inr ⟨_, hcr, ?_⟩)))
    simp only [List.length_append, List.length_singleton, hps, hms, hmins, hni]
  | recIotaNested hcr _ _ _ _ _ _ _ hni _ _ _ hps hms hmins =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr (.inr (.inr (.inr ⟨_, hcr, ?_⟩)))
    simp only [List.length_append, List.length_singleton, hps, hms, hmins, hni]
  | recProof hcr _ _ _ _ _ _ _ _ hps hms hmn his =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr (.inr (.inr (.inr ⟨_, hcr, ?_⟩)))
    simp only [List.length_append, List.length_singleton, hps, hms, hmn, his]
  | deltaRec _ hc hdef hco =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    rw [SimCases.specialArity_defn hc hdef hco] at har; cases har
  | zeta | proj | projProp | lit | mdata => cases hfn
  | atom ha =>
    cases w <;> simp [SrcAtom, Lean.Expr.getAppFn] at ha hfn

/-- A saturated constructor spine of fixed arguments, outside the kernel table and other than
`Nat.zero`, `Nat.succ`, evaluates to itself only. -/
theorem fixedMA_ctor {c : Name} {us : List Level} {cv : ConstructorVal} {vs : List Lean.Expr}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) (hlen : vs.length = cv.numParams + cv.numFields)
    (hko : kernelOp? c = none) (hz : c ≠ ``Nat.zero) (hsu : c ≠ ``Nat.succ)
    (hfix : ∀ a ∈ vs, FixedMA σ C a) : FixedMA σ C (mkAppN (.const c us) vs.toArray) := by
  intro w h
  have har : specialArity σ c = some (cv.numParams + cv.numFields) := by
    unfold specialArity; rw [hc]
  rcases evalMA_spine_inv h har hlen.le hko hz hsu with he | ⟨cv', ws, hc', -, hl, hev, rfl⟩ |
    ⟨iv, hiv, -⟩ | ⟨qv, hqv, -⟩ | ⟨rv, hrv, -⟩
  · obtain ⟨ar, har', hlt⟩ := SimCases.etaSpine?_lt he
    rw [har] at har'; cases har'; omega
  · congr 2
    refine List.ext_getElem? fun i => ?_
    cases hv : vs[i]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at hv ⊢; omega
    | some a =>
      obtain ⟨b, hb⟩ : ∃ b, ws[i]? = some b :=
        ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp hv).1; omega)⟩
      rw [hb, hfix a (List.mem_of_getElem? hv) b (hev i a b hv hb)]
  · obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hiv
    rw [hc] at hd; cases hd
  · rw [hc] at hqv; cases hqv
  · rw [hc] at hrv; cases hrv

/-- A `Quot.mk` spine of a fixed element, outside the kernel table, evaluates to itself only. -/
theorem fixedMA_quotMk {c : Name} {us : List Level} {qv : QuotVal} {α r a : Lean.Expr}
    (hc : findDecl σ.decls c = some (.quotInfo qv)) (hk : qv.kind = .ctor) (hko : kernelOp? c = none)
    (ha : FixedMA σ C a) :
    FixedMA σ C (mkAppN (.const c us) ([α, r, a] : List Lean.Expr).toArray) := by
  intro w h
  have har : specialArity σ c = some 3 := by simp [specialArity, hc, hk, quotEvalArity]
  generalize hx : mkAppN (.const c us) ([α, r, a] : List Lean.Expr).toArray = x at h
  cases h with
  | beta hns => exact absurd (SimCases.shortSpine_of hx.symm har (by simp)) hns
  | appCong hns => exact absurd (SimCases.shortSpine_of hx.symm har (by simp)) hns
  | kernelOpApp hns => exact absurd (SimCases.shortSpine_of hx.symm har (by simp)) hns
  | delta | constAtom | kernelConst | natZero => exact absurd (SrcDefeq.spine_const hx).1 (by simp)
  | natSucc =>
    obtain ⟨bs, hbs, hf⟩ := SrcDefeq.spine_app hx
    have h0 := (SrcDefeq.spine_const hf.symm).1
    subst h0
    simp at hbs
  | kernelOp hk' =>
    obtain ⟨h1, -, -⟩ := SimIota.mkAppN_inj hx
    subst h1
    simp_all
  | eta he =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    obtain ⟨ar, har', hlt⟩ := SimCases.etaSpine?_lt he
    rw [har] at har'; cases har'; simp at hlt
  | ctor hc' =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hc'; cases hc'
  | casesIota hcs | casesLitZero hcs | casesLitSucc hcs | casesProof hcs =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hcs
    rw [hc] at hd; cases hd
  | quotMk _ _ ha' =>
    obtain ⟨rfl, rfl, h3⟩ := SimIota.mkAppN_inj hx
    simp only [List.cons.injEq, and_true] at h3
    obtain ⟨rfl, rfl, rfl⟩ := h3
    rw [ha _ ha']
  | quotLift =>
    obtain ⟨-, -, h3⟩ := SimIota.mkAppN_inj hx
    simp at h3
  | recIota hcr =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hcr; cases hcr
  | recIotaMut hcr =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hcr; cases hcr
  | recIotaNested hcr =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hcr; cases hcr
  | recProof hcr =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hcr; cases hcr
  | deltaRec _ hc' hdef =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hc'; cases hc'; cases hdef
  | atom ha' => subst hx; cases ha'
  | zeta | proj | projProp | lit | mdata =>
    exact absurd hx.symm (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)

end EraseProof.Machine
