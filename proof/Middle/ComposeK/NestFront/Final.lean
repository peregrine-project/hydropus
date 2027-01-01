import Middle.ComposeK.NestFront.EvalX
import EraseProof.Machine.FixedMA
import EraseProof.Machine.DeepMA

/-!
# Values evaluate to themselves, and spines of atoms and of constructors keep their head

* `value_final`: a value of `SrcEvalMA` evaluates to itself. For unary arithmetic this is `LcnfProof.Init.srcEval_self`.
* `head_eval`: a spine of an atom, or of a constructor with at least as many arguments as its arity, evaluates only to a literal or to a spine of
  the same constant. No typing is needed.
* `okT_eval`: a term in the place of a type (`OkT`) evaluates, to such a term.
-/

open Lean Erasure EraseProof EraseProof.Machine AsmNat
open Pipeline.Spec

namespace Middle.NestFront

variable {u : Bool} {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop}

/-- A head whose spines keep it. -/
def KeepHead (u : Bool) (σ : EvalEnv) (c : Name) (m : Nat) : Prop :=
  kop u c = none ∧(σ.isAtom c = true ∨ ∃ cv, findDecl σ.decls c = some (.ctorInfo cv) ∧ cv.numParams + cv.numFields ≤ m)

theorem KeepHead.app {c : Name} {us : List Level} {bs : List Lean.Expr} {a : Lean.Expr}
    (h : KeepHead u σ c (bs ++ [a]).length) (hns : ¬ ShortSpine σ (.app (mkAppN (.const c us) bs.toArray) a)) : KeepHead u σ c bs.length :=
  ⟨h.1, h.2.imp id fun ⟨cv, hc, _⟩ => ⟨cv, hc, SrcDefeq.spine_cond hns cv hc⟩⟩

theorem isDefinition_defn {ci : ConstantInfo} (h : ci.isDefinition = true) : ∃ d, ci = .defnInfo d := by
  cases ci <;> first | exact ⟨_, rfl⟩ | cases h

/-- **Heads are kept.** -/
theorem head_eval {e w : Lean.Expr} (hev : SrcEvalX u σ C e w) : ∀ {c : Name} {us : List Level} {bs : List Lean.Expr},
    e = mkAppN (.const c us) bs.toArray → KeepHead u σ c bs.length →
    ((∃ k, w = .lit (.natVal k)) ∧ (c = ``Nat.zero ∨ c = ``Nat.succ)) ∨ ∃ vs : List Lean.Expr, w = mkAppN (.const c us) vs.toArray ∧ vs.length = bs.length := by
  have noDefn : ∀ {c : Name} {m : Nat} {d : DefinitionVal}, KeepHead u σ c m → findDecl σ.decls c = some (.defnInfo d) →
      (σ.unfold? c ≠ none ∨ (∃ iv, σ.casesOn? c = some iv) ∨ σ.isAtom c = false) → False := by
    intro c m d hK hd h
    rcases hK.2 with ha | ⟨cv, hcv, -⟩
    · obtain ⟨h1, h2⟩ := SimIota.isAtom_spec ha
      rcases h with h | ⟨iv, h⟩ | h
      · exact h h1
      · rw [SimCases.specialArity_casesOn h] at h2; cases h2
      · rw [ha] at h; cases h
    · rw [hd] at hcv; cases hcv
  have noOwn : ∀ {c : Name} {m : Nat} {ci : ConstantInfo}, KeepHead u σ c m → findDecl σ.decls c = some ci →
      (∀ cv, ci ≠ .ctorInfo cv) → specialArity σ c ≠ none → False := by
    intro c m ci hK hd h1 h2
    rcases hK.2 with ha | ⟨cv, hcv, -⟩
    · exact h2 (SimIota.isAtom_spec ha).2
    · rw [hd] at hcv; cases hcv; exact h1 _ rfl
  induction hev with
  | beta hns _ _ _ ihf =>
    intro c us bs hx hK
    obtain ⟨bs', rfl, rfl⟩ := SrcDefeq.spine_app hx.symm
    rcases ihf rfl (hK.app hns) with ⟨⟨k, h⟩, -⟩ | ⟨vs, h, -⟩
    · cases h
    · exact absurd h (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | appCong hns _ _ hnb _ ihf =>
    intro c us bs hx hK
    obtain ⟨bs', rfl, rfl⟩ := SrcDefeq.spine_app hx.symm
    rcases ihf rfl (hK.app hns) with ⟨⟨k, rfl⟩, -⟩ | ⟨vs, rfl, hl⟩
    · exact absurd trivial hnb
    · exact .inr ⟨vs ++ [_], (mkAppN_snoc' _ _ _).symm, by simp [hl]⟩
  | kernelOpApp hns hk _ _ _ _ ihf =>
    intro c us bs hx hK
    obtain ⟨bs', rfl, rfl⟩ := SrcDefeq.spine_app hx.symm
    rcases ihf rfl (hK.app hns) with ⟨⟨k, h⟩, -⟩ | ⟨vs, h, -⟩
    · exact absurd h.symm (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    · obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj h
      rw [hK.1] at hk; cases hk
  | delta _ hu =>
    intro c us bs hx hK
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    obtain ⟨d, hd⟩ := SrcDefeq.unfold?_defn hu
    exact (noDefn hK hd (.inl (by rw [hu]; simp))).elim
  | constAtom | kernelConst =>
    intro c us bs hx _
    obtain ⟨rfl, rfl, rfl⟩ := SrcDefeq.spine_const hx.symm
    exact .inr ⟨[], rfl, rfl⟩
  | eta he =>
    intro c us bs hx hK
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    obtain ⟨ar, har, hlt⟩ := SimCases.etaSpine?_lt he
    rcases hK.2 with ha | ⟨cv, hcv, hle⟩
    · rw [(SimIota.isAtom_spec ha).2] at har; cases har
    · simp only [specialArity, hcv, Option.some.injEq] at har
      omega
  | ctor _ _ _ hl =>
    intro c us bs hx _
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    exact .inr ⟨_, rfl, hl.symm⟩
  | deltaRec _ hc hdef _ hna =>
    intro c us bs hx hK
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    obtain ⟨d, rfl⟩ := isDefinition_defn hdef
    exact (noDefn hK hc (.inr (.inr hna))).elim
  | casesIota hcs | casesLitZero hcs | casesLitSucc hcs | casesProof hcs =>
    intro c us bs hx hK
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hcs
    exact (noDefn hK hd (.inr (.inl ⟨_, hcs⟩))).elim
  | quotMk hc hk | quotLift hc hk =>
    intro c us bs hx hK
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    exact (noOwn hK hc (by simp) (by simp [specialArity, hc, hk, quotEvalArity])).elim
  | recIota hc | recIotaMut hc | recIotaNested hc | recProof _ hc =>
    intro c us bs hx hK
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    exact (noOwn hK hc (by simp) (by simp [specialArity, hc])).elim
  | kernelOp hk =>
    intro c us bs hx hK
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hK.1] at hk; cases hk
  | natZero =>
    intro c us bs hx _
    exact .inl ⟨⟨_, rfl⟩, .inl (SrcDefeq.spine_const hx.symm).2.1⟩
  | natSucc =>
    intro c us bs hx _
    obtain ⟨bs', -, h⟩ := SrcDefeq.spine_app hx.symm
    exact .inl ⟨⟨_, rfl⟩, .inr (SrcDefeq.spine_const h.symm).2.1⟩
  | zeta | proj | projProp | lit | mdata =>
    intro c us bs hx
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | atom ha =>
    rename_i e
    intro c us bs hx
    refine absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => ?_)
    cases e <;> simp [SrcAtom, Lean.Expr.getAppFn] at ha h

/-! ## Values -/

theorem atomSpine_head {e : Lean.Expr} (h : AtomSpine σ e) : ∃ c us, e.getAppFn = .const c us ∧ σ.isAtom c = true := by
  induction h with
  | const ha => exact ⟨_, _, rfl, ha⟩
  | app _ ih => exact ih

theorem atomSpine_of_head {e : Lean.Expr} {c : Name} {us : List Level} (h : e.getAppFn = .const c us) (ha : σ.isAtom c = true) : AtomSpine σ e := by
  obtain ⟨as, rfl⟩ := eq_mkAppN_of_getAppFn h
  clear h
  induction as using List.reverseRecOn with
  | nil => rw [mkAppN_nil']; exact .const ha
  | append_singleton as a ih => rw [mkAppN_snoc']; exact .app ih

/-- The head of a value that does not block congruence has no arity. -/
theorem noArity_of_deep (hT : TablePlain σ) {f : Lean.Expr} (hd : ValueM.DeepM σ f) (hb : ¬ BlocksCong σ f) {c : Name} {us : List Level}
    (hc : f.getAppFn = .const c us) : specialArity σ c = none := by
  cases hd with
  | lam | sort | forallE | lit => cases hc
  | spine hs =>
    obtain ⟨c', us', h1, h2⟩ := atomSpine_head hs
    rw [hc] at h1; cases h1
    exact (SimIota.isAtom_spec h2).2
  | propProj hp =>
    exfalso
    clear hb
    induction hp with
    | proj => cases hc
    | projProj => cases hc
    | app _ ih => exact ih hc
  | decPf hp =>
    obtain ⟨_, _, _, h1⟩ := hp.head
    rw [hc] at h1; cases h1
  | table ht =>
    obtain ⟨c', us', op, h1, h2⟩ := TableSpine.head ht
    rw [hc] at h1; cases h1
    exact (hT _ _ h2).arity
  | ctor h1 _ _ _ =>
    rw [SrcDefeq.getAppFn_mkAppN_const] at hc; cases hc
    exact absurd (SrcDefeq.blocksCong_ctor (SrcDefeq.getAppFn_mkAppN_const _ _ _) h1) hb
  | quotMk hq hk _ =>
    rw [SrcDefeq.getAppFn_mkAppN_const] at hc; cases hc
    refine absurd ?_ hb
    exact .inr (.inr ⟨_, _, _, SrcDefeq.getAppFn_mkAppN_const _ _ _, hq, hk⟩)

/-- A saturated constructor spine that evaluates to itself has arguments that evaluate to themselves. -/
theorem ctor_self_args {c : Name} {us : List Level} {cv : ConstructorVal} {xs : List Lean.Expr} (hc : findDecl σ.decls c = some (.ctorInfo cv))
    (hko : kernelOp? c = none) (hz : c ≠ ``Nat.zero) (hs : c ≠ ``Nat.succ)
    (hl : xs.length = cv.numParams + cv.numFields) (h : SrcEvalMA σ C (mkAppN (.const c us) xs.toArray) (mkAppN (.const c us) xs.toArray)) :
    ∀ x ∈ xs, SrcEvalMA σ C x x := by
  have har : specialArity σ c = some (cv.numParams + cv.numFields) := by simp [specialArity, hc]
  rcases evalMA_spine_inv h har (by omega) hko hz hs with h | ⟨cv', vs, hc', -, hlv, hall, he⟩ | ⟨iv, h, -⟩ | ⟨qv, h, -⟩ | ⟨rv, h, -⟩
  · obtain ⟨ar, har', hlt⟩ := SimCases.etaSpine?_lt h
    rw [har] at har'; cases har'; omega
  · obtain ⟨-, -, rfl⟩ := SimIota.mkAppN_inj he
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact hall i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi)
  · obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn h
    rw [hc] at hd; cases hd
  · rw [hc] at h; cases h
  · rw [hc] at h; cases h

/-- A constructor value is not of `Nat`. -/
theorem deep_ctor_ne_nat (hT : TablePlain σ) {c : Name} {us : List Level} {cv : ConstructorVal} {xs : List Lean.Expr}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) (h : ValueM.DeepM σ (mkAppN (.const c us) xs.toArray)) : cv.induct ≠ ``Nat := by
  have hfn := SrcDefeq.getAppFn_mkAppN_const c us xs
  generalize hx : mkAppN (.const c us) xs.toArray = x at h hfn
  cases h with
  | lam | sort | forallE | lit => cases hfn
  | spine hs =>
    obtain ⟨c', us', h1, h2⟩ := atomSpine_head hs
    rw [hfn] at h1; cases h1
    have := (SimIota.isAtom_spec h2).2
    simp [specialArity, hc] at this
  | propProj hp =>
    obtain ⟨_, _, _, h1⟩ := projSpine_head (.inl hp)
    rw [hfn] at h1; cases h1
  | decPf hp =>
    obtain ⟨_, _, _, h1⟩ := hp.head
    rw [hfn] at h1; cases h1
  | table ht =>
    obtain ⟨c', us', op, h1, h2⟩ := TableSpine.head ht
    rw [hfn] at h1; cases h1
    have := (hT _ _ h2).arity
    simp [specialArity, hc] at this
  | ctor hc' hn _ _ =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hc'; cases hc'; exact hn
  | quotMk hq =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hq; cases hq

/-- A constructor of another type than `Nat` is none of `Nat`. -/
theorem ne_nat_ctors (hN : NatDecl σ) {c : Name} {cv : ConstructorVal} (hc : findDecl σ.decls c = some (.ctorInfo cv)) (h : cv.induct ≠ ``Nat) :
    c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ := by
  obtain ⟨⟨cz, hz, -, hzN, -⟩, ⟨cs, hs, -, hsN, -⟩⟩ := hN
  constructor
  · rintro rfl; rw [hz] at hc; cases hc; exact h hzN
  · rintro rfl; rw [hs] at hc; cases hc; exact h hsN

/-- An application whose head is an atom, not a table constant, is evaluated argument by argument. -/
theorem atom_app_eval {c : Name} {us : List Level} {f a f' a' : Lean.Expr} (ha : σ.isAtom c = true) (hk : kop u c = none)
    (hf : f.getAppFn = .const c us) (hf' : f'.getAppFn = .const c us) (h1 : SrcEvalX u σ C f f') (h2 : SrcEvalX u σ C a a') :
    SrcEvalX u σ C (.app f a) (.app f' a') := by
  have har := (SimIota.isAtom_spec ha).2
  refine .appCong ?_ ?_ h1 (not_blocksCong_of_noArity hf' har) h2
  · rintro ⟨c', us', ar, h, har', -⟩
    rw [show (Lean.Expr.app f a).getAppFn = f.getAppFn from rfl, hf] at h; cases h
    rw [har] at har'; cases har'
  · rintro rfl ⟨c', us', as, op, h, hk', -⟩
    have := congrArg Lean.Expr.getAppFn h
    rw [SrcDefeq.getAppFn_mkAppN_const, show (Lean.Expr.app f' a').getAppFn = f'.getAppFn from rfl, hf'] at this
    cases this
    rw [kop_false] at hk
    rw [hk] at hk'; cases hk'

theorem atom_spine_self {c : Name} {us : List Level} {as : List Lean.Expr} (ha : σ.isAtom c = true) (hk : kop u c = none)
    (h : ∀ a ∈ as, SrcEvalX u σ C a a) : SrcEvalX u σ C (mkAppN (.const c us) as.toArray) (mkAppN (.const c us) as.toArray) := by
  induction as using List.reverseRecOn with
  | nil => rw [mkAppN_nil']; exact .constAtom ha
  | append_singleton as a ih =>
    rw [mkAppN_snoc']
    have hfn := SrcDefeq.getAppFn_mkAppN_const c us as
    exact atom_app_eval ha hk hfn hfn (ih fun x hx => h x (by simp [hx])) (h a (by simp))

theorem boolE_self (hB : BoolDecl σ) (b : Bool) : SrcEvalMA σ C (boolE b) (boolE b) := by
  obtain ⟨-, ⟨cf, hf, -, hfi, hfp, hff⟩, ⟨ct, ht, -, hti, htp, htf⟩⟩ := hB
  cases b
  · exact .ctor (as := List.nil) (vs := List.nil) hf (by rw [hfi]; decide) (by simp [hfp, hff]) rfl (by simp)
  · exact .ctor (as := List.nil) (vs := List.nil) ht (by rw [hti]; decide) (by simp [htp, htf]) rfl (by simp)

/-- The result of an operation of the kernel evaluates to itself. -/
theorem res_self (hB : BoolDecl σ) {c : Name} {us : List Level} {op : NatOp} {xs : List Nat} {v : Lean.Expr} (hk : kernelOp? c = some op)
    (hl : xs.length = op.ar) (hres : resExprA σ c us xs (op.f xs) = some v) : SrcEvalMA σ C v v := by
  rcases resExprA_cases hres with h | ⟨b, o, x, y, hr, ho, rfl, rfl, hd, rfl⟩
  · revert h
    cases op.f xs with
    | nat m => intro h; cases h; exact .lit
    | bool b => intro h; cases h; exact boolE_self hB b
    | dec b => intro h; cases h
  · obtain ⟨-, -, ⟨cv, hcv, hi, hci, hp, hf⟩, hNat, hat⟩ := decDeclB_spec hd
    have hlits : ∀ (i : Nat) a z, ([.lit (.natVal x), .lit (.natVal y)] : List Lean.Expr)[i]? = some a → ([x, y] : List Nat)[i]? = some z →
        SrcEvalMA σ C a (.lit (.natVal z)) := by
      intro i a z h1 h2
      rcases i with _ | _ | i
      · cases h1; cases h2; exact .lit
      · cases h1; cases h2; exact .lit
      · simp at h1
    have hdec : SrcEvalMA σ C (decApp c (.lit (.natVal x)) (.lit (.natVal y))) (decV c x y b) :=
      .kernelOp hk (by simpa using hl) (by simp) hlits hres
    have hpf : SrcEvalMA σ C (decPf c (.lit (.natVal x)) (.lit (.natVal y))) (decPf c (.lit (.natVal x)) (.lit (.natVal y))) :=
      .proj (fs := [boolE b, decPf c (.lit (.natVal x)) (.lit (.natVal y))]) hdec
        ⟨_, _, cv, [decProp c (.lit (.natVal x)) (.lit (.natVal (x + 1))) (.lit (.natVal y))], hcv, hi, hci, by simp [hp], by simp [hf], rfl⟩ rfl
    have hprop : SrcEvalMA σ C (decProp c (.lit (.natVal x)) (.lit (.natVal (x + 1))) (.lit (.natVal y)))
        (decProp c (.lit (.natVal x)) (.lit (.natVal (x + 1))) (.lit (.natVal y))) := by
      obtain ⟨hm, rfl⟩ := decOp?_spec ho
      simp only [decOps, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · refine SrcEvalX.toMA (atom_spine_self (as := [.const ``Nat List.nil, .lit (.natVal x), .lit (.natVal y)]) hat (by decide) fun a ha => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact .constAtom hNat
        · exact .lit
        · exact .lit
      · refine SrcEvalX.toMA (atom_spine_self (as := [.lit (.natVal (x + 1)), .lit (.natVal y)]) hat (by decide) fun a ha => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> exact .lit
      · refine SrcEvalX.toMA (atom_spine_self (as := [.lit (.natVal x), .lit (.natVal y)]) hat (by decide) fun a ha => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> exact .lit
    unfold decV decE
    refine .ctor hcv (by rw [hi]; decide) (by simp [hp, hf]) rfl fun i a v h1 h2 => ?_
    rw [h1] at h2; cases h2
    have := List.mem_of_getElem? h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl
    · exact hprop
    · exact boolE_self hB b
    · exact hpf

/-- **Values evaluate to themselves.** -/
theorem value_final (hT : TablePlain σ) (hB : BoolDecl σ) (hN : NatDecl σ) {e v : Lean.Expr} (hev : SrcEvalMA σ C e v) : SrcEvalMA σ C v v := by
  induction hev with
  | beta _ _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | delta _ _ _ ih => exact ih
  | deltaRec => rename_i ih; exact ih
  | constAtom h => exact .constAtom h
  | eta h =>
    obtain ⟨_, _, _, _, rfl⟩ := SimInd.etaSpine?_lam h
    exact .atom trivial
  | @ctor c cv us as vs hc hnN hl hlv _ ih =>
    refine .ctor hc hnN (hlv ▸ hl) rfl fun i a v h1 h2 => ?_
    rw [h1] at h2; cases h2
    obtain ⟨a', ha'⟩ : ∃ a', as[i]? = some a' :=
      ⟨_, List.getElem?_eq_getElem (by rw [hlv]; exact (List.getElem?_eq_some_iff.1 h1).1)⟩
    exact ih i a' _ ha' h1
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
  | proj hm hcv hfs ihm =>
    obtain ⟨c, us, cv, ps, hc, -, -, hps, hfl, rfl⟩ := hcv
    obtain ⟨hz, hs⟩ := ne_nat_ctors hN hc (deep_ctor_ne_nat hT hc (ValueM.deepMA hT hB hm))
    have hko : kernelOp? c = none := by
      cases hk : kernelOp? c with
      | none => rfl
      | some op => have := (hT _ _ hk).arity; simp [specialArity, hc] at this
    exact ctor_self_args hc hko hz hs (by simp [hps, hfl]) ihm _ (List.mem_append_right _ (List.mem_of_getElem? hfs))
  | projProp hS _ hm ih => exact .projProp hS ih hm
  | lit => exact .lit
  | appCong _ hkf hf hb ha ihf iha =>
    refine .appCong ?_ hkf ihf hb iha
    rintro ⟨c, us, ar, hc, har, -⟩
    rw [noArity_of_deep hT (ValueM.deepMA hT hB hf) hb hc] at har; cases har
  | mdata _ ih => exact ih
  | kernelConst hk => exact .kernelConst hk
  | kernelOp hk hl hl' _ hres _ => exact res_self hB hk (by omega) hres
  | kernelOpApp _ hk hl _ _ hres => exact res_self hB hk (by simpa using hl) hres
  | natZero => exact .lit
  | natSucc => exact .lit
  | atom h => exact .atom h

/-! ## Terms in the place of types -/

/-- The arguments of a closed application are closed. -/
theorem lbv_args {k : Nat} : ∀ {as : List Lean.Expr} {f : Lean.Expr}, AbsFV.LBV k (mkAppN f as.toArray) → ∀ a ∈ as, AbsFV.LBV k a := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro f _ a h; cases h
  | append_singleton as a ih =>
    intro f h b hb
    rw [mkAppN_snoc'] at h
    rcases List.mem_append.1 hb with hb | hb
    · exact ih h.1 b hb
    · rw [List.mem_singleton.1 hb]; exact h.2

/-- **A closed term in the place of a type evaluates**, to such a term, without a hypothesis on its type. -/
theorem okT_eval {T : Tab} {V : Lean.Expr → Prop} (hat : ∀ c, T.at₁ c = true → σ.isAtom c = true ∧ kop u c = none)
    (hdt : ∀ c n, T.dat c = some n → ∃ cv, findDecl σ.decls c = some (.ctorInfo cv) ∧ cv.induct ≠ ``Nat ∧ n = cv.numParams + cv.numFields)
    (hV : ∀ w, V w → SrcEvalX u σ C w w) {b : Lean.Expr} (h : OkT T V b) (hb : AbsFV.LBV 0 b) :
    ∃ w, SrcEvalX u σ C b w ∧ OkT T V w ∧ ∀ c us, b.getAppFn = .const c us → T.at₁ c = true → w.getAppFn = .const c us := by
  induction h with
  | bvar i => exact absurd hb (Nat.not_lt_zero _)
  | sort u => exact ⟨_, .atom trivial, .sort u, fun _ _ h _ => h⟩
  | lit n => exact ⟨_, .lit, .lit n, fun _ _ h _ => h⟩
  | lam x t b bi => exact ⟨_, .atom trivial, .lam x t b bi, fun _ _ h _ => h⟩
  | forallE x t b bi => exact ⟨_, .atom trivial, .forallE x t b bi, fun _ _ h _ => h⟩
  | const us h => exact ⟨_, .constAtom (hat _ h).1, .const us h, fun _ _ h _ => h⟩
  | @app f a hf _ _ ihf iha =>
    obtain ⟨c, us, hc, hca⟩ := hf
    obtain ⟨w, hw, hwo, hwh⟩ := ihf hb.1
    obtain ⟨z, hz, hzo, -⟩ := iha hb.2
    have hc' := hwh _ _ hc hca
    refine ⟨.app w z, atom_app_eval (hat _ hca).1 (hat _ hca).2 hc hc' hw hz, .app ⟨c, us, hc', hca⟩ hwo hzo, fun c₁ us₁ h h1 => ?_⟩
    exact hwh c₁ us₁ h h1
  | @data c us qs hd _ ih =>
    obtain ⟨cv, hc, hn, hl⟩ := hdt c _ hd
    have hcl : ∀ q ∈ qs, AbsFV.LBV 0 q := lbv_args hb
    obtain ⟨ws, hwl, hws⟩ := exists_list_pointwise
      (P := fun _ q w => SrcEvalX u σ C q w ∧ OkT T V w) (xs := qs) (fun i q hq => by
        have hm := List.mem_of_getElem? hq
        obtain ⟨w, hw, hwo, -⟩ := ih q hm (hcl q hm)
        exact ⟨w, hw, hwo⟩)
    refine ⟨_, .ctor hc (fun _ => hn) hl hwl.symm fun i a v h1 h2 => (hws i a v h1 h2).1, .data us (by rw [hwl]; exact hd) fun w hw => ?_, fun c₁ us₁ h _ => ?_⟩
    · obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hw
      obtain ⟨x, hx⟩ : ∃ x, qs[i]? = some x := ⟨_, List.getElem?_eq_getElem (by rw [← hwl]; exact hi)⟩
      exact (hws i x w hx (by rw [List.getElem?_eq_getElem hi, e])).2
    · rw [SrcDefeq.getAppFn_mkAppN_const] at h ⊢; exact h
  | val hw => exact ⟨_, hV _ hw, .val hw, fun _ _ h _ => h⟩

end Middle.NestFront
