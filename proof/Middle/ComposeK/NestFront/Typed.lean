import Middle.ComposeK.NestFront.EvalX
import EraseProof.Machine.SubjRedA
import EraseProof.Machine.FixedMA
import EraseProof.Partial.Ctor7
import EraseProof.Partial.Proj7

/-!
# Typing on the side of the translated program

`Typed e`: the closed term `e` has a typed translation. The parts of a typed term that the evaluation evaluates are typed, and so are the reducts
(`SrcDefeq.case_*` with the identity as the last step).

**Lean → Lean.** `typed_casesOn_ctor` and `typed_proj_ctor`: at a typed `casesOn` (a typed projection) the major premise evaluates to a constructor
of the inductive type of the `casesOn`. The relation `NCorr` alone does not give this, since `List` corresponds to `List` and to types of the block.
-/

open Lean Erasure EraseProof EraseProof.Machine AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF WHRedS)
open EraseProof.Partial (trM_proj_major_ind7 ind_head_eq7)

namespace Middle.NestFront

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo} {lps : List Name} {σ : EvalEnv}
  {u : Bool}

/-- **What is known of the translated program**, for the arithmetic `u` (`SrcEvalX`). `Tgt.machine` and `Tgt.unary` (`Targets.lean`) give it for the
two fronts. -/
structure Tgt (u : Bool) {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P : List ConstantInfo) (lps : List Name) (σ : EvalEnv) : Prop where
  env : ProgEnv P ζ E B
  wf : EnvWF E
  sub : SubEnv σ.decls P
  /-- The evaluation is sound for definitional equality. -/
  sound : ∀ {e v : Lean.Expr}, SrcEvalX u σ (SrcConv E B lps) e v → SrcDefeq.Sound E B lps e v
  /-- The β-step at values. -/
  step : ∀ {f a a' b A : Lean.Expr} {x : Name} {bi : BinderInfo}, ¬ ShortSpine σ (.app f a) → SrcEvalX u σ (SrcConv E B lps) f (.lam x A b bi) →
    SrcDefeq.Sound E B lps a a' → SrcDefeq.Sound E B lps (.app f a) (b.instantiate1' a')
  /-- A value evaluates to itself. -/
  final : ∀ {e v : Lean.Expr}, SrcEvalX u σ (SrcConv E B lps) e v → SrcEvalX u σ (SrcConv E B lps) v v
  /-- An operation of the kernel is a definition. -/
  tableNS : ∀ c op b, kop u c = some op → B c = some b → b.isSpecial = false
  natDecl : u = false → NatDecl σ

/-- The closed term has a typed translation. -/
def Typed {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) (e : Lean.Expr) : Prop :=
  ∃ t T : Metalean.Expr ζ lps.length 0, TrM E B lps .nil List.nil e t ∧ E[.nil] ⊢ t : T

theorem Typed.lbv {e : Lean.Expr} (h : Typed E B lps e) : AbsFV.LBV 0 e := by
  obtain ⟨t, T, ht, -⟩ := h
  simpa using AbsFV.TrM.lbv ht

theorem Typed.sound {e v : Lean.Expr} (h : Typed E B lps e) (hs : SrcDefeq.Sound E B lps e v) : Typed E B lps v := by
  obtain ⟨t, T, ht, hT⟩ := h
  obtain ⟨t', ht', hd⟩ := hs ht hT
  exact ⟨t', T, ht', hd.right⟩

theorem Tgt.eval (S : Tgt u E B P lps σ) {e v : Lean.Expr} (h : SrcEvalX u σ (SrcConv E B lps) e v) : SrcDefeq.Sound E B lps e v :=
  S.sound h

theorem Typed.eval (S : Tgt u E B P lps σ) {e v : Lean.Expr} (he : Typed E B lps e) (h : SrcEvalX u σ (SrcConv E B lps) e v) : Typed E B lps v :=
  he.sound (S.eval h)

/-! ## Parts of a typed term -/

theorem Typed.app {f a : Lean.Expr} (hE : EnvWF E) (h : Typed E B lps (.app f a)) (hns : ¬ SpecialHead B f) : Typed E B lps f ∧ Typed E B lps a := by
  obtain ⟨t, T, ht, hT⟩ := h
  obtain ⟨f', a', hf, ha, -, ⟨F, hF⟩, A, hA⟩ := TrM.wf_app hE SrcDefeq.nil_ok hns ht hT
  exact ⟨⟨f', F, hf, hF⟩, a', A, ha, hA⟩

/-- The arguments of a spine whose head is no type former, constructor, recursor or quotient constant. -/
theorem Typed.args {c : Name} {us : List Level} {as : List Lean.Expr} (hns : ¬ SpecialHead B (.const c us))
    (h : Typed E B lps (mkAppN (.const c us) as.toArray)) : ∀ a ∈ as, Typed E B lps a := by
  obtain ⟨t, T, ht, hT⟩ := h
  obtain ⟨h', as', -, has, rfl⟩ := CasesWhred.trM_spine_inv hns as ht
  obtain ⟨-, htyped⟩ := InstPre.appList_inv hT
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨b, hb, hab⟩ := CasesWhred.forall₂_getElem? has (List.getElem?_eq_getElem hi)
  obtain ⟨A, hA⟩ := htyped b (List.mem_of_getElem? hb)
  exact ⟨b, A, hab, hA⟩

/-- The arguments of a spine whose head has a translation as a whole, if the translation gives them types. -/
theorem Typed.special_args {c : Name} {us : List Level} {as : List Lean.Expr} {b : MBinding ζ} (hb : B c = some b) (hs : b.isSpecial = true)
    (hsat : ∀ {bs' : List (Metalean.Expr ζ lps.length 0)} {t T}, SatTr E lps b us bs' t → E[.nil] ⊢ t : T → ∀ a ∈ bs', ∃ A, E[.nil] ⊢ a : A)
    (h : Typed E B lps (mkAppN (.const c us) as.toArray)) : ∀ a ∈ as, Typed E B lps a := by
  obtain ⟨t, T, ht, hT⟩ := h
  obtain ⟨bs', hl, has, hst⟩ := TrM.special_inv hb hs ht
  have htyped := hsat hst hT
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hi' : i < bs'.length := by omega
  obtain ⟨A, hA⟩ := htyped bs'[i] (List.getElem_mem hi')
  exact ⟨bs'[i], A, has i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi'), hA⟩

theorem Typed.ctor_args (S : Tgt u E B P lps σ) {c : Name} {us : List Level} {as : List Lean.Expr} {cv : ConstructorVal}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) (h : Typed E B lps (mkAppN (.const c us) as.toArray)) : ∀ a ∈ as, Typed E B lps a := by
  obtain ⟨ι, η, s, k, order, hB, -, -, -, hmo, -⟩ := S.env.lookup_ctor (SrcDefeq.findDecl_sub S.sub hc)
  exact h.special_args hB rfl fun hst hT => SrcDefeq.satTr_ctor_typed hmo hst hT

/-- A definition has a translation as a constant. -/
theorem Tgt.defn_ns (S : Tgt u E B P lps σ) {c : Name} {us : List Level} {d : DefinitionVal} (hd : findDecl σ.decls c = some (.defnInfo d)) :
    ¬ SpecialHead B (.const c us) := by
  rintro ⟨c', us', b, h, hb, hs⟩
  cases h
  exact SrcDefeq.defn_not_special S.env S.sub hd hb hs

theorem Tgt.table_ns (S : Tgt u E B P lps σ) {c : Name} {us : List Level} {op : NatOp} (hk : kop u c = some op) :
    ¬ SpecialHead B (.const c us) := by
  rintro ⟨c', us', b, h, hb, hs⟩
  cases h
  rw [S.tableNS _ _ _ hk hb] at hs; cases hs

theorem Typed.letE_val {x : Name} {t v b : Lean.Expr} {nd : Bool} (h : Typed E B lps (.letE x t v b nd)) : Typed E B lps v := by
  obtain ⟨e, T, he, hT⟩ := h
  generalize hx : Lean.Expr.letE x t v b nd = y at he
  cases he with
  | letE _ hv hb =>
    cases hx
    obtain ⟨r, -, hvT, -⟩ := hT.letE_inv
    exact ⟨_, _, hv, hvT⟩
  | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | _ => cases hx

theorem Typed.mdata {d : MData} {e : Lean.Expr} (h : Typed E B lps (.mdata d e)) : Typed E B lps e :=
  h.sound (SrcDefeq.case_mdata (σ := ⟨List.nil, fun _ => false, fun _ => none⟩) (fun he ht => ⟨_, he, ht⟩)).1

theorem Typed.proj_major {S : Name} {i : Nat} {e : Lean.Expr} (h : Typed E B lps (.proj S i e)) : Typed E B lps e := by
  obtain ⟨t, T, ht, hT⟩ := h
  obtain ⟨_, _, _, _, _, _, e₀, -, he, hM⟩ := trM_proj_major_ind7 ht hT
  exact ⟨e₀, _, he, hM⟩

/-! ## Reducts -/

theorem Typed.zeta (S : Tgt u E B P lps σ) {x : Name} {t v v' b : Lean.Expr} {nd : Bool} (h : Typed E B lps (.letE x t v b nd))
    (hv : SrcEvalX u σ (SrcConv E B lps) v v') : Typed E B lps (b.instantiate1' v') :=
  h.sound (SrcDefeq.case_zeta (σ := σ) S.env S.wf (S.eval hv) (fun he ht => ⟨_, he, ht⟩)).1

theorem Typed.beta (S : Tgt u E B P lps σ) {f a a' b A : Lean.Expr} {x : Name} {bi : BinderInfo} (h : Typed E B lps (.app f a))
    (hns : ¬ ShortSpine σ (.app f a)) (hf : SrcEvalX u σ (SrcConv E B lps) f (.lam x A b bi)) (ha : SrcEvalX u σ (SrcConv E B lps) a a') :
    Typed E B lps (b.instantiate1' a') :=
  h.sound (S.step hns hf (S.eval ha))

theorem Typed.delta (S : Tgt u E B P lps σ) {c : Name} {us : List Level} {ci : ConstantInfo} {body : Lean.Expr} (h : Typed E B lps (.const c us))
    (hu : σ.unfold? c = some (ci, body)) : Typed E B lps (Pure.instLevels ci.levelParams us body) :=
  h.sound (SrcDefeq.case_delta S.env S.wf S.sub hu (fun he ht => ⟨_, he, ht⟩)).1

theorem Typed.deltaRec (S : Tgt u E B P lps σ) {c : Name} {us : List Level} {ci : ConstantInfo} {p : Lean.Expr} {as vs : List Lean.Expr}
    (h : Typed E B lps (mkAppN (.const c us) as.toArray)) (hc : findDecl σ.decls c = some ci) (hdef : ci.isDefinition = true)
    (hlen : as.length = vs.length) (hev : ∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEvalX u σ (SrcConv E B lps) a v)
    (hconv : SrcConv E B lps (mkAppN (.const c us) vs.toArray) p) : Typed E B lps p :=
  h.sound (SrcDefeq.case_deltaRec S.env S.wf S.sub hc hdef hlen (fun i a v h1 h2 => S.eval (hev i a v h1 h2)) hconv (fun he ht => ⟨_, he, ht⟩)).1

theorem Typed.cases_args (S : Tgt u E B P lps σ) {c : Name} {us : List Level} {iv : InductiveVal} {as : List Lean.Expr} (hcs : σ.casesOn? c = some iv)
    (h : Typed E B lps (mkAppN (.const c us) as.toArray)) : ∀ a ∈ as, Typed E B lps a := by
  obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hcs
  exact h.args (S.defn_ns hd)

theorem Typed.casesIota (S : Tgt u E B P lps σ) {c : Name} {us : List Level} {iv : InductiveVal} {as fs : List Lean.Expr} {m mv alt : Lean.Expr}
    {i : Nat} (h : Typed E B lps (mkAppN (.const c us) as.toArray)) (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m) (hmv : SrcEvalX u σ (SrcConv E B lps) m mv) (hcv : CtorValue σ iv.name mv i fs)
    (halt : as[casesMajor iv + 1 + i]? = some alt) : Typed E B lps (mkAppN alt fs.toArray) :=
  h.sound (SrcDefeq.case_casesIota S.env S.wf S.sub hcs hlen hm hcv halt (S.eval hmv) (fun he ht => ⟨_, he, ht⟩)).1

theorem Typed.casesLit (S : Tgt u E B P lps σ) {c : Name} {us : List Level} {iv : InductiveVal} {as : List Lean.Expr} {m alt : Lean.Expr}
    {k : Nat} (h : Typed E B lps (mkAppN (.const c us) as.toArray)) (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat)
    (hlen : as.length = casesArity iv) (hm : as[casesMajor iv]? = some m) (halt : as[casesMajor iv + 1 + min k 1]? = some alt)
    (hmv : SrcEvalX u σ (SrcConv E B lps) m (.lit (.natVal k))) : Typed E B lps (if k = 0 then alt else .app alt (.lit (.natVal (k - 1)))) :=
  h.sound (SrcDefeq.case_casesLit S.env S.wf S.sub hcs hnat hlen hm halt (S.eval hmv) (fun he ht => ⟨_, he, ht⟩)).1

/-! ## The constructor at a `casesOn` and at a projection -/

/-- An inductive type has one name. -/
theorem ind_name_inj (h : ProgEnv P ζ E B) {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts} {T T' : Name}
    (h₁ : B T = some (.ind η s)) (h₂ : B T' = some (.ind η s)) : T = T' := by
  obtain ⟨lps₀, Is, Cs, Rs, orders, -, -, -, -, hindB, -⟩ := CasesWhred.ProgEnv.block h η
  rw [hindB _ _ h₁, hindB _ _ h₂]

/-- **A saturated constructor spine at an inductive type is a constructor of that type.** -/
theorem ctor_of_type (S : Tgt u E B P lps σ) {C T : Name} {us : List Level} {cv : ConstructorVal} {xs : List Lean.Expr}
    (hC : findDecl σ.decls C = some (.ctorInfo cv)) (hlen : xs.length = cv.numParams + cv.numFields)
    {t : Metalean.Expr ζ lps.length 0} (ht : TrM E B lps .nil List.nil (mkAppN (.const C us) xs.toArray) t)
    {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Metalean.Level lps.length}
    {ps : Fin ι.nparams → Metalean.Expr ζ lps.length 0} {is : Fin (ι.nindices s) → Metalean.Expr ζ lps.length 0}
    (hT : B T = some (.ind η s)) (hty : E[.nil] ⊢ t : .ind η s ls ps is) : cv.induct = T := by
  obtain ⟨ι', η', s', k, o, hB, -, hnp, hnf, hmo, hBi⟩ := S.env.lookup_ctor (SrcDefeq.findDecl_sub S.sub hC)
  obtain ⟨bs', hlb, -, hsat⟩ := TrM.special_inv hB rfl ht
  cases hsat with
  | ctorSat ps₀ fs rest fds recFds hls hfs hord hperm =>
    have hr : rest = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_append, List.length_ofFn] at hlb
      omega
    subst hr
    simp only [Metalean.Expr.appList, List.foldl_nil] at hty
    obtain ⟨_, _, _, -, -, -, -, hT'⟩ := Metalean.Defeq.ctor_inv hty
    have hh := ind_head_eq7 S.wf .nil hT'.symm
    cases hh
    exact ind_name_inj S.env hBi hT
  | ctorEta _ hlt _ => omega

/-- **The deciding fact for `casesOn`**: the major premise evaluates to a constructor of the inductive type of the `casesOn`. -/
theorem typed_casesOn_ctor (S : Tgt u E B P lps σ) {c C : Name} {us us' : List Level} {iv : InductiveVal} {cv : ConstructorVal}
    {as xs : List Lean.Expr} {m : Lean.Expr} (h : Typed E B lps (mkAppN (.const c us) as.toArray)) (hcs : σ.casesOn? c = some iv)
    (hlen : as.length = casesArity iv) (hm : as[casesMajor iv]? = some m)
    (hmv : SrcEvalX u σ (SrcConv E B lps) m (mkAppN (.const C us') xs.toArray)) (hC : findDecl σ.decls C = some (.ctorInfo cv))
    (hx : xs.length = cv.numParams + cv.numFields) : cv.induct = iv.name := by
  obtain ⟨t, T, ht, hT⟩ := h
  obtain ⟨t₂, ht₂, hd⟩ := SrcDefeq.major_congr S.env S.wf S.sub hcs hm (S.eval hmv) ht hT
  have hj : casesMajor iv < as.length := (List.getElem?_eq_some_iff.1 hm).1
  obtain ⟨ι, η, s, L, l, ps, ms, mins, is, m', hB, hm', hred, -⟩ :=
    SrcProof.casesOn_recr S.env S.wf S.sub hcs (by simp [hlen]) (List.getElem?_set_self hj) ht₂
  exact ctor_of_type S hC hx hm' hB (recr_major (WHRedS.defeq S.wf SrcDefeq.nil_ok hred hd.right).right)

theorem typed_proj_ctor (S : Tgt u E B P lps σ) {T C : Name} {us : List Level} {i : Nat} {cv : ConstructorVal} {xs : List Lean.Expr}
    {m : Lean.Expr} (h : Typed E B lps (.proj T i m)) (hmv : SrcEvalX u σ (SrcConv E B lps) m (mkAppN (.const C us) xs.toArray))
    (hC : findDecl σ.decls C = some (.ctorInfo cv)) (hx : xs.length = cv.numParams + cv.numFields) : cv.induct = T := by
  obtain ⟨t, U, ht, hU⟩ := h
  obtain ⟨ι, η, s, ls, ps, is, e₀, hB, he, hM⟩ := trM_proj_major_ind7 ht hU
  obtain ⟨t', ht', hd⟩ := S.eval hmv he hM
  exact ctor_of_type S hC hx ht' hB hd.right

end Middle.NestFront
