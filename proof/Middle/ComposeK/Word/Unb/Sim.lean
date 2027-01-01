import Middle.ComposeK.Word.Unb.Rel

/-!
# The simulation: a program and its represented form have the same number

`ub_eval`: a closed term related by `UB T` to `t'` evaluates to `v` only if `t'` evaluates to a value related to `v`, over `RNatS`.
The induction on the evaluation carries a second statement (`Rep`): a full application of the constructor of a represented type has a
value whose arguments are simulated one by one; the rule `field` needs that of one argument, which is no direct premise of the
application's evaluation.

`appCong` is vacuous over `RNatS`: every value is one of the shapes that it excludes (`evalS_shape`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.EraseSim2
open LcnfProof.PassB.N (LBEvalS RNatS encLit? decS)
open AsmNat (isRAxApp boolInd decInd)
open Middle (noOcc mkApps_snoc' BodiesClosed)
open Middle.PG (mkApps_ctor_inj)

namespace Middle.Word

open Middle.LBoxNat

variable {T : TySet} {L L' : GlobalDeclarations}

/-! ## The environments -/

/-- The bodies in represented form, the same inductives, the same axioms. -/
structure EnvUB (T : TySet) (L L' : GlobalDeclarations) : Prop where
  const : ∀ c cb b, lookupConst L c = some cb → cb.cst_body = some b →
    ∃ cb' b', lookupConst L' c = some cb' ∧ cb'.cst_body = some b' ∧ UB T b b'
  ind : ∀ i, lookupInd L' i = lookupInd L i
  ax : AxSame L L'

theorem EnvUB.ctor (hE : EnvUB T L L') (i : InductiveId) (c : Nat) : lookupCtor L' i c = lookupCtor L i c := by
  simp only [lookupCtor, hE.ind i]

theorem EnvUB.decl (hE : EnvUB T L L') (i : InductiveId) (c : Nat) :
    ctorIsPropParsDecl L' i c = ctorIsPropParsDecl L i c := by
  simp only [ctorIsPropParsDecl, hE.ctor i c]

theorem EnvUB.prop (hE : EnvUB T L L') (i : InductiveId) : indIsPropAndPars L' i = indIsPropAndPars L i := by
  simp only [indIsPropAndPars, hE.ind i]

/-- A represented type is no proposition. -/
theorem TysOK.noProp (hT : TysOK L T) {i : InductiveId} {n : Nat × Nat} (h : T i = some n) {pars : Nat} :
    indIsPropAndPars L i ≠ some (true, pars) := by
  obtain ⟨np, nf⟩ := n
  obtain ⟨-, cd, hd, -⟩ := hT.decl i np nf h
  intro e
  simp only [ctorIsPropParsDecl, lookupCtor, Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at hd
  obtain ⟨⟨m, o, c⟩, ⟨⟨m', o'⟩, hl, c', -, he⟩, hd⟩ := hd
  simp only [Prod.mk.injEq] at he hd
  simp only [indIsPropAndPars, hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
  rw [he.2.1, hd.1] at e
  exact absurd e.1 (by simp)

/-- The declaration of the constructor of a represented type. -/
theorem TysOK.ctor0 (hT : TysOK L T) {i : InductiveId} {np nf : Nat} (h : T i = some (np, nf)) {m : MutualInductiveBody}
    {o : OneInductiveBody} {c : ConstructorBody} (hl : lookupCtor L i 0 = some (m, o, c)) : m.npars + c.nargs = np + nf := by
  obtain ⟨-, cd, hd, hn⟩ := hT.decl i np nf h
  simp only [ctorIsPropParsDecl, hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
  rw [hd.2.1, hd.2.2, hn]

/-! ## Values -/

/-- The shapes that the rule `appCong` excludes. -/
def shapeB (L : GlobalDeclarations) (v : LBTerm) : Bool :=
  isLambdaT v || isFixApp v || isBoxT v || isConstructApp v || isPrimApp v || isRAxApp RNatS L v

theorem shape_ctor {i : InductiveId} {c : Nat} {as : List LBTerm} : isConstructApp (mkApps (.construct i c []) as) = true := by
  simp [isConstructApp, headOf_mkApps, EraseProof.headOf]

theorem natRes_shape (r : AsmNat.NatRes) : shapeB L r.toLB = true := by
  cases r with
  | nat n =>
    simp only [AsmNat.NatRes.toLB, AsmNat.enc]
    split <;> simp [shapeB, AsmNat.primN, AsmNat.limbVal, isLambdaT, isPrimApp, EraseProof.headOf]
  | bool b => simp [shapeB, AsmNat.NatRes.toLB, AsmNat.boolT, isConstructApp, EraseProof.headOf]
  | dec b =>
    have : isConstructApp (AsmNat.NatRes.dec b).toLB = true := shape_ctor
    simp [shapeB, this]

/-- **Every value over `RNatS` has one of the shapes that `appCong` excludes.** -/
theorem evalS_shape {t v : LBTerm} (h : LBEvalS RNatS defaultFlags L t v) : shapeB L v = true := by
  induction h with
  | box => rfl
  | beta _ _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | iota _ _ _ _ _ _ _ _ ih => exact ih
  | iotaSing _ _ _ _ _ _ ih => exact ih
  | fix _ _ _ _ _ _ _ ih => exact ih
  | fixValue => simp [shapeB, isFixApp, isFixT, headOf_mkApps, EraseProof.headOf]
  | fix' _ _ _ _ _ _ _ ih => exact ih
  | delta _ _ _ ih => exact ih
  | proj _ _ _ _ _ _ _ ih => exact ih
  | projProp => rfl
  | construct => simp [shapeB, isConstructApp, headOf_mkApps, EraseProof.headOf]
  | appCong _ h₂ _ ih _ =>
    have h₂' : shapeB L _ = false := h₂
    rw [h₂'] at ih; cases ih
  | prim => simp [shapeB, isPrimApp, EraseProof.headOf]
  | @atom t ha =>
    cases t with
    | box => rfl
    | lambda => simp [shapeB, isLambdaT]
    | fix => simp [shapeB, isFixApp, isFixT, EraseProof.headOf]
    | construct => simp [shapeB, isConstructApp, EraseProof.headOf]
    | _ => simp [lbAtom] at ha
  | axConst h₁ h₂ => simp [shapeB, isRAxApp, EraseProof.headOf, h₁, h₂]
  | axPartial _ h₂ h₃ => simp [shapeB, isRAxApp, headOf_mkApps, EraseProof.headOf, h₂, h₃]
  | axFull _ _ h₃ _ _ h₆ =>
    obtain ⟨op, xs, -, rfl⟩ := rNatS_res h₃ h₆
    exact natRes_shape _

/-! ## The realizer -/

theorem UB.decS_eq (hp : Pos T) {w w' : LBTerm} {x : Nat} (h : UB T w w') (hx : decS w = some x) : w' = w := by
  rcases decS_some hx with ⟨b, rfl⟩ | ⟨na, b, rfl, he⟩
  · exact ub_prim_inv hp h
  · rcases ub_lambda_inv hp h with ⟨b', -, -, hl⟩ | ⟨rfl, -, -⟩
    · rw [encLit_isLimbs (by rw [he]; simp)] at hl; cases hl
    · rfl

theorem mapM_decS_ub (hp : Pos T) : ∀ {ws ws' : List LBTerm} {xs : List Nat}, ws.mapM decS = some xs → UBL T ws ws' → ws' = ws
  | [], [], _, _, .nil => rfl
  | w :: ws, w' :: ws', xs, h, .cons hw hws => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, hx, xs', hxs, -⟩ := h
    rw [UB.decS_eq hp hw hx, mapM_decS_ub hp hxs hws]

theorem ub_enc (n : Nat) : UB T (AsmNat.enc n) (AsmNat.enc n) := by
  simp only [AsmNat.enc]
  split
  · exact .prim _
  · rename_i hn
    refine .enc ?_ (AsmNat.enc_closed n 0 |> fun h => by simpa [AsmNat.enc, hn, AsmNat.limbVal] using h)
    have := LcnfProof.PassB.N.decS_enc n
    simp only [AsmNat.enc, hn, ↓reduceIte] at this
    simp only [AsmNat.limbVal] at this ⊢
    intro e; simp [decS, e] at this

/-- A result of an operation is related to itself: its types are not represented. -/
theorem natRes_ub (hT : TysOK L T) (r : AsmNat.NatRes) : UB T r.toLB r.toLB := by
  cases r with
  | nat n => exact ub_enc n
  | bool b => exact .construct hT.bool .nil
  | dec b =>
    show UB T (.app (.app (.app (.construct _ _ []) .box) (AsmNat.boolT b)) .box)
      (.app (.app (.app (.construct _ _ []) .box) (AsmNat.boolT b)) .box)
    exact .app (.app (.app (.construct hT.dec .nil) .box) (.construct hT.bool .nil)) .box

/-! ## Fixpoint unfolding -/

theorem ubL_fixSubst {ds ds' : List (@FixDef LBTerm)} (hd : UBD T ds ds') :
    ∀ l : List Nat, UBL T (l.map fun i => LBTerm.fix ds i) (l.map fun i => LBTerm.fix ds' i)
  | [] => .nil
  | _ :: l => .cons (.fix hd) (ubL_fixSubst hd l)

theorem cunfoldFix_ub {ds ds' : List (@FixDef LBTerm)} {idx n : Nat} {fn : LBTerm} (hd : UBD T ds ds')
    (hc : closednD (0 + ds.length) ds = true) (h : cunfoldFix ds idx = some (n, fn)) :
    ∃ fn', cunfoldFix ds' idx = some (n, fn') ∧ UB T fn fn' := by
  simp only [cunfoldFix, Option.map_eq_some_iff] at h
  obtain ⟨d, hdi, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨b', hb', hs⟩ := hd.get hdi
  have hc' : closednD (0 + ds'.length) ds' = true := by
    rw [← UBD.length hd]; exact UBD.closedn hd _ hc
  refine ⟨substl (fixSubst ds') b', by simp [cunfoldFix, hb'], ?_⟩
  refine UB.substl ?_ ?_ ?_ hs
  · simp only [fixSubst, ← UBD.length hd]; exact ubL_fixSubst hd _
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    simpa [EraseProof.closedn] using hc
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    simpa [EraseProof.closedn] using hc'

/-! ## The branch that reads one field -/

/-- `□` for the unread fields, as `let`s. -/
theorem eval_boxLets {r : LBTerm} : ∀ (ns : List BinderName) (b : LBTerm),
    LBEvalS RNatS defaultFlags L (substl (List.replicate ns.length .box) b) r → LBEvalS RNatS defaultFlags L (boxLets ns b) r
  | [], _, h => h
  | n :: ns, b, h => by
    refine .zeta (.atom rfl) ?_
    rw [csubst_boxLets, Nat.zero_add]
    refine eval_boxLets ns _ ?_
    rw [substl_box_comm rfl]
    have e : substl (List.replicate (ns.length + 1) .box) b = csubst .box 0 (substl (List.replicate ns.length .box) b) := by
      rw [List.replicate_succ', substl, List.foldl_append]; rfl
    rw [← e]; exact h

/-- The reduct of the source: the first field for its variable, `□` for the others. -/
theorem iotaRed_first {np : Nat} {args : List LBTerm} {a : LBTerm} {ns : List BinderName} {b : LBTerm} (ha : args[np]? = some a)
    (hac : closedn 0 a = true) (hl : (args.drop np).length = ns.length + 1) (hn : ∀ j, j < ns.length → noOcc j b = true)
    (x : List BinderName) : iotaRed np args (x, b) = substl (List.replicate ns.length .box) (csubst a ns.length b) := by
  have hd : args.drop np = List.cons a (args.drop (np + 1)) := by
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp ha
    exact List.drop_eq_getElem_cons hlt
  have hr : (args.drop (np + 1)).length = ns.length := by
    rw [hd, List.length_cons] at hl; omega
  rw [substl_box_comm hac]
  unfold iotaRed
  rw [hd, List.reverse_cons]
  show substl ((args.drop (np + 1)).reverse ++ List.cons a List.nil) b = _
  rw [substl, List.foldl_append]
  show csubst a 0 (substl (args.drop (np + 1)).reverse b) = _
  rw [substl_noOcc _ b (by rw [List.length_reverse, hr]; exact hn), List.length_reverse, hr]

/-! ## The simulation -/

/-- `t'` has a value related to `v`. -/
def SimV (T : TySet) (L' : GlobalDeclarations) (v t' : LBTerm) : Prop :=
  ∃ v', LBEvalS RNatS defaultFlags L' t' v' ∧ UB T v v'

/-- The arguments of an application of the constructor of a represented type are simulated one by one. -/
def Rep (T : TySet) (L' : GlobalDeclarations) (t v : LBTerm) : Prop :=
  ∀ i np nf as, T i = some (np, nf) → t = mkApps (.construct i 0 []) as → as.length ≤ np + nf →
    ∃ vs, v = mkApps (.construct i 0 []) vs ∧ vs.length = as.length ∧
      ∀ (j : Nat) (a a' : LBTerm), as[j]? = some a → UB T a a' → ∃ w, vs[j]? = some w ∧ SimV T L' w a'

theorem rep_of_not {t v : LBTerm} (h : isConstructApp t = false) : Rep T L' t v := by
  intro i np nf as _ e
  subst e; rw [shape_ctor] at h; cases h

/-- A function whose value is no constructor application is no constructor application. -/
theorem rep_of_fun {f fv a v : LBTerm} (h : LBEvalS RNatS defaultFlags L f fv) (hn : isConstructApp fv = false) :
    Rep T L' (.app f a) v := by
  intro i np nf as _ e
  cases as using List.reverseRecOn with
  | nil => cases e
  | append_singleton init x _ =>
    rw [mkApps_snoc'] at e
    cases e
    obtain ⟨ys, rfl, -⟩ := ctorSpine_evalS_head h
    rw [shape_ctor] at hn; cases hn

theorem Rep.sim {t v t' : LBTerm} (h : Rep T L' t v) {i : InductiveId} {np nf : Nat} {as : List LBTerm} {a : LBTerm}
    (hi : T i = some (np, nf)) (e : t = mkApps (.construct i 0 []) as) (hl : as.length = np + nf) (ha : as[np]? = some a)
    (hs : UB T a t') : SimV T L' v t' := by
  obtain ⟨vs, rfl, hv, hk⟩ := h i np nf as hi e (by omega)
  obtain ⟨w, hw, v', ev, sv⟩ := hk np a t' ha hs
  exact ⟨v', ev, .field hi (by omega) hw sv⟩

/-- An application: the congruence is the rule's own case, a full constructor application is `Rep`. -/
theorem sim_app {f a v : LBTerm} (hr : Rep T L' (.app f a) v)
    (hc : ∀ f' a', UB T f f' → UB T a a' → SimV T L' v (.app f' a')) {t' : LBTerm} (hs : UB T (.app f a) t') : SimV T L' v t' := by
  rcases ub_app_inv hs with ⟨f', a', rfl, hf, ha⟩ | ⟨i, np, nf, as, y, hi, e, hl, hg, hy⟩
  · exact hc f' a' hf ha
  · exact hr.sim hi e hl hg hy

/-- An application whose function has a value that is no constructor application: the congruence suffices. -/
theorem sim_fun {f fv a v : LBTerm} (h : LBEvalS RNatS defaultFlags L f fv) (hn : isConstructApp fv = false)
    (hc : ∀ f' a', UB T f f' → UB T a a' → SimV T L' v (.app f' a')) :
    (∀ t', UB T (.app f a) t' → SimV T L' v t') ∧ Rep T L' (.app f a) v :=
  ⟨fun _ hs => sim_app (rep_of_fun h hn) hc hs, rep_of_fun h hn⟩

theorem notCtor_fix{ds : List (@FixDef LBTerm)} {i : Nat} {as : List LBTerm} : isConstructApp (mkApps (.fix ds i) as) = false := by
  simp [isConstructApp, headOf_mkApps, EraseProof.headOf]

theorem notCtor_const {c : Kername} {as : List LBTerm} : isConstructApp (mkApps (.const c) as) = false := by
  simp [isConstructApp, headOf_mkApps, EraseProof.headOf]

/-- **The simulation**, with the statement on the arguments of constructor applications. -/
theorem ub_eval_rep (hcl : BodiesClosed L) (hT : TysOK L T) (hE : EnvUB T L L') {t v : LBTerm}
    (h : LBEvalS RNatS defaultFlags L t v) : closedn 0 t = true → (∀ t', UB T t t' → SimV T L' v t') ∧ Rep T L' t v := by
  have hp := hT.pos
  have hRc : RClosed RNatS := rNatS_closed
  induction h with
  | box h₁ h₂ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    refine sim_fun h₁ rfl (fun f' a' hf ha => ?_)
    obtain ⟨f'', ef, sf⟩ := (ih₁ hc.1).1 _ hf
    obtain ⟨a'', ea, -⟩ := (ih₂ hc.2).1 _ ha
    rw [ub_box_inv hp sf] at ef
    exact ⟨.box, .box ef ea, .box⟩
  | beta h₁ hnl h₂ h₃ ih₁ ih₂ ih₃ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    have hac := evalS_closed hcl hRc h₂ hc.2
    have hfc := evalS_closed hcl hRc h₁ hc.1
    simp only [closedn] at hfc
    have hbc := closedn_csubst hac _ 0 0 hfc (Nat.le_refl _)
    refine sim_fun h₁ rfl (fun f' a' hf ha => ?_)
    obtain ⟨f'', ef, sf⟩ := (ih₁ hc.1).1 _ hf
    rcases ub_lambda_inv hp sf with ⟨b'', rfl, sb, hl⟩ | ⟨-, he, -⟩
    · obtain ⟨a'', ea, sa⟩ := (ih₂ hc.2).1 _ ha
      obtain ⟨r, er, sr⟩ := (ih₃ hbc).1 _ (UB.csubst hac (UB.closedn sa 0 hac) sa sb 0)
      exact ⟨r, .beta ef (encLit_none_of hl) ea er, sr⟩
    · exact absurd hnl he
  | zeta h₁ h₂ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    have hbc := evalS_closed hcl hRc h₁ hc.1
    have hsc := closedn_csubst hbc _ 0 0 hc.2 (Nat.le_refl _)
    refine ⟨fun t' hs => ?_, rep_of_not rfl⟩
    obtain ⟨b', c', rfl, hb, hc'⟩ := ub_letIn_inv hp hs
    obtain ⟨b'', eb, sb⟩ := (ih₁ hc.1).1 _ hb
    obtain ⟨r, er, sr⟩ := (ih₂ hsc).1 _ (UB.csubst hbc (UB.closedn sb 0 hbc) sb hc' 0)
    exact ⟨r, .zeta eb er, sr⟩
  | @iota discr ind c args pars cdecl brs br res h₁ h₂ h₃ h₄ h₅ h₆ h₇ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    have hdc := evalS_closed hcl hRc h₂ hc.1
    have hd := cl_mkApps.mp hdc
    have hic : closedn 0 (iotaRed pars args br) = true := by
      apply closedn_substl
      · intro t ht
        exact hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))
      · rw [List.length_reverse, h₆, Nat.zero_add]
        simpa using cl_getB hc.2 h₄
    refine ⟨fun t' hs => ?_, rep_of_not rfl⟩
    rcases ub_case_inv hp hs with ⟨hi, d', bs', rfl, hd', hbs⟩ | ⟨nf, n, ns, b, d', b', hi, rfl, rfl, hd', hns, hno, hb⟩
    · obtain ⟨v'', ev, sv⟩ := (ih₁ hc.1).1 _ hd'
      obtain ⟨as', rfl, sas⟩ := ub_ctorApps_inv hp hi sv
      obtain ⟨b', hb', sb'⟩ := hbs.get h₄
      have hd'' := cl_mkApps.mp (UB.closedn sv 0 hdc)
      have hsi : UB T (iotaRed pars args br) (iotaRed pars as' (br.1, b')) :=
        UB.substl (sas.drop _).reverse
          (fun t ht => hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht)))
          (fun t ht => hd''.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))) sb'
      obtain ⟨r, er, sr⟩ := (ih₂ hic).1 _ hsi
      exact ⟨r, .iota h₁ ev (by rw [hE.decl]; exact h₃) hb' (by rw [← UBL.length sas]; exact h₅)
        (by rw [← UBL.length (sas.drop _)]; exact h₆) er, sr⟩
    · obtain ⟨v'', ev, sv⟩ := (ih₁ hc.1).1 _ hd'
      have hc0 : c = 0 := by
        cases c with
        | zero => rfl
        | succ c => simp at h₄
      subst hc0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h₄
      subst h₄
      obtain ⟨-, cd, hcd, hcn⟩ := hT.decl _ _ _ hi
      rw [h₃] at hcd
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hcd
      subst hcd
      obtain ⟨-, hl, a, ha, sa⟩ := ub_repApps_inv hp hi args (by omega) sv
      have hac : closedn 0 a = true := hd.2 _ (List.mem_of_getElem? ha)
      have hvc := UB.closedn sa 0 hac
      rw [iotaRed_first ha hac h₆ (fun j hj => hno j (by omega))] at ih₂ hic
      obtain ⟨r, er, sr⟩ := (ih₂ hic).1 _ (UB.substl (ubL_replicate_box _) (cl_replicate_box _) (cl_replicate_box _)
        (UB.csubst hac hvc sa hb ns.length))
      refine ⟨r, .zeta ev ?_, sr⟩
      rw [csubst_boxLets, Nat.zero_add]
      exact eval_boxLets ns _ er
  | @iotaSing discr ind pars brs n f res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc
    subst h₄
    simp only [closedn, Bool.and_eq_true] at hc
    have hsc : closedn 0 (substl (List.replicate n.length .box) f) = true := by
      apply closedn_substl _ _ _ (cl_replicate_box _)
      simpa using cl_getB (c := 0) hc.2 rfl
    refine ⟨fun t' hs => ?_, rep_of_not rfl⟩
    rcases ub_case_inv hp hs with ⟨hi, d', bs', rfl, hd', hbs⟩ | ⟨nf, _, _, _, _, _, hi, -⟩
    · obtain ⟨v'', ev, sv⟩ := (ih₁ hc.1).1 _ hd'
      rw [ub_box_inv hp sv] at ev
      cases hbs with
      | cons hb hnil =>
        cases hnil
        obtain ⟨r, er, sr⟩ := (ih₂ hsc).1 _ (UB.substl (ubL_replicate_box _) (cl_replicate_box _) (cl_replicate_box _) hb)
        exact ⟨r, .iotaSing h₁ ev (by rw [hE.prop]; exact h₃) rfl er, sr⟩
    · exact absurd h₃ (hT.noProp hi)
  | @fix f mfix idx argsv a av fn res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ ih₃ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    have hfc := evalS_closed hcl hRc h₂ hc.1
    have hf := cl_mkApps.mp hfc
    have hfn := cl_cunfoldFix hf.1 h₄
    have hac := evalS_closed hcl hRc h₃ hc.2
    have h5c : closedn 0 (.app (mkApps fn argsv) av) = true := by
      simp only [closedn, Bool.and_eq_true]
      exact ⟨cl_mkApps.mpr ⟨hfn, hf.2⟩, hac⟩
    have hr : Rep T L' (.app f a) res := rep_of_fun h₂ notCtor_fix
    refine ⟨fun t' hs => sim_app hr (fun f' a' hf' ha' => ?_) hs, hr⟩
    obtain ⟨f'', ef, sf⟩ := (ih₁ hc.1).1 _ hf'
    obtain ⟨mfix', as', rfl, sd, sas⟩ := ub_fixApps_inv hp sf
    obtain ⟨a'', ea, sa⟩ := (ih₂ hc.2).1 _ ha'
    have hfx := hf.1
    simp only [closedn] at hfx
    obtain ⟨fn', hfn', sfn⟩ := cunfoldFix_ub sd hfx h₄
    obtain ⟨r, er, sr⟩ := (ih₃ h5c).1 _ (.app (UB.mkApps sas sfn) sa)
    rw [UBL.length sas] at hfn'
    exact ⟨r, .fix h₁ ef ea hfn' er, sr⟩
  | fixValue h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    have hf := cl_mkApps.mp (evalS_closed hcl hRc h₂ hc.1)
    refine sim_fun h₂ notCtor_fix (fun f' a' hf' ha' => ?_)
    obtain ⟨f'', ef, sf⟩ := (ih₁ hc.1).1 _ hf'
    obtain ⟨mfix', as', rfl, sd, sas⟩ := ub_fixApps_inv hp sf
    obtain ⟨a'', ea, sa⟩ := (ih₂ hc.2).1 _ ha'
    have hfx := hf.1
    simp only [closedn] at hfx
    obtain ⟨fn', hfn', -⟩ := cunfoldFix_ub sd hfx h₄
    exact ⟨_, .fixValue h₁ ef ea hfn' (by rw [← UBL.length sas]; exact h₅), .app (UB.mkApps sas (.fix sd)) sa⟩
  | fix' h₁ => cases h₁
  | delta h₁ h₂ h₃ ih =>
    intro _
    refine ⟨fun t' hs => ?_, rep_of_not rfl⟩
    rw [ub_const_inv hp hs]
    obtain ⟨cb', b', hl', hb', sb⟩ := hE.const _ _ _ h₁ h₂
    obtain ⟨r, er, sr⟩ := (ih (hcl _ _ _ h₁ h₂)).1 _ sb
    exact ⟨r, .delta hl' hb' er, sr⟩
  | proj h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    intro hc
    simp only [closedn] at hc
    have hdc := evalS_closed hcl hRc h₂ hc
    have hac := (cl_mkApps.mp hdc).2 _ (List.mem_of_getElem? h₅)
    refine ⟨fun t' hs => ?_, rep_of_not rfl⟩
    rcases ub_proj_inv hp hs with ⟨hi, d', rfl, hd'⟩ | ⟨nf, hi, h0, hd'⟩
    · obtain ⟨v'', ev, sv⟩ := (ih₁ hc).1 _ hd'
      obtain ⟨as', rfl, sas⟩ := ub_ctorApps_inv hp hi sv
      obtain ⟨a', ha', sa⟩ := sas.get h₅
      obtain ⟨r, er, sr⟩ := (ih₂ hac).1 _ sa
      exact ⟨r, .proj h₁ ev (by rw [hE.decl]; exact h₃) (by rw [← UBL.length sas]; exact h₄) ha' er, sr⟩
    · obtain ⟨v'', ev, sv⟩ := (ih₁ hc).1 _ hd'
      obtain ⟨-, cd, hcd, hcn⟩ := hT.decl _ _ _ hi
      rw [h₃] at hcd
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hcd
      subst hcd
      obtain ⟨-, -, a', ha', sa⟩ := ub_repApps_inv hp hi _ (by omega) sv
      rw [h0, Nat.add_zero, ha', Option.some.injEq] at h₅
      subst h₅
      rw [evalS_ctor_args rNatS_fixed rNatS_fixedC h₂ rfl _ (List.mem_of_getElem? ha') _ h₆]
      exact ⟨v'', ev, sa⟩
  | projProp h₁ h₂ h₃ ih₁ =>
    intro hc
    simp only [closedn] at hc
    refine ⟨fun t' hs => ?_, rep_of_not rfl⟩
    rcases ub_proj_inv hp hs with ⟨hi, d', rfl, hd'⟩ | ⟨nf, hi, -⟩
    · obtain ⟨v'', ev, sv⟩ := (ih₁ hc).1 _ hd'
      rw [ub_box_inv hp sv] at ev
      exact ⟨.box, .projProp h₁ ev (by rw [hE.prop]; exact h₃), .box⟩
    · exact absurd h₃ (hT.noProp hi)
  | @construct ind c mdecl idecl cdecl f xargs a a' h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    have hr : Rep T L' (.app f a) (.app (mkApps (.construct ind c []) xargs) a') := by
      intro i np nf as hi e hl
      cases as using List.reverseRecOn with
      | nil => cases e
      | append_singleton init x _ =>
        rw [mkApps_snoc'] at e
        cases e
        simp only [List.length_append, List.length_cons, List.length_nil] at hl
        obtain ⟨vs, ev, hvl, hk⟩ := (ih₁ hc.1).2 i np nf init hi rfl (by omega)
        obtain ⟨rfl, rfl, rfl⟩ := mkApps_ctor_inj ev
        refine ⟨xargs ++ List.cons a' List.nil, by rw [mkApps_snoc'], by simp [hvl], fun j y y' hj hy => ?_⟩
        rcases Nat.lt_or_ge j init.length with hlt | hge
        · rw [List.getElem?_append_left hlt] at hj
          rw [List.getElem?_append_left (by omega)]
          exact hk j y y' hj hy
        · rw [List.getElem?_append_right hge] at hj
          rw [List.getElem?_append_right (by omega), hvl]
          cases hj0 : j - init.length with
          | succ m => rw [hj0] at hj; simp at hj
          | zero =>
            rw [hj0] at hj
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
            subst hj
            exact ⟨a', rfl, (ih₂ hc.2).1 _ hy⟩
    refine ⟨fun t' hs => sim_app hr (fun f' b' hf' ha' => ?_) hs, hr⟩
    obtain ⟨f'', ef, sf⟩ := (ih₁ hc.1).1 _ hf'
    obtain ⟨a'', ea, sa⟩ := (ih₂ hc.2).1 _ ha'
    cases hi : T ind with
    | none =>
      obtain ⟨as', rfl, sas⟩ := ub_ctorApps_inv hp hi sf
      exact ⟨_, .construct h₁ (by rw [hE.ctor]; exact h₂) ef (by rw [← UBL.length sas]; exact h₄) ea,
        .app (UB.mkApps sas (.construct hi .nil)) sa⟩
    | some n =>
      obtain ⟨np, nf⟩ := n
      obtain ⟨rfl, hge⟩ := ub_repApps_ge hp hi xargs sf
      have := hT.ctor0 hi h₂
      omega
  | appCong h₁ h₂ =>
    have h₂' : shapeB L _ = false := h₂
    rw [evalS_shape h₁] at h₂'; cases h₂'
  | prim =>
    intro _
    refine ⟨fun t' hs => ?_, rep_of_not rfl⟩
    rw [ub_prim_inv hp hs]
    exact ⟨_, .prim, .prim _⟩
  | @atom t ha =>
    intro _
    cases t with
    | box => exact ⟨fun t' hs => by rw [ub_box_inv hp hs]; exact ⟨_, .atom rfl, .box⟩, rep_of_not rfl⟩
    | lambda na b =>
      refine ⟨fun t' hs => ?_, rep_of_not rfl⟩
      rcases ub_lambda_inv hp hs with ⟨b', rfl, sb, hl⟩ | ⟨rfl, he, hcl'⟩
      · exact ⟨_, .atom rfl, .lambda sb hl⟩
      · exact ⟨_, .atom rfl, .enc he hcl'⟩
    | fix ds i =>
      refine ⟨fun t' hs => ?_, rep_of_not rfl⟩
      obtain ⟨ds', rfl, sd⟩ := ub_fix_inv hp hs
      exact ⟨_, .atom rfl, .fix sd⟩
    | construct ind c args =>
      cases args with
      | nil =>
        refine ⟨fun t' hs => ?_, fun i np nf as hi e _ => ?_⟩
        · obtain ⟨rfl, hi⟩ := ub_ctor0_inv hp hs
          refine ⟨_, .atom ?_, .construct hi .nil⟩
          simp only [lbAtom, hE.ctor] at ha ⊢; exact ha
        · cases as using List.reverseRecOn with
          | nil => exact ⟨List.nil, e, rfl, fun j a a' hj => by simp at hj⟩
          | append_singleton init x _ => rw [mkApps_snoc'] at e; cases e
      | cons => simp [lbAtom] at ha
    | _ => simp [lbAtom] at ha
  | @axConst c ar g h₁ h₂ h₃ =>
    intro _
    refine ⟨fun t' hs => ?_, rep_of_not rfl⟩
    rw [ub_const_inv hp hs]
    exact ⟨_, .axConst (hE.ax.none h₁) h₂ h₃, .const c⟩
  | @axPartial f c vs ar g a v h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    have hr : Rep T L' (.app f a) (mkApps (.const c) (vs ++ [v])) := rep_of_fun h₁ notCtor_const
    refine ⟨fun t' hs => sim_app hr (fun f' a' hf' ha' => ?_) hs, hr⟩
    obtain ⟨f'', ef, sf⟩ := (ih₁ hc.1).1 _ hf'
    obtain ⟨vs', rfl, svs⟩ := ub_constApps_inv hp sf
    obtain ⟨a'', ea, sa⟩ := (ih₂ hc.2).1 _ ha'
    refine ⟨_, .axPartial ef (hE.ax.none h₂) h₃ (by rw [← UBL.length svs]; exact h₄) ea, ?_⟩
    rw [mkApps_snoc', mkApps_snoc']
    exact .app (UB.mkApps svs (.const c)) sa
  | @axFull f c vs ar g a v r h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    have hr : Rep T L' (.app f a) r := rep_of_fun h₁ notCtor_const
    refine ⟨fun t' hs => sim_app hr (fun f' a' hf' ha' => ?_) hs, hr⟩
    obtain ⟨f'', ef, sf⟩ := (ih₁ hc.1).1 _ hf'
    obtain ⟨vs', rfl, svs⟩ := ub_constApps_inv hp sf
    obtain ⟨a'', ea, sa⟩ := (ih₂ hc.2).1 _ ha'
    obtain ⟨op, xs, hxs, rfl⟩ := rNatS_res h₃ h₆
    have e := mapM_decS_ub hp hxs (svs.append (.cons sa .nil))
    exact ⟨_, .axFull ef (hE.ax.none h₂) h₃ (by rw [← UBL.length svs]; exact h₄) ea (by rw [e]; exact h₆), natRes_ub hT _⟩

/-- **The simulation.** -/
theorem ub_eval (hcl : BodiesClosed L) (hT : TysOK L T) (hE : EnvUB T L L') {t v : LBTerm}
    (h : LBEvalS RNatS defaultFlags L t v) (hc : closedn 0 t = true) {t' : LBTerm} (hs : UB T t t') :
    ∃ v', LBEvalS RNatS defaultFlags L' t' v' ∧ UB T v v' := (ub_eval_rep hcl hT hE h hc).1 _ hs

end Middle.Word
