import NaturalModel.Er.Gen.AccStep

/-!
# Applications

The arguments of a head, once as a list against the list of the walk (`args_exact`), once one by one for the arguments that a
head does not need (`args_over`). The arguments that are missing are added by `η` (`eta_ok`): the traversal infers the type of the
spine once, the walk again after each argument.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof EraseProof.OracleAgree EraseProof.TravFrame EraseProof.Steps
open NaturalModel.Struct3.Anon (an)

variable {decls : List ConstantInfo} {S : List At} {view : EnvView} {cfg : ErasureConfig} {Sc : Scp}

/-! ## Spines -/

theorem spine_foldl : ∀ (as : List Expr) (f : Expr), spine (as.foldl .app f) = ((spine f).1, (spine f).2 ++ as)
  | [], f => by simp
  | a :: as, f => by rw [List.foldl_cons, spine_foldl as]; simp [spine]

theorem spine_mk (c : Name) (us : List Level) (as : List Expr) : spine (mkAppN (.const c us) as.toArray) = (.const c us, as) := by
  rw [mkAppN_toArray, spine_foldl]; simp [spine]

theorem mkAppN_snoc₁ (f : Expr) (as : List Expr) (a : Expr) :
    mkAppN f (as ++ [a]).toArray = .app (mkAppN f as.toArray) a := by
  rw [mkAppN_toArray, mkAppN_toArray, List.foldl_append]; rfl

theorem mkAppN_append₁ (f : Expr) (as bs : List Expr) :
    mkAppN f (as ++ bs).toArray = mkAppN (mkAppN f as.toArray) bs.toArray := by
  rw [mkAppN_toArray, mkAppN_toArray, mkAppN_toArray, List.foldl_append]

/-- The spine of the walk is that of the traversal. -/
theorem spine_getApp : ∀ e : Expr, e.getAppFn = (spine e).1 ∧ spineArgs e = (spine e).2
  | .app f a => ⟨(spine_getApp f).1, by simp only [spineArgs, spine, (spine_getApp f).2]⟩
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const .. | .lam .. | .forallE .. | .letE .. | .lit _ | .mdata .. | .proj .. =>
    ⟨rfl, rfl⟩

/-- An application or a constant. -/
def IsApp : Expr → Prop
  | .app .. | .const .. => True
  | _ => False

theorem isApp_mk (c : Name) (us : List Level) (as : List Expr) : IsApp (mkAppN (.const c us) as.toArray) := by
  rcases List.eq_nil_or_concat as with rfl | ⟨bs, b, rfl⟩
  · trivial
  · rw [List.concat_eq_append, mkAppN_snoc₁]; trivial

theorem isApp_ren {π : FVarId → FVarId} {e : Expr} (h : IsApp e) : IsApp (ren π e) := by
  cases e <;> trivial

theorem visitsHead_ren {π : FVarId → FVarId} (e : Expr) : Src.visitsHead (ren π e) = Src.visitsHead e := by cases e <;> rfl

theorem visitsHead_isApp {e : Expr} (h : IsApp e) : Src.visitsHead e = false := by
  cases e <;> first | rfl | cases h

theorem headW_eq {lenv : GlobalDeclarations} {lps lps' : List Name} {p p' : List Bool} (e : Expr) :
    headW (wAt decls S lenv lps p) e = headW (sAt decls lps' p') e := by cases e <;> rfl

theorem headW_sAt {lps lps' : List Name} {p p' : List Bool} (e : Expr) :
    headW (sAt decls lps p) e = headW (sAt decls lps' p') e := by cases e <;> rfl

theorem src_spine {w : Wit} {f : Nat} {e : Expr} {as : List At} (he : IsApp (ren w.π e)) (h : SrcAt decls w (f + 1) false e as) :
    Src.spineS (sAt decls w.lps w.p) (srcOK (sAt decls w.lps w.p) f) w.L' w.k (ren w.π e) = .ok as := by
  unfold SrcAt srcOK Src.step at h
  obtain ⟨er, -, h⟩ := bind_ok h
  simp only [Bool.false_and] at h
  generalize ren w.π e = e' at h he ⊢
  cases e' <;> first | exact h | cases he

theorem walk_spine {lenv : GlobalDeclarations} {lps : List Name} {p : List Bool} {f : Nat} {ls : List Local} {xs : List Slot}
    {k : Nat} {e : Expr} {tb : LBTerm} (he : IsApp e) (hb : tb ≠ .box) :
    walk (wAt decls S lenv lps p) (f + 1) ls xs k e tb = walkSpine (wAt decls S lenv lps p) (walk (wAt decls S lenv lps p) f) ls xs k e tb := by
  cases e with
  | app g a => cases tb <;> first | rfl | exact absurd rfl hb
  | const c us => cases tb <;> first | rfl | exact absurd rfl hb
  | _ => cases he

/-- The head has all the arguments that it needs. -/
def Over (decls : List ConstantInfo) (e : Expr) : Prop :=
  headW (sAt decls .nil .nil) (spine e).1 = .other ∨ (headW (sAt decls .nil .nil) (spine e).1 ≠ .bad ∧
    (headW (sAt decls .nil .nil) (spine e).1).arity ≤ (spine e).2.length)

theorem Over.app {e : Expr} (h : Over decls e) (a : Expr) : Over decls (.app e a) := by
  unfold Over at h ⊢
  rcases h with h | ⟨h, h'⟩
  · exact .inl h
  · exact .inr ⟨h, Nat.le_trans h' (by simp [spine])⟩

theorem src_app {lps : List Name} {p : List Bool} {rec : Src.T} {ls : List Local} {k : Nat} {e a : Expr} {as : List At}
    (ho : Over decls e) (h : Src.spineS (sAt decls lps p) rec ls k (.app e a) = .ok as) :
    Src.app (sAt decls lps p) rec ls k (.app e a) = .ok as := by
  unfold Src.spineS at h
  have hl : (spine (.app e a)).2.length = (spine e).2.length + 1 := by simp [spine]
  rw [show (spine (.app e a)).1 = (spine e).1 from rfl, hl, headW_sAt (lps' := .nil) (p' := .nil)] at h
  unfold Over at ho
  generalize headW (sAt decls .nil .nil) (spine e).1 = hw at h ho
  cases hw <;> dsimp only at h <;>
    first
    | exact h
    | cases h
    | (have ho' := (ho.resolve_left nofun).2
       rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h
       exact h)

theorem walk_app {lenv : GlobalDeclarations} {lps : List Name} {p : List Bool} {rec : WalkT} {ls : List Local} {xs : List Slot}
    {k : Nat} {e a : Expr} {tb : LBTerm} (ho : Over decls e) :
    walkSpine (wAt decls S lenv lps p) rec ls xs k (.app e a) tb = walkApp (wAt decls S lenv lps p) rec ls xs k (.app e a) tb := by
  unfold walkSpine
  have hl : (spine (.app e a)).2.length = (spine e).2.length + 1 := by simp [spine]
  rw [show (spine (.app e a)).1 = (spine e).1 from rfl, hl, headW_eq (lps' := .nil) (p' := .nil)]
  unfold Over at ho
  generalize headW (sAt decls .nil .nil) (spine e).1 = hw at ho ⊢
  cases hw <;> dsimp only <;>
    first
    | rfl
    | exact absurd rfl (ho.resolve_left nofun).1
    | (have ho' := (ho.resolve_left nofun).2
       rw [ite_eq_right (by omega), ite_eq_right (by omega)])

/-- A spine of the model. -/
theorem node_spine {mem : List Name} {rec : Mod.T} {zs : List (Option FVarId)} {ls : List Local} {k : Nat} {e : Expr} (he : IsApp e) :
    Mod.node decls mem rec zs ls k e = Mod.spineS decls mem rec zs ls k e := by
  cases e <;> first | rfl | cases he

theorem mod_app {mem : List Name} {rec : Mod.T} {zs : List (Option FVarId)} {ls : List Local} {k : Nat} {e a : Expr}
    (ho : Over decls e) : Mod.spineS decls mem rec zs ls k (.app e a) = Mod.app rec zs ls k (.app e a) := by
  unfold Mod.spineS
  have hl : (spine (.app e a)).2.length = (spine e).2.length + 1 := by simp [spine]
  rw [show (spine (.app e a)).1 = (spine e).1 from rfl, hl]
  unfold Over at ho
  generalize headW (sAt decls .nil .nil) (spine e).1 = hw at ho ⊢
  cases hw <;> dsimp only <;>
    first
    | rfl
    | exact absurd rfl (ho.resolve_left nofun).1
    | (have ho' := (ho.resolve_left nofun).2
       rw [ite_eq_right (by omega), ite_eq_right (by omega)])

theorem over_ren {π : FVarId → FVarId} {e : Expr} (h : Over decls e) : Over decls (ren π e) := by
  unfold Over at h ⊢
  rw [spine_ren]
  have hh : headW (sAt decls .nil .nil) (ren π (spine e).1) = headW (sAt decls .nil .nil) (spine e).1 := by
    cases (spine e).1 <;> rfl
  rw [hh, List.length_map]
  exact h

/-! ## Runs over arguments -/

/-- A step of `visitAppArgs`. -/
abbrev argStep (g : Nat) : LBTerm → Expr → EraseT PureM LBTerm := fun e arg => do return LBTerm.app e (← visitExpr g arg)

theorem argStep_run {g : Nat} {e x : LBTerm} {a : Expr} {st st' : ErasureState} {tc : TravCtx} {pc : PureCtx} {ps ps' : PureState}
    (h : (argStep g e a).runPure st tc pc ps = .ok ((x, st'), ps')) :
    ∃ ta, x = .app e ta ∧ (visitExpr (m := PureM) g a).runPure st tc pc ps = .ok ((ta, st'), ps') := by
  unfold argStep at h
  rw [runPure_bind] at h
  obtain ⟨⟨⟨ta, st₁⟩, ps₁⟩, ha, h⟩ := OracleWhnf.ok_of_bind h
  cases h
  exact ⟨ta, rfl, ha⟩

theorem visitAppArgs_run {g : Nat} {e x : LBTerm} {args : List Expr} {st st' : ErasureState} {tc : TravCtx} {pc : PureCtx}
    {ps ps' : PureState} (h : (visitAppArgs (m := PureM) g e args.toArray).runPure st tc pc ps = .ok ((x, st'), ps')) :
    ∃ i, g = i + 1 ∧ (args.foldlM (argStep i) e).runPure st tc pc ps = .ok ((x, st'), ps') := by
  cases g with
  | zero => rw [visitAppArgs] at h; cases h
  | succ i =>
    rw [visitAppArgs, ← Array.foldlM_toList, List.toList_toArray] at h
    exact ⟨i, rfl, h⟩

theorem foldl_append_run {g : Nat} {e x : LBTerm} {as bs : List Expr} {st st' : ErasureState} {tc : TravCtx} {pc : PureCtx}
    {ps ps' : PureState} (h : ((as ++ bs).foldlM (argStep g) e).runPure st tc pc ps = .ok ((x, st'), ps')) :
    ∃ y st₁ ps₁, (as.foldlM (argStep g) e).runPure st tc pc ps = .ok ((y, st₁), ps₁) ∧
      (bs.foldlM (argStep g) y).runPure st₁ tc pc ps₁ = .ok ((x, st'), ps') := by
  rw [List.foldlM_append, runPure_bind] at h
  obtain ⟨⟨⟨y, st₁⟩, ps₁⟩, h1, h2⟩ := OracleWhnf.ok_of_bind h
  exact ⟨y, st₁, ps₁, h1, h2⟩

/-- One more argument than the head needs. -/
theorem app_step {g : Nat} (ih : VisitOK decls S view cfg g) (hSc : Scoped decls view cfg Sc) {w : Wit} {tc : TravCtx} (hp : AtPos cfg Sc w tc)
    {st st₁ st₂ : ErasureState} {N N₁ : Nat} {ps₂ : PureState} {e a : Expr} {t ta : LBTerm} (hw : w.OK N)
    (h : PRes decls S view cfg Sc st st₁ N N₁ w (Src.visitsHead e) e t) (ho : Over decls e) (ha : FVarsIn w.In a) (hc : ConstsIn Sc.all a)
    (hr : (visitExpr (m := PureM) g a).runPure st₁ tc ⟨decls, view⟩ ⟨N₁⟩ = .ok ((ta, st₂), ps₂)) :
    PRes decls S view cfg Sc st st₂ N ps₂.next w false (.app e a) (.app t ta) := by
  intro f as hs hin
  obtain ⟨f, er, rfl, -⟩ := src_false hs
  have hs := src_app (over_ren (π := w.π) ho) (src_spine (e := .app e a) True.intro hs)
  unfold Src.app at hs
  dsimp only at hs
  obtain ⟨u, hu, hs⟩ := bind_ok hs
  obtain ⟨as₁, hs1, hs⟩ := bind_ok hs
  obtain ⟨as₂, hs2, hs⟩ := bind_ok hs
  cases hs
  rw [visitsHead_ren] at hs1
  have R1 := h f as₁ hs1 hin.left
  have R2 := ih Sc hSc a hc (hw.mono R1.next) ha R1.inv hp hr f as₂ hs2 hin.right
  refine ⟨R1.toStepOK.trans R2.toStepOK, ⟨?_, fun y hy => ?_⟩, (R1.reg.mono R2.ext).append R2.reg, fun h0 lenv hl => ?_, ?_⟩
  · simp only [closedn, Bool.and_eq_true]
    exact ⟨R1.out.closed, R2.out.closed⟩
  · simp only [hasFVar, Bool.or_eq_true] at hy
    exact hy.elim (R1.out.fvs y) (R2.out.fvs y)
  · rw [closeAt_app, show ren w.π (.app e a) = .app (ren w.π e) (ren w.π a) from rfl,
      walk_spine (e := .app (ren w.π e) (ren w.π a)) True.intro (fun h => by cases h),
      walk_app (over_ren (π := w.π) ho)]
    show (WCtx.isData _ _ _ && walk _ f _ _ _ _ _ && walk _ f _ _ _ _ _) = true
    rw [show (wAt decls S lenv w.lps w.p).isData w.L' (.app (ren w.π e) (ren w.π a)) = true from need_ok hu,
      R1.acc h0 lenv (R2.ext.later.trans hl), R2.acc h0 lenv hl]
    rfl
  · unfold ModAt
    rw [closeAt_app, srcM_false, show ren w.π (.app e a) = .app (ren w.π e) (ren w.π a) from rfl,
      node_spine (e := .app (ren w.π e) (ren w.π a)) True.intro, mod_app (over_ren (π := w.π) ho)]
    show LBTerm.app (an (closeAt 0 w.scope t)) (an (closeAt 0 w.scope ta)) = .app _ _
    rw [visitsHead_ren, show an (closeAt 0 w.scope t) = _ from R1.mod, show an (closeAt 0 w.scope ta) = _ from R2.mod]

/-- **The arguments that the head does not need.** -/
theorem args_over {g : Nat} (ih : VisitOK decls S view cfg g) (hSc : Scoped decls view cfg Sc) {w : Wit} {tc : TravCtx} (hp : AtPos cfg Sc w tc)
    {st : ErasureState} {N : Nat} (hw : w.OK N) : ∀ (args : List Expr) {st₁ st₂ : ErasureState} {N₁ : Nat} {ps₂ : PureState}
      {e : Expr} {t t' : LBTerm}, PRes decls S view cfg Sc st st₁ N N₁ w (Src.visitsHead e) e t → Over decls e →
      (∀ a ∈ args, FVarsIn w.In a ∧ ConstsIn Sc.all a) →
      (args.foldlM (argStep g) t).runPure st₁ tc ⟨decls, view⟩ ⟨N₁⟩ = .ok ((t', st₂), ps₂) →
      PRes decls S view cfg Sc st st₂ N ps₂.next w (Src.visitsHead (mkAppN e args.toArray)) (mkAppN e args.toArray) t'
  | [], st₁, st₂, N₁, ps₂, e, t, t', h, _, _, hr => by cases hr; exact h
  | a :: args, st₁, st₂, N₁, ps₂, e, t, t', h, ho, ha, hr => by
    rw [List.foldlM_cons, runPure_bind] at hr
    obtain ⟨⟨⟨x, st₃⟩, ps₃⟩, hx, hr⟩ := OracleWhnf.ok_of_bind hr
    obtain ⟨ta, rfl, hy⟩ := argStep_run hx
    have h' := app_step ih hSc hp hw h ho (ha a (.head _)).1 (ha a (.head _)).2 hy
    have := args_over ih hSc hp hw args (e := .app e a) h' (ho.app a) (fun b hb => ha b (.tail _ hb)) hr
    rw [mkAppN_toArray] at this ⊢
    exact this

/-- **The arguments that the head needs.** -/
theorem args_exact {g : Nat} (ih : VisitOK decls S view cfg g) (hSc : Scoped decls view cfg Sc) {w : Wit} {tc : TravCtx} (hp : AtPos cfg Sc w tc)
    {f : Nat} : ∀ (args : List Expr) {st st' : ErasureState} {N : Nat} {ps' : PureState} {t t' : LBTerm} {as : List At},
      w.OK N → StOK decls S view cfg st → (∀ a ∈ args, FVarsIn w.In a ∧ ConstsIn Sc.all a) →
      (args.foldlM (argStep g) t).runPure st tc ⟨decls, view⟩ ⟨N⟩ = .ok ((t', st'), ps') →
      Src.args (srcOK (sAt decls w.lps w.p) f) w.L' w.k (args.map (ren w.π)) = .ok as → InS decls S as →
      ∃ ts, t' = mkApps t ts ∧ StepOK decls S view cfg Sc st st' N ps'.next ∧ (∀ x ∈ ts, OutOK w x) ∧ Reg Sc.mem st' as ∧
        (w.self = .nil → ∀ lenv, Later st'.gdecls lenv → walkArgs (walk (wAt decls S lenv w.lps w.p) f) w.L' w.slots w.k
          (args.map (ren w.π)) (ts.map (closeAt 0 w.zs)) = true) ∧
        (ts.map (closeAt 0 w.scope)).map an = (args.map (ren w.π)).map (srcM decls w.mem f true w.zsM w.L' w.k)
  | [], st, st', N, ps', t, t', as, hw, hst, _, hr, hs, _ => by
    cases hr; cases hs
    exact ⟨.nil, rfl, .refl hst _, nofun, .nil, fun _ _ _ => rfl, rfl⟩
  | a :: args, st, st', N, ps', t, t', as, hw, hst, ha, hr, hs, hin => by
    rw [List.foldlM_cons, runPure_bind] at hr
    obtain ⟨⟨⟨x, st₃⟩, ps₃⟩, hx, hr⟩ := OracleWhnf.ok_of_bind hr
    obtain ⟨ta, rfl, hy⟩ := argStep_run hx
    rw [List.map_cons, Src.args] at hs
    obtain ⟨as₁, hs1, hs⟩ := bind_ok hs
    obtain ⟨as₂, hs2, hs⟩ := bind_ok hs
    cases hs
    have R := ih Sc hSc a (ha a (.head _)).2 hw (ha a (.head _)).1 hst hp hy f as₁ hs1 hin.left
    obtain ⟨ts, rfl, h1, h2, h3, h4, h5⟩ := args_exact ih hSc hp args (hw.mono R.next) R.inv (fun b hb => ha b (.tail _ hb)) hr hs2 hin.right
    refine ⟨ta :: ts, rfl, R.toStepOK.trans h1, fun x hx => ?_, (R.reg.mono h1.ext).append h3, fun h0 lenv hl => ?_, by
      simp only [List.map_cons, h5]; rw [show an (closeAt 0 w.scope ta) = _ from R.mod]⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact R.out
      · exact h2 x hx
    · simp only [List.map_cons, walkArgs, Bool.and_eq_true]
      exact ⟨R.acc h0 lenv (h1.ext.later.trans hl), h4 h0 lenv hl⟩

theorem OutOK.mkApps {w : Wit} : ∀ (ts : List LBTerm) {t : LBTerm}, OutOK w t → (∀ x ∈ ts, OutOK w x) → OutOK w (mkApps t ts)
  | [], _, h, _ => h
  | a :: ts, t, h, h' => by
    refine OutOK.mkApps ts (t := .app t a) ⟨?_, fun y hy => ?_⟩ fun x hx => h' x (.tail _ hx)
    · simp only [closedn, Bool.and_eq_true]
      exact ⟨h.closed, (h' a (.head _)).closed⟩
    · simp only [hasFVar, Bool.or_eq_true] at hy
      exact hy.elim (h.fvs y) ((h' a (.head _)).fvs y)

/-! ## Missing arguments -/

/-- What the continuation of `withAppEtaToMinArity` gives, if the head `c` has at least `ar` arguments. -/
def KontOK (decls : List ConstantInfo) (S : List At) (view : EnvView) (cfg : ErasureConfig) (Sc : Scp) (ar : Nat) (c : Name)
    (us : List Level) (k : Expr → Array Expr → EraseT PureM LBTerm) : Prop :=
  ∀ as : List Expr, ar ≤ as.length → (∀ a ∈ as, ConstsIn Sc.all a) →
    NodeOK decls S view cfg Sc (k (.const c us) as.toArray) false (mkAppN (.const c us) as.toArray)

/-- The same, for runs that start in a state with `Q`. -/
def KontAt (decls : List ConstantInfo) (S : List At) (view : EnvView) (cfg : ErasureConfig) (Sc : Scp)
    (Q : ErasureState → Prop) (ar : Nat) (c : Name) (us : List Level) (k : Expr → Array Expr → EraseT PureM LBTerm) : Prop :=
  ∀ as : List Expr, ar ≤ as.length → (∀ a ∈ as, ConstsIn Sc.all a) →
    ∀ {w : Wit} {N : Nat} {st st' : ErasureState} {tc : TravCtx} {ps' : PureState} {t : LBTerm}, Q st →
      w.OK N → FVarsIn w.In (mkAppN (.const c us) as.toArray) → StOK decls S view cfg st → AtPos cfg Sc w tc →
      (k (.const c us) as.toArray).runPure st tc ⟨decls, view⟩ ⟨N⟩ = .ok ((t, st'), ps') →
      PRes decls S view cfg Sc st st' N ps'.next w false (mkAppN (.const c us) as.toArray) t

theorem fvarsIn_mk {P : FVarId → Prop} {c : Name} {us : List Level} {as : List Expr} :
    FVarsIn P (mkAppN (.const c us) as.toArray) ↔ ∀ a ∈ as, FVarsIn P a := by
  rw [mkAppN_toArray]
  have key : ∀ (as : List Expr) (f : Expr), FVarsIn P (as.foldl .app f) ↔ FVarsIn P f ∧ ∀ a ∈ as, FVarsIn P a := by
    intro as
    induction as with
    | nil => intro f; simp
    | cons a as ih =>
      intro f
      rw [List.foldl_cons, ih]
      simp only [List.mem_cons, forall_eq_or_imp]
      exact and_assoc
  rw [key]
  exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

theorem constsIn_mk {P : Name → Prop} {c : Name} {us : List Level} {as : List Expr} :
    ConstsIn P (mkAppN (.const c us) as.toArray) ↔ P c ∧ ∀ a ∈ as, ConstsIn P a := by
  rw [mkAppN_toArray]
  have key : ∀ (as : List Expr) (f : Expr), ConstsIn P (as.foldl .app f) ↔ ConstsIn P f ∧ ∀ a ∈ as, ConstsIn P a := by
    intro as
    induction as with
    | nil => intro f; simp
    | cons a as ih =>
      intro f
      rw [List.foldl_cons, ih]
      simp only [List.mem_cons, forall_eq_or_imp]
      exact and_assoc
  exact key as _

theorem map_ok {α β ε : Type} {x : Except ε α} {g : α → β} {b : β} (h : x.map g = .ok b) : ∃ a, x = .ok a ∧ b = g a := by
  cases x with
  | error _ => cases h
  | «ok» a => cases h; exact ⟨a, rfl, rfl⟩

theorem ren_forallE_inv {π : FVarId → FVarId} {W A B : Expr} {x : Name} {bi : BinderInfo} (h : Expr.forallE x A B bi = ren π W) :
    ∃ A' B', W = .forallE x A' B' bi ∧ A = ren π A' ∧ B = ren π B' := by
  cases W <;> simp only [ren, Expr.forallE.injEq, reduceCtorEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem eta_go (hS : Setting decls S view cfg) {ar : Nat} {c : Name} {us : List Level} {k : Expr → Array Expr → EraseT PureM LBTerm}
    {Q : ErasureState → Prop} (hk : KontAt decls S view cfg Sc Q ar c us k) {h : HeadW}
    (hh : headW (sAt decls .nil .nil) (.const c us) = h) (hb : h ≠ .bad) (ho : h ≠ .other) (har : h.arity = ar) :
    ∀ (fuel : Nat) {T : Expr} {as : List Expr} {w : Wit} {N : Nat} {st st' : ErasureState} {tc : TravCtx} {ps' : PureState} {t : LBTerm},
      Q st → w.OK N → (∀ a ∈ as, FVarsIn w.In a ∧ ConstsIn Sc.all a) → StOK decls S view cfg st → AtPos cfg Sc w tc →
      (∀ U, Pure.inferType ⟨decls⟩ oracleFuel w.L .nil (mkAppN (.const c us) as.toArray) = .ok U → U = T) →
      (withAppEtaToMinArity.go (m := PureM) ar k fuel T (.const c us) as.toArray).runPure st tc ⟨decls, view⟩ ⟨N⟩ =
        .ok ((t, st'), ps') →
      PRes decls S view cfg Sc st st' N ps'.next w false (mkAppN (.const c us) as.toArray) t
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr => by rw [withAppEtaToMinArity.go] at hr; cases hr
  | fuel + 1, T, as, w, N, st, st', tc, ps', t, hQ, hw, ha, hst, hp, hT, hr => by
    rw [withAppEtaToMinArity.go] at hr
    by_cases hlen : ar ≤ as.length
    · rw [ite_eq_left (show as.toArray.size ≥ ar by simpa using hlen)] at hr
      exact hk as hlen (fun a h => (ha a h).2) hQ hw (fvarsIn_mk.2 fun a h => (ha a h).1) hst hp hr
    rw [ite_eq_right (show ¬ as.toArray.size ≥ ar by simpa using hlen)] at hr
    obtain ⟨y, D, C, bi, hTW, hr⟩ := StepsCasesCase.forallMonocular_inv hr
    rw [runPure_bind] at hr
    obtain ⟨⟨⟨r₀, st₁⟩, ps₁⟩, hgo, hr⟩ := OracleWhnf.ok_of_bind hr
    dsimp only at hr
    rw [mkLambda_run (l := ⟨pureFVar N, y, D, none⟩) rfl rfl] at hr
    cases hr
    rw [List.push_toArray] at hgo
    obtain ⟨tc', hp', hgo⟩ : ∃ tc', AtPos cfg Sc (w.push N y D none) tc' ∧
        (withAppEtaToMinArity.go (m := PureM) ar k fuel (C.instantiate1' (.fvar (fv N))) (.const c us)
          (as ++ [Expr.fvar (fv N)]).toArray).runPure st tc' ⟨decls, view⟩ ⟨N + 1⟩ = .ok ((r₀, st'), ps') := by
      refine ⟨_, ?_, hgo⟩
      exact ⟨hp.cfg, hp.fix, by simp only [Wit.push, hp.locals]; rfl, hp.mem⟩
    have he : FVarsIn w.In (mkAppN (.const c us) as.toArray) := fvarsIn_mk.2 fun a h => (ha a h).1
    generalize hE : mkAppN (.const c us) as.toArray = E at hT he ⊢
    intro f as' hs hin
    obtain ⟨f, er, rfl, -⟩ := src_false hs
    have happ : IsApp (ren w.π E) := isApp_ren (by rw [← hE]; exact isApp_mk _ _ _)
    have hsp : spine (ren w.π E) = (.const c us, as.map (ren w.π)) := by rw [spine_ren, ← hE, spine_mk]; rfl
    have hs := src_spine happ hs
    -- the walk through the source adds an argument
    have hs : Src.eta (sAt decls w.lps w.p) (srcOK (sAt decls w.lps w.p) f) w.L' w.k (ren w.π E) = .ok as' := by
      unfold Src.spineS at hs
      rw [hsp] at hs
      dsimp only at hs
      rw [headW_sAt (lps' := .nil) (p' := .nil), hh, List.length_map] at hs
      cases h <;> first | exact absurd rfl hb | exact absurd rfl ho | (dsimp only at hs; rw [ite_eq_left (by omega)] at hs; exact hs)
    unfold Src.eta at hs
    dsimp only at hs
    split at hs
    case h_2 => cases hs
    rename_i T' hT'
    split at hs
    case h_2 => cases hs
    rename_i x' A' B' bi' hW'
    rw [infer_ren hS hw he] at hT'
    obtain ⟨U, hU, rfl⟩ := map_ok hT'
    obtain rfl := hT U hU
    have hUfv := infer_fv hS hw he hU
    rw [nf_ren hS hw hUfv] at hW'
    obtain ⟨W, hW, hWe⟩ := map_ok hW'
    obtain ⟨A₁, B₁, rfl, rfl, rfl⟩ := ren_forallE_inv hWe
    have hWfv := nf_fv hS hw hUfv hW
    have hyD : y = x' ∧ D = A₁ ∧ C = B₁ := by
      rcases hTW with rfl | hTW
      · have := whnf_forallE hW
        cases this; exact ⟨rfl, rfl, rfl⟩
      · rw [hp.locals] at hTW
        rw [show Pure.whnf ⟨decls⟩ oracleFuel w.L U = _ from hW] at hTW
        cases hTW; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := hyD
    have hsnoc : mkAppN (.const c us) (as ++ [Expr.fvar (fv N)]).toArray = .app E (.fvar (fv N)) := by rw [mkAppN_snoc₁, hE]
    have hpush := hw.push y (A := D) (v := none) hWfv.1 (by nofun)
    have hren : ren (w.push N y D none).π (.app E (.fvar (fv N))) = .app (ren w.π E) (.fvar (fv w.k)) := by
      rw [show ∀ π, ren π (.app E (.fvar (fv N))) = .app (ren π E) (ren π (.fvar (fv N))) from fun _ => rfl, Wit.ren_new,
        Wit.ren_push hw he]
    have R := eta_go hS hk hh hb ho har fuel (T := C.instantiate1' (.fvar (fv N))) (as := as ++ [.fvar (fv N)]) (w := w.push N y D none)
      hQ hpush (fun a h => by
        rcases List.mem_append.1 h with h | h
        · exact ⟨Wit.fvarsIn_push (ha a h).1, (ha a h).2⟩
        · rw [List.mem_singleton] at h; subst h
          exact ⟨Wit.push_In.2 (.inl rfl), trivial⟩) hst
      hp'
      (fun U' h => by
        rw [hsnoc] at h
        obtain ⟨U₁, x₁, A₂, B₂, bi₂, h1, h2, rfl⟩ := inferType_app h
        rw [infer_push hS hw he, hU] at h1
        cases h1
        rw [nf_push hS hw hUfv, hW] at h2
        cases h2; rfl) hgo f as' (by rw [hsnoc]; unfold SrcAt; rw [hren]; exact hs) hin
    refine ⟨⟨R.inv, R.ext, by have := R.next; omega⟩, ⟨R.out.abs.1, R.out.abs.2⟩, R.reg, fun h0 lenv hl => ?_, ?_⟩
    swap
    · have hmod := R.mod
      unfold ModAt at hmod ⊢
      rw [hsnoc, hren, Wit.zsM_push hw] at hmod
      rw [closeAt_lambda, srcM_false, node_spine happ]
      show LBTerm.lambda .anon (an (closeAt 0 (w.push N y D none).scope r₀)) = _
      rw [hmod]
      have key : Mod.eta decls (srcM decls w.mem f) w.zsM w.L' w.k (ren w.π E) = .lambda .anon (srcM decls w.mem f false
          (some (fv w.k) :: w.zsM) (⟨fv w.k, y, ren w.π D, none⟩ :: w.L') (w.k + 1) (.app (ren w.π E) (.fvar (fv w.k)))) := by
        unfold Mod.eta
        rw [infer_ren hS hw he, hU]
        dsimp only [Except.map]
        rw [nf_ren hS hw hUfv, hW]
        rfl
      unfold Mod.spineS
      rw [hsp]
      dsimp only
      rw [hh, List.length_map]
      cases h <;> first | exact absurd rfl hb | exact absurd rfl ho | (dsimp only; rw [ite_eq_left (by omega)]; exact key.symm)
    have hacc := R.acc h0 lenv hl
    rw [hsnoc, hren, Wit.slots_push hw] at hacc
    rw [closeAt_lambda, walk_spine happ (fun h => by cases h)]
    unfold walkSpine
    rw [hsp]
    dsimp only
    rw [headW_eq (lps' := .nil) (p' := .nil), hh, List.length_map]
    have key : walkEta (wAt decls S lenv w.lps w.p) (walk (wAt decls S lenv w.lps w.p) f) w.L' w.slots w.k (ren w.π E)
        (.lambda (binderNameOf y) (closeAt (0 + 1) w.zs (_root_.abstract (fv N) r₀))) = true := by
      unfold walkEta
      dsimp only
      rw [infer_ren hS hw he, hU]
      dsimp only [Except.map]
      rw [nf_ren hS hw hUfv, hW]
      exact hacc
    cases h <;> first | exact absurd rfl hb | exact absurd rfl ho | (dsimp only; rw [ite_eq_left (by omega)]; exact key)

/-- **A head with at least `ar` arguments after `η`.** -/
theorem eta_at (hS : Setting decls S view cfg) {ar : Nat} {c : Name} {us : List Level} {k : Expr → Array Expr → EraseT PureM LBTerm}
    {Q : ErasureState → Prop} (hk : KontAt decls S view cfg Sc Q ar c us k) {h : HeadW}
    (hh : headW (sAt decls .nil .nil) (.const c us) = h) (hb : h ≠ .bad) (ho : h ≠ .other) (har : h.arity = ar) {as : List Expr}
    (hc : ∀ a ∈ as, ConstsIn Sc.all a) {fuel : Nat} {w : Wit} {N : Nat} {st st' : ErasureState} {tc : TravCtx} {ps' : PureState}
    {t : LBTerm} (hQ : Q st) (hw : w.OK N) (he : FVarsIn w.In (mkAppN (.const c us) as.toArray)) (hst : StOK decls S view cfg st)
    (hp : AtPos cfg Sc w tc) (hr : (withAppEtaToMinArity (m := PureM) fuel (mkAppN (.const c us) as.toArray) ar k).runPure st tc
      ⟨decls, view⟩ ⟨N⟩ = .ok ((t, st'), ps')) :
    PRes decls S view cfg Sc st st' N ps'.next w false (mkAppN (.const c us) as.toArray) t := by
  unfold withAppEtaToMinArity at hr
  rw [runPure_read_bind, runPure_read_bind, runPure_bind, inferType_runPure] at hr
  obtain ⟨⟨⟨T, st₁⟩, ps₁⟩, hT, hr⟩ := OracleWhnf.ok_of_bind hr
  obtain ⟨T, hT₀, hx⟩ := map_ok hT
  clear hT
  cases hx
  dsimp only at hr
  have hsp := spine_mk c us as
  rw [withApp_eq, ← Array.toArray_toList (xs := Expr.withApp _ _), withApp_toList, (spine_getApp _).1, (spine_getApp _).2, hsp] at hr
  refine eta_go hS hk hh hb ho har fuel hQ hw (fun a h => ⟨fvarsIn_mk.1 he a h, hc a h⟩) hst hp (fun U hU => ?_) hr
  rw [hp.locals] at hT₀
  rw [show Pure.inferType ⟨decls⟩ oracleFuel w.L .nil _ = _ from hT₀] at hU
  cases hU; rfl

theorem eta_ok (hS : Setting decls S view cfg) {ar : Nat} {c : Name} {us : List Level} {k : Expr → Array Expr → EraseT PureM LBTerm}
    (hk : KontOK decls S view cfg Sc ar c us k) {h : HeadW} (hh : headW (sAt decls .nil .nil) (.const c us) = h) (hb : h ≠ .bad)
    (ho : h ≠ .other) (har : h.arity = ar) {as : List Expr} (hc : ∀ a ∈ as, ConstsIn Sc.all a) {fuel : Nat} :
    NodeOK decls S view cfg Sc (withAppEtaToMinArity (m := PureM) fuel (mkAppN (.const c us) as.toArray) ar k) false
      (mkAppN (.const c us) as.toArray) := fun hw he hst hp hr =>
  eta_at hS (Q := fun _ => True) (fun as h1 h2 {_ _ _ _ _ _ _} _ => hk as h1 h2) hh hb ho har hc trivial hw he hst hp hr

end NaturalModel.E4.Gen
