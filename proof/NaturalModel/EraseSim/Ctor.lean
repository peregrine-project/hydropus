import NaturalModel.EraseSim.Env
import MetaleanExt.Compat.Typing.Inversion
import EraseProof.Bridge.Proj
import Mathlib.Data.List.OfFn

/-!
# The constructor case of the term lemma

`ErasesSimOpen.ctor` for programs whose constructors have no parameters (`hnp`), given that the
erasure parameter `Ep.ctor` is related to the pipeline's `construct` encoding field by field,
through the field order `order` of the name table (`CtorEnc`, a hypothesis on `Ep` only, not on
terms). Constructor parameters are excluded because the pipeline keeps them as arguments of
`construct` and `erG` drops them.
-/

namespace NaturalModel.EraseSim

open Lean EraseProof NaturalModel.Asm NaturalModel.SetModel.Real

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {n : Nat}
  {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}

/-- `TrM.ctor_inv` for spines with extra arguments. -/
theorem trM_ctor_inv' {C : Name} {us : List Level} {as : List Expr}
    {t : Metalean.Expr ζ lps.length n} {ι : Metalean.IndSig}
    {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts} {k : Fin (ι.nctors s)}
    {order : List Nat} (hB : B C = some (.ctor η s k order))
    (hlen : ι.nparams + ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields) ≤ as.length)
    (h : TrM E B lps Γ Δ (mkAppN (.const C us) as.toArray) t) :
    ∃ (ls : Fin ι.nlevels → Metalean.Level lps.length)
      (ps : Fin ι.nparams → Metalean.Expr ζ lps.length n)
      (fds : Fin (ι.ctors s k).nfields → Metalean.Expr ζ lps.length n)
      (recFds : Fin (ι.ctors s k).nrecFields → Metalean.Expr ζ lps.length n)
      (fs rest : List (Metalean.Expr ζ lps.length n)),
      t = (Metalean.Expr.ctor η s k ls ps fds recFds).appList rest ∧
      fs.length = (ι.ctors s k).nfields + (ι.ctors s k).nrecFields ∧
      as.length = (List.ofFn ps ++ fs ++ rest).length ∧
      (∀ (i : Nat) a a', as[i]? = some a → (List.ofFn ps ++ fs ++ rest)[i]? = some a' →
        TrM E B lps Γ Δ a a') ∧
      (∀ o : Fin ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields),
        ∃ j a, order[o.val]? = some j ∧ fs[j]? = some a ∧ Fin.append fds recFds o = a) := by
  rw [mkAppN_eq_foldl] at h
  generalize hm : as.foldl Expr.app (Expr.const C us) = m at h
  have hfn : m.getAppFn = .const C us := by rw [← hm, foldl_app_getAppFn]; rfl
  cases h with
  | bvar | fvar | sort | lam | forallE | letE | mdata | lit | projStruct | projProof =>
    cases hfn
  | const hc =>
    cases hfn
    rw [hB] at hc
    cases hc
  | app hns =>
    exact absurd ⟨C, us, _, hfn, hB, rfl⟩ hns
  | @special c us' _ _ _ as₂ as' b _ hb _ hl hargs hsat =>
    rw [mkAppN_eq_foldl] at hm
    obtain ⟨rfl, rfl, rfl⟩ := foldl_app_const_inj hm
    rw [hB] at hb
    cases hb
    cases hsat with
    | ctorEta _ hlt => omega
    | ctorSat ps fs rest fds recFds _ hfs _ hperm =>
      exact ⟨_, ps, fds, recFds, fs, rest, rfl, hfs, hl, hargs, hperm⟩

theorem erG_appList (Ep : ErParams ζ) :
    ∀ (rest : List (Metalean.Expr ζ lps.length n)) (t : Metalean.Expr ζ lps.length n),
      erG Ep (t.appList rest) = mkApps (erG Ep t) (rest.map (erG Ep))
  | [], _ => rfl
  | a :: rest, t => by
    rw [Metalean.Expr.appList_cons, erG_appList Ep rest]
    rfl

theorem es_mkApps_append : ∀ (f : LBTerm) (l₁ l₂ : List LBTerm),
    mkApps f (l₁ ++ l₂) = mkApps (mkApps f l₁) l₂
  | _, [], _ => rfl
  | f, a :: l₁, l₂ => es_mkApps_append (.app f a) l₁ l₂

theorem coreOK_mkApps_args : ∀ {h : LBTerm} {l : List LBTerm},
    coreOK (mkApps h l) = true → ∀ x ∈ l, coreOK x = true
  | _, [], _ => fun x hx => by cases hx
  | h, a :: l, hc => by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have := coreOK_mkApps_head (h := .app h x) (l := l) hc
      simp only [coreOK, Bool.and_eq_true] at this
      exact this.2
    · exact coreOK_mkApps_args (h := .app h a) hc x hx

theorem deps_mkApps_head {σ : EvalEnv} {lenv : GlobalDeclarations} :
    ∀ {h : LBTerm} {l : List LBTerm}, ErasesDeps E B σ lenv (mkApps h l) → ErasesDeps E B σ lenv h
  | _, [], hd => hd
  | h, a :: l, hd => by
    have := deps_mkApps_head (h := .app h a) (l := l) hd
    cases this with
    | app hf _ => exact hf

theorem deps_mkApps_args {σ : EvalEnv} {lenv : GlobalDeclarations} :
    ∀ {h : LBTerm} {l : List LBTerm}, ErasesDeps E B σ lenv (mkApps h l) →
      ∀ x ∈ l, ErasesDeps E B σ lenv x
  | _, [], _ => fun x hx => by cases hx
  | h, a :: l, hd => by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have := deps_mkApps_head (h := .app h x) (l := l) hd
      cases this with
      | app _ ha => exact ha
    · exact deps_mkApps_args (h := .app h a) hd x hx

theorem forall₂_of_getElem? {R : LBTerm → LBTerm → Prop} :
    ∀ {l₁ l₂ : List LBTerm}, l₁.length = l₂.length →
      (∀ (i : Nat) a b, l₁[i]? = some a → l₂[i]? = some b → R a b) → List.Forall₂ R l₁ l₂
  | [], [], _, _ => .nil
  | a :: l₁, b :: l₂, hl, h =>
    .cons (h 0 a b rfl rfl)
      (forall₂_of_getElem? (by simpa using hl) fun i x y hx hy => h (i + 1) x y hx hy)

theorem es_exists_getElem? {α : Type} {l : List α} {i : Nat} (h : i < l.length) :
    ∃ x, l[i]? = some x := ⟨l[i], List.getElem?_eq_getElem h⟩

/-- The erasure parameters of constructors agree with the pipeline's `construct` encoding: the
parameters of the pipeline's spine are `□`, and the `j`-th Lean field (`order[o] = j` for the
`o`-th Metalean field) is related to the `o`-th argument of `Ep.ctor`. -/
def CtorEnc (B : Binds ζ) (σ : EvalEnv) (lenv : GlobalDeclarations) (Ep : ErParams ζ) : Prop :=
  ∀ (C : Name) (cv : ConstructorVal) {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (k : Fin (ι.nctors s)) (order : List Nat) (iid : InductiveId),
    findDecl σ.decls C = some (.ctorInfo cv) → B C = some (.ctor η s k order) →
    IndIdOf σ cv.induct = some iid → ∀ (as' ws : List LBTerm),
    as'.length = cv.numParams + ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields) →
    (∀ x ∈ as'.take cv.numParams, x = .box) →
    ws.length = (ι.ctors s k).nfields + (ι.ctors s k).nrecFields →
    (∀ (o j : Nat), o < (ι.ctors s k).nfields + (ι.ctors s k).nrecFields → order[o]? = some j →
      ∃ a w, as'[cv.numParams + j]? = some a ∧ ws[o]? = some w ∧ ErRel lenv a w) →
    ErRel lenv (mkApps (.construct iid cv.cidx List.nil) as') (Ep.ctor η s.val k.val ws)

/-- **The constructor case** (`ErasesSimOpen.ctor`). -/
theorem ctor_field {P : List ConstantInfo} {σ : EvalEnv} {lenv : GlobalDeclarations}
    {Ep : ErParams ζ} (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (hnpI : ∀ C cv iid, findDecl σ.decls C = some (.ctorInfo cv) → IndIdOf σ cv.induct = some iid →
      npOf lenv iid = cv.numParams)
    (henc : CtorEnc B σ lenv Ep) :
    ∀ {n : Nat} {Γ Γ' : Metalean.Ctx ζ lps.length 0 n} {c : Name} {us : List Level}
    {as : List Expr} {as' : List LBTerm} {cv : ConstructorVal} {iid : InductiveId}
    {t : Metalean.Expr ζ lps.length n},
    findDecl σ.decls c = some (.ctorInfo cv) → ¬ PropInductive E B cv.induct →
    IndIdOf σ cv.induct = some iid → cv.numParams + cv.numFields ≤ as.length →
    as.length = as'.length →
    (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → Erases E B lps σ Γ (lamCtx n) a a') →
    (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → ErasesDeps E B σ lenv a' →
      PB lenv a' → ∀ Γ'' ta,
      TrM E B lps Γ'' (lamCtx n) a ta → coreOK a' = true → ErRel lenv a' (erG Ep ta)) →
    ErasesDeps E B σ lenv (mkApps (.construct iid cv.cidx List.nil) as') →
    PB lenv (mkApps (.construct iid cv.cidx List.nil) as') →
    TrM E B lps Γ' (lamCtx n) (mkAppN (.const c us) as.toArray) t →
    coreOK (mkApps (.construct iid cv.cidx List.nil) as') = true →
    ErRel lenv (mkApps (.construct iid cv.cidx List.nil) as') (erG Ep t) := by
  intro n Γ Γ' c us as as' cv iid t h₁ _ h₃ h₄ h₅ _ ih hdd hpb ht hc
  obtain ⟨ι, η, s, k, order, hB, -, hnpar, hnf, -, -⟩ :=
    henv.lookup_ctor (Extend.findDecl_sub hsub h₁)
  obtain ⟨ls, ps, fds, recFds, fs, rest, rfl, hfs, hl, hargs, hperm⟩ :=
    trM_ctor_inv' hB (by omega) ht
  obtain ⟨hpar, hpargs⟩ := hpb.spine_inv
  rw [hnpI c cv iid h₁ h₃] at hpar
  have hps : (List.ofFn ps).length = cv.numParams := by simp [hnpar]
  have hca := coreOK_mkApps_args hc
  rw [erG_appList]
  set np := cv.numParams with hnp
  set m := (ι.ctors s k).nfields + (ι.ctors s k).nrecFields with hm
  have hlen : as'.length = np + m + rest.length := by
    rw [← h₅, hl, List.length_append, List.length_append, hfs, hps]
  rw [← List.take_append_drop (np + m) as', es_mkApps_append]
  refine errel_mkApps ?_ ?_
  · -- extra arguments
    refine forall₂_of_getElem? (by simp [hlen]) fun i a b ha hb => ?_
    rw [List.getElem?_drop] at ha
    rw [List.getElem?_map] at hb
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨x, hx⟩ : ∃ x, as[np + m + i]? = some x :=
      es_exists_getElem? (by rw [h₅]; exact (List.getElem?_eq_some_iff.mp ha).1)
    have hma := List.mem_of_getElem? ha
    refine ih (np + m + i) x a hx ha (deps_mkApps_args hdd a hma) (hpargs a hma) _ _
      (hargs (np + m + i) x r hx ?_) (hca a hma)
    rw [List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_right
      (by omega)]
    have : np + m + i - (List.ofFn ps).length - fs.length = i := by rw [hps, hfs]; omega
    rw [this]
    exact hr
  · -- the constructor's parameters and fields
    have hws : (List.ofFn (fun f => erCoreG Ep (znG (fds f))) ++
        List.ofFn (fun f => erCoreG Ep (znG (recFds f)))) =
        List.ofFn (fun o => erG Ep (Fin.append fds recFds o)) := by
      rw [← List.ofFn_fin_append]
      congr 1
      funext o
      refine Fin.addCases (fun i => ?_) (fun i => ?_) o <;> simp [erG]
    show ErRel lenv _ (Ep.ctor η s.val k.val (List.ofFn (fun f => erCoreG Ep (znG (fds f))) ++
        List.ofFn (fun f => erCoreG Ep (znG (recFds f)))))
    rw [hws]
    refine henc c cv η s k order iid h₁ hB h₃ _ _ (by simp only [List.length_take, hlen]; omega)
      (fun x hx => hpar x ?_) (by simp) ?_
    · rw [List.take_take] at hx
      exact (List.take_subset_take_left _ (by omega)) hx
    intro o j ho hj
    obtain ⟨j', a, hj', hfa, hap⟩ := hperm ⟨o, ho⟩
    rw [hj] at hj'
    cases hj'
    have hjm : j < m := by
      have := (List.getElem?_eq_some_iff.mp hfa).1
      omega
    obtain ⟨x, hx⟩ : ∃ x, as[np + j]? = some x := es_exists_getElem? (by omega)
    obtain ⟨y, hy⟩ : ∃ y, as'[np + j]? = some y := es_exists_getElem? (by omega)
    refine ⟨y, erG Ep a, by rw [List.getElem?_take, if_pos (by omega)]; exact hy, ?_, ?_⟩
    · rw [List.getElem?_ofFn]
      simp [ho, hap]
    · have hmy := List.mem_of_getElem? hy
      refine ih (np + j) x y hx hy (deps_mkApps_args hdd y hmy) (hpargs y hmy) _ _
        (hargs (np + j) x a hx ?_) (hca y hmy)
      rw [List.append_assoc, List.getElem?_append_right (by omega),
        List.getElem?_append_left (by omega)]
      simpa [hps] using hfa

/-- `CtorEnc` for the `construct` encoding (`ACtor.ofEnc`: `Ep.ctor η s c args` is the
constructor applied to `□` for each parameter and to `args`), for constructors whose Metalean field
order is the Lean order (recursive fields last, e.g. every constructor without recursive fields,
`List.cons`). -/
theorem ctorEnc_id {σ : EvalEnv} {lenv : GlobalDeclarations} {Ep : ErParams ζ}
    (hord : ∀ (C : Name) {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (k : Fin (ι.nctors s)) (order : List Nat), B C = some (.ctor η s k order) →
      ∀ o, o < (ι.ctors s k).nfields + (ι.ctors s k).nrecFields → order[o]? = some o)
    (hEp : ∀ (C : Name) (cv : ConstructorVal) {ι : Metalean.IndSig}
      (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts) (k : Fin (ι.nctors s))
      (order : List Nat) (iid : InductiveId), findDecl σ.decls C = some (.ctorInfo cv) →
      B C = some (.ctor η s k order) → IndIdOf σ cv.induct = some iid → ∀ ws,
      Ep.ctor η s.val k.val ws =
        mkApps (.construct iid cv.cidx List.nil) (List.replicate cv.numParams .box ++ ws)) :
    CtorEnc B σ lenv Ep := by
  intro C cv ι η s k order iid h₁ hB h₃ as' ws hl₁ hpar hl₂ hrel
  rw [hEp C cv η s k order iid h₁ hB h₃ ws]
  refine errel_mkApps (forall₂_of_getElem? (by simp [hl₁, hl₂]) fun i a b ha hb => ?_) (.construct _ _)
  by_cases hi : i < cv.numParams
  · rw [List.getElem?_append_left (by simpa using hi)] at hb
    simp only [List.getElem?_replicate, hi, ite_true, Option.some.injEq] at hb
    subst hb
    have : a = .box := hpar a (List.mem_of_getElem? (by rw [List.getElem?_take, if_pos hi]; exact ha))
    subst this
    exact .box _
  · have hi' : i - cv.numParams < (ι.ctors s k).nfields + (ι.ctors s k).nrecFields := by
      have := (List.getElem?_eq_some_iff.mp ha).1
      omega
    obtain ⟨a', w, ha', hw, hr⟩ := hrel (i - cv.numParams) (i - cv.numParams) hi'
      (hord C η s k order hB _ hi')
    rw [List.getElem?_append_right (by simp; omega)] at hb
    simp only [List.length_replicate] at hb
    rw [show cv.numParams + (i - cv.numParams) = i by omega, ha] at ha'
    rw [hb] at hw
    cases ha'
    cases hw
    exact hr

end NaturalModel.EraseSim
