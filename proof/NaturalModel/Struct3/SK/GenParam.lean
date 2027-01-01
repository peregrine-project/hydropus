import NaturalModel.Struct3.SK.ProdK
import NaturalModel.AsmCtorLB
import NaturalModel.Struct3.AppTele

/-!
# A generic theorem for a class of blocks: constructors whose fields are parameters

The class: one sort, no indices, `N` constructors, no recursive fields, and every ordinary field
of constructor `c` of type a parameter `fieldPar c f` (`genSig`, `ParamFields`). `B`, `Prod`,
`Sum`, `Option` are in it. For every such block, generic in the block:

* `bodyG`, `lenvG`: the λ□ declaration of the block from its arities `k c`; `ev_mkApps_ctor`: a
  constructor applied to evaluating arguments evaluates to the constructor applied to their values;
* `RGt`: the relation of a tree: `v = mkApps (construct iidG c []) ws`, with `ws f` realising the
  `f`-th field at the value of its parameter;
* `real_ctorGen`: every constructor is realised by its erasure.

The recursor is realised in `GenParamRecr.lean` (`real_recrGen`).
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)

universe u

/-! ## The class -/

/-- One sort, no indices, `N` constructors with `k c` ordinary and no recursive fields. -/
abbrev genSig (nl np N : Nat) (k : Fin N → Nat) : IndSig where
  nlevels := nl
  nparams := np
  nsorts := 1
  nindices _ := 0
  nctors _ := N
  ctors _ c := { nfields := k c, nrecFields := 0, recursiveArity := ![], recursiveTarget := ![] }

variable {nl np N : Nat} {k : Fin N → Nat}

/-- Every field of constructor `c` has the parameter `fieldPar c f` as its type. -/
def ParamFields {ζ : Sigs} (I : Inductive ζ (genSig nl np N k))
    (fieldPar : (c : Fin N) → Fin (k c) → Fin np) : Prop :=
  ∀ c f, ((I.ctors 0 c).ordinary f).type =
    .var ⟨(fieldPar c f).val, by have := (fieldPar c f).isLt; simp only [genSig]; omega⟩

/-! ## The λ□ declaration -/

/-- The λ□ inductive body with the arities `k c`. -/
def bodyG (N : Nat) (k : Fin N → Nat) : OneInductiveBody :=
  { name := "G", propositional := false,
    ctors := List.ofFn (fun c : Fin N => (⟨"G.c", k c⟩ : ConstructorBody)), projs := [] }

def iidG : InductiveId := ⟨mutualBlockKername [`G], 0⟩

/-- The λ□ environment: the block, and NV-0's `B`. -/
def lenvG (N : Nat) (k : Fin N → Nat) : GlobalDeclarations :=
  (mutualBlockKername [`G], .inductiveDecl ⟨.finite, 0, [bodyG N k]⟩) :: NV0.lenvB

def ρG (N : Nat) (k : Fin N → Nat) : RParams :=
  ⟨defaultFlags, lenvG N k, fun _ _ => .box, fun _ _ => .box⟩

theorem lookup_G (c : Fin N) : lookupCtor (lenvG N k) iidG c.val =
    some (⟨.finite, 0, [bodyG N k]⟩, bodyG N k, ⟨"G.c", k c⟩) := by
  have hfind : lookupInd (lenvG N k) iidG = some (⟨.finite, 0, [bodyG N k]⟩, bodyG N k) := rfl
  simp [lookupCtor, hfind, bodyG]

/-- **A constructor applied to evaluating arguments**, generic in the arity. -/
theorem ev_mkApps_ctor (c : Fin N) :
    ∀ {as ws : List LBTerm}, List.Forall₂ (fun a w => Ev (ρG N k) a w) as ws →
      ∀ {f : LBTerm} {args0 : List LBTerm}, Ev (ρG N k) f (mkApps (.construct iidG c.val List.nil) args0) →
        args0.length + as.length ≤ k c →
        Ev (ρG N k) (mkApps f as) (mkApps (.construct iidG c.val List.nil) (args0 ++ ws)) := by
  intro as ws h
  induction h with
  | nil => intro f args0 hf _; simpa [mkApps] using hf
  | @cons a w as ws haw _ ih =>
    intro f args0 hf hlen
    have hstep : Ev (ρG N k) (.app f a) (mkApps (.construct iidG c.val List.nil) (args0 ++ w :: List.nil)) := by
      rw [NaturalModel.Asm.mkApps_snoc]
      exact LBEval.construct rfl (lookup_G c) hf
        (by simp only [List.length_cons] at hlen; show args0.length < 0 + k c; omega) haw
    have := ih (f := .app f a) (args0 := args0 ++ w :: List.nil) hstep
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega)
    simpa [mkApps] using this

theorem final_mkApps_ctor (c : Fin N) {ws : List LBTerm} (hws : ∀ w ∈ ws, Final (ρG N k) w)
    (hlen : ws.length ≤ k c) :
    Final (ρG N k) (mkApps (.construct iidG c.val List.nil) ws) := by
  have h2 : List.Forall₂ (fun a w => Ev (ρG N k) a w) ws ws := by
    induction ws with
    | nil => exact .nil
    | cons w ws ih =>
      exact .cons (hws w (List.mem_cons_self ..)).1
        (ih (fun x hx => hws x (List.mem_cons_of_mem _ hx))
          (by simp only [List.length_cons] at hlen; omega))
  have hat : lbAtom (ρG N k).fl (ρG N k).lenv (.construct iidG c.val List.nil) = true := by
    simp [lbAtom, lookup_G c, ρG]; rfl
  have hev := ev_mkApps_ctor c h2 (f := .construct iidG c.val List.nil) (args0 := List.nil)
    (.atom hat) (by simpa using hlen)
  simp only [List.nil_append] at hev
  exact ⟨hev, fun _ hr => NaturalModel.SetModel.Real.Ev.det hr hev⟩

theorem closedn_mkApps_ctor (c : Fin N) {ws : List LBTerm} (hws : ∀ w ∈ ws, closedn 0 w = true) :
    closedn 0 (mkApps (.construct iidG c.val List.nil) ws) = true :=
  NaturalModel.Struct3.NatI.closedn_mkApps' rfl hws

/-! ## The case telescope of the class -/

theorem liftN_lt {ζ : Sigs} {ℓ m n : Nat} (σ : Subst ζ ℓ m n) :
    ∀ (j : Nat) (v : Nat) (hv : v < m), σ.liftN j ⟨v, by omega⟩ = (σ ⟨v, hv⟩).wkN j
  | 0, _, _ => rfl
  | j + 1, v, hv => by
    show (σ.liftN j).lift ⟨v, _⟩ = ((σ ⟨v, hv⟩).wkN j).wk
    rw [← liftN_lt σ j v hv]
    simp only [Subst.lift]
    rw [dite_eq_left (by omega)]

/-- **The ordinary field telescope of a constructor of the class is non-dependent**: its
entry `f` is the parameter `fieldPar c f`, weakened. -/
theorem ordinaryFieldTeleAux_eq {ζ : Sigs} {I' : Inductive ζ (genSig nl np N k)}
    {fieldPar : (c : Fin N) → Fin (k c) → Fin np} (hP : ParamFields I' fieldPar)
    (η : Head ζ (.inductive (genSig nl np N k))) (c : Fin N) {n : Nat} (ls : Fin nl → Level 0)
    (ps : Fin np → Expr ζ 0 n) :
    ∀ (count : Nat) (h : count ≤ k c),
      (I'.ctors 0 c).ordinaryFieldTeleAux η ls ps count h =
        ndTele count (fun f : Fin count => ps (fieldPar c (f.castLE h)))
  | 0, _ => rfl
  | count + 1, h => by
    have ih := ordinaryFieldTeleAux_eq hP η c ls ps count (by omega)
    unfold Ctor.ordinaryFieldTeleAux at ih ⊢
    simp only [ndTele]
    rw [show ((I'.ctors 0 c).ordinaryTeleAux (count + 1) h){ls} =
        Ctx.snoc (((I'.ctors 0 c).ordinaryTeleAux count (by first | omega | (simp only [genSig] at *; omega))){ls})
          (((I'.ctors 0 c).ordinary ⟨count, by first | omega | (simp only [genSig] at *; omega)⟩).type{ls}) from rfl]
    simp only [Ctx.substN]
    rw [ih, hP c ⟨count, by first | omega | (simp only [genSig] at *; omega)⟩]
    congr 1
    change Expr.subst (Subst.liftN ps count) (Expr.var _) = _
    simp only [Expr.subst]
    rw [liftN_lt ps count _ (fieldPar c ⟨count, by omega⟩).isLt]
    rfl

/-- **The case telescope of a constructor of the class** is the non-dependent telescope of the
parameters that type its fields. -/
theorem caseTele_eqG {ζ : Sigs} {I' : Inductive ζ (genSig nl np N k)}
    {fieldPar : (c : Fin N) → Fin (k c) → Fin np} (hP : ParamFields I' fieldPar)
    (η : Head ζ (.inductive (genSig nl np N k))) (c : Fin N) {n : Nat} (ls : Fin nl → Level 0)
    (ps : Fin np → Expr ζ 0 n) (ms : Fin 1 → Expr ζ 0 n) :
    I'.caseTele η ls ps ms 0 c = ndTele (k c) (fun f => ps (fieldPar c f)) := by
  have h := ordinaryFieldTeleAux_eq hP η c ls ps (k c) le_rfl
  simp only [Fin.castLE_rfl, id] at h
  rw [← h]
  rfl

/-! ## The relation of a tree -/

open NaturalModel.Struct3.BlockKB (MR SR)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable (fieldPar : (c : Fin N) → Fin (k c) → Fin np)

/-- **The relation of a tree** of a block of the class: its constructor applied to realizers of
the fields, each at the value of its parameter. -/
def RGt {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi (ρG N k))}
    {I : Inductive ζ (genSig nl np N k)} {us : Fin nl → ℕ} {pv : Fin np → (MR hm hi (ρG N k)).Obj}
    {x : IdxSet (MR hm hi (ρG N k)) (genSig nl np N k)} :
    Block.Tree E (MR hm hi (ρG N k)) H I us pv x → LBTerm → Prop
  | .sup _ a _, v => Val (ρG N k) v ∧ ∃ ws : Fin (k a.1) → LBTerm,
      v = mkApps (.construct iidG a.1.val List.nil) (List.ofFn ws) ∧
      ∀ f, Val (ρG N k) (ws f) ∧
        (SR hm hi (ρG N k)).RelO ((MR hm hi (ρG N k)).decode (pv (fieldPar a.1 f))) (a.2.1 f) (ws f)

/-- A tree with its block and arguments. -/
abbrev PackG {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ (MR hm hi (ρG N k))) : Type u :=
  Σ ι : IndSig, Σ I : Inductive ζ ι, Σ us : Fin ι.nlevels → ℕ,
    Σ pv : Fin ι.nparams → (MR hm hi (ρG N k)).Obj, Σ x : IdxSet (MR hm hi (ρG N k)) ι,
      Block.Tree E (MR hm hi (ρG N k)) H I us pv x

variable (I : ∀ {ζ : Sigs}, Inductive ζ (genSig nl np N k))

/-- **The relation family**: `RGt` on the trees of the block `I`, every closed final value
elsewhere. -/
def WG : TreeRelK (MR hm hi (ρG N k)) LBTerm :=
  fun {ζ} E H {ι} I' us pv x t v => Val (ρG N k) v ∧
    ∀ (us' : Fin nl → ℕ) (pv' : Fin np → (MR hm hi (ρG N k)).Obj)
      (x' : IdxSet (MR hm hi (ρG N k)) (genSig nl np N k))
      (t' : Block.Tree E (MR hm hi (ρG N k)) H (I (ζ := ζ)) us' pv' x'),
      (⟨ι, I', us, pv, x, t⟩ : PackG hm hi E H) = ⟨genSig nl np N k, I, us', pv', x', t'⟩ →
        RGt hm hi fieldPar t' v

theorem wG_iff {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi (ρG N k))} {us : Fin nl → ℕ}
    {pv : Fin np → (MR hm hi (ρG N k)).Obj} {x : IdxSet (MR hm hi (ρG N k)) (genSig nl np N k)}
    (t : Block.Tree E (MR hm hi (ρG N k)) H I us pv x) (v : LBTerm) :
    WG hm hi fieldPar I E H I us pv x t v ↔ RGt hm hi fieldPar t v := by
  constructor
  · intro h; exact h.2 us pv x t rfl
  · intro h
    refine ⟨?_, fun us' pv' x' t' e => ?_⟩
    · cases t with | sup _ a _ => exact h.1
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := eq_of_heq e
      exact h

/-! ## Constructor values -/

variable (W : TreeRelK (MR hm hi (ρG N k)) LBTerm)

/-- The small types of the tower over `ρG` with the relation family `W`. -/
noncomputable abbrev SKG : SmallModelK (MR hm hi (ρG N k)) :=
  asmSmallKK hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} (ρG N k)) W

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi (ρG N k))}
  (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, (I (ζ := ζ₀)).level.eval us = lev us + 1)
  (hWG' : ∀ us pv xi t v, W E₀ H₀ (I (ζ := ζ₀)) us pv xi t v ↔ RGt hm hi fieldPar t v)

omit hWG' in
include hlev in
/-- **A defined constructor value of the block is the code of a tree** whose relation is the
λ□ constructor `c` applied to realizers of `fv`. -/
theorem ctorVal_specG (us : Fin nl → ℕ) (pv : Fin np → (MR hm hi (ρG N k)).Obj) (c : Fin N)
    (fv : Fin (k c) → (MR hm hi (ρG N k)).Obj) (rv : Fin 0 → (MR hm hi (ρG N k)).Obj)
    (h : Block.ctorVal E₀ (MR hm hi (ρG N k)) H₀ I us pv (SKG hm hi W) 0 c fv rv ≠ none) :
    ∃ (xi : IdxSet (MR hm hi (ρG N k)) (genSig nl np N k))
      (hs : (SKG hm hi W).Small (lev us) (Block.Tree E₀ (MR hm hi (ρG N k)) H₀ I us pv xi))
      (t : Block.Tree E₀ (MR hm hi (ρG N k)) H₀ I us pv xi),
      Block.ctorVal E₀ (MR hm hi (ρG N k)) H₀ I us pv (SKG hm hi W) 0 c fv rv =
        (MR hm hi (ρG N k)).enc ⟨lev us + 1, (SKG hm hi W).codeK hs⟩
          (((SKG hm hi W).codeKEquiv hs).symm t) ∧
      ∀ v, RGt hm hi fieldPar t v ↔ (Val (ρG N k) v ∧ ∃ ws : Fin (k c) → LBTerm,
        v = mkApps (.construct iidG c.val List.nil) (List.ofFn ws) ∧
        ∀ f, Val (ρG N k) (ws f) ∧
          (SR hm hi (ρG N k)).RelO ((MR hm hi (ρG N k)).decode (pv (fieldPar c f))) (fv f) (ws f)) := by
  unfold Block.ctorVal at h ⊢
  rw [hlev] at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact ⟨_, h1 _, _, rfl, fun v => Iff.rfl⟩
  all_goals exact absurd rfl h

theorem forall2_ofFn {m : Nat} {R : LBTerm → LBTerm → Prop} (as ws : Fin m → LBTerm)
    (h : ∀ i, R (as i) (ws i)) : List.Forall₂ R (List.ofFn as) (List.ofFn ws) := by
  induction m with
  | zero => exact .nil
  | succ m ih =>
    simp only [List.ofFn_succ]
    exact .cons (h 0) (ih (fun i => as i.succ) (fun i => ws i.succ) (fun i => h i.succ))

/-! ## Constructors are realised -/

open NaturalModel.Struct3.VDecideB (ty_eq_of_enc)

variable {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive (genSig nl np N k))}
  {H : HeadSem ζ (MR hm hi (ρG N k))}
  (hE : EnvWF E) (HS : HeadSound E (MR hm hi (ρG N k)) H ν0)
  (hHc : ∀ s c us pv fv rv, H.ctor η s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi (ρG N k)) H₀ I us pv (SKG hm hi W) s c fv rv)
  {Ep : ErParams ζ}
  (hEpc : ∀ s c args, Ep.ctor η s c args = mkApps (.construct iidG c List.nil) args)
include hlev hWG' hE HS hHc hEpc

/-- **Every constructor of a block of the class is realised by its erasure**: the λ□ constructor
applied to realizers of the fields, whose relations are read from the values of the parameters
that are their types. -/
theorem real_ctorGen {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {c : Fin N}
    {ls : Fin nl → Level 0} {ps : Fin np → Expr ζ 0 n} {fds : Fin (k c) → Expr ζ 0 n}
    {recFds : Fin 0 → Expr ζ 0 n} {T : Expr ζ 0 n} {A : Fin (k c) → Expr ζ 0 n} {l : Level 0}
    (hty : E[Γ] ⊢ .ctor η 0 c ls ps fds recFds : T) (hT : E[Γ] ⊢ T : .sort l)
    (hl : l.eval ν0 ≠ 0)
    (ih : ∀ f, Real E H (SR hm hi (ρG N k)) Ep (canonPf E) Γ (fds f) (A f))
    (hA : ∀ f γ, CtxVal E (MR hm hi (ρG N k)) H ν0 Γ γ →
      den E (MR hm hi (ρG N k)) H ν0 Γ (A f) γ =
        den E (MR hm hi (ρG N k)) H ν0 Γ (ps (fieldPar c f)) γ) :
    Real E H (SR hm hi (ρG N k)) Ep (canonPf E) Γ (.ctor η 0 c ls ps fds recFds) T := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hpf : canonPf E Γ (.ctor η 0 c ls ps fds recFds) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty hT).not.2 hl
  have her : erS Ep (canonPf E) Γ (.ctor η 0 c ls ps fds recFds) =
      mkApps (.construct iidG c.val List.nil) (List.ofFn fun f => erS Ep (canonPf E) Γ (fds f)) := by
    rw [erS, boxIf_of_not hpf, hEpc]
    simp
  have hsub : substl σ (mkApps (.construct iidG c.val List.nil)
      (List.ofFn fun f => erS Ep (canonPf E) Γ (fds f))) =
      mkApps (.construct iidG c.val List.nil)
        (List.ofFn fun f => substl σ (erS Ep (canonPf E) Γ (fds f))) := by
    rw [NaturalModel.Asm.substl_mkApps, substl_closed _ _ rfl, List.map_ofFn]
    rfl
  rw [her, hsub]
  have CA := fun f => ih f γ σ hσ
  choose ws hws using fun f => (CA f).1
  have hvr := fun f => (CA f).2 (ws f) (hws f)
  have hat : lbAtom (ρG N k).fl (ρG N k).lenv (.construct iidG c.val List.nil) = true := by
    simp [lbAtom, lookup_G c, ρG]; rfl
  have hev := ev_mkApps_ctor c (forall2_ofFn _ ws hws) (f := .construct iidG c.val List.nil)
    (args0 := List.nil) (.atom hat) (by simp)
  simp only [List.nil_append] at hev
  have hv : Val (ρG N k) (mkApps (.construct iidG c.val List.nil) (List.ofFn ws)) := by
    refine ⟨final_mkApps_ctor c (fun w hw => ?_) (by simp), closedn_mkApps_ctor c (fun w hw => ?_)⟩
    · obtain ⟨f, rfl⟩ := List.mem_ofFn.1 hw; exact (hvr f).1.1
    · obtain ⟨f, rfl⟩ := List.mem_ofFn.1 hw; exact (hvr f).1.2
  refine ⟨⟨_, hev⟩, fun r hr => ?_⟩
  obtain rfl := NaturalModel.SetModel.Real.Ev.det hr hev
  refine ⟨hv, ?_⟩
  have hdec := decode_of_typ hE HS hΓ hT hγ
  have e : den E (MR hm hi (ρG N k)) H ν0 Γ (.ctor η 0 c ls ps fds recFds) γ =
      Block.ctorVal E₀ (MR hm hi (ρG N k)) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi (ρG N k)) H ν0 Γ (ps p) γ) (SKG hm hi W) 0 c
        (fun f => den E (MR hm hi (ρG N k)) H ν0 Γ (fds f) γ)
        (fun f => den E (MR hm hi (ρG N k)) H ν0 Γ (recFds f) γ) := by
    rw [den_ctor, hHc]
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have h1 : ((MR hm hi (ρG N k)).decode (den E (MR hm hi (ρG N k)) H ν0 Γ T γ)).1 ≠ 0 := by
    rw [hdec]; exact hl
  have hne : Block.ctorVal E₀ (MR hm hi (ρG N k)) H₀ I (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi (ρG N k)) H ν0 Γ (ps p) γ) (SKG hm hi W) 0 c
      (fun f => den E (MR hm hi (ρG N k)) H ν0 Γ (fds f) γ)
      (fun f => den E (MR hm hi (ρG N k)) H ν0 Γ (recFds f) γ) ≠ none := by
    rw [← e, ← hy, (MR hm hi (ρG N k)).enc_ne_zero h1]; simp
  obtain ⟨xi, hs, t, ht, hiff⟩ := ctorVal_specG hm hi fieldPar I W lev hlev _ _ c _ _ hne
  have hA' := ty_eq_of_enc h1 (hy.trans (e.trans ht))
  rw [e, ht, hA']
  refine (SR hm hi (ρG N k)).relO_enc.2 ((rel_codeKK hm hi _ _ W hs _ _).2 ((hWG' _ _ _ _ _).2 ?_))
  rw [Equiv.apply_symm_apply]
  refine (hiff _).2 ⟨hv, ws, rfl, fun f => ⟨(hvr f).1, ?_⟩⟩
  have := (hvr f).2
  rw [hA f γ hγ] at this
  exact this

end NaturalModel.Struct3.SK.GP
