import Hydropus.IO.CodeWord
import EraseProof.BErase.CtorInv
import Middle.E2E.RealRelRules
import Middle.E2E.RealRunsList

/-!
# The source of a function of data

* `DTy.Eqv P a V`: a source term that is a value `V v x` is the literal of `x` in each environment of the program, if it has the type `a`.
* `RunsAtD`: `RunsAt` for types of data. `denotes_of_runs`: it gives the premise `Denotes` of the kernel end.
* `ListR.eqv`: the values of lists that `#real_fun` gives. They do not say what the type argument of `List.nil` and `List.cons` is. It is the right one
  since the kernel's type `List` is injective (`IndSrc.params_eqv`).
-/

set_option autoImplicit false

namespace KleeneReal
universe u
open Lean Erasure EraseProof EraseProof.ProgModel.Gen
open Metalean (EnvWF Env Sigs Head Defeq TypeEq)

/-- **A typed value `V v x` is the literal of `x`.** -/
def DTy.Eqv (P : List ConstantInfo) {X : Type} (a : DTy X) (V : Lean.Expr → X → Prop) : Prop :=
  ∀ {ζ : Sigs} {E : Env ζ} {B : Binds ζ}, ProgEnv P ζ E B → EnvWF E → ∀ {h : a.Hd ζ}, a.At (idOf P) E B h → a.Dec (idOf P) E h →
    ∀ {v : Lean.Expr} {x : X}, V v x → ∀ {t : Metalean.Expr ζ 0 0}, TrM E B .nil .nil .nil v t → E[.nil] ⊢ t : (a.data (idOf P) h).T →
      E[.nil] ⊢ t ≡ (a.data (idOf P) h).lit x : (a.data (idOf P) h).T

theorem DTy.IsVal.toEqv {P : List ConstantInfo} {X : Type} {a : DTy X} (hd : a.Decides P) : a.Eqv P a.IsVal := fun henv hE _ hat hc _ _ hv _ ht hty => by
  obtain ⟨N, -⟩ := NaturalModel.E4.Gen.exists_names henv
  exact hv.eqv hE N hd hat hc ht hty

/-! ## Lists -/

section
variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ}

/-- The parameters of a constructor of the type `I` are those of `I`. -/
theorem IndSrc.params_eqv (hE : EnvWF E) {N : NaturalModel.E4.Names ζ} {K : Type} {Y : K → Type} {fd : ∀ k, Data ζ (Y k)} {X : Type}
    (I : IndSrc E N fd X) {c : Fin (I.sig.nctors I.si)} {ls : Fin I.sig.nlevels → Metalean.Level 0} {ps : Fin I.sig.nparams → Metalean.Expr ζ 0 0}
    {fds : Fin (I.sig.ctors I.si c).nfields → Metalean.Expr ζ 0 0} {rfs : Fin (I.sig.ctors I.si c).nrecFields → Metalean.Expr ζ 0 0}
    (h : E[.nil] ⊢ .ctor I.η I.si c ls ps fds rfs : I.T) :
    E[.nil] ⊢ .ctor I.η I.si c ls ps fds rfs ≡ .ctor I.η I.si c I.ls I.ps fds rfs : I.T := by
  have hB : Metalean.InductiveWF E (E.get I.η).block := (hE.entryWF I.η).block
  obtain ⟨-, hf, hr⟩ := Defeq.ctor_typed hE h
  obtain ⟨ps₁, fds₁, rfs₁, -, -, -, h1, h2⟩ := Defeq.ctor_inv h
  have hT := h2.trans (.ofDefEq h1)
  obtain ⟨-, hl, hq⟩ := EraseProof.CtorInv.TypeEq.ind_model_params hE .nil hT
  subst hl
  exact hT.symm.conv (Defeq.ctor_congr hB (fun p => (hq p).2.conv (hq p).1.symm) hf hr)

/-- The levels of a saturated constructor have a translation. -/
theorem ctor_levels {C : Name} {us : List Level} {as : List Lean.Expr} {t : Metalean.Expr ζ 0 0} {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {k : Fin (ι.nctors s)} {order : List Nat} (hB : B C = some (.ctor η s k order))
    (hlen : as.length = ι.nparams + ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields)) (h : TrM E B .nil .nil .nil (mkAppN (.const C us) as.toArray) t) :
    ∃ ls, TrLevels .nil us ι.nlevels = some ls := by
  obtain ⟨as', hl, -, hsat⟩ := TrM.special_inv hB rfl h
  cases hsat with
  | ctorEta _ hlt => omega
  | ctorSat _ _ _ _ _ hls => exact ⟨_, hls⟩
end

/-- **The values of a list that `#real_fun` gives.** -/
theorem ListR.eqv {P : List ConstantInfo} {X : Type} {a : DTy X} {V : Lean.Expr → X → Prop} (ha : a.Eqv P V) :
    (DTy.list a).Eqv P (ListR P V) := fun {ζ E B} henv hE {h} hat hc v x hv => by
  obtain ⟨N, -⟩ := NaturalModel.E4.Gen.exists_names henv
  have ih := a.typed (ids := idOf P) hE N h.2 hat.2 hc
  let I := listSrc (N := N) (a.data (idOf P) h.2) h.1 hE hat.1.block ih.1 _ _ rfl rfl
  induction hv with
  | @nil us T _ =>
    intro t ht hty
    obtain ⟨ls, hls⟩ := ctor_levels (as := T :: .nil) (hat.1.ctor (0 : Fin 2) _ rfl) rfl ht
    obtain ⟨ps, fds, rfs, fs, rfl, -, -⟩ := ctor_tr_inv (as := T :: .nil) (hat.1.ctor (0 : Fin 2) _ rfl) rfl hls ht
    have h1 := IndSrc.params_eqv hE I (c := (0 : Fin 2)) hty
    exact h1.trans (IndSrc.ctor_eqv hE I (c := (0 : Fin 2)) h1.right (fun f => f.elim0) (fun f => f.elim0) (fun f => f.elim0) (fun f => f.elim0))
  | @cons us T w v y l _ hw _ ihl =>
    intro t ht hty
    obtain ⟨ls, hls⟩ := ctor_levels (as := T :: w :: v :: .nil) (hat.1.ctor (1 : Fin 2) _ rfl) rfl ht
    obtain ⟨ps, fds, rfs, fs, rfl, h1, h2⟩ := ctor_tr_inv (as := T :: w :: v :: .nil) (hat.1.ctor (1 : Fin 2) _ rfl) rfl hls ht
    obtain ⟨j, b, j1, j2, j3⟩ := h2 (0 : Fin 2)
    obtain ⟨j', b', j1', j2', j3'⟩ := h2 (1 : Fin 2)
    cases j1; cases j1'
    have k1 : TrM E B .nil .nil .nil w (fds (0 : Fin 1)) := h1 1 _ _ rfl (j2.trans (congrArg some j3.symm))
    have k2 : TrM E B .nil .nil .nil v (rfs (0 : Fin 1)) := h1 2 _ _ rfl (j2'.trans (congrArg some j3'.symm))
    have h3 := IndSrc.params_eqv hE I (c := (1 : Fin 2)) hty
    refine h3.trans (IndSrc.ctor_eqv hE I (c := (1 : Fin 2)) h3.right (fun _ => y) (fun _ => l) (fun f hf => ?_) (fun f hf => ?_))
    · obtain rfl : f = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact ha henv hE hat.2 hc hw k1 hf
    · obtain rfl : f = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact ihl k2 hf

/-! ## The runs of a main term -/

/-- **The main term `e` computes the Lean function `f : A → B`**: `RunsToD` for a main term, and for any notion `V` of a value of the result. -/
structure RunsAtD {X Y : Type} (P : List ConstantInfo) (e : Lean.Expr) (a : DTy X) (b : DTy Y) (f : X → Y) : Prop where
  check : Hydropus.IO.headB P e = true
  run : ∃ V, b.Eqv P V ∧ ∀ x, ∃ v, Runs P (.app e (a.srcE x)) v ∧ V v (f x)
  decides : a.Decides P ∧ b.Decides P := by exact ⟨.of_plain rfl, .of_plain rfl⟩

/-- **Runs of the source give `Denotes`**, as `denotes_of_runsD`. -/
theorem RunsAtD.denotes {P : List ConstantInfo} {e : Lean.Expr} {X : Bool → Type} {ts : ∀ i, DTy (X i)} {f : X false → X true}
    (h : RunsAtD P e (ts false) (ts true) f) {ζ : Sigs} {E : Env ζ} {B : Binds ζ} (k : (i : Bool) → (ts i).Hd ζ) {t : Metalean.Expr ζ 0 0}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hat : ∀ i, (ts i).At (idOf P) E B (k i)) (ht : TrM E B .nil .nil .nil e t)
    (hty : E[.nil] ⊢ t : tm (fun i => ((ts i).data (idOf P) (k i)).T) (.arr (.data false) (.data true))) :
    Denotes.{u} E (X := X) (fun i => (ts i).data (idOf P) (k i)) (.arr (.data false) (.data true)) f t := by
  obtain ⟨V, hV, hr⟩ := h.run
  obtain ⟨N, -⟩ := NaturalModel.E4.Gen.exists_names henv
  have hP := subEnv_self henv
  have hdec : ∀ i, (ts i).Dec (idOf P) E (k i) := fun
    | false => h.decides.1.dec henv hE hP (hat false)
    | true => h.decides.2.dec henv hE hP (hat true)
  have hta := fun i => (ts i).typed hE N (k i) (hat i) (hdec i)
  intro M H ρ S Q I g1 g2 D hD
  refine Denotes.fo.{u} (X := X) (d := fun i => (ts i).data (idOf P) (k i)) (i := false) (τ := .data true) (f := f) hE (fun i => (hta i).1) hty
    (fun x => ?_) S Q I g1 g2 D hD
  obtain ⟨v, hv, hv'⟩ := hr x
  have hT : E[.nil] ⊢ .app t (((ts false).data (idOf P) (k false)).lit x) : ((ts true).data (idOf P) (k true)).T := by
    have := EraseProof.Test.NV1.app_typed hty ((hta false).2 x)
    rwa [show ∀ i, tm (fun i => ((ts i).data (idOf P) (k i)).T) (.data i) = ((ts i).data (idOf P) (k i)).T from fun _ => rfl, Metalean.Expr.inst_wk] at this
  obtain ⟨t', h1, h2⟩ := (SrcDefeq.sound_of henv hE hP (SrcProof.proofSound henv hE hP) (hv (SrcConv E B .nil))).1
    (.app (Hydropus.IO.headB_ok henv h.check) ht ((ts false).srcE_tr (k false) (hat false) x)) hT
  intro M H ρ
  exact Denotes.data.{u} (X := X) (d := fun i => (ts i).data (idOf P) (k i)) (i := true) (x := f x) hE (h2.trans (hV henv hE (hat true) (hdec true) hv' h1 h2.right))

/-- The theorem of `#real_fun` for a constant `c`, also in the form `fun a => c a`, which the preparation gives for a recursive `c`. -/
theorem RunsAtD.of_ev {P : List ConstantInfo} {c : Name} {X Y : Type} {a : DTy X} {b : DTy Y} {f : X → Y} {A : Rep P X} {R : Rep P Y}
    (hc : defnB P c = true) (hs : Free P (.const c .nil)) (h : Ev (.const c .nil) (.arr A fun _ => R) f)
    (hx : ∀ x, Runs P (a.srcE x) (a.srcE x) ∧ A.R (a.srcE x) x) (hV : b.Eqv P R.R) (hd : a.plainB = true ∧ b.plainB = true) (n : Name) (T : Lean.Expr)
    (bi : BinderInfo) : RunsAtD P (.const c .nil) a b f ∧ RunsAtD P (.lam n T (.app (.const c .nil) (.bvar 0)) bi) a b f := by
  obtain ⟨w, hr, hw⟩ := h
  have H := fun x => Rep.arr_app hs hr hw (hx x).1 (hx x).2
  exact ⟨⟨hc, ⟨_, hV, H⟩, .of_plain hd.1, .of_plain hd.2⟩, rfl, ⟨_, hV, fun x => (H x).imp fun v h =>
    ⟨fun C => .beta (by rintro ⟨c, us, ar, h, -⟩; cases h) (.atom trivial) ((hx x).1 C) (by
      show SrcEval _ _ (.app _ ((a.srcE x).liftLooseBVars' 0 0)) _
      rw [(a.srcE_val x).lift hd.1]; exact h.1 C), h.2⟩⟩, .of_plain hd.1, .of_plain hd.2⟩

end KleeneReal
