import MetaleanExt.Compat.Syntax.MotiveResult
import NaturalModel.Norm.Norm2BinFund
import MetaleanExt.Compat.Typing.Inversion
import NaturalModel.Norm.Norm2Recr

/-!
# Recursors at sorts whose constructors have no fields

At a constructor without ordinary and recursive fields the case type of a recursor is the motive
applied to the constructor (`caseFnType_nullary`), and at a sort without indices the motive type
is a Π-type over the inductive type (`motiveType_noIdx`).
-/

namespace NaturalModel.Norm

open Metalean CategoryTheory Relation

variable {ζ ζ₀ : Sigs}

theorem wkN_heq_zero {ℓ n k : Nat} (hk : k = 0) (e : Expr ζ ℓ n) : e.wkN k ≍ e := by
  subst hk
  rfl

theorem heq_fun_of_eq {ℓ : Nat} {α : Sort _} {N N' : Nat} (h : N = N') {f : α → Expr ζ ℓ N}
    {g : α → Expr ζ ℓ N'} (hfg : ∀ a, f a ≍ g a) : f ≍ g := by
  subst h
  exact heq_of_eq (funext fun a => eq_of_heq (hfg a))

theorem heq_fin0 {ℓ k : Nat} (hk : k = 0) {N N' : Nat} (h : N = N') (f : Fin k → Expr ζ ℓ N)
    (g : Fin k → Expr ζ ℓ N') : f ≍ g :=
  heq_fun_of_eq h fun a => (Fin.cast hk a).elim0

theorem motiveResult_heq {ℓ N N' k : Nat} (h : N = N') {m : Expr ζ ℓ N} {m' : Expr ζ ℓ N'}
    {is : Fin k → Expr ζ ℓ N} {is' : Fin k → Expr ζ ℓ N'} {maj : Expr ζ ℓ N} {maj' : Expr ζ ℓ N'}
    (hm : m ≍ m') (his : is ≍ is') (hmaj : maj ≍ maj') :
    Inductive.motiveResult m is maj ≍ Inductive.motiveResult m' is' maj' := by
  subst h; cases hm; cases his; cases hmaj; rfl

theorem ctor_heq {ℓ N N' : Nat} (h : N = N') {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ N} {ps' : Fin ι.nparams → Expr ζ ℓ N'}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ N} {fds' : Fin (ι.ctors s c).nfields → Expr ζ ℓ N'}
    {rec : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ N}
    {rec' : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ N'}
    (hps : ps ≍ ps') (hf : fds ≍ fds') (hr : rec ≍ rec') :
    (Expr.ctor η s c ls ps fds rec : Expr ζ ℓ N) ≍ (Expr.ctor η s c ls ps' fds' rec' : Expr ζ ℓ N') := by
  subst h; cases hps; cases hf; cases hr; rfl

theorem targetIndex_heq {ℓ N N' : Nat} (h : N = N') {ι : IndSig} {s : Fin ι.nsorts}
    {csig : CtorSig ι.nsorts} (C : Ctor ζ ι s csig) (ls : Fin ι.nlevels → Level ℓ)
    {ps : Fin ι.nparams → Expr ζ ℓ N} {ps' : Fin ι.nparams → Expr ζ ℓ N'}
    {fds : Fin csig.nfields → Expr ζ ℓ N} {fds' : Fin csig.nfields → Expr ζ ℓ N'}
    (hps : ps ≍ ps') (hf : fds ≍ fds') (i : Fin (ι.nindices s)) :
    C.targetIndex ls ps fds i ≍ C.targetIndex ls ps' fds' i := by
  subst h; cases hps; cases hf; rfl

theorem ctxPi_heq {ℓ a b b' : Nat} (hb : b = b') {B : Expr ζ ℓ b} {B' : Expr ζ ℓ b'}
    {Δ : Ctx ζ ℓ a b} {Δ' : Ctx ζ ℓ a b'} (hB : B ≍ B') (hΔ : Δ ≍ Δ') :
    Ctx.pi B Δ = Ctx.pi B' Δ' := by
  subst hb; cases hB; cases hΔ; rfl

/-- **The case type at a constructor without fields** is the type of the ι-reduct: the motive
applied to the target indices and the constructor. -/
theorem caseFnType_nullary {ℓ n : Nat} {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Expr ζ ℓ n) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hf : (ι.ctors s c).nfields = 0) (hr : (ι.ctors s c).nrecFields = 0) :
    I.caseFnType η ls ps ms s c =
      I.iotaType η ls ps ms s c (fun f => (Fin.cast hf f).elim0) (fun f => (Fin.cast hr f).elim0) := by
  have hN : n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields = n := by
    omega
  have hT : I.caseTele η ls ps ms s c ≍ (Tele.nil : Ctx ζ ℓ n n) := Tele.heq_nil _ (by omega)
  have hps : CtorSig.caseParams (ι.ctors s c) ps ≍ ps := heq_fun_of_eq hN fun i => by
    simp only [CtorSig.caseParams, CtorSig.fieldParams]
    exact (wkN_heq_zero hr _).trans ((wkN_heq_zero hr _).trans (wkN_heq_zero hf _))
  have hfd := heq_fin0 hf hN (CtorSig.caseOrdinary (ζ₁ := ζ) (ℓ := ℓ) (n := n) (ι.ctors s c))
    (fun f => (Fin.cast hf f).elim0 : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
  have hrc := heq_fin0 hr hN (CtorSig.caseRecursive (ζ₁ := ζ) (ℓ := ℓ) (n := n) (ι.ctors s c))
    (fun f => (Fin.cast hr f).elim0 : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n)
  have hB : I.caseType η ls ps ms s c ≍ I.iotaType η ls ps ms s c (fun f => (Fin.cast hf f).elim0)
      (fun f => (Fin.cast hr f).elim0) := by
    unfold Inductive.caseType Inductive.iotaType
    exact motiveResult_heq hN
      ((wkN_heq_zero hr _).trans ((wkN_heq_zero hr _).trans (wkN_heq_zero hf _)))
      (heq_fun_of_eq hN fun i => targetIndex_heq hN _ _ hps hfd i) (ctor_heq hN hps hfd hrc)
  unfold Inductive.caseFnType
  exact (ctxPi_heq hN hB hT : _)

theorem ind_heq {ℓ N N' : Nat} (h : N = N') {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ N} {ps' : Fin ι.nparams → Expr ζ ℓ N'}
    {is : Fin (ι.nindices s) → Expr ζ ℓ N} {is' : Fin (ι.nindices s) → Expr ζ ℓ N'}
    (hps : ps ≍ ps') (his : is ≍ is') :
    (Expr.ind η s ls ps is : Expr ζ ℓ N) ≍ (Expr.ind η s ls ps' is' : Expr ζ ℓ N') := by
  subst h; cases hps; cases his; rfl

theorem forallE_heq {ℓ N N' : Nat} (h : N = N') {A : Expr ζ ℓ N} {A' : Expr ζ ℓ N'}
    {B : Expr ζ ℓ (N + 1)} {B' : Expr ζ ℓ (N' + 1)} (hA : A ≍ A') (hB : B ≍ B') :
    Expr.forallE A B ≍ Expr.forallE A' B' := by
  subst h; cases hA; cases hB; rfl

theorem sort_heq {ℓ N N' : Nat} (h : N = N') (l : Level ℓ) :
    (Expr.sort l : Expr ζ ℓ N) ≍ (Expr.sort l : Expr ζ ℓ N') := by
  subst h; rfl

/-- **The motive type at a sort without indices** is a Π-type over the inductive type. -/
theorem motiveType_noIdx {ℓ n : Nat} {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n) (l : Level ℓ)
    (s : Fin ι.nsorts) (hi : ι.nindices s = 0) :
    I.motiveType η ls ps l s =
      .forallE (.ind η s ls ps (fun i => (Fin.cast hi i).elim0)) (.sort l) := by
  have hN : n + ι.nindices s = n := by omega
  have hT : I.indexTele ls s ps ≍ (Tele.nil : Ctx ζ ℓ n n) := Tele.heq_nil _ (by omega)
  have hA := ind_heq (η := η) (s := s) (ls := ls) hN
    (ps := fun i => (ps i).wkN (ι.nindices s)) (ps' := ps)
    (is := fun index => (.var ⟨n + index.val, by omega⟩ : Expr ζ ℓ (n + ι.nindices s)))
    (is' := fun i => (Fin.cast hi i).elim0)
    (heq_fun_of_eq hN fun i => wkN_heq_zero hi _) (heq_fin0 hi hN _ _)
  have hB := forallE_heq hN hA (sort_heq (ζ := ζ) (by omega) l)
  unfold Inductive.motiveType Inductive.motiveTele
  exact ctxPi_heq hN hB hT

theorem not_sel_zero {ℓ n k : Nat} (hk : k = 0) (e : Expr ζ ℓ n) : ¬ Sel n k e := by
  subst hk
  intro h
  cases h with
  | var v hv => exact absurd v.isLt (by omega)

/-- ι at a constructor without fields: the reduct is the minor. -/
theorem iota_nullary {E : Env ζ} {ℓ n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls ls₂ : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps ps₂ : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    (hf : (ι.ctors s c).nfields = 0) (hr : (ι.ctors s c).nrecFields = 0) :
    E ⊢ .recr η s ls l ps ms mins is (.ctor η s c ls₂ ps₂ fds recFds) ⤳ₓ mins s c := by
  have h : E ⊢ .recr η s ls l ps ms mins is (.ctor η s c ls₂ ps₂ fds recFds) ⤳ₓ
      (E.get η).block.iotaRhs η ls l ps ms mins s c fds recFds := .iota
  rwa [Inductive.iotaRhs, Expr.apps_eq_self_of_zero hf, Expr.apps_eq_self_of_zero hr,
    Expr.apps_eq_self_of_zero hr] at h

/-- The recursor of a structure without fields reduces to its minor, at every major. -/
theorem recr_struct_nullary_red {E : Env ζ} {ℓ n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (hs : (E.get η).block.IsStructure s c)
    {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} {maj : Expr ζ ℓ n}
    (hf : (ι.ctors s c).nfields = 0) :
    E ⊢ .recr η s ls l ps ms mins is maj ⤳ₓ* mins s c := by
  have hr : (ι.ctors s c).nrecFields = 0 := Fin.eq_zero_of_isEmpty hs.no_recursive
  by_cases hc : CtorOf η s maj
  · obtain ⟨c', ls', ps', fds', rec', rfl⟩ := hc
    obtain rfl := hs.ctor_unique c'
    exact .single (iota_nullary hf hr)
  · have h1 : E ⊢ .recr η s ls l ps ms mins is maj ⤳ₓ
        .recr η s ls l ps ms mins is (hs.rebuildTerm η ls ps maj) :=
      .eta hs (fun h => not_sel_zero hf _ h.2) hc
    exact (ReflTransGen.single h1).tail (iota_nullary hf hr)

/-- A constructor without fields at the type `ind η s ls ps is` (no indices) is `≡` to the
constructor with the parameters `ps`. -/
theorem ctor_nullary_defeq {E : Env ζ} (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level 0} {ps ps' : Fin ι.nparams → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n} (hi : ι.nindices s = 0)
    (hf : (ι.ctors s c).nfields = 0) (hr : (ι.ctors s c).nrecFields = 0)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hX : E[Γ] ⊢ .ctor η s c ls ps' fds recFds : .ind η s ls ps is) :
    E[Γ] ⊢ .ctor η s c ls ps' fds recFds ≡
      .ctor η s c ls ps (fun f => (Fin.cast hf f).elim0) (fun f => (Fin.cast hr f).elim0) :
      .ind η s ls ps is := by
  have ⟨psc, _, _, hpsc, _, _, _, htc⟩ := Defeq.ctor_inv hX
  have ⟨_, htc_typed⟩ := htc.sort_uniq hE hΓ
  have hindSelf := Defeq.indDF (E := E) (η := η) (s := s) (ls := ls) (is₁ := is) (is₂ := is) hps
    (fun i => (Fin.cast hi i).elim0)
  obtain ⟨-, hpsInj, -⟩ := (htc_typed.retype hE hΓ hindSelf).ind_inj hE hΓ
  have hpsc' p := (hpsInj p).retype hE hΓ (hps p)
  have hpp : ∀ p, E[Γ] ⊢ ps p ≡ ps' p : (E.get η).block.paramType ls ps p := fun p =>
    (hpsc' p).trans ((hpsc p).retype hE hΓ (hpsc' p).right)
  have hctor := Defeq.ctorDF (E := E) (Γ := Γ) (η := η) (s := s) (c := c) (ls := ls)
    (fds₁ := fun f => (Fin.cast hf f).elim0) (fds₂ := fds)
    (recFds₁ := fun f => (Fin.cast hr f).elim0) (recFds₂ := recFds)
    (fieldLevels := fun f => (Fin.cast hf f).elim0) (recFieldLevels := fun f => (Fin.cast hr f).elim0)
    hpp (fun f => (Fin.cast hf f).elim0) (fun f => (Fin.cast hr f).elim0)
    (fun f => (Fin.cast hf f).elim0) (fun f => (Fin.cast hr f).elim0)
    (Defeq.indDF hpp (fun i => (Fin.cast hi i).elim0))
  have heq : ((E.get η).block.ctors s c).targetIndex ls ps
      (fun f => (Fin.cast hf f).elim0) = is := funext fun i => (Fin.cast hi i).elim0
  rw [heq] at hctor
  exact hctor.symm

/-- **Recursors at a sort without indices whose constructors have no fields** (`Bool`, `Unit`,
enumerations, and among propositions `True`) are valid for a motive not into `Prop`: the
recursor reduces to its minor (ι, after η at a structure, or the major's reduction to a
constructor at a block without structure); the minor's relation at its case type is that of the
motive's result, since the motive is related to itself at related arguments (the major and the
constructor); neutral majors by reflection. At a proposition the block must be a structure. -/
theorem recr_nullary_valid {E : Env ζ} (hE : EnvWF E) {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as)
    {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ₀ 0 n}
    {ms₁ ms₂ : Fin ι.nsorts → Expr ζ₀ 0 n}
    {mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₀ 0 n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ₀ 0 n} {maj₁ maj₂ : Expr ζ₀ 0 n}
    (hi : ι.nindices s = 0)
    (hnull : ∀ c, (ι.ctors s c).nfields = 0 ∧ (ι.ctors s c).nrecFields = 0)
    (hc0 : 0 < ι.nctors s)
    (hprop : (E₀.get η).block.level{ls} = .zero → ∀ c, (E₀.get η).block.IsStructure s c)
    (hal : (E₀.get η).block.RecAllowed l)
    (ihps : ∀ q, ValidP E p Γ (ps₁ q) (ps₂ q) ((E₀.get η).block.paramType ls ps₁ q))
    (ihms : ∀ s, ValidP E p Γ (ms₁ s) (ms₂ s) ((E₀.get η).block.motiveType η ls ps₁ l s))
    (ihmins : ∀ s c, ValidP E p Γ (mins₁ s c) (mins₂ s c)
      ((E₀.get η).block.caseFnType η ls ps₁ ms₁ s c))
    (ihis : ∀ i, ValidP E p Γ (is₁ i) (is₂ i) ((E₀.get η).block.indexType ls s ps₁ is₁ i))
    (ihmaj : ValidP E p Γ maj₁ maj₂ (.ind η s ls ps₁ is₁))
    (ihres : ValidP E p Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁)
      (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort l)) :
    ValidP E p Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁)
      (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂) (Inductive.motiveResult (ms₁ s) is₁ maj₁) := by
  intro m Δ σ σ' hs
  have hblk : (E.get (η.map p.sigs)).block = (E₀.get η).block.map p.sigs := by
    rw [Env.get_map, Entry.block_map]
  have hlevm : (E.get (η.map p.sigs)).block.level = (E₀.get η).block.level := by
    rw [hblk]; rfl
  have e1 : ∀ q, E[Δ] ⊢ ((ps₁ q).map p.sigs).subst σ ≡ ((ps₂ q).map p.sigs).subst σ' :
      (E.get (η.map p.sigs)).block.paramType ls (fun q => ((ps₁ q).map p.sigs).subst σ) q :=
    fun q => by
      rw [hblk]
      simpa [Inductive.map, Ctor.map, Field.map] using (ihps q Δ σ σ' hs).typed_left
  have e2 : ∀ s, E[Δ] ⊢ ((ms₁ s).map p.sigs).subst σ ≡ ((ms₂ s).map p.sigs).subst σ' :
      (E.get (η.map p.sigs)).block.motiveType (η.map p.sigs) ls
        (fun q => ((ps₁ q).map p.sigs).subst σ) l s :=
    fun s => by
      rw [hblk]
      simpa [Inductive.map, Ctor.map, Field.map] using (ihms s Δ σ σ' hs).typed_left
  have e3 : ∀ s c, E[Δ] ⊢ ((mins₁ s c).map p.sigs).subst σ ≡ ((mins₂ s c).map p.sigs).subst σ' :
      (E.get (η.map p.sigs)).block.caseFnType (η.map p.sigs) ls
        (fun q => ((ps₁ q).map p.sigs).subst σ) (fun s => ((ms₁ s).map p.sigs).subst σ) s c :=
    fun s c => by
      rw [hblk]
      simpa [Inductive.map, Ctor.map, Field.map] using (ihmins s c Δ σ σ' hs).typed_left
  have e4 : ∀ i, E[Δ] ⊢ ((is₁ i).map p.sigs).subst σ ≡ ((is₂ i).map p.sigs).subst σ' :
      (E.get (η.map p.sigs)).block.indexType ls s (fun q => ((ps₁ q).map p.sigs).subst σ)
        (fun i => ((is₁ i).map p.sigs).subst σ) i :=
    fun i => by
      rw [hblk]
      simpa [Inductive.map, Ctor.map, Field.map] using (ihis i Δ σ σ' hs).typed_left
  have e5 : E[Δ] ⊢ (maj₁.map p.sigs).subst σ ≡ (maj₂.map p.sigs).subst σ' :
      .ind (η.map p.sigs) s ls (fun q => ((ps₁ q).map p.sigs).subst σ)
        (fun i => ((is₁ i).map p.sigs).subst σ) := by
    simpa using (ihmaj Δ σ σ' hs).typed_left
  have e6 : E[Δ] ⊢ Inductive.motiveResult (((ms₁ s).map p.sigs).subst σ)
        (fun i => ((is₁ i).map p.sigs).subst σ) ((maj₁.map p.sigs).subst σ) ≡
      Inductive.motiveResult (((ms₂ s).map p.sigs).subst σ')
        (fun i => ((is₂ i).map p.sigs).subst σ') ((maj₂.map p.sigs).subst σ') : .sort l := by
    simpa using (ihres Δ σ σ' hs).typed_left
  have e0 : (E.get (η.map p.sigs)).block.RecAllowed l := by
    rw [hblk]; exact (Inductive.recAllowed_map _ _ _).mpr hal
  have D := Defeq.recrDF e0 e1 e2 e3 e4 e5 e6
  have hL := VOut2.left_refl hE hs.1 (ihres Δ σ σ' hs) (ihres Δ σ' σ' (hs.refl' hE))
  obtain ⟨hTT, hU, _⟩ := VOut2.sort_inv hE hs.1 hL
  obtain ⟨R, hR, hR'⟩ := hU.at_id hs.1
  refine ⟨_, R, hR, hR', ?_⟩
  simp only [Expr.map, Expr.subst, Inductive.motiveResult_map, Inductive.motiveResult_subst]
    at hR ⊢
  have happs : ∀ (X : Expr ζ 0 m) (ys : Fin (ι.nindices s) → Expr ζ 0 m), X.apps ys = X :=
    fun X ys => Expr.apps_eq_self_of_zero hi X ys
  have hT₁ : ∀ (X M : Expr ζ 0 m) (ys : Fin (ι.nindices s) → Expr ζ 0 m),
      Inductive.motiveResult X ys M = .app X M := fun X M ys => by
    simp only [Inductive.motiveResult, happs]
  simp only [Expr.apps_eq_self_of_zero hi] at hR
  have DR := D
  simp only [hT₁, happs] at DR
  -- the relation of the majors' type
  obtain ⟨Kq, Q, hQ, -, hMM⟩ := ihmaj Δ σ σ' hs
  simp only [Expr.map, Expr.subst] at hQ hMM
  have hIS : (fun i => ((is₁ i).map p.sigs).subst σ) = (fun i => (Fin.cast hi i).elim0) :=
    funext fun i => (Fin.cast hi i).elim0
  rw [hIS] at hQ e5
  -- the motive, related to itself
  obtain ⟨Km, Pm, hPm, -, hMS⟩ := VOut2.refl_left hE hs.1 (ihms s Δ σ σ' hs)
  simp only [Inductive.motiveType_map, Inductive.motiveType_subst] at hPm
  rw [motiveType_noIdx _ _ _ _ _ _ hi] at hPm
  -- the transfer from the case type of `c` to the motive's result
  have transfer : ∀ c : Fin (ι.nctors s),
      Q ((maj₁.map p.sigs).subst σ) (.ctor (η.map p.sigs) s c ls
        (fun q => ((ps₁ q).map p.sigs).subst σ) (fun f => (Fin.cast (hnull c).1 f).elim0)
        (fun f => (Fin.cast (hnull c).2 f).elim0)) →
      E ⊢ .recr (η.map p.sigs) s ls l (fun q => ((ps₁ q).map p.sigs).subst σ)
          (fun s => ((ms₁ s).map p.sigs).subst σ) (fun s c => ((mins₁ s c).map p.sigs).subst σ)
          (fun i => ((is₁ i).map p.sigs).subst σ) ((maj₁.map p.sigs).subst σ) ⤳ₓ*
        ((mins₁ s c).map p.sigs).subst σ →
      E ⊢ .recr (η.map p.sigs) s ls l (fun q => ((ps₂ q).map p.sigs).subst σ')
          (fun s => ((ms₂ s).map p.sigs).subst σ') (fun s c => ((mins₂ s c).map p.sigs).subst σ')
          (fun i => ((is₂ i).map p.sigs).subst σ') ((maj₂.map p.sigs).subst σ') ⤳ₓ*
        ((mins₂ s c).map p.sigs).subst σ' →
      R (.recr (η.map p.sigs) s ls l (fun q => ((ps₁ q).map p.sigs).subst σ)
          (fun s => ((ms₁ s).map p.sigs).subst σ) (fun s c => ((mins₁ s c).map p.sigs).subst σ)
          (fun i => ((is₁ i).map p.sigs).subst σ) ((maj₁.map p.sigs).subst σ))
        (.recr (η.map p.sigs) s ls l (fun q => ((ps₂ q).map p.sigs).subst σ')
          (fun s => ((ms₂ s).map p.sigs).subst σ') (fun s c => ((mins₂ s c).map p.sigs).subst σ')
          (fun i => ((is₂ i).map p.sigs).subst σ') ((maj₂.map p.sigs).subst σ')) := by
    intro c hq r1 r2
    have happ := TyB2.app_rel hE hs.1 hPm hMS hQ hq (tyB2_sort (K := lev l + 1) l (Nat.lt_succ_self _))
    obtain ⟨-, hUn, -⟩ := happ
    obtain ⟨P', hP1, hP2⟩ := hUn.at_id hs.1
    have eR : R = P' := TyB2.det_eq hE hR hP1 hs.1
    obtain ⟨Kc, Pc, hPc, -, hmins⟩ := ihmins s c Δ σ σ' hs
    simp only [Inductive.caseFnType_map, Inductive.caseFnType_subst] at hPc
    rw [caseFnType_nullary _ _ _ _ _ _ _ (hnull c).1 (hnull c).2, Inductive.iotaType, hT₁] at hPc
    have ePc : Pc = P' := TyB2.det_eq hE hPc hP2 hs.1
    exact TyB2.head2 hE hR hs.1 r1 DR.left r2 DR.right (by rw [eR, ← ePc]; exact hmins)
  have hhind : E[Δ] ⊢ .ind (η.map p.sigs) s ls (fun q => ((ps₁ q).map p.sigs).subst σ)
      (fun i => (Fin.cast hi i).elim0) : .sort (E.get (η.map p.sigs)).block.level{ls} :=
    Defeq.indDF (fun q => (e1 q).left) (fun i => (Fin.cast hi i).elim0)
  have hQ0 := hQ
  rw [TyB2_eq] at hQ0
  cases hQ0 with
  | prop hTp hP =>
    have hl0 : (E.get (η.map p.sigs)).block.level{ls} = .zero := (sort_uniq hE hs.1 hTp hhind).symm
    have hl0' : (E₀.get η).block.level{ls} = .zero := by rw [← hlevm]; exact hl0
    let c₀ : Fin (ι.nctors s) := ⟨0, hc0⟩
    have hst : (E.get (η.map p.sigs)).block.IsStructure s c₀ := by
      rw [hblk]; exact (hprop hl0' c₀).map p.sigs
    have hctorTy := Defeq.nullaryCtor (E := E) (Γ := Δ) (η := η.map p.sigs) (s := s) (c := c₀)
      (ls := ls) (fds := fun f => (Fin.cast (hnull c₀).1 f).elim0)
      (recFds := fun f => (Fin.cast (hnull c₀).2 f).elim0) (hE.entryWF _).block
      ⟨fun f => (Fin.cast (hnull c₀).1 f).elim0⟩ ⟨fun f => (Fin.cast (hnull c₀).2 f).elim0⟩
      (fun q => (e1 q).left)
    have hidx : ((E.get (η.map p.sigs)).block.ctors s c₀).targetIndex ls
        (fun q => ((ps₁ q).map p.sigs).subst σ) (fun f => (Fin.cast (hnull c₀).1 f).elim0) =
        (fun i => (Fin.cast hi i).elim0) := funext fun i => (Fin.cast hi i).elim0
    rw [hidx] at hctorTy
    have hq := (hP _ _).2 (Defeq.proofIrrel hTp e5.left hctorTy)
    exact transfer c₀ hq (recr_struct_nullary_red hst (hnull c₀).1)
      (recr_struct_nullary_red hst (hnull c₀).1)
  | ne _ _ hTe he _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ne he) .refl hTe
    subst this; cases he
  | univ l' hl' _ hTs _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.sort l') .refl hTs
    cases this
  | pi PA PB _ _ hTp _ _ _ _ _ _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.forallE _ _) .refl hTp
    cases this
  | ind PF hns hl hT hTi hF hresp hP =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) .refl hTi
    cases this
    obtain ⟨-, hIE⟩ := (hP _ _).1 hMM
    have hstk : ∀ {k : Nat} (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 k),
        StuckMin E (η.map p.sigs) s ls mins := fun _ c h => (hns s c h).elim
    cases hIE with
    | @ctor _ _ _ c _ _ _ _ _ _ h1 h2 _ _ _ _ =>
      have hM₁c := WHRedXS.defeq hE hs.1 h1 e5.left
      have hXc := ctor_nullary_defeq hE hs.1 hi (hnull c).1 (hnull c).2 (fun q => (e1 q).left)
        hM₁c.right
      have hq := (hP _ _).2 ⟨hM₁c.trans hXc, .ctor h1 .refl
        (fun f => (Fin.cast (hnull c).1 f).elim0) (fun f => (Fin.cast (hnull c).1 f).elim0)
        (fun f => (Fin.cast (hnull c).2 f).elim0) (fun f => (Fin.cast (hnull c).2 f).elim0)⟩
      exact transfer c hq ((WHRedXS.recr ⟨hstk _, c.pos⟩ h1).tail
        (iota_nullary (hnull c).1 (hnull c).2))
        ((WHRedXS.recr ⟨hstk _, c.pos⟩ h2).tail (iota_nullary (hnull c).1 (hnull c).2))
    | ne hn =>
      exact TyB2.reflect hE hR hs.1 DR (NeRX.recr hE hs.1 (hstk _) (hstk _)
        (fun q => ⟨_, e1 q⟩) (fun s => ⟨_, e2 s⟩) (fun s c => ⟨_, e3 s c⟩) (fun i => ⟨_, e4 i⟩)
        e5 hn)
  | struct hst PF hps hl hT hTi hF hresp hP =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) .refl hTi
    cases this
    rename_i c
    have heta := Checker.Slow.structure_eta hst hE hs.1 (fun q => (e1 q).left) e5.left
    have hreb : hst.rebuildTerm (η.map p.sigs) ls (fun q => ((ps₁ q).map p.sigs).subst σ)
        ((maj₁.map p.sigs).subst σ) = .ctor (η.map p.sigs) s c ls
          (fun q => ((ps₁ q).map p.sigs).subst σ) (fun f => (Fin.cast (hnull c).1 f).elim0)
          (fun f => (Fin.cast (hnull c).2 f).elim0) := by
      simp only [Inductive.IsStructure.rebuildTerm]
      congr 1
      funext f
      exact (Fin.cast (hnull c).1 f).elim0
    rw [hreb] at heta
    have hq := (hP _ _).2 ⟨heta, fun f => (Fin.cast (hnull c).1 f).elim0,
      fun f => (Fin.cast (hnull c).1 f).elim0⟩
    exact transfer c hq (recr_struct_nullary_red hst (hnull c).1)
      (recr_struct_nullary_red hst (hnull c).1)

end NaturalModel.Norm
