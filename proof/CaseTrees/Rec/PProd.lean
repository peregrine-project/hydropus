import CaseTrees.Indexed.NatBlock
import CaseTrees.TeleSimp

/-!
# `PProd` and `PUnit` as Metalean blocks

Lean's `below` types are built from `PProd` and `PUnit`:

* `structure PProd.{u, v} (α : Sort u) (β : Sort v) : Sort (max (max 1 u) v)` with
  `mk (fst : α) (snd : β)`;
* `inductive PUnit.{u} : Sort u | unit`.

The projections `PProd.fst`, `PProd.snd` are written with the recursor (Metalean has no primitive
projections): `fst p := PProd.rec (motive := fun _ => α) (fun a b => a) p`. The file gives the
blocks, their well-formedness, the terms, their typing, and the ι-reductions
`fst (mk a b) ⤳ a`, `snd (mk a b) ⤳ b`.
-/

namespace CaseTrees.Rec

open Metalean

/-! ## Blocks -/

abbrev pprodCtorSig : CtorSig 1 :=
  { nfields := 2, nrecFields := 0, recursiveArity := Fin.elim0, recursiveTarget := Fin.elim0 }

abbrev pprodSig : IndSig :=
  { nlevels := 2, nparams := 2, nsorts := 1, nindices := fun _ => 0, nctors := fun _ => 1,
    ctors := fun _ _ => pprodCtorSig }

abbrev punitCtorSig : CtorSig 1 :=
  { nfields := 0, nrecFields := 0, recursiveArity := Fin.elim0, recursiveTarget := Fin.elim0 }

abbrev punitSig : IndSig :=
  { nlevels := 1, nparams := 0, nsorts := 1, nindices := fun _ => 0, nctors := fun _ => 1,
    ctors := fun _ _ => punitCtorSig }

/-- The level `max (max 1 u) v` of `PProd.{u, v}`, over the block's two level parameters. -/
def pprodLevel {ℓ : Nat} (u v : Level ℓ) : Level ℓ := Level.max (Level.max .one u) v

/-- `PProd.{u, v} (α : Sort u) (β : Sort v) : Sort (max (max 1 u) v)`, `mk (fst : α) (snd : β)`. -/
@[reducible] def pprodBlock {ζ : Sigs} : Inductive ζ pprodSig where
  params := .snoc (.snoc .nil (.sort (.param 0))) (.sort (.param 1))
  indices _ := .nil
  level := pprodLevel (.param 0) (.param 1)
  ctors _ _ := {
    ordinary := fun f => match f with
      | ⟨0, _⟩ => ⟨.var ⟨0, by simp⟩, .param 0⟩
      | ⟨1, _⟩ => ⟨.var ⟨1, by simp⟩, .param 1⟩
    recursive := fun f => f.elim0
    targetIndices := fun i => i.elim0 }

/-- `PUnit.{u} : Sort u`, `unit`. -/
@[reducible] def punitBlock {ζ : Sigs} : Inductive ζ punitSig where
  params := .nil
  indices _ := .nil
  level := .param 0
  ctors _ _ := { ordinary := fun f => f.elim0, recursive := fun f => f.elim0,
                 targetIndices := fun i => i.elim0 }

variable {ζ : Sigs} {E : Env ζ}

theorem punitBlock_wf : InductiveWF E (punitBlock : Inductive ζ punitSig) :=
  ⟨.nil, fun _ => .nil, fun _ _ =>
    { ordinary := fun f => f.elim0, recursive := fun f => f.elim0,
      targetIndices := fun i => i.elim0 }⟩

theorem pprodBlock_wf : InductiveWF E (pprodBlock : Inductive ζ pprodSig) :=
  ⟨.snoc (.snoc .nil ⟨_, trivial, .sortDF⟩) ⟨_, trivial, .sortDF⟩,
    fun _ => .nil,
    fun _ _ => {
      ordinary := fun f => match f with
        | ⟨0, _⟩ => ⟨.var .sortDF, .inr fun ν => by
            simp only [pprodLevel, Level.eval_imax, Level.eval_max, Level.eval_one,
              Level.eval_param]
            simp only [Nat.max_def]
            split_ifs <;> omega⟩
        | ⟨1, _⟩ => ⟨.var (by simp! [Ctx.get]; exact .sortDF), .inr fun ν => by
            simp only [pprodLevel, Level.eval_imax, Level.eval_max, Level.eval_one,
              Level.eval_param]
            simp only [Nat.max_def]
            split_ifs <;> omega⟩
      recursive := fun f => f.elim0
      targetIndices := fun i => i.elim0 }⟩

/-! ## Terms -/

section Terms
variable (ηP : Head ζ (.inductive pprodSig)) (ηU : Head ζ (.inductive punitSig)) {ℓ n : Nat}

/-- `PProd.{u, v} A B`. -/
def pprodT (u v : Level ℓ) (A B : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ind ηP 0 ![u, v] ![A, B] Fin.elim0

/-- `PProd.mk.{u, v} (α := A) (β := B) a b`. -/
def mkT (u v : Level ℓ) (A B a b : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ctor ηP 0 0 ![u, v] ![A, B] ![a, b] Fin.elim0

/-- `PUnit.{u}`. -/
def punitT (u : Level ℓ) : Expr ζ ℓ n := .ind ηU 0 ![u] Fin.elim0 Fin.elim0

/-- `PUnit.unit.{u}`. -/
def unitT (u : Level ℓ) : Expr ζ ℓ n := .ctor ηU 0 0 ![u] Fin.elim0 Fin.elim0 Fin.elim0

/-- The minor premise `fun (a : A) (b : B) => a` (`i = 0`) or `… => b` (`i = 1`) of a
projection, over the case telescope of `PProd.rec` with motive `M`. -/
def projMinor (u v : Level ℓ) (A B M : Expr ζ ℓ n) (i : Fin 2) : Expr ζ ℓ n :=
  Ctx.lam (.var ⟨n + i.val, by omega⟩ : Expr ζ ℓ (n + 2 + 0 + 0))
    ((pprodBlock : Inductive ζ pprodSig).caseTele ηP ![u, v] ![A, B] (fun _ => M) 0 0)

/-- The constant motive `fun _ : PProd A B => R`. -/
def projMotive (u v : Level ℓ) (A B R : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .lam (pprodT ηP u v A B) R.wk

/-- A projection of `PProd`: `PProd.rec (motive := fun _ => R) (fun a b => a or b) p`, with `R`
the type of the projected component and `w` its level. -/
def projT (u v w : Level ℓ) (A B R : Expr ζ ℓ n) (i : Fin 2) (p : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .recr ηP 0 ![u, v] w ![A, B] (fun _ => projMotive ηP u v A B R)
    (fun _ _ => projMinor ηP u v A B (projMotive ηP u v A B R) i) Fin.elim0 p

/-- `PProd.fst p`. -/
def fstT (u v : Level ℓ) (A B p : Expr ζ ℓ n) : Expr ζ ℓ n := projT ηP u v u A B A 0 p

/-- `PProd.snd p`. -/
def sndT (u v : Level ℓ) (A B p : Expr ζ ℓ n) : Expr ζ ℓ n := projT ηP u v v A B B 1 p

end Terms

/-! ## Reduction -/

variable {ηP : Head ζ (.inductive pprodSig)} {ηU : Head ζ (.inductive punitSig)} {ℓ : Nat}

theorem projT_mk_whred (hb : (E.get ηP).block = pprodBlock) {n : Nat} (u v w : Level ℓ)
    (A B R a b : Expr ζ ℓ n) (i : Fin 2) :
    E ⊢ projT ηP u v w A B R i (mkT ηP u v A B a b) ⤳* ![a, b] i := by
  refine Relation.ReflTransGen.head (WHRed.iota (E := E) (η := ηP) (ls₁ := ![u, v])
    (ls₂ := ![u, v]) (l := w) (ps₁ := ![A, B]) (ps₂ := ![A, B])
    (ms := fun _ => projMotive ηP u v A B R)
    (mins := fun _ _ => projMinor ηP u v A B (projMotive ηP u v A B R) i)
    (s := 0) (c := 0) (is := Fin.elim0) (fds := ![a, b]) (recFds := Fin.elim0)) ?_
  rw [hb]
  unfold Inductive.iotaRhs projMinor
  rw [← Expr.apps_append, ← Expr.apps_append]
  refine CaseTrees.lam_apps_whred'' _ (by simp only [Nat.add_assoc]) _ _ ?_
  simp only [Expr.subst]
  fin_cases i <;> simp [Fin.append, Fin.addCases]

theorem fstT_mk_whred (hb : (E.get ηP).block = pprodBlock) {n : Nat} (u v : Level ℓ)
    (A B a b : Expr ζ ℓ n) : E ⊢ fstT ηP u v A B (mkT ηP u v A B a b) ⤳* a :=
  projT_mk_whred hb u v u A B A a b 0

theorem sndT_mk_whred (hb : (E.get ηP).block = pprodBlock) {n : Nat} (u v : Level ℓ)
    (A B a b : Expr ζ ℓ n) : E ⊢ sndT ηP u v A B (mkT ηP u v A B a b) ⤳* b :=
  projT_mk_whred hb u v v A B B a b 1

/-! ## Typing -/

theorem pprodLevel_inst {u v : Level ℓ} :
    ((pprodBlock : Inductive ζ pprodSig).level){![u, v]} = pprodLevel u v :=
  Level.ext fun ν => by simp [Level.eval_inst, pprodLevel]

theorem pprodT_typed (hb : (E.get ηP).block = pprodBlock) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {u v : Level ℓ} {A B : Expr ζ ℓ n} (hA : E[Γ] ⊢ A : .sort u) (hB : E[Γ] ⊢ B : .sort v) :
    E[Γ] ⊢ pprodT ηP u v A B : .sort (pprodLevel u v) := by
  have h := Defeq.indDF (E := E) (Γ := Γ) (η := ηP) (s := 0) (ls := ![u, v])
    (ps₁ := ![A, B]) (ps₂ := ![A, B]) (is₁ := Fin.elim0) (is₂ := Fin.elim0) ?_ (fun i => i.elim0)
  · rw [hb] at h
    exact h
  · intro p
    rw [hb]
    fin_cases p
    · exact hA
    · exact hB

theorem punitT_typed (hb : (E.get ηU).block = punitBlock) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {u : Level ℓ} : E[Γ] ⊢ punitT ηU u : .sort u := by
  have h := Defeq.indDF (E := E) (Γ := Γ) (η := ηU) (s := 0) (ls := ![u])
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (is₁ := Fin.elim0) (is₂ := Fin.elim0)
    (fun p => p.elim0) (fun i => i.elim0)
  rw [hb] at h
  exact h

theorem unitT_typed (hE : EnvWF E) (_hb : (E.get ηU).block = punitBlock) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {u : Level ℓ} : E[Γ] ⊢ unitT ηU u : punitT ηU u := by
  have h := Defeq.nullaryCtor (E := E) (Γ := Γ) (η := ηU) (s := 0) (c := 0) (ls := ![u])
    (ps := Fin.elim0) (fds := Fin.elim0) (recFds := Fin.elim0) (hE.entryWF ηU).block
    (by infer_instance) (by infer_instance) (fun p => p.elim0)
  unfold unitT punitT
  convert h using 2

theorem mkT_typed (hb : (E.get ηP).block = pprodBlock) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {u v : Level ℓ} {A B a b : Expr ζ ℓ n} (hA : E[Γ] ⊢ A : .sort u) (hB : E[Γ] ⊢ B : .sort v)
    (ha : E[Γ] ⊢ a : A) (hb' : E[Γ] ⊢ b : B) : E[Γ] ⊢ mkT ηP u v A B a b : pprodT ηP u v A B := by
  have h := Defeq.ctorDF (E := E) (Γ := Γ) (η := ηP) (s := 0) (c := 0) (ls := ![u, v])
    (ps₁ := ![A, B]) (ps₂ := ![A, B]) (fds₁ := ![a, b]) (fds₂ := ![a, b])
    (recFds₁ := Fin.elim0) (recFds₂ := Fin.elim0)
    (fieldLevels := ![u, v]) (recFieldLevels := Fin.elim0) ?_ ?_ (fun f => f.elim0) ?_
    (fun f => f.elim0) ?_
  · unfold mkT pprodT
    convert h using 2
  · intro p; rw [hb]; fin_cases p
    · exact hA
    · exact hB
  · intro f; rw [hb]; fin_cases f
    · exact ha
    · exact hb'
  · intro f; rw [hb]; fin_cases f
    · exact hA
    · exact hB
  · have h := pprodT_typed hb hA hB
    rw [hb]
    unfold pprodT at h
    convert h using 2
    exact pprodLevel_inst

/-! ## Constant motives -/

theorem constLam_app_whred {n : Nat} (t R x : Expr ζ ℓ n) :
    E ⊢ Expr.app (.lam t R.wk) x ⤳* R := by
  refine Relation.ReflTransGen.single ?_
  have h := WHRed.beta (E := E) (t := t) (e' := R.wk) (a := x)
  rwa [Expr.inst_wk] at h

theorem constLam_subst {m n : Nat} (σ : Subst ζ ℓ m n) (t R : Expr ζ ℓ m) :
    (Expr.lam t R.wk).subst σ = .lam (t.subst σ) (R.subst σ).wk := by
  simp only [Expr.subst, Expr.wk_subst_lift]

theorem constLam_wkN {n : Nat} (t R : Expr ζ ℓ n) (k : Nat) :
    (Expr.lam t R.wk).wkN k = .lam (t.wkN k) (R.wkN k).wk := by
  rw [Expr.wkN_eq_subst, constLam_subst, ← Expr.wkN_eq_subst, ← Expr.wkN_eq_subst]

/-! ## Typing of the projections -/

theorem projMotive_typed (hb : (E.get ηP).block = pprodBlock) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {u v w : Level ℓ} {A B R : Expr ζ ℓ n} (hA : E[Γ] ⊢ A : .sort u) (hB : E[Γ] ⊢ B : .sort v)
    (hR : E[Γ] ⊢ R : .sort w) :
    E[Γ] ⊢ projMotive ηP u v A B R :
      (E.get ηP).block.motiveType ηP ![u, v] ![A, B] w 0 := by
  have h : E[Γ] ⊢ projMotive ηP u v A B R : .forallE (pprodT ηP u v A B) (.sort w) :=
    Defeq.lamDF (pprodT_typed hb hA hB) .sortDF .sortDF (hR.wk _) (hR.wk _)
  rw [hb]
  convert h using 1
  show Expr.forallE (.ind ηP 0 ![u, v] (fun i => (![A, B] i).wkN 0) _) (.sort w) = _
  unfold pprodT
  congr 2
  funext i; fin_cases i

theorem recAllowedP (hb : (E.get ηP).block = pprodBlock) (u v w : Level ℓ) :
    (E.get ηP).block.RecAllowed w := by
  rw [hb]
  refine Or.inl (Or.inr fun ν => ?_)
  simp [pprodLevel, Level.eval_max, Level.one]

theorem projT_typed (hE : EnvWF E) (hb : (E.get ηP).block = pprodBlock) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {u v w : Level ℓ} {A B R p : Expr ζ ℓ n} {i : Fin 2}
    (hA : E[Γ] ⊢ A : .sort u) (hB : E[Γ] ⊢ B : .sort v) (hR : E[Γ] ⊢ R : .sort w)
    (hi : E[Γ ++ (pprodBlock : Inductive ζ pprodSig).caseTele ηP ![u, v] ![A, B]
      (fun _ => projMotive ηP u v A B R) 0 0] ⊢
        .var ⟨n + i.val, by show n + i.val < n + 2 + 0 + 0; omega⟩ : R.wkN 2)
    (hp : E[Γ] ⊢ p : pprodT ηP u v A B) :
    E[Γ] ⊢ projT ηP u v w A B R i p : R := by
  have hBlk := (hE.entryWF ηP).block
  have hmot := projMotive_typed hb hA hB hR
  have hps : ∀ q, E[Γ] ⊢ ![A, B] q : (E.get ηP).block.paramType ![u, v] ![A, B] q := by
    intro q; rw [hb]; fin_cases q
    · exact hA
    · exact hB
  have hms : ∀ s, E[Γ] ⊢ (fun _ => projMotive ηP u v A B R) s :
      (E.get ηP).block.motiveType ηP ![u, v] ![A, B] w s := by
    intro s; obtain rfl : s = 0 := Subsingleton.elim _ _; exact hmot
  have hctx := ((hBlk.caseTele (s := 0) (c := 0) hΓ hps hms).appendCtxWF hΓ)
  have hcase := hBlk.caseType_typed (s := 0) (c := 0) (ls := ![u, v]) (l := w)
    (ps := ![A, B]) (ms := fun _ => projMotive ηP u v A B R) hΓ hps hms
  obtain ⟨x, hct⟩ : ∃ x, (E.get ηP).block.caseType ηP ![u, v] ![A, B]
      (fun _ => projMotive ηP u v A B R) 0 0
      = .app (.lam ((pprodT ηP u v A B).wkN 2) (R.wkN 2).wk) x := by
    refine ⟨.ctor ηP 0 0 ![u, v] ((pprodSig.ctors 0 0).caseParams ![A, B])
      (pprodSig.ctors 0 0).caseOrdinary (pprodSig.ctors 0 0).caseRecursive, ?_⟩
    rw [hb]
    unfold Inductive.caseType Inductive.motiveResult
    congr 1
    rw [← constLam_wkN]
    rfl
  rw [hct] at hcase
  have hβ := WHRedS.defeq hE hctx (constLam_app_whred _ _ x) hcase
  have hbody := Defeq.defeqDF hβ.symm (by rw [hb]; exact hi)
  rw [← hct] at hbody
  have hmin : E[Γ] ⊢ projMinor ηP u v A B (projMotive ηP u v A B R) i :
      (E.get ηP).block.caseFnType ηP ![u, v] ![A, B] (fun _ => projMotive ηP u v A B R) 0 0 := by
    unfold Inductive.caseFnType projMinor
    have h := Ctx.lam_congr hctx hbody
    rw [hb] at h ⊢
    exact h
  have hmins : ∀ s c, E[Γ] ⊢ (fun _ _ => projMinor ηP u v A B (projMotive ηP u v A B R) i) s c :
      (E.get ηP).block.caseFnType ηP ![u, v] ![A, B] (fun _ => projMotive ηP u v A B R) s c := by
    intro s c
    obtain rfl : s = 0 := Subsingleton.elim _ _
    obtain rfl : c = 0 := Subsingleton.elim _ _
    exact hmin
  have hmotF : E[Γ] ⊢ projMotive ηP u v A B R : .forallE (pprodT ηP u v A B) (.sort w) :=
    Defeq.lamDF (pprodT_typed hb hA hB) .sortDF .sortDF (hR.wk _) (hR.wk _)
  have hp' : E[Γ] ⊢ p : .ind ηP 0 ![u, v] ![A, B] Fin.elim0 := hp
  have hres : E[Γ] ⊢ Inductive.motiveResult (projMotive ηP u v A B R) Fin.elim0 p : .sort w :=
    Defeq.appDF (pprodT_typed hb hA hB) .sortDF hmotF hp .sortDF
  have hrec := Defeq.recrDF (ps₂ := ![A, B]) (is₂ := Fin.elim0) (recAllowedP hb u v w)
    hps hms hmins (fun i => i.elim0) hp' hres
  have hβr := WHRedS.defeq hE hΓ (constLam_app_whred _ R p) hres
  exact Defeq.defeqDF hβr hrec

theorem projVar_typed (hE : EnvWF E) (hb : (E.get ηP).block = pprodBlock) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {u v : Level ℓ} {A B R : Expr ζ ℓ n} (i : Fin 2)
    (hA : E[Γ] ⊢ A : .sort u) (hB : E[Γ] ⊢ B : .sort v) :
    E[Γ ++ (pprodBlock : Inductive ζ pprodSig).caseTele ηP ![u, v] ![A, B]
      (fun _ => projMotive ηP u v A B R) 0 0] ⊢
        .var ⟨n + i.val, by show n + i.val < n + 2 + 0 + 0; omega⟩ : (![A, B] i).wkN 2 := by
  have hBlk := (hE.entryWF ηP).block
  have hps : ∀ q, E[Γ] ⊢ ![A, B] q : (E.get ηP).block.paramType ![u, v] ![A, B] q := by
    intro q; rw [hb]; fin_cases q
    · exact hA
    · exact hB
  have h := hBlk.caseOrdinary_typed (s := 0) (c := 0) (ms := fun _ => projMotive ηP u v A B R)
    (ls := ![u, v]) i hps
  rw [hb] at h
  convert h using 1 <;> fin_cases i <;> rfl

theorem fstT_typed (hE : EnvWF E) (hb : (E.get ηP).block = pprodBlock) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {u v : Level ℓ} {A B p : Expr ζ ℓ n}
    (hA : E[Γ] ⊢ A : .sort u) (hB : E[Γ] ⊢ B : .sort v) (hp : E[Γ] ⊢ p : pprodT ηP u v A B) :
    E[Γ] ⊢ fstT ηP u v A B p : A :=
  projT_typed hE hb hΓ hA hB hA (projVar_typed (R := A) hE hb 0 hA hB) hp

theorem sndT_typed (hE : EnvWF E) (hb : (E.get ηP).block = pprodBlock) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {u v : Level ℓ} {A B p : Expr ζ ℓ n}
    (hA : E[Γ] ⊢ A : .sort u) (hB : E[Γ] ⊢ B : .sort v) (hp : E[Γ] ⊢ p : pprodT ηP u v A B) :
    E[Γ] ⊢ sndT ηP u v A B p : B :=
  projT_typed hE hb hΓ hA hB hB (projVar_typed (R := B) hE hb 1 hA hB) hp

/-! ## Substitution -/

section Subst
variable {m n : Nat} (σ : Subst ζ ℓ m n)

theorem pprodT_subst (u v : Level ℓ) (A B : Expr ζ ℓ m) :
    (pprodT ηP u v A B).subst σ = pprodT ηP u v (A.subst σ) (B.subst σ) := by
  unfold pprodT; simp only [Expr.subst]
  congr 1
  · funext i; fin_cases i <;> rfl
  · funext i; exact i.elim0

theorem punitT_subst (u : Level ℓ) : (punitT ηU u : Expr ζ ℓ m).subst σ = punitT ηU u := by
  unfold punitT; simp only [Expr.subst]
  congr 1 <;> funext i <;> exact i.elim0

theorem unitT_subst (u : Level ℓ) : (unitT ηU u : Expr ζ ℓ m).subst σ = unitT ηU u := by
  unfold unitT; simp only [Expr.subst]
  congr 1 <;> funext i <;> exact i.elim0

theorem mkT_subst (u v : Level ℓ) (A B a b : Expr ζ ℓ m) :
    (mkT ηP u v A B a b).subst σ =
      mkT ηP u v (A.subst σ) (B.subst σ) (a.subst σ) (b.subst σ) := by
  unfold mkT; simp only [Expr.subst]
  congr 1
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl
  · funext i; exact i.elim0

theorem projMotive_subst (u v : Level ℓ) (A B R : Expr ζ ℓ m) :
    (projMotive ηP u v A B R).subst σ =
      projMotive ηP u v (A.subst σ) (B.subst σ) (R.subst σ) := by
  unfold projMotive
  rw [constLam_subst, pprodT_subst]

theorem projT_subst (u v w : Level ℓ) (A B R : Expr ζ ℓ m) (i : Fin 2) (p : Expr ζ ℓ m) :
    (projT ηP u v w A B R i p).subst σ =
      projT ηP u v w (A.subst σ) (B.subst σ) (R.subst σ) i (p.subst σ) := by
  unfold projT; simp only [Expr.subst]
  congr 1
  · funext i; fin_cases i <;> rfl
  · funext s; exact projMotive_subst σ u v A B R
  · funext s c
    unfold projMinor
    rw [(Inductive.caseTele_subst (I := (pprodBlock : Inductive ζ pprodSig)) (η := ηP)
        (ls := ![u, v]) (ps := ![A, B]) (ms := fun _ => projMotive ηP u v A B R) _ _ σ).lam,
      CtorSig.liftCaseSubst]
    congr 1
    · show (σ.liftN 2) ⟨m + i.val, by omega⟩ = _
      rw [CaseTrees.TeleSimp.liftN_above σ (m + i.val) (by omega) (by omega)]
      congr 2
      omega
  · funext i; exact i.elim0

end Subst

end CaseTrees.Rec
