import NaturalModel.Er.Rel
import NaturalModel.Er.RSub

/-!
# The fundamental theorem for the erasure relation

`er_fundamental`: every erasure of a typed term realises it. The proof is an induction on the
relation `Er`, with inversion of the typing at each node (`Typing/Inversion.lean`); there is no
induction on Metalean's judgement.

`TyOK` is the correctness of the oracle for arities, in one direction. `HeadCases` are the cases of
the heads (constants, constructors, recursors, quotients), in semantic form: a node whose kept parts
are realised is realised by the erasure of its head.

The premise `Ep.Closed` is needed (`Er/Unclosed.lean`): the realizer of a function is a closed value,
and the erasure of a head can stand under a `λ`. It holds for `epOf N` (`epOf_closed`).
-/

set_option autoImplicit false

namespace NaturalModel.E4

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams)
open NaturalModel.Struct3

universe u

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  (S : AsmStruct M (kleene.{u} ρ))

variable (E H) in
/-- Correctness of the oracle for arities (one direction). -/
def TyOK (ty : ProofOracle ζ) : Prop :=
  ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) (e T : Expr ζ 0 n), ty Γ e = true → E[Γ] ⊢ e : T →
    ∀ γ, CtxVal E M H ν0 Γ γ → ArityC (M.decode (den E M H ν0 Γ T γ)).2

variable (E H) in
/-- **The cases of the heads**, in semantic form: a node whose kept parts are realised is realised
by the erasure of its head. These replace `OpenCases`; the proofs are those of `OC_all`,
`headOC_sub`, the quotient realizers and the given constants, with `erS Γ x` replaced by a
realizer of `x`. -/
structure HeadCases (Ep : ErParamsZ ζ) (A : Allow ζ) : Prop where
  const : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {P : (Fin n → M.Obj) → List LBTerm → Prop},
    EnvOK E H P Γ → E[Γ] ⊢ ok → ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl))
      (ls : Fin nl → Level 0) (T : Expr ζ 0 n), A.const η → E[Γ] ⊢ .const η ls : T →
      RealP E H S P Γ (.const η ls) T (Ep.cst η (zpat ls))
  ctor : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {P : (Fin n → M.Obj) → List LBTerm → Prop},
    EnvOK E H P Γ → E[Γ] ⊢ ok → ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts)
      (c : Fin (ι.nctors si)) (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 n)
      (fds : Fin (ι.ctors si c).nfields → Expr ζ 0 n)
      (recFds : Fin (ι.ctors si c).nrecFields → Expr ζ 0 n)
      (tf : Fin (ι.ctors si c).nfields → LBTerm) (tr : Fin (ι.ctors si c).nrecFields → LBTerm)
      (T : Expr ζ 0 n), A.ctor η → E[Γ] ⊢ .ctor η si c ls ps fds recFds : T →
      (∀ f T', E[Γ] ⊢ fds f : T' → RealP E H S P Γ (fds f) T' (tf f)) →
      (∀ f T', E[Γ] ⊢ recFds f : T' → RealP E H S P Γ (recFds f) T' (tr f)) →
      RealP E H S P Γ (.ctor η si c ls ps fds recFds) T
        (Ep.ctor η si.val c.val (List.ofFn tf ++ List.ofFn tr))
  recr : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {P : (Fin n → M.Obj) → List LBTerm → Prop},
    EnvOK E H P Γ → E[Γ] ⊢ ok → ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts)
      (ls : Fin ι.nlevels → Level 0) (l : Level 0) (ps : Fin ι.nparams → Expr ζ 0 n)
      (ms : Fin ι.nsorts → Expr ζ 0 n)
      (mins : (s' : Fin ι.nsorts) → Fin (ι.nctors s') → Expr ζ 0 n)
      (is : Fin (ι.nindices si) → Expr ζ 0 n) (maj : Expr ζ 0 n)
      (tm : (s' : Fin ι.nsorts) → Fin (ι.nctors s') → LBTerm) (tmaj : LBTerm) (T : Expr ζ 0 n),
      A.recr η → l.eval ν0 ≠ 0 → E[Γ] ⊢ .recr η si ls l ps ms mins is maj : T →
      (∀ s' c T', E[Γ] ⊢ mins s' c : T' → RealP E H S P Γ (mins s' c) T' (tm s' c)) →
      (∀ T', E[Γ] ⊢ maj : T' → RealP E H S P Γ maj T' tmaj) →
      RealP E H S P Γ (.recr η si ls l ps ms mins is maj) T
        (Ep.recr η si.val (List.flatten (List.ofFn fun s' => List.ofFn fun c => tm s' c)) tmaj)
  quotMk : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {P : (Fin n → M.Obj) → List LBTerm → Prop},
    EnvOK E H P Γ → E[Γ] ⊢ ok → ∀ (η : Head ζ .quot) (l : Level 0) (α r a T : Expr ζ 0 n)
      (ta : LBTerm), A.quot η → E[Γ] ⊢ .quotMk η l α r a : T →
      (∀ T', E[Γ] ⊢ a : T' → RealP E H S P Γ a T' ta) →
      RealP E H S P Γ (.quotMk η l α r a) T ta
  quotLift : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {P : (Fin n → M.Obj) → List LBTerm → Prop},
    EnvOK E H P Γ → E[Γ] ⊢ ok → ∀ (η : Head ζ .quot) (l₁ l₂ : Level 0)
      (α r β f h a T : Expr ζ 0 n) (tf ta : LBTerm), A.quot η → l₂.eval ν0 ≠ 0 →
      E[Γ] ⊢ .quotLift η l₁ l₂ α r β f h a : T →
      (∀ T', E[Γ] ⊢ f : T' → RealP E H S P Γ f T' tf) →
      (∀ T', E[Γ] ⊢ a : T' → RealP E H S P Γ a T' ta) →
      RealP E H S P Γ (.quotLift η l₁ l₂ α r β f h a) T (.app tf ta)

/-- **The fundamental theorem for the relation.** By induction on `Er`, with inversion of the
typing at each node; no induction on Metalean's judgement. -/
theorem er_fundamental (hE : EnvWF E) (HS : HeadSound E M H ν0) {Ep : ErParamsZ ζ}
    {pf ty : ProofOracle ζ} {A : Allow ζ} (hpf : OracleOK E pf) (hty : TyOK E H ty)
    (hc : Ep.Closed) (HC : HeadCases E H S Ep A) {m n : Nat} {Γ : Ctx ζ 0 0 n}
    {s : Subst ζ 0 m n} {e : Expr ζ 0 m} {tb : LBTerm} (h : Er Ep pf ty A (CvE E) Γ s e tb)
    (hΓ : E[Γ] ⊢ ok) (hs : ∀ v, ∃ T, E[Γ] ⊢ (s v) : T) {T : Expr ζ 0 n}
    (ht : E[Γ] ⊢ e.subst s : T) :
    RealP E H S (RSub E H S Γ s) Γ (e.subst s) T tb := by
  induction h with
  | @box m n Γ s e hb =>
    have hP := envOK_rsub (E := E) (H := H) S Γ s
    rcases Bool.or_eq_true_iff.1 hb with hp | hy
    · obtain ⟨l, hT⟩ := ht.regular
      exact realP_proof hE HS hP hΓ ht hT ((hpf _ _ _ _ hΓ ht hT).1 hp)
    · exact realP_arity S hE HS hP hΓ ht (hty _ _ _ hy ht)
  | @conv m n Γ s e e' tb hcv _ ih =>
    obtain ⟨T₀, hcv⟩ := hcv
    have hd : E[Γ] ⊢ e.subst s ≡ e'.subst s : T := Defeq.retype hE hΓ hcv ht
    exact realP_convTerm hE HS (envOK_rsub S Γ s) hΓ hd (ih hΓ hs hd.right)
  | var v => exact realP_varS S hE HS hΓ v ht
  | @app m n Γ s f a tf ta hp _ _ ihf iha =>
    have ht₀ : E[Γ] ⊢ .app (f.subst s) (a.subst s) : T := ht
    obtain ⟨t₁, t', hf, ha, hT⟩ := ht₀.app_inv
    obtain ⟨_, hπ⟩ := hf.regular
    obtain ⟨l₁, l₂, hd, hcod, _⟩ := hπ.forallE_ty_inv
    have hl : l₂.eval ν0 ≠ 0 := fun h0 => by
      have := (hpf _ _ _ _ hΓ (Defeq.app hf ha) (hcod.inst_congr ha)).2 h0
      exact Bool.false_ne_true (hp.symm.trans this)
    exact realP_typeEq S hE HS (envOK_rsub S Γ s) hΓ hT.symm
      (realP_app hE HS (envOK_rsub S Γ s) hΓ hd hcod ha hl (ihf hΓ hs hf) (iha hΓ hs ha))
  | @lam m n Γ s t b tb hp hb ih =>
    have ht₀ : E[Γ] ⊢ .lam (t.subst s) (b.subst s.lift) : T := ht
    obtain ⟨t', hdt, hbt, hT⟩ := ht₀.lam_inv
    obtain ⟨l₁, hd⟩ := hdt
    obtain ⟨l₂, hcod⟩ := hbt.regular
    have hπ : E[Γ] ⊢ .forallE (t.subst s) t' : .sort (l₁.imax l₂) := .forallEDF hd hcod hcod
    have hl : l₂.eval ν0 ≠ 0 := fun h0 => by
      have := (hpf _ _ _ _ hΓ (hT.conv ht₀) hπ).2
        (by rw [Level.eval_imax, h0, Nat.imax_zero_right])
      exact Bool.false_ne_true (hp.symm.trans this)
    have hΓt : E[Γ.snoc (t.subst s)] ⊢ ok := hΓ.snoc ⟨_, hd⟩
    have hs' : ∀ v, ∃ T, E[Γ.snoc (t.subst s)] ⊢ (s.lift v) : T := fun v => by
      cases v using Fin.lastCases with
      | last => exact ⟨_, by simpa [Subst.lift] using hΓt.var (Fin.last n)⟩
      | cast v =>
        obtain ⟨T, hT⟩ := hs v
        exact ⟨T.wk, by simpa [Subst.lift] using hT.wk (t.subst s)⟩
    refine realP_typeEq S hE HS (envOK_rsub S Γ s) hΓ hT.symm
      (realP_lam hE HS (envOK_rsub S Γ s) hΓ
        (fun γ σ x w hσ hw hr => rsub_lift S hE hΓ ⟨_, hd⟩ hσ hw hr) hd hcod hbt hl
        (fun γ σ hσ => ?_) (ih hΓt hs' hbt))
    rw [hσ.2.1]
    exact hb.closed hc
  | @lamP m n Γ s t b tb hp hcl =>
    obtain ⟨l, hT⟩ := ht.regular
    refine realP_lamP hE HS (envOK_rsub S Γ s) hΓ ht hT ((hpf _ _ _ _ hΓ ht hT).1 hp)
      fun γ σ hσ => ?_
    rw [hσ.2.1]
    exact hcl
  | @letE m n Γ s t v b va tb _ _ ihv ihb =>
    have ht₀ : E[Γ] ⊢ .letE (t.subst s) (v.subst s) (b.subst s.lift) : T := ht
    obtain ⟨r, _, hv, hb, hT⟩ := ht₀.letE_inv
    rw [subst_extend_eq] at hb
    have hs' : ∀ x, ∃ T, E[Γ] ⊢ (s.extend (v.subst s) x) : T := fun x => by
      cases x using Fin.lastCases with
      | last => exact ⟨_, by simpa [Subst.extend] using hv⟩
      | cast x => simpa [Subst.extend] using hs x
    exact realP_typeEq S hE HS (envOK_rsub S Γ s) hΓ hT.symm
      (realP_let_sub S hv (ihv hΓ hs hv) (ihb hΓ hs' hb))
  | @const m n Γ s kind nl η ls _ hA => exact HC.const (envOK_rsub S Γ s) hΓ η ls T hA ht
  | @ctor m n Γ s ι η si c ls ps fds recFds tf tr hA _ _ ihf ihr =>
    exact HC.ctor (envOK_rsub S Γ s) hΓ η si c ls _ _ _ tf tr T hA ht
      (fun f _ h => ihf f hΓ hs h) (fun f _ h => ihr f hΓ hs h)
  | @recr m n Γ s ι η si ls l ps ms mins is maj tm tmaj hp hA _ _ ihm ihmaj =>
    have ht₀ : E[Γ] ⊢ .recr η si ls l (fun p => (ps p).subst s) (fun i => (ms i).subst s)
      (fun i c => (mins i c).subst s) (fun i => (is i).subst s) (maj.subst s) : T := ht
    have hl : l.eval ν0 ≠ 0 := fun h0 => by
      cases ht₀.generation with
      | recr hT _ _ _ _ _ _ hres =>
        exact Bool.false_ne_true
          (hp.symm.trans ((hpf _ _ _ _ hΓ (hT.conv ht₀) hres.left).2 h0))
    exact HC.recr (envOK_rsub S Γ s) hΓ η si ls l _ _ _ _ _ tm tmaj T hA hl ht₀
      (fun s' c _ h => ihm s' c hΓ hs h) (fun _ h => ihmaj hΓ hs h)
  | @quotMk m n Γ s η l α r a ta hA _ ih =>
    exact HC.quotMk (envOK_rsub S Γ s) hΓ η l _ _ _ T ta hA ht (fun _ h => ih hΓ hs h)
  | @quotLift m n Γ s η l₁ l₂ α r β f h a tf ta hp hA _ _ ihf iha =>
    have ht₀ : E[Γ] ⊢ .quotLift η l₁ l₂ (α.subst s) (r.subst s) (β.subst s) (f.subst s)
      (h.subst s) (a.subst s) : T := ht
    have hl : l₂.eval ν0 ≠ 0 := fun h0 => by
      cases ht₀.generation with
      | quotLift hT _ _ hβ =>
        exact Bool.false_ne_true
          (hp.symm.trans ((hpf _ _ _ _ hΓ (hT.conv ht₀) hβ.left).2 h0))
    exact HC.quotLift (envOK_rsub S Γ s) hΓ η l₁ l₂ _ _ _ _ _ _ T tf ta hA hl ht₀
      (fun _ h => ihf hΓ hs h) (fun _ h => iha hΓ hs h)

/-- **The case of a closed term**: an erasure of a closed typed term evaluates, and every result is a
closed final value that realises the term. -/
theorem er_closed (hE : EnvWF E) (HS : HeadSound E M H ν0) {Ep : ErParamsZ ζ}
    {pf ty : ProofOracle ζ} {A : Allow ζ} (hpf : OracleOK E pf) (hty : TyOK E H ty)
    (hc : Ep.Closed) (HC : HeadCases E H S Ep A) {e T : Expr ζ 0 0} {tb : LBTerm}
    (h : Er Ep pf ty A (CvE E) Ctx.nil Subst.id e tb) (ht : E[.nil] ⊢ e : T) :
    Comp S (M.decode (den E M H ν0 .nil T Fin.elim0)) (den E M H ν0 .nil e Fin.elim0) tb := by
  have hsub : e.subst Subst.id = e := Expr.subst_id e
  have R := er_fundamental S hE HS hpf hty hc HC h .nil (fun v => Fin.elim0 v) (hsub.symm ▸ ht)
  rw [hsub] at R
  exact R Fin.elim0 List.nil ⟨trivial, rfl, by simp, fun v => Fin.elim0 v⟩

end NaturalModel.E4
