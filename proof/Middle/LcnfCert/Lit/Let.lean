import EraseProof.Simulation.Cases
import NaturalModel.LitSmall.Facts
import Middle.LcnfCert.Lit.Sim

/-!
# A literal by a constant in the source term

The eraser refuses a large literal `k`. `wrapL nm ks b` is the term `let x := c_k; …` in which every literal `k` of the list `ks` is a variable
bound to a constant `c_k` (`nm k`), whose definition is `k`. With `let`, the term is typed also where a proof needs that `x` is `k`. An erasure
of `wrapL nm ks b` gives an erasure of `b` with the numerals of the literals (`wrapL_erases`): the λ□ terms of the constants are replaced by the
numerals (`unwrapL`). The numerals are not computed: `unwrapL_rel` is about `unwrapL` with closed terms that evaluate to them.
-/

open Lean Erasure EraseProof NaturalModel.LitSmall
open Metalean (Defeq EnvWF)

namespace LcnfGen.Lit

local notation "[]" => List.nil

/-! ## The source terms -/

/-- `b` with the bound variable `d` in place of the literal `K`. -/
def absL (K : Nat) : Expr → Nat → Expr
  | .lit (.natVal k), d => if k = K then .bvar d else .lit (.natVal k)
  | .app f a, d => .app (absL K f d) (absL K a d)
  | .lam n t b bi, d => .lam n (absL K t d) (absL K b (d + 1)) bi
  | .forallE n t b bi, d => .forallE n (absL K t d) (absL K b (d + 1)) bi
  | .letE n t v b nd, d => .letE n (absL K t d) (absL K v d) (absL K b (d + 1)) nd
  | .mdata m e, d => .mdata m (absL K e d)
  | .proj S i e, d => .proj S i (absL K e d)
  | .bvar i, _ => .bvar i
  | .const c us, _ => .const c us
  | .sort u, _ => .sort u
  | .fvar x, _ => .fvar x
  | .mvar x, _ => .mvar x
  | .lit (.strVal s), _ => .lit (.strVal s)

theorem absL_inst (K : Nat) : ∀ (b : Expr) (d : Nat), AbsFV.LBV d b → (absL K b d).instantiate1' (.lit (.natVal K)) d = b
  | .lit (.natVal k), d, _ => by
    simp only [absL]
    split
    · rename_i h; subst h; simp [Expr.instantiate1', Expr.liftLooseBVars']
    · rfl
  | .app f a, d, h => by simp only [absL, Expr.instantiate1', absL_inst K f d h.1, absL_inst K a d h.2]
  | .lam _ t b _, d, h => by simp only [absL, Expr.instantiate1', absL_inst K t d h.1, absL_inst K b (d + 1) h.2]
  | .forallE _ t b _, d, h => by simp only [absL, Expr.instantiate1', absL_inst K t d h.1, absL_inst K b (d + 1) h.2]
  | .letE _ t v b _, d, h => by
    simp only [absL, Expr.instantiate1', absL_inst K t d h.1, absL_inst K v d h.2.1, absL_inst K b (d + 1) h.2.2]
  | .mdata _ e, d, h => by simp only [absL, Expr.instantiate1', absL_inst K e d h]
  | .proj _ _ e, d, h => by simp only [absL, Expr.instantiate1', absL_inst K e d h]
  | .bvar i, d, h => by
    have h : i < d := h
    simp only [absL, Expr.instantiate1', h, ite_true]
  | .const .., _, _ | .sort _, _, _ | .fvar _, _, _ | .mvar _, _, _ | .lit (.strVal _), _, _ => rfl

theorem absL_lbv (K : Nat) : ∀ (b : Expr) (d : Nat), AbsFV.LBV d b → AbsFV.LBV (d + 1) (absL K b d)
  | .lit (.natVal k), d, _ => by
    simp only [absL]
    split
    · exact Nat.lt_succ_self d
    · trivial
  | .app f a, d, h => ⟨absL_lbv K f d h.1, absL_lbv K a d h.2⟩
  | .lam _ t b _, d, h => ⟨absL_lbv K t d h.1, absL_lbv K b (d + 1) h.2⟩
  | .forallE _ t b _, d, h => ⟨absL_lbv K t d h.1, absL_lbv K b (d + 1) h.2⟩
  | .letE _ t v b _, d, h => ⟨absL_lbv K t d h.1, absL_lbv K v d h.2.1, absL_lbv K b (d + 1) h.2.2⟩
  | .mdata _ e, d, h => absL_lbv K e d h
  | .proj _ _ e, d, h => absL_lbv K e d h
  | .bvar i, d, h => Nat.lt_succ_of_lt h
  | .const .., _, _ | .sort _, _, _ | .fvar _, _, _ | .mvar _, _, _ | .lit (.strVal _), _, _ => trivial

/-- `let x := c_k; …` for each literal `k` of the list. -/
def wrapL (nm : Nat → Name) : List Nat → Expr → Expr
  | [], b => b
  | K :: Ks, b => .letE `n (.const ``Nat []) (.const (nm K) []) (absL K (wrapL nm Ks b) 0) false

theorem wrapL_lbv (nm : Nat → Name) {b : Expr} (hb : AbsFV.LBV 0 b) : ∀ Ks, AbsFV.LBV 0 (wrapL nm Ks b)
  | [] => hb
  | K :: Ks => ⟨trivial, trivial, absL_lbv K _ 0 (wrapL_lbv nm hb Ks)⟩

/-! ## The λ□ terms -/

/-- The bodies of the leading `let`s, one for each literal, with the term `s k` in place of the variable. -/
def unwrapL (s : Nat → LBTerm) : List Nat → LBTerm → Option LBTerm
  | [], r => some r
  | K :: Ks, .letIn _ _ r => unwrapL s Ks (csubst (s K) 0 r)
  | _ :: _, _ => none

/-- The term starts with `n` nested `let`s. -/
def letDepth : Nat → LBTerm → Bool
  | 0, _ => true
  | n + 1, .letIn _ _ b => letDepth n b
  | _ + 1, _ => false

theorem letDepth_csubst (a : LBTerm) : ∀ (n : Nat) (t : LBTerm) (k : Nat), letDepth n t = true → letDepth n (csubst a k t) = true
  | 0, _, _, _ => rfl
  | n + 1, .letIn _ _ b, k, h => by simp only [EraseProof.csubst, letDepth] at h ⊢; exact letDepth_csubst a n b (k + 1) h
  | _ + 1, .box, _, h | _ + 1, .bvar _, _, h | _ + 1, .fvar _, _, h | _ + 1, .lambda _ _, _, h | _ + 1, .app _ _, _, h
  | _ + 1, .const _, _, h | _ + 1, .construct _ _ _, _, h | _ + 1, .case _ _ _, _, h | _ + 1, .proj _ _, _, h
  | _ + 1, .fix _ _, _, h | _ + 1, .prim _, _, h => by cases h

/-- `unwrapL` with compact terms is related to `unwrapL` with numerals. -/
theorem unwrapL_rel {C : GlobalDeclarations} {i : InductiveId} {s : Nat → LBTerm} :
    ∀ (Ks : List Nat), (∀ k ∈ Ks, closedn 0 (s k) = true ∧ (∀ y, hasFVar y (s k) = false) ∧ LBEval defaultFlags C (s k) (LM.Init.numL i k)) →
      ∀ {r r₂ u₂ : LBTerm}, LitR C i r r₂ → letDepth Ks.length r = true → unwrapL s Ks r₂ = some u₂ →
      ∃ u, unwrapL (LM.Init.numL i) Ks r = some u ∧ LitR C i u u₂
  | [], _, r, r₂, u₂, h, _, hu => by cases hu; exact ⟨r, rfl, h⟩
  | K :: Ks, hs, r, r₂, u₂, h, hd, hu => by
    cases h with
    | letIn hv hb =>
      obtain ⟨h1, h2, h3⟩ := hs K (.head _)
      exact unwrapL_rel Ks (fun k hk => hs k (.tail _ hk)) (LitR.csubst (.lit rfl h1 h2 h3) hb 0) (letDepth_csubst _ _ _ 0 hd) hu
    | @lit _ _ k e => subst e; cases k <;> cases hd
    | _ => cases hd

/-! ## The erasure -/

theorem natLB_numL (iid : InductiveId) : ∀ k, natLB iid k = LM.Init.numL iid k
  | 0 => rfl
  | k + 1 => by show LBTerm.app _ (natLB iid k) = LBTerm.app _ (LM.Init.numL iid k); rw [natLB_numL iid k]

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo} {σ : EvalEnv} {lps : List Name}

/-- An erasure of `let x := c; b`, where the definition of `c` is the literal `K`, gives an erasure of `b` with `K` for `x`. -/
theorem inst_lit (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) {c x : Name} {Ty b : Expr} {nd : Bool}
    {ci : ConstantInfo} {K : Nat} (hu : σ.unfold? c = some (ci, .lit (.natVal K))) {iid : InductiveId}
    (hid : IndIdOf σ ``Nat = some iid) {t T : Metalean.Expr ζ lps.length 0} {na : BinderName} {v' b' : LBTerm}
    (he : TrM E B lps .nil [] (.letE x Ty (.const c []) b nd) t) (ht : E[.nil] ⊢ t : T)
    (her : Erases E B lps σ .nil [] (.letE x Ty (.const c []) b nd) (.letIn na v' b')) :
    (∃ t₁, TrM E B lps .nil [] (b.instantiate1' (.lit (.natVal K))) t₁ ∧ ∃ U, E[.nil] ⊢ t₁ : U) ∧
      Erases E B lps σ .nil [] (b.instantiate1' (.lit (.natVal K))) (csubst (natLB iid K) 0 b') := by
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hord := henv.metaOrderOK
  have hv : SrcEval σ (SrcConv E B lps) (.const c []) (.lit (.natVal K)) := .delta hu .lit
  obtain ⟨tv, htv, ⟨V, htvV⟩, tb₁, htb₁, hTb₁, b₂, hb₂, ⟨U₂, hb₂T⟩⟩ :
      ∃ tv, TrM E B lps .nil [] (.lit (.natVal K)) tv ∧ (∃ V, E[.nil] ⊢ tv : V) ∧
        ∃ tb₁, TrM E B lps .nil [] (b.instantiate1' (.lit (.natVal K))) tb₁ ∧
        (∃ U, E[.nil] ⊢ tb₁ : U) ∧ ∃ b₂, TrM E B lps .nil (List.cons (none, .vlet tv) []) b b₂ ∧
          ∃ U, E[.nil] ⊢ b₂ : U := by
    generalize hx : Expr.letE x Ty (.const c []) b nd = y at he
    cases he with
    | letE _ hv' hb' =>
      cases hx
      obtain ⟨r, -, hvT, hbr, -⟩ := ht.letE_inv
      rw [Metalean.Expr.inst_wk] at hbr
      obtain ⟨tv, htv, hdv⟩ := SrcEval.defeq henv hE hsub hv' hvT hv
      have hL := SrcDefeq.LocRel.cons (Γ₁ := .nil) (Γ₂ := .nil) SrcDefeq.LocRel.nil (.leaf hdv)
      obtain ⟨b₂, hb₂, hcb⟩ := SrcDefeq.PreTr.replace (InstPre.PreTr.ofTrM hb') hL
      have hd1 := DCong.defeq hE not_false hcb hok (DCong.CtxConv.refl hok) hbr
      have hb₂' := InstPre.PreTr.recover hord hb₂ (InstPre.Thin.id _) hok
        ⟨r, by rw [Metalean.Expr.rename_id]; exact hd1.right⟩
      obtain ⟨tb₁, htb₁, hdb⟩ := TrM.inst_let hE hok hord hb₂' htv hd1.right
      exact ⟨tv, htv, ⟨_, hdv.right⟩, tb₁, htb₁, ⟨_, hdb.left⟩, b₂, hb₂', ⟨_, hd1.right⟩⟩
    | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | _ => cases hx
  refine ⟨⟨tb₁, htb₁, hTb₁⟩, ?_⟩
  generalize hx : Expr.letE x Ty (.const c []) b nd = y at her
  generalize hz : LBTerm.letIn na v' b' = z at her
  cases her with
  | letE hv₀ hv₀T herv herb =>
    cases hx; cases hz
    obtain ⟨T₀, hT₀⟩ := hv₀T
    obtain ⟨tv', htv', hdv'⟩ := SrcEval.defeq henv hE hsub hv₀ hT₀ hv
    have hv₀tv := SrcDefeq.dtrans hE hdv' (SimCases.trM_defeq hE htv' htv hdv'.right htvV)
    exact SimCases.inst_let henv hE hsub .lit herb hb₂ hb₂T hv₀tv htv (erases_lit hid K)
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix =>
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | bvar | fvar | lam | app | const | fixVar | constFix | proj | litZero | litSucc | mdata => cases hx
  | box => cases hz

/-- **An erasure of `wrapL nm Ks b` gives an erasure of `b`**, with the numerals of the literals. -/
theorem wrapL_erases (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) {nm : Nat → Name} {iid : InductiveId}
    (hid : IndIdOf σ ``Nat = some iid) {b : Expr} (hb : AbsFV.LBV 0 b) : ∀ (Ks : List Nat),
    (∀ K ∈ Ks, ∃ ci, σ.unfold? (nm K) = some (ci, .lit (.natVal K))) →
    ∀ {t T : Metalean.Expr ζ lps.length 0} {r u : LBTerm}, TrM E B lps .nil [] (wrapL nm Ks b) t → E[.nil] ⊢ t : T →
      Erases E B lps σ .nil [] (wrapL nm Ks b) r → unwrapL (LM.Init.numL iid) Ks r = some u → Erases E B lps σ .nil [] b u
  | [], _, _, _, _, _, _, _, her, hu => by cases hu; exact her
  | K :: Ks, hK, t, T, r, u, he, ht, her, hu => by
    cases r with
    | letIn na v' b' =>
      replace hu : unwrapL (LM.Init.numL iid) Ks (csubst (LM.Init.numL iid K) 0 b') = some u := hu
      obtain ⟨ci, hci⟩ := hK K (.head _)
      obtain ⟨⟨t₁, ht₁, U, hU⟩, her₁⟩ := inst_lit henv hE hsub hci hid he ht her
      rw [absL_inst K _ 0 (wrapL_lbv nm hb Ks)] at ht₁ her₁
      rw [← natLB_numL] at hu
      exact wrapL_erases henv hE hsub hid hb Ks (fun K hK' => hK K (.tail _ hK')) ht₁ hU her₁ hu
    | _ => cases hu

end

end LcnfGen.Lit
