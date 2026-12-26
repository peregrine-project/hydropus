import EraseProof.Machine.Value

/-!
# The translation of a constructor or `Quot.mk` value

The simulation of a `let` substitutes a value into the body. `node_of_shapeM`: when the value has the
shape of a constructor or `Quot.mk` value (`ShapeM`), its Metalean translation is a constructor or
`Quot.mk` node.

Reference: the `eval_zeta` case of MetaRocq's `erases_correct`
(`erasure/theories/ErasureCorrectness.v:110`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- The translation of a value with the shape of a constructor or `Quot.mk` value is a
constructor or `Quot.mk` node (`RelInst.Node`). -/
theorem node_of_shapeM (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {a : Lean.Expr}
    {a₀ : Metalean.Expr ζ lps.length n} (hval : ShapeM σ a) (h : TrM E B lps Γ Δ a a₀) :
    RelInst.Node a₀ := by
  rcases hval with ⟨C, us, args, cv, rfl, hC, hlen⟩ | ⟨C, us, α, r, x, qv, rfl, hC, hk⟩
  · obtain ⟨ι, η, s, c, ls, ps, fds, recFds, rfl⟩ := RelInst.ctorNode_of_TrM henv hsub hC hlen h
    exact .inl ⟨_, _, _, _, _, _, _, _, rfl⟩
  · obtain ⟨η, hB⟩ := henv.lookup_quot (Extend.findDecl_sub hsub hC)
    rw [hk] at hB
    simp only [quotKindOf] at hB
    obtain ⟨bs', hlen', -, hsat⟩ := InstPre.PreTr.special_inv hB rfl (InstPre.PreTr.ofTrM h)
    cases hsat with
    | quotEta _ hlt => simp [quotArity] at hlen' hlt; omega
    | @quotMk _ α₀ r₀ x₀ rest _ u hu =>
      obtain rfl : rest = List.nil := by simpa using hlen'
      exact .inr ⟨_, _, _, _, _, rfl⟩

/-- Substituting an evaluated source value for a `let`-bound local whose denotation is
definitionally equal to the value's translation (`SimCases.inst_let` for `ErasesM`). -/
theorem inst_letM (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {val b : Lean.Expr} {b' val' : LBTerm} {v₀ tv b₀ T₀ U : Metalean.Expr ζ lps.length 0}
    (hval : SpecialSpine σ val → ShapeM σ val)
    (hb : ErasesM E B lps σ .nil ([(none, .vlet v₀)] : MLCtx ζ lps.length 0) b b')
    (htb : TrM E B lps .nil ([(none, .vlet tv)] : MLCtx ζ lps.length 0) b b₀) (hbU : E[.nil] ⊢ b₀ : U)
    (hv₀ : E[.nil] ⊢ v₀ ≡ tv : T₀) (htv : TrM E B lps .nil List.nil val tv)
    (hv : ErasesM E B lps σ .nil List.nil val val') :
    ErasesM E B lps σ .nil List.nil (b.instantiate1' val) (csubst val' 0 b') := by
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hord := henv.metaOrderOK
  have hty : ∀ c ci, findDecl σ.decls c = some ci → AbsFV.LBV 0 ci.type :=
    fun c ci h => (AbsFV.closed_types henv hsub c ci h).1
  have hcg : InstPre.Cg E (v₀.subst Metalean.Subst.id) tv := by
    rw [Metalean.Expr.subst_id]
    intro Γ₁ Γ₂
    cases Γ₁
    exact .leaf hv₀
  have W : InstPre.MLCtx.InstA E B lps val 0 Metalean.Subst.id ([(none, .vlet v₀)] : MLCtx ζ lps.length 0) List.nil := by
    constructor
    · intro i t ht
      cases i with
      | zero =>
        simp only [MLCtx.findB, MLDecl.denote, Option.some.injEq] at ht
        subst ht
        refine ⟨by omega, fun _ => ⟨tv, ?_, hcg⟩, by omega⟩
        rw [liftLooseBVars'_zero]; exact InstPre.PreTr.ofTrM htv
      | succ i => simp [MLCtx.findB] at ht
    · intro x t ht
      simp [MLCtx.findF] at ht
  have Ea : ErasesM E B lps σ .nil List.nil (val.liftLooseBVars' 0 0) val' := by
    rw [liftLooseBVars'_zero]; exact hv
  refine (ErasesM.instG hE hord hty (closed0M htv hv)).1 _ _ _ _ _ hb _ _ _ 0 _
    (fun _ => rfl) hok
    (Metalean.SubstWF.id hok) W Ea fun hs => ?_
  have hn := node_of_shapeM henv hsub (hval hs) htv
  have hhb : RelInst.HB E .nil v₀ := RelInst.HB.of_defeq_node hv₀ hn
  have hhb' : RelInst.HB E .nil tv := RelInst.HB.of_node hn
  refine ⟨hok, ?_, _, by simp [MLCtx.findB, MLDecl.denote], hhb⟩
  exact RelInst.PreTr.noHead hE hord (InstPre.PreTr.ofTrM htb) (ρ := Metalean.Ren.id)
    rfl hok (by rw [Metalean.Expr.rename_id]; exact hhb')
    ⟨_, by rw [Metalean.Expr.rename_id]; exact hbU⟩

/-- **`let`** (`SrcEvalM.zeta`). -/
theorem simM_zeta (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ)
    (hV : ValueSpecial σ (SrcConv E B lps)) (hR : ResDeps E B σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {x : Name} {Ty val val' b v : Lean.Expr} {nd : Bool}
    (hv : SrcEvalM σ (SrcConv E B lps) val val')
    (hb : SrcEvalM σ (SrcConv E B lps) (b.instantiate1' val') v)
    (ihv : SimM E B lps σ lenv val val') (ihb : SimM E B lps σ lenv (b.instantiate1' val') v) :
    SimM E B lps σ lenv (.letE x Ty val b nd) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hord := henv.metaOrderOK
  have hev : SrcEvalM σ (SrcConv E B lps) (.letE x Ty val b nd) v := .zeta hv hb
  obtain ⟨tv, htv, ⟨V, htvV⟩, tb₁, htb₁, hTb₁, b₂, hb₂, ⟨U₂, hb₂T⟩⟩ :
      ∃ tv, TrM E B lps .nil List.nil val' tv ∧ (∃ V, E[.nil] ⊢ tv : V) ∧
        ∃ tb₁, TrM E B lps .nil List.nil (b.instantiate1' val') tb₁ ∧
        (∃ U, E[.nil] ⊢ tb₁ : U) ∧ ∃ b₂, TrM E B lps .nil ([(none, .vlet tv)] : MLCtx ζ lps.length 0) b b₂ ∧
          ∃ U, E[.nil] ⊢ b₂ : U := by
    generalize hx : Lean.Expr.letE x Ty val b nd = y at he
    cases he with
    | letE _ hv' hb' =>
      cases hx
      obtain ⟨r, -, hvT, hbr, -⟩ := ht.letE_inv
      rw [Metalean.Expr.inst_wk] at hbr
      obtain ⟨tv, htv, hdv⟩ := sr hv' hvT hv
      have hL := SrcDefeq.LocRel.cons (Γ₁ := .nil) (Γ₂ := .nil) SrcDefeq.LocRel.nil (.leaf hdv)
      obtain ⟨b₂, hb₂, hcb⟩ := SrcDefeq.PreTr.replace (InstPre.PreTr.ofTrM hb') hL
      have hd1 := DCong.defeq hE not_false hcb hok (DCong.CtxConv.refl hok) hbr
      have hb₂' := InstPre.PreTr.recover hord hb₂ (InstPre.Thin.id _) hok
        ⟨r, by rw [Metalean.Expr.rename_id]; exact hd1.right⟩
      obtain ⟨tb₁, htb₁, hdb⟩ := TrM.inst_let hE hok hord hb₂' htv hd1.right
      exact ⟨tv, htv, ⟨_, hdv.right⟩, tb₁, htb₁, ⟨_, hdb.left⟩, b₂, hb₂', ⟨_, hd1.right⟩⟩
    | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | _ => cases hx
  generalize hx : Lean.Expr.letE x Ty val b nd = y at her
  cases her with
  | box hbx => subst hx; exact simM_box H sr hev hbx
  | letE hv₀ hv₀T herv herb =>
    cases hx
    obtain ⟨T₀, hT₀⟩ := hv₀T
    cases hdeps with
    | letIn hdv hdb =>
    obtain ⟨vv, hvv, hevv, -⟩ := ihv hv₀ ⟨T₀, hT₀⟩ herv hdv
    obtain ⟨tv', htv', hdv'⟩ := sr hv₀ hT₀ hv
    have hv₀tv :=
      SrcDefeq.dtrans hE hdv' (SimCases.trM_defeq hE htv' htv hdv'.right htvV)
    have hsubst := inst_letM henv hE hsub (fun hs => hV hv hs) herb hb₂ hb₂T hv₀tv htv hvv
    obtain ⟨res, hres, hevres, hnum⟩ := ihb htb₁ hTb₁ hsubst
      (ErasesDepsM.csubst (ErasesDepsM.eval hR hdv hevv) hdb)
    exact ⟨res, hres, .zeta hevv hevres, hnum⟩
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | bvar | fvar | lam | app | const | fixVar | constFix | proj | litSmall | litBig | litVal
    | natZero | natSucc | mdata => cases hx

end EraseProof.Machine
