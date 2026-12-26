import LcnfProof.Init.FunParam

/-!
# The application of a function-typed variable to several arguments

`vsem_appVar1` (`Init/FunParam.lean`) relates `let r := f y` for one data argument; `vsem_appVar`
relates `let r := f y₁ … yₖ`. `LRel.appN` (`Init/CloRel.lean`) needs the evaluation of the kernel
spine `lam b₁ … bₖ` through the values of its prefixes (`SpineEval`). An application whose head is
not a constant evaluates by `beta` or by `appCong`, in both cases through a value of its function
part (`srcEval_app_split`); in the case `appCong` that value is an atom spine or a `Prop`
projection, so applying it to one more argument gives no spine with an arity (`not_short_app`), and
`appCong` applies to it again. `spineEval_of_eval` follows by induction on the arguments from the
right.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Init.FunAppN

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloVar LcnfProof.Init.FunParam

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-! ## The prefixes of a spine -/

theorem atomSpine_head {e : Expr} (h : AtomSpine σ e) :
    ∃ c us, e.getAppFn = .const c us ∧ σ.isAtom c = true := by
  induction h with
  | const ha => exact ⟨_, _, rfl, ha⟩
  | app _ ih => exact ih

theorem propProj_head {e : Expr} (h : PropProj σ e) : ∃ S i x, e.getAppFn = .proj S i x := by
  induction h with
  | proj => exact ⟨_, _, _, rfl⟩
  | projProj => exact ⟨_, _, _, rfl⟩
  | app _ ih => exact ih

theorem blocksCong_of_head {e : Expr} {c : Name} {us : List Level} (he : e.getAppFn = .const c us)
    (h : (∃ cv, findDecl σ.decls c = some (.ctorInfo cv)) ∨
      (∃ qv, findDecl σ.decls c = some (.quotInfo qv) ∧ qv.kind = .ctor)) :
    BlocksCong σ e := by
  cases e with
  | lam => exact trivial
  | sort => exact trivial
  | forallE => exact trivial
  | lit => exact trivial
  | _ =>
    unfold BlocksCong
    rcases h with ⟨cv, hc⟩ | ⟨qv, hq, hk⟩
    · exact Or.inl ⟨c, us, cv, he, hc⟩
    · exact Or.inr (Or.inr ⟨c, us, qv, he, hq, hk⟩)

/-- A value that `appCong` extends, applied to one more argument, is no spine with an arity. -/
theorem not_short_app {g x : Expr} (hv : SrcValue σ g) (hb : ¬ BlocksCong σ g) :
    ¬ ShortSpine σ (.app g x) := by
  rintro ⟨c, us, ar, hfn, har, -⟩
  have hfn' : g.getAppFn = .const c us := hfn
  cases hv with
  | lam => exact hb trivial
  | sort => exact hb trivial
  | forallE => exact hb trivial
  | lit => exact hb trivial
  | spine h =>
    obtain ⟨c', us', h1, h2⟩ := atomSpine_head h
    rw [hfn'] at h1
    cases h1
    rw [SimIota.special_not_atom har] at h2
    cases h2
  | propProj h =>
    obtain ⟨S, i, y, h1⟩ := propProj_head h
    rw [hfn'] at h1
    cases h1
  | ctor hc _ =>
    exact hb (blocksCong_of_head hfn' (by
      rw [SrcDefeq.getAppFn_mkAppN_const] at hfn'
      cases hfn'
      exact Or.inl ⟨_, hc⟩))
  | quotMk hc hk _ =>
    exact hb (blocksCong_of_head hfn' (by
      rw [SrcDefeq.getAppFn_mkAppN_const] at hfn'
      cases hfn'
      exact Or.inr ⟨_, hc, hk⟩))

/-- **An application whose head is not a constant evaluates through a value of its function
part** (rules `beta` and `appCong`). -/
theorem srcEval_app_split {F x v : Expr} (hh : ∀ c us, (Expr.app F x).getAppFn ≠ .const c us)
    (h : SrcEval σ C (.app F x) v) :
    ∃ g, SrcEval σ C F g ∧ SrcEval σ C (.app g x) v ∧ ∃ a', SrcEval σ C x a' := by
  generalize hE : Expr.app F x = E at h
  cases h with
  | beta _ hG ha hb =>
    cases hE
    refine ⟨_, hG, .beta ?_ (SrcSelf.srcEval_self hG) ha hb, _, ha⟩
    rintro ⟨c, us, ar, hfn, -, -⟩
    simp [Expr.getAppFn] at hfn
  | appCong _ hG hnb ha =>
    cases hE
    cases SimIota.res_of_eval hG with
    | mk hv _ _ =>
      exact ⟨_, hG, .appCong (not_short_app hv hnb) (SrcSelf.srcEval_self hG) hnb ha, _, ha⟩
  | atom ha => subst hE; exact ha.elim
  | _ =>
    first
    | (cases hE; done)
    | exact absurd hE (mkAppN_const_ne hh)

theorem spineEval_snoc {f g x v : Expr} {xs : List Expr} (hs : SpineEval σ C f xs g)
    (h : SrcEval σ C (.app g x) v) (hr : SimIota.Res σ C v) : SpineEval σ C f (xs ++ [x]) v := by
  revert h
  induction hs with
  | nil => intro h; exact .cons h hr .nil
  | cons h1 hr1 _ ih => intro h; exact .cons h1 hr1 (ih h)

/-- **The spine of a term that evaluates only to itself and whose head is not a constant**
evaluates through the values of its prefixes, and its arguments evaluate. -/
theorem spineEval_of_eval {f : Expr} (hf : ∀ g, SrcEval σ C f g → g = f)
    (hnc : ∀ c us, f.getAppFn ≠ .const c us) :
    ∀ (xs : List Expr) (v : Expr), SrcEval σ C (xs.foldl .app f) v →
      SpineEval σ C f xs v ∧ ∀ x ∈ xs, ∃ a', SrcEval σ C x a' := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro v h
    rw [hf v h]
    exact ⟨.nil, by simp⟩
  | append_singleton xs x ih =>
    intro v h
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    have hh : ∀ c us, (Expr.app (xs.foldl .app f) x).getAppFn ≠ .const c us := by
      intro c us hc
      apply hnc c us
      rw [← foldl_app_getAppFn xs f]
      exact hc
    obtain ⟨g, hg, hgx, a', ha⟩ := srcEval_app_split hh h
    obtain ⟨hs, hargs⟩ := ih g hg
    refine ⟨spineEval_snoc hs hgx (SimIota.res_of_eval hgx), ?_⟩
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hargs y hy
    · simp only [List.mem_singleton] at hy
      subst hy
      exact ⟨_, ha⟩

/-! ## `let r := f y₁ … yₖ` -/

/-- The arguments of the application: data variables bound by the substitution, related to their
run-time values. -/
theorem argRel {P : Prog} {Φ : List (FVarId × FTy × Expr)} {θ : List (FVarId × Expr)} {ρ : Env}
    (hsr : SubstRel σ C θ ρ) : ∀ (ys : List FVarId), (∀ y ∈ ys, y ∉ dom Φ) →
      (∀ y ∈ ys, ∃ b, sfind θ y = some b) →
      ∃ ws, (ys.map Arg.fvar).mapM (argVal ρ) = .ok ws ∧
        LRelL σ C P (ys.map fun _ => FTy.data none)
          (ys.map fun y => substF (phiSubst Φ ++ θ) 0 (.fvar y)) ws
  | [], _, _ => ⟨[], rfl, .nil⟩
  | y :: ys, hd, hb => by
    obtain ⟨b, hyb⟩ := hb y List.mem_cons_self
    obtain ⟨hr, w, hw, hv⟩ := hsr y b hyb
    obtain ⟨ws, hm, hl⟩ := argRel hsr ys (fun z hz => hd z (List.mem_cons_of_mem _ hz))
      (fun z hz => hb z (List.mem_cons_of_mem _ hz))
    have hs : substF (phiSubst Φ ++ θ) 0 (.fvar y) = b :=
      substF_fvar_some (by rw [sfind_phi_data (hd y List.mem_cons_self)]; exact hyb)
    refine ⟨w :: ws, ?_, ?_⟩
    · simp only [List.map_cons, List.mapM_cons, argVal, hw, Res.ofOption, hm]
      rfl
    · simp only [List.map_cons]
      rw [hs]
      exact .cons hr (show LRel σ C P (.data none) b w from hv) hl

/-- **The application of a function-typed variable to data variables** `let r := f y₁ … yₖ`: the
kernel spine `f y₁ … yₖ` (with `f` bound to its λ) and the run of the closure on the values of
the arguments, related by `LRel` at `data ⇒ … ⇒ data ⇒ data` (`LRel.appN`). -/
theorem vsem_appVar {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {val : LetValue .pure} {f : FVarId} {ys : List FVarId} {lam : Expr}
    (hval : val = .fvar f (ys.map Arg.fvar).toArray) (hnd : (dom Φ).Nodup)
    (hm : (f, FTy.arrs (ys.map fun _ => FTy.data none) (.data none), lam) ∈ Φ)
    (hy : ∀ y ∈ ys, y ∉ dom Φ) :
    VSem σ C P H Φ N R val (mkAppN (.fvar f) (ys.map Expr.fvar).toArray) := by
  intro θ ρ B va _ _ hsr _ _ hΦ hev
  obtain ⟨hkv, fv, hfv, hlr⟩ := hΦ f _ lam hm
  obtain ⟨n0, T0, b0, bi0, hlam⟩ := KVal.isLam_arrs hkv
  have hf : substF (phiSubst Φ ++ θ) 0 (.fvar f) = lam := substF_fvar_some (sfind_phi_fun hnd hm)
  rw [substF_mkAppN, hf, mkAppN_eq_foldl, List.map_map] at hev
  subst hlam
  obtain ⟨hsp, hargs⟩ := spineEval_of_eval (fun g h => srcEval_lam_inv h)
    (fun c us h => by cases h) _ va hev
  have hb : ∀ y ∈ ys, ∃ b, sfind θ y = some b := by
    intro y hyy
    obtain ⟨a', ha'⟩ := hargs _ (List.mem_map.mpr ⟨y, hyy, rfl⟩)
    change SrcEval σ C (substF (phiSubst Φ ++ θ) 0 (.fvar y)) a' at ha'
    cases hs : sfind θ y with
    | some b => exact ⟨b, rfl⟩
    | none =>
      rw [substF_fvar_none (by rw [sfind_phi_data (hy y hyy)]; exact hs)] at ha'
      exact (srcEval_fvar_inv ha').elim
  obtain ⟨ws, hmw, hl⟩ := argRel (P := P) (Φ := Φ) hsr ys hy hb
  obtain ⟨n, r, hap, hvr⟩ := LRel.appN hlr hl hsp
  refine ⟨n + 1, r, ?_, hvr⟩
  subst hval
  simp only [evalLet, argVals, hmw, hfv]
  exact hap

end LcnfProof.Init.FunAppN
