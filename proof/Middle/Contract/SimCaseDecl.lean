import Middle.Contract.SimCaseApply

/-!
# Case declaration of the main simulation

The call of a declaration `g` at fuel `n`: the model's function for `g` (found in `fns` by
`KnotLinked2P`) is the compiled body, as a loop (`compileDecl_loop_correctT`) or as a CFG
(`compileDecl_cfg_correctT`); its callees below `n` are simulated by the induction hypothesis
(declarations), by `knotCall2CE_prim` (builtins) and by the case `pg_apply_1`. The proof is the
part `hA` of `knot2CE` (`PureVeir/Proof/KnotRt.lean:672`).

`sim_case_decl_of SIMC` takes the code-level simulation as a parameter (`SIMC : SimCfgStatement`,
pure-veir `PureVeir/Proof/SimCfgCases/Stmt.lean`): the compiled body is simulated by
the declaration theorems `compileDecl_loop_correctT_of_sim SIMC` and
`compileDecl_cfg_correctT_of_sim SIMC`; `sim_case_decl` is its instance at `sim_cfg_split`.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof Lean Lean.Compiler.LCNF

namespace Middle.Contract

variable {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc} {E : CallOracle}

/-- **A declaration**, from the code-level simulation `SIMC`: from the simulation below `n`, every
call of a declaration at fuel `n` meets its specification. -/
theorem sim_case_decl_of (SIMC : SimCfgStatement) (H : KnotHyp T R Pg fns E) {n : Nat}
    (ih : ∀ j, j < n → SimAt T R Pg fns E j) : SimDeclAt T R Pg fns E n := by
  obtain ⟨pa, hT⟩ := H.ptr
  obtain ⟨sg, hT8⟩ := H.int 8
  obtain ⟨sg16, hT16⟩ := H.int 16
  obtain ⟨sg32, hT32⟩ := H.int 32
  obtain ⟨sg64, hT64⟩ := H.int 64
  have hL := H.linked
  have har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16 := fun f d hs => by
    have hp : Pg.arity? f = some d.params.size := by simp [IProg.arity?, hs.1]
    rw [H.arity f _ hp]; exact H.ar16 f _ hp
  have hap := sim_case_apply H ih
  intro k g d ps rt hsig m vs args w hinv hrl hcd
  obtain ⟨hd, ⟨b0, hb0⟩, hps, hrt⟩ := hsig
  have hne : sym (mangle (nameStr g)) ≠ sym "pg_alloc" := fun h =>
    (hL.notAlloc g d hd).1 (sym_inj h)
  have hne2 : sym (mangle (nameStr g)) ≠ sym "pg_apply_1" := fun h =>
    (hL.notAlloc g d hd).2 (sym_inj h)
  cases k with
  | zero => exact .inl ⟨none, by simp [knotCall2CE, hne]⟩
  | succ k =>
    simp only [knotCall2CE, hne, hne2, ite_false]
    split
    · rename_i fn hfn
      obtain ⟨hname, ⟨body, tys, rt', hbody, htys, hrt', Γ, Δ, hΓp, hcode⟩, ms, ms', hc⟩ :=
        hL.find g d fn hd hfn
      split
      · rename_i hg
        obtain ⟨hgl, -, hsrcok⟩ := hg
        have htp : tys = ps := by rw [hps] at htys; cases htys; rfl
        have hrr : rt' = rt := by rw [hrt] at hrt'; cases hrt'; rfl
        subst htp hrr
        have hret : fn.ret = rt'.mty := compileDecl_ret hrt' hc
        refine OkOrFail.check ?_ (fun r hq => ?_)
        rotate_left
        · obtain ⟨m', rs⟩ := r
          obtain ⟨-, -, rv, hrs, hrv⟩ := hq
          simp only at hrs; subst hrs
          intro x hx; simp at hx; subst hx
          rw [hret]; exact rv_conforms hT H.int hrv
        have hsok : ∀ n', callDecl Pg n' g vs = .ok w →
            SrcOK R Pg d.name n' (bindParams [] (declParams d) vs) body := fun n' h => by
          rw [hname]
          exact hsrcok g d body tys rt' n' vs w ⟨hd, ⟨b0, hb0⟩, hps, hrt⟩ rfl hbody
            (by simpa using hrl) h
        have hpm : PapMem R Pg m := papMem_of_globalsOK hgl
        have hlen : vs.length = d.params.size := by
          obtain ⟨j', hj', hl, -⟩ := callDecl_inv' hd hbody hcd; exact hl
        have hargs : args.length = d.params.size := by rw [← hrl.1]; exact hlen
        have hcall := allocSpecN_of_eq (knotCall2CE_alloc T R Pg E fns k)
        have hcsT : ∀ g' d' ps' rt'', FSig Pg g' d' ps' rt'' → ∀ j, j < n →
            CallSpecT R Pg (knotCall2CE T R Pg E fns k) g' ps' rt'' j :=
          fun g' d' ps' rt'' hs j hj => hs.elim (fun hs => (ih j hj).1 k g' d' ps' rt'' hs)
            (fun hp => knotCall2CE_prim hT H.int hL H.names H.models hp j k)
        have hcs : ∀ g' d', ObjSig Pg g' d' → ∀ j, j < n →
            CallSpec R Pg (knotCall2CE T R Pg E fns k) g' j :=
          fun g' d' hs j hj => callSpec_of_T hs ((ih j hj).1 k g' d' _ _ (SigT.of_obj hs))
        rcases hcode with ⟨hself, hC⟩ | ⟨hself, hC⟩
        · have hd' : Pg.decl? d.name = some d := by rw [hname]; exact hd
          have hsrc : callDecl Pg n d.name vs = .ok w := by rw [hname]; exact hcd
          exact compileDecl_loop_correctT_of_sim SIMC hT hcall hT8 hT64 hT16 hT32 hbody hC hΓp hself hd'
            htys hrt' hc hlen hargs (fun j h1 h2 h3 => hrl.2.2 j h1 h2 h3) hinv hsrc
            (hsok _ hcd) hcs hcsT (fun j hj => hap k j hj) H.arity H.clo har16 hpm k
        · obtain ⟨n', hn', -, hsrc⟩ := callDecl_inv' hd hbody hcd
          have hsok' := SrcOK.anti _ _ _ n' (hsok _ hcd) (by omega)
          exact compileDecl_cfg_correctT_of_sim SIMC hT hcall hT8 hT64 hT16 hT32 hbody hC hΓp hself htys
            hrt' hc hlen hargs (fun j h1 h2 h3 => hrl.2.2 j h1 h2 h3) hinv hsrc hsok'
            (fun g' d' hs j hj => hcs g' d' hs j (by omega))
            (fun g' d' ps' rt'' hs j hj => hcsT g' d' ps' rt'' hs j (by omega))
            (fun j hj => hap k j (by omega)) H.arity H.clo har16 hpm k
      · exact .inl ⟨none, rfl⟩
    · exact .inl ⟨none, rtCall_none (rtTy_sym (H.names.decl g d hd))⟩

/-- **A declaration**: `sim_case_decl_of` at the code-level simulation `sim_cfg_split`. -/
theorem sim_case_decl (H : KnotHyp T R Pg fns E) {n : Nat}
    (ih : ∀ j, j < n → SimAt T R Pg fns E j) : SimDeclAt T R Pg fns E n :=
  sim_case_decl_of sim_cfg_split H ih

end Middle.Contract
