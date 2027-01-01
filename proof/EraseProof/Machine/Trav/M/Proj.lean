import EraseProof.Machine.Trav.M.State
import EraseProof.Core.StepsCtor

/-!
# The `proj` step of the `.machine` induction

`visitExprM_proj_step`: the projection step for the specification of the traversal of expressions, after `Core/StepsCtor.lean`: a
projection out of a structure, its major premise erased by the induction hypothesis, the block
registered (`register_inductive`), the rule `ErasesM.proj`. The fragment test `Q` passes to
the projected term (`hQ`).

Counterpart: the `tProj` case of `erases_erase` (`MR E/ErasureFunction.v:1228`), rule
`erases_tProj` (`MR E/Extract.v:118`).
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop} {I : ErasureState → Prop}
  {X : Name → Prop}

theorem visitExprM_proj_stepI {fuel : Nat} {s : Name} {i : Nat} {b : Lean.Expr}
    (hG : CoreEnvM E B P decls view cfg) (hQ : ∀ {s i b}, Q (.proj s i b) → Q b)
    (hK : KeepI E B (evalEnvOf view cfg decls) I) (ih : StepIHMI E B view cfg decls I X Q fuel) :
    ExprSpecMI E B view cfg decls I X Q (fuel + 1) (.proj s i b) := by
  intro lps n Γ Δ S t st₀ tc ps₀ r st' ps' hctx hsc hocc hq hok hI hfX he ht hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
  · exact visitExprM_box hG hctx hok he ht hor
  cases fuel with
  | zero => rw [visitProj] at hrun; cases hrun
  | succ k =>
  rw [visitProj, runPure_bind] at hrun
  obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, hci, hrun⟩ := OracleWhnf.ok_of_bind hrun
  obtain ⟨hfc, h1, h2⟩ := getConst_run hci
  subst st₁ ps₁
  cases ci with
  | inductInfo iv =>
    dsimp only at hrun
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨rr, st₁⟩, ps₁⟩, hreg, hrun⟩ := OracleWhnf.ok_of_bind hrun
    dsimp only at hrun
    have h1 : ps₁ = ps₀ := KeepsPS.register_inductive iv _ _ _ _ _ _ hreg
    subst ps₁
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨mask, st₂⟩, ps₂⟩, hmask, hrun⟩ := OracleWhnf.ok_of_bind hrun
    obtain ⟨hmk, h1, h2⟩ := getOrFail_run hmask
    subst st₂ ps₂
    dsimp only at hrun
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨rb, st₃⟩, ps₃⟩, hb, hrun⟩ := OracleWhnf.ok_of_bind hrun
    cases hrun
    have hfd : findDecl decls s = some (.inductInfo iv) := hfc
    have hname : iv.name = s := (findDecl_eq_some hfd).2
    have hmem : ConstantInfo.inductInfo iv ∈ decls := (findDecl_eq_some hfd).1
    have hirr : tc.config.remove_irrel_constr_args = false := by
      rw [hctx.config]; exact hG.irr iv ⟨_, hmem, rfl⟩
    have hph : ∀ ci ∈ (evalEnvOf view cfg decls).decls,
        PhaseIDecl (⟨decls, view⟩ : PureCtx).view tc.config (evalEnvOf view cfg decls).decls ci := by
      rw [hctx.config]; exact hG.phase
    have hiv : findDecl (evalEnvOf view cfg decls).decls iv.name = some (.inductInfo iv) := by
      rw [hname]; exact hfd
    obtain ⟨hok₁, hext₁, hcst₁, hiid, hkm⟩ :=
      register_inductive_okM hG.prog hG.wf hG.sub hok rfl hirr hph hG.bn hiv hreg
    have hreg₁ := register_inductive_mem hG.prog hG.sub rfl hirr hph hiv hreg
    have hfdP : findDecl P s = some (.inductInfo iv) := OracleWhnf.findConst_sub hG.sub hfc
    generalize hx : Lean.Expr.proj s i b = x at he
    cases he with
    | projProof hi0 hBS hs hc hnr _ hnst =>
      cases hx
      exfalso
      rcases OracleSound.isErasable_cases hor with ⟨c, us, v, hsp, -⟩ | ⟨T, ba, hT, -⟩
      · cases hsp
      · rw [show oracleFuel = 1048575 + 1 from rfl] at hT
        exact OracleSound.infer_projProof_ne hG.prog hG.wf hG.sub hBS hs hc hi0 hnr hnst hT
    | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | projStruct hst hi hBS hb' hty =>
      cases hx
      rename_i ι η s' c ls₀ ps₀' is₀ e'
      obtain ⟨T, hT⟩ := ht
      have hmaj := recr_major (by rw [← hst.projTerm_eq_recr]; exact hT)
      obtain ⟨her, hdeps, hgr⟩ := ih.expr k (Nat.le_succ k) b hctx hsc (fun d hd => hocc d hd)
        (hQ hq) hok₁ (hK.congr hcst₁ hI) hfX hb' ⟨_, hmaj⟩ hb
      -- the block of `s`: its only constructor and that constructor's fields
      obtain ⟨lps', Is, Cs, Rs, orders, ⟨_, _, _, _, hIB⟩, -, hfind, -, hindB, -⟩ :=
        CasesWhred.ProgEnv.block hG.prog η
      have hsI : s = (Is s').name := hindB s s' hBS
      have hivI : iv = Is s' := by
        have h1 : findDecl P (Is s').name = some (.inductInfo (Is s')) :=
          hfind (.inductInfo (Is s')) (by simp [IndBlock.decls, List.mem_ofFn])
        rw [← hsI, hfdP] at h1
        cases h1; rfl
      have hctorsI : iv.ctors = List.ofFn (fun d => (Cs s' d).name) := by
        rw [hivI]; exact (hIB.ind s').2.2.2.2.2.1
      have hn1 : ι.nctors s' = 1 := by
        have h0 := c.isLt
        by_contra hne
        have ha := hst.ctor_unique ⟨0, by omega⟩
        have hb := hst.ctor_unique ⟨1, by omega⟩
        rw [Fin.ext_iff] at ha hb
        simp at ha hb
        omega
      have hc0 : (⟨0, by omega⟩ : Fin (ι.nctors s')) = c := hst.ctor_unique _
      have hget0 : iv.ctors[0]? = some (Cs s' c).name := by
        rw [hctorsI, List.getElem?_ofFn]
        simp only [show 0 < ι.nctors s' by omega, dite_true]
        rw [hc0]
      have hlen1 : iv.ctors.length = 1 := by rw [hctorsI, List.length_ofFn, hn1]
      have hctors1 : iv.ctors = [(Cs s' c).name] := by
        obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen1
        rw [ha] at hget0 ⊢
        simp at hget0
        rw [hget0]
      have hcP : findDecl P (Cs s' c).name = some (.ctorInfo (Cs s' c)) :=
        hfind (.ctorInfo (Cs s' c)) (by
          simp only [IndBlock.decls, List.mem_append, List.mem_flatten, List.mem_ofFn]
          exact .inl (.inr ⟨_, ⟨s', rfl⟩, List.mem_ofFn.mpr ⟨c, rfl⟩⟩))
      have hcd : findDecl decls (Cs s' c).name = some (.ctorInfo (Cs s' c)) := by
        obtain ⟨-, -, hcl, -⟩ := hG.deps _ hmem
        obtain ⟨ci', hci'⟩ := Option.isSome_iff_exists.mp
          (hcl iv rfl _ (by rw [hctors1]; exact List.mem_singleton_self _))
        have h1 := OracleWhnf.findConst_sub hG.sub hci'
        rw [hcP] at h1
        cases h1
        exact hci'
      have hnf : (Cs s' c).numFields = (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields :=
        (hIB.ctor s' c).2.2.2.2.2.1
      have hmask' : mask = Array.replicate (Cs s' c).numFields .keep := by
        have := hkm.2 0 _ _ hget0 hcd
        rw [hmk] at this
        cases this; rfl
      have hcount : Array.count ConstructorArgRelevance.keep (mask.extract 0 i) = i := by
        rw [hmask']; exact count_keep_extract (by omega)
      -- the sort of `s`
      have hdisj : PropInductive E B s ∨
          ∃ n u, arityShape iv.type = some (n, u) ∧ u.isNeverZero = true := by
        obtain ⟨-, -, ⟨nn, u, har, hu⟩, -⟩ := hG.phase _ hmem
        rcases hu with rfl | hnz | ⟨-, hnel⟩
        · exact .inl ((RegisterInd.propInductive_iff hG.prog hG.wf hfdP har (.inl rfl)).2 rfl)
        · exact .inr ⟨nn, u, har, hnz⟩
        · exact absurd ⟨.inr ⟨_, hctors1⟩, _, by rw [hctors1]; exact List.mem_singleton_self _, _, hcd,
            by omega⟩ hnel
      have hind : ErasesInd E B (evalEnvOf view cfg decls) st₃.gdecls s :=
        StateLemmas.ErasesInd.ext hgr.ext (hok₁.inductives s rr (hname ▸ hreg₁)).2.1
      dsimp only
      rw [hcount]
      refine ⟨.proj (subsingleton_of_structure hG.wf hBS hst) (hname ▸ hiid) hfd hdisj her,
        .proj (hname ▸ hiid) hind hdeps, GrowsM.trans ⟨hok₁, hext₁, Nat.le_refl _, ?_⟩ hgr⟩
      intro c' kn h1 h2
      rw [hcst₁, h1] at h2
      cases h2
    | _ => cases hx
  | _ =>
    dsimp only at hrun
    cases hrun

theorem visitExprM_proj_step {fuel : Nat} {s : Name} {i : Nat} {b : Lean.Expr}
    (hG : CoreEnvM E B P decls view cfg) (hQ : ∀ {s i b}, Q (.proj s i b) → Q b)
    (ih : StepIHM E B view cfg decls Q fuel) :
    ExprSpecM E B view cfg decls Q (fuel + 1) (.proj s i b) :=
  (visitExprM_proj_stepI hG hQ keepI_true ih.toI).toM

end

end EraseProof.Machine.Trav.M
