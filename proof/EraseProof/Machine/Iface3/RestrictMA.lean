import EraseProof.Bridge.RecWhred
import EraseProof.Machine.DepClosedA
import EraseProof.Machine.Iface18.DecRestrict
import Pipeline.Spec.MachineA

/-!
# Restriction of `SrcEvalMA` to a dependency-closed sub-environment

`SrcEvalMA.restrictA`: if a term evaluates to `v` in the environment of a program, and a
sub-environment contains the constants of the term and is closed under dependencies (`DepClosedA`,
`EraseProof/Machine/DepClosedA.lean`), then the term evaluates to `v` in the sub-environment. The theorem
has further premises on the compiled pre-definitions and on the lists of constructors. `SrcEvalMA` is the source semantics of `Pipeline.Spec.LeanMN`. The proof is by induction on the evaluation;
`appCong` tests `KernelFull` on the value, which does not depend on the
environment; `kernelOpApp` is restricted as `beta` (the spine test) and `kernelOp` (the result and
its constants, `resExprA_restrict`).

Reference: weakening of the global environment for evaluation (MetaRocq's `eval_weakening`,
`MR E/EWcbvEval.v`), read in the restricting direction.
-/

open Lean Erasure EraseProof
open EraseProof.Extend EraseProof.Restrict
open Pipeline.Spec

namespace EraseProof.Machine

variable {C : Lean.Expr → Lean.Expr → Prop}

/-- **Restriction of evaluation under `DepClosedA`**: evaluation in the program restricts to a dependency-closed sub-environment that contains the
constants of the term and of the compiled pre-definitions of its declarations that are not
recognized `casesOn`, and the result's constants lie in it, in a program that lists every
constructor among its inductive's constructors. Reference: weakening of the global
environment for evaluation (MetaRocq's `eval_weakening`, `MR E/EWcbvEval.v`), read in the restricting
direction. -/
theorem SrcEvalMA.restrictA {decls P : List ConstantInfo} {e v : Lean.Expr} {view : EnvView}
    {cfg : ErasureConfig} (hsub : SubEnv decls P)
    (hcl : DepClosedA decls (valueUnread view cfg))
    (hpcl : ∀ ci ∈ decls, ∀ pre, preDef? view cfg ci = some pre →
      (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone →
      axiomatized view cfg ci = false → ConstsIn (SibIn decls) pre)
    (hscl : ∀ ci ∈ decls, ∀ x, ReadExpr decls ci x → (valueUnread view cfg ci = false ∨ x = ci.type) →
      ConstsIn (SibIn decls) x)
    (hctors : ∀ C cv, findDecl P C = some (.ctorInfo cv) →
      ∃ iv, findDecl P cv.induct = some (.inductInfo iv) ∧ C ∈ iv.ctors)
    (hres : ∀ (r : AsmNat.NatRes) (w : Lean.Expr), resExpr r = some w → ConstsIn (SibIn decls) w)
    (hc : ConstsIn (SibIn decls) e)
    (hev : SrcEvalMA (evalEnvOf view cfg P) C e v) :
    SrcEvalMA (evalEnvOf view cfg decls) C e v ∧ ConstsIn (SibIn decls) v := by
  have mem : ∀ {l : List Lean.Expr} {i : Nat} {x : Lean.Expr}, l[i]? = some x → x ∈ l :=
    fun h => List.mem_of_getElem? h
  have agreeCases : ∀ {c : Name} {iv : InductiveVal}, (findDecl decls c).isSome →
      (evalEnvOf view cfg P).casesOn? c = some iv →
      EvalEnv.casesOn? ⟨decls, axiomatized view cfg, preDef? view cfg⟩ c = some iv := fun hcD hco =>
    (ExtA.casesOn?_agreeA hsub hcl hcD (axiomatized view cfg) (axiomatized view cfg)).trans hco
  revert hc
  induction hev with
  | beta hns _ _ _ ihf iha ihb =>
    intro hc
    obtain ⟨ef, hlam⟩ := ihf hc.1
    obtain ⟨ea, ha'⟩ := iha hc.2
    obtain ⟨eb, hv⟩ := ihb (ConstsIn_instantiate1' ha' hlam.2)
    exact ⟨.beta (fun hs => hns ((ExtA.shortSpine_iffA hsub hcl (SibIn_isSome hc)).1 hs)) ef ea eb, hv⟩
  | zeta _ _ ihv ihb =>
    intro hc
    obtain ⟨ev, hv'⟩ := ihv hc.2.1
    obtain ⟨eb, hv⟩ := ihb (ConstsIn_instantiate1' hv' hc.2.2)
    exact ⟨.zeta ev eb, hv⟩
  | delta hk hu _ ih =>
    intro hc
    have hu' := (ExtA.unfold?_agreeA (a := axiomatized view cfg) hsub hcl hc.1).trans hu
    obtain ⟨eb, hv⟩ := ih (ConstsIn_instLevels (ExtA.unfold?_constsSA (fun _ => valueUnread_of_none) hscl hu'))
    exact ⟨.delta hk hu' eb, hv⟩
  | deltaRec hk hfd hdef hcas hat hax hpre hlam hlen hlv _ hC _ iha ihp =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    have hfd' := (findDecl_agree hsub hcD.1).trans hfd
    have hcas' := (ExtA.casesOn?_agreeA (rp := preDef? view cfg) hsub hcl hcD.1
      (axiomatized view cfg) (axiomatized view cfg)).trans hcas
    have hargs := fun i x w (hx : _[i]? = some x) (hw : _[i]? = some w) =>
      iha i x w hx hw (has x (mem hx))
    obtain ⟨ep, hv⟩ := ihp (ConstsIn_mkAppN.2 ⟨ConstsIn_instLevels
      (hpcl _ (findDecl_eq_some hfd').1 _ hpre (by
        rw [(findDecl_eq_some hfd').2]; exact Option.isNone_iff_eq_none.2 hcas') hax), fun w hw => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        exact (hargs i _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hi)).2⟩)
    exact ⟨.deltaRec hk hfd' hdef hcas'
      ((ExtA.isAtom_agreeA (a := axiomatized view cfg) hsub hcl hcD.1).trans hat) hax hpre hlam hlen
      hlv (fun i x w hx hw => (hargs i x w hx hw).1) hC ep, hv⟩
  | constAtom ha =>
    intro hc
    exact ⟨.constAtom ((ExtA.isAtom_agreeA (a := axiomatized view cfg) hsub hcl hc.1).trans ha), hc⟩
  | eta he =>
    intro hc
    have he' := (ExtA.etaSpine?_agreeA (a := axiomatized view cfg) hsub hcl
      (ConstsIn_mkAppN.1 hc).1.1).trans he
    exact ⟨.eta he', ExtA.etaSpine?_subSA hsub hcl hscl he' hc⟩
  | @ctor c cv us as vs hcv hnN hl hlv _ ih =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    refine ⟨.ctor ((findDecl_agree hsub hcD.1).trans hcv) hnN hl hlv
      fun i x w hx hw => (ih i x w hx hw (has x (mem hx))).1, ConstsIn_mkAppN.2 ⟨hcD, ?_⟩⟩
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hx : as[i]? = some as[i] := List.getElem?_eq_getElem (by omega)
    exact (ih i _ _ hx (List.getElem?_eq_getElem hi) (has _ (mem hx))).2
  | casesIota hco hlen hm _ hcv halt _ ihm iha =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    obtain ⟨em, hmv⟩ := ihm (has _ (mem hm))
    obtain ⟨hcv', hfs⟩ := CtorValue.restrictS hsub hcv hmv
    obtain ⟨ea, hv⟩ := iha (ConstsIn_mkAppN.2 ⟨has _ (mem halt), hfs⟩)
    exact ⟨.casesIota (agreeCases hcD.1 hco) hlen hm em hcv' halt ea, hv⟩
  | casesLitZero hco hN hlen hm _ halt _ ihm iha =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    obtain ⟨ea, hv⟩ := iha (has _ (mem halt))
    exact ⟨.casesLitZero (agreeCases hcD.1 hco) hN hlen hm (ihm (has _ (mem hm))).1 halt ea, hv⟩
  | casesLitSucc hco hN hlen hm _ halt _ ihm iha =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    obtain ⟨ea, hv⟩ := iha ⟨has _ (mem halt), trivial⟩
    exact ⟨.casesLitSucc (agreeCases hcD.1 hco) hN hlen hm (ihm (has _ (mem hm))).1 halt ea, hv⟩
  | casesProof hco hlen hm _ hat hsl hez hct hcn hnf hst hps hpi halt _ ihm iha =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    have hco' := agreeCases hcD.1 hco
    obtain ⟨em, hmv⟩ := ihm (has _ (mem hm))
    obtain ⟨ea, hv⟩ := iha (has _ (mem halt))
    have hcnD := ExtA.ctor_mem_of_casesOn?A hcl hco' (hct ▸ List.mem_singleton_self _)
    exact ⟨.casesProof hco' hlen hm em (ExtA.AtomSpine.restrictA hsub hcl hat (SibIn_isSome hmv)) hsl hez hct
      ((findDecl_agree hsub hcnD).trans hcn) hnf ((spineType?_agree hsub (SibIn_isSome hmv)).trans hst) hps hpi
      halt ea, hv⟩
  | quotMk hcq hk _ ih =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    obtain ⟨ea, ha'⟩ := ih (has _ (by simp))
    refine ⟨.quotMk ((findDecl_agree hsub hcD.1).trans hcq) hk ea, ConstsIn_mkAppN.2 ⟨hcD, ?_⟩⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact has _ (by simp)
    · exact has _ (by simp)
    · exact ha'
  | quotLift hcq hk _ _ hcq' hk' _ ihf ihq ihb =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    obtain ⟨ef, hfC⟩ := ihf (has _ (by simp))
    obtain ⟨eq, hqC⟩ := ihq (has _ (by simp))
    have ⟨hcD', has'⟩ := ConstsIn_mkAppN.1 hqC
    obtain ⟨eb, hv⟩ := ihb (ConstsIn_instantiate1' (has' _ (by simp)) hfC.2)
    exact ⟨.quotLift ((findDecl_agree hsub hcD.1).trans hcq) hk ef eq
      ((findDecl_agree hsub hcD'.1).trans hcq') hk' eb, hv⟩
  | @recIota c rv T iv cvs motives minors maj mj k mi mk us v ps ms mins mvs fs rfs ihvs hcr hall
      hcT hblk hni hshape hihs hps hms hmins hlm _ hlamb _ hcv hmi hmk hrfs hrl _ _ ihmin ihmaj ihih
      ihb =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    have hcr' := (findDecl_agree hsub hcD.1).trans hcr
    have hmv : ∀ i m mv, mins[i]? = some m → mvs[i]? = some mv →
        SrcEvalMA (evalEnvOf view cfg decls) C m mv ∧ ConstsIn (SibIn decls) mv :=
      fun i m mv h1 h2 => ihmin i m mv h1 h2 (has m (by simp [mem h1]))
    obtain ⟨em, hmjC⟩ := ihmaj (has _ (by simp))
    have hTD : (findDecl decls T).isSome :=
      (hcl _ (findDecl_eq_some hcr').1).2.2.2.2 rv rfl T (by rw [hall]; exact List.mem_singleton_self _)
    obtain ⟨hcv', hfs⟩ := CtorValue.restrictS hsub hcv (ExtA.natLitCtor_restrictSA hsub hcl hctors hTD hcv hmjC)
    have hmvC : ∀ x ∈ mvs, ConstsIn (SibIn decls) x := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨m, hm⟩ : ∃ m, mins[i]? = some m := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hmv i m _ hm (List.getElem?_eq_getElem hi)).2
    have hIC : ∀ f ∈ rfs, ConstsIn (SibIn decls)
        (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) := by
      intro f hf
      refine ConstsIn_mkAppN.2 ⟨hcD, fun y hy => ?_⟩
      rcases List.mem_append.1 hy with hy | hy
      · rcases List.mem_append.1 hy with hy | hy
        · exact has y (List.mem_append_left _ (List.mem_append_left _ hy))
        · exact hmvC y hy
      · rw [List.mem_singleton.1 hy]
        obtain ⟨h, -, hh⟩ := mem_mapM hrfs f hf
        exact hfs f (List.mem_of_getElem? hh)
    have hih : ∀ i f w, rfs[i]? = some f → ihvs[i]? = some w →
        SrcEvalMA (evalEnvOf view cfg decls) C (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w ∧
          ConstsIn (SibIn decls) w :=
      fun i f w h1 h2 => ihih i f w h1 h2 (hIC f (List.mem_of_getElem? h1))
    have hK : ConstsIn (SibIn decls) (mkAppN mk (fs ++ ihvs).toArray) := by
      refine ConstsIn_mkAppN.2 ⟨hmvC _ (List.mem_of_getElem? hmk), fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact hfs x hx
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        obtain ⟨f, hf⟩ : ∃ f, rfs[i]? = some f := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        exact (hih i f _ hf (List.getElem?_eq_getElem hi)).2
    obtain ⟨eb, hv⟩ := ihb hK
    exact ⟨.recIota hcr' hall hcT (ExtA.recBlock?_restrictA hsub hcl hcr' hblk) hni hshape hihs hps
      hms hmins hlm (fun i m mv h1 h2 => (hmv i m mv h1 h2).1) hlamb em hcv' hmi hmk hrfs hrl
      (fun i f w h1 h2 => (hih i f w h1 h2).1) eb, hv⟩
  | @recProof c rv T iv cvs motives minors maj mj us l cn cv st vs m v ps ms is iws qs hcr hK hall hTN
      hcT hblk hni hshape hnoih hps hms hmn his hli _ _ hat hsl hez hct hcn hnf hst hqs hpi hlit _
      ihidx ihmaj ihv =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    have hcr' := (findDecl_agree hsub hcD.1).trans hcr
    obtain ⟨em, hmjC⟩ := ihmaj (has _ (by simp))
    obtain ⟨ev, hvC⟩ := ihv (has _ (by simp))
    have hblk' := ExtA.recBlock?_restrictA hsub hcl hcr' hblk
    -- the constructor is declared in the restricted environment
    have hcnD : (findDecl decls cn).isSome := by
      have h1 := (RecWhred.recBlock?_single hall hblk').2
      rw [hct] at h1
      obtain ⟨-, hget⟩ := RecWhred.mapM_get h1
      obtain ⟨cv', -, hd⟩ := hget 0 cn rfl
      cases hf : findDecl decls cn with
      | none => simp [EvalEnv.ctorOf?, hf] at hd
      | some d => rfl
    exact ⟨.recProof hcr' hK hall hTN hcT hblk' hni hshape hnoih hps hms hmn his hli
      (fun i a w h1 h2 => (ihidx i a w h1 h2 (has a (by simp [mem h1]))).1) em
      (ExtA.AtomSpine.restrictA hsub hcl hat (SibIn_isSome hmjC)) hsl hez hct
      ((findDecl_agree hsub hcnD).trans hcn) hnf
      ((spineType?_agree hsub (SibIn_isSome hmjC)).trans hst) hqs hpi hlit ev, hvC⟩
  | @recIotaMut c rv T cvs motives minors maj mj k mi mk us v ps ms mins mvs fs rfs ihvs ivs j hcr
      hT hcT hblk hni hniv hj hshape hihs hmemb hsib hsort hps hms hmins hlm _ _ hcv hmi hmk hrfs hrl
      _ _ ihmin ihmaj ihih ihb =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    have hcr' := (findDecl_agree hsub hcD.1).trans hcr
    have hmv : ∀ i m mv, mins[i]? = some m → mvs[i]? = some mv →
        SrcEvalMA (evalEnvOf view cfg decls) C m mv ∧ ConstsIn (SibIn decls) mv :=
      fun i m mv h1 h2 => ihmin i m mv h1 h2 (has m (by simp [mem h1]))
    obtain ⟨em, hmjC⟩ := ihmaj (has _ (by simp))
    have hTD : (findDecl decls T).isSome :=
      (hcl _ (findDecl_eq_some hcr').1).2.2.2.2 rv rfl T hT
    obtain ⟨hcv', hfs⟩ := CtorValue.restrictS hsub hcv
      (ExtA.natLitCtor_restrictSA hsub hcl hctors hTD hcv hmjC)
    have hmvC : ∀ x ∈ mvs, ConstsIn (SibIn decls) x := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨m, hm⟩ : ∃ m, mins[i]? = some m := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hmv i m _ hm (List.getElem?_eq_getElem hi)).2
    -- the recursors of the block's members
    have hsibD : ∀ T' ∈ rv.all, (findDecl decls (mkRecName T')).isSome := (hcD.2 rv hcr').1
    have hsib' : ∀ T' ∈ rv.all, ∃ rv', findDecl decls (mkRecName T') = some (.recInfo rv') ∧
        rv'.all = rv.all ∧ recShape rv'.numParams rv'.numMotives rv'.type
          (cvs.map (·.numFields)) = some (motives, minors) := fun T' h => by
      obtain ⟨rv', h1, h2, h3⟩ := hsib T' h
      exact ⟨rv', (findDecl_agree hsub (hsibD T' h)).trans h1, h2, h3⟩
    have hSib : ∀ T' ∈ rv.all, SibIn decls (mkRecName T') := fun T' h => by
      refine ⟨hsibD T' h, fun rv'' hrv'' => ?_⟩
      obtain ⟨rv', h1, h2, -⟩ := hsib' T' h
      rw [h1] at hrv''
      cases hrv''
      exact ⟨fun T'' hT'' => hsibD T'' (h2 ▸ hT''), fun T₀ Ts iv₀ hall hT₀ hnn => by
        rw [h2]; exact (hcD.2 rv hcr').2 T₀ Ts iv₀ (h2 ▸ hall) hT₀ hnn⟩
    have hIC : ∀ (i : Nat) h f, mi.ihs[i]? = some h → rfs[i]? = some f →
        ConstsIn (SibIn decls) (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
          (ps ++ ms ++ mvs ++ [f]).toArray) := by
      intro i h f hh hf
      have hml := hmemb mi (List.mem_of_getElem? hmi) h (List.mem_of_getElem? hh)
      refine ConstsIn_mkAppN.2 ⟨hSib _ ?_, fun y hy => ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hml, Option.getD_some]
        exact List.getElem_mem hml
      rcases List.mem_append.1 hy with hy | hy
      · rcases List.mem_append.1 hy with hy | hy
        · exact has y (List.mem_append_left _ (List.mem_append_left _ hy))
        · exact hmvC y hy
      · rw [List.mem_singleton.1 hy]
        obtain ⟨y', hy', hfy⟩ := (mapM_get' hrfs).2 i h hh
        rw [hf] at hy'
        cases hy'
        exact hfs _ (List.mem_of_getElem? hfy)
    have hih : ∀ (i : Nat) (h : RecIH) (f w : Lean.Expr), mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
        SrcEvalMA (evalEnvOf view cfg decls) C
          (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
            (ps ++ ms ++ mvs ++ [f]).toArray) w ∧ ConstsIn (SibIn decls) w :=
      fun i h f w h1 h2 h3 => ihih i h f w h1 h2 h3 (hIC i h f h1 h2)
    have hK : ConstsIn (SibIn decls) (mkAppN mk (fs ++ ihvs).toArray) := by
      refine ConstsIn_mkAppN.2 ⟨hmvC _ (List.mem_of_getElem? hmk), fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact hfs x hx
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        obtain ⟨f, hf⟩ : ∃ f, rfs[i]? = some f := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨h, hh⟩ : ∃ h, mi.ihs[i]? = some h := ⟨_, List.getElem?_eq_getElem (by
          have := (mapM_get' hrfs).1; omega)⟩
        exact (hih i h f _ hh hf (List.getElem?_eq_getElem hi)).2
    obtain ⟨eb, hv⟩ := ihb hK
    exact ⟨.recIotaMut hcr' hT hcT (ExtA.recBlock?_restrictA hsub hcl hcr' hblk) hni hniv hj hshape hihs
      hmemb hsib' hsort hps hms hmins hlm (fun i m mv h1 h2 => (hmv i m mv h1 h2).1) em hcv' hmi hmk
      hrfs hrl (fun i h f w h1 h2 h3 => (hih i h f w h1 h2 h3).1) eb, hv⟩
  | @recIotaNested c rv T₀ iv₀ motives minors maj mj rl mi mk us v ps ms mins mvs fs rfs ihvs rvs
      Ts j k hcr hall hind hnn hnm hrvs hj hcj hni hrs hihs hmemb hps hms hmins hlm _ _ hrl hrv hmi
      hmk hrfs hrlen _ _ ihmin ihmaj ihih ihb =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    have hcr' := (findDecl_agree hsub hcD.1).trans hcr
    have hmv : ∀ i m mv, mins[i]? = some m → mvs[i]? = some mv →
        SrcEvalMA (evalEnvOf view cfg decls) C m mv ∧ ConstsIn (SibIn decls) mv :=
      fun i m mv h1 h2 => ihmin i m mv h1 h2 (has m (by simp [mem h1]))
    obtain ⟨em, hmjC⟩ := ihmaj (has _ (by simp))
    obtain ⟨hrv', hfs⟩ := RuleValue.restrictS hsub hrv hmjC
    have hmvC : ∀ x ∈ mvs, ConstsIn (SibIn decls) x := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨m, hm⟩ : ∃ m, mins[i]? = some m := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hmv i m _ hm (List.getElem?_eq_getElem hi)).2
    have hT₀D : (findDecl decls T₀).isSome :=
      (hcl _ (findDecl_eq_some hcr').1).2.2.2.2 rv rfl T₀ (by rw [hall]; exact List.mem_cons_self)
    have hind' : EvalEnv.indOf? (evalEnvOf view cfg decls) T₀ = some iv₀ :=
      (indOf?_restrict hsub hT₀D).trans hind
    -- the recursors of the block's motives
    have hnest' : ∀ m < rv.numMotives, (findDecl decls (blockRecName rv.all m)).isSome :=
      fun m hm => (hcD.2 rv hcr').2 T₀ Ts iv₀ hall (findDecl_of_indOf? hind') hnn m (hnm ▸ hm)
    have hrvs' := blockRecs?_restrict (a' := axiomatized view cfg) (rp' := preDef? view cfg) hsub
      hnest' hrvs
    have hSibB : ∀ m < rv.numMotives, SibIn decls (blockRecName rv.all m) := fun m hm => by
      refine ⟨hnest' m hm, fun rv'' hrv'' => ?_⟩
      have hP'' : findDecl P (blockRecName rv.all m) = some (.recInfo rv'') :=
        (findDecl_agree hsub (hnest' m hm)).symm.trans hrv''
      have h0 := hrvs
      unfold EvalEnv.blockRecs? at h0
      obtain ⟨y, hy, hfy⟩ := (mapM_get' h0).2 m m (List.getElem?_range hm)
      simp only [evalEnvOf, hP'', Option.some.injEq] at hfy
      subst hfy
      have hra : rv''.all = rv.all := (hrs rv'' (List.mem_of_getElem? hy)).1
      rw [hra]
      exact ⟨(hcD.2 rv hcr').1, (hcD.2 rv hcr').2⟩
    have hIC : ∀ (i : Nat) h f, mi.ihs[i]? = some h → rfs[i]? = some f →
        ConstsIn (SibIn decls) (mkAppN (.const (blockRecName rv.all h.member) us)
          (ps ++ ms ++ mvs ++ [f]).toArray) := by
      intro i h f hh hf
      have hml := hmemb mi (List.mem_of_getElem? hmi) h (List.mem_of_getElem? hh)
      refine ConstsIn_mkAppN.2 ⟨hSibB _ hml, fun y hy => ?_⟩
      rcases List.mem_append.1 hy with hy | hy
      · rcases List.mem_append.1 hy with hy | hy
        · exact has y (List.mem_append_left _ (List.mem_append_left _ hy))
        · exact hmvC y hy
      · rw [List.mem_singleton.1 hy]
        obtain ⟨y', hy', hfy⟩ := (mapM_get' hrfs).2 i h hh
        rw [hf] at hy'
        cases hy'
        exact hfs _ (List.mem_of_getElem? hfy)
    have hih : ∀ (i : Nat) (h : RecIH) (f w : Lean.Expr), mi.ihs[i]? = some h → rfs[i]? = some f →
        ihvs[i]? = some w →
        SrcEvalMA (evalEnvOf view cfg decls) C
          (mkAppN (.const (blockRecName rv.all h.member) us) (ps ++ ms ++ mvs ++ [f]).toArray) w ∧
          ConstsIn (SibIn decls) w :=
      fun i h f w h1 h2 h3 => ihih i h f w h1 h2 h3 (hIC i h f h1 h2)
    have hK : ConstsIn (SibIn decls) (mkAppN mk (fs ++ ihvs).toArray) := by
      refine ConstsIn_mkAppN.2 ⟨hmvC _ (List.mem_of_getElem? hmk), fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact hfs x hx
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        obtain ⟨f, hf⟩ : ∃ f, rfs[i]? = some f := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨h, hh⟩ : ∃ h, mi.ihs[i]? = some h := ⟨_, List.getElem?_eq_getElem (by
          have := (mapM_get' hrfs).1; omega)⟩
        exact (hih i h f _ hh hf (List.getElem?_eq_getElem hi)).2
    obtain ⟨eb, hv⟩ := ihb hK
    exact ⟨.recIotaNested hcr' hall hind' hnn hnm hrvs' hj hcj hni hrs hihs hmemb hps hms hmins
      hlm (fun i m mv h1 h2 => (hmv i m mv h1 h2).1) em hrl hrv' hmi hmk hrfs hrlen
      (fun i h f w h1 h2 h3 => (hih i h f w h1 h2 h3).1) eb, hv⟩
  | proj _ hcv hfs ihm =>
    intro hc
    obtain ⟨em, hmv⟩ := ihm hc.2
    obtain ⟨hcv', hfsC⟩ := CtorValue.restrictS hsub hcv hmv
    exact ⟨.proj em hcv' hfs, hfsC _ (mem hfs)⟩
  | projProp hS _ hm ihm =>
    intro hc
    obtain ⟨em, hmv⟩ := ihm hc.2
    refine ⟨.projProp ((propInd_agree hsub hc.1.1).trans hS) em ?_, hc.1, hmv⟩
    rcases hm with hm | hm
    · exact .inl (ExtA.AtomSpine.restrictA hsub hcl hm (SibIn_isSome hmv))
    · exact .inr (ExtA.PropProj.restrictA hsub hcl hm (SibIn_isSome hmv))
  | lit => intro hc; exact ⟨.lit, hc⟩
  | appCong hns hkf _ hb _ ihf iha =>
    intro hc
    obtain ⟨ef, hf'⟩ := ihf hc.1
    obtain ⟨ea, ha'⟩ := iha hc.2
    exact ⟨.appCong (fun hs => hns ((ExtA.shortSpine_iffA hsub hcl (SibIn_isSome hc)).1 hs)) hkf ef
      (fun hb' => hb (ExtA.BlocksCong_subA hsub hcl (SibIn_isSome hf') hb')) ea, hf', ha'⟩
  | mdata _ ih =>
    intro hc
    obtain ⟨e1, hv⟩ := ih hc
    exact ⟨.mdata e1, hv⟩
  | atom h => intro hc; exact ⟨.atom h, hc⟩
  | kernelConst hk => intro hc; exact ⟨.kernelConst hk, hc⟩
  | kernelOp hk hlen hlen' _ hv ih =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    obtain ⟨hv', hvC⟩ := resExprA_restrict hsub hcl (fun _ => valueUnread_of_path) hres hcD hv
    exact ⟨.kernelOp hk hlen hlen' (fun i a x h1 h2 => (ih i a x h1 h2 (has a (mem h1))).1) hv',
      hvC⟩
  | natZero => intro _; exact ⟨.natZero, trivial⟩
  | natSucc _ ih => intro hc; exact ⟨.natSucc (ih hc.2).1, trivial⟩

  | kernelOpApp hns hk hlen _ _ hv ihf iha =>
    intro hc
    obtain ⟨ef, hfC⟩ := ihf hc.1
    obtain ⟨ea, -⟩ := iha hc.2
    obtain ⟨hv', hvC⟩ := resExprA_restrict hsub hcl (fun _ => valueUnread_of_path) hres (ConstsIn_mkAppN.1 hfC).1 hv
    exact ⟨.kernelOpApp (fun hs => hns ((ExtA.shortSpine_iffA hsub hcl (SibIn_isSome hc)).1 hs))
      hk hlen ef ea hv', hvC⟩

end EraseProof.Machine
