import EraseProof.Machine.DepClosedA

/-!
# Restriction and extension of the global environment, for a closure that leaves out unread values

`collectDeps` can leave the kernel value of a function with a compiled body out of its closure (`Erasure.compiledLeaf`), so the
closure is closed only up to these values (`Machine.DepClosedA`). Neither the source evaluation nor the relation reads them:

* `SrcEval.restrictA`: evaluation in the program restricts to the closure;
* `Erases.extendA`: the relation at the closure is the relation at the program.

Counterpart: weakening of the global environment in MetaRocq (`MR E/EWcbvEval.v`, `eval_weakening`; `MR E/ESubstitution.v:73`,
`erases_extends`), whose `extends` asks nothing of the bodies of axioms.
-/

open Lean Erasure

namespace EraseProof

open Restrict Extend Machine Machine.ExtA in
/-- Evaluation in the program restricts to a sub-environment that contains the
constants of the term and of the compiled pre-definitions of its declarations that are not
recognized `casesOn`, and that is dependency-closed up to the values that `ax` exempts, none of which the evaluation unfolds (`hax`);
the result's constants lie in it, in a program that lists every
constructor among its inductive's constructors. Reference: weakening of the global
environment for evaluation (`MR E/EWcbvEval.v`, `eval_weakening`), read in the restricting
direction. -/
theorem SrcEval.restrictA {C : Expr → Expr → Prop} {decls P : List ConstantInfo} {e v : Expr} {view : EnvView}
    {cfg : ErasureConfig} (hsub : SubEnv decls P) {ax : ConstantInfo → Bool}
    (hax : ∀ ci, axiomatized view cfg ci = false → preDef? view cfg ci = none → ax ci = false)
    (hcl : DepClosedA decls ax)
    (hpcl : ∀ ci ∈ decls, ∀ pre, preDef? view cfg ci = some pre →
      (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone →
      ConstsIn (SibIn decls) pre)
    (hscl : ∀ ci ∈ decls, ∀ x, ReadExpr decls ci x → (ax ci = false ∨ x = ci.type) → ConstsIn (SibIn decls) x)
    (hctors : ∀ C cv, findDecl P C = some (.ctorInfo cv) →
      ∃ iv, findDecl P cv.induct = some (.inductInfo iv) ∧ C ∈ iv.ctors)
    (hc : ConstsIn (SibIn decls) e)
    (hev : SrcEval (evalEnvOf view cfg P) C e v) :
    SrcEval (evalEnvOf view cfg decls) C e v ∧ ConstsIn (SibIn decls) v := by
  have mem : ∀ {l : List Expr} {i : Nat} {x : Expr}, l[i]? = some x → x ∈ l :=
    fun h => List.mem_of_getElem? h
  have agreeCases : ∀ {c : Name} {iv : InductiveVal}, (findDecl decls c).isSome →
      (evalEnvOf view cfg P).casesOn? c = some iv →
      EvalEnv.casesOn? ⟨decls, axiomatized view cfg, preDef? view cfg⟩ c = some iv := fun hcD hco =>
    (casesOn?_agreeA hsub hcl hcD (axiomatized view cfg) (axiomatized view cfg)).trans hco
  revert hc
  induction hev with
  | beta hns _ _ _ ihf iha ihb =>
    intro hc
    obtain ⟨ef, hlam⟩ := ihf hc.1
    obtain ⟨ea, ha'⟩ := iha hc.2
    obtain ⟨eb, hv⟩ := ihb (ConstsIn_instantiate1' ha' hlam.2)
    exact ⟨.beta (fun hs => hns ((shortSpine_iffA hsub hcl (SibIn_isSome hc)).1 hs)) ef ea eb, hv⟩
  | zeta _ _ ihv ihb =>
    intro hc
    obtain ⟨ev, hv'⟩ := ihv hc.2.1
    obtain ⟨eb, hv⟩ := ihb (ConstsIn_instantiate1' hv' hc.2.2)
    exact ⟨.zeta ev eb, hv⟩
  | delta hu _ ih =>
    intro hc
    have hu' := (unfold?_agreeA (a := axiomatized view cfg) hsub hcl hc.1).trans hu
    obtain ⟨eb, hv⟩ := ih (ConstsIn_instLevels (unfold?_constsSA hax hscl hu'))
    exact ⟨.delta hu' eb, hv⟩
  | deltaRec hfd hdef hcas hat hax hpre hlam hlen hlv _ hC _ iha ihp =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    have hfd' := (findDecl_agree hsub hcD.1).trans hfd
    have hcas' := (casesOn?_agreeA (rp := preDef? view cfg) hsub hcl hcD.1
      (axiomatized view cfg) (axiomatized view cfg)).trans hcas
    have hargs := fun i x w (hx : _[i]? = some x) (hw : _[i]? = some w) =>
      iha i x w hx hw (has x (mem hx))
    obtain ⟨ep, hv⟩ := ihp (ConstsIn_mkAppN.2 ⟨ConstsIn_instLevels
      (hpcl _ (findDecl_eq_some hfd').1 _ hpre (by
        rw [(findDecl_eq_some hfd').2]; exact Option.isNone_iff_eq_none.2 hcas')), fun w hw => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        exact (hargs i _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hi)).2⟩)
    exact ⟨.deltaRec hfd' hdef hcas'
      ((isAtom_agreeA (a := axiomatized view cfg) hsub hcl hcD.1).trans hat) hax hpre hlam hlen
      hlv (fun i x w hx hw => (hargs i x w hx hw).1) hC ep, hv⟩
  | constAtom ha =>
    intro hc
    exact ⟨.constAtom ((isAtom_agreeA (a := axiomatized view cfg) hsub hcl hc.1).trans ha), hc⟩
  | eta he =>
    intro hc
    have he' := (etaSpine?_agreeA (a := axiomatized view cfg) hsub hcl
      (ConstsIn_mkAppN.1 hc).1.1).trans he
    exact ⟨.eta he', etaSpine?_subSA hsub hcl hscl he' hc⟩
  | @ctor c cv us as vs hcv hl hlv _ ih =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    refine ⟨.ctor ((findDecl_agree hsub hcD.1).trans hcv) hl hlv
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
    have hcnD := ctor_mem_of_casesOn?A hcl hco' (hct ▸ List.mem_singleton_self _)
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
        SrcEval (evalEnvOf view cfg decls) C m mv ∧ ConstsIn (SibIn decls) mv :=
      fun i m mv h1 h2 => ihmin i m mv h1 h2 (has m (by simp [mem h1]))
    obtain ⟨em, hmjC⟩ := ihmaj (has _ (by simp))
    have hTD : (findDecl decls T).isSome :=
      (hcl _ (findDecl_eq_some hcr').1).2.2.2.2 rv rfl T (by rw [hall]; exact List.mem_singleton_self _)
    obtain ⟨hcv', hfs⟩ := CtorValue.restrictS hsub hcv (natLitCtor_restrictSA hsub hcl hctors hTD hcv hmjC)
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
        SrcEval (evalEnvOf view cfg decls) C (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w ∧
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
    exact ⟨.recIota hcr' hall hcT (recBlock?_restrictA hsub hcl hcr' hblk) hni hshape hihs hps
      hms hmins hlm (fun i m mv h1 h2 => (hmv i m mv h1 h2).1) hlamb em hcv' hmi hmk hrfs hrl
      (fun i f w h1 h2 => (hih i f w h1 h2).1) eb, hv⟩
  | @recIotaMut c rv T cvs motives minors maj mj k mi mk us v ps ms mins mvs fs rfs ihvs ivs j hcr
      hT hcT hblk hni hniv hj hshape hihs hmemb hsib hsort hps hms hmins hlm _ _ hcv hmi hmk hrfs hrl
      _ _ ihmin ihmaj ihih ihb =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    have hcr' := (findDecl_agree hsub hcD.1).trans hcr
    have hmv : ∀ i m mv, mins[i]? = some m → mvs[i]? = some mv →
        SrcEval (evalEnvOf view cfg decls) C m mv ∧ ConstsIn (SibIn decls) mv :=
      fun i m mv h1 h2 => ihmin i m mv h1 h2 (has m (by simp [mem h1]))
    obtain ⟨em, hmjC⟩ := ihmaj (has _ (by simp))
    have hTD : (findDecl decls T).isSome :=
      (hcl _ (findDecl_eq_some hcr').1).2.2.2.2 rv rfl T hT
    obtain ⟨hcv', hfs⟩ := CtorValue.restrictS hsub hcv
      (natLitCtor_restrictSA hsub hcl hctors hTD hcv hmjC)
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
    have hih : ∀ (i : Nat) (h : RecIH) (f w : Expr), mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
        SrcEval (evalEnvOf view cfg decls) C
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
    exact ⟨.recIotaMut hcr' hT hcT (recBlock?_restrictA hsub hcl hcr' hblk) hni hniv hj hshape hihs
      hmemb hsib' hsort hps hms hmins hlm (fun i m mv h1 h2 => (hmv i m mv h1 h2).1) em hcv' hmi hmk
      hrfs hrl (fun i h f w h1 h2 h3 => (hih i h f w h1 h2 h3).1) eb, hv⟩
  | @recIotaNested c rv T₀ iv₀ motives minors maj mj rl mi mk us v ps ms mins mvs fs rfs ihvs rvs
      Ts j k hcr hall hind hnn hnm hrvs hj hcj hni hrs hihs hmemb hps hms hmins hlm _ _ hrl hrv hmi
      hmk hrfs hrlen _ _ ihmin ihmaj ihih ihb =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    have hcr' := (findDecl_agree hsub hcD.1).trans hcr
    have hmv : ∀ i m mv, mins[i]? = some m → mvs[i]? = some mv →
        SrcEval (evalEnvOf view cfg decls) C m mv ∧ ConstsIn (SibIn decls) mv :=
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
    have hih : ∀ (i : Nat) (h : RecIH) (f w : Expr), mi.ihs[i]? = some h → rfs[i]? = some f →
        ihvs[i]? = some w →
        SrcEval (evalEnvOf view cfg decls) C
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
  | appCong hns _ hb _ ihf iha =>
    intro hc
    obtain ⟨ef, hf'⟩ := ihf hc.1
    obtain ⟨ea, ha'⟩ := iha hc.2
    exact ⟨.appCong (fun hs => hns ((shortSpine_iffA hsub hcl (SibIn_isSome hc)).1 hs)) ef
      (fun hb' => hb (BlocksCong_subA hsub hcl (SibIn_isSome hf') hb')) ea, hf', ha'⟩
  | mdata _ ih =>
    intro hc
    obtain ⟨e1, hv⟩ := ih hc
    exact ⟨.mdata e1, hv⟩
  | atom h => intro hc; exact ⟨.atom h, hc⟩

open Extend Machine Machine.ExtA in
/-- Moving the relation from a sub-environment that is dependency-closed up to the values that `ax` exempts to the program (the final
theorem's last step): the relation reads, about the constants of the term and of the compiled
pre-definitions of `decls` that are not recognized `casesOn` (the bodies of `Erases.constFix`),
only what `decls` and `P` agree on. Reference: `erases_extends` (`MR E/ESubstitution.v:73`),
weakening of the global environment. -/
theorem Erases.extendA {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
    {decls P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Expr} {tb : LBTerm}
    (hsub : SubEnv decls P) {ax : ConstantInfo → Bool} (hcl : DepClosedA decls ax)
    (hpcl : ∀ ci ∈ decls, ∀ pre, preDef? view cfg ci = some pre →
      (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone →
      ConstsIn (fun c => (findDecl decls c).isSome) pre)
    (hc : ConstsIn (fun c => (findDecl decls c).isSome) e)
    (h : Erases E B lps (evalEnvOf view cfg decls) Γ Δ e tb) :
    Erases E B lps (evalEnvOf view cfg P) Γ Δ e tb := by
  have mem : ∀ {l : List Expr} {i : Nat} {x : Expr}, l[i]? = some x → x ∈ l :=
    fun h => List.mem_of_getElem? h
  refine Erases.rec
    (motive_1 := fun Γ Δ e tb _ => ConstsIn (fun c => (findDecl decls c).isSome) e →
      Erases E B lps (evalEnvOf view cfg P) Γ Δ e tb)
    (motive_2 := fun Γ Δ k e br _ => ConstsIn (fun c => (findDecl decls c).isSome) e →
      ErasesAlt E B lps (evalEnvOf view cfg P) Γ Δ k e br)
    ?bvar ?fvar ?lam ?letE ?app ?const ?fixVar ?constFix ?ctor ?cases ?casesReduced ?eta ?proj
    ?litZero ?litSucc ?quotMk ?quotLift ?recLet ?recFix ?mdata ?box ?done ?alam ?intro h hc
  case bvar => intros; exact .bvar
  case fvar => intros; exact .fvar
  case lam => intro _ _ _ _ _ _ _ _ _ hA hAt _ ih hC; exact .lam hA hAt (ih hC.2)
  case letE =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv hvt _ _ ihv ihb hC
    exact .letE hv hvt (ihv hC.2.1) (ihb hC.2.2)
  case app =>
    intro _ _ _ _ _ _ _ hns _ _ ihf iha hC
    exact .app (fun hs => hns (specialSpine_of_agreeA hsub hcl hC.1 hs)) (ihf hC.1) (iha hC.2)
  case const =>
    intro c _ _ _ _ hat hsa hnr hC
    refine .const ?_ ?_ fun rv hrv => hnr rv ?_
    · exact (isAtom_agreeA (a := axiomatized view cfg) hsub hcl hC).symm.trans hat
    · exact (specialArity_agreeA (a := axiomatized view cfg) hsub hcl hC).symm.trans hsa
    · exact (findDecl_agree hsub hC).trans hrv
  case fixVar =>
    intro c _ _ _ _ _ _ hat hTr hF hC
    exact .fixVar ((isAtom_agreeA (a := axiomatized view cfg) hsub hcl hC).symm.trans hat) hTr hF
  case constFix =>
    intro c ci pre _ _ _ _ _ _ _ hci hdef hcas hat hax hpre hB hi hn _ hcl' hfv ih hC
    refine .constFix (findDecl_sub hsub hci) hdef
      ((casesOn?_agreeA hsub hcl hC _ _).symm.trans hcas)
      ((isAtom_agreeA (a := axiomatized view cfg) hsub hcl hC).symm.trans hat) hax hpre
      (hB.subC fun c' ci' h' => ?_) hi hn (fun m' hm' => ih m' hm' (ConstsIn_instLevels ?_)) hcl' hfv
    · have hC' : (findDecl decls c').isSome := by
        rw [show findDecl decls c' = some ci' from h']; rfl
      exact ⟨findDecl_sub hsub h', fun h => (casesOn?_agreeA hsub hcl hC' _ _).symm.trans h,
        fun h => (isAtom_agreeA (a := axiomatized view cfg) hsub hcl hC').symm.trans h, id, fun _ => id⟩
    · obtain ⟨ci', hci', hpre', -⟩ := hB.decl m' hm'
      refine hpcl ci' (findDecl_eq_some hci').1 m'.pre hpre' ?_
      rw [(findDecl_eq_some hci').2]
      refine Option.isNone_iff_eq_none.2 ?_
      rcases hB.multi with h1 | h1
      · obtain ⟨m₀, rfl⟩ := List.length_eq_one_iff.1 h1
        rw [List.mem_singleton.1 hm', ← List.mem_singleton.1 (List.mem_of_getElem? hi), hn]
        exact hcas
      · exact (h1 m' hm').2.1
  case ctor =>
    intro _ _ _ _ _ _ _ as _ hcv hnp hid hle hlen _ ih hC
    have has := (ConstsIn_mkAppN.1 hC).2
    exact .ctor (findDecl_sub hsub hcv) hnp (IndIdOf_sub hsub hid) hle hlen
      fun i a a' ha ha' => ih i a a' ha ha' (has a (mem ha))
  case cases =>
    intro c iv _ _ _ _ _ _ _ pre alts extra _ _ hco hnr hss hid hpre halts _ hbrs hcf _ hlex _
      ihm iha ihe hC
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hC
    have hco' : (evalEnvOf view cfg P).casesOn? c = some iv :=
      (casesOn?_agreeA hsub hcl hcD _ _).symm.trans hco
    refine .cases hco' hnr hss (IndIdOf_sub hsub hid) hpre halts (ihm (has _ (by simp))) hbrs
      (fun i cn h => ?_) (fun i cn alt br k h1 h2 h3 h4 => ?_) hlex
      (fun i a a' ha ha' => ihe i a a' ha ha' (has a (by simp [mem ha])))
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hcf i cn h)
      exact (ctorFields_sub (a := axiomatized view cfg) hsub hk).symm ▸ rfl
    · obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 (hcf i cn h1)
      have := (ctorFields_sub hsub hk').symm.trans h4
      cases this
      exact iha i cn alt br k h1 h2 h3 hk' (has alt (by simp [mem h2]))
  case casesReduced =>
    intro c iv _ _ _ _ _ alt _ _ _ _ extra _ hco hfe hcs hcv hidx hpre _ hlex _ iha ihe hC
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hC
    have hco' : (evalEnvOf view cfg P).casesOn? c = some iv :=
      (casesOn?_agreeA hsub hcl hcD _ _).symm.trans hco
    exact .casesReduced hco' hfe hcs (findDecl_sub hsub hcv) hidx hpre (iha (has alt (by simp)))
      hlex fun i a a' ha ha' => ihe i a a' ha ha' (has a (by simp [mem ha]))
  case eta =>
    intro _ _ _ _ _ _ _ _ heta _ ih hC
    obtain ⟨heta', hC'⟩ := etaSpine?_subA hsub hcl heta hC
    exact .eta heta' (ih hC')
  case proj =>
    intro _ _ _ _ _ _ _ _ _ hss hid hS hsort _ ih hC
    exact .proj hss (IndIdOf_sub hsub hid) (findDecl_sub hsub hS) hsort (ih hC.2)
  case litZero => intro _ _ _ _ hid _; exact .litZero (IndIdOf_sub hsub hid)
  case litSucc => intro _ _ _ _ _ _ hid _ ih hC; exact .litSucc (IndIdOf_sub hsub hid) (ih hC)
  case quotMk =>
    intros; rename_i hcq hk _ hlex _ iha ihe hC
    obtain ⟨-, has⟩ := ConstsIn_mkAppN.1 hC
    exact .quotMk (findDecl_sub hsub hcq) hk (iha (has _ (by simp))) hlex
      fun i a a' ha ha' => ihe i a a' ha ha' (has a (by simp [mem ha]))
  case quotLift =>
    intros; rename_i hcq hk _ _ hlex _ ihf ihq ihe hC
    obtain ⟨-, has⟩ := ConstsIn_mkAppN.1 hC
    exact .quotLift (findDecl_sub hsub hcq) hk (ihf (has _ (by simp))) (ihq (has _ (by simp)))
      hlex fun i a a' ha ha' => ihe i a a' ha ha' (has a (by simp [mem ha]))
  case recLet =>
    intros; rename_i hcr hF hps hms hmins his hlm _ hli _ _ hle _ ihmin ihis ihmaj ihext hC
    obtain ⟨-, has⟩ := ConstsIn_mkAppN.1 hC
    exact .recLet (findDecl_sub hsub hcr) (RecFixOf.sub hsub hF) hps hms hmins his hlm
      (fun i x x' h1 h2 => ihmin i x x' h1 h2 (has x (by simp [mem h1]))) hli
      (fun i x x' h1 h2 => ihis i x x' h1 h2 (has x (by simp [mem h1])))
      (ihmaj (has _ (by simp))) hle
      (fun i x x' h1 h2 => ihext i x x' h1 h2 (has x (by simp [mem h1])))
  case recFix =>
    intros; rename_i hcr hF hps hms hmins his hlw _ hws hli _ _ hle _ ihmin ihis ihmaj ihext hC
    obtain ⟨-, has⟩ := ConstsIn_mkAppN.1 hC
    exact .recFix (findDecl_sub hsub hcr) (RecFixOf.sub hsub hF) hps hms hmins his hlw
      (fun i x x' h1 h2 => ihmin i x x' h1 h2 (has x (by simp [mem h1]))) hws hli
      (fun i x x' h1 h2 => ihis i x x' h1 h2 (has x (by simp [mem h1])))
      (ihmaj (has _ (by simp))) hle
      (fun i x x' h1 h2 => ihext i x x' h1 h2 (has x (by simp [mem h1])))
  case mdata => intro _ _ _ _ _ _ _ ih hC; exact .mdata (ih hC)
  case box => intro _ _ _ _ hb _; exact .box hb
  case done => intro _ _ _ _ _ _ ih hC; exact .done (ih hC)
  case alam => intro _ _ _ _ _ _ _ _ _ _ _ hA hAt _ ih hC; exact .lam hA hAt (ih hC.2)
  case intro =>
    intro _ _ _ _ _ _ _ _ _ _ _ he hty _ ih hC
    exact .intro he hty (ih ⟨ConstsIn_lift hC, trivial⟩)

end EraseProof
