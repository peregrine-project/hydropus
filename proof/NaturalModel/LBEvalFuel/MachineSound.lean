import NaturalModel.LBEvalFuel.MachineSubst

/-!
# Environments with closed bodies

`BodiesClosed lenv`: every constant body stored in the λ□ environment `lenv` is closed.
`bodiesClosed_of_B`: the Boolean check `bodiesClosedB` implies it.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift

namespace NaturalModel.LBEvalFuel

/-- Well-formed values. -/
inductive OK (lenv : GlobalDeclarations) : Val → Prop
  | box : OK lenv .box
  | prim (p : PrimVal) : OK lenv (.prim p)
  | lam {na : BinderName} {b : LBTerm} {env : List Val} :
      closedn (env.length + 1) b = true → (∀ w ∈ env, OK lenv w) → OK lenv (.lam na b env)
  | fix {defs : List (@FixDef LBTerm)} {idx : Nat} {env args : List Val} :
      closednD (env.length + defs.length) defs = true →
      (∀ w ∈ env, OK lenv w) → (∀ w ∈ args, OK lenv w) →
      closedn 0 (rb (.fix defs idx env args)) = true →
      LBEval defaultFlags lenv (rb (.fix defs idx env args)) (rb (.fix defs idx env args)) →
      OK lenv (.fix defs idx env args)
  | ctor {ind : InductiveId} {c : Nat} {args : List Val} :
      (∀ w ∈ args, OK lenv w) → closedn 0 (rb (.ctor ind c args)) = true →
      LBEval defaultFlags lenv (rb (.ctor ind c args)) (rb (.ctor ind c args)) →
      OK lenv (.ctor ind c args)

theorem allClosed_rbL_of {env : List Val} (h : ∀ w ∈ env, closedn 0 (rb w) = true) :
    AllClosed (rbL env) := by
  rw [rbL_eq_map]
  intro t ht
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
  exact h w hw

theorem OK.closed {lenv : GlobalDeclarations} {v : Val} (h : OK lenv v) :
    closedn 0 (rb v) = true := by
  induction h with
  | box => rfl
  | prim => rfl
  | lam hb _ ih =>
    rw [rb_lam]
    apply closedn_substl _ _ 0 (allClosed_rbL_of ih)
    simpa [length_rbL, closedn, Nat.add_comm] using hb
  | fix _ _ _ hc _ => exact hc
  | ctor _ hc _ => exact hc

theorem OK.self {lenv : GlobalDeclarations} {v : Val} (h : OK lenv v) :
    LBEval defaultFlags lenv (rb v) (rb v) := by
  cases h with
  | box => exact .atom rfl
  | prim => exact .prim
  | lam => exact .atom rfl
  | fix _ _ _ _ h => exact h
  | ctor _ _ h => exact h

theorem allClosed_rbL {lenv : GlobalDeclarations} {env : List Val} (h : ∀ w ∈ env, OK lenv w) :
    AllClosed (rbL env) :=
  allClosed_rbL_of fun w hw => (h w hw).closed

theorem rbL_snoc (args : List Val) (va : Val) : rbL (args ++ [va]) = rbL args ++ [rb va] := by
  simp [rbL_eq_map]

/-- Soundness of the machine at fuel `n`. -/
def MevSound (lenv : GlobalDeclarations) (n : Nat) : Prop :=
  ∀ (env : List Val) (t : LBTerm) (v : Val), (∀ w ∈ env, OK lenv w) →
    closedn env.length t = true → mev n lenv env t = some v →
    LBEval defaultFlags lenv (substl (rbL env) t) (rb v) ∧ OK lenv v

/-- Soundness of the application of values at fuel `n`. -/
def MappSound (lenv : GlobalDeclarations) (n : Nat) : Prop :=
  ∀ (vf va v : Val) (s a : LBTerm), OK lenv vf → OK lenv va → closedn 0 s = true →
    closedn 0 a = true → LBEval defaultFlags lenv s (rb vf) → LBEval defaultFlags lenv a (rb va) →
    mapp n lenv vf va = some v → LBEval defaultFlags lenv (.app s a) (rb v) ∧ OK lenv v

theorem foldl_sound {lenv : GlobalDeclarations} {n : Nat} (hm : MappSound lenv n) :
    ∀ (ws : List Val) (vf : Val) (s : LBTerm) (v : Val), OK lenv vf → closedn 0 s = true →
      LBEval defaultFlags lenv s (rb vf) → (∀ w ∈ ws, OK lenv w) →
      ws.foldlM (fun v w => mapp n lenv v w) vf = some v →
      LBEval defaultFlags lenv (mkApps s (rbL ws)) (rb v) ∧ OK lenv v
  | [], vf, s, v, hvf, _, hs, _, h => by
    simp only [List.foldlM_nil] at h
    cases h
    exact ⟨hs, hvf⟩
  | w :: ws, vf, s, v, hvf, hsc, hs, hws, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨v1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    have hw : OK lenv w := hws w List.mem_cons_self
    obtain ⟨e1, hok1⟩ := hm vf w v1 s (rb w) hvf hw hsc hw.closed hs hw.self h1
    have hsc' : closedn 0 (.app s (rb w)) = true := by
      simp [closedn, hsc, hw.closed]
    exact foldl_sound hm ws v1 _ v hok1 hsc' e1 (fun x hx => hws x (List.mem_cons_of_mem _ hx)) h2

theorem mapp_succ_sound {lenv : GlobalDeclarations} {n : Nat} (hev : MevSound lenv n)
    (hm : MappSound lenv n) : MappSound lenv (n + 1) := by
  intro vf va v s a hvf hva hsc hac hs ha h
  cases vf with
  | box =>
    simp only [mapp] at h
    cases h
    exact ⟨LBEval.box hs ha, OK.box⟩
  | prim p => simp [mapp] at h
  | lam na b env =>
    simp only [mapp] at h
    cases hvf with
    | lam hb henv =>
      have hts := allClosed_rbL henv
      have hva1 : AllClosed [rb va] := by
        intro x hx
        simp only [List.mem_singleton] at hx
        subst hx
        exact hva.closed
      have henv' : ∀ w ∈ va :: env, OK lenv w := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hva
        · exact henv w hw
      obtain ⟨e, hok⟩ := hev (va :: env) b v henv' (by simpa using hb) h
      refine ⟨LBEval.beta (b := substlAt 1 (rbL env) b) hs ha ?_, hok⟩
      have hsub := substl_substlAt hva1 (rbL env) b hts
      show LBEval defaultFlags lenv (substl [rb va] (substlAt 1 (rbL env) b)) (rb v)
      simp only [List.length_singleton] at hsub
      rw [hsub]
      exact e
  | fix defs idx env args =>
    cases hvf with
    | fix hD henv hargs hc hself =>
    simp only [mapp] at h
    have hts := allClosed_rbL henv
    have hfixc : closedn 0 (.fix (substlAtD defs.length (rbL env) defs) idx) = true :=
      (closedn_mkApps'.mp hc).1
    have hfs : AllClosed (fixSubst (substlAtD defs.length (rbL env) defs)) := by
      intro x hx
      simp only [fixSubst, List.mem_map] at hx
      obtain ⟨i, _, rfl⟩ := hx
      simpa [closedn] using hfixc
    have hfe : ∀ w ∈ fixEnv defs env, OK lenv w := by
      intro w hw
      simp only [fixEnv, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨i, _, rfl⟩ | hw
      · refine OK.fix hD henv (by simp) ?_ (.atom rfl)
        simpa [rb, rbL, mkApps, closedn] using hfixc
      · exact henv w hw
    split at h
    · rename_i d hd
      have hd' : (substlAtD defs.length (rbL env) defs)[idx]? =
          some { d with body := substlAt defs.length (rbL env) d.body } := by
        simp [substlAtD, hd]
      have hfnc : closedn (fixEnv defs env).length d.body = true := by
        have := closednD_get hD hd
        simpa [fixEnv, Nat.add_comm] using this
      have hfneq : substl (fixSubst (substlAtD defs.length (rbL env) defs))
          (substlAt defs.length (rbL env) d.body) = substl (rbL (fixEnv defs env)) d.body := by
        rw [rbL_fixEnv]
        have := substl_substlAt hfs (rbL env) d.body hts
        have hl : (fixSubst (substlAtD defs.length (rbL env) defs)).length = defs.length := by
          simp [fixSubst, length_substlAtD]
        rw [hl] at this
        exact this
      split at h
      · rename_i hp
        split at h
        · rename_i vfn hfn
          obtain ⟨efn, hokfn⟩ := hev _ _ _ hfe hfnc hfn
          have hfnclosed : closedn 0 (substl (rbL (fixEnv defs env)) d.body) = true :=
            closedn_substl _ _ 0 (allClosed_rbL hfe) (by simpa [length_rbL] using hfnc)
          have hws : ∀ w ∈ args ++ [va], OK lenv w := by
            intro w hw
            rcases List.mem_append.mp hw with hw | hw
            · exact hargs w hw
            · simp only [List.mem_singleton] at hw; subst hw; exact hva
          obtain ⟨e, hok⟩ := foldl_sound hm (args ++ [va]) vfn _ v hokfn hfnclosed efn hws h
          rw [rbL_snoc, mkApps_append_single] at e
          have hcu : cunfoldFix (substlAtD defs.length (rbL env) defs) idx =
              some ((rbL args).length, substl (rbL (fixEnv defs env)) d.body) := by
            simp only [cunfoldFix, hd', Option.map_some, length_rbL, hp]
            rw [← hfneq]
          exact ⟨LBEval.fix rfl hs ha hcu e, hok⟩
        · cases h
      · split at h
        · rename_i hlt
          cases h
          have hcu : cunfoldFix (substlAtD defs.length (rbL env) defs) idx =
              some (d.principalArgIdx, substl (fixSubst (substlAtD defs.length (rbL env) defs))
                (substlAt defs.length (rbL env) d.body)) := by
            simp only [cunfoldFix, hd', Option.map_some]
          have e : LBEval defaultFlags lenv (.app s a) (rb (.fix defs idx env (args ++ [va]))) := by
            rw [rb_fix_snoc]
            exact LBEval.fixValue rfl hs ha hcu (by simpa [length_rbL] using hlt)
          refine ⟨e, OK.fix hD henv ?_ ?_ e.idem⟩
          · intro w hw
            rcases List.mem_append.mp hw with hw | hw
            · exact hargs w hw
            · simp only [List.mem_singleton] at hw; subst hw; exact hva
          · rw [rb_fix_snoc]
            simp [closedn, hc, hva.closed]
        · cases h
    · cases h
  | ctor ind c args =>
    cases hvf with
    | ctor hargs hc hself =>
    simp only [mapp] at h
    split at h
    · rename_i mdecl idecl cdecl hl
      split at h
      · rename_i hlt
        cases h
        have e : LBEval defaultFlags lenv (.app s a) (rb (.ctor ind c (args ++ [va]))) := by
          rw [rb_ctor_snoc]
          exact LBEval.construct rfl hl hs (by simpa [length_rbL] using hlt) ha
        refine ⟨e, OK.ctor ?_ ?_ e.idem⟩
        · intro w hw
          rcases List.mem_append.mp hw with hw | hw
          · exact hargs w hw
          · simp only [List.mem_singleton] at hw; subst hw; exact hva
        · rw [rb_ctor_snoc]
          simp [closedn, hc, hva.closed]
      · cases h
    · cases h

theorem mem_ok_cons {lenv : GlobalDeclarations} {v : Val} {env : List Val} (hv : OK lenv v)
    (henv : ∀ w ∈ env, OK lenv w) : ∀ w ∈ v :: env, OK lenv w := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact hv
  · exact henv w hw

/-- The stored bodies are closed (the first half of `LenvClosed`). -/
def BodiesClosed (lenv : GlobalDeclarations) : Prop :=
  ∀ kn cb b, lookupConst lenv kn = some cb → cb.cst_body = some b → closedn 0 b = true

theorem LenvClosed.bodiesClosed {lenv : GlobalDeclarations} (h : LenvClosed lenv) :
    BodiesClosed lenv :=
  fun kn cb b hl hb => (h kn cb b hl hb).1

theorem mev_succ_sound {lenv : GlobalDeclarations} (hcl : BodiesClosed lenv) {n : Nat}
    (hev : MevSound lenv n) (hm : MappSound lenv n) : MevSound lenv (n + 1) := by
  intro env t v henv ht h
  have hts := allClosed_rbL henv
  cases t with
  | box =>
    simp only [mev] at h
    cases h
    rw [substl_eq_substlAt, substlAt_box]
    exact ⟨.atom rfl, OK.box⟩
  | prim p =>
    simp only [mev] at h
    cases h
    rw [substl_eq_substlAt, substlAt_prim]
    exact ⟨.prim, OK.prim p⟩
  | fvar _ => simp [mev] at h
  | bvar i =>
    simp only [mev] at h
    have hw : OK lenv v := henv v (List.mem_of_getElem? h)
    have hrb : (rbL env)[i]? = some (rb v) := by simp [rbL_eq_map, h]
    rw [substl_bvar _ i _ hts hrb]
    exact ⟨hw.self, hw⟩
  | lambda na b =>
    simp only [mev] at h
    cases h
    have hok : OK lenv (.lam na b env) := OK.lam (by simpa [closedn] using ht) henv
    rw [← rb_lam]
    exact ⟨hok.self, hok⟩
  | fix defs idx =>
    simp only [mev] at h
    cases h
    have hc : closedn 0 (rb (.fix defs idx env [])) = true := by
      rw [rb_fix_nil]
      exact closedn_substl _ _ 0 hts (by simpa [length_rbL] using ht)
    have hok : OK lenv (.fix defs idx env []) :=
      OK.fix (by simpa [closedn] using ht) henv (by simp) hc (.atom rfl)
    rw [← rb_fix_nil]
    exact ⟨hok.self, hok⟩
  | construct ind c args =>
    cases args with
    | cons _ _ => simp [mev] at h
    | nil =>
      simp only [mev] at h
      split at h
      · rename_i hs
        cases h
        rw [substl_eq_substlAt, substlAt_construct_nil]
        have e : LBEval defaultFlags lenv (.construct ind c []) (.construct ind c []) :=
          .atom (by simp [lbAtom, defaultFlags, hs])
        exact ⟨e, OK.ctor (by simp) rfl e⟩
      · cases h
  | const kn =>
    simp only [mev] at h
    split at h
    · rename_i decl hl
      split at h
      · rename_i body hb
        have hbc := hcl kn decl body hl hb
        obtain ⟨e, hok⟩ := hev [] body v (by simp) hbc h
        rw [substl_eq_substlAt, substlAt_const]
        exact ⟨LBEval.delta hl hb e, hok⟩
      · cases h
    · cases h
  | letIn na b0 b1 =>
    simp only [mev] at h
    simp only [closedn, Bool.and_eq_true] at ht
    split at h
    · rename_i v0 h0
      obtain ⟨e0, hok0⟩ := hev env b0 v0 henv ht.1 h0
      obtain ⟨e1, hok1⟩ := hev (v0 :: env) b1 v (mem_ok_cons hok0 henv) (by simpa using ht.2) h
      have hv0 : AllClosed [rb v0] := by
        intro x hx
        simp only [List.mem_singleton] at hx
        subst hx
        exact hok0.closed
      have hsub := substl_substlAt hv0 (rbL env) b1 hts
      simp only [List.length_singleton] at hsub
      rw [substl_eq_substlAt, substlAt_letIn]
      refine ⟨LBEval.zeta e0 ?_, hok1⟩
      show LBEval defaultFlags lenv (substl [rb v0] (substlAt 1 (rbL env) b1)) (rb v)
      rw [hsub]
      exact e1
    · cases h
  | app f a =>
    simp only [mev] at h
    simp only [closedn, Bool.and_eq_true] at ht
    split at h
    · rename_i vf va hf ha
      obtain ⟨ef, hokf⟩ := hev env f vf henv ht.1 hf
      obtain ⟨ea, hoka⟩ := hev env a va henv ht.2 ha
      have hfc := closedn_substl _ f 0 hts (by simpa [length_rbL] using ht.1)
      have hac := closedn_substl _ a 0 hts (by simpa [length_rbL] using ht.2)
      rw [substl_eq_substlAt, substlAt_app]
      exact hm vf va v _ _ hokf hoka hfc hac ef ea h
    · cases h
  | case ip discr brs =>
    obtain ⟨ind, pars⟩ := ip
    simp only [mev] at h
    simp only [closedn, Bool.and_eq_true] at ht
    rw [substl_eq_substlAt, substlAt_case]
    split at h
    · rename_i hd
      obtain ⟨ed, -⟩ := hev env discr .box henv ht.1 hd
      split at h
      · rename_i pars' ns f hi
        split at h
        · rename_i hp
          subst hp
          have hrep : ∀ w ∈ List.replicate ns.length Val.box ++ env, OK lenv w := by
            intro w hw
            rcases List.mem_append.mp hw with hw | hw
            · rw [List.eq_of_mem_replicate hw]; exact OK.box
            · exact henv w hw
          have hfc : closedn (List.replicate ns.length Val.box ++ env).length f = true := by
            have := ht.2
            simp only [closednB, Bool.and_eq_true] at this
            simpa [Nat.add_comm] using this.1
          obtain ⟨e, hok⟩ := hev _ f v hrep hfc h
          have hboxes : AllClosed (List.replicate ns.length LBTerm.box) := by
            intro x hx
            rw [List.eq_of_mem_replicate hx]
            rfl
          have hsub := substl_substlAt hboxes (rbL env) f hts
          simp only [List.length_replicate] at hsub
          refine ⟨LBEval.iotaSing rfl ed hi rfl ?_, hok⟩
          simp only [Nat.zero_add]
          rw [hsub]
          have : List.replicate ns.length LBTerm.box ++ rbL env =
              rbL (List.replicate ns.length Val.box ++ env) := by
            simp [rbL_eq_map, List.map_replicate, rb]
          rw [this]
          exact e
        · cases h
      · cases h
    · rename_i ind' c args hd
      obtain ⟨ed, hokd⟩ := hev env discr _ henv ht.1 hd
      split at h
      · rename_i hi
        subst hi
        split at h
        · rename_i pars' cdecl br hc hb
          split at h
          · rename_i hcond
            obtain ⟨hp, hl, hl'⟩ := hcond
            subst hp
            cases hokd with
            | ctor hargs _ _ =>
            have henv' : ∀ w ∈ (args.drop pars').reverse ++ env, OK lenv w := by
              intro w hw
              rcases List.mem_append.mp hw with hw | hw
              · exact hargs w (List.mem_of_mem_drop (List.mem_reverse.mp hw))
              · exact henv w hw
            have hbc : closedn ((args.drop pars').reverse ++ env).length br.2 = true := by
              have := closednB_get' ht.2 hb
              simp only [List.length_append, List.length_reverse]
              rw [hl']
              simpa [Nat.add_comm] using this
            obtain ⟨e, hok⟩ := hev _ _ v henv' hbc h
            have hgs : AllClosed ((rbL args).drop pars').reverse := by
              intro x hx
              have hx' := List.mem_of_mem_drop (List.mem_reverse.mp hx)
              rw [rbL_eq_map] at hx'
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx'
              exact (hargs w hw).closed
            have hsub := substl_substlAt hgs (rbL env) br.2 hts
            have hlen : ((rbL args).drop pars').reverse.length = br.1.length := by
              simpa [length_rbL] using hl'
            rw [hlen] at hsub
            have hb' : (brs.map fun br => (br.1, substlAt (0 + br.1.length) (rbL env) br.2))[c]? =
                some (br.1, substlAt (0 + br.1.length) (rbL env) br.2) := by
              simp [hb]
            refine ⟨LBEval.iota rfl ed hc hb' (by simpa [length_rbL] using hl)
              (by simpa [length_rbL] using hl') ?_, hok⟩
            simp only [iotaRed, Nat.zero_add]
            rw [hsub]
            have : ((rbL args).drop pars').reverse ++ rbL env =
                rbL ((args.drop pars').reverse ++ env) := by
              simp [rbL_eq_map, List.map_reverse, List.map_drop]
            rw [this]
            exact e
          · cases h
        · cases h
      · cases h
    · cases h
  | proj p discr =>
    simp only [mev] at h
    simp only [closedn] at ht
    rw [substl_eq_substlAt, substlAt_proj]
    split at h
    · rename_i hd
      obtain ⟨ed, -⟩ := hev env discr .box henv ht hd
      split at h
      · rename_i pars' hi
        split at h
        · rename_i hp
          subst hp
          cases h
          exact ⟨LBEval.projProp rfl ed hi, OK.box⟩
        · cases h
      · cases h
    · rename_i ind' c args hd
      obtain ⟨ed, hokd⟩ := hev env discr _ henv ht hd
      split at h
      · rename_i hic
        obtain ⟨hi, hc0⟩ := hic
        subst hi hc0
        split at h
        · rename_i pars' cdecl hcd
          split at h
          · rename_i hcond
            obtain ⟨hp, hl⟩ := hcond
            subst hp
            cases hokd with
            | ctor hargs _ _ =>
            have hw : OK lenv v := hargs v (List.mem_of_getElem? h)
            have ha : (rbL args)[p.paramCount + p.fieldIdx]? = some (rb v) := by
              simp [rbL_eq_map, h]
            exact ⟨LBEval.proj rfl ed hcd (by simpa [length_rbL] using hl) ha hw.self, hw⟩
          · cases h
        · cases h
      · cases h
    · cases h

theorem mev_sound_all {lenv : GlobalDeclarations} (hcl : BodiesClosed lenv) :
    ∀ n, MevSound lenv n ∧ MappSound lenv n
  | 0 => ⟨fun _ _ _ _ _ h => by simp [mev] at h, fun _ _ _ _ _ _ _ _ _ _ _ h => by simp [mapp] at h⟩
  | n + 1 =>
    have ih := mev_sound_all hcl n
    ⟨mev_succ_sound hcl ih.1 ih.2, mapp_succ_sound ih.1 ih.2⟩

/-- Soundness of the machine: a run from the empty environment on a closed term is an evaluation
of the term to the read-back of the result. -/
theorem mev_sound {lenv : GlobalDeclarations} (hcl : BodiesClosed lenv) {n : Nat} {t : LBTerm}
    {v : Val} (ht : closedn 0 t = true) (h : mev n lenv [] t = some v) :
    LBEval defaultFlags lenv t (rb v) :=
  ((mev_sound_all hcl n).1 [] t v (by simp) ht h).1

/-- Soundness of `lbEvalM` for `LBEval defaultFlags`. -/
theorem lbEvalM_sound {lenv : GlobalDeclarations} (hcl : BodiesClosed lenv) {n : Nat}
    {t v : LBTerm} (ht : closedn 0 t = true) (h : lbEvalM n lenv t = some v) :
    LBEval defaultFlags lenv t v := by
  simp only [lbEvalM, Option.map_eq_some_iff] at h
  obtain ⟨w, hw, rfl⟩ := h
  exact mev_sound hcl ht hw

theorem bodiesClosed_of_B {lenv : GlobalDeclarations} (h : bodiesClosedB lenv = true) :
    BodiesClosed lenv := by
  intro kn cb b hl hb
  unfold lookupConst at hl
  split at hl
  · rename_i k cb' hf
    cases hl
    have hm := List.mem_of_find?_eq_some hf
    have := List.all_eq_true.mp h _ hm
    simpa [hb] using this
  · cases hl

/-- Soundness of the checked environment machine for `LBEval defaultFlags`. -/
theorem lbEvalEnv_sound {n : Nat} {lenv : GlobalDeclarations} {t v : LBTerm}
    (h : lbEvalEnv n lenv t = some v) : LBEval defaultFlags lenv t v := by
  unfold lbEvalEnv at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    exact lbEvalM_sound (bodiesClosed_of_B hc.2) hc.1 h
  · cases h

end NaturalModel.LBEvalFuel
