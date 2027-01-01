import Middle.LcnfCert.SymEval
import Middle.LcnfCert.Step

/-!
# Soundness of the evaluation with variables

`symE_sound`: when the variables of `D` stand for closed values and the known calls `H` are true for these values (`SymOK`), a run
`symE lenv D H n t = some v` is an evaluation of `t` to `v` after the substitution.
-/

open Lean EraseProof
open LcnfProof LcnfProof.KlSim
open NaturalModel.LBEvalFuel (decompApps caseStep projStep mkApps_append_single decompApps_spec)

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace LcnfGen

local notation "[]" => List.nil

/-- The substitution `θ` gives closed values to the variables of `D`, and the calls `H` have their results. -/
structure SymOK (lenv : GlobalDeclarations) (D : List FVarId) (H : List Known) (θ : List (FVarId × LBTerm)) : Prop where
  env : LenvClosed lenv
  closed : ClosedS θ
  dom : ∀ x ∈ D, ∃ v, tfind θ x = some v ∧ LBEval defaultFlags lenv v v
  known : ∀ k ∈ H, LBEval defaultFlags lenv (mkApps (fsub θ k.f) (k.as.map (fsub θ))) (fsub θ k.r)

section
variable {lenv : GlobalDeclarations} {D : List FVarId} {H : List Known} {θ : List (FVarId × LBTerm)}

/-- The arguments evaluate one by one. -/
abbrev EvArgs (lenv : GlobalDeclarations) (θ : List (FVarId × LBTerm)) (as vs : List LBTerm) : Prop :=
  List.Forall₂ (fun a v => LBEval defaultFlags lenv a (fsub θ v)) as vs

theorem mkApps_args {r : LBTerm} : ∀ {as vs : List LBTerm} {f g : LBTerm}, EvArgs lenv θ as vs →
    (∀ r, LBEval defaultFlags lenv g r → LBEval defaultFlags lenv f r) →
    LBEval defaultFlags lenv (mkApps g (vs.map (fsub θ))) r → LBEval defaultFlags lenv (mkApps f as) r
  | [], [], _, _, _, hf, h => hf _ h
  | a :: as, v :: vs, f, g, .cons ha hs, hf, h => by
    refine mkApps_args (as := as) (vs := vs) (f := .app f a) (g := .app g (fsub θ v)) hs
      (fun r hr => app_congr hf (fun w hw => ?_) hr) h
    rw [Test.LBEval.deterministic hw (LBEval.idem ha)]; exact ha

theorem evArgs_split : ∀ {ks rest as : List LBTerm}, EvArgs lenv θ as (ks ++ rest) →
    ∃ as1 as2, as = as1 ++ as2 ∧ EvArgs lenv θ as1 ks ∧ EvArgs lenv θ as2 rest
  | [], _, as, h => ⟨[], as, rfl, .nil, h⟩
  | _ :: _, _, a :: _, .cons h1 h2 => by
    obtain ⟨as1, as2, rfl, h3, h4⟩ := evArgs_split h2
    exact ⟨a :: as1, as2, rfl, .cons h1 h3, h4⟩

theorem stripArgs_ok : ∀ {ks as rest : List LBTerm}, stripArgs ks as = some rest → as = ks ++ rest
  | [], _, _, h => by cases h; rfl
  | _ :: _, [], _, h => by cases h
  | k :: ks, a :: as, rest, h => by
    simp only [stripArgs] at h
    split at h
    · rename_i e; rw [teq_sound e, stripArgs_ok h]; rfl
    · cases h

theorem findKnown_ok {f : LBTerm} {as rest : List LBTerm} {r : LBTerm} : ∀ {H : List Known}, findKnown f as H = some (r, rest) →
    ∃ k ∈ H, k.f = f ∧ k.r = r ∧ as = k.as ++ rest
  | [], h => by cases h
  | k :: H, h => by
    simp only [findKnown] at h
    split at h
    · rename_i e
      split at h
      · rename_i e2; cases h; exact ⟨k, .head _, teq_sound e, rfl, stripArgs_ok e2⟩
      · obtain ⟨k', h1, h2⟩ := findKnown_ok h; exact ⟨k', .tail _ h1, h2⟩
    · obtain ⟨k', h1, h2⟩ := findKnown_ok h; exact ⟨k', .tail _ h1, h2⟩

theorem mkApps_append (f : LBTerm) : ∀ (as bs : List LBTerm), mkApps f (as ++ bs) = mkApps (mkApps f as) bs
  | [], _ => rfl
  | a :: as, bs => mkApps_append (.app f a) as bs

theorem fsub_csubst (hθ : ClosedS θ) (a b : LBTerm) (k : Nat) : fsub θ (csubst a k b) = csubst (fsub θ a) k (fsub θ b) := by
  rw [fsub_eq, fmap_csubst (closedS_fsubF hθ)]

/-- The induction hypotheses on the two functions. -/
def EvOK (lenv : GlobalDeclarations) (θ : List (FVarId × LBTerm)) (ev : LBTerm → Option LBTerm) : Prop :=
  ∀ t v, ev t = some v → LBEval defaultFlags lenv (fsub θ t) (fsub θ v)
def ApOK (lenv : GlobalDeclarations) (θ : List (FVarId × LBTerm)) (ap : LBTerm → List LBTerm → Option LBTerm) : Prop :=
  ∀ f vs r, ap f vs = some r → ∀ f0 as, LBEval defaultFlags lenv f0 (fsub θ f) → EvArgs lenv θ as vs →
    LBEval defaultFlags lenv (mkApps f0 as) (fsub θ r)

variable (hS : SymOK lenv D H θ) {ev : LBTerm → Option LBTerm} (hev : EvOK lenv θ ev)
include hS hev

theorem symApp_ok {f a v f0 a0 : LBTerm} (h : symApp ev lenv f a = some v) (hf : LBEval defaultFlags lenv f0 (fsub θ f))
    (ha : LBEval defaultFlags lenv a0 (fsub θ a)) : LBEval defaultFlags lenv (.app f0 a0) (fsub θ v) := by
  unfold symApp at h
  split at h
  · cases h; exact .box hf ha
  · have := hev _ _ h
    rw [fsub_csubst hS.closed] at this
    exact .beta hf ha this
  · have hsp := decompApps_spec f
    split at h
    · rename_i mfix idx argsv heq
      rw [heq] at hsp
      simp only at hsp
      have hsp' : fsub θ f = mkApps (.fix (fmapD (fsubF θ) mfix) idx) (argsv.map (fsub θ)) := by
        rw [← hsp, fsub_mkApps]; rfl
      have hc := cunfold_fmapD (closedS_fsubF hS.closed) mfix idx
      split at h
      · rename_i narg fn hcu
        rw [hcu] at hc
        split at h
        · rename_i hn
          subst hn
          have := hev _ _ h
          rw [fsub_app, fsub_mkApps] at this
          exact .fix rfl (hsp' ▸ hf) ha (by rw [hc]; simp [fsub_eq]) this
        · split at h
          · rename_i hlt
            cases h
            rw [fsub_app, hsp']
            exact .fixValue rfl (hsp' ▸ hf) ha hc (by simpa using hlt)
          · cases h
      · cases h
    · rename_i ind c args heq
      rw [heq] at hsp
      simp only at hsp
      have hsp' : fsub θ f = mkApps (.construct ind c []) (args.map (fsub θ)) := by
        rw [← hsp, fsub_mkApps]; rfl
      split at h
      · rename_i mdecl idecl cdecl hl
        split at h
        · rename_i hlt
          cases h
          rw [fsub_app, hsp']
          exact .construct rfl hl (hsp' ▸ hf) (by simpa using hlt) ha
        · cases h
      · cases h
    · cases h

theorem symCase_ok {ind : InductiveId} {pars : Nat} {brs : List (List BinderName × LBTerm)} {d dv v : LBTerm}
    (hd : LBEval defaultFlags lenv (fsub θ d) (fsub θ dv)) (h : caseStep ev lenv ind pars brs dv = some v) :
    LBEval defaultFlags lenv (fsub θ (.case (ind, pars) d brs)) (fsub θ v) := by
  rw [fsub_case]
  unfold caseStep at h
  split at h
  · split at h
    · rename_i pars' n f hi
      split at h
      · rename_i hp
        subst hp
        have := hev _ _ h
        rw [fsub_eq, fmap_substl (closedS_fsubF hS.closed), List.map_replicate] at this
        exact .iotaSing rfl hd hi rfl this
      · cases h
    · cases h
  · have hsp := decompApps_spec dv
    split at h
    · rename_i ind' c args heq
      rw [heq] at hsp
      simp only at hsp
      split at h
      · rename_i hi
        subst hi
        split at h
        · rename_i pars' cdecl br hc hb
          split at h
          · rename_i hcond
            obtain ⟨hp, hl, hl'⟩ := hcond
            subst hp
            have := hev _ _ h
            rw [fsub_iotaRed hS.closed] at this
            rw [← hsp, fsub_mkApps] at hd
            exact .iota (br := (br.1, fsub θ br.2)) rfl hd hc (fmapB_get hb) (by simpa using hl) (by simpa using hl') this
          · cases h
        · cases h
      · cases h
    · cases h

theorem symProj_ok {p : ProjectionInfo} {d dv v : LBTerm}
    (hd : LBEval defaultFlags lenv (fsub θ d) (fsub θ dv)) (h : projStep ev lenv p dv = some v) :
    LBEval defaultFlags lenv (fsub θ (.proj p d)) (fsub θ v) := by
  rw [fsub_proj]
  unfold projStep at h
  split at h
  · split at h
    · rename_i pars' hi
      split at h
      · rename_i hp
        subst hp
        cases h
        exact .projProp rfl hd hi
      · cases h
    · cases h
  · have hsp := decompApps_spec dv
    split at h
    · rename_i ind' c args heq
      rw [heq] at hsp
      simp only at hsp
      split at h
      · rename_i hic
        obtain ⟨hi, hc⟩ := hic
        subst hi hc
        split at h
        · rename_i pars' cdecl hcd
          split at h
          · rename_i hcond
            obtain ⟨hp, hl⟩ := hcond
            subst hp
            split at h
            · rename_i a ha
              rw [← hsp, fsub_mkApps] at hd
              exact .proj rfl hd hcd (by simpa using hl) (by rw [List.getElem?_map, ha]; rfl) (hev _ _ h)
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h

theorem symMap_ok : ∀ {as vs : List LBTerm}, as.mapM ev = some vs → EvArgs lenv θ (as.map (fsub θ)) vs
  | [], _, h => by simp at h; subst h; exact .nil
  | a :: as, vs, h => by
    rw [List.mapM_cons] at h
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨v, h1, vs', h2, rfl⟩ := h
    exact .cons (hev _ _ h1) (symMap_ok h2)

theorem symStep_ok {ap : LBTerm → List LBTerm → Option LBTerm} (hap : ApOK lenv θ ap) : EvOK lenv θ (symStep lenv D ev ap) := by
  intro t v h
  cases t with
  | box => cases h; exact .atom rfl
  | lambda na b => cases h; exact .atom rfl
  | fix d i => cases h; exact .atom rfl
  | prim p => cases h
  | bvar _ => cases h
  | fvar x =>
    simp only [symStep] at h
    split at h
    · rename_i hx
      cases h
      obtain ⟨u, h1, h2⟩ := hS.dom x (by simpa using hx)
      rw [fsub_fvar_of h1]; exact h2
    · cases h
  | construct ind c args =>
    simp only [symStep] at h
    split at h
    · split at h
      · rename_i hs
        cases h
        exact .atom (by simp [fsub, fmap, fmapL, lbAtom, defaultFlags, hs])
      · cases h
    · cases h
  | const kn =>
    simp only [symStep, Option.bind_eq_some_iff] at h
    obtain ⟨cb, h1, b, h2, h3⟩ := h
    have := hev _ _ h3
    rw [fsub_noFV (hS.env _ _ _ h1 h2).2] at this
    exact .delta h1 h2 this
  | letIn na b0 b1 =>
    simp only [symStep, Option.bind_eq_some_iff] at h
    obtain ⟨v0, h1, h2⟩ := h
    have := hev _ _ h2
    rw [fsub_csubst hS.closed] at this
    rw [fsub_letIn]
    exact .zeta (hev _ _ h1) this
  | app f a =>
    have hsp := decompApps_spec (.app f a)
    unfold symStep at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨v0, h1, vs, h2, h3⟩ := h
    rw [← hsp, fsub_mkApps]
    exact hap _ _ _ h3 _ _ (hev _ _ h1) (symMap_ok hS hev h2)
  | case ip d brs =>
    obtain ⟨ind, pars⟩ := ip
    simp only [symStep, Option.bind_eq_some_iff] at h
    obtain ⟨dv, h1, h2⟩ := h
    exact symCase_ok hS hev (hev _ _ h1) h2
  | proj p d =>
    simp only [symStep, Option.bind_eq_some_iff] at h
    obtain ⟨dv, h1, h2⟩ := h
    exact symProj_ok hS hev (hev _ _ h1) h2

theorem symArgs_ok {ap : LBTerm → List LBTerm → Option LBTerm} (hap : ApOK lenv θ ap) : ApOK lenv θ (symArgs lenv H ev ap) := by
  intro f vs r h f0 as hf has
  cases has with
  | nil => cases h; exact hf
  | @cons a v as vs ha has =>
    simp only [symArgs] at h
    split at h
    · rename_i r' rest e
      obtain ⟨k, hk, rfl, rfl, e2⟩ := findKnown_ok e
      have hl : EvArgs lenv θ (a :: as) (k.as ++ rest) := e2 ▸ .cons ha has
      obtain ⟨as1, as2, e3, h1, h2⟩ := evArgs_split hl
      rw [e3, mkApps_append]
      refine hap _ _ _ h _ _ (mkApps_args h1 (fun r hr => ?_) (hS.known k hk)) h2
      rw [Test.LBEval.deterministic hr (LBEval.idem hf)]; exact hf
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨v', h1, h2⟩ := h
      exact hap _ _ _ h2 (.app f0 a) as (symApp_ok hS hev h1 hf ha) has

omit hev in
theorem symN_ok : ∀ n, EvOK lenv θ (symN lenv D H n).1 ∧ ApOK lenv θ (symN lenv D H n).2
  | 0 => ⟨fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
  | n + 1 => ⟨symStep_ok hS (symN_ok n).1 (symN_ok n).2, symArgs_ok hS (symN_ok n).1 (symN_ok n).2⟩

omit hev in
/-- **A run with variables is an evaluation**, for all values of the variables for which the known calls are true. -/
theorem symE_sound {n : Nat} {t v : LBTerm} (h : symE lenv D H n t = some v) : LBEval defaultFlags lenv (fsub θ t) (fsub θ v) :=
  (symN_ok hS n).1 t v h

omit hev in
theorem symIs_sound {t v : LBTerm} (h : symIs lenv D H t v = true) : LBEval defaultFlags lenv (fsub θ t) (fsub θ v) := by
  unfold symIs at h
  split at h
  · rename_i e; rw [← teq_sound h]; exact symE_sound hS e
  · cases h

end

end LcnfGen
