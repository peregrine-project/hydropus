import NaturalModel.AsmCtor
import EraseProof.TargetFacts

open Metalean.OldSet

/-!
# The λ□ half of `ACtor` for the encoding of constructors by `construct`

The #erase pipeline erases a constructor application to `mkApps (construct ind c []) args`
(`foErase`), in the mode `with_constructor_as_block = false`, with the parameters erased to `□`.
For this encoding, `ACtor.subst` and `ACtor.eval` hold whenever the constructor is declared in
the λ□ environment with an arity that admits its parameters and fields (`substl_ctorEnc`,
`ev_ctorEnc`; `ACtor.ofEnc`). The key lemma `ev_construct_apps`: an under-applied
constructor application evaluates exactly to the constructor applied to the values of its
arguments.
-/

namespace NaturalModel.Asm

open EraseProof NaturalModel.SetModel.Real

variable (ρ : RParams)

theorem mkApps_snoc (h : LBTerm) (l : List LBTerm) (a : LBTerm) :
    mkApps h (l ++ [a]) = .app (mkApps h l) a := by
  induction l generalizing h with
  | nil => rfl
  | cons b l ih => exact ih (.app h b)

theorem substl_mkApps : ∀ (σ : List LBTerm) (h : LBTerm) (l : List LBTerm),
    substl σ (mkApps h l) = mkApps (substl σ h) (l.map (substl σ)) := by
  intro σ h l
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih => rw [mkApps_snoc, substl_app, ih, List.map_append, List.map_singleton, mkApps_snoc]

theorem mkApps_construct_ne_box {ind : InductiveId} {c : Nat} (l : List LBTerm) :
    mkApps (.construct ind c List.nil) l ≠ .box := by
  intro e
  obtain ⟨_, e⟩ := mkApps_eq_of_notApp (t := .box) (fun _ _ h => LBTerm.noConfusion h) _ _ e
  cases e

theorem mkApps_construct_ne_lambda {ind : InductiveId} {c : Nat} (l : List LBTerm)
    (na : BinderName) (b : LBTerm) : mkApps (.construct ind c List.nil) l ≠ .lambda na b := by
  intro e
  obtain ⟨_, e⟩ := mkApps_eq_of_notApp (t := .lambda na b) (fun _ _ h => LBTerm.noConfusion h) _ _ e
  cases e

theorem mkApps_construct_ne_fixApps {ind : InductiveId} {c : Nat} (l : List LBTerm)
    (mfix : List (@FixDef LBTerm)) (idx : Nat) (l' : List LBTerm) :
    mkApps (.construct ind c List.nil) l ≠ mkApps (.fix mfix idx) l' := by
  intro e
  have := congrArg headOf e
  rw [headOf_mkApps, headOf_mkApps] at this
  cases this

theorem isConstructApp_mkApps {ind : InductiveId} {c : Nat} (l : List LBTerm) :
    isConstructApp (mkApps (.construct ind c List.nil) l) = true := by
  unfold isConstructApp
  rw [headOf_mkApps]
  rfl

/-- **Evaluation of an under-applied constructor application.** -/
theorem ev_construct_apps {ind : InductiveId} {c : Nat} {mdecl idecl cdecl}
    (hb : ρ.fl.with_constructor_as_block = false)
    (hl : lookupCtor ρ.lenv ind c = some (mdecl, idecl, cdecl)) :
    ∀ (l : List LBTerm), l.length ≤ mdecl.npars + cdecl.nargs → ∀ r,
      (Ev ρ (mkApps (.construct ind c List.nil) l) r ↔
        ∃ vs, List.Forall₂ (Ev ρ) l vs ∧ r = mkApps (.construct ind c List.nil) vs) := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _ r
    have hK : Ev ρ (.construct ind c List.nil) (.construct ind c List.nil) :=
      Ev.atom (by simp [lbAtom, hb, hl])
    constructor
    · intro h
      exact ⟨List.nil, .nil, Ev.det h hK⟩
    · rintro ⟨vs, hvs, rfl⟩
      cases hvs
      exact hK
  | append_singleton l a ih =>
    intro hlen r
    have hlen' : l.length ≤ mdecl.npars + cdecl.nargs := by simp at hlen; omega
    rw [mkApps_snoc]
    constructor
    · intro h
      cases h.inv with
      | box hf _ =>
        obtain ⟨vs, _, e⟩ := (ih hlen' _).mp hf
        exact absurd e.symm (mkApps_construct_ne_box vs)
      | beta hf _ _ =>
        obtain ⟨vs, _, e⟩ := (ih hlen' _).mp hf
        exact absurd e.symm (mkApps_construct_ne_lambda vs _ _)
      | fix _ hf _ _ _ =>
        obtain ⟨vs, _, e⟩ := (ih hlen' _).mp hf
        exact absurd e.symm (mkApps_construct_ne_fixApps vs _ _ _)
      | fixValue _ hf _ _ _ =>
        obtain ⟨vs, _, e⟩ := (ih hlen' _).mp hf
        exact absurd e.symm (mkApps_construct_ne_fixApps vs _ _ _)
      | fix' _ hf _ _ _ =>
        obtain ⟨vs, _, e⟩ := (ih hlen' _).mp hf
        exact absurd e.symm (mkApps_construct_ne_fixApps vs _ _ List.nil)
      | construct _ _ hf _ ha =>
        obtain ⟨vs, hvs, e⟩ := (ih hlen' _).mp hf
        rw [e]
        exact ⟨vs ++ [_], List.rel_append hvs (List.Forall₂.cons ha .nil), (mkApps_snoc _ _ _).symm⟩
      | appCong hf hc _ =>
        obtain ⟨vs, _, e⟩ := (ih hlen' _).mp hf
        subst e
        simp [isConstructApp_mkApps] at hc
      | atom ha => simp [lbAtom] at ha
      | axApp hf hx _ _ =>
        obtain ⟨vs, _, e⟩ := (ih hlen' _).mp hf
        exact absurd e ((Ev.ax_ne hx).2.2.2 _ _ _)
    · rintro ⟨ws, hws, rfl⟩
      obtain ⟨vs, as', rfl, hvs, has⟩ := forall₂_append_split hws
      cases has with
      | cons ha hnil =>
        cases hnil
        rw [mkApps_snoc]
        have hl2 : vs.length < mdecl.npars + cdecl.nargs := by
          rw [← hvs.length_eq]; simp at hlen; omega
        exact Ev.construct hb hl ((ih hlen' _).mpr ⟨vs, hvs, rfl⟩) hl2 ha

/-! ## The encoding of constructors -/

variable {ρ}

theorem ev_box_inv {w : LBTerm} (h : Ev ρ .box w) : w = .box :=
  Ev.det h (Ev.atom (by simp [lbAtom]))

theorem forall₂_ev_replicate_box {k : Nat} {ws : List LBTerm}
    (h : List.Forall₂ (Ev ρ) (List.replicate k .box) ws) : ws = List.replicate k .box := by
  induction k generalizing ws with
  | zero => cases h; rfl
  | succ k ih =>
    cases h with
    | cons hb hr => rw [ev_box_inv hb, ih hr]; rfl

theorem forall₂_ev_replicate_box' (k : Nat) :
    List.Forall₂ (Ev ρ) (List.replicate k .box) (List.replicate k .box) := by
  induction k with
  | zero => exact .nil
  | succ k ih => exact .cons (Ev.atom (by simp [lbAtom])) ih

/-- Results of evaluation evaluate to themselves only. -/
theorem forall₂_ev_results {args vs ws : List LBTerm} (h : List.Forall₂ (Ev ρ) args vs)
    (h' : List.Forall₂ (Ev ρ) vs ws) : ws = vs := by
  induction h generalizing ws with
  | nil => cases h'; rfl
  | cons hv _ ih =>
    cases h' with
    | cons hw hr => rw [ih hr, Ev.det hw hv.idem]

theorem forall₂_ev_self {args vs : List LBTerm} (h : List.Forall₂ (Ev ρ) args vs) :
    List.Forall₂ (Ev ρ) vs vs := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih => exact .cons hv.idem ih

/-- **Strictness of the `construct` encoding**: an application of a declared constructor to `k`
boxes (the parameters) and `args`, within its arity, evaluates by evaluating `args`. -/
theorem ev_ctorEnc {ind : InductiveId} {c : Nat} {mdecl idecl cdecl}
    (hb : ρ.fl.with_constructor_as_block = false)
    (hl : lookupCtor ρ.lenv ind c = some (mdecl, idecl, cdecl)) (k : Nat) (args : List LBTerm)
    (hlen : k + args.length ≤ mdecl.npars + cdecl.nargs) (r : LBTerm) :
    Ev ρ (mkApps (.construct ind c List.nil) (List.replicate k .box ++ args)) r ↔
      ∃ vs, List.Forall₂ (Ev ρ) args vs ∧
        Ev ρ (mkApps (.construct ind c List.nil) (List.replicate k .box ++ vs)) r := by
  have hl1 : (List.replicate k LBTerm.box ++ args).length ≤ mdecl.npars + cdecl.nargs := by
    simpa using hlen
  rw [ev_construct_apps ρ hb hl _ hl1]
  constructor
  · rintro ⟨ws, hws, rfl⟩
    obtain ⟨ws₁, ws₂, rfl, h1, h2⟩ := forall₂_append_split hws
    rw [forall₂_ev_replicate_box h1]
    refine ⟨ws₂, h2, ?_⟩
    have hl2 : (List.replicate k LBTerm.box ++ ws₂).length ≤ mdecl.npars + cdecl.nargs := by
      simpa [← h2.length_eq] using hlen
    exact (ev_construct_apps ρ hb hl _ hl2 _).mpr
      ⟨_, List.rel_append (forall₂_ev_replicate_box' k) (forall₂_ev_self h2), rfl⟩
  · rintro ⟨vs, hvs, hr⟩
    have hl2 : (List.replicate k LBTerm.box ++ vs).length ≤ mdecl.npars + cdecl.nargs := by
      simpa [← hvs.length_eq] using hlen
    obtain ⟨ws, hws, rfl⟩ := (ev_construct_apps ρ hb hl _ hl2 _).mp hr
    obtain ⟨ws₁, ws₂, rfl, h1, h2⟩ := forall₂_append_split hws
    rw [forall₂_ev_replicate_box h1, forall₂_ev_results hvs h2]
    exact ⟨_, List.rel_append (forall₂_ev_replicate_box' k) hvs, rfl⟩

/-- `substl` through the `construct` encoding. -/
theorem substl_ctorEnc (σ : List LBTerm) {ind : InductiveId} {c : Nat} (k : Nat)
    (args : List LBTerm) :
    substl σ (mkApps (.construct ind c List.nil) (List.replicate k .box ++ args)) =
      mkApps (.construct ind c List.nil) (List.replicate k .box ++ args.map (substl σ)) := by
  rw [substl_mkApps, substl_closed _ _ (by rfl), List.map_append, List.map_replicate, substl_box]

section Enc

open Metalean NaturalModel.ZSem

universe u

variable {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}} {Ep : ErParams ζ} {E : Env ζ}

/-- **`ACtor` for the `construct` encoding**: if the erased constructor is the λ□ constructor
applied to `P η s` boxes and the fields, and each constructor is declared in the λ□ environment
with an arity that admits its parameters and fields, then `ACtor` holds as soon as its `value`
law (the value relation of the inductive type) does. -/
theorem ACtor.ofEnc (hb : ρ.fl.with_constructor_as_block = false)
    (I : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Nat → InductiveId)
    (P : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Nat → Nat)
    (hEp : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s c : Nat) (args : List LBTerm),
      Ep.ctor η s c args = mkApps (.construct (I η s) c List.nil) (List.replicate (P η s) .box ++ args))
    (hdecl : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
      ∃ m i cd, lookupCtor ρ.lenv (I η s.val) c.val = some (m, i, cd) ∧
        P η s.val + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields) ≤ m.npars + cd.nargs)
    (hvalue : ∀ {n : Nat} (γ : Fin n → ZFSet.{u}) {ι : IndSig} {η : Head ζ (.inductive ι)}
      {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level 0}
      {ps : Fin ι.nparams → Expr ζ 0 n} {fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
      {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n}
      (ws : Fin (ι.ctors s c).nfields → LBTerm) (ws' : Fin (ι.ctors s c).nrecFields → LBTerm),
      (∀ p, ZDefeq (asmZ ρ) ε ![] γ (ps p) (ps p) ((E.get η).block.paramType ls ps p)) →
      (∀ f, ZDefeq (asmZ ρ) ε ![] γ (fds f) (fds f) ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))) →
      (∀ f, ZDefeq (asmZ ρ) ε ![] γ (recFds f) (recFds f) ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))) →
      (∀ f, Final ρ (ws f) ∧ closedn 0 (ws f) = true ∧
        RelZ (aden ρ ε γ ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))) (aden ρ ε γ (fds f)) (ws f)) →
      (∀ f, Final ρ (ws' f) ∧ closedn 0 (ws' f) = true ∧
        RelZ (aden ρ ε γ ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))) (aden ρ ε γ (recFds f)) (ws' f)) →
      CompF ρ (aden ρ ε γ (.ind η s ls ps (((E.get η).block.ctors s c).targetIndex ls ps fds)))
        (aden ρ ε γ (.ctor η s c ls ps fds recFds)) (Ep.ctor η s.val c.val (List.ofFn ws ++ List.ofFn ws'))) :
    ACtor ρ ε Ep E where
  subst η s c args σ := by rw [hEp, hEp, substl_ctorEnc]
  eval η s c args r hlen := by
    obtain ⟨m, i, cd, hl, hle⟩ := hdecl η s c
    simp only [hEp]
    exact ev_ctorEnc hb hl _ args (by rw [hlen]; exact hle) r
  value := hvalue

end Enc

end NaturalModel.Asm
