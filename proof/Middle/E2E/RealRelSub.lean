import Middle.E2E.RealRelRules
import EraseProof.Source.Restrict

/-!
# A run of the source in some declarations is a run in more

Let `D` be closed under dependencies, and let `P` have the declarations of `D` under their names (`SubEnv D P`).

* **`SrcEval.extend`**: what evaluates in `D` evaluates in `P`, to the same value. `SrcEval.restrict` is the converse. Two rules have a negative premise about
  the head of a term; a term that evaluates has its head in `D` (`head_found`), and there the declarations agree.
* `NatDecls.sub`, `ListDecls.sub`: the facts on `Nat` and `List` for `D` hold for `P`.
* `Rep.Le`, `Ev.sub`: a proof that the source of a function computes it, for `D`, is one for `P`. So a library function needs one proof for all programs.
-/

set_option autoImplicit false

namespace KleeneReal
open Lean Erasure EraseProof EraseProof.Nest LcnfProof.Keq EraseProof.Extend EraseProof.Restrict

universe u v

variable {D P : List ConstantInfo}

/-- The constant `c` is declared. -/
abbrev Decl (D : List ConstantInfo) (c : Name) : Prop := (findDecl D c).isSome = true

theorem has_of {c : Name} {ci : ConstantInfo} (h : findDecl D c = some ci) : Decl D c := by rw [Decl, h]; rfl

theorem has_cases {c : Name} {iv : InductiveVal} (h : (srcEnv D).casesOn? c = some iv) : Decl D c := by
  unfold EvalEnv.casesOn? at h
  split at h
  · rename_i ci hci
    obtain ⟨T, d, I, R, -, -, hd, -⟩ := casesInfo?_reads hci
    exact has_of hd
  · cases h

theorem has_unfold {c : Name} {p : ConstantInfo × Lean.Expr} (h : (srcEnv D).unfold? c = some p) : Decl D c := by
  unfold EvalEnv.unfold? at h
  split at h
  · rename_i hd; exact has_of hd
  · cases h

theorem has_atom {c : Name} (h : (srcEnv D).isAtom c = true) : Decl D c := by
  unfold EvalEnv.isAtom at h
  split at h
  · rename_i hd; exact has_of hd
  · cases h

theorem has_eta {c : Name} {us : List Level} {as : List Lean.Expr} {e : Lean.Expr} (h : (srcEnv D).etaSpine? c us as = some e) : Decl D c := by
  unfold EvalEnv.etaSpine? at h
  split at h
  · rename_i hd _; exact has_of hd
  · cases h

theorem has_atomSpine {e : Lean.Expr} (h : AtomSpine (srcEnv D) e) : ∀ {c us}, e.getAppFn = .const c us → Decl D c := by
  induction h with
  | const ha => intro c us h; cases h; exact has_atom ha
  | app _ ih => exact ih

/-- **A term that evaluates has its head among the declarations.** -/
theorem head_found {C : Lean.Expr → Lean.Expr → Prop} {e v : Lean.Expr} (h : SrcEval (srcEnv D) C e v) : ∀ {c us}, e.getAppFn = .const c us → Decl D c := by
  induction h with
  | beta _ _ _ _ ih => exact ih
  | appCong _ _ _ _ ih => exact ih
  | delta hu => intro c us h; cases h; exact has_unfold hu
  | constAtom ha => intro c us h; cases h; exact has_atom ha
  | zeta | lit | mdata | proj | projProp => intro c us h; cases h
  | atom ha => intro c us h; rename_i e; cases e <;> first | exact ha.elim | cases h
  | deltaRec hd | ctor hd | quotMk hd | quotLift hd | recIota hd | recIotaMut hd | recIotaNested hd =>
    intro c us h; rw [getAppFn_mkAppN_const'] at h; cases h; exact has_of hd
  | eta hd => intro c us h; rw [getAppFn_mkAppN_const'] at h; cases h; exact has_eta hd
  | casesIota hd | casesLitZero hd | casesLitSucc hd | casesProof hd => intro c us h; rw [getAppFn_mkAppN_const'] at h; cases h; exact has_cases hd

theorem value_found {v : Lean.Expr} (h : SrcValue (srcEnv D) v) {c : Name} {us : List Level} (hv : v.getAppFn = .const c us) : Decl D c := by
  cases h with
  | lam | sort | forallE | lit => cases hv
  | spine h => exact has_atomSpine h hv
  | propProj h =>
    exfalso
    induction h with
    | proj | projProj => cases hv
    | app _ ih => exact ih hv
  | ctor hd | quotMk hd => rw [getAppFn_mkAppN_const'] at hv; cases hv; exact has_of hd

section
variable (hs : SubEnv D P) (hc : DepClosed D)
include hs hc

theorem atomSpine_sub {e : Lean.Expr} (h : AtomSpine (srcEnv D) e) : AtomSpine (srcEnv P) e := by
  induction h with
  | const ha => exact .const ((isAtom_agree hs hc (has_atom ha)).symm.trans ha)
  | app _ ih => exact .app ih

theorem casesOn_sub {c : Name} {iv : InductiveVal} (h : (srcEnv D).casesOn? c = some iv) : (srcEnv P).casesOn? c = some iv :=
  (casesOn?_agree hs hc (has_cases h) _ _).symm.trans h

omit hc in
theorem ctorValue_sub {T : Name} {m : Lean.Expr} {i : ℕ} {fs : List Lean.Expr} (h : CtorValue (srcEnv D) T m i fs) : CtorValue (srcEnv P) T m i fs := by
  obtain ⟨C, us, cv, ps, h0, h⟩ := h
  exact ⟨C, us, cv, ps, findDecl_sub hs h0, h⟩

omit hc in
theorem indOf_sub {T : Name} {iv : InductiveVal} (h : (srcEnv D).indOf? T = some iv) : (srcEnv P).indOf? T = some iv := by
  unfold EvalEnv.indOf?
  rw [show findDecl (srcEnv P).decls T = _ from findDecl_sub hs (findDecl_of_indOf? h)]

omit hc in
theorem recBlock_sub {rv : RecursorVal} {r} (h : (srcEnv D).recBlock? rv = some r) : (srcEnv P).recBlock? rv = some r := by
  unfold EvalEnv.recBlock? at h ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨ivs, h1, cvs, h2, rfl⟩ := h
  refine ⟨ivs, mapM_restrict (fun t _ y hy => indOf_sub hs hy) h1, cvs, mapM_restrict (fun x _ y hy => ?_) h2, rfl⟩
  unfold EvalEnv.ctorOf? at hy ⊢
  split at hy
  · rename_i hd; rw [show findDecl (srcEnv P).decls x = _ from findDecl_sub hs hd]; exact hy
  · cases hy

omit hc in
theorem propInd_sub {S : Name} (h : (srcEnv D).propInd S = true) : (srcEnv P).propInd S = true := by
  refine (propInd_agree hs ?_).symm.trans h
  unfold EvalEnv.propInd at h
  split at h
  · rename_i hd; exact has_of hd
  · cases h

theorem propProj_sub {e : Lean.Expr} (h : PropProj (srcEnv D) e) : PropProj (srcEnv P) e := by
  induction h with
  | proj h1 h2 => exact .proj (propInd_sub hs h1) (atomSpine_sub hs hc h2)
  | projProj h1 _ ih => exact .projProj (propInd_sub hs h1) ih
  | app _ ih => exact .app ih

theorem notShort_sub {e : Lean.Expr} (hf : ∀ {c us}, e.getAppFn = .const c us → Decl D c) (h : ¬ ShortSpine (srcEnv D) e) : ¬ ShortSpine (srcEnv P) e := by
  rintro ⟨c, us, ar, h1, h2, h3⟩
  exact h ⟨c, us, ar, h1, (specialArity_agree hs hc (hf h1)).trans h2, h3⟩

theorem notBlocks_sub {e : Lean.Expr} (hf : ∀ {c us}, e.getAppFn = .const c us → Decl D c) (h : ¬ BlocksCong (srcEnv D) e) : ¬ BlocksCong (srcEnv P) e := by
  have key : ((∃ c us cv, e.getAppFn = .const c us ∧ findDecl P c = some (.ctorInfo cv)) ∨ (∃ c us iv, e.getAppFn = .const c us ∧ (srcEnv P).casesOn? c = some iv) ∨
      (∃ c us qv, e.getAppFn = .const c us ∧ findDecl P c = some (.quotInfo qv) ∧ qv.kind = .ctor)) →
      (∃ c us cv, e.getAppFn = .const c us ∧ findDecl D c = some (.ctorInfo cv)) ∨ (∃ c us iv, e.getAppFn = .const c us ∧ (srcEnv D).casesOn? c = some iv) ∨
      (∃ c us qv, e.getAppFn = .const c us ∧ findDecl D c = some (.quotInfo qv) ∧ qv.kind = .ctor) := by
    rintro (⟨c, us, x, h1, h2⟩ | ⟨c, us, x, h1, h2⟩ | ⟨c, us, x, h1, h2, h3⟩)
    · exact .inl ⟨c, us, x, h1, (findDecl_agree hs (hf h1)).trans h2⟩
    · exact .inr (.inl ⟨c, us, x, h1, (casesOn?_agree hs hc (hf h1) _ _).trans h2⟩)
    · exact .inr (.inr ⟨c, us, x, h1, (findDecl_agree hs (hf h1)).trans h2, h3⟩)
  intro h'
  cases e with
  | lam | sort | forallE | lit => exact h trivial
  | bvar | fvar | mvar | const | app | letE | mdata | proj => exact h (key h')

/-- **What evaluates in `D` evaluates in `P`.** -/
theorem _root_.EraseProof.SrcEval.extend {C : Lean.Expr → Lean.Expr → Prop} {e v : Lean.Expr} (h : SrcEval (srcEnv D) C e v) : SrcEval (srcEnv P) C e v := by
  have fd : ∀ {c ci}, findDecl D c = some ci → findDecl P c = some ci := findDecl_sub hs
  induction h with
  | beta hn hf _ _ i1 i2 i3 => exact .beta (notShort_sub hs hc (head_found hf) hn) i1 i2 i3
  | zeta _ _ i1 i2 => exact .zeta i1 i2
  | delta hu _ ih => exact .delta ((unfold?_agree hs hc (has_unfold hu)).symm.trans hu) ih
  | deltaRec _ _ _ _ _ hp => cases hp
  | constAtom ha => exact .constAtom ((isAtom_agree hs hc (has_atom ha)).symm.trans ha)
  | eta he => exact .eta ((etaSpine?_agree hs hc (has_eta he)).symm.trans he)
  | ctor hd h1 h2 _ ih => exact .ctor (fd hd) h1 h2 ih
  | casesIota hd h1 h2 _ hv ha _ i1 i2 => exact .casesIota (casesOn_sub hs hc hd) h1 h2 i1 (ctorValue_sub hs hv) ha i2
  | casesLitZero hd h1 h2 h3 _ ha _ i1 i2 => exact .casesLitZero (casesOn_sub hs hc hd) h1 h2 h3 i1 ha i2
  | casesLitSucc hd h1 h2 h3 _ ha _ i1 i2 => exact .casesLitSucc (casesOn_sub hs hc hd) h1 h2 h3 i1 ha i2
  | casesProof hd h1 h2 _ hat hl hz hct hcn hnf hst hps hpi ha _ i1 i2 =>
    refine .casesProof (casesOn_sub hs hc hd) h1 h2 i1 (atomSpine_sub hs hc hat) hl hz hct (fd hcn) hnf ?_ hps hpi ha i2
    unfold EvalEnv.spineType? at hst ⊢
    split at hst
    · obtain ⟨ci, h3, h4⟩ := Option.bind_eq_some_iff.1 hst
      exact Option.bind_eq_some_iff.2 ⟨ci, fd h3, h4⟩
    · cases hst
  | quotMk hd hk _ ih => exact .quotMk (fd hd) hk ih
  | quotLift hd hk _ _ hd' hk' _ i1 i2 i3 => exact .quotLift (fd hd) hk i1 i2 (fd hd') hk' i3
  | recIota hd h1 h2 hb h3 h4 h5 h6 h7 h8 h9 _ h10 _ hv h11 h12 h13 h14 _ _ i1 i2 i3 i4 =>
    exact .recIota (fd hd) h1 h2 (recBlock_sub hs hb) h3 h4 h5 h6 h7 h8 h9 i1 h10 i2 (ctorValue_sub hs hv) h11 h12 h13 h14 i3 i4
  | recIotaMut hd h1 h2 hb h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 _ _ hv h15 h16 h17 h18 _ _ i1 i2 i3 i4 =>
    exact .recIotaMut (fd hd) h1 h2 (recBlock_sub hs hb) h3 h4 h5 h6 h7 h8 (fun T hT => (h9 T hT).imp fun _ h => ⟨fd h.1, h.2⟩) h10 h11 h12 h13 h14 i1 i2
      (ctorValue_sub hs hv) h15 h16 h17 h18 i3 i4
  | recIotaNested hd h1 h2 h3 h4 hb h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 _ _ h15 hv h16 h17 h18 h19 _ _ i1 i2 i3 i4 =>
    refine .recIotaNested (fd hd) h1 (indOf_sub hs h2) h3 h4 (mapM_restrict (fun j _ y hy => ?_) hb) h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 i1 i2 h15 ?_ h16 h17 h18 h19 i3 i4
    · split at hy
      · rename_i hd; rw [show findDecl (srcEnv P).decls _ = _ from fd hd]; exact hy
      · cases hy
    · obtain ⟨us, cv, qs, h, h'⟩ := hv
      exact ⟨us, cv, qs, fd h, h'⟩
  | proj _ hv hf ih => exact .proj ih (ctorValue_sub hs hv) hf
  | projProp hp _ hm ih => exact .projProp (propInd_sub hs hp) ih (hm.imp (atomSpine_sub hs hc) (propProj_sub hs hc))
  | lit => exact .lit
  | appCong hn hf hb _ i1 i2 => exact .appCong (notShort_sub hs hc (head_found hf) hn) i1 (notBlocks_sub hs hc (value_found hf.value) hb) i2
  | mdata _ ih => exact .mdata ih
  | atom h => exact .atom h

theorem Runs.sub {e v : Lean.Expr} (h : Runs D e v) : Runs P e v := fun C => (h C).extend hs hc
theorem Val.sub {w : Lean.Expr} (h : Val D w) : Val P w := ⟨h.lbv, h.run.sub hs hc⟩

/-! ## The facts on `Nat` and `List` -/

omit hc in
theorem ctorAr_sub {c : Name} {n : ℕ} (h : ctorAr D c = some n) : ctorAr P c = some n := by
  unfold ctorAr at h ⊢
  split at h
  · rename_i hd; rw [findDecl_sub hs hd]; exact h
  · cases h

omit hc in
theorem ctorView_sub {T : Name} {m : Lean.Expr} {r} (h : ctorView (srcEnv D) T m = some r) : ctorView (srcEnv P) T m = some r := by
  unfold ctorView at h ⊢
  split at h
  · split at h
    · rename_i hd; rw [show findDecl (srcEnv P).decls _ = _ from findDecl_sub hs hd]; exact h
    · cases h
  · cases h

theorem shortB_sub {e : Lean.Expr} {c : Name} {us : List Level} (he : e.getAppFn = .const c us) (hf : Decl D c) : shortB (srcEnv P) e = shortB (srcEnv D) e := by
  unfold shortB
  rw [he]
  dsimp only
  rw [show specialArity (srcEnv P) c = specialArity (srcEnv D) c from (specialArity_agree hs hc hf).symm]

theorem congHeadB_sub {e : Lean.Expr} {c : Name} {us : List Level} (he : e.getAppFn = .const c us) (hf : Decl D c) :
    congHeadB (srcEnv P) e = congHeadB (srcEnv D) e := by
  unfold congHeadB
  rw [he]
  dsimp only
  rw [show (srcEnv P).isAtom c = (srcEnv D).isAtom c from (isAtom_agree hs hc hf).symm, show (srcEnv P).casesOn? c = (srcEnv D).casesOn? c from
    (casesOn?_agree hs hc hf _ _).symm, show findDecl (srcEnv P).decls c = findDecl (srcEnv D).decls c from (findDecl_agree hs hf).symm]

theorem DefIs.sub {c : Name} {us : List Level} {n : ℕ} {b : Lean.Expr} (h : DefIs D c us n b) : DefIs P c us n b := by
  unfold DefIs at h ⊢
  cases hu : (srcEnv D).unfold? c with
  | none => rw [hu] at h; cases h
  | some p => rw [show (srcEnv P).unfold? c = some p from (unfold?_agree hs hc (has_unfold hu)).symm.trans hu, ← hu]; exact h

theorem arity_sub {c : Name} {us : List Level} {n : ℕ} {b : Lean.Expr} (h : DefIs D c us n b) (ha : specialArity (srcEnv D) c = none) :
    specialArity (srcEnv P) c = none := by
  refine (specialArity_agree hs hc ?_).symm.trans ha
  unfold DefIs at h
  cases hu : (srcEnv D).unfold? c with
  | none => rw [hu] at h; cases h
  | some p => exact has_unfold hu

theorem PairOK.sub (h : PairOK D) : PairOK P := by
  have hp := has_atom h.atom.1
  exact ⟨ctorAr_sub hs h.pair, fun _ _ _ _ _ => ctorView_sub hs (h.view _ _ _ _ _), fun us a b => by
    obtain ⟨h1, h2, h3, h4⟩ := h.ty us a b
    exact ⟨(congHeadB_sub hs hc rfl hp).trans h1, (congHeadB_sub hs hc rfl hp).trans h2, (shortB_sub hs hc rfl hp).trans h3, (shortB_sub hs hc rfl hp).trans h4⟩,
    ⟨(isAtom_agree hs hc hp).symm.trans h.atom.1, (isAtom_agree hs hc (has_atom h.atom.2)).symm.trans h.atom.2⟩, ctorAr_sub hs h.unit⟩

omit hc in
theorem natCtorsOK_sub (h : natCtorsOK D = true) : natCtorsOK P = true := by
  obtain ⟨⟨z, hz, -⟩, s, hs', -⟩ := natCtorsOK_ok h
  unfold natCtorsOK at h ⊢
  rwa [findDecl_sub hs hz, findDecl_sub hs hs', ← hz, ← hs']

theorem NatDecls.sub (h : NatDecls D) : NatDecls P where
  toPairOK := h.toPairOK.sub hs hc
  ctors := natCtorsOK_sub hs h.ctors
  recB := by
    have h' := h.recB
    unfold natRecB at h' ⊢
    rw [Bool.and_eq_true] at h' ⊢
    refine ⟨natCtorsOK_sub hs h'.1, ?_⟩
    have h2 := h'.2
    split at h2
    · rename_i rv hd
      rw [findDecl_sub hs hd]
      dsimp only
      rw [Bool.and_eq_true] at h2 ⊢
      refine ⟨h2.1, ?_⟩
      have h3 := h2.2
      split at h3
      · rename_i hb; rw [recBlock_sub hs hb]; exact h3
      · cases h3
    · cases h2
  below l := (h.below l).sub hs hc
  go l := (h.go l).sub hs hc
  brec l := (h.brec l).sub hs hc
  ar := ⟨arity_sub hs hc (h.below .zero) h.ar.1, arity_sub hs hc (h.go .zero) h.ar.2.1, arity_sub hs hc (h.brec .zero) h.ar.2.2⟩

theorem ListDecls.sub (h : ListDecls D) : ListDecls P where
  toPairOK := h.toPairOK.sub hs hc
  nil := ctorAr_sub hs h.nil
  cons := ctorAr_sub hs h.cons
  view0 _ _ := ctorView_sub hs (h.view0 _ _)
  view1 _ _ _ _ := ctorView_sub hs (h.view1 _ _ _ _)
  sh := by
    have h' := h.sh
    unfold recSh at h' ⊢
    split at h'
    · rename_i hd
      rw [findDecl_sub hs hd]
      dsimp only
      split at h'
      · rename_i hi
        rw [ite_eq_left hi]
        split at h'
        · rename_i hb; rw [recBlock_sub hs hb]; exact h'
        · cases h'
      · cases h'
    · cases h'
  below l k := (h.below l k).sub hs hc
  go l k := (h.go l k).sub hs hc
  brec l k := (h.brec l k).sub hs hc
  ar := ⟨arity_sub hs hc (h.below .zero .zero) h.ar.1, arity_sub hs hc (h.go .zero .zero) h.ar.2.1, arity_sub hs hc (h.brec .zero .zero) h.ar.2.2⟩
end

/-! ## Functions -/

/-- What represents `x` in `A` represents it in `A'`. -/
def Rep.Le {α : Sort u} (A : Rep D α) (A' : Rep P α) : Prop := ∀ {w x}, A.R w x → A'.R w x

theorem Rep.le_nat (h : natCtorsOK D = true) (h' : natCtorsOK P = true) : (Rep.nat h).Le (Rep.nat h') := id

theorem Ev.sub (hs : SubEnv D P) (hc : DepClosed D) {α : Sort u} {e : Lean.Expr} {A : Rep D α} {A' : Rep P α} {x : α} (h : Ev e A x) (hA : A.Le A') : Ev e A' x :=
  h.imp fun _ h => ⟨h.1.sub hs hc, hA h.2⟩

theorem Rep.le_arr (hs : SubEnv D P) (hc : DepClosed D) {α : Sort u} {β : Sort v} {A : Rep D α} {A' : Rep P α} {B : Rep D β} {B' : Rep P β} (hA : A'.Le A) (hB : B.Le B') :
    (Rep.arr A fun _ => B).Le (Rep.arr A' fun _ => B') := by
  rintro w f ⟨hl, n, T, b, bi, rfl, h⟩
  exact ⟨hl, n, T, b, bi, rfl, fun a x hx => (h a x (hA hx)).sub hs hc hB⟩

end KleeneReal
