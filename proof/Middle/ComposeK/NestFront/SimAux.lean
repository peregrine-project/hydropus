import Middle.ComposeK.NestFront.TypedRec
import Middle.ComposeK.NestFront.Final
import EraseProof.Machine.EtaTotal

/-!
# What terms that correspond have in common

* `headArity`: the two constants of a pair have no arity, or arities that differ by the numbers of arguments that belong to the heads.
* `shortSpine_corr`, `kernelFull_corr`, `blocksCong_corr`: the side conditions of the rules for applications, from `p'` to the source.
* `atomSpine_corr`, `propProj_corr`: neutral proofs, from the source to `p'`.
* `WT`: the terms of `p'` that the simulation covers: the typed terms, and the spines of atoms with typed arguments (a type former of `p'` with too few
  arguments has no translation of its own). `wt_app`: the parts of an application.
* `resA_corr`: the results of the operations of the kernel; `eta_corr`: the η-expansions.
-/

open Lean Erasure EraseProof EraseProof.Machine AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace Middle.NestFront

variable {T : Tab} {V : Lean.Expr → Prop} {σ σ' : EvalEnv}
  {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo} {lps : List Name} {u : Bool}

/-! ## Arities -/

theorem piArity_eq : ∀ e : Lean.Expr, piArity e = piCount e
  | .forallE _ _ b _ => by simp only [piArity, piCount, piArity_eq b]
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _ _ | .letE _ _ _ _ _ | .lit _ | .mdata _ _ | .proj _ _ _ => rfl

theorem TabOK.no₀ (H : TabOK u T σ σ') {c : Name} {ar : Nat} (h : specialArity σ c = some ar) : T.at₀ c = false := by
  cases h0 : T.at₀ c with
  | false => rfl
  | true => rw [(SimIota.isAtom_spec (H.at₀ c h0).1).2] at h; cases h

theorem TabOK.no₁ (H : TabOK u T σ σ') {c : Name} {ar : Nat} (h : specialArity σ' c = some ar) : T.at₁ c = false := by
  cases h0 : T.at₁ c with
  | false => rfl
  | true => rw [(SimIota.isAtom_spec (H.at₁ c h0).1).2] at h; cases h

/-- **The arities of a pair of constants.** -/
theorem TabOK.headArity (H : TabOK u T σ σ') {h : Head} (hh : h ∈ T.heads) :
    ((h.k = .con ∨ h.k = .op) ∧ h.n = 0 ∧ h.n' = 0 ∧ specialArity σ h.c = none ∧ specialArity σ' h.c' = none) ∨
    ∃ m ci', (h.k = .ctor ∨ h.k = .cases ∨ h.k = .recr) ∧ specialArity σ h.c = some (h.n + m) ∧ specialArity σ' h.c' = some (h.n' + m) ∧
      findDecl σ'.decls h.c' = some ci' ∧ h.n' + m ≤ piCount ci'.type := by
  cases hk : h.k with
  | con => have := H.con h hh hk; exact .inl ⟨.inl rfl, this.n, this.n', this.ar, this.ar'⟩
  | op => have := H.op h hh hk; exact .inl ⟨.inr rfl, this.n, this.n', this.ar, this.ar'⟩
  | ctor =>
    obtain ⟨cv, cv', h1⟩ := H.ctor h hh hk
    refine .inr ⟨cv.numFields, _, .inl rfl, by simp [specialArity, h1.decl, h1.n], by simp [specialArity, h1.decl', h1.n', h1.fields], h1.decl', ?_⟩
    have := h1.pis
    rw [piArity_eq] at this
    rw [h1.n', h1.fields]; exact this
  | cases =>
    obtain ⟨iv, iv', ci', h1⟩ := H.cases h hh hk
    refine .inr ⟨1 + iv.ctors.length, ci', .inr (.inl rfl), ?_, ?_, h1.decl', ?_⟩
    · rw [SimCases.specialArity_casesOn h1.cases, h1.n]; simp only [casesArity, Nat.add_assoc]
    · rw [SimCases.specialArity_casesOn h1.cases', h1.n', h1.ctors]; simp only [casesArity, Nat.add_assoc]
    · have := h1.pis
      rw [piArity_eq] at this
      rw [h1.n', h1.ctors]; simpa only [casesArity, Nat.add_assoc] using this
  | recr =>
    obtain ⟨rv, rv', h1⟩ := H.recr h hh hk
    obtain ⟨_, _, _, _, _, h2⟩ := h1.one
    obtain ⟨_, _, _, _, _, h3⟩ := h1.one'
    refine .inr ⟨rv.numMinors + 1, _, .inr (.inr rfl), ?_, ?_, h1.decl', ?_⟩
    · simp only [specialArity, h1.decl, h1.n, h2.ni]; congr 1
    · simp only [specialArity, h1.decl', h1.n', h3.ni, h1.minors]; congr 1
    · have := h1.pis
      rw [piArity_eq] at this
      exact this

/-! ## The side conditions of the rules for applications -/

theorem shortSpine_corr (H : TabOK u T σ σ') {e e' : Lean.Expr} (h : NCorr T V e e') (hs : ShortSpine σ' e') : ShortSpine σ e := by
  obtain ⟨c, us, ar, hc, har, hl⟩ := hs
  obtain ⟨as, rfl⟩ := eq_mkAppN_of_getAppFn hc
  obtain ⟨g, us₀, ps, qs, xs, ys, HS, rfl, rfl, rfl⟩ := h.spine_right (H.no₁ har)
  rcases H.headArity HS.mem with ⟨-, -, -, -, h1⟩ | ⟨m, ci', -, h1, h2, -, -⟩
  · rw [h1] at har; cases har
  · rw [h2] at har; cases har
    refine ⟨g.c, us₀, _, SrcDefeq.getAppFn_mkAppN_const _ _ _, h1, ?_⟩
    rw [SrcDefeq.getAppNumArgs_mkAppN_const, List.length_append] at hl ⊢
    have h3 := HS.args.length_eq
    rw [HS.len'] at hl
    rw [HS.len]
    omega

theorem kernelFull_corr (H : TabOK u T σ σ') {e e' : Lean.Expr} (h : NCorr T V e e') (hu : u = false) (hs : KernelFull e') : KernelFull e := by
  subst hu
  obtain ⟨c, us, as, op, rfl, hk, hl⟩ := hs
  change kop false c = some op at hk
  have h1 : T.at₁ c = false := by
    cases h0 : T.at₁ c with
    | false => rfl
    | true => rw [(H.at₁ c h0).2] at hk; cases hk
  obtain ⟨g, us₀, ps, qs, xs, ys, HS, rfl, rfl, rfl⟩ := h.spine_right h1
  cases hkd : g.k with
  | con => rw [(H.con g HS.mem hkd).op'] at hk; cases hk
  | ctor => obtain ⟨_, _, h2⟩ := H.ctor g HS.mem hkd; rw [h2.op'] at hk; cases hk
  | cases => obtain ⟨_, _, _, h2⟩ := H.cases g HS.mem hkd; rw [h2.op'] at hk; cases hk
  | recr => obtain ⟨_, _, h2⟩ := H.recr g HS.mem hkd; rw [h2.op'] at hk; cases hk
  | op =>
    have h2 := H.op g HS.mem hkd
    refine ⟨g.c, us₀, ps ++ xs, op, rfl, by rw [h2.eq]; exact hk, ?_⟩
    have h3 := HS.args.length_eq
    rw [List.length_append, HS.len', h2.n'] at hl
    rw [List.length_append, HS.len, h2.n]
    omega

/-- The part of `BlocksCong` on the head. -/
def BlocksHead (σ : EvalEnv) (e : Lean.Expr) : Prop :=
  (∃ c us cv, e.getAppFn = .const c us ∧ findDecl σ.decls c = some (.ctorInfo cv)) ∨
    (∃ c us iv, e.getAppFn = .const c us ∧ σ.casesOn? c = some iv) ∨
    ∃ c us qv, e.getAppFn = .const c us ∧ findDecl σ.decls c = some (.quotInfo qv) ∧ qv.kind = .ctor

theorem BlocksHead.blocks {e : Lean.Expr} (h : BlocksHead σ e) : BlocksCong σ e := by
  cases e <;> first | exact trivial | exact h

theorem blocksHead_corr (H : TabOK u T σ σ') {e e' : Lean.Expr} (h : NCorr T V e e') (hs : BlocksHead σ' e') : BlocksHead σ e := by
  obtain ⟨c, us, hc, ar, har⟩ : ∃ c us, e'.getAppFn = .const c us ∧ ∃ ar, specialArity σ' c = some ar := by
    rcases hs with ⟨c, us, cv, h1, h2⟩ | ⟨c, us, iv, h1, h2⟩ | ⟨c, us, qv, h1, h2, h3⟩
    · exact ⟨c, us, h1, cv.numParams + cv.numFields, by simp only [specialArity, h2]⟩
    · exact ⟨c, us, h1, _, SimCases.specialArity_casesOn h2⟩
    · exact ⟨c, us, h1, 3, by simp only [specialArity, h2, h3, quotEvalArity]⟩
  obtain ⟨as, rfl⟩ := eq_mkAppN_of_getAppFn hc
  obtain ⟨g, us₀, ps, qs, xs, ys, HS, rfl, rfl, rfl⟩ := h.spine_right (H.no₁ har)
  cases hkd : g.k with
  | con => rw [(H.con g HS.mem hkd).ar'] at har; cases har
  | op => rw [(H.op g HS.mem hkd).ar'] at har; cases har
  | ctor => obtain ⟨_, _, h2⟩ := H.ctor g HS.mem hkd; exact .inl ⟨_, _, _, SrcDefeq.getAppFn_mkAppN_const _ _ _, h2.decl⟩
  | cases => obtain ⟨_, _, _, h2⟩ := H.cases g HS.mem hkd; exact .inr (.inl ⟨_, _, _, SrcDefeq.getAppFn_mkAppN_const _ _ _, h2.cases⟩)
  | recr =>
    exfalso
    obtain ⟨_, _, h2⟩ := H.recr g HS.mem hkd
    rcases hs with ⟨c, us, cv, h1, h3⟩ | ⟨c, us, iv, h1, h3⟩ | ⟨c, us, qv, h1, h3, -⟩ <;> rw [SrcDefeq.getAppFn_mkAppN_const] at h1 <;> cases h1
    · rw [h2.decl'] at h3; cases h3
    · obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn h3
      rw [h2.decl'] at hd; cases hd
    · rw [h2.decl'] at h3; cases h3

theorem blocksCong_corr (H : TabOK u T σ σ') {e e' : Lean.Expr} (h : NCorr T V e e') (hs : BlocksCong σ' e') : BlocksCong σ e := by
  by_cases hb : BlocksHead σ' e'
  · exact (blocksHead_corr H h hb).blocks
  · cases h with
    | sort | lit | forallE | lam => trivial
    | bvar | letE | mdata | proj | app => exact absurd hs hb
    | head =>
      refine absurd ?_ hb
      generalize hx : mkAppN _ _ = x at hs ⊢
      have hfn := SrcDefeq.getAppFn_mkAppN_const _ _ _ ▸ congrArg Lean.Expr.getAppFn hx.symm
      cases x <;> first | exact hs | cases hfn
    | ty _ hb' =>
      refine absurd ?_ hb
      obtain ⟨_, _, hfn, -⟩ := hb'
      cases e' <;> first | exact hs | cases hfn

/-! ## Neutral proofs -/

theorem atomSpine_corr (H : TabOK u T σ σ') {m m' : Lean.Expr} (h : NCorr T V m m') (hs : AtomSpine σ m) : AtomSpine σ' m' := by
  obtain ⟨c, us, hc, ha⟩ := atomSpine_head hs
  rcases h.spine with ⟨h1, -⟩ | ⟨g, us₁, us', ps, qs, as, bs, HS, h1, rfl⟩ | ⟨-, ⟨c', us', h1, h2⟩⟩
  · exact absurd hc (h1 _ _)
  · rw [h1, SrcDefeq.getAppFn_mkAppN_const] at hc; cases hc
    refine atomSpine_of_head (SrcDefeq.getAppFn_mkAppN_const _ _ _) ?_
    cases hkd : g.k with
    | con => rw [(H.con g HS.mem hkd).atom]; exact ha
    | op => rw [(H.op g HS.mem hkd).atom] at ha; cases ha
    | ctor =>
      obtain ⟨_, _, h2⟩ := H.ctor g HS.mem hkd
      have := (SimIota.isAtom_spec ha).2
      simp [specialArity, h2.decl] at this
    | cases =>
      obtain ⟨_, _, _, h2⟩ := H.cases g HS.mem hkd
      have := (SimIota.isAtom_spec ha).2
      rw [SimCases.specialArity_casesOn h2.cases] at this; cases this
    | recr =>
      obtain ⟨_, _, h2⟩ := H.recr g HS.mem hkd
      have := (SimIota.isAtom_spec ha).2
      simp [specialArity, h2.decl] at this
  · exact atomSpine_of_head h1 (H.at₁ _ h2).1

theorem propProj_corr (H : TabOK u T σ σ') {m : Lean.Expr} (hs : PropProj σ m) : ∀ {m'}, NCorr T V m m' → PropProj σ' m' := by
  induction hs with
  | proj hS ha =>
    intro m' h
    obtain ⟨S', e', rfl, hSS, he⟩ := h.proj_inv
    exact .proj (H.projs _ _ hSS hS) (atomSpine_corr H he ha)
  | projProj hS _ ih =>
    intro m' h
    obtain ⟨S', e', rfl, hSS, he⟩ := h.proj_inv
    exact .projProj (H.projs _ _ hSS hS) (ih he)
  | @app f a hf ih =>
    intro m' h
    have hfn : ∀ c us, (Lean.Expr.app f a).getAppFn ≠ .const c us := by
      intro c us h'
      obtain ⟨_, _, _, h1⟩ := projSpine_head (.inl (PropProj.app hf))
      rw [h1] at h'; cases h'
    rcases h.app_inv with ⟨g, b, rfl, h1, -⟩ | ⟨g, us, us', ps, qs, -, h1, -⟩ | ⟨⟨c, us, h1, -⟩, -⟩
    · exact .app (ih h1)
    · exact absurd h1 (CasesWhred.ne_mkAppN_const hfn)
    · exact absurd h1 (hfn _ _)

/-! ## The terms that the simulation covers -/

/-- The spine of an atom that is no operation of the kernel, with typed arguments. -/
inductive AtomArgs (u : Bool) {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) (σ : EvalEnv) : Lean.Expr → Prop
  | const {c : Name} (us : List Level) : σ.isAtom c = true → kop u c = none → AtomArgs u E B lps σ (.const c us)
  | app {f a : Lean.Expr} : AtomArgs u E B lps σ f → Typed E B lps a → AtomArgs u E B lps σ (.app f a)

/-- The terms that the simulation covers. -/
def WT (u : Bool) {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) (σ : EvalEnv) (e : Lean.Expr) : Prop :=
  Typed E B lps e ∨ AtomArgs u E B lps σ e

theorem AtomArgs.head {e : Lean.Expr} (h : AtomArgs u E B lps σ e) : ∃ c us, e.getAppFn = .const c us ∧ σ.isAtom c = true ∧ kop u c = none := by
  induction h with
  | const us h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
  | app _ _ ih => exact ih

theorem AtomArgs.lbv {e : Lean.Expr} (h : AtomArgs u E B lps σ e) : AbsFV.LBV 0 e := by
  induction h with
  | const => trivial
  | app _ ha ih => exact ⟨ih, ha.lbv⟩

theorem AtomArgs.of_spine {c : Name} {us : List Level} {as : List Lean.Expr} (ha : σ.isAtom c = true) (hk : kop u c = none)
    (h : ∀ a ∈ as, Typed E B lps a) : AtomArgs u E B lps σ (mkAppN (.const c us) as.toArray) := by
  induction as using List.reverseRecOn with
  | nil => rw [mkAppN_nil']; exact .const _ ha hk
  | append_singleton as a ih => rw [mkAppN_snoc']; exact .app (ih fun x hx => h x (by simp [hx])) (h a (by simp))

theorem WT.lbv {e : Lean.Expr} (h : WT u E B lps σ e) : AbsFV.LBV 0 e := h.elim Typed.lbv AtomArgs.lbv

/-- A term with another head than an atom is typed. -/
theorem WT.typed {e : Lean.Expr} (h : WT u E B lps σ e) (hn : ∀ c us, e.getAppFn = .const c us → σ.isAtom c = false ∨ kop u c ≠ none) : Typed E B lps e := by
  rcases h with h | h
  · exact h
  · obtain ⟨c, us, h1, h2, h3⟩ := h.head
    rcases hn c us h1 with h | h
    · rw [h] at h2; cases h2
    · exact absurd h3 h

theorem WT.typed_spine {c : Name} {us : List Level} {as : List Lean.Expr} {ar : Nat} (h : WT u E B lps σ (mkAppN (.const c us) as.toArray))
    (har : specialArity σ c = some ar) : Typed E B lps (mkAppN (.const c us) as.toArray) :=
  h.typed fun c' us' h1 => by
    rw [SrcDefeq.getAppFn_mkAppN_const] at h1; cases h1
    exact .inl (SimIota.special_not_atom har)

/-- The arguments of a typed spine of an atom are typed. -/
theorem atom_args_typed (S : Tgt u E B P lps σ) {c : Name} {us : List Level} {as : List Lean.Expr} (ha : σ.isAtom c = true)
    (h : Typed E B lps (mkAppN (.const c us) as.toArray)) : ∀ a ∈ as, Typed E B lps a := by
  by_cases hs : SpecialHead B (.const c us)
  · obtain ⟨c', us', b, h1, hb, hs⟩ := hs
    cases h1
    obtain ⟨ci, hci⟩ : ∃ ci, findDecl σ.decls c = some ci := by
      unfold EvalEnv.isAtom at ha
      split at ha
      · exact ⟨_, ‹_›⟩
      · cases ha
    have har := (SimIota.isAtom_spec ha).2
    have hP := SrcDefeq.findDecl_sub S.sub hci
    rcases SrcDefeq.special_kind S.env hb hs hP with ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
    · obtain ⟨ι, η, s, hB, -⟩ := S.env.lookup_ind hP
      rw [hB] at hb; cases hb
      exact h.special_args hB rfl fun hst hT => SrcDefeq.satTr_ind_typed hst hT
    · simp [specialArity, hci] at har
    · simp [specialArity, hci] at har
    · have hkind : v.kind = .type := by
        cases hkd : v.kind with
        | type => rfl
        | _ => simp [EvalEnv.isAtom, hci, OwnRules, hkd] at ha
      obtain ⟨η, hB⟩ := S.env.lookup_quot hP
      rw [hB, hkind] at hb; cases hb
      rw [hkind] at hB
      exact h.special_args hB rfl fun hst hT => SrcDefeq.satTr_quotType_typed hst hT
  · exact h.args hs

theorem WT.atomArgs (S : Tgt u E B P lps σ) {e : Lean.Expr} (h : WT u E B lps σ e) {c : Name} {us : List Level} (hc : e.getAppFn = .const c us)
    (ha : σ.isAtom c = true) (hk : kop u c = none) : AtomArgs u E B lps σ e := by
  rcases h with h | h
  · obtain ⟨as, rfl⟩ := eq_mkAppN_of_getAppFn hc
    exact .of_spine ha hk (atom_args_typed S ha h)
  · exact h

/-- **The parts of an application** whose head in the source is no constructor. -/
theorem wt_app (H : TabOK u T σ σ') (S : Tgt u E B P lps σ') {f g a : Lean.Expr} (h : WT u E B lps σ' (.app g a)) (hr : NCorr T V f g)
    (hns : ¬ ShortSpine σ' (.app g a))
    (hnc : ∀ c us cv, f.getAppFn = .const c us → findDecl σ.decls c ≠ some (.ctorInfo cv)) : WT u E B lps σ' g ∧ Typed E B lps a := by
  have atom : ∀ {c us}, g.getAppFn = .const c us → σ'.isAtom c = true → kop u c = none → WT u E B lps σ' g ∧ Typed E B lps a := by
    intro c us hc ha hk
    have := h.atomArgs S (show (Lean.Expr.app g a).getAppFn = .const c us from hc) ha hk
    cases this with
    | app h1 h2 => exact ⟨.inr h1, h2⟩
  rcases h with h | h
  · by_cases hs : SpecialHead B g
    · obtain ⟨c, us, b, hc, hb, hsp⟩ := hs
      rcases hr.spine with ⟨-, h1⟩ | ⟨k, us₁, us', ps, qs, as, bs, HS, rfl, rfl⟩ | ⟨-, ⟨c', us', h1, h2⟩⟩
      · exact absurd hc (h1 _ _)
      · rw [SrcDefeq.getAppFn_mkAppN_const] at hc; cases hc
        cases hkd : k.k with
        | con =>
          have hk := H.con k HS.mem hkd
          obtain ⟨ci', hci, hsa⟩ := hk.decl
          refine atom (SrcDefeq.getAppFn_mkAppN_const _ _ _) (hsa ?_) hk.op'
          rcases SrcDefeq.special_kind S.env hb hsp (SrcDefeq.findDecl_sub S.sub hci) with ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> rfl
        | op =>
          have hk := H.op k HS.mem hkd
          obtain ⟨o, ho⟩ := hk.op
          rw [hk.eq] at ho
          rw [S.tableNS _ _ _ ho hb] at hsp; cases hsp
        | ctor =>
          obtain ⟨cv, _, hk⟩ := H.ctor k HS.mem hkd
          exact absurd hk.decl (hnc _ _ cv (SrcDefeq.getAppFn_mkAppN_const _ _ _))
        | cases =>
          obtain ⟨_, _, _, hk⟩ := H.cases k HS.mem hkd
          obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hk.cases'
          exact (SrcDefeq.defn_not_special S.env S.sub hd hb hsp).elim
        | recr =>
          obtain ⟨_, rv, hk⟩ := H.recr k HS.mem hkd
          obtain ⟨ι, η, s, os, hBr, har⟩ := S.env.lookup_recr (SrcDefeq.findDecl_sub S.sub hk.decl')
          have hsa : specialArity σ' k.c' = some (ι.recrEnd s) := by simp [specialArity, hk.decl', har]
          have hle : ι.recrEnd s ≤ (qs ++ bs).length := Nat.le_of_not_lt fun hlt => hns ⟨k.c', us, _, by
            change (mkAppN (.const k.c' us) (qs ++ bs).toArray).getAppFn = _; exact SrcDefeq.getAppFn_mkAppN_const _ _ _,
            hsa, by rw [SrcDefeq.getAppNumArgs_app, SrcDefeq.getAppNumArgs_mkAppN_const]; omega⟩
          obtain ⟨t, U, ht, hU⟩ := h
          obtain ⟨f', a', hf, ha, -, ⟨F, hF⟩, A, hA⟩ := RecWhred.TrM.wf_app_recr hBr hle ht hU
          exact ⟨.inl ⟨f', F, hf, hF⟩, a', A, ha, hA⟩
      · rw [hc] at h1; cases h1
        exact atom hc (H.at₁ _ h2).1 (H.at₁ _ h2).2
    · obtain ⟨h1, h2⟩ := h.app S.wf hs
      exact ⟨.inl h1, h2⟩
  · cases h with
    | app h1 h2 => exact ⟨.inr h1, h2⟩

/-- An application that is no short spine, and whose function does not evaluate to a literal or a constructor, has no constructor as head. -/
theorem no_ctor_head {C : Lean.Expr → Lean.Expr → Prop} (H : TabOK u T σ σ') {f a fv g : Lean.Expr} (hr : NCorr T V f g) (hns : ¬ ShortSpine σ (.app f a))
    (hf : SrcEvalX u σ C f fv) (hl : ∀ n, fv ≠ .lit (.natVal n)) (hc : ∀ c us cv, fv.getAppFn = .const c us → findDecl σ.decls c ≠ some (.ctorInfo cv)) :
    ∀ c us cv, f.getAppFn = .const c us → findDecl σ.decls c ≠ some (.ctorInfo cv) := by
  intro c us cv h1 h2
  obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn h1
  have har : specialArity σ c = some (cv.numParams + cv.numFields) := by simp [specialArity, h2]
  obtain ⟨k, us', ps, qs, as, bs', HS, rfl, -, -⟩ := hr.spine_left (H.no₀ har)
  have hop : kop u k.c = none := by
    cases hkd : k.k with
    | con => exact (H.con k HS.mem hkd).op
    | op => rw [(H.op k HS.mem hkd).ar] at har; cases har
    | ctor => obtain ⟨_, _, h⟩ := H.ctor k HS.mem hkd; exact h.op
    | cases => obtain ⟨_, _, _, h⟩ := H.cases k HS.mem hkd; exact h.op
    | recr => obtain ⟨_, _, h⟩ := H.recr k HS.mem hkd; exact h.op
  rcases head_eval hf rfl ⟨hop, .inr ⟨cv, h2, SrcDefeq.spine_cond hns cv h2⟩⟩ with ⟨⟨n, h⟩, -⟩ | ⟨vs, h, -⟩
  · exact hl n h
  · exact hc _ _ cv (by rw [h]; exact SrcDefeq.getAppFn_mkAppN_const _ _ _) h2

/-! ## The results of the operations of the kernel -/

theorem boolE_corr (H : TabOK u T σ σ') {h : Head} (hh : h ∈ T.heads) (hk : h.k = .op) (b : Bool) : NCorr T V (boolE b) (boolE b) := by
  have h1 := H.op h hh hk
  cases b with
  | true => exact .head' (ps := List.nil) (qs := List.nil) h1.tt (H.ctorLv _ _ _ rfl) rfl rfl fun _ i q hq => by simp at hq
  | false => exact .head' (ps := List.nil) (qs := List.nil) h1.ff (H.ctorLv _ _ _ rfl) rfl rfl fun _ i q hq => by simp at hq

theorem decProp_okT {c : Name} {o : DecOp} (ho : decOp? c = some o) (hN : T.at₁ ``Nat = true) (hh : T.at₁ o.head = true) (x y z : Nat) :
    OkT T V (decProp c (.lit (.natVal x)) (.lit (.natVal y)) (.lit (.natVal z))) := by
  obtain ⟨hm, rfl⟩ := decOp?_spec ho
  simp only [decOps, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact .app ⟨_, _, rfl, hh⟩ (.app ⟨_, _, rfl, hh⟩ (.app ⟨_, _, rfl, hh⟩ (.const _ hh) (.const _ hN)) (.lit _)) (.lit _)
  · exact .app ⟨_, _, rfl, hh⟩ (.app ⟨_, _, rfl, hh⟩ (.const _ hh) (.lit _)) (.lit _)
  · exact .app ⟨_, _, rfl, hh⟩ (.app ⟨_, _, rfl, hh⟩ (.const _ hh) (.lit _)) (.lit _)

theorem resA_corr (H : TabOK u T σ σ') {h : Head} (hh : h ∈ T.heads) (hk : h.k = .op) {xs : List Nat} {r : NatRes} {v : Lean.Expr}
    (hr : resExprA σ h.c List.nil xs r = some v) : ∃ v', resExprA σ' h.c List.nil xs r = some v' ∧ NCorr T V v v' := by
  rcases resExprA_cases hr with h1 | ⟨b, o, x, y, rfl, ho, -, rfl, hd, rfl⟩
  · refine ⟨v, resExprA_of h1, ?_⟩
    cases r with
    | nat n => cases h1; exact .lit n
    | bool b => cases h1; exact boolE_corr H hh hk b
    | dec b => cases h1
  · have h1 := H.op h hh hk
    obtain ⟨hd', hN, hhd, hI, hP⟩ := h1.dec o ho hd
    refine ⟨decV h.c x y b, by simp [resExprA, decVal, ho, hd'], ?_⟩
    have happ : NCorr T V (decApp h.c (.lit (.natVal x)) (.lit (.natVal y))) (decApp h.c (.lit (.natVal x)) (.lit (.natVal y))) := by
      have h2 : NCorr T V (.const h.c List.nil) (.const h.c List.nil) := by
        have := NCorr.head' (V := V) (ps := List.nil) (qs := List.nil) hh (H.opLv' h hk) h1.n.symm h1.n'.symm fun hk' => by rw [hk] at hk'; cases hk'
        rw [← h1.eq] at this
        exact this
      exact .app (.app h2 (.lit x)) (.lit y)
    refine NCorr.app (NCorr.app ?_ (boolE_corr H hh hk b)) (.proj 1 hP happ)
    exact .head' (ps := [_]) (qs := [_]) hI (H.ctorLv _ _ _ rfl) rfl rfl fun _ i q hq => .inl (by
      cases i with
      | zero => cases hq; exact decProp_okT ho hN hhd _ _ _
      | succ i => simp at hq)

/-! ## The η-expansions -/

theorem lamsOf_corr : ∀ (k : Nat) {ty ty' b b' r r' : Lean.Expr}, NCorr T V b b' → lamsOf k ty b = some r → lamsOf k ty' b' = some r' → NCorr T V r r'
  | 0, _, _, _, _, _, _, hb, h1, h2 => by cases h1; cases h2; exact hb
  | k + 1, ty, ty', _, _, _, _, hb, h1, h2 => by
    cases ty with
    | forallE n t b bi =>
      cases ty' with
      | forallE n' t' b' bi' =>
        simp only [lamsOf, Option.map_eq_some_iff] at h1 h2
        obtain ⟨e, he, rfl⟩ := h1
        obtain ⟨e', he', rfl⟩ := h2
        exact .lam _ _ _ _ _ _ (lamsOf_corr k hb he he')
      | _ => simp [lamsOf] at h2
    | _ => simp [lamsOf] at h1

theorem HSpine.lift (hV : Closing V) {h : Head} {us us' : List Level} {ps qs as bs : List Lean.Expr} (HS : HSpine T V h us us' ps qs as bs) (s d : Nat) :
    HSpine T V h us us' (ps.map (·.liftLooseBVars' s d)) (qs.map (·.liftLooseBVars' s d)) (as.map (·.liftLooseBVars' s d))
      (bs.map (·.liftLooseBVars' s d)) := by
  refine ⟨HS.mem, HS.lv, by simpa using HS.len, by simpa using HS.len', ?_, ?_⟩
  · intro hk i q hq
    obtain ⟨q₀, hq₀, rfl⟩ := getElem?_map_some hq
    rcases HS.params hk i q₀ hq₀ with h | ⟨p, hp, hr⟩
    · exact .inl (h.lift hV s d)
    · exact .inr ⟨_, by rw [List.getElem?_map, hp]; rfl, hr.lift hV s d⟩
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact HS.args.imp fun _ _ h => h.lift hV s d

theorem eta_corr (H : TabOK u T σ σ') (hV : Closing V) {h : Head} {us us' : List Level} {ps qs as bs : List Lean.Expr} {e : Lean.Expr}
    (HS : HSpine T V h us us' ps qs as bs) (he : σ.etaSpine? h.c us (ps ++ as) = some e) :
    ∃ e', σ'.etaSpine? h.c' us' (qs ++ bs) = some e' ∧ NCorr T V e e' := by
  obtain ⟨ar, har, hlt⟩ := SimCases.etaSpine?_lt he
  rcases H.headArity HS.mem with ⟨-, -, -, h1, -⟩ | ⟨m, ci', -, h1, h2, h3, h4⟩
  · rw [h1] at har; cases har
  · rw [h1] at har; cases har
    have hl := HS.args.length_eq
    have h5 := HS.len
    have h6 := HS.len'
    rw [List.length_append] at hlt
    have hlt' : (qs ++ bs).length < h.n' + m := by rw [List.length_append]; omega
    have h7 : h.n + m - (ps ++ as).length = h.n' + m - (qs ++ bs).length := by rw [List.length_append, List.length_append]; omega
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (etaSpine?_isSome (us := us') h3 h2 hlt' h4)
    refine ⟨e', he', ?_⟩
    unfold EvalEnv.etaSpine? at he he'
    rw [h3, h2] at he'
    rw [h1] at he
    split at he
    · rename_i hsome
      cases hsome
      simp only [hlt', ↓reduceIte] at he'
      split at he
      · obtain ⟨ty, -, h8⟩ := Option.bind_eq_some_iff.1 he
        obtain ⟨ty', -, h9⟩ := Option.bind_eq_some_iff.1 he'
        rw [h7] at h8
        refine lamsOf_corr _ ?_ h8 h9
        generalize h.n' + m - (qs ++ bs).length = k
        have HL := HS.lift hV 0 k
        simp only [List.map_append, List.append_assoc]
        refine HSpine.rel ⟨HL.mem, HL.lv, HL.len, HL.len', HL.params, List.rel_append HL.args ?_⟩
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        exact fun i _ => .bvar i
      · cases he
    · cases he

end Middle.NestFront
