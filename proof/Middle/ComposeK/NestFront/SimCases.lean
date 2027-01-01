import Middle.ComposeK.NestFront.Sim

/-!
# The simulation: constructors, `casesOn`, projections, and the theorem

`srcEval_corr`: a run of the source gives a run of the translated program, to a value that corresponds.
-/

open Lean Erasure EraseProof EraseProof.Machine AsmNat
open Pipeline.Spec

namespace Middle.NestFront

variable {T : Tab} {σ σ' : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop}
  {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo} {lps : List Name} {u : Bool}

local notation "𝓥" => Vl u E B lps σ'
local notation "𝓒" => SrcConv E B lps
local notation "𝓢" => SimOK u T E B lps σ'

/-! ## The pairs of constants that have an arity -/

theorem ctor_pair (H : TabOK u T σ σ') {V : Lean.Expr → Prop} {c : Name} {us : List Level} {cv : ConstructorVal} {xs : List Lean.Expr} {b : Lean.Expr}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) (h : NCorr T V (mkAppN (.const c us) xs.toArray) b) :
    ∃ g us' ps qs as bs cv', HSpine T V g us us' ps qs as bs ∧ c = g.c ∧ xs = ps ++ as ∧ b = mkAppN (.const g.c' us') (qs ++ bs).toArray ∧
      g.k = .ctor ∧ CtorOK u σ σ' g cv cv' := by
  have har : specialArity σ c = some (cv.numParams + cv.numFields) := by simp [specialArity, hc]
  obtain ⟨g, us', ps, qs, as, bs, HS, rfl, rfl, rfl⟩ := h.spine_left (H.no₀ har)
  cases hkd : g.k with
  | con => rw [(H.con g HS.mem hkd).ar] at har; cases har
  | op => rw [(H.op g HS.mem hkd).ar] at har; cases har
  | ctor =>
    obtain ⟨cv₁, cv', h2⟩ := H.ctor g HS.mem hkd
    have := h2.decl
    rw [hc] at this; cases this
    exact ⟨g, us', ps, qs, as, bs, cv', HS, rfl, rfl, rfl, hkd, h2⟩
  | cases =>
    obtain ⟨_, _, _, h2⟩ := H.cases g HS.mem hkd
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn h2.cases
    rw [hc] at hd; cases hd
  | recr => obtain ⟨_, _, h2⟩ := H.recr g HS.mem hkd; rw [h2.decl] at hc; cases hc

theorem cases_pair (H : TabOK u T σ σ') {V : Lean.Expr → Prop} {c : Name} {us : List Level} {iv : InductiveVal} {xs : List Lean.Expr} {b : Lean.Expr}
    (hc : σ.casesOn? c = some iv) (h : NCorr T V (mkAppN (.const c us) xs.toArray) b) :
    ∃ g us' ps qs as bs iv' ci', HSpine T V g us us' ps qs as bs ∧ c = g.c ∧ xs = ps ++ as ∧ b = mkAppN (.const g.c' us') (qs ++ bs).toArray ∧
      g.k = .cases ∧ CasesOK u σ σ' g iv iv' ci' := by
  have har := SimCases.specialArity_casesOn hc
  obtain ⟨g, us', ps, qs, as, bs, HS, rfl, rfl, rfl⟩ := h.spine_left (H.no₀ har)
  cases hkd : g.k with
  | con => rw [(H.con g HS.mem hkd).ar] at har; cases har
  | op => rw [(H.op g HS.mem hkd).ar] at har; cases har
  | ctor =>
    obtain ⟨cv₁, cv', h2⟩ := H.ctor g HS.mem hkd
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hc
    rw [h2.decl] at hd; cases hd
  | cases =>
    obtain ⟨_, iv', ci', h2⟩ := H.cases g HS.mem hkd
    have := h2.cases
    rw [hc] at this; cases this
    exact ⟨g, us', ps, qs, as, bs, iv', ci', HS, rfl, rfl, rfl, hkd, h2⟩
  | recr =>
    obtain ⟨_, _, h2⟩ := H.recr g HS.mem hkd
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hc
    rw [h2.decl] at hd; cases hd

theorem rec_pair (H : TabOK u T σ σ') {V : Lean.Expr → Prop} {c : Name} {us : List Level} {rv : RecursorVal} {xs : List Lean.Expr} {b : Lean.Expr}
    (hc : findDecl σ.decls c = some (.recInfo rv)) (h : NCorr T V (mkAppN (.const c us) xs.toArray) b) :
    ∃ g us' ps qs as bs rv', HSpine T V g us us' ps qs as bs ∧ c = g.c ∧ xs = ps ++ as ∧ b = mkAppN (.const g.c' us') (qs ++ bs).toArray ∧
      g.k = .recr ∧ RecOK u σ σ' g rv rv' := by
  have har : specialArity σ c = some (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) := by simp [specialArity, hc]
  obtain ⟨g, us', ps, qs, as, bs, HS, rfl, rfl, rfl⟩ := h.spine_left (H.no₀ har)
  cases hkd : g.k with
  | con => rw [(H.con g HS.mem hkd).ar] at har; cases har
  | op => rw [(H.op g HS.mem hkd).ar] at har; cases har
  | ctor => obtain ⟨_, _, h2⟩ := H.ctor g HS.mem hkd; rw [h2.decl] at hc; cases hc
  | cases =>
    obtain ⟨_, _, _, h2⟩ := H.cases g HS.mem hkd
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn h2.cases
    rw [hd] at hc; cases hc
  | recr =>
    obtain ⟨_, rv', h2⟩ := H.recr g HS.mem hkd
    have := h2.decl
    rw [hc] at this; cases this
    exact ⟨g, us', ps, qs, as, bs, rv', HS, rfl, rfl, rfl, hkd, h2⟩

/-- A constant with an arity that is no constructor, no `casesOn` and no recursor corresponds to nothing. -/
theorem no_pair (H : TabOK u T σ σ') {V : Lean.Expr → Prop} {c : Name} {us : List Level} {ci : ConstantInfo} {xs : List Lean.Expr} {b : Lean.Expr}
    (hc : findDecl σ.decls c = some ci) (har : specialArity σ c ≠ none) (h1 : ∀ cv, ci ≠ .ctorInfo cv) (h2 : ∀ d, ci ≠ .defnInfo d)
    (h4 : ∀ rv, ci ≠ .recInfo rv) (h : NCorr T V (mkAppN (.const c us) xs.toArray) b) : False := by
  obtain ⟨ar, har⟩ := Option.ne_none_iff_exists'.1 har
  obtain ⟨g, us', ps, qs, as, bs, HS, rfl, rfl, rfl⟩ := h.spine_left (H.no₀ har)
  cases hkd : g.k with
  | con => rw [(H.con g HS.mem hkd).ar] at har; cases har
  | op => rw [(H.op g HS.mem hkd).ar] at har; cases har
  | ctor =>
    obtain ⟨cv₁, cv', h3⟩ := H.ctor g HS.mem hkd
    rw [h3.decl] at hc; cases hc; exact h1 _ rfl
  | cases =>
    obtain ⟨_, iv', ci', h3⟩ := H.cases g HS.mem hkd
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn h3.cases
    rw [hd] at hc; cases hc; exact h2 _ rfl
  | recr => obtain ⟨_, _, h3⟩ := H.recr g HS.mem hkd; rw [h3.decl] at hc; cases hc; exact h4 _ rfl

/-! ## Constructors -/

theorem sim_eta (H : TabOK u T σ σ') {c : Name} {us : List Level} {as : List Lean.Expr} {v : Lean.Expr} (he : σ.etaSpine? c us as = some v) :
    𝓢 (mkAppN (.const c us) as.toArray) v := by
  intro t _ hr
  obtain ⟨ar, har, -⟩ := SimCases.etaSpine?_lt he
  obtain ⟨g, us', ps, qs, zs, bs, HS, rfl, rfl, rfl⟩ := hr.spine_left (H.no₀ har)
  obtain ⟨w, hw, hrw⟩ := eta_corr H closing_Vl HS he
  exact ⟨w, .eta hw, hrw⟩

theorem sim_ctor (H : TabOK u T σ σ') (S : Tgt u E B P lps σ') {c : Name} {us : List Level} {cv : ConstructorVal} {as vs : List Lean.Expr}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) (hn : u = false → cv.induct ≠ ``Nat) (hl : as.length = cv.numParams + cv.numFields)
    (ih : List.Forall₂ 𝓢 as vs) : 𝓢 (mkAppN (.const c us) as.toArray) (mkAppN (.const c us) vs.toArray) := by
  intro t ht hr
  obtain ⟨g, us', ps, qs, xs, bs, cv', HS, rfl, rfl, rfl, hkd, h2⟩ := ctor_pair H hc hr
  have har' : specialArity σ' g.c' = some (cv'.numParams + cv'.numFields) := by simp [specialArity, h2.decl']
  have hty := (ht.typed_spine har').ctor_args S h2.decl'
  obtain ⟨pv, xv, rfl, ih1, ih2⟩ := forall₂_append_split ih
  obtain ⟨w1, hw1, hp⟩ := sim_params H hkd HS.params ih1 fun q hq => hty q (by simp [hq])
  obtain ⟨w2, hw2, hr2⟩ := sim_args HS.args ih2 fun q hq => hty q (by simp [hq])
  have hev := List.rel_append hw1 hw2
  have hl1 := HS.args.length_eq
  have hl2 := HS.len
  have hl3 := HS.len'
  have hl4 := h2.n
  have hl5 := h2.n'
  have hl6 := h2.fields
  rw [List.length_append] at hl
  refine ⟨mkAppN (.const g.c' us') (w1 ++ w2).toArray, .ctor h2.decl' (fun hu h => hn hu (h2.nat.2 h)) (by rw [List.length_append]; omega) hev.length_eq
    (fun i a v h1 h2 => forall₂_idx hev h1 h2), ?_⟩
  exact HSpine.rel ⟨HS.mem, HS.lv, by rw [← ih1.length_eq]; exact hl2, by rw [← hw1.length_eq]; exact hl3, hp, hr2⟩

/-- **The value of a constructor**, on the side of `p'`: a constructor with the same position and corresponding fields. -/
theorem ctorValue_corr (H : TabOK u T σ σ') {V : Lean.Expr → Prop} {Ty : Name} {m m' : Lean.Expr} {i : Nat} {fs : List Lean.Expr} (hcv : CtorValue σ Ty m i fs)
    (hr : NCorr T V m m') : ∃ c' us' cv' qs fs', findDecl σ'.decls c' = some (.ctorInfo cv') ∧ m' = mkAppN (.const c' us') (qs ++ fs').toArray ∧
      (qs ++ fs').length = cv'.numParams + cv'.numFields ∧ CtorValue σ' cv'.induct m' i fs' ∧ List.Forall₂ (NCorr T V) fs fs' := by
  obtain ⟨c, us, cv, ps₀, hc, -, hi, hps, hfs, rfl⟩ := hcv
  obtain ⟨g, us', ps, qs, xs, bs, cv', HS, rfl, h1, rfl, hkd, h2⟩ := ctor_pair H hc hr
  obtain ⟨rfl, rfl⟩ := List.append_inj h1 (by rw [hps, HS.len, h2.n])
  have hl1 := HS.args.length_eq
  have hl3 := HS.len'
  have hl5 := h2.n'
  have hl6 := h2.fields
  exact ⟨g.c', us', cv', qs, bs, h2.decl', rfl, by rw [List.length_append]; omega,
    ⟨g.c', us', cv', qs, h2.decl', rfl, by rw [← h2.cidx, hi], by omega, by omega, rfl⟩, HS.args⟩

/-! ## `casesOn` -/

/-- The part of a list after the arguments of the head. -/
theorem getElem?_after {α : Type} {ps as : List α} {n j : Nat} {x : α} (hl : ps.length = n) (h : (ps ++ as)[n + j]? = some x) : as[j]? = some x := by
  rw [List.getElem?_append_right (by omega)] at h
  rwa [show n + j - ps.length = j by omega] at h

theorem getElem?_after' {α : Type} {ps as : List α} {n j : Nat} {x : α} (hl : ps.length = n) (h : as[j]? = some x) : (ps ++ as)[n + j]? = some x := by
  rw [List.getElem?_append_right (by omega), show n + j - ps.length = j by omega]; exact h

/-- **The arguments of a `casesOn` from the major premise on correspond.** -/
theorem cases_arg {V : Lean.Expr → Prop} {g : Head} {us us' : List Level} {ps qs as bs : List Lean.Expr} (HS : HSpine T V g us us' ps qs as bs)
    {j : Nat} {x : Lean.Expr} (h : (ps ++ as)[g.n + j]? = some x) : ∃ y, (qs ++ bs)[g.n' + j]? = some y ∧ NCorr T V x y := by
  obtain ⟨y, hy, hr⟩ := CasesWhred.forall₂_getElem? HS.args (getElem?_after HS.len h)
  exact ⟨y, getElem?_after' HS.len' hy, hr⟩

theorem cases_len {V : Lean.Expr → Prop} {g : Head} {us us' : List Level} {ps qs as bs : List Lean.Expr} (HS : HSpine T V g us us' ps qs as bs)
    {iv iv' : InductiveVal} {ci' : ConstantInfo} (h : CasesOK u σ σ' g iv iv' ci') (hl : (ps ++ as).length = casesArity iv) :
    (qs ++ bs).length = casesArity iv' := by
  have h1 := HS.args.length_eq
  have h2 := HS.len
  have h3 := HS.len'
  have h4 := h.n
  have h5 := h.n'
  have h6 := h.ctors
  simp only [casesArity, List.length_append] at hl ⊢
  omega

/-- **`casesOn` at a constructor.** The typing of `p'` says that the constructor belongs to the type of the `casesOn` of `p'`. -/
theorem sim_casesIota (H : TabOK u T σ σ') (S : Tgt u E B P lps σ') {c : Name} {us : List Level} {iv : InductiveVal} {as fs : List Lean.Expr}
    {m mv alt v : Lean.Expr} {i : Nat} (hc : σ.casesOn? c = some iv) (hl : as.length = casesArity iv) (hm : as[casesMajor iv]? = some m)
    (ihm : 𝓢 m mv) (hcv : CtorValue σ iv.name mv i fs) (ha : as[casesMajor iv + 1 + i]? = some alt) (ih : 𝓢 (mkAppN alt fs.toArray) v) :
    𝓢 (mkAppN (.const c us) as.toArray) v := by
  intro t ht hr
  obtain ⟨g, us', ps, qs, xs, bs, iv', ci', HS, rfl, rfl, rfl, hkd, h2⟩ := cases_pair H hc hr
  have ht' := ht.typed_spine (SimCases.specialArity_casesOn h2.cases')
  have hty := ht'.cases_args S h2.cases'
  rw [← h2.n] at hm ha
  rw [Nat.add_assoc] at ha
  obtain ⟨m', hm', hrm⟩ := cases_arg (j := 0) HS hm
  obtain ⟨alt', ha', hra⟩ := cases_arg HS ha
  rw [h2.n'] at hm' ha'
  rw [← Nat.add_assoc] at ha'
  obtain ⟨mv', hmv', hrv⟩ := ihm m' (.inl (hty _ (List.mem_of_getElem? hm'))) hrm
  obtain ⟨c₁, us₁, cv₁, qs₁, fs', hc₁, rfl, hl₁, hcv', hF⟩ := ctorValue_corr H hcv hrv
  have hl' := cases_len HS h2 hl
  rw [typed_casesOn_ctor S ht' h2.cases' hl' hm' hmv' hc₁ hl₁] at hcv'
  obtain ⟨w, hw, hrw⟩ := ih _ (.inl (ht'.casesIota S h2.cases' hl' hm' hmv' hcv' ha')) (NCorr.apps hF hra)
  exact ⟨w, .casesIota h2.cases' hl' hm' hmv' hcv' ha' hw, hrw⟩

theorem sim_casesLitZero (H : TabOK u T σ σ') (S : Tgt u E B P lps σ') {c : Name} {us : List Level} {iv : InductiveVal} {as : List Lean.Expr}
    {m alt v : Lean.Expr} (hc : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hl : as.length = casesArity iv) (hm : as[casesMajor iv]? = some m)
    (ihm : 𝓢 m (.lit (.natVal 0))) (ha : as[casesMajor iv + 1]? = some alt) (ih : 𝓢 alt v) : 𝓢 (mkAppN (.const c us) as.toArray) v := by
  intro t ht hr
  obtain ⟨g, us', ps, qs, xs, bs, iv', ci', HS, rfl, rfl, rfl, hkd, h2⟩ := cases_pair H hc hr
  have ht' := ht.typed_spine (SimCases.specialArity_casesOn h2.cases')
  have hty := ht'.cases_args S h2.cases'
  rw [← h2.n] at hm ha
  obtain ⟨m', hm', hrm⟩ := cases_arg (j := 0) HS hm
  obtain ⟨alt', ha', hra⟩ := cases_arg HS ha
  rw [h2.n'] at hm' ha'
  obtain ⟨mv', hmv', hrv⟩ := ihm m' (.inl (hty _ (List.mem_of_getElem? hm'))) hrm
  rw [hrv.lit_inv] at hmv'
  obtain ⟨w, hw, hrw⟩ := ih _ (.inl (hty _ (List.mem_of_getElem? ha'))) hra
  exact ⟨w, .casesLitZero h2.cases' (h2.nat.1 hnat) (cases_len HS h2 hl) hm' hmv' ha' hw, hrw⟩

theorem sim_casesLitSucc (H : TabOK u T σ σ') (S : Tgt u E B P lps σ') {c : Name} {us : List Level} {iv : InductiveVal} {as : List Lean.Expr}
    {m alt v : Lean.Expr} {k : Nat} (hc : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hl : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m) (ihm : 𝓢 m (.lit (.natVal (k + 1)))) (ha : as[casesMajor iv + 2]? = some alt)
    (ih : 𝓢 (.app alt (.lit (.natVal k))) v) : 𝓢 (mkAppN (.const c us) as.toArray) v := by
  intro t ht hr
  obtain ⟨g, us', ps, qs, xs, bs, iv', ci', HS, rfl, rfl, rfl, hkd, h2⟩ := cases_pair H hc hr
  have ht' := ht.typed_spine (SimCases.specialArity_casesOn h2.cases')
  have hty := ht'.cases_args S h2.cases'
  rw [← h2.n] at hm ha
  obtain ⟨m', hm', hrm⟩ := cases_arg (j := 0) HS hm
  obtain ⟨alt', ha', hra⟩ := cases_arg HS ha
  rw [h2.n'] at hm' ha'
  obtain ⟨mv', hmv', hrv⟩ := ihm m' (.inl (hty _ (List.mem_of_getElem? hm'))) hrm
  rw [hrv.lit_inv] at hmv'
  have hl' := cases_len HS h2 hl
  have hn' := h2.nat.1 hnat
  have ht₁ := ht'.casesLit S h2.cases' hn' hl' hm' (k := k + 1) (by rw [show min (k + 1) 1 = 1 by omega]; exact ha') hmv'
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ht₁
  obtain ⟨w, hw, hrw⟩ := ih _ (.inl ht₁) (.app hra (.lit k))
  exact ⟨w, .casesLitSucc h2.cases' hn' hl' hm' hmv' ha' hw, hrw⟩

/-- **`casesOn` of a type like `PUnit` at a neutral proof does not occur**: the check excludes `casesOn` of such a type at a level that may be zero. -/
theorem sim_casesProof (H : TabOK u T σ σ') {c cn : Name} {us : List Level} {iv : InductiveVal} {cv : ConstructorVal} {as : List Lean.Expr} {l : Level}
    {v : Lean.Expr} (hc : σ.casesOn? c = some iv) (hs : casesSortLevel iv us = some l) (hz : EvidentZero l = true) (h1 : iv.ctors = [cn])
    (h2 : findDecl σ.decls cn = some (.ctorInfo cv)) (h3 : cv.numFields = 0) : 𝓢 (mkAppN (.const c us) as.toArray) v := by
  intro t _ hr
  exfalso
  obtain ⟨g, us', ps, qs, xs, bs, iv', ci', HS, rfl, rfl, rfl, hkd, h4⟩ := cases_pair H hc hr
  have h5 := H.casesLv g us us' iv l hkd hc HS.lv (by simp [oneNoField, h1, h2, h3]) hs
  rw [SimInd.isNeverZero_of_evidentZero hz] at h5; cases h5

/-! ## Recursors -/

/-- A value of a type other than `Nat` is its own constructor form. -/
theorem natLitCtor_self {c Ty : Name} {rv : RecursorVal} {iv : InductiveVal} {cvs : List ConstructorVal} {motives : List (List Name)}
    {minors : List RecMinor} (h1 : RecOne σ c rv Ty iv cvs motives minors) {m : Lean.Expr} {i : Nat} {fs : List Lean.Expr}
    (hcv : CtorValue σ Ty (natLitCtor m) i fs) : natLitCtor m = m := by
  rcases natLitCtor_cases m with ⟨k, rfl⟩ | h
  · exfalso
    cases k with
    | zero =>
      obtain ⟨cv, _, hC, hi, -⟩ := ctorValue_spine (c := ``Nat.zero) (us := List.nil) (as := List.nil) hcv rfl
      exact h1.ne (hi.symm.trans (h1.zero cv hC))
    | succ k =>
      obtain ⟨cv, _, hC, hi, -⟩ := ctorValue_spine (c := ``Nat.succ) (us := List.nil) (as := [.lit (.natVal k)]) hcv rfl
      exact h1.ne (hi.symm.trans (h1.succ cv hC))
  · exact h

/-- **A recursor at a constructor**, for an inductive type without recursive fields: no induction hypothesis occurs. -/
theorem sim_recIota (H : TabOK u T σ σ') (S : Tgt u E B P lps σ') {c Ty : Name} {us : List Level} {rv : RecursorVal}
    {ps ms mins mvs fs : List Lean.Expr} {maj mj mk v : Lean.Expr} {k : Nat} (hc : findDecl σ.decls c = some (.recInfo rv)) (hall : rv.all = [Ty])
    (hps : ps.length = rv.numParams) (hms : ms.length = rv.numMotives) (hmins : mins.length = rv.numMinors) (ihm : List.Forall₂ 𝓢 mins mvs)
    (ihj : 𝓢 maj mj) (hcv : CtorValue σ Ty (natLitCtor mj) k fs) (hmk : mvs[k]? = some mk) (ih : 𝓢 (mkAppN mk fs.toArray) v) :
    𝓢 (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v := by
  intro t ht hr
  obtain ⟨g, us', ps₀, qs, xs, bs, rv', HS, rfl, h1, rfl, hkd, h2⟩ := rec_pair H hc hr
  obtain ⟨Ty₀, iv, cvs, motives, minors, h3⟩ := h2.one
  obtain ⟨Ty', iv', cvs', motives', minors', h4⟩ := h2.one'
  have := h3.all
  rw [hall] at this; cases this
  rw [natLitCtor_self h3 hcv] at hcv
  have ht' := ht.typed_spine (σ := σ') (ar := rv'.numParams + rv'.numMotives + rv'.numMinors + rv'.numIndices + 1) (by simp [specialArity, h2.decl'])
  rw [List.append_assoc] at h1
  obtain ⟨rfl, rfl⟩ := List.append_inj h1 (by rw [List.length_append, hps, hms, HS.len, h2.n])
  obtain ⟨mins', b₁, rfl, hF1, hF2⟩ := forall₂_append_split HS.args
  obtain ⟨maj', rfl, hj⟩ : ∃ maj', b₁ = [maj'] ∧ NCorr T 𝓥 maj maj' := by
    cases hF2 with
    | cons h hn => cases hn; exact ⟨_, rfl, h⟩
  rw [← List.append_assoc] at ht'
  have hq := HS.len'.trans h2.n'
  have hm' : mins'.length = rv'.numMinors := by rw [← hF1.length_eq, hmins, h2.minors]
  obtain ⟨hty, htj, hind⟩ := ht'.rec_parts S h2.decl' h4 hq hm'
  obtain ⟨mj', hmj', hrj⟩ := ihj maj' (.inl htj) hj
  obtain ⟨c₁, us₁, cv₁, qs₁, fs', hc₁, rfl, hl₁, hcv', hF⟩ := ctorValue_corr H hcv hrj
  rw [hind _ _ _ _ hmj' hc₁ hl₁] at hcv'
  obtain ⟨ws, hws, hrs⟩ := sim_args hF1 ihm hty
  obtain ⟨mk', hmk', hrk⟩ := CasesWhred.forall₂_getElem? hrs hmk
  have hk : k < mins'.length := by rw [hws.length_eq]; exact (List.getElem?_eq_some_iff.1 hmk').1
  obtain ⟨-, -, hnm, hmin⟩ := RecWhred.rec_minors S.env S.sub h2.decl' h4.all h4.name h4.blk h4.ni h4.shape
  obtain ⟨mi, hmi, -⟩ := hmin k _ (List.getElem?_eq_getElem (by rw [← hnm, ← hm']; exact hk))
  have hih := h4.ihs mi (List.mem_of_getElem? hmi)
  obtain ⟨ps', ms', rfl, hps', hms'⟩ : ∃ ps' ms', qs = ps' ++ ms' ∧ ps'.length = rv'.numParams ∧ ms'.length = rv'.numMotives :=
    ⟨qs.take rv'.numParams, qs.drop rv'.numParams, (List.take_append_drop _ _).symm, by rw [List.length_take]; omega, by rw [List.length_drop]; omega⟩
  have hev : ∀ (i : Nat) m mv, mins'[i]? = some m → ws[i]? = some mv → SrcEvalX u σ' 𝓒 m mv := fun i m mv h1 h2 => forall₂_idx hws h1 h2
  have ht₁ := ht'.recIota S h2.decl' h4 hps' hms' hm' hws.length_eq hev hmj' hcv' hmi hmk'
  obtain ⟨w, hw, hrw⟩ := ih _ (.inl ht₁) (NCorr.apps hF hrk)
  refine ⟨w, ?_, hrw⟩
  rw [← List.append_assoc]
  refine .recIota (rfs := List.nil) (ihvs := List.nil) h2.decl' h4.all h4.name h4.blk h4.ni h4.shape (fun mi hmi x hx => by rw [h4.ihs mi hmi] at hx; cases hx)
    hps' hms' hm' hws.length_eq hev (fun i m mi _ h hne => absurd (by simp [h4.ihs mi (List.mem_of_getElem? h)]) hne) hmj' (k := k) ?_ hmi hmk'
    (by rw [hih]; rfl) rfl (fun i f w h1 _ => by simp at h1) (by rw [List.append_nil]; exact hw)
  rcases natLitCtor_cases (mkAppN (.const c₁ us₁) (qs₁ ++ fs').toArray) with ⟨n, h⟩ | h
  · exact absurd h.symm (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  · rw [h]; exact hcv'

/-- What the source knows of a recursor that corresponds to one: its type is the only one of its block, and no minor premise has an induction
hypothesis. -/
theorem rec_one (H : TabOK u T σ σ') {V : Lean.Expr → Prop} {c : Name} {us : List Level} {rv : RecursorVal} {xs : List Lean.Expr} {b : Lean.Expr}
    (hc : findDecl σ.decls c = some (.recInfo rv)) (h : NCorr T V (mkAppN (.const c us) xs.toArray) b) :
    ∃ Ty iv cvs motives minors, RecOne σ c rv Ty iv cvs motives minors := by
  obtain ⟨g, _, _, _, _, _, _, _, rfl, -, -, -, h2⟩ := rec_pair H hc h
  exact h2.one

/-! ## Projections -/

theorem sim_proj (H : TabOK u T σ σ') (S : Tgt u E B P lps σ') {Sn : Name} {i : Nat} {e m a : Lean.Expr} {fs : List Lean.Expr}
    (ih : 𝓢 e m) (hcv : CtorValue σ Sn m 0 fs) (hf : fs[i]? = some a) : 𝓢 (.proj Sn i e) a := by
  intro t ht hr
  obtain ⟨S', e', rfl, hSS, he⟩ := hr.proj_inv
  have ht' : Typed E B lps (.proj S' i e') := ht.typed fun c us h => by cases h
  obtain ⟨m', hm', hrm⟩ := ih e' (.inl ht'.proj_major) he
  obtain ⟨c₁, us₁, cv₁, qs₁, fs', hc₁, rfl, hl₁, hcv', hF⟩ := ctorValue_corr H hcv hrm
  rw [typed_proj_ctor S ht' hm' hc₁ hl₁] at hcv'
  obtain ⟨a', ha', hra⟩ := CasesWhred.forall₂_getElem? hF hf
  exact ⟨a', .proj hm' hcv' ha', hra⟩

theorem sim_projProp (H : TabOK u T σ σ') {Sn : Name} {i : Nat} {e m : Lean.Expr} (hS : σ.propInd Sn = true) (ih : 𝓢 e m)
    (hm : AtomSpine σ m ∨ PropProj σ m) : 𝓢 (.proj Sn i e) (.proj Sn i m) := by
  intro t ht hr
  obtain ⟨S', e', rfl, hSS, he⟩ := hr.proj_inv
  have ht' : Typed E B lps (.proj S' i e') := ht.typed fun c us h => by cases h
  obtain ⟨m', hm', hrm⟩ := ih e' (.inl ht'.proj_major) he
  exact ⟨.proj S' i m', .projProp (H.projs _ _ hSS hS) hm' (hm.imp (atomSpine_corr H hrm) fun h => propProj_corr H h hrm), .proj i hSS hrm⟩

/-! ## The other rules -/

theorem sim_zeta (S : Tgt u E B P lps σ') {n : Name} {Ty val val' b v : Lean.Expr} {nd : Bool} (ihv : 𝓢 val val')
    (ihb : 𝓢 (b.instantiate1' val') v) : 𝓢 (.letE n Ty val b nd) v := by
  intro t ht hr
  obtain ⟨x', t', v', b', nd', rfl, h1, h2⟩ := hr.letE_inv
  have ht' : Typed E B lps (.letE x' t' v' b' nd') := ht.typed fun c us h => by cases h
  obtain ⟨z, hz, hrz⟩ := ihv v' (.inl ht'.letE_val) h1
  obtain ⟨w, hw, hrw⟩ := ihb _ (.inl (ht'.zeta S hz)) (h2.inst closing_Vl hrz (vl_of S ht'.letE_val hz) 0)
  exact ⟨w, .zeta hz hw, hrw⟩

theorem sim_mdata {d : MData} {e v : Lean.Expr} (ih : 𝓢 e v) : 𝓢 (.mdata d e) v := by
  intro t ht hr
  obtain ⟨d', e', rfl, he⟩ := hr.mdata_inv
  obtain ⟨w, hw, hrw⟩ := ih e' (.inl (ht.typed fun c us h => by cases h).mdata) he
  exact ⟨w, .mdata hw, hrw⟩

theorem sim_lit (k : Nat) : 𝓢 (.lit (.natVal k)) (.lit (.natVal k)) := by
  intro t _ hr
  rw [hr.lit_inv]; exact ⟨_, .lit, .lit k⟩

theorem sim_atom {e : Lean.Expr} (h : SrcAtom e) : 𝓢 e e := fun _ _ hr => ⟨_, .atom (hr.atom_inv h), hr⟩

/-- A constructor of `Nat` corresponds to itself. -/
theorem nat_pair (H : TabOK u T σ σ') {V : Lean.Expr → Prop} {c : Name} (hc : isNatCtor c = true) {us : List Level} {xs : List Lean.Expr} {b : Lean.Expr}
    (hN : NatDecl σ') (h : NCorr T V (mkAppN (.const c us) xs.toArray) b) :
    ∃ us' bs, List.Forall₂ (NCorr T V) xs bs ∧ b = mkAppN (.const c us') bs.toArray := by
  have h0 : T.at₀ c = false := by
    cases h0 : T.at₀ c with
    | false => rfl
    | true => rw [(H.at₀ c h0).2.2] at hc; cases hc
  obtain ⟨g, us', ps, qs, as, bs, HS, rfl, rfl, rfl⟩ := h.spine_left h0
  cases hkd : g.k with
  | con => rw [(H.con g HS.mem hkd).nat] at hc; cases hc
  | op =>
    obtain ⟨o, ho⟩ := (H.op g HS.mem hkd).op
    simp only [isNatCtor, Bool.or_eq_true, beq_iff_eq] at hc
    have ho := (kop_some ho).2
    rcases hc with hc | hc <;> rw [hc] at ho <;> cases ho
  | cases => obtain ⟨_, _, _, h2⟩ := H.cases g HS.mem hkd; rw [h2.natc] at hc; cases hc
  | recr => obtain ⟨_, _, h2⟩ := H.recr g HS.mem hkd; rw [h2.natc] at hc; cases hc
  | ctor =>
    obtain ⟨cv, cv', h2⟩ := H.ctor g HS.mem hkd
    obtain rfl := List.eq_nil_of_length_eq_zero (HS.len.trans (h2.natn hc))
    have h3 : g.c' = g.c ∧ cv'.numParams = 0 := by
      have hd := h2.decl'
      simp only [isNatCtor, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with hc | hc
      · have h4 := h2.zero.1 hc
        obtain ⟨cz, hz, -, -, hp, -⟩ := hN.1
        rw [h4, hz] at hd; cases hd
        exact ⟨h4.trans hc.symm, hp⟩
      · have h4 := h2.succ.1 hc
        obtain ⟨cz, hz, -, -, hp, -⟩ := hN.2
        rw [h4, hz] at hd; cases hd
        exact ⟨h4.trans hc.symm, hp⟩
    obtain rfl := List.eq_nil_of_length_eq_zero (HS.len'.trans (h2.n'.trans h3.2))
    exact ⟨us', bs, HS.args, by rw [h3.1]; rfl⟩

theorem sim_natZero (H : TabOK u T σ σ') (S : Tgt u E B P lps σ') (hu : u = false) {us : List Level} : 𝓢 (.const ``Nat.zero us) (.lit (.natVal 0)) := by
  intro t _ hr
  obtain ⟨us', bs, h1, rfl⟩ := nat_pair H (c := ``Nat.zero) (xs := List.nil) rfl (S.natDecl hu) (by rw [mkAppN_nil']; exact hr)
  cases h1
  rw [mkAppN_nil']
  exact ⟨_, .natZero hu, .lit 0⟩

theorem sim_natSucc (H : TabOK u T σ σ') (S : Tgt u E B P lps σ') (hu : u = false) {us : List Level} {a : Lean.Expr} {k : Nat} (ih : 𝓢 a (.lit (.natVal k))) :
    𝓢 (.app (.const ``Nat.succ us) a) (.lit (.natVal (k + 1))) := by
  intro t ht hr
  obtain ⟨us', bs, h1, rfl⟩ := nat_pair H (c := ``Nat.succ) (xs := [a]) rfl (S.natDecl hu) hr
  cases h1 with
  | @cons _ a' _ _ ha h1 =>
    cases h1
    obtain ⟨cs, hs, -, -, -, -⟩ := (S.natDecl hu).2
    have ht' := ht.typed_spine (ar := cs.numParams + cs.numFields) (by simp [specialArity, hs])
    obtain ⟨w, hw, hrw⟩ := ih a' (.inl (ht'.ctor_args S hs a' (by simp))) ha
    rw [hrw.lit_inv] at hw
    exact ⟨_, .natSucc hu hw, .lit _⟩

/-! ## The theorem -/

/-- **A run of the source gives a run of the translated program.** -/
theorem srcEval_corr (H : TabOK u T σ σ') (S : Tgt u E B P lps σ') (hC : ∀ a b, C a b → ConvAt T 𝓥 σ' 𝓒 a b) {a v : Lean.Expr}
    (hev : SrcEvalX u σ C a v) : 𝓢 a v := by
  induction hev with
  | beta hns hf ha hb ihf iha ihb => exact sim_beta H S hns hf ha hb ihf iha ihb
  | zeta _ _ ihv ihb => exact sim_zeta S ihv ihb
  | delta hk hu _ ih => exact sim_delta H S hk hu ih
  | deltaRec hk hd hdef hcs hat hax hrp hpos hl hlv _ hconv _ ihs ih =>
    exact sim_deltaRec H S hC hk (recBody?_spec.2 ⟨hd, hrp, hdef, hcs, hat, hax, hpos⟩) hl (CasesWhred.forall₂_of_getElem? hlv ihs) hconv ih
  | constAtom h => exact sim_constAtom H h
  | eta h => exact sim_eta H h
  | ctor hc hn hl hlv _ ih => exact sim_ctor H S hc hn hl (CasesWhred.forall₂_of_getElem? hlv ih)
  | casesIota hc hl hm _ hcv ha _ ihm ih => exact sim_casesIota H S hc hl hm ihm hcv ha ih
  | casesLitZero hc hn hl hm _ ha _ ihm ih => exact sim_casesLitZero H S hc hn hl hm ihm ha ih
  | casesLitSucc hc hn hl hm _ ha _ ihm ih => exact sim_casesLitSucc H S hc hn hl hm ihm ha ih
  | casesProof hc _ _ _ _ hs hz h1 h2 h3 => exact sim_casesProof H hc hs hz h1 h2 h3
  | quotMk hc hk => exact fun _ _ hr => (no_pair H hc (by simp [specialArity, hc, hk, quotEvalArity]) (by simp) (by simp) (by simp) hr).elim
  | quotLift hc hk => exact fun _ _ hr => (no_pair H hc (by simp [specialArity, hc, hk, quotEvalArity]) (by simp) (by simp) (by simp) hr).elim
  | recIota hc hall _ hblk _ hshape _ hps hms hmins hlm _ _ _ hcv hmi hmk hrfs hrl _ _ ihm ihj _ ih =>
    intro t ht hr
    obtain ⟨_, _, _, _, _, h1⟩ := rec_one H hc hr
    rw [h1.blk] at hblk; cases hblk
    rw [h1.shape] at hshape; cases hshape
    rw [h1.ihs _ (List.mem_of_getElem? hmi)] at hrfs; cases hrfs
    obtain rfl := List.eq_nil_of_length_eq_zero hrl.symm
    rw [List.append_nil] at ih
    exact sim_recIota H S hc hall hps hms hmins (CasesWhred.forall₂_of_getElem? hlm ihm) ihj hcv hmk ih t ht hr
  | recIotaMut hc hT _ hblk _ _ hj hshape _ _ _ _ hps hms hmins hlm _ _ hcv hmi hmk hrfs hrl _ _ ihm ihj _ ih =>
    intro t ht hr
    obtain ⟨Ty, _, _, _, _, h1⟩ := rec_one H hc hr
    rw [h1.blk] at hblk; cases hblk
    rw [h1.shape] at hshape; cases hshape
    rw [h1.ihs _ (List.mem_of_getElem? hmi)] at hrfs; cases hrfs
    obtain rfl := List.eq_nil_of_length_eq_zero hrl.symm
    rw [List.append_nil] at ih
    rw [h1.all, List.mem_singleton] at hT; subst hT
    rw [h1.all] at hj
    simp only [List.idxOf?_cons, BEq.rfl, ↓reduceIte, Option.some.injEq] at hj
    subst hj
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add] at hmk
    exact sim_recIota H S hc h1.all hps hms hmins (CasesWhred.forall₂_of_getElem? hlm ihm) ihj hcv hmk ih t ht hr
  | recIotaNested hc _ _ hnn hnm =>
    intro t ht hr
    obtain ⟨_, _, _, _, _, h1⟩ := rec_one H hc hr
    rw [h1.nm, h1.all, List.length_singleton] at hnm
    omega
  | recProof _ hc _ _ _ _ _ hni =>
    intro t ht hr
    obtain ⟨_, _, _, _, _, h1⟩ := rec_one H hc hr
    exact absurd h1.ni hni
  | proj _ hcv hf ih => exact sim_proj H S ih hcv hf
  | projProp hS _ hm ih => exact sim_projProp H hS ih hm
  | lit => exact sim_lit _
  | appCong hns hkf hf hb ha ihf iha => exact sim_appCong H S hns hkf hf hb ha ihf iha
  | mdata _ ih => exact sim_mdata ih
  | atom h => exact sim_atom h
  | kernelConst hk => exact sim_kernelConst H hk
  | kernelOp hk hl hlx _ hres ih => exact sim_kernelOp H S hk hl hlx ih hres
  | natZero hu => exact sim_natZero H S hu
  | natSucc hu _ ih => exact sim_natSucc H S hu ih
  | kernelOpApp hns hk har hf ha hres ihf iha => exact sim_kernelOpApp H S hns hk har hf ha hres ihf iha

end Middle.NestFront
