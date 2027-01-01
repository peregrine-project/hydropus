import LcnfProof.Sim.AdequacyScope

/-!
# Substitution of the heads in `TrCode`

`TrCode.substHeads`: a substitution `σ` that fixes every variable of the code and maps the other
variables to closed terms without free variables carries a translation `TrCodeX Γ₁ Xc c t` to a
translation `TrCodeX Γ₂ Xc c (subst σ t)`, when it carries the heads of `Γ₁` to heads of `Γ₂`. For a
recursive component, the translation of a member's code has the variables of `addFix` as the
heads of the members; substituting the members `fix defs j` for them gives the translation that
`FixMember` asks for.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Sim.Adequacy

def argVarsAll (p : FVarId → Bool) : Arg .pure → Bool
  | .fvar x => p x
  | _ => true

def letVarsAll (p : FVarId → Bool) : LetValue .pure → Bool
  | .proj _ _ x _ => p x
  | .const _ _ args _ => args.all (argVarsAll p)
  | .fvar f args => p f && args.all (argVarsAll p)
  | _ => true

/-- Every variable of the code, bound or used, satisfies `p`. -/
def varsAll (p : FVarId → Bool) : Code .pure → Bool
  | .let d k => p d.fvarId && letVarsAll p d.value && varsAll p k
  | .fun d k _ => p d.fvarId && (funParams d).all p && varsAll p d.value && varsAll p k
  | .jp d k => p d.fvarId && (funParams d).all p && varsAll p d.value && varsAll p k
  | .jmp j args => p j && args.all (argVarsAll p)
  | .cases c => p c.discr && c.alts.attach.all fun ⟨alt, _⟩ =>
      ((altParts alt).1.toList.map (·.fvarId)).all p && varsAll p (altParts alt).2
  | .return x => p x
  | _ => true
termination_by c => sizeOf c
decreasing_by all_goals lcnf_decreasing

/-- The substitution fixes the variables that satisfy `p`, and maps every variable to a closed
term without free variables or to itself. -/
structure SubstOk (σ : FVarId → LBTerm) (p : FVarId → Bool) : Prop where
  fix : ∀ x, p x = true → σ x = .fvar x
  img : ∀ z, σ z = .fvar z ∨ (closedn 0 (σ z) = true ∧ NoFV (σ z))

theorem SubstOk.closed {σ p} (h : SubstOk σ p) (z : FVarId) : closedn 0 (σ z) = true := by
  rcases h.img z with h | h
  · rw [h]; rfl
  · exact h.1

theorem SubstOk.subst_toBvar {σ p} (h : SubstOk σ p) {x : FVarId} (hx : p x = true) (k : Nat)
    (t : LBTerm) : subst σ (toBvar x k t) = toBvar x k (subst σ t) := by
  rw [Sim.subst_toBvar σ x (fun z hz => ?_) t k]
  · congr 1
    apply subst_congr
    intro z
    simp only [upd]
    split
    · rename_i hxz
      rw [(fvarId_beq_iff _ _).mp hxz] at hx ⊢
      exact (h.fix _ hx).symm
    · rfl
  · rcases h.img z with h' | h'
    · rw [h', hasFVar]
      cases hxz : (x == z)
      · rfl
      · exact absurd ((fvarId_beq_iff _ _).mp hxz).symm hz
    · exact h'.2 x

theorem argT_subst {σ p} (h : SubstOk σ p) {a : Arg .pure} (ha : argVarsAll p a = true) :
    subst σ (argT a) = argT a := by
  cases a with
  | fvar x => exact h.fix x ha
  | _ => rfl

theorem argsT_subst {σ p} (h : SubstOk σ p) {args : Array (Arg .pure)}
    (ha : args.all (argVarsAll p) = true) : (argsT args).map (subst σ) = argsT args := by
  simp only [argsT, List.map_map]
  apply List.map_congr_left
  intro a hm
  exact argT_subst h (Array.all_eq_true_iff_forall_mem.mp ha a (by simpa using hm))

theorem TrLet.substHeads {Γ₁ Γ₂ : Ctx} {Xc : Name → Prop} (hF : Γ₂.F = Γ₁.F) {σ p} (h : SubstOk σ p)
    (hH : ∀ n t, Γ₁.H n t → Γ₂.H n (subst σ t)) (hC : ∀ c, Γ₁.C c → Γ₂.C c) {v : LetValue .pure} {t : LBTerm}
    (ht : TrLetX Γ₁ Xc v t) (hv : letVarsAll p v = true) : TrLetX Γ₂ Xc v (subst σ t) := by
  cases ht with
  | natLit hn =>
    refine .natLit ?_
    clear hv
    induction hn with
    | small hn => rw [subst_natTerm]; exact .small hn
    | split ha hs _ ih =>
      simp only [subst, subst_natTerm]
      exact .split (hH _ _ ha) (hH _ _ hs) ih
  | strLit => exact .strLit
  | erased => exact .erased
  | proj hi hc htab hj =>
    simp only [subst]
    rw [h.fix _ (by simpa [letVarsAll] using hv)]
    exact .proj (hF ▸ hi) hc (hF ▸ htab) hj
  | ctor hz hs htab hc =>
    rw [subst_mkApps, argsT_subst h (by simpa [letVarsAll] using hv)]
    exact .ctor hz hs (hF ▸ htab) (hC _ hc)
  | ctorX hz hs htab hc hx =>
    rw [subst_mkApps, argsT_subst h (by simpa [letVarsAll] using hv)]
    exact .ctorX hz hs (hF ▸ htab) (hC _ hc) hx
  | zero => exact .zero
  | succ hh =>
    simp only [subst]
    rw [argT_subst h (by simpa [letVarsAll, argVarsAll] using hv)]
    exact .succ (hH _ _ hh)
  | global hnc hns hh =>
    rw [subst_mkApps, argsT_subst h (by simpa [letVarsAll] using hv)]
    exact .global (fun ci hc => hnc ci (hF ▸ hc)) hns (hH _ _ hh)
  | fvar =>
    simp only [letVarsAll, Bool.and_eq_true] at hv
    rw [subst_mkApps, argsT_subst h hv.2]
    simp only [subst]
    rw [h.fix _ hv.1]
    exact .fvar

theorem Lams.substHeads {σ p} (h : SubstOk σ p) {ps : List FVarId} {t u : LBTerm}
    (hl : Lams ps t u) (hps : ps.all p = true) : Lams ps (subst σ t) (subst σ u) := by
  induction hl with
  | nil => exact .nil
  | @cons ps t u q na _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hps
    simp only [subst]
    rw [h.subst_toBvar hps.1]
    exact .cons (ih hps.2)

theorem brBody_substHeads {σ p} (h : SubstOk σ p) (ps : List FVarId) (hps : ps.all p = true)
    (t : LBTerm) : subst σ (brBody ps t) = brBody ps (subst σ t) := by
  unfold brBody
  have : ps.reverse.all p = true := by simpa using hps
  generalize ps.reverse = qs at this
  suffices ∀ (qs : List FVarId), qs.all p = true → ∀ k t,
      subst σ ((qs.zipIdx k).foldl (fun b (q, i) => toBvar q i b) t) =
        (qs.zipIdx k).foldl (fun b (q, i) => toBvar q i b) (subst σ t) from this qs ‹_› 0 t
  intro qs
  induction qs with
  | nil => intro _ k t; rfl
  | cons q qs ih =>
    intro hq k t
    simp only [List.all_cons, Bool.and_eq_true] at hq
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [ih hq.2, h.subst_toBvar hq.1]

theorem boxLets_substHeads {σ p} (h : SubstOk σ p) : ∀ (ps : List FVarId), ps.all p = true →
    ∀ t, subst σ (boxLets ps t) = boxLets ps (subst σ t)
  | [], _, t => rfl
  | q :: ps, hq, t => by
    simp only [List.all_cons, Bool.and_eq_true] at hq
    simp only [boxLets, List.foldr_cons, subst]
    rw [h.subst_toBvar hq.1]
    congr 2
    exact boxLets_substHeads h ps hq.2 t

theorem substB_getElem? (σ : FVarId → LBTerm) : ∀ (brs : List (List BinderName × LBTerm)) (j : Nat),
    (substB σ brs)[j]? = (brs[j]?).map fun x => (x.1, subst σ x.2)
  | [], _ => rfl
  | (ns, b) :: brs, 0 => rfl
  | (ns, b) :: brs, j + 1 => by
    simp only [substB, List.getElem?_cons_succ]
    exact substB_getElem? σ brs j

theorem altFor_sem_mem {c : Cases .pure} {n : Name} {ps : List FVarId} {code : Code .pure}
    (h : LcnfProof.altFor c.alts.toList n = some (ps, code)) :
    ∃ a ∈ c.alts, altView a = (ps, code) := by
  have he := altFor_eq c n
  rw [h] at he
  cases hf : FromLCNF.altFor c n with
  | none => rw [hf] at he; cases he
  | some x =>
    rw [hf] at he
    simp only [Option.map_some, Option.some.injEq] at he
    exact ⟨x.1, x.2, he⟩

theorem varsAll_alt {p : FVarId → Bool} {c : Cases .pure} (hv : varsAll p (.cases c) = true)
    {n : Name} {ps : List FVarId} {code : Code .pure}
    (h : LcnfProof.altFor c.alts.toList n = some (ps, code)) :
    ps.all p = true ∧ varsAll p code = true ∧ sizeOf code < sizeOf (Code.cases c) := by
  obtain ⟨a, ha, hav⟩ := altFor_sem_mem h
  simp only [varsAll, Bool.and_eq_true] at hv
  have := Array.all_eq_true_iff_forall_mem.mp hv.2 ⟨a, ha⟩ (Array.mem_attach _ _)
  simp only [Bool.and_eq_true] at this
  simp only [altView, Prod.mk.injEq] at hav
  obtain ⟨rfl, rfl⟩ := hav
  refine ⟨this.1, this.2, ?_⟩
  have := sizeOf_alt_lt ha; simp; omega

section
variable {Γ₁ Γ₂ : Ctx} {Xc : Name → Prop} (hF : Γ₂.F = Γ₁.F) (hb : Γ₂.boolInd = Γ₁.boolInd) {σ : FVarId → LBTerm}
  {p : FVarId → Bool} (h : SubstOk σ p) (hH : ∀ n t, Γ₁.H n t → Γ₂.H n (subst σ t))
  (hC : ∀ c, Γ₁.C c → Γ₂.C c)

include hF hb h hH hC in
mutual
theorem TrCode.substHeads : ∀ {c : Code .pure} {t : LBTerm}, TrCodeX Γ₁ Xc c t → varsAll p c = true →
    TrCodeX Γ₂ Xc c (subst σ t)
  | _, _, .let_ hv hk, hvs => by
    simp only [varsAll, Bool.and_eq_true] at hvs
    simp only [subst]
    rw [h.subst_toBvar hvs.1.1]
    exact .let_ (TrLet.substHeads hF h hH hC hv hvs.1.2) (TrCode.substHeads hk hvs.2)
  | _, _, .fun_ hne hbd hl hk, hvs => by
    simp only [varsAll, Bool.and_eq_true] at hvs
    simp only [subst]
    rw [h.subst_toBvar hvs.1.1.1]
    exact .fun_ hne (TrCode.substHeads hbd hvs.1.2) (Lams.substHeads h hl hvs.1.1.2)
      (TrCode.substHeads hk hvs.2)
  | _, _, .jp hne hbd hl hk, hvs => by
    simp only [varsAll, Bool.and_eq_true] at hvs
    simp only [subst]
    rw [h.subst_toBvar hvs.1.1.1]
    exact .jp hne (TrCode.substHeads hbd hvs.1.2) (Lams.substHeads h hl hvs.1.1.2)
      (TrCode.substHeads hk hvs.2)
  | _, _, .jp0 hne hbd hk, hvs => by
    simp only [varsAll, Bool.and_eq_true] at hvs
    simp only [subst]
    rw [h.subst_toBvar hvs.1.1.1]
    exact .jp0 hne (TrCode.substHeads hbd hvs.1.2) (TrCode.substHeads hk hvs.2)
  | _, _, .jmp0, hvs => by
    simp only [varsAll, Bool.and_eq_true] at hvs
    simp only [subst]
    rw [h.fix _ hvs.1]
    exact .jmp0
  | _, _, .jmp ha, hvs => by
    simp only [varsAll, Bool.and_eq_true] at hvs
    rw [subst_mkApps, argsT_subst h hvs.2]
    simp only [subst]
    rw [h.fix _ hvs.1]
    exact .jmp ha
  | _, _, .return_, hvs => by
    simp only [varsAll] at hvs
    simp only [subst]
    rw [h.fix _ hvs]
    exact .return_
  | _, _, .unreach, _ => .unreach
  | _, _, .cases (c := c) h1 h2 h3 h4 hcl, hvs => by
    have hd : p c.discr = true := by simp only [varsAll, Bool.and_eq_true] at hvs; exact hvs.1
    simp only [subst]
    rw [h.fix _ hd]
    refine .cases h1 (hF ▸ h2) (fun c' ind' j np' nf hc ht => h3 c' ind' j np' nf (hF ▸ hc) (hF ▸ ht))
      (fun c' ind' j np' nf hc ht => ?_) (closednB_subst σ h.closed _ 0 hcl)
    rw [substB_getElem?]
    exact TrBranch.substHeads (h4 c' ind' j np' nf (hF ▸ hc) (hF ▸ ht))
      (fun ps code ha => ⟨(varsAll_alt hvs ha).1, (varsAll_alt hvs ha).2.1, trivial⟩)
  | _, _, .casesNat (c := c) h1 hbeq hsub hcf hct hz tz ts, hvs => by
    have hd : p c.discr = true := by simp only [varsAll, Bool.and_eq_true] at hvs; exact hvs.1
    simp only [subst, substB]
    rw [h.fix _ hd, ← hb]
    have tz' := TrNat.substHeads tz (fun ps code ha =>
      ⟨(varsAll_alt hvs ha).1, (varsAll_alt hvs ha).2.1, trivial⟩)
    have ts' := TrNat.substHeads ts (fun ps code ha =>
      ⟨(varsAll_alt hvs ha).1, (varsAll_alt hvs ha).2.1, trivial⟩)
    simp only [subst] at tz' ts'
    rw [h.fix _ hd] at ts'
    exact .casesNat h1 (hH _ _ hbeq) (hH _ _ hsub) (hC _ hcf) (hC _ hct) hz tz' ts'
  | _, _, .casesProp (c := c) h1 h2 h3 h4 h5 h6 hc, hvs => by
    obtain ⟨hps, hvc, -⟩ := varsAll_alt hvs h4
    rw [boxLets_substHeads h _ hps]
    exact .casesProp (hF ▸ h1) (hF ▸ h2) h3 h4 (hF ▸ h5) h6 (TrCode.substHeads hc hvc)
theorem TrBranch.substHeads : ∀ {nf : Nat} {alt : Option (List FVarId × Code .pure)}
    {ob : Option (List BinderName × LBTerm)}, TrBranchX Γ₁ Xc nf alt ob →
    (∀ ps code, alt = some (ps, code) →
      ps.all p = true ∧ varsAll p code = true ∧ True) →
    TrBranchX Γ₂ Xc nf alt (ob.map fun x => (x.1, subst σ x.2))
  | _, _, _, .none hn, _ => .none hn
  | _, _, _, .empty hn hc, hv => .empty hn (TrCode.substHeads hc (hv _ _ rfl).2.1)
  | _, _, _, .fields hn hp hne hc, hv => by
    obtain ⟨hps, hvc, -⟩ := hv _ _ rfl
    simp only [Option.map_some]
    rw [brBody_substHeads h _ hps]
    exact .fields hn hp hne (TrCode.substHeads hc hvc)
theorem TrNat.substHeads : ∀ {val : LBTerm} {alt : Option (List FVarId × Code .pure)} {t : LBTerm},
    TrNatX Γ₁ Xc val alt t →
    (∀ ps code, alt = some (ps, code) →
      ps.all p = true ∧ varsAll p code = true ∧ True) →
    TrNatX Γ₂ Xc (subst σ val) alt (subst σ t)
  | _, _, _, .none, _ => .none
  | _, _, _, .one hc, hv => by
    obtain ⟨hps, hvc, -⟩ := hv _ _ rfl
    simp only [List.all_cons, List.all_nil, Bool.and_true] at hps
    simp only [subst]
    rw [h.subst_toBvar hps]
    exact .one (TrCode.substHeads hc hvc)
  | _, _, _, .other hc, hv => .other (TrCode.substHeads hc (hv _ _ rfl).2.1)
end
end

end LcnfProof.Sim.Adequacy
