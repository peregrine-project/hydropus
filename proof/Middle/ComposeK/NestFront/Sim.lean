import Middle.ComposeK.NestFront.SimAux

/-!
# A run of the source gives a run of the translated program

`sim`: let `σ` and `σ'` be the evaluation environments of a program with nested types and of its translation, with a table `T` that has passed the check
(`TabOK`), and let `p'` be typed (`Tgt`). If `a` corresponds to `b` and `a` evaluates to `v` in the source, then `b` evaluates in `p'` to a value that
corresponds to `v`. The proof is by induction on the run of the source, with one lemma for each rule. `u` says which arithmetic the runs use, that of the
kernel or the unary one (`SrcEvalX`): the simulation is the same for the two fronts.

* Terms in the place of types (rule `ty` of the relation) are evaluated on the side of `p'` alone (`sim_ty`).
* `sim_casesIota` and `sim_proj` need the typing of `p'`: the relation does not say to which copy of a container a constructor belongs.
* The conversion of a recursive function (`deltaRec`) is a premise of the run of the source, stated for `p'` (`ConvAt`).
* The rules for quotients do not occur: the table has no pair of such constants. `casesProof` does not occur by the condition on levels.
* Of the recursors the table has those of inductive types without indices and without recursive fields (`sim_recIota`).
-/

open Lean Erasure EraseProof EraseProof.Machine AsmNat
open Pipeline.Spec

namespace Middle.NestFront

/-- **The conversion premise of the run of the source.** For each recursive function `c` of `p'` whose application to `ws` corresponds to `a`: it is
convertible in `p'` to its compiled body, applied to `ws`. -/
def ConvAt (T : Tab) (V : Lean.Expr → Prop) (σ' : EvalEnv) (C' : Lean.Expr → Lean.Expr → Prop) (a _b : Lean.Expr) : Prop :=
  ∀ (c : Name) (us : List Level) (ci : ConstantInfo) (pre : Lean.Expr) (ws : List Lean.Expr), recBody? σ' c = some (ci, pre) →
    NCorr T V a (mkAppN (.const c us) ws.toArray) →
    C' (mkAppN (.const c us) ws.toArray) (mkAppN (Pure.instLevels ci.levelParams us pre) ws.toArray)

/-- The values of `p'`: closed terms that evaluate to themselves. -/
def Vl (u : Bool) {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) (σ' : EvalEnv) (z : Lean.Expr) : Prop :=
  AbsFV.LBV 0 z ∧ SrcEvalX u σ' (SrcConv E B lps) z z

variable {T : Tab} {σ σ' : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop}
  {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo} {lps : List Name} {u : Bool}

local notation "𝓥" => Vl u E B lps σ'
local notation "𝓒" => SrcConv E B lps

theorem closing_Vl : Closing 𝓥 :=
  ⟨fun h _ _ => RelInst.lift_closed (h.1.mono (Nat.zero_le _)), fun h _ _ => RelInst.inst_closed _ (h.1.mono (Nat.zero_le _))⟩

theorem vl_of (S : Tgt u E B P lps σ') {a w : Lean.Expr} (ha : Typed E B lps a) (h : SrcEvalX u σ' 𝓒 a w) : 𝓥 w :=
  ⟨(ha.eval S h).lbv, S.final h⟩

/-- The statement of the simulation at one run of the source. -/
def SimOK (u : Bool) (T : Tab) {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) (σ' : EvalEnv) (a v : Lean.Expr) : Prop :=
  ∀ b, WT u E B lps σ' b → NCorr T (Vl u E B lps σ') a b → ∃ w, SrcEvalX u σ' (SrcConv E B lps) b w ∧ NCorr T (Vl u E B lps σ') v w

local notation "𝓢" => SimOK u T E B lps σ'

/-! ## Lists -/

theorem forall₂_idx {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') {i : Nat} {a : α} {b : β}
    (ha : l[i]? = some a) (hb : l'[i]? = some b) : R a b := by
  obtain ⟨b', h1, h2⟩ := CasesWhred.forall₂_getElem? h ha
  rw [hb] at h1; cases h1; exact h2

theorem sim_args {as vs bs : List Lean.Expr} (ha : List.Forall₂ (NCorr T 𝓥) as bs) (ih : List.Forall₂ 𝓢 as vs) (ht : ∀ b ∈ bs, Typed E B lps b) :
    ∃ ws, List.Forall₂ (SrcEvalX u σ' 𝓒) bs ws ∧ List.Forall₂ (NCorr T 𝓥) vs ws := by
  induction ha generalizing vs with
  | nil => cases ih; exact ⟨_, .nil, .nil⟩
  | cons hab _ ih₁ =>
    cases ih with
    | cons h1 h2 =>
      obtain ⟨w, hw, hr⟩ := h1 _ (.inl (ht _ (by simp))) hab
      obtain ⟨ws, hws, hrs⟩ := ih₁ h2 fun b hb => ht b (by simp [hb])
      exact ⟨w :: ws, .cons hw hws, .cons hr hrs⟩

/-- The parameters of a constructor are evaluated. -/
theorem sim_params (H : TabOK u T σ σ') {h : Head} (hk : h.k = .ctor) {ps pv qs : List Lean.Expr} (hp : ParamsOK T 𝓥 h ps qs)
    (ih : List.Forall₂ 𝓢 ps pv) (ht : ∀ q ∈ qs, Typed E B lps q) :
    ∃ ws, List.Forall₂ (SrcEvalX u σ' 𝓒) qs ws ∧ ParamsOK T 𝓥 h pv ws := by
  obtain ⟨ws, hl, hws⟩ := exists_list_pointwise
    (P := fun i q w => SrcEvalX u σ' 𝓒 q w ∧ (OkT T 𝓥 w ∨ ∃ p, pv[i]? = some p ∧ NCorr T 𝓥 p w)) (xs := qs) (fun i q hq => by
      have htq := ht q (List.mem_of_getElem? hq)
      rcases hp hk i q hq with hok | ⟨p, hpi, hr⟩
      · obtain ⟨w, hw, hwo, -⟩ := okT_eval H.at₁ H.dat (fun w hw => hw.2) hok htq.lbv
        exact ⟨w, hw, .inl hwo⟩
      · obtain ⟨p', hp', hs⟩ := CasesWhred.forall₂_getElem? ih hpi
        obtain ⟨w, hw, hr'⟩ := hs q (.inl htq) hr
        exact ⟨w, hw, .inr ⟨p', hp', hr'⟩⟩)
  refine ⟨ws, CasesWhred.forall₂_of_getElem? hl.symm fun i a b h1 h2 => (hws i a b h1 h2).1, fun _ i q hq => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, qs[i]? = some x := ⟨_, List.getElem?_eq_getElem (by rw [← hl]; exact (List.getElem?_eq_some_iff.1 hq).1)⟩
  exact (hws i x q hx hq).2

/-! ## Types -/

/-- **Types are evaluated on the side of `p'` alone.** -/
theorem sim_ty (H : TabOK u T σ σ') {a b v : Lean.Expr} (hev : SrcEvalX u σ C a v) (ha : HeadIn T.at₀ a) (hb : HeadIn T.at₁ b) (hok : OkT T 𝓥 b)
    (hl : AbsFV.LBV 0 b) : ∃ w, SrcEvalX u σ' 𝓒 b w ∧ NCorr T 𝓥 v w := by
  obtain ⟨c, us, hc, h0⟩ := ha
  obtain ⟨c', us', hc', h1⟩ := hb
  obtain ⟨as, rfl⟩ := eq_mkAppN_of_getAppFn hc
  obtain ⟨ha, hk, hn⟩ := H.at₀ c h0
  obtain ⟨w, hw, hwo, hwh⟩ := okT_eval H.at₁ H.dat (fun w hw => hw.2) hok hl
  rcases head_eval hev rfl ⟨hk, .inl ha⟩ with ⟨-, h⟩ | ⟨vs, rfl, -⟩
  · rcases h with rfl | rfl <;> cases hn
  · exact ⟨w, hw, .ty ⟨c, us, SrcDefeq.getAppFn_mkAppN_const _ _ _, h0⟩ ⟨c', us', hwh _ _ hc' h1, h1⟩ hwo⟩

/-! ## Applications -/

/-- The three forms of a term that corresponds to an application which is no short spine. -/
theorem sim_app_inv (H : TabOK u T σ σ') {f a b : Lean.Expr} (hns : ¬ ShortSpine σ (.app f a)) (h : NCorr T 𝓥 (.app f a) b) :
    (∃ g a', b = .app g a' ∧ NCorr T 𝓥 f g ∧ NCorr T 𝓥 a a') ∨ (HeadIn T.at₀ (.app f a) ∧ HeadIn T.at₁ b ∧ OkT T 𝓥 b) := by
  rcases h.app_inv with h | ⟨g, us, us', ps, qs, HS, h1, -⟩ | h
  · exact .inl h
  · exfalso
    rcases H.headArity HS.mem with ⟨-, h2, -, -, -⟩ | ⟨m, ci', -, h2, -, -, -⟩
    · obtain rfl := List.eq_nil_of_length_eq_zero (HS.len.trans h2)
      rw [mkAppN_nil'] at h1; cases h1
    · exact hns (SimCases.shortSpine_of h1 h2 (by rw [HS.len]; omega))
  · exact .inr h

theorem sim_beta (H : TabOK u T σ σ') (S : Tgt u E B P lps σ') {f a a' b A v : Lean.Expr} {x : Name} {bi : BinderInfo}
    (hns : ¬ ShortSpine σ (.app f a)) (hf : SrcEvalX u σ C f (.lam x A b bi)) (ha : SrcEvalX u σ C a a') (hb : SrcEvalX u σ C (b.instantiate1' a') v)
    (ihf : 𝓢 f (.lam x A b bi)) (iha : 𝓢 a a') (ihb : 𝓢 (b.instantiate1' a') v) : 𝓢 (.app f a) v := by
  intro t ht hr
  rcases sim_app_inv H hns hr with ⟨g, y, rfl, h1, h2⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨hg, hy⟩ := wt_app H S ht h1 (fun h => hns (shortSpine_corr H hr h)) (no_ctor_head H h1 hns hf (fun _ h => by cases h) fun _ _ _ h => by cases h)
    obtain ⟨w, hw, hrw⟩ := ihf g hg h1
    obtain ⟨x', A', b', bi', rfl, hbb⟩ := hrw.lam_inv
    obtain ⟨z, hz, hrz⟩ := iha y (.inl hy) h2
    have hns' : ¬ ShortSpine σ' (.app g y) := fun h => hns (shortSpine_corr H hr h)
    have ht' : Typed E B lps (.app g y) := ht.typed fun c us hc => by
      by_cases hk : kop u c = none
      · refine .inl ?_
        cases hat : σ'.isAtom c with
        | false => rfl
        | true =>
          exfalso
          obtain ⟨as, rfl⟩ := eq_mkAppN_of_getAppFn (show g.getAppFn = .const c us from hc)
          rcases head_eval hw rfl ⟨hk, .inl hat⟩ with ⟨⟨_, h⟩, -⟩ | ⟨vs, h, -⟩
          · cases h
          · exact absurd h (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
      · exact .inr hk
    obtain ⟨v', hv', hrv⟩ := ihb _ (.inl (ht'.beta S hns' hw hz)) (hbb.inst closing_Vl hrz (vl_of S hy hz) 0)
    exact ⟨v', .beta hns' hw hz hv', hrv⟩
  · exact sim_ty H (.beta hns hf ha hb) h1 h2 h3 ht.lbv

theorem sim_appCong (H : TabOK u T σ σ') (S : Tgt u E B P lps σ') {f a f' a' : Lean.Expr} (hns : ¬ ShortSpine σ (.app f a))
    (hkf : u = false → ¬ KernelFull (.app f' a')) (hf : SrcEvalX u σ C f f') (hbc : ¬ BlocksCong σ f') (ha : SrcEvalX u σ C a a') (ihf : 𝓢 f f') (iha : 𝓢 a a') :
    𝓢 (.app f a) (.app f' a') := by
  intro t ht hr
  rcases sim_app_inv H hns hr with ⟨g, y, rfl, h1, h2⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨hg, hy⟩ := wt_app H S ht h1 (fun h => hns (shortSpine_corr H hr h)) (no_ctor_head H h1 hns hf (fun _ h => hbc (h ▸ trivial)) fun _ _ _ h h' => hbc (SrcDefeq.blocksCong_ctor h h'))
    obtain ⟨w, hw, hrw⟩ := ihf g hg h1
    obtain ⟨z, hz, hrz⟩ := iha y (.inl hy) h2
    exact ⟨.app w z, .appCong (fun h => hns (shortSpine_corr H hr h)) (fun hu h => hkf hu (kernelFull_corr H (.app hrw hrz) hu h)) hw
      (fun h => hbc (blocksCong_corr H hrw h)) hz, .app hrw hrz⟩
  · exact sim_ty H (.appCong hns hkf hf hbc ha) h1 h2 h3 ht.lbv

/-- The pair of a constant of the table of the kernel. -/
theorem op_pair (H : TabOK u T σ σ') {h : Head} {us us' : List Level} {ps qs as bs : List Lean.Expr} (HS : HSpine T 𝓥 h us us' ps qs as bs) {op : NatOp}
    (hk : kop u h.c = some op) : h.k = .op ∧ h.c = h.c' ∧ us = List.nil ∧ us' = List.nil ∧ ps = List.nil ∧ qs = List.nil := by
  have hkd : h.k = .op := by
    cases hkd : h.k with
    | op => rfl
    | con => rw [(H.con h HS.mem hkd).op] at hk; cases hk
    | ctor => obtain ⟨_, _, h2⟩ := H.ctor h HS.mem hkd; rw [h2.op] at hk; cases hk
    | cases => obtain ⟨_, _, _, h2⟩ := H.cases h HS.mem hkd; rw [h2.op] at hk; cases hk
    | recr => obtain ⟨_, _, h2⟩ := H.recr h HS.mem hkd; rw [h2.op] at hk; cases hk
  have h1 := H.op h HS.mem hkd
  obtain ⟨h2, h3⟩ := H.opLv _ _ _ hkd HS.lv
  exact ⟨hkd, h1.eq, h2, h3, List.eq_nil_of_length_eq_zero (HS.len.trans h1.n), List.eq_nil_of_length_eq_zero (HS.len'.trans h1.n')⟩

theorem op_no₀ (H : TabOK u T σ σ') {c : Name} {op : NatOp} (hk : kop u c = some op) : T.at₀ c = false := by
  cases h0 : T.at₀ c with
  | false => rfl
  | true => rw [(H.at₀ c h0).2.1] at hk; cases hk

theorem lits_corr : ∀ {ys : List Nat} {bs : List Lean.Expr}, List.Forall₂ (NCorr T 𝓥) (ys.map fun y => Lean.Expr.lit (.natVal y)) bs →
    bs = ys.map fun y => Lean.Expr.lit (.natVal y)
  | [], _, h => by cases h; rfl
  | y :: ys, _, h => by
    cases h with
    | cons h1 h2 => rw [h1.lit_inv, lits_corr h2]; rfl

theorem sim_kernelOpApp (H : TabOK u T σ σ') (S : Tgt u E B P lps σ') {f a v : Lean.Expr} {c : Name} {us : List Level} {op : NatOp} {ys : List Nat} {x : Nat}
    (hns : ¬ ShortSpine σ (.app f a)) (hk : kop u c = some op) (har : ys.length + 1 = op.ar)
    (hf : SrcEvalX u σ C f (mkAppN (.const c us) (ys.map fun y => Lean.Expr.lit (.natVal y)).toArray)) (ha : SrcEvalX u σ C a (.lit (.natVal x)))
    (hres : resExprA σ c us (ys ++ [x]) (op.f (ys ++ [x])) = some v)
    (ihf : 𝓢 f (mkAppN (.const c us) (ys.map fun y => Lean.Expr.lit (.natVal y)).toArray)) (iha : 𝓢 a (.lit (.natVal x))) : 𝓢 (.app f a) v := by
  intro t ht hr
  rcases sim_app_inv H hns hr with ⟨g, y, rfl, h1, h2⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨hg, hy⟩ := wt_app H S ht h1 (fun h => hns (shortSpine_corr H hr h)) (no_ctor_head H h1 hns hf (fun _ h => absurd h.symm (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h))
      fun c₁ us₁ cv h h' => by
        rw [SrcDefeq.getAppFn_mkAppN_const] at h; cases h
        have har' : specialArity σ c = some (cv.numParams + cv.numFields) := by simp [specialArity, h']
        exact absurd har' (by rw [H.table _ _ hk]; simp))
    obtain ⟨w, hw, hrw⟩ := ihf g hg h1
    obtain ⟨z, hz, hrz⟩ := iha y (.inl hy) h2
    rw [hrz.lit_inv] at hz
    obtain ⟨k, us', ps, qs, as, bs, HS, rfl, h4, rfl⟩ := hrw.spine_left (op_no₀ H hk)
    obtain ⟨hkd, h5, rfl, rfl, rfl, rfl⟩ := op_pair H HS hk
    rw [List.nil_append] at h4; subst h4
    rw [List.nil_append, lits_corr HS.args, ← h5] at hw
    obtain ⟨v', hv', hrv⟩ := resA_corr (V := 𝓥) H HS.mem hkd hres
    exact ⟨v', .kernelOpApp (fun h => hns (shortSpine_corr H hr h)) hk har hw hz hv', hrv⟩
  · exact sim_ty H (.kernelOpApp hns hk har hf ha hres) h1 h2 h3 ht.lbv

/-! ## Constants -/

theorem sim_delta (H : TabOK u T σ σ') (S : Tgt u E B P lps σ') {c : Name} {us : List Level} {ci : ConstantInfo} {body v : Lean.Expr}
    (hk : kop u c = none) (hu : σ.unfold? c = some (ci, body)) (ih : 𝓢 (Pure.instLevels ci.levelParams us body) v) : 𝓢 (.const c us) v := by
  intro t ht hr
  have h0 : T.at₀ c = false := by
    cases h0 : T.at₀ c with
    | false => rfl
    | true => rw [(SimIota.isAtom_spec (H.at₀ c h0).1).1] at hu; cases hu
  obtain ⟨g, us', ps, qs, as, bs, HS, rfl, h1, rfl⟩ := NCorr.spine_left (xs := List.nil) (by rw [mkAppN_nil']; exact hr) h0
  have har := SimIota.unfold_not_special hu
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h1.symm
  cases HS.args
  cases hkd : g.k with
  | op => obtain ⟨o, ho⟩ := (H.op g HS.mem hkd).op; rw [hk] at ho; cases ho
  | ctor => obtain ⟨_, _, h2⟩ := H.ctor g HS.mem hkd; simp [specialArity, h2.decl] at har
  | cases => obtain ⟨_, _, _, h2⟩ := H.cases g HS.mem hkd; rw [SimCases.specialArity_casesOn h2.cases] at har; cases har
  | recr => obtain ⟨_, _, h2⟩ := H.recr g HS.mem hkd; simp [specialArity, h2.decl] at har
  | con =>
    have h2 := H.con g HS.mem hkd
    obtain rfl := List.eq_nil_of_length_eq_zero (HS.len'.trans h2.n')
    rw [List.append_nil, mkAppN_nil'] at ht ⊢
    obtain ⟨ci', body', hu', hb⟩ := h2.unfold _ _ hu
    have ht' : Typed E B lps (.const g.c' us') := ht.typed fun c us hc => by
      cases hc
      refine .inl ?_
      cases ha : σ'.isAtom g.c' with
      | false => rfl
      | true => rw [(SimIota.isAtom_spec ha).1] at hu'; cases hu'
    obtain ⟨w, hw, hrw⟩ := ih _ (.inl (ht'.delta S hu')) ((hb.instL H.lvs _ _ _ _).mono fun _ h => h.elim)
    exact ⟨w, .delta h2.op' hu' hw, hrw⟩

theorem recBody?_spec {c : Name} {ci : ConstantInfo} {pre : Lean.Expr} : recBody? σ c = some (ci, pre) ↔
    findDecl σ.decls c = some ci ∧ σ.recPre? ci = some pre ∧ ci.isDefinition = true ∧ σ.casesOn? c = none ∧ σ.isAtom c = false ∧
      σ.axiomatized ci = false ∧ 0 < lamArity pre := by
  unfold recBody?
  constructor
  · intro h
    split at h
    · split at h
      · split at h
        · rename_i hc
          cases h
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true', decide_eq_true_eq] at hc
          exact ⟨‹_›, ‹_›, hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    simp [h1, h2, h3, h4, h5, h6, h7]

theorem sim_deltaRec (H : TabOK u T σ σ') (S : Tgt u E B P lps σ') (hC : ∀ a b, C a b → ConvAt T 𝓥 σ' 𝓒 a b) {c : Name} {us : List Level}
    {ci : ConstantInfo} {pre v : Lean.Expr} {as vs : List Lean.Expr} (hk : kop u c = none) (hrb : recBody? σ c = some (ci, pre))
    (hlen : as.length = lamArity pre) (ihs : List.Forall₂ 𝓢 as vs)
    (hconv : C (mkAppN (.const c us) vs.toArray) (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray))
    (ih : 𝓢 (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v) : 𝓢 (mkAppN (.const c us) as.toArray) v := by
  intro t ht hr
  obtain ⟨hd, -, hdef, hcs, hat, -, hpos⟩ := recBody?_spec.1 hrb
  obtain ⟨d, rfl⟩ := isDefinition_defn hdef
  have h0 : T.at₀ c = false := by
    cases h0 : T.at₀ c with
    | false => rfl
    | true => rw [(H.at₀ c h0).1] at hat; cases hat
  obtain ⟨g, us', ps, qs, xs, bs, HS, rfl, rfl, rfl⟩ := hr.spine_left h0
  cases hkd : g.k with
  | op => obtain ⟨o, ho⟩ := (H.op g HS.mem hkd).op; rw [hk] at ho; cases ho
  | ctor => obtain ⟨_, _, h2⟩ := H.ctor g HS.mem hkd; rw [h2.decl] at hd; cases hd
  | cases => obtain ⟨_, _, _, h2⟩ := H.cases g HS.mem hkd; rw [h2.cases] at hcs; cases hcs
  | recr => obtain ⟨_, _, h2⟩ := H.recr g HS.mem hkd; rw [h2.decl] at hd; cases hd
  | con =>
    have h2 := H.con g HS.mem hkd
    obtain rfl := List.eq_nil_of_length_eq_zero (HS.len'.trans h2.n')
    obtain rfl := List.eq_nil_of_length_eq_zero (HS.len.trans h2.n)
    rw [List.nil_append] at ht hlen ihs ⊢
    obtain ⟨ci', pre', hrb', hla, hb⟩ := h2.body _ _ hrb
    obtain ⟨hd', hrp', hdef', hcs', hat', hax', hpos'⟩ := recBody?_spec.1 hrb'
    have ht' : Typed E B lps (mkAppN (.const g.c' us') bs.toArray) := ht.typed fun c us hc => by
      rw [SrcDefeq.getAppFn_mkAppN_const] at hc; cases hc
      exact .inl hat'
    obtain ⟨d', rfl⟩ := isDefinition_defn hdef'
    obtain ⟨ws, hws, hrs⟩ := sim_args HS.args ihs (ht'.args (S.defn_ns hd'))
    have hrc : NCorr T 𝓥 (mkAppN (.const g.c us) vs.toArray) (mkAppN (.const g.c' us') ws.toArray) := by
      have := HSpine.rel (V := 𝓥) ⟨HS.mem, HS.lv, HS.len, HS.len', HS.params, hrs⟩
      simpa only [List.nil_append] using this
    have hconv' : 𝓒 (mkAppN (.const g.c' us') ws.toArray) (mkAppN (Pure.instLevels (ConstantInfo.defnInfo d').levelParams us' pre') ws.toArray) := hC _ _ hconv g.c' us' _ _ ws hrb' hrc
    have hevs : ∀ (i : Nat) a v, bs[i]? = some a → ws[i]? = some v → SrcEvalX u σ' 𝓒 a v := fun i a v h1 h2 => forall₂_idx hws h1 h2
    obtain ⟨w, hw, hrw⟩ := ih _ (.inl (ht'.deltaRec S hd' hdef' hws.length_eq hevs hconv'))
      (NCorr.apps hrs ((hb.instL H.lvs _ _ _ _).mono fun _ h => h.elim))
    exact ⟨w, .deltaRec h2.op' hd' hdef' hcs' hat' hax' hrp' hpos' (by rw [← HS.args.length_eq, hlen, hla]) hws.length_eq hevs hconv' hw, hrw⟩

theorem sim_constAtom (H : TabOK u T σ σ') {c : Name} {us : List Level} (ha : σ.isAtom c = true) : 𝓢 (.const c us) (.const c us) := by
  intro t ht hr
  rcases hr.const_inv with ⟨g, us', qs, HS, rfl, rfl⟩ | ⟨h0, h1, h2⟩
  · cases hkd : g.k with
    | con =>
      have h2 := H.con g HS.mem hkd
      obtain rfl := List.eq_nil_of_length_eq_zero (HS.len'.trans h2.n')
      rw [mkAppN_nil'] at hr ⊢
      exact ⟨_, .constAtom (by rw [h2.atom]; exact ha), hr⟩
    | op => rw [(H.op g HS.mem hkd).atom] at ha; cases ha
    | ctor => obtain ⟨_, _, h2⟩ := H.ctor g HS.mem hkd; have := (SimIota.isAtom_spec ha).2; simp [specialArity, h2.decl] at this
    | cases => obtain ⟨_, _, _, h2⟩ := H.cases g HS.mem hkd; rw [SimIota.special_not_atom (SimCases.specialArity_casesOn h2.cases)] at ha; cases ha
    | recr => obtain ⟨_, _, h2⟩ := H.recr g HS.mem hkd; have := (SimIota.isAtom_spec ha).2; simp [specialArity, h2.decl] at this
  · exact sim_ty H (C := fun _ _ => True) (.constAtom ha) ⟨_, _, rfl, h0⟩ h1 h2 ht.lbv

theorem sim_kernelConst (H : TabOK u T σ σ') {c : Name} {us : List Level} {op : NatOp} (hk : kop u c = some op) : 𝓢 (.const c us) (.const c us) := by
  intro t ht hr
  rcases hr.const_inv with ⟨g, us', qs, HS, rfl, rfl⟩ | ⟨h0, -, -⟩
  · obtain ⟨-, h1, rfl, rfl, -, rfl⟩ := op_pair H HS hk
    rw [mkAppN_nil'] at hr ⊢
    exact ⟨_, .kernelConst (op := op) (by rw [← h1]; exact hk), hr⟩
  · rw [op_no₀ H hk] at h0; cases h0

theorem sim_kernelOp (H : TabOK u T σ σ') (S : Tgt u E B P lps σ') {c : Name} {us : List Level} {op : NatOp} {as : List Lean.Expr} {xs : List Nat}
    {v : Lean.Expr} (hk : kop u c = some op) (hl : as.length = op.ar) (hlx : as.length = xs.length)
    (ih : ∀ (i : Nat) a x, as[i]? = some a → xs[i]? = some x → 𝓢 a (.lit (.natVal x))) (hres : resExprA σ c us xs (op.f xs) = some v) :
    𝓢 (mkAppN (.const c us) as.toArray) v := by
  intro t ht hr
  obtain ⟨g, us', ps, qs, zs, bs, HS, rfl, rfl, rfl⟩ := hr.spine_left (op_no₀ H hk)
  obtain ⟨hkd, h1, rfl, rfl, rfl, rfl⟩ := op_pair H HS hk
  rw [List.nil_append] at ht hl hlx ih ⊢
  have hk' : kop u g.c' = some op := by rw [← h1]; exact hk
  have ht' : Typed E B lps (mkAppN (.const g.c' List.nil) bs.toArray) := ht.typed fun c us hc => by
    rw [SrcDefeq.getAppFn_mkAppN_const] at hc; cases hc
    exact .inr (by rw [hk']; simp)
  have hty := ht'.args (S.table_ns hk')
  obtain ⟨v', hv', hrv⟩ := resA_corr (V := 𝓥) H HS.mem hkd hres
  rw [h1] at hv'
  refine ⟨v', .kernelOp hk' (by rw [← HS.args.length_eq, hl]) (by rw [← HS.args.length_eq, hlx]) (fun i b x hb hx => ?_) hv', hrv⟩
  obtain ⟨a, ha⟩ : ∃ a, zs[i]? = some a := ⟨_, List.getElem?_eq_getElem (by rw [hlx]; exact (List.getElem?_eq_some_iff.1 hx).1)⟩
  obtain ⟨w, hw, hrw⟩ := ih i a x ha hx b (.inl (hty b (List.mem_of_getElem? hb))) (forall₂_idx HS.args ha hb)
  rw [hrw.lit_inv] at hw
  exact hw

end Middle.NestFront
