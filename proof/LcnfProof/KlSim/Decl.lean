import LcnfProof.KlSim.Sim

/-!
# Calls of declarations

A call of an LCNF declaration `g` with parameters `ps` and code `body` is simulated (`CallOK`)
when the λ□ head unfolds, on value arguments `as`, to the λ□ body `B` with the arguments
substituted (`substl as.reverse B`), and `ECode` relates `B` opened at `ps` to `body`
(`callOK_of_body`). The head unfolds:

* for a constant whose body is `λ ns. B` (`lams`): δ and β (`beta_lams`);
* for a fixpoint `fix [fd] 0` with principal argument `0` whose body is `λ ns. B`: the
  unfolding at the first argument (`fix_app_inv`), then β; the recursive reference is the
  free variable `r` of the opened body, bound to the fixpoint (`KlSim/Rec.lean`).

The LCNF side of a saturated call is `evalLet_call`.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.KlSim
open EraseProof

variable {T : Tab} {C : List (LBTerm × Name × Bool × List Bool)}

/-! ## λ-chains -/

/-- `λ ns. b`. -/
def lams : List BinderName → LBTerm → LBTerm
  | [], b => b
  | na :: ns, b => .lambda na (lams ns b)

theorem csubst_lams (a : LBTerm) : ∀ (ns : List BinderName) (b : LBTerm) (k : Nat),
    csubst a k (lams ns b) = lams ns (csubst a (k + ns.length) b)
  | [], _, k => by simp [lams]
  | na :: ns, b, k => by
    simp only [lams, csubst, csubst_lams a ns b (k + 1), List.length_cons]
    rw [Nat.add_assoc, Nat.add_comm 1]

/-- Arguments that are closed values. -/
def ValArgs (T : Tab) (as : List LBTerm) : Prop :=
  ∀ a ∈ as, closedn 0 a = true ∧ ∀ a', LBEval defaultFlags T.lenv a a' → a' = a

theorem beta_lams : ∀ (as : List LBTerm) (ns : List BinderName) (b r : LBTerm),
    as.length = ns.length → ValArgs T as →
    LBEval defaultFlags T.lenv (mkApps (lams ns b) as) r →
    LBEval defaultFlags T.lenv (substl as.reverse b) r
  | [], [], _, _, _, _, h => h
  | [], _ :: _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _ => by simp at hl
  | a :: as, na :: ns, b, r, hl, ha, h => by
    have ha0 := ha a List.mem_cons_self
    have h1 := mkApps_congr (T := T) (h := .app (.lambda na (lams ns b)) a)
      (h' := csubst a 0 (lams ns b)) (fun r hr => beta_inv ha0.2 hr) as r h
    rw [csubst_lams, Nat.zero_add] at h1
    have hl' : as.length = ns.length := by simpa using hl
    have := beta_lams as ns (csubst a ns.length b) r hl'
      (fun a' h' => ha a' (List.mem_cons_of_mem _ h')) h1
    rw [substl_cons_closed ha0.1 (fun g hg => (ha g (List.mem_cons_of_mem _ hg)).1), hl']
    exact this

/-! ## Fixpoints -/

theorem fix_eval {m : List (@FixDef LBTerm)} {i : Nat} {r : LBTerm}
    (h : LBEval defaultFlags T.lenv (.fix m i) r) : r = .fix m i := by
  cases h with
  | atom _ => rfl

theorem mkApps_eq_fix {f : LBTerm} {as : List LBTerm} {m : List (@FixDef LBTerm)} {i : Nat}
    (h : mkApps f as = .fix m i) : as = [] ∧ f = .fix m i := by
  cases as using List.reverseRecOn with
  | nil => exact ⟨rfl, h⟩
  | append_singleton as a _ => rw [mkApps_snoc] at h; cases h

theorem fix_app_inv {mfix : List (@FixDef LBTerm)} {fn a r : LBTerm}
    (hcu : cunfoldFix mfix 0 = some (0, fn))
    (ha : ∀ a', LBEval defaultFlags T.lenv a a' → a' = a)
    (h : LBEval defaultFlags T.lenv (.app (.fix mfix 0) a) r) :
    LBEval defaultFlags T.lenv (.app fn a) r := by
  cases h with
  | box h1 _ => cases fix_eval h1
  | beta h1 _ _ => cases fix_eval h1
  | fix _ h1 h2 h3 h4 =>
    obtain ⟨rfl, e⟩ := mkApps_eq_fix (fix_eval h1)
    cases e
    rw [hcu] at h3
    cases h3
    rw [ha _ h2] at h4
    exact h4
  | fixValue _ h1 _ h3 h4 =>
    obtain ⟨rfl, e⟩ := mkApps_eq_fix (fix_eval h1)
    cases e
    rw [hcu] at h3
    cases h3
    simp at h4
  | fix' e => cases e
  | construct _ _ h1 _ _ =>
    have := mkApps_eq_fix (fix_eval h1)
    cases this.2
  | appCong h1 h2 _ =>
    cases fix_eval h1
    simp [isFixApp, isFixT, headOf, defaultFlags] at h2
  | atom h => simp [lbAtom] at h

theorem mkApps_head_eval : ∀ (as : List LBTerm) {h r : LBTerm},
    LBEval defaultFlags T.lenv (mkApps h as) r → ∃ r', LBEval defaultFlags T.lenv h r'
  | [], _, _, hr => ⟨_, hr⟩
  | a :: as, _, _, hr => by
    obtain ⟨r1, h1⟩ := mkApps_head_eval as hr
    exact (app_inv h1).1

/-! ## The LCNF side of a call -/

theorem evalLet_call {P : Prog} {g : Name} {d : Decl .pure} {body : Code .pure} {ρ : Env}
    {us : List Level} {args : Array (Arg .pure)} {ws : List Val} {n : Nat} {w : Val}
    (hcg : P.ctor? g = none) (hd : P.decl? g = some d) (hv : d.value = .code body)
    (hlen : d.params.size = ws.length) (hpos : 0 < ws.length) (ha : argVals ρ args = .ok ws)
    (hb : evalCode P (n + 1) (bindParams [] (declParams d) ws) body = .ok w) :
    evalLet P (n + 3) ρ (.const g us args) = .ok w := by
  obtain ⟨w0, ws', rfl⟩ : ∃ w0 ws', ws = w0 :: ws' := by
    cases ws with
    | nil => simp at hpos
    | cons w0 ws' => exact ⟨w0, ws', rfl⟩
  have hne : d.params.isEmpty = false := by
    cases h : d.params.isEmpty
    · rfl
    · rw [Array.isEmpty_iff_size_eq_zero] at h; simp [h] at hlen
  simp only [evalLet, ha, hcg, hd, hv, hne]
  show applyVal P (n + 2) (.fn g List.nil) (w0 :: ws') = .ok w
  simp only [applyVal, List.nil_append, hd, hv, hlen, Nat.lt_irrefl, if_false,
    List.take_length, List.drop_length]
  rw [hb]
  rfl

/-! ## A call from the declaration's body -/

/-- The parameters that hold numbers. -/
def natPs (ps : List FVarId) (nb : List Bool) : List FVarId :=
  ((ps.zip nb).filter (·.2)).map (·.1)

theorem mem_natPs {ps : List FVarId} {nb : List Bool} {p : FVarId} (h : p ∈ natPs ps nb) :
    ∃ i : Nat, ps[i]? = some p ∧ nb[i]? = some true := by
  unfold natPs at h
  simp only [List.mem_map, List.mem_filter] at h
  obtain ⟨⟨q, bq⟩, ⟨hm, hb⟩, rfl⟩ := h
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hm
  simp only [List.getElem_zip, Prod.mk.injEq] at e
  simp only at hb
  refine ⟨i, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem (by simp at hi; omega), e.1]
  · rw [List.getElem?_eq_getElem (by simp at hi; omega), e.2, hb]

theorem valArgs_of_rel (hN : NatOK T) {as : List LBTerm} {ws : List Val} (h : VRelEL T as ws) :
    ValArgs T as := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  have hl := h.length
  have hr := h.get i as[i] ws[i] (by simp) (by simp [← hl, hi])
  exact ⟨hr.closed, fun a' h' => VRelE.eq_of_eval hN hr h'⟩

/-! ## The types of another declaration -/

mutual
/-- `VRelE` does not read the type map of the code. -/
theorem VRelE.toTy {X : FVarId → Option LcnfProof.Total.RTy} :
    ∀ {v : LBTerm} {w : Val}, VRelE T v w → VRelE { T with ty := X } v w
  | _, _, .box => .box
  | _, _, .zero => .zero
  | _, _, .succ h => .succ (VRelE.toTy h)
  | _, _, .ctor h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    .ctor h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (VRelEL.toTy h11) h12
theorem VRelEL.toTy {X : FVarId → Option LcnfProof.Total.RTy} :
    ∀ {vs : List LBTerm} {ws : List Val}, VRelEL T vs ws → VRelEL { T with ty := X } vs ws
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (VRelE.toTy h) (VRelEL.toTy hs)
end

mutual
theorem VRelE.ofTy {X : FVarId → Option LcnfProof.Total.RTy} :
    ∀ {v : LBTerm} {w : Val}, VRelE { T with ty := X } v w → VRelE T v w
  | _, _, .box => .box
  | _, _, .zero => .zero
  | _, _, .succ h => .succ (VRelE.ofTy h)
  | _, _, .ctor h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    .ctor h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (VRelEL.ofTy h11) h12
theorem VRelEL.ofTy {X : FVarId → Option LcnfProof.Total.RTy} :
    ∀ {vs : List LBTerm} {ws : List Val}, VRelEL { T with ty := X } vs ws → VRelEL T vs ws
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (VRelE.ofTy h) (VRelEL.ofTy hs)
end

theorem CallOK.toTy {X : FVarId → Option LcnfProof.Total.RTy} {hd : LBTerm} {g : Name} {b : Bool}
    {nb : List Bool} (h : CallOK T hd g b nb) : CallOK { T with ty := X } hd g b nb := by
  intro ρ us args as ws v hargs hrel hal hnat hev hsa
  obtain ⟨n, w, h1, h2, h3, h4⟩ := h ρ us args as ws v hargs hrel.ofTy hal hnat hev hsa
  exact ⟨n, w, h1, h2.toTy, h3, h4⟩

theorem CallOK.ofTy {X : FVarId → Option LcnfProof.Total.RTy} {hd : LBTerm} {g : Name} {b : Bool}
    {nb : List Bool} (h : CallOK { T with ty := X } hd g b nb) : CallOK T hd g b nb := by
  intro ρ us args as ws v hargs hrel hal hnat hev hsa
  obtain ⟨n, w, h1, h2, h3, h4⟩ := h ρ us args as ws v hargs hrel.toTy hal hnat hev hsa
  exact ⟨n, w, h1, h2.ofTy, h3, h4⟩

/-- **A call is simulated by the declaration's body.** If the head applied to value arguments
`as` evaluates as the opened body `Bo` under the substitution of `as` for the parameters (and
`θr` for the recursive references), and `ECode` relates `Bo` to the declaration's code, the call
is simulated. -/
theorem callOK_of_body (hN : NatOK T) {hd : LBTerm} {g : Name} {b : Bool} {nb : List Bool}
    {d : Decl .pure} {body : Code .pure} {Bo : LBTerm} {θr : List (FVarId × LBTerm)}
    (hcg : T.P.ctor? g = none) (hdecl : T.P.decl? g = some d) (hv : d.value = .code body)
    (hlen : (declParams d).length = nb.length) (hpos : 0 < nb.length) (hnd : (declParams d).Nodup)
    (hθr : ClosedS θr)
    (hunf : ∀ as r, as.length = nb.length → ValArgs T as →
      LBEval defaultFlags T.lenv (mkApps hd as) r →
      LBEval defaultFlags T.lenv (fsub (((declParams d).zip as).reverse ++ θr) Bo) r)
    (hE : ECode { T with ty := T.tyd g } C b (declParams d) (natPs (declParams d) nb) List.nil Bo
      body)
    (hfC : ∀ e ∈ C, ∀ x ∈ declParams d, hasFVar x e.1 = false)
    (hC : ∀ e ∈ C, CallOK T (fsub θr e.1) e.2.1 e.2.2.1 e.2.2.2) :
    CallOK T hd g b nb := by
  intro ρ us args as ws v hargs hrel hal hnat hev hsa
  set ps := declParams d with hps
  have hwl : ws.length = as.length := hrel.length.symm
  have hpa : ps.length = as.length := by rw [hlen, hal]
  have hpw : ps.length = ws.length := by rw [hpa, hwl]
  have hva := valArgs_of_rel hN hrel
  have hev' := hunf as v hal hva hev
  have hcl : ClosedS ((ps.zip as).reverse ++ θr) := by
    intro y u hy
    rw [tfind_eq] at hy
    by_cases hyp : y ∈ ps
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hyp
      rw [afind_zip_rev θr hnd hpa i hi] at hy
      cases hy
      exact (hva _ (List.getElem_mem _)).1
    · rw [afind_zip_rev_not θr hpa hyp] at hy; exact hθr y u hy
  set T' : Tab := { T with ty := T.tyd g } with hT'
  have hI : Inv T' ps (natPs ps nb) ((ps.zip as).reverse ++ θr) ((ps.zip ws).reverse ++ []) := by
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
      refine ⟨_, _, by rw [tfind_eq, afind_zip_rev θr hnd hpa i hi],
        by rw [find?_eq, afind_zip_rev [] hnd hpw i hi], ?_⟩
      exact (hrel.get i _ _ (by simp) (by simp)).toTy
    · obtain ⟨i, hpi, hbi⟩ := mem_natPs hy
      have hi : i < ps.length := by
        rcases Nat.lt_or_ge i ps.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hpi; cases hpi
      have e : ps[i] = y := by rw [List.getElem?_eq_getElem hi] at hpi; cases hpi; rfl
      subst e
      obtain ⟨m, hm⟩ := hnat i hbi
      have hwi : ws[i]'(by omega) = .nat m := by
        rw [List.getElem?_eq_getElem (by omega)] at hm; exact Option.some.inj hm
      refine ⟨m, as[i]'(by omega), by rw [tfind_eq, afind_zip_rev θr hnd hpa i hi],
        by rw [find?_eq, afind_zip_rev [] hnd hpw i hi, hwi], ?_⟩
      have := (hrel.get i (as[i]'(by omega)) (ws[i]'(by omega)) (by simp) (by simp)).toTy (X := T.tyd g)
      rwa [hwi] at this
  have hC' : ∀ e ∈ C, CallOK T' (fsub ((ps.zip as).reverse ++ θr) e.1) e.2.1 e.2.2.1 e.2.2.2 := by
    intro e he
    have : fsub ((ps.zip as).reverse ++ θr) e.1 = fsub θr e.1 := by
      rw [fsub_eq, fsub_eq]
      refine fmap_congr _ fun y hy => ?_
      have hyp : y ∉ ps := fun hm => by rw [hfC e he y hm] at hy; cases hy
      unfold fsubF
      rw [tfind_eq, tfind_eq, afind_zip_rev_not θr hpa hyp]
    rw [this]; exact (hC e he).toTy
  have hT : TInv T' ps ((ps.zip ws).reverse ++ []) := by
    intro y hy u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    refine ⟨ws[i]'(by omega), by rw [find?_eq, afind_zip_rev [] hnd hpw i hi], ?_⟩
    exact hsa d hdecl i ps[i] u _ (List.getElem?_eq_getElem hi) hu
      (List.getElem?_eq_getElem (by omega))
  obtain ⟨n, w, g1, g2, g3, g4⟩ :=
    ecode_sim (T := T') hN hE _ _ v hI hT hcl (fun _ _ h => by cases h) hC' hev'
  refine ⟨n + 3, w, ?_, g2.ofTy, g3, fun d' body' f u hd' hv' hr => ?_⟩
  · refine evalLet_call hcg hdecl hv (by rw [← hpw, hps]; simp [declParams]) (by omega) hargs ?_
    exact evalCode_mono g1 (Nat.le_succ n)
  · rw [hdecl] at hd'; cases hd'
    rw [hv] at hv'; cases hv'
    exact g4 f u hr

/-- **A call of a constant `λ ns. B0`.** -/
theorem callOK_lams (hN : NatOK T) {kn : Kername} {cb : ConstantBody} {ns : List BinderName}
    {B0 : LBTerm} {g : Name} {b : Bool} {nb : List Bool} {d : Decl .pure} {body : Code .pure}
    (hl : lookupConst T.lenv kn = some cb) (hb : cb.cst_body = some (lams ns B0))
    (hnf : ∀ x, hasFVar x B0 = false) (hns : ns.length = nb.length)
    (hcg : T.P.ctor? g = none) (hdecl : T.P.decl? g = some d) (hv : d.value = .code body)
    (hlen : (declParams d).length = nb.length) (hpos : 0 < nb.length) (hnd : (declParams d).Nodup)
    (hE : ECode { T with ty := T.tyd g } C b (declParams d) (natPs (declParams d) nb) List.nil
      (substl ((declParams d).map .fvar).reverse B0) body)
    (hfC : ∀ e ∈ C, ∀ x, hasFVar x e.1 = false)
    (hC : ∀ e ∈ C, CallOK T e.1 e.2.1 e.2.2.1 e.2.2.2) :
    CallOK T (.const kn) g b nb := by
  refine callOK_of_body hN (θr := []) hcg hdecl hv hlen hpos hnd (fun _ _ => by simp [tfind, tfind_eq])
    (fun as r hal hva hev => ?_) hE (fun e he x _ => hfC e he x)
    (fun e he => by rw [fsub_noFV (hfC e he)]; exact hC e he)
  have h1 := mkApps_congr (T := T) (fun r hr => const_inv hl hb hr) as r hev
  have h2 := beta_lams as ns B0 r (by rw [hal, hns]) hva h1
  have hfs : as.all (closedn 0) = true := by
    simp only [List.all_eq_true]; exact fun a ha => (hva a ha).1
  rw [fsub_fields (θ := []) (fun _ _ h => by simp [tfind, afind] at h) hnd (by rw [hlen, hal]) hfs
    (fun p _ => hnf p), fsub_noFV hnf]
  exact h2

/-- **A call of a constant, by its δ-unfolding in the relation**: the constant applied to the
parameters is related to the declaration's code (the relation's `unfold` rule unfolds it; for a
definition whose body has fewer λs than the declaration has parameters, such as an η-reduced
partial application). -/
theorem callOK_const (hN : NatOK T) {kn : Kername} {g : Name} {b : Bool} {nb : List Bool}
    {d : Decl .pure} {body : Code .pure}
    (hcg : T.P.ctor? g = none) (hdecl : T.P.decl? g = some d) (hv : d.value = .code body)
    (hlen : (declParams d).length = nb.length) (hpos : 0 < nb.length) (hnd : (declParams d).Nodup)
    (hE : ECode { T with ty := T.tyd g } C b (declParams d) (natPs (declParams d) nb) List.nil
      (mkApps (.const kn) ((declParams d).map .fvar)) body)
    (hfC : ∀ e ∈ C, ∀ x, hasFVar x e.1 = false)
    (hC : ∀ e ∈ C, CallOK T e.1 e.2.1 e.2.2.1 e.2.2.2) :
    CallOK T (.const kn) g b nb := by
  refine callOK_of_body hN (θr := []) hcg hdecl hv hlen hpos hnd (fun _ _ => by simp [tfind])
    (fun as r hal hva hev => ?_) hE (fun e he x _ => hfC e he x)
    (fun e he => by rw [fsub_noFV (hfC e he)]; exact hC e he)
  have hpa : (declParams d).length = as.length := by rw [hlen, hal]
  rw [fsub_mkApps]
  have e1 : ((declParams d).map LBTerm.fvar).map (fsub (((declParams d).zip as).reverse ++ [])) = as := by
    apply List.ext_getElem (by simp [hpa])
    intro i h1 h2
    simp only [List.getElem_map]
    have hi : i < (declParams d).length := by simpa using h1
    exact fsub_fvar_of (by rw [tfind_eq, afind_zip_rev [] hnd hpa i hi])
  rw [e1]
  exact hev

end LcnfProof.KlSim
