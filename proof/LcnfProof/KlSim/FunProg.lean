import LcnfProof.KlSim.FunCheck
import LcnfProof.KlSim.Plan

/-!
# Programs with function values

The plan of `Plan.lean` with a second kind of entry, `FEntry`: a declaration whose code is related
by `ECodeF` (`chkF`), with a signature `fs` (a function-typed parameter at `some a`). An entry
with a function-typed parameter (`P.filter`) gives `CallOKF` and joins the calls `CF`
(`callOKF_fixConst` for a fixpoint, `callOKF_lams` otherwise); an entry with data parameters only
(for example one whose code has a local function) gives `CallOKF` with the signature of `none`s,
which is `CallOK` (`callOK_of_callOKF`), and joins the calls `C`. `klCheckF` checks a list of both
kinds of entries in order and the root.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.KlSim
open EraseProof Erasure Erasure.FromLCNF LcnfProof.Sim
open LcnfProof.Init.CloRel (FTy)
open LcnfProof.Total (RTy HasTy)

variable {T : Tab} {C : List (LBTerm × Name × Bool × List Bool)} {CF : FCalls}

/-! ## From `CallOKF` to `CallOK` -/

/-- Some `return` (or a code other than `let`/`cases`) is reached along some alternative: then no
type is the type of every return under the empty type map. -/
def retPathB : Nat → Code .pure → Bool
  | 0, _ => false
  | f + 1, .let _ k => retPathB f k
  | f + 1, .cases cs => cs.alts.toList.any fun a => retPathB f (altCode a)
  | _ + 1, _ => true

theorem retTyK_none_of_retPath : ∀ (f k : Nat) (c : Code .pure) (u : RTy),
    retPathB k c = true → retTyK (fun _ => none) f c u = false
  | 0, _, _, _, _ => rfl
  | _ + 1, 0, _, _, h => by simp [retPathB] at h
  | f + 1, k + 1, c, u, h => by
    cases c
    case «let» d k' =>
      simp only [retPathB] at h
      exact retTyK_none_of_retPath f k k' u h
    case cases cs =>
      simp only [retPathB, List.any_eq_true] at h
      obtain ⟨a, ha, h⟩ := h
      simp only [retTyK, List.all_eq_false]
      exact ⟨a, ha, by simp [retTyK_none_of_retPath f k _ u h]⟩
    all_goals simp [retTyK]

theorem argsRel_none : ∀ {fs : List (Option FTy)} {as : List LBTerm} {ws : List Val},
    fs.all Option.isNone = true → fs.length = as.length → VRelEL T as ws → ArgsRel T fs as ws
  | [], [], [], _, _, .nil => .nil
  | none :: fs, _ :: _, _ :: _, h, hl, .cons hv hs => by
    simp only [List.all_cons, Option.isNone_none, Bool.true_and] at h
    exact .cons hv (argsRel_none h (by simpa using hl) hs)
  | some _ :: _, _, _, h, _, _ => by simp at h
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl

/-- **A call with data arguments only.** Under the empty type map of `g`, a code with a reachable
`return` has no common return type, so `SigRes` holds. -/
theorem callOK_of_callOKF {hd : LBTerm} {g : Name} {b : Bool} {nb : List Bool}
    {fs : List (Option FTy)} (hf : CallOKF T hd g b nb fs) (hfs : fs.all Option.isNone = true)
    (hfl : fs.length = nb.length) (hty : T.tyd g = fun _ => none)
    (hret : ∀ d body, T.P.decl? g = some d → d.value = .code body → ∃ k, retPathB k body = true) :
    CallOK T hd g b nb := by
  intro ρ us args as ws v hargs hrel hal hnat hev _
  obtain ⟨n, w, h1, h2, h3⟩ :=
    hf ρ us args as ws v hargs (argsRel_none hfs (by rw [hfl, hal]) hrel) hal hnat hev
  refine ⟨n, w, h1, h2, h3, fun d body f u hd hv hr => ?_⟩
  obtain ⟨k, hk⟩ := hret d body hd hv
  rw [hty, retTyK_none_of_retPath f k body u hk] at hr
  cases hr

/-! ## Constants `λ ns. B0` -/

/-- **A call of a constant `λ ns. B0` whose body is related by `ECodeF`.** -/
theorem callOKF_lams (hN : NatOK T) {kn : Kername} {cb : ConstantBody} {ns : List BinderName}
    {B0 : LBTerm} {g : Name} {b : Bool} {nb : List Bool} {fs : List (Option FTy)}
    {d : Decl .pure} {body : Code .pure}
    (hl : lookupConst T.lenv kn = some cb) (hb : cb.cst_body = some (lams ns B0))
    (hnf : ∀ x, hasFVar x B0 = false) (hns : ns.length = nb.length)
    (hcg : T.P.ctor? g = none) (hdecl : T.P.decl? g = some d) (hv : d.value = .code body)
    (hlen : (declParams d).length = nb.length) (hpos : 0 < nb.length) (hnd : (declParams d).Nodup)
    (hnbf : ∀ i : Nat, nb[i]? = some true → fs[i]? = some none)
    (hE : ECodeF { T with ty := fun _ => none } C CF (fnPs (declParams d) fs) b
      (dataPs (declParams d) fs) (natPs (declParams d) nb) List.nil
      (substl ((declParams d).map .fvar).reverse B0) body)
    (hfC : ∀ e ∈ C, ∀ x, hasFVar x e.1 = false) (hfCF : ∀ e ∈ CF, ∀ x, hasFVar x e.1 = false)
    (hC : ∀ e ∈ C, CallOK T e.1 e.2.1 e.2.2.1 e.2.2.2)
    (hCF : ∀ e ∈ CF, CallOKF T e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) :
    CallOKF T (.const kn) g b nb fs := by
  refine callOK_of_bodyF hN (θr := []) hcg hdecl hv hlen hpos hnd hnbf
    (fun _ _ h => by simp [tfind] at h)
    (fun as r hal hva hev => ?_) hE (fun e he x _ => hfC e he x) (fun e he x _ => hfCF e he x)
    (fun e he => by rw [fsub_noFV (hfC e he)]; exact hC e he)
    (fun e he => by rw [fsub_noFV (hfCF e he)]; exact hCF e he)
  have h1 := mkApps_congr (T := T) (fun r hr => const_inv hl hb hr) as r hev
  have h2 := beta_lams as ns B0 r (by rw [hal, hns]) hva h1
  have hfs : as.all (closedn 0) = true := by
    simp only [List.all_eq_true]; exact fun a ha => (hva a ha).1
  rw [fsub_fields (θ := []) (fun _ _ h => by simp [tfind] at h) hnd (by rw [hlen, hal]) hfs
    (fun p _ => hnf p), fsub_noFV hnf]
  exact h2

/-! ## Entries with function values -/

/-- A declaration of the plan related by `ECodeF`, with its signature `fs`. -/
structure FEntry where
  kn : Kername
  g : Name
  b : Bool
  nb : List Bool
  fs : List (Option FTy)
  isRec : Bool
  r : FVarId

def FEntry.call (e : FEntry) : LBTerm × Name × Bool × List Bool := (.const e.kn, e.g, e.b, e.nb)

def FEntry.callF (e : FEntry) : LBTerm × Name × Bool × List Bool × List (Option FTy) :=
  (.const e.kn, e.g, e.b, e.nb, e.fs)

/-- The entry has data parameters only. -/
def FEntry.isData (e : FEntry) : Bool := e.fs.all Option.isNone

/-- A numeric parameter is a data parameter. -/
def nbfB (nb : List Bool) (fs : List (Option FTy)) : Bool :=
  (List.range nb.length).all fun i => match nb[i]? with
    | some true => match fs[i]? with
      | some none => true
      | _ => false
    | _ => true

theorem nbfB_sound {nb : List Bool} {fs : List (Option FTy)} (h : nbfB nb fs = true) :
    ∀ i : Nat, nb[i]? = some true → fs[i]? = some none := by
  intro i hi
  have := List.all_eq_true.mp h i (List.mem_range.mpr (by
    rcases Nat.lt_or_ge i nb.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hi; cases hi))
  rw [hi] at this
  simp only at this
  split at this
  · assumption
  · cases this

def fentryRecB (T : Tab) (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat)
    (C : List (LBTerm × Name × Bool × List Bool)) (CF : FCalls) (e : FEntry) (ps : List FVarId)
    (body : Code .pure) (B : LBTerm) : Bool :=
  match B with
  | .fix (fd :: rest) i =>
    rest.isEmpty && i == 0 && decide (fd.principalArgIdx < e.nb.length) &&
      closednD 1 (fd :: rest) && !memB e.r ps &&
    match peel e.nb.length fd.body with
    | some (ns, B1) =>
      noFV B1 &&
        chkF { T with ty := fun _ => none } C (CF ++ [(.fvar e.r, e.g, e.b, e.nb, e.fs)]) cinv fuel
          (fnPs ps e.fs) e.b (dataPs ps e.fs) (natPs ps e.nb) List.nil
          (substl (ps.map .fvar).reverse (csubst (.fvar e.r) ns.length B1)) body
    | none => false
  | _ => false

def fentryNonRecB (T : Tab) (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat)
    (C : List (LBTerm × Name × Bool × List Bool)) (CF : FCalls) (e : FEntry) (ps : List FVarId)
    (body : Code .pure) (B : LBTerm) : Bool :=
  match peel e.nb.length B with
  | some (_, B0) =>
    noFV B0 && chkF { T with ty := fun _ => none } C CF cinv fuel (fnPs ps e.fs) e.b
      (dataPs ps e.fs) (natPs ps e.nb) List.nil (substl (ps.map .fvar).reverse B0) body
  | none => false

def fentryB (T : Tab) (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat)
    (C : List (LBTerm × Name × Bool × List Bool)) (CF : FCalls) (e : FEntry) : Bool :=
  match T.P.decl? e.g with
  | some d =>
    match d.value with
    | .code body =>
      (T.P.ctor? e.g).isNone && (declParams d).length == e.nb.length && 0 < e.nb.length &&
      nodupB (declParams d) && headsNoFV C && CF.all (fun c => noFV c.1) && nbfB e.nb e.fs &&
      match lookupConst T.lenv e.kn with
      | some cb =>
        match cb.cst_body with
        | some B =>
          if e.isRec then fentryRecB T cinv fuel C CF e (declParams d) body B
          else fentryNonRecB T cinv fuel C CF e (declParams d) body B
        | none => false
      | none => false
    | .extern _ => false
  | none => false

theorem fentryB_sound (hN : NatOK T) (hlnf : LenvNoFV T.lenv)
    {cinv : Name → Option (InductiveId × Nat)} {fuel : Nat}
    (hC : ∀ c ∈ C, CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2)
    (hCF : ∀ c ∈ CF, CallOKF T c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2) {e : FEntry}
    (h : fentryB T cinv fuel C CF e = true) : CallOKF T (.const e.kn) e.g e.b e.nb e.fs := by
  unfold fentryB at h
  split at h
  · rename_i d hd
    split at h
    · rename_i body hv
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none,
        List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hcg, hlen⟩, hpos⟩, hnd⟩, hCnf⟩, hCFnf⟩, hnbf⟩, h⟩ := h
      have hCnf' := headsNoFV_sound hCnf
      have hCFnf' : ∀ c ∈ CF, ∀ x, hasFVar x c.1 = false := fun c hc => noFV_sound (hCFnf c hc)
      split at h
      · rename_i cb hl
        split at h
        · rename_i B hb
          split at h
          · -- recursive
            unfold fentryRecB at h
            split at h
            · rename_i fd rest i
              simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Bool.not_eq_eq_eq_not,
                Bool.not_true, decide_eq_true_eq] at h
              obtain ⟨⟨⟨⟨⟨hrest, hi⟩, hpr⟩, hcl⟩, hr⟩, h⟩ := h
              subst hrest; subst hi
              split at h
              · rename_i ns B1 hpeel
                simp only [Bool.and_eq_true] at h
                obtain ⟨hnf, hchk⟩ := h
                obtain ⟨hbody, hns⟩ := peel_sound hpeel
                have hrps : e.r ∉ declParams d := memB_false hr
                have H : RecDeclF T C (CF ++ [(.fvar e.r, e.g, e.b, e.nb, e.fs)]) e.kn fd ns B1 e.g
                    e.b e.nb e.fs d body e.r := {
                  hl := ⟨cb, hl, hb⟩
                  hpr := hpr
                  hbody := hbody
                  hcl := hcl
                  hnf := noFV_sound hnf
                  hlnf := hlnf
                  hns := hns
                  hpos := hpos
                  hcg := hcg
                  hdecl := hd
                  hv := hv
                  hlen := hlen
                  hnd := nodupB_sound hnd
                  hr := hrps
                  hnbf := nbfB_sound hnbf
                  hE := chkF_sound _ _ _ _ _ _ _ _ hchk
                  hfC := fun c hc x _ => hCnf' c hc x
                  hfCF := by
                    intro c hc x hx
                    rcases List.mem_append.mp hc with hc | hc
                    · exact hCFnf' c hc x
                    · simp only [List.mem_singleton] at hc
                      subst hc
                      simp only [hasFVar]
                      cases hb' : (x == e.r)
                      · rfl
                      · exact absurd ((fv_beq_iff x e.r).mp hb' ▸ hx) hrps
                  hC := fun c hc => ⟨hCnf' c hc, hC c hc⟩
                  hCF := by
                    intro c hc
                    rcases List.mem_append.mp hc with hc | hc
                    · exact .inr ⟨hCFnf' c hc, hCF c hc⟩
                    · simp only [List.mem_singleton] at hc
                      subst hc
                      exact .inl ⟨rfl, rfl⟩ }
                exact callOKF_fixConst hN H
              · cases h
            · cases h
          · -- non-recursive
            unfold fentryNonRecB at h
            split at h
            · rename_i ns B0 hpeel
              simp only [Bool.and_eq_true] at h
              obtain ⟨hnf, hchk⟩ := h
              obtain ⟨hbody, hns⟩ := peel_sound hpeel
              rw [hbody] at hb
              exact callOKF_lams hN hl hb (noFV_sound hnf) hns hcg hd hv hlen hpos
                (nodupB_sound hnd) (nbfB_sound hnbf) (chkF_sound _ _ _ _ _ _ _ _ hchk) hCnf' hCFnf'
                hC hCF
            · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## Both kinds of entries in order -/

/-- The body of `g` has a reachable `return` (for `callOK_of_callOKF`). -/
def retBodyB (T : Tab) (g : Name) : Bool :=
  match T.P.decl? g with
  | some d => match d.value with
    | .code body => retPathB retFuel body
    | .extern _ => false
  | none => false

theorem retBodyB_sound {g : Name} (h : retBodyB T g = true) :
    ∀ d body, T.P.decl? g = some d → d.value = .code body → ∃ k, retPathB k body = true := by
  intro d body hd hv
  unfold retBodyB at h
  rw [hd] at h
  simp only [hv] at h
  exact ⟨_, h⟩

/-- The calls after an entry. -/
def mstep (CC : List (LBTerm × Name × Bool × List Bool) × FCalls) :
    Entry ⊕ FEntry → List (LBTerm × Name × Bool × List Bool) × FCalls
  | .inl e => (CC.1 ++ [e.call], CC.2)
  | .inr e => if e.isData then (CC.1 ++ [e.call], CC.2) else (CC.1, CC.2 ++ [e.callF])

/-- The calls after the entries. -/
def mfinal (CC : List (LBTerm × Name × Bool × List Bool) × FCalls) :
    List (Entry ⊕ FEntry) → List (LBTerm × Name × Bool × List Bool) × FCalls
  | [] => CC
  | m :: ms => mfinal (mstep CC m) ms

/-- The check of one entry of either kind. -/
def mentryB (T : Tab) (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat)
    (CC : List (LBTerm × Name × Bool × List Bool) × FCalls) : Entry ⊕ FEntry → Bool
  | .inl e => entryB T cinv fuel CC.1 e
  | .inr e => fentryB T cinv fuel CC.1 CC.2 e &&
      (!e.isData || (e.fs.length == e.nb.length && retBodyB T e.g))

def mentriesB (T : Tab) (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat) :
    List (LBTerm × Name × Bool × List Bool) × FCalls → List (Entry ⊕ FEntry) → Bool
  | _, [] => true
  | CC, m :: ms => mentryB T cinv fuel CC m && mentriesB T cinv fuel (mstep CC m) ms

theorem mentriesB_sound (hN : NatOK T) (hlnf : LenvNoFV T.lenv)
    (hty : ∀ g, T.tyd g = fun _ => none)
    {cinv : Name → Option (InductiveId × Nat)} {fuel : Nat} :
    ∀ (ms : List (Entry ⊕ FEntry)) (CC : List (LBTerm × Name × Bool × List Bool) × FCalls),
      mentriesB T cinv fuel CC ms = true →
      (∀ c ∈ CC.1, CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2) →
      (∀ c ∈ CC.2, CallOKF T c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2) →
      (∀ c ∈ (mfinal CC ms).1, CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2) ∧
        ∀ c ∈ (mfinal CC ms).2, CallOKF T c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2
  | [], CC, _, hC, hCF => ⟨hC, hCF⟩
  | m :: ms, CC, h, hC, hCF => by
    simp only [mentriesB, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hstep : (∀ c ∈ (mstep CC m).1, CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2) ∧
        ∀ c ∈ (mstep CC m).2, CallOKF T c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 := by
      cases m with
      | inl e =>
        have he := entryB_sound hN hlnf hC h1
        refine ⟨fun c hc => ?_, hCF⟩
        rcases List.mem_append.mp hc with hc | hc
        · exact hC c hc
        · simp only [List.mem_singleton] at hc; subst hc; exact he
      | inr e =>
        simp only [mentryB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
          Bool.not_true, beq_iff_eq] at h1
        obtain ⟨h1, h3⟩ := h1
        have he := fentryB_sound hN hlnf hC hCF h1
        by_cases hd : e.isData = true
        · rcases h3 with h3 | ⟨hfl, hret⟩
          · rw [hd] at h3; cases h3
          have hc' := callOK_of_callOKF he hd hfl (hty e.g) (retBodyB_sound hret)
          simp only [mstep, hd, if_true]
          refine ⟨fun c hc => ?_, hCF⟩
          rcases List.mem_append.mp hc with hc | hc
          · exact hC c hc
          · simp only [List.mem_singleton] at hc; subst hc; exact hc'
        · simp only [mstep, hd, if_false, Bool.false_eq_true]
          refine ⟨hC, fun c hc => ?_⟩
          rcases List.mem_append.mp hc with hc | hc
          · exact hCF c hc
          · simp only [List.mem_singleton] at hc; subst hc; exact he
    exact mentriesB_sound hN hlnf hty ms _ h2 hstep.1 hstep.2

/-! ## The program -/

/-- **The check of a program with function values** under a plan of both kinds of entries. -/
def klCheckF (lenv : GlobalDeclarations) (Q : Prog) (iid : InductiveId)
    (cn : InductiveId → Nat → Option Name) (cinv : Name → Option (InductiveId × Nat))
    (ms : List (Entry ⊕ FEntry)) (fuel : Nat) (tb : LBTerm) (f : Name) : Bool :=
  let T : Tab := ⟨lenv, Q.withSucc, iid, cn, fun _ => none, fun _ _ => none⟩
  natOKB T && lenvNoFVB lenv && mentriesB T cinv fuel (List.nil, List.nil) ms &&
    rootB T cinv fuel (mfinal (List.nil, List.nil) ms).1 tb f

theorem klCheckF_sound {lenv : GlobalDeclarations} {Q : Prog} {iid : InductiveId}
    {cn : InductiveId → Nat → Option Name} {cinv : Name → Option (InductiveId × Nat)}
    {ms : List (Entry ⊕ FEntry)} {fuel : Nat} {tb : LBTerm} {f : Name}
    (h : klCheckF lenv Q iid cn cinv ms fuel tb f = true) {n : Nat}
    (hev : LBEval defaultFlags lenv tb (LM.Init.numL iid n)) :
    ∃ k, evalDecl Q.withSucc k f = .ok (.nat n) := by
  unfold klCheckF at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hN := natOKB_sound (T := ⟨lenv, Q.withSucc, iid, cn, fun _ => none, fun _ _ => none⟩)
    (withSucc_succ Q) h1
  have hC := mentriesB_sound hN (lenvNoFVB_sound h2) (fun _ => rfl) ms _ h3
    (fun _ h => by cases h) (fun _ h => by cases h)
  exact root_sim (T := ⟨lenv, Q.withSucc, iid, cn, fun _ => none, fun _ _ => none⟩) hN h4 hC.1 hev

/-- **The root number from the check with function values**, as `rootNat?_of_klCheck`. -/
theorem rootNat?_of_klCheckF {p : Front.Lcnf.LcnfProg} {lenv : GlobalDeclarations}
    {iid : InductiveId} {cn : InductiveId → Nat → Option Name}
    {cinv : Name → Option (InductiveId × Nat)} {ms : List (Entry ⊕ FEntry)} {fuel : Nat}
    {tb : LBTerm} (hk : Front.Lcnf.lcnfCheck p = true)
    (h : klCheckF lenv (progOfComps (findConst p.pc.decls) p.comps) iid cn cinv ms fuel tb p.f = true)
    {n : Nat} (hev : LBEval defaultFlags lenv tb (LM.Init.numL iid n)) :
    AllProg.rootNat? p = some n := by
  obtain ⟨k, hk'⟩ := klCheckF_sound h hev
  simp only [Front.Lcnf.lcnfCheck, Front.Lcnf.lcnfCheckD, Bool.and_eq_true] at hk
  obtain ⟨v, hv⟩ := Front.Lcnf.typedRunOkD_spec hk.2
  have hv' := Keq.evalDecl_ext (Keq.withSucc_ext _ _) (Keq.evalDeclT_evalDecl hv)
  have e1 := evalDecl_mono hv' (Nat.le_max_left p.fuel k)
  have e2 := evalDecl_mono hk' (Nat.le_max_right p.fuel k)
  rw [e1] at e2
  cases e2
  unfold AllProg.rootNat?
  rw [hv]

end LcnfProof.KlSim
