import LcnfProof.KlSim.Check
import LcnfProof.AllProg.Root
import LcnfProof.Keq.SuccExt

/-!
# The check of a program

`klCheck lenv Q iid pl fuel tb f`: the kernel front's program `(lenv, tb)` and the LCNF program
`Q` with root `f`, under the plan `pl` (the correspondence of constructors and the declarations
in dependency order, each with the λ□ constant of the kernel front, its result and parameter
`Nat` flags, and whether it is recursive):

* `natOKB`: `Nat`'s constructors in both programs;
* `lenvNoFVB`: the global bodies of the kernel front have no free variable;
* `entriesB`: each declaration's body is related to its λ□ body (`chk`), with the calls of the
  declarations before it, and of itself if it is recursive;
* `rootB`: the root's code is related to `tb`.

`klCheck_sound`: if the kernel front's program evaluates to the numeral of `n`, the LCNF root
evaluates (in `Q.withSucc`) to `.nat n`. `rootNat?_of_klCheck`: with the typed run of
`lcnfCheck`, `rootNat? p = some n`; this is the conclusion of `rootRelB_sound`, without running
the kernel front's program.

`mkPlan` computes a plan (a search; `klCheck` checks it).
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.KlSim
open EraseProof Erasure Erasure.FromLCNF LcnfProof.Sim

variable {T : Tab}

/-! ## λ-prefixes -/

def peel : Nat → LBTerm → Option (List BinderName × LBTerm)
  | 0, t => some ([], t)
  | n + 1, .lambda na b => (peel n b).map fun p => (na :: p.1, p.2)
  | _ + 1, _ => none

theorem peel_sound : ∀ {n : Nat} {t : LBTerm} {ns : List BinderName} {B : LBTerm},
    peel n t = some (ns, B) → t = lams ns B ∧ ns.length = n
  | 0, t, ns, B, h => by simp only [peel, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | n + 1, .lambda na b, ns, B, h => by
    simp only [peel, Option.map_eq_some_iff] at h
    obtain ⟨⟨ns', B'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨rfl, rfl⟩ := peel_sound h1
    exact ⟨rfl, rfl⟩
  | _ + 1, .box, _, _, h | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _, _, _, h
  | _ + 1, .letIn .., _, _, h | _ + 1, .app .., _, _, h | _ + 1, .const _, _, _, h
  | _ + 1, .construct .., _, _, h | _ + 1, .case .., _, _, h | _ + 1, .proj .., _, _, h
  | _ + 1, .fix .., _, _, h | _ + 1, .prim _, _, _, h => by simp [peel] at h

/-! ## Entries -/

/-- A declaration of the plan. -/
structure Entry where
  kn : Kername
  g : Name
  b : Bool
  nb : List Bool
  isRec : Bool
  r : FVarId

def Entry.call (e : Entry) : LBTerm × Name × Bool × List Bool := (.const e.kn, e.g, e.b, e.nb)

def headsNoFV (C : List (LBTerm × Name × Bool × List Bool)) : Bool := C.all fun e => noFV e.1

theorem headsNoFV_sound {C : List (LBTerm × Name × Bool × List Bool)} (h : headsNoFV C = true) :
    ∀ e ∈ C, ∀ x, hasFVar x e.1 = false :=
  fun e he => noFV_sound (List.all_eq_true.mp h e he)

/-- The check of a recursive entry: the constant is `fix [fd] 0`, with principal argument among the
parameters. -/
def entryRecB (T : Tab) (cinv : Name → Option (InductiveId × Nat))
    (BH : List (Kername × List LBTerm)) (AH : List Kername) (ext : Bool) (fuel : Nat)
    (C : List (LBTerm × Name × Bool × List Bool)) (e : Entry) (ps : List FVarId)
    (body : Code .pure) (B : LBTerm) : Bool :=
  match B with
  | .fix (fd :: rest) i =>
    rest.isEmpty && i == 0 && decide (fd.principalArgIdx < e.nb.length) && closednD 1 (fd :: rest) && !memB e.r ps &&
    match peel e.nb.length fd.body with
    | some (ns, B1) =>
      noFV B1 &&
        chkG { T with ty := T.tyd e.g } (C ++ [(.fvar e.r, e.g, e.b, e.nb)]) cinv BH AH ext fuel e.b ps (natPs ps e.nb) List.nil
          (substl (ps.map .fvar).reverse (csubst (.fvar e.r) ns.length B1)) body
    | none => false
  | _ => false

/-- The check of a non-recursive entry: the constant is `λ ns. B0`, else (fewer λs) its body `B`
applied to the parameters (the relation's `unfold` of the constant, `callOK_const`). -/
def entryNonRecB (T : Tab) (cinv : Name → Option (InductiveId × Nat))
    (BH : List (Kername × List LBTerm)) (AH : List Kername) (ext : Bool) (fuel : Nat)
    (C : List (LBTerm × Name × Bool × List Bool)) (e : Entry) (ps : List FVarId)
    (body : Code .pure) (B : LBTerm) : Bool :=
  match peel e.nb.length B with
  | some (_, B0) =>
    noFV B0 && chkG { T with ty := T.tyd e.g } C cinv BH AH ext fuel e.b ps (natPs ps e.nb) List.nil (substl (ps.map .fvar).reverse B0) body
  | none =>
    noFV B && chkG { T with ty := T.tyd e.g } C cinv BH AH ext fuel e.b ps (natPs ps e.nb) List.nil (mkApps B (ps.map .fvar)) body

/-- The check of an entry, with the rules of the `Bool` rules when `ext` (`chkG` with the heads `BH`). -/
def entryBG (T : Tab) (cinv : Name → Option (InductiveId × Nat))
    (BH : List (Kername × List LBTerm)) (AH : List Kername) (ext : Bool) (fuel : Nat)
    (C : List (LBTerm × Name × Bool × List Bool)) (e : Entry) : Bool :=
  match T.P.decl? e.g with
  | some d =>
    match d.value with
    | .code body =>
      (T.P.ctor? e.g).isNone && (declParams d).length == e.nb.length && 0 < e.nb.length &&
      nodupB (declParams d) && headsNoFV C &&
      match lookupConst T.lenv e.kn with
      | some cb =>
        match cb.cst_body with
        | some B =>
          if e.isRec then entryRecB T cinv BH AH ext fuel C e (declParams d) body B
          else entryNonRecB T cinv BH AH ext fuel C e (declParams d) body B
        | none => false
      | none => false
    | .extern _ => false
  | none => false

/-- The check of an entry (`entryBG` without the rules of the `Bool` rules). -/
def entryB (T : Tab) (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat)
    (C : List (LBTerm × Name × Bool × List Bool)) (e : Entry) : Bool :=
  entryBG T cinv List.nil List.nil false fuel C e

/-- Global bodies without free variables. -/
def lenvNoFVB (lenv : GlobalDeclarations) : Bool :=
  lenv.all fun p => match p.2 with
    | .constantDecl cb => match cb.cst_body with
      | some b => noFV b
      | none => true
    | _ => true

theorem lenvNoFVB_sound {lenv : GlobalDeclarations} (h : lenvNoFVB lenv = true) : LenvNoFV lenv := by
  intro kn cb b h1 h2
  unfold lookupConst at h1
  split at h1
  · rename_i kn' cb' hf
    cases h1
    have hm := List.mem_of_find?_eq_some hf
    have := List.all_eq_true.mp h _ hm
    simp only [h2] at this
    exact noFV_sound this
  · cases h1

theorem entryBG_sound (hN : NatOK T) (hlnf : LenvNoFV T.lenv) {cinv : Name → Option (InductiveId × Nat)}
    {BH : List (Kername × List LBTerm)} {AH : List Kername} {ext : Bool}
    (hBH : ∀ e ∈ BH, HeadVals T e.1 e.2) (hAH : AddHeads T AH)
    {fuel : Nat} {C : List (LBTerm × Name × Bool × List Bool)}
    (hC : ∀ c ∈ C, CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2) {e : Entry}
    (h : entryBG T cinv BH AH ext fuel C e = true) : CallOK T (.const e.kn) e.g e.b e.nb := by
  unfold entryBG at h
  split at h
  · rename_i d hd
    split at h
    · rename_i body hv
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨⟨⟨⟨hcg, hlen⟩, hpos⟩, hnd⟩, hCnf⟩, h⟩ := h
      have hCnf' := headsNoFV_sound hCnf
      split at h
      · rename_i cb hl
        split at h
        · rename_i B hb
          split at h
          · -- recursive
            unfold entryRecB at h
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
                have hrps : e.r ∉ declParams d := fun hm => by
                  rw [show memB e.r (declParams d) = true from
                    List.any_eq_true.mpr ⟨e.r, hm, (fv_beq_iff _ _).mpr rfl⟩] at hr
                  cases hr
                have H : RecDecl T (C ++ [(.fvar e.r, e.g, e.b, e.nb)]) e.kn fd ns B1 e.g e.b e.nb d body
                    e.r := {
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
                  hE := chkG_sound (T := { T with ty := T.tyd e.g }) hBH hAH _ _ _ _ _ _ _ hchk
                  hfC := by
                    intro c hc x hx
                    rcases List.mem_append.mp hc with hc | hc
                    · exact hCnf' c hc x
                    · simp only [List.mem_singleton] at hc
                      subst hc
                      simp only [hasFVar]
                      cases hb' : (x == e.r)
                      · rfl
                      · exact absurd ((fv_beq_iff x e.r).mp hb' ▸ hx) hrps
                  hC := by
                    intro c hc
                    rcases List.mem_append.mp hc with hc | hc
                    · exact .inr ⟨hCnf' c hc, hC c hc⟩
                    · simp only [List.mem_singleton] at hc
                      subst hc
                      exact .inl ⟨rfl, rfl⟩ }
                exact callOK_fixConst hN H
              · cases h
            · cases h
          · -- non-recursive
            unfold entryNonRecB at h
            split at h
            · rename_i ns B0 hpeel
              simp only [Bool.and_eq_true] at h
              obtain ⟨hnf, hchk⟩ := h
              obtain ⟨hbody, hns⟩ := peel_sound hpeel
              rw [hbody] at hb
              exact callOK_lams hN hl hb (noFV_sound hnf) hns hcg hd hv hlen hpos (nodupB_sound hnd)
                (chkG_sound (T := { T with ty := T.tyd e.g }) hBH hAH _ _ _ _ _ _ _ hchk) hCnf' hC
            · simp only [Bool.and_eq_true] at h
              exact callOK_const hN hcg hd hv hlen hpos (nodupB_sound hnd)
                (.unfold hl hb (noFV_sound h.1) (chkG_sound (T := { T with ty := T.tyd e.g }) hBH hAH _ _ _ _ _ _ _ h.2)) hCnf' hC
        · cases h
      · cases h
    · cases h
  · cases h

theorem entryB_sound (hN : NatOK T) (hlnf : LenvNoFV T.lenv) {cinv : Name → Option (InductiveId × Nat)}
    {fuel : Nat} {C : List (LBTerm × Name × Bool × List Bool)}
    (hC : ∀ c ∈ C, CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2) {e : Entry}
    (h : entryB T cinv fuel C e = true) : CallOK T (.const e.kn) e.g e.b e.nb :=
  entryBG_sound hN hlnf (fun _ h => by cases h) (fun _ h => by cases h) hC h

/-- The entries in order, each with the calls of those before it, with the rules of the `Bool` rules when
`ext`. -/
def entriesBG (T : Tab) (cinv : Name → Option (InductiveId × Nat))
    (BH : List (Kername × List LBTerm)) (AH : List Kername) (ext : Bool) (fuel : Nat) :
    List (LBTerm × Name × Bool × List Bool) → List Entry → Bool
  | _, [] => true
  | C, e :: es => entryBG T cinv BH AH ext fuel C e && entriesBG T cinv BH AH ext fuel (C ++ [e.call]) es

/-- The entries in order (`entriesBG` without the rules of the `Bool` rules). -/
def entriesB (T : Tab) (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat) :
    List (LBTerm × Name × Bool × List Bool) → List Entry → Bool :=
  entriesBG T cinv List.nil List.nil false fuel

theorem entriesBG_sound (hN : NatOK T) (hlnf : LenvNoFV T.lenv)
    {cinv : Name → Option (InductiveId × Nat)} {BH : List (Kername × List LBTerm)} {AH : List Kername}
    {ext : Bool} (hBH : ∀ e ∈ BH, HeadVals T e.1 e.2) (hAH : AddHeads T AH) {fuel : Nat} :
    ∀ (es : List Entry) (C : List (LBTerm × Name × Bool × List Bool)),
      entriesBG T cinv BH AH ext fuel C es = true → (∀ c ∈ C, CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2) →
      ∀ c ∈ C ++ es.map Entry.call, CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2
  | [], C, _, hC => by simpa using hC
  | e :: es, C, h, hC => by
    simp only [entriesBG, Bool.and_eq_true] at h
    have he := entryBG_sound hN hlnf hBH hAH hC h.1
    have hC' : ∀ c ∈ C ++ [e.call], CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2 := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hC c hc
      · simp only [List.mem_singleton] at hc; subst hc; exact he
    have := entriesBG_sound hN hlnf hBH hAH es _ h.2 hC'
    simpa using this

theorem entriesB_sound (hN : NatOK T) (hlnf : LenvNoFV T.lenv)
    {cinv : Name → Option (InductiveId × Nat)} {fuel : Nat} :
    ∀ (es : List Entry) (C : List (LBTerm × Name × Bool × List Bool)),
      entriesB T cinv fuel C es = true → (∀ c ∈ C, CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2) →
      ∀ c ∈ C ++ es.map Entry.call, CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2 :=
  entriesBG_sound hN hlnf (fun _ h => by cases h) (fun _ h => by cases h)

/-! ## `Nat` -/

def natOKB (T : Tab) : Bool :=
  match lookupCtor T.lenv T.iid 0, lookupCtor T.lenv T.iid 1 with
  | some (m0, i0, c0), some (m1, i1, c1) =>
    m0.npars == 0 && m1.npars == 0 && c0.nargs == 0 && c1.nargs == 1 && !i0.propositional &&
      !i1.propositional && decide (T.P.ctor? ``Nat.zero = some (0, 0)) &&
      (T.P.ctor? ``Nat.succ).isNone && (T.P.decl? ``Nat.succ).isNone
  | _, _ => false

theorem natOKB_sound
    (hs : ∃ f, T.P.prim? ``Nat.succ = some (1, f) ∧ ∀ m, f [.nat m] = some (.nat (m + 1)))
    (h : natOKB T = true) : NatOK T := by
  unfold natOKB at h
  split at h
  · rename_i m0 i0 c0 m1 i1 c1 h0 h1
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_true_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, e9⟩ := h
    exact ⟨m0, i0, c0, m1, i1, c1, h0, h1, e1, e2, e3, e4, e5, e6, e7, e8, e9, hs⟩
  · cases h

theorem withSucc_succ (Q : Prog) :
    ∃ f, Q.withSucc.prim? ``Nat.succ = some (1, f) ∧ ∀ m, f [.nat m] = some (.nat (m + 1)) :=
  ⟨Keq.succInf, by simp [Prog.withSucc], fun _ => rfl⟩

/-! ## The root -/

def rootB (T : Tab) (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat)
    (C : List (LBTerm × Name × Bool × List Bool)) (tb : LBTerm) (f : Name) : Bool :=
  match T.P.decl? f with
  | some d =>
    d.params.isEmpty &&
      match d.value with
      | .code body => chk { T with ty := T.tyd f } C cinv fuel true List.nil List.nil List.nil tb body
      | .extern _ => false
  | none => false

theorem VRelE.numL_inv : ∀ {v : LBTerm} {w : Val}, VRelE T v w → ∀ n, v = LM.Init.numL T.iid n →
    w = .nat n
  | _, _, .box, n, hv => by cases n <;> cases hv
  | _, _, .zero, n, hv => by
    cases n with
    | zero => rfl
    | succ m => cases hv
  | _, _, .succ h, n, hv => by
    cases n with
    | zero => cases hv
    | succ m =>
      simp only [LM.Init.numL, LBTerm.app.injEq] at hv
      cases VRelE.numL_inv h m hv.2
      rfl
  | _, _, .ctor hi .., n, hv => by
    exfalso
    exact hi (numL_eq_mkApps hv.symm).1

theorem fsub_nil (t : LBTerm) : fsub List.nil t = t := by
  rw [fsub_eq]
  exact (fmap_congr t fun _ _ => rfl).trans (fmap_fvar t)

/-- **The root.** -/
theorem root_sim (hN : NatOK T) {cinv : Name → Option (InductiveId × Nat)} {fuel : Nat}
    {C : List (LBTerm × Name × Bool × List Bool)} {tb : LBTerm} {f : Name}
    (h : rootB T cinv fuel C tb f = true) (hC : ∀ c ∈ C, CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2)
    {n : Nat} (hev : LBEval defaultFlags T.lenv tb (LM.Init.numL T.iid n)) :
    ∃ k, evalDecl T.P k f = .ok (.nat n) := by
  unfold rootB at h
  split at h
  · rename_i d hd
    simp only [Bool.and_eq_true] at h
    obtain ⟨hp, h⟩ := h
    split at h
    · rename_i body hv
      have hE := chk_sound _ _ _ _ _ _ _ h
      have hI : Inv { T with ty := T.tyd f } List.nil List.nil List.nil List.nil := ⟨by simp, by simp⟩
      have hθ : ClosedS List.nil := fun _ _ h => by simp [tfind] at h
      obtain ⟨k, w, h1, h2, -, -⟩ := ecode_sim (T := { T with ty := T.tyd f }) hN hE List.nil
        List.nil _ hI (fun _ h => by cases h) hθ
        (fun _ _ h => by cases h) (fun c hc => by rw [fsub_nil]; exact (hC c hc).toTy)
        (by rw [fsub_nil]; exact hev)
      refine ⟨k, ?_⟩
      unfold evalDecl
      simp only [hd, hv, hp, if_true]
      rw [h1, VRelE.numL_inv h2 n rfl]
    · cases h
  · cases h

/-! ## The program -/

/-- **The check of a program** under a plan (`cn`, `cinv`, `es`). -/
def klCheck (lenv : GlobalDeclarations) (Q : Prog) (iid : InductiveId)
    (cn : InductiveId → Nat → Option Name) (cinv : Name → Option (InductiveId × Nat))
    (es : List Entry) (fuel : Nat) (tb : LBTerm) (f : Name) : Bool :=
  let T : Tab := ⟨lenv, Q.withSucc, iid, cn, fun _ => none, fun _ _ => none⟩
  natOKB T && lenvNoFVB lenv && entriesB T cinv fuel List.nil es &&
    rootB T cinv fuel (es.map Entry.call) tb f

/-- **Soundness of the check**: the kernel front's program evaluates to the numeral of `n`, so the
LCNF root evaluates to `.nat n`. -/
theorem klCheck_sound {lenv : GlobalDeclarations} {Q : Prog} {iid : InductiveId}
    {cn : InductiveId → Nat → Option Name} {cinv : Name → Option (InductiveId × Nat)}
    {es : List Entry} {fuel : Nat} {tb : LBTerm} {f : Name}
    (h : klCheck lenv Q iid cn cinv es fuel tb f = true) {n : Nat}
    (hev : LBEval defaultFlags lenv tb (LM.Init.numL iid n)) :
    ∃ k, evalDecl Q.withSucc k f = .ok (.nat n) := by
  unfold klCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hN := natOKB_sound (T := ⟨lenv, Q.withSucc, iid, cn, fun _ => none, fun _ _ => none⟩) (withSucc_succ Q) h1
  have hC := entriesB_sound hN (lenvNoFVB_sound h2) es List.nil h3 (by simp)
  exact root_sim (T := ⟨lenv, Q.withSucc, iid, cn, fun _ => none, fun _ _ => none⟩) hN h4 (by simpa using hC) hev

/-- **The root number from the check.** With the typed run of `lcnfCheck`, the check gives the
conclusion of `rootRelB_sound` without running the kernel front's program. -/
theorem rootNat?_of_klCheck {p : Front.Lcnf.LcnfProg} {lenv : GlobalDeclarations}
    {iid : InductiveId} {cn : InductiveId → Nat → Option Name}
    {cinv : Name → Option (InductiveId × Nat)} {es : List Entry} {fuel : Nat} {tb : LBTerm}
    (hk : Front.Lcnf.lcnfCheck p = true)
    (h : klCheck lenv (progOfComps (findConst p.pc.decls) p.comps) iid cn cinv es fuel tb p.f = true)
    {n : Nat} (hev : LBEval defaultFlags lenv tb (LM.Init.numL iid n)) :
    AllProg.rootNat? p = some n := by
  obtain ⟨k, hk'⟩ := klCheck_sound h hev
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
