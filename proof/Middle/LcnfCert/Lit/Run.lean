import Middle.LcnfCert.Lit.Pack
import Middle.AllProg.Kernel
import NaturalModel.AdeqUni.Eval
import LcnfProof.ProgModel.EraseLit

/-!
# The λ□ program of a program with large literals

The eraser refuses a literal above `peanoMaxLiteral`. Here one run of it on a term without large literals gives the λ□ program:

* the program has a definition `nm K : Nat := K` for each large literal `K` (`ks`);
* `Item`: a definition with large literals in the term that the eraser reads (its value or its pre-definition);
* the run erases `packT`: the main term and, for each item, its term with the literals as variables that are bound to the constants `nm K`
  (`wrapL`); in this run the items and the constants `nm K` have no bodies (`viewX`, `cfgX`);
* `LitRun.C` is the environment of the run with the bodies of the items, in which a large literal is the constant `nm K`, and with
  `binT K`, a term of the size of `log K`, as the body of `nm K`.

`LitRun.eval`: if the main term has the source value `n`, then the λ□ main term has the value `n` in `LitRun.C`. The program with the unary
numerals occurs only in the proof.
-/

open Lean Erasure EraseProof EraseProof.FixSubst EraseProof.Steps
open EraseProof.ProgModel.Gen (SameConsts erase_correct_ref)
open Metalean (Defeq EnvWF)
open Middle.AllProg
open NaturalModel.AdeqUni.Eval (IsNatVal natDeclB natDeclB_sound natIndE indIdOf_nat erases_natVal)

namespace LcnfGen.Lit

local notation "[]" => List.nil

/-- A definition with large literals. -/
structure Item where
  c : Name
  /-- its large literals -/
  ks : List Nat
  d : DefinitionVal
  /-- the eraser reads its pre-definition -/
  rc : Bool
  /-- the term that the eraser reads -/
  b : Lean.Expr

/-- The variable of the fixpoints. -/
def fixV : FVarId := ⟨`_lit_fix⟩

/-- What the program must have for an item. -/
structure ItemOK (p : AdeqProg) (decls : List ConstantInfo) (ks : List Nat) (it : Item) : Prop where
  find : findDecl decls it.c = some (.defnInfo it.d)
  lvl : it.d.levelParams = []
  sub : ∀ K ∈ it.ks, K ∈ ks
  term : (it.rc = false ∧ preDef? p.view p.cfg (.defnInfo it.d) = none ∧ it.b = it.d.value) ∨
    (it.rc = true ∧ preDef? p.view p.cfg (.defnInfo it.d) = some it.b)
  atom : (evalEnvOf p.view p.cfg decls).isAtom it.c = false
  cases : (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ it.c).isNone = true

/-- What the program must have for the constant of a literal. -/
structure LitOK (p : AdeqProg) (decls : List ConstantInfo) (nm : Nat → Name) (K : Nat) : Prop where
  find : ∃ d : DefinitionVal, findDecl decls (nm K) = some (.defnInfo d) ∧ d.value = .lit (.natVal K) ∧
    preDef? p.view p.cfg (.defnInfo d) = none
  cases : ((evalEnvOf p.view p.cfg decls).casesOn? (nm K)).isNone = true

/-- The body of an item from the erasure `r` of its term `wrapL nm ks b`, with the terms `s K` for the literals. -/
def itemBody (s : Nat → LBTerm) (it : Item) (r : LBTerm) : Option LBTerm :=
  if it.rc = true then (unwrapL s it.ks (constF (some (toKername it.c)) fixV r)).map fun u => .fix (List.cons ⟨fixDefName it.c, toBvar fixV 0 u, 0⟩ []) 0
  else unwrapL s it.ks r

/-- The term of the λ□ constant of a literal. -/
def litC (nm : Nat → Name) (K : Nat) : LBTerm := .const (toKername (nm K))

/-- The bodies of the items. -/
def itemTbl (nm : Nat → Name) : List (Item × LBTerm) → Option (List (Kername × LBTerm))
  | [] => some []
  | (it, r) :: l => match itemBody (litC nm) it r, itemTbl nm l with
    | some b, some t => some ((toKername it.c, b) :: t)
    | _, _ => none

/-- The bodies of all new constants. -/
def litTbl (nm : Nat → Name) (ks : List Nat) (t : List (Kername × LBTerm)) : List (Kername × LBTerm) :=
  ks.map (fun K => (toKername (nm K), binT natIndE K)) ++ t

/-- A table of bodies as a function. -/
def ofTbl (t : List (Kername × LBTerm)) (kn : Kername) : Option LBTerm := (t.find? (·.1 == kn)).map (·.2)

/-- The term of the run: the items' terms, and the main term as the last argument. -/
def runTerm (p : AdeqProg) (nm : Nat → Name) (its : List Item) : Lean.Expr :=
  packT ((.const ``Nat [], p.e) :: its.map fun it => (it.d.type, wrapL nm it.ks it.b))

/-- The check of a constant's body in the environment of the run. -/
def rankB (rank : Kername → Nat) (bd : Kername → Option LBTerm) (L : GlobalDeclarations) : Bool :=
  L.all fun e => match e.2 with
    | .constantDecl ⟨some b⟩ => (bd e.1).isSome || constsOK (fun k => decide (rank k < rank e.1)) b
    | _ => true

/-- The two constructors of `Nat` in the environment. -/
def natCtorsB (L : GlobalDeclarations) (i : InductiveId) : Bool :=
  (match lookupCtor L i 0 with
    | some (m, o, c) => m.npars == 0 && c.nargs == 0 && !o.propositional
    | none => false) &&
  match lookupCtor L i 1 with
    | some (m, o, c) => m.npars == 0 && c.nargs == 1 && !o.propositional
    | none => false

theorem natCtorsB_ok {L : GlobalDeclarations} {i : InductiveId} (h : natCtorsB L i = true) : NatCtors L i := by
  unfold natCtorsB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h0, h1⟩ := h
  constructor
  · split at h0
    · rename_i m o c hl
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h0
      exact ⟨m, o, c, hl, h0.1.1, h0.1.2, h0.2⟩
    · cases h0
  · split at h1
    · rename_i m o c hl
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
      exact ⟨m, o, c, hl, h1.1.1, h1.1.2, h1.2⟩
    · cases h1

/-- **A run of the eraser for a program with large literals**: the data and the checks. -/
structure LitRun (p : AdeqProg) where
  nm : Nat → Name
  ks : List Nat
  its : List Item
  /-- the closure of the main term and the items -/
  decls : List ConstantInfo
  L : GlobalDeclarations
  main : LBTerm
  hd : LBTerm
  tb : LBTerm
  rs : List LBTerm
  inl : List Kername
  tbl : List (Kername × LBTerm)
  rank : Kername → Nat
  bound : Nat
  logical : p.cfg.extern = .preferLogical
  typed : ∃ t T, TrM p.E p.B [] .nil [] (runTerm p nm its) t ∧ p.E[.nil] ⊢ t : T
  closure : collectDeps p.view p.cfg (runTerm p nm its) = .ok decls
  closureX : collectDeps (viewX p.view (its.map (·.c) ++ ks.map nm)) (cfgX p.cfg) (runTerm p nm its) = .ok decls
  erased : erasePure (viewX p.view (its.map (·.c) ++ ks.map nm)) (cfgX p.cfg) decls (runTerm p nm its) = .ok (.untyped L (some main), inl)
  split : splitR (its.length + 1) main = some (hd, tb :: rs)
  zero : zeroUnder hd = some natIndE
  litsOK : ∀ K ∈ ks, LitOK p decls nm K
  itemsOK : ∀ it ∈ its, ItemOK p decls ks it
  depth : ∀ e ∈ its.zip rs, letDepth e.1.ks.length e.2 = true ∧
    constsOK (fun k => decide (rank k < rank (toKername e.1.c))) (if e.1.rc = true then constF (some (toKername e.1.c)) fixV e.2 else e.2) = true
  table : itemTbl nm (its.zip rs) = some tbl
  ranks : rankB rank (ofTbl (litTbl nm ks tbl)) L = true
  rankMain : constsOK (fun k => decide (rank k < bound)) tb = true
  ctors : natCtorsB L natIndE = true
  natD : natDeclB decls = true
  declared : ∀ K ∈ ks, (lookupConst L (toKername (nm K))).isSome = true

/-- The λ□ environment of the program. -/
def LitRun.C {p : AdeqProg} (r : LitRun p) : GlobalDeclarations := setBodies (ofTbl (litTbl r.nm r.ks r.tbl)) r.L

/-! ## Tables -/

theorem ofTbl_rel {R : LBTerm → LBTerm → Prop} {tF tC : List (Kername × LBTerm)}
    (h : List.Forall₂ (fun a b => a.1 = b.1 ∧ R a.2 b.2) tF tC) (kn : Kername) :
    (ofTbl tF kn = none ∧ ofTbl tC kn = none) ∨ ∃ b b', ofTbl tF kn = some b ∧ ofTbl tC kn = some b' ∧ R b b' := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons a b l l' hab _ ih =>
    unfold ofTbl at ih ⊢
    rw [List.find?_cons, List.find?_cons, hab.1]
    cases b.1 == kn with
    | true => exact .inr ⟨a.2, b.2, rfl, rfl, hab.2⟩
    | false => exact ih

theorem ofTbl_mem {t : List (Kername × LBTerm)} {kn : Kername} {b : LBTerm} (h : ofTbl t kn = some b) : (kn, b) ∈ t := by
  unfold ofTbl at h
  obtain ⟨⟨k, b'⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 h
  have h1 := List.find?_some hf
  have h1 : (k == kn) = true := h1
  rw [← StateLemmas.kername_eq_of_beq h1]
  exact List.mem_of_find?_eq_some hf

/-! ## One item -/

section
variable {p : AdeqProg} {decls : List ConstantInfo} {L : GlobalDeclarations} {σ' : EvalEnv} {rank : Kername → Nat}

/-- What the proof needs of a new body. -/
structure BodyOK (p : AdeqProg) (decls : List ConstantInfo) (L : GlobalDeclarations) (σ' : EvalEnv) (rank : Kername → Nat)
    (e : Kername × LBTerm) : Prop where
  decl : ∃ c ci, e.1 = toKername c ∧ findDecl decls c = some ci ∧
    ErasesDecl p.E p.B (evalEnvOf p.view p.cfg decls) ci ⟨some e.2⟩
  deps : ErasesDeps p.E p.B σ' L e.2
  rank : constsOK (fun k => decide (rank k < rank e.1)) e.2 = true
  closed : closedn 0 e.2 = true
  nofv : ∀ y, hasFVar y e.2 = false

theorem axiomatized_logical {view : EnvView} {cfg : ErasureConfig} (h : cfg.extern = .preferLogical) (ci : ConstantInfo) :
    axiomatized view cfg ci = false := by
  unfold axiomatized
  rw [h]
  exact Bool.and_false _

theorem litBody_ok {nm : Nat → Name} {K : Nat} (hlog : p.cfg.extern = .preferLogical) (hK : LitOK p decls nm K)
    (hid : IndIdOf (evalEnvOf p.view p.cfg decls) ``Nat = some natIndE) (hz : ErasesDeps p.E p.B σ' L (.construct natIndE 0 [])) :
    BodyOK p decls L σ' rank (toKername (nm K), LM.Init.numL natIndE K) := by
  obtain ⟨⟨d, h1, h2, h3⟩, -⟩ := hK
  refine ⟨⟨nm K, _, rfl, h1, ?_⟩, erasesDeps_numL hz K, constsOK_numL _ K, ?_, fun y => numL_noFVar _ y K⟩
  · refine .inr (.inl ⟨axiomatized_logical hlog _, h3, _, rfl, ?_⟩)
    rw [h2, ← natLB_numL]
    exact NaturalModel.LitSmall.erases_lit hid K
  · induction K with
    | zero => rfl
    | succ K _ =>
      have : ∀ k, closedn 0 (LM.Init.numL natIndE k) = true := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => simp [LM.Init.numL, closedn, closednL, ih]
      exact this _

/-- **The body of an item, with numerals, is an erasure of its definition.** -/
theorem itemBody_ok (H : AdeqHypB p) (hlog : p.cfg.extern = .preferLogical) (hsub : SubEnv decls p.P) (hinj : KernameInj decls)
    (hprs : ∀ ci ∈ decls, ∀ q, preDef? p.view p.cfg ci = some q →
      (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone → ConstsIn (fun c => (findDecl decls c).isSome) q)
    (hax : σ'.AxLe (evalEnvOf p.view p.cfg decls)) {nm : Nat → Name} {ks : List Nat} (hks : ∀ K ∈ ks, LitOK p decls nm K)
    (hid : IndIdOf (evalEnvOf p.view p.cfg decls) ``Nat = some natIndE) (hz : ErasesDeps p.E p.B σ' L (.construct natIndE 0 []))
    {it : Item} (hit : ItemOK p decls ks it) {r : LBTerm} {t T : Metalean.Expr p.ζ 0 0} (ht : TrM p.E p.B [] .nil [] (wrapL nm it.ks it.b) t)
    (hT : p.E[.nil] ⊢ t : T) (her : Erases p.E p.B [] σ' .nil [] (wrapL nm it.ks it.b) r) (hdeps : ErasesDeps p.E p.B σ' L r)
    (hdepth : letDepth it.ks.length r = true)
    (hrank : constsOK (fun k => decide (rank k < rank (toKername it.c))) (if it.rc = true then constF (some (toKername it.c)) fixV r else r) = true) :
    ∃ b, itemBody (LM.Init.numL natIndE) it r = some b ∧ BodyOK p decls L σ' rank (toKername it.c, b) := by
  obtain ⟨c, iks, d, rc, b₀⟩ := it
  obtain ⟨hf, hlv, hsubK, hterm, hat, hco⟩ := hit
  obtain ⟨⟨dn, lp, ty⟩, val, hints, safety, all⟩ := d
  dsimp only at *
  subst hlv
  set σ := evalEnvOf p.view p.cfg decls with hσ
  have haxF : ∀ ci, σ.axiomatized ci = false := fun ci => axiomatized_logical hlog ci
  have hfP := Extend.findDecl_sub hsub hf
  obtain ⟨hmP, hname⟩ := findDecl_eq_some hfP
  replace hname : dn = c := hname
  subst hname
  obtain ⟨η, hB, hval⟩ := H.henv.lookup_def hfP
  have hun : ∀ K ∈ iks, ∃ ci, σ.unfold? (nm K) = some (ci, .lit (.natVal K)) := fun K hK => by
    obtain ⟨⟨d, h1, h2, h3⟩, h4⟩ := hks K (hsubK K hK)
    refine ⟨.defnInfo d, ?_⟩
    unfold EvalEnv.unfold?
    rw [show σ.decls = decls from rfl, h1]
    have h5 : σ.recPre? (.defnInfo d) = none := h3
    have h6 : σ.casesOn? (nm K) = none := by simpa using h4
    simp [haxF, h5, h6, h2]
  obtain ⟨u, hu⟩ := unwrapL_some (LM.Init.numL natIndE) iks hdepth
  have her' := her.mono_ax hax
  rcases hterm with ⟨rfl, hpre, rfl⟩ | ⟨rfl, hpre⟩
  · have hvalT : ∃ v, TrM p.E p.B [] .nil [] b₀ v := ⟨_, hval⟩
    obtain ⟨v, hvT⟩ := hvalT
    have hE := wrapL_erases (lps := []) H.henv H.hwf hsub hid (by simpa using AbsFV.TrM.lbv hvT) iks hun ht hT her' hu
    refine ⟨u, hu, ⟨dn, _, rfl, hf, .inr (.inl ⟨haxF _, hpre, u, rfl, hE⟩)⟩, erasesDeps_unwrapL hz iks hdeps hu, ?_, by simpa using Erases.closed hvT hE,
      fun y => ?_⟩
    · exact constsOK_unwrapL _ iks (by simpa using hrank) hu
    · cases hy : hasFVar y u with
      | false => rfl
      | true => exact (Erases.hasFVar_of hE (fun _ => False) (by simp [MLCtx.findFix])
          (KFV.of_fvarsIn (AbsFV.FVarsIn.mono (fun _ h => by simp [MLCtx.findF] at h) hvT.fvarsIn)) y hy).elim
  · obtain ⟨hself, -, -, -, -, -, -, hcas, q, -, hq, -, -⟩ := H.hpre.pre _ hmP b₀ hpre
    have hca := hcas dn hself
    have hcoI := hprs _ (findDecl_eq_some hf).1 b₀ hpre hco
    have hE := wrapL_erases (lps := []) H.henv H.hwf hsub hid (by simpa using AbsFV.TrM.lbv hq) iks hun ht hT her' hu
    have hfvpre : FVarsIn (fun _ => False) b₀ := AbsFV.FVarsIn.mono (fun _ h => by simp [MLCtx.findF] at h) hq.fvarsIn
    have hT₀ : ∀ {n : Nat} (Γ : Metalean.Ctx p.ζ 0 0 n) (Δ : MLCtx p.ζ 0 n),
        TrM p.E p.B [] Γ Δ (.const dn []) (.const η (fun i => i.elim0)) := fun Γ Δ =>
      .const hB (by simp [TrLevels])
    have hx : MLCtx.findFix (List.cons (some fixV, .vfix (.const η (fun i => i.elim0))) [] : MLCtx p.ζ 0 0) fixV = some (.const η (fun i => i.elim0)) := by
      simp [MLCtx.findFix, MLDecl.fixVal?]
    have hF := Erases.toFixVarO (lps := []) (x := fixV) (c₀ := dn) (us₀ := []) (fun c ci h => (AbsFV.closed_types H.henv hsub c ci h).2) hat hT₀ hE
      (some (toKername dn)) _ (.inr rfl) (by simp [MLCtx.findFix]) hx (SimRecPre.drop_nil fixV _)
      (AbsFV.FVarsIn.mono (fun _ h => h.elim) hfvpre) (fun c us h => by
        rcases h with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
        · exact ConstAtE.of_constAt hca
        · exact constAtE_of_not (fun h => h1 (hinj c dn h (by rw [hf]; rfl) h2)) hcoI)
    set u' := constF (some (toKername dn)) fixV u with hu'
    have hun' : unwrapL (LM.Init.numL natIndE) iks (constF (some (toKername dn)) fixV r) = some u' :=
      constF_unwrapL (fun k => constF_numL _ k) iks hu
    have hcl0 : closedn 0 u' = true := by
      have hqd : TrM p.E p.B [] .nil (List.cons (some fixV, .vfix (.const η (fun i => i.elim0))) []) b₀ q :=
        TrM.dropF hq (SimRecPre.drop_nil fixV _) (AbsFV.FVarsIn.mono (fun _ h => h.elim) hfvpre)
      simpa using Erases.closed hqd hF
    have hcl1 : closedn 1 (toBvar fixV 0 u') = true := closedn_toBvar fixV u' 0 hcl0
    have hnf : ∀ y, hasFVar y (toBvar fixV 0 u') = false := fun y => by
      cases hy : hasFVar y (toBvar fixV 0 u') with
      | false => rfl
      | true =>
        obtain ⟨h1, h2⟩ := hasFVar_toBvar fixV y u' 0 hy
        refine (h2 (Erases.hasFVar_of hF (fun z => z = fixV) (fun z t hz => ?_) (KFV.of_fvarsIn (AbsFV.FVarsIn.mono (fun _ h => h.elim) hfvpre)) y h1)).elim
        by_contra hne
        have hb : (fixV == z) = false := by
          cases h' : fixV == z
          · rfl
          · exact absurd ((fvarId_beq_iff fixV z).mp h').symm hne
        simp [MLCtx.findFix, hb] at hz
    refine ⟨.fix (List.cons ⟨fixDefName dn, toBvar fixV 0 u', 0⟩ []) 0, by simp [itemBody, hun'],
      ⟨dn, _, rfl, hf, ErasesDecl.single rfl hf (haxF _) hpre hca ⟨q, hq⟩ (hT₀ _ _) hF hcl1 hnf⟩, ?_, ?_, ?_, ?_⟩
    · refine .fix fun e he => ?_
      cases he with
      | head => exact ErasesDeps.toBvar (erasesDeps_unwrapL hz iks (LcnfGen.Lit.ErasesDeps.constF hdeps) hun') 0
      | tail _ h => cases h
    · have := constsOK_toBvar fixV u' 0 (constsOK_unwrapL natIndE iks (by simpa using hrank) hun')
      simp [constsOK, constsOKD, this]
    · simp [closedn, closednD, hcl1]
    · intro y; simp [hasFVar, hasFVarD, hnf y]

end

/-! ## The two tables: with numerals, and with compact terms -/

theorem letDepth_constF {o : Option Kername} {x : FVarId} : ∀ (n : Nat) (t : LBTerm), letDepth n t = true → letDepth n (constF o x t) = true
  | 0, _, _ => rfl
  | n + 1, t, h => by
    cases t with
    | letIn na v b => simp only [constF, letDepth] at h ⊢; exact letDepth_constF n b h
    | _ => cases h

/-- The bodies of an item with numerals and with compact terms are related. -/
theorem itemBody_rel {C : GlobalDeclarations} {nm : Nat → Name} {it : Item} {r b b' : LBTerm}
    (hs : ∀ K ∈ it.ks, LBEval defaultFlags C (litC nm K) (LM.Init.numL natIndE K)) (hd : letDepth it.ks.length r = true)
    (hb : itemBody (LM.Init.numL natIndE) it r = some b) (hb' : itemBody (litC nm) it r = some b') : LitR C natIndE b b' := by
  have hs' : ∀ K ∈ it.ks, closedn 0 (litC nm K) = true ∧ (∀ y, hasFVar y (litC nm K) = false) ∧
      LBEval defaultFlags C (litC nm K) (LM.Init.numL natIndE K) := fun K hK => ⟨rfl, fun _ => rfl, hs K hK⟩
  unfold itemBody at hb hb'
  split at hb
  · rename_i hrc
    rw [ite_eq_left hrc] at hb'
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 hb'
    obtain ⟨u₁, h1, h2⟩ := unwrapL_rel it.ks hs' (.refl _) (letDepth_constF _ _ hd) hu'
    cases hu.symm.trans h1
    exact .fix (.cons (LitR.toBvar h2 0) .nil)
  · rename_i hrc
    rw [ite_eq_right hrc] at hb'
    obtain ⟨u₁, h1, h2⟩ := unwrapL_rel it.ks hs' (.refl _) hd hb'
    cases hb.symm.trans h1
    exact h2

theorem itemTbl_rel {C : GlobalDeclarations} {nm : Nat → Name} {Q : Kername × LBTerm → Prop} :
    ∀ {l : List (Item × LBTerm)} {t : List (Kername × LBTerm)}, itemTbl nm l = some t →
      (∀ e ∈ l, (∀ K ∈ e.1.ks, LBEval defaultFlags C (litC nm K) (LM.Init.numL natIndE K)) ∧ letDepth e.1.ks.length e.2 = true ∧
        ∃ b, itemBody (LM.Init.numL natIndE) e.1 e.2 = some b ∧ Q (toKername e.1.c, b)) →
      (∃ tF, List.Forall₂ (fun a b => a.1 = b.1 ∧ LitR C natIndE a.2 b.2) tF t ∧ ∀ e ∈ tF, Q e) ∧
        t.map (·.1) = l.map fun e => toKername e.1.c
  | [], t, h, _ => by cases h; exact ⟨⟨[], .nil, fun _ h => nomatch h⟩, rfl⟩
  | (it, r) :: l, t, h, hl => by
    unfold itemTbl at h
    split at h
    · rename_i b' t' hb' ht'
      cases h
      obtain ⟨⟨tF, h1, h2⟩, h3⟩ := itemTbl_rel ht' fun e he => hl e (.tail _ he)
      obtain ⟨hs, hd, b, hb, hq⟩ := hl (it, r) (.head _)
      refine ⟨⟨(toKername it.c, b) :: tF, .cons ⟨rfl, itemBody_rel hs hd hb hb'⟩ h1, fun e he => ?_⟩, by simp [h3]⟩
      cases he with
      | head => exact hq
      | tail _ he => exact h2 e he
    · cases h

theorem ofTbl_none {t : List (Kername × LBTerm)} {kn : Kername} (h : ofTbl t kn = none) : kn ∉ t.map (·.1) := by
  intro hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
  have h1 := Option.map_eq_none_iff.1 h
  have := List.find?_eq_none.1 h1 e he
  exact this (StateLemmas.kername_beq_self _)

/-! ## The run is correct -/

theorem forall₂_zip {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') :
    ∀ e ∈ l.zip l', R e.1 e.2 := by
  induction h with
  | nil => intro e he; cases he
  | cons h _ ih =>
    intro e he
    cases he with
    | head => exact h
    | tail _ he => exact ih e he

theorem forall₂_zip_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') :
    (l.zip l').map (·.1) = l := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The view and the configuration of the run read the same pre-definitions, so `PreDefsB` holds for them. -/
theorem preDefsB_viewX {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    (henv : ProgEnv P ζ E B) (h : PreDefsB E B view cfg P) (ext : List Name) : PreDefsB E B (viewX view ext) (cfgX cfg) P := by
  have e := preDef?_viewX view cfg ext
  refine ⟨fun d hd => ?_, fun d hd => ?_, fun ci hci q hq => ?_⟩
  · rw [e]; exact h.single d hd
  · rcases h.single d hd with h1 | h1
    · exact .inl (by rw [h1]; rfl)
    refine (h.cases d hd).imp id fun ⟨h2, h3⟩ => ?_
    have hf : findDecl P d.name = some (.defnInfo d) := by
      cases hc : findDecl P d.name with
      | none =>
        unfold findDecl at hc
        exact absurd (List.find?_eq_none.1 hc _ hd) (by simp [ConstantInfo.name, ConstantInfo.toConstantVal])
      | some ci =>
        obtain ⟨hm, hn⟩ := findDecl_eq_some hc
        rw [List.inj_on_of_nodup_map (ProgEnv.fresh henv) hm hd hn]
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h1
    -- the eraser reads the pre-definition, so evaluation does not unfold the constant, whatever its marks are
    have hu : ∀ ax : ConstantInfo → Bool, EvalEnv.unfold? ⟨P, ax, preDef? view cfg⟩ d.name = none := fun ax => by
      unfold EvalEnv.unfold?
      dsimp only
      rw [hf]
      simp [hq]
    unfold evalEnvOf at h2 h3 ⊢
    rw [e]
    refine ⟨h2, ?_⟩
    unfold EvalEnv.isAtom at h3 ⊢
    rw [hu] at h3 ⊢
    exact h3
  · rw [e] at hq
    simp only [e]
    exact h.pre ci hci q hq

/-- **The λ□ program of a run computes the value of the main term.** -/
theorem LitRun.eval {p : AdeqProg} (H : AdeqHypB p) (hN : natDeclB p.P = true) (r : LitRun p) {v : Lean.Expr} {n : Nat}
    (hev : SrcEval (evalEnvOf p.view p.cfg p.P) (SrcConv p.E p.B []) p.e v) (hv : IsNatVal v n) :
    LBEval defaultFlags r.C r.tb (LM.Init.numL natIndE n) := by
  obtain ⟨t, T, ht, hT⟩ := r.typed
  have hsub := collectDeps_sub H.henv H.hview H.hpre ht r.closure
  obtain ⟨hinj, -, -, -, -, -, -, -, -, -, hprs⟩ := collectDeps_spec H.henv H.hview H.hpre ht r.closure
  -- the run
  set ext := r.its.map (·.c) ++ r.ks.map r.nm with hext
  have hpreX := preDefsB_viewX H.henv H.hpre ext
  obtain ⟨L', tb', e, her, hdeps, hlc⟩ := erasePure_erases H.henv H.hwf (view := viewX p.view ext) (cfg := cfgX p.cfg) H.hview hpreX ht ⟨T, hT⟩
    r.closureX r.erased
  cases e
  set σ := evalEnvOf p.view p.cfg r.decls with hσ
  set σ' := evalEnvOf (viewX p.view ext) (cfgX p.cfg) r.decls with hσ'
  have hax : σ'.AxLe σ := ⟨rfl, preDef?_viewX p.view p.cfg ext, fun ci h => by
    rw [show σ.axiomatized ci = false from axiomatized_logical r.logical ci] at h; cases h⟩
  have hid : IndIdOf σ ``Nat = some natIndE := indIdOf_nat (natDeclB_sound r.natD) _ _
  -- the terms of the run
  have hh : ∀ c us, (packHead (((Lean.Expr.const ``Nat [], p.e) :: r.its.map fun it => (it.d.type, wrapL r.nm it.ks it.b)).map (·.1)).reverse).getAppFn ≠
      .const c us := packHead_getAppFn (by simp)
  have hlen : (((Lean.Expr.const ``Nat [], p.e) :: r.its.map fun it => (it.d.type, wrapL r.nm it.ks it.b)).map (·.2)).length = r.its.length + 1 := by simp
  have hall := packR_erases hh her (by rw [hlen]; exact r.split)
  obtain ⟨hdH, hdA⟩ := splitR_deps hdeps r.split
  have hz : ErasesDeps p.E p.B σ' r.L (.construct natIndE 0 []) := zeroUnder_deps hdH r.zero
  have hty := packR_typed hh ht hT
  rw [List.map_cons, List.map_map] at hall
  obtain ⟨her₀, hers⟩ := List.forall₂_cons.1 hall
  rw [List.forall₂_map_left_iff] at hers
  -- the literals in the computed environment
  have hNC : NatCtors r.C natIndE := (natCtorsB_ok r.ctors).setBodies
  have hlit : ∀ K ∈ r.ks, LBEval defaultFlags r.C (litC r.nm K) (LM.Init.numL natIndE K) := fun K hK => by
    obtain ⟨cb, hcb⟩ := Option.isSome_iff_exists.1 (r.declared K hK)
    have hb : ofTbl (litTbl r.nm r.ks r.tbl) (toKername (r.nm K)) = some (binT natIndE K) := by
      cases hc : ofTbl (litTbl r.nm r.ks r.tbl) (toKername (r.nm K)) with
      | none =>
        refine absurd ?_ (ofTbl_none hc)
        simp only [litTbl, List.map_append, List.map_map, List.mem_append, List.mem_map, Function.comp_apply]
        exact .inl ⟨K, hK, rfl⟩
      | some b =>
        unfold ofTbl litTbl at hc
        rw [List.find?_append] at hc
        have hsome : (List.find? (fun e => e.1 == toKername (r.nm K)) (r.ks.map fun K => (toKername (r.nm K), binT natIndE K))).isSome = true := by
          rw [List.find?_isSome]
          exact ⟨_, List.mem_map.2 ⟨K, hK, rfl⟩, StateLemmas.kername_beq_self _⟩
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hsome
        rw [he] at hc
        cases hc
        obtain ⟨K', hK', rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some he)
        have h1 := List.find?_some he
        have h1 : (toKername (r.nm K') == toKername (r.nm K)) = true := h1
        obtain ⟨⟨d', a1, a2, -⟩, -⟩ := r.litsOK K' hK'
        obtain ⟨⟨d, b1, b2, -⟩, -⟩ := r.litsOK K hK
        have h2 := hinj (r.nm K') (r.nm K) (by rw [a1]; rfl) (by rw [b1]; rfl) (StateLemmas.kername_eq_of_beq h1)
        rw [h2, b1] at a1
        cases a1
        rw [b2] at a2
        cases a2
        rfl
    refine .delta (decl := ⟨some (binT natIndE K)⟩) ?_ rfl (binT_eval hNC K)
    rw [LitRun.C, lookupConst_setBodies, hcb, Option.map_some, hb]
  -- the two tables
  have hprs' : ∀ ci ∈ r.decls, ∀ q, preDef? p.view p.cfg ci = some q →
      (EvalEnv.casesOn? ⟨r.decls, fun _ => false, fun _ => none⟩ ci.name).isNone → ConstsIn (fun c => (findDecl r.decls c).isSome) q :=
    fun ci hci q hq hco => (hprs ci hci q hq hco).1
  obtain ⟨⟨tF, hrel, hok⟩, hkeys⟩ := itemTbl_rel (C := r.C) (Q := BodyOK p r.decls r.L σ' r.rank) r.table fun e he => by
    obtain ⟨hd, hrk⟩ := r.depth e he
    have hit := r.itemsOK e.1 (List.of_mem_zip he).1
    obtain ⟨tw, Tw, htw, hTw⟩ := hty (wrapL r.nm e.1.ks e.1.b) (by
      simp only [List.map_cons, List.map_map]
      exact .tail _ (List.mem_map.2 ⟨e.1, (List.of_mem_zip he).1, rfl⟩))
    exact ⟨fun K hK => hlit K (hit.sub K hK), hd, itemBody_ok H r.logical hsub hinj hprs' hax r.litsOK hid hz hit htw hTw (forall₂_zip hers e he)
      (hdA _ (.tail _ (List.of_mem_zip he).2)) hd hrk⟩
  set tFA := r.ks.map (fun K => (toKername (r.nm K), LM.Init.numL natIndE K)) ++ tF with htFA
  have hrelA : List.Forall₂ (fun a b => a.1 = b.1 ∧ LitR r.C natIndE a.2 b.2) tFA (litTbl r.nm r.ks r.tbl) := by
    refine List.rel_append ?_ hrel
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun K _ => ⟨rfl, .lit rfl (binT_closed natIndE 0 K).1 (binT_closed natIndE 0 K).2 (binT_eval hNC K)⟩
  have hokA : ∀ e ∈ tFA, BodyOK p r.decls r.L σ' r.rank e := fun e he => by
    rcases List.mem_append.1 he with he | he
    · obtain ⟨K, hK, rfl⟩ := List.mem_map.1 he
      exact litBody_ok r.logical (r.litsOK K hK) hid hz
    · exact hok e he
  have hbd := ofTbl_rel hrelA
  -- the dependencies with all bodies
  have hdepsF : ErasesDeps p.E p.B σ (setBodies (ofTbl tFA) r.L) r.tb := by
    refine ErasesDeps.addBodies hax (rank := r.rank) (fun kn cb b hl hn hb => ?_) (fun c ci hc _ hn => ?_) (fun c ci b hc hb => ?_) r.bound
      (hdA _ (.head _)) r.rankMain
    · have hnC : ofTbl (litTbl r.nm r.ks r.tbl) kn = none := by
        rcases hbd kn with ⟨-, h⟩ | ⟨b₁, _, h, -⟩
        · exact h
        · rw [hn] at h; cases h
      unfold lookupConst at hl
      split at hl
      · rename_i kn' cb' hf
        cases hl
        have h1 := List.find?_some hf
        have h1 : (kn' == kn) = true := h1
        cases StateLemmas.kername_eq_of_beq h1
        have := List.all_eq_true.1 r.ranks _ (List.mem_of_find?_eq_some hf)
        obtain ⟨cbb⟩ := cb
        cases hb
        simpa [hnC] using this
      · cases hl
    · rw [show σ.axiomatized ci = false from axiomatized_logical r.logical ci]
      have hname := (findDecl_eq_some hc).2
      have hne : ext.contains ci.name = false := by
        rw [Bool.eq_false_iff]
        intro hm
        have hm := List.contains_iff_mem.1 hm
        have hnC : ofTbl (litTbl r.nm r.ks r.tbl) (toKername c) = none := by
          rcases hbd (toKername c) with ⟨-, h⟩ | ⟨b₁, _, h, -⟩
          · exact h
          · rw [hn] at h; cases h
        refine ofTbl_none hnC ?_
        rw [hname] at hm
        rw [litTbl, List.map_append, hkeys, List.mem_append]
        rcases List.mem_append.1 hm with hm | hm
        · refine .inr ?_
          obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hm
          have := forall₂_zip_left hers
          rw [← this] at hit
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hit
          exact List.mem_map.2 ⟨e, he, rfl⟩
        · obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hm
          exact .inl (by rw [List.map_map]; exact List.mem_map.2 ⟨K, hK, rfl⟩)
      show axiomatized (viewX p.view ext) (cfgX p.cfg) ci = false
      unfold axiomatized
      rw [show (viewX p.view ext).isExtern ci.name = false from hne]
      simp
    · have hB := hokA _ (ofTbl_mem hb)
      obtain ⟨c', ci', h1, h2, h3⟩ := hB.decl
      have h1 : toKername c = toKername c' := h1
      have hc : findDecl r.decls c = some ci := hc
      cases hinj c c' (by rw [hc]; rfl) (by rw [h2]; rfl) h1
      rw [hc] at h2
      cases h2
      exact ⟨h3, hB.deps, hB.rank⟩
  have hlcF : LenvClosed (setBodies (ofTbl tFA) r.L) := LenvClosed.setBodies hlc fun kn b hb =>
    ⟨(hokA _ (ofTbl_mem hb)).closed, (hokA _ (ofTbl_mem hb)).nofv⟩
  -- the value
  obtain ⟨te, Te, hte, hTe⟩ := hty p.e (.head _)
  obtain ⟨vb, hvb, hlb⟩ := erase_correct_ref (lps := []) H.henv H.hwf H.hview H.hpre ht r.closure (e := p.e)
    (fun q hc => packR_consts hc _ (.head _)) hte ⟨_, hTe⟩ (her₀.mono_ax hax) hdepsF hlcF hev
  cases erases_natVal H.henv H.hwf H.hview (natDeclB_sound hN) hv hvb
  exact LitR.eval_nat (envLit_setBodies (natCtorsB_ok r.ctors) hbd) (.refl r.tb) hlb

end LcnfGen.Lit
