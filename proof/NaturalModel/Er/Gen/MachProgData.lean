import NaturalModel.Er.Gen.MachProg
import NaturalModel.Er.Gen.KleeneAccept

/-!
# The value of a program between types of data, on machine numbers

* `value_data`: an accepted program whose source is the Lean function `g` (`Denotes`) takes each realizer of `x` to a realizer of `g x`, in the
  evaluation with machine numbers. It is `realizes_checked` over the certificate of the machine programs (`cert_of_check`), and then the simulation `sim`.
* `acceptDataM`, `data_of_acceptDataM`: the same with computed premises, as `acceptFunM` and `fun_of_acceptFunM`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Mach

open Lean Erasure EraseProof AsmNat KleeneReal
open Metalean (EnvWF Env Sigs Head Defeq)
open EraseProof.ProgModel.Gen
open EraseProof.Test.NVL (nSig nBlock)
open LcnfProof.PassB.N (axResOKB)
open NaturalModel.SetModel.Real (Ev)
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.E4.Gen
open NaturalModel.Struct3.Anon (an mapLenvA)

universe u

variable {ζ : Sigs}

section value
variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
include hm hi

/-- **An accepted program between types of data computes its Lean function on machine numbers.** `a`: a realizer of `x` with unary numerals, `a'`: the same
with machine numbers. -/
theorem value_data {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} {T : Prop} {LU L : GlobalDeclarations}
    (EU : EnvUR T LU L) (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B)
    (hTM : NaturalModel.Tower.Cmp.TowerModels hm hi E)
    {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock)
    (hctors : natCtorsB P = true) (hops : OpsSound E B) (hadd : (B ``Nat.add).isSome = true)
    {decls : List ConstantInfo} (hsub : SubEnv decls P) (hnat : natCk decls LU = true) (hck : opsCk decls LU = true)
    {S₀ : List At} {sws : List SelfW} {X : Bool → Type} {d : ∀ i, Data ζ (X i)}
    (hd : ∀ {N : Names ζ}, NamesOfG P B N → DeclaredBlock (mapLenvA LU) N ηN false →
      ∀ i, (d i).OK.{u} E N (declAllow (mapLenvA LU) N (KeptBy B (S₀ ++ opsAt LU))))
    {e : Lean.Expr} {t : Metalean.Expr ζ 0 0} (he : TrM E B .nil .nil .nil e t)
    (ht : E[.nil] ⊢ t : KleeneReal.tm (fun i => (d i).T) (.arr (.data false) (.data true)))
    {u q : LBTerm} (hu : UR T u q) (hcl : closedn 0 u = true) (h : checkProgM walkY (youngB B) decls LU S₀ sws e u = .ok ())
    {g : X false → X true} (hg : Denotes.{u} E d (.arr (.data false) (.data true)) g t) {x : X false} {a a' : LBTerm} (hx : (d false).re x a)
    (ha : EvU (mapLenvA LU) a a) (hac : closedn 0 a = true) (haa : UR T a a') :
    ∃ v w, (d true).re (g x) v ∧ EvM L (.app q a') w ∧ UR T v w := by
  obtain ⟨hS, hmain⟩ := checkProgM_ok h
  obtain ⟨N, nf, H, hN, hSu, ⟨-, -, hdecl⟩, hM, C⟩ := cert_of_check hm hi EU henv hE hQ hTM hNat hn hctors hops hadd hsub hnat hck hS
  have hk := fun i => (hd hN hdecl i).sem (BlockKB.SR hm hi _) _ _ hM C.sound C.blocks (ctorFree_tower hm hi hE hM)
  choose D hD using hk
  have h0 := erG_closed _ C.wf C.sound C.sys (headLaws_of_src C.wf C.sound C.sys C.blocks C.given C.src)
    (mainM_of_check EU henv hE hQ hN hsub hSu hmain he ⟨_, ht⟩) ht
  rw [(tm_sem hE C.sound (fun i => (hd hN hdecl i).ty) _).2] at h0
  obtain ⟨r, hr, -, -, hk⟩ := CompR.get ((lean_of_model D h0).2 g (hg _ _ _ hM C.sound D hD))
  have hva : Val (ρU (mapLenvA LU) (strictGood_RU EU.mapA)) a := ⟨⟨ha, fun w hw => NaturalModel.SetModel.Real.Ev.det hw ha⟩, hac⟩
  obtain ⟨v, hv, -, hre⟩ := CompR.get (hk x a hva (by show (D false).re x a; rw [(hD false).1]; exact hx))
  have hev : EvU (mapLenvA LU) (.app (an u) a) v :=
    ((NaturalModel.SetModel.Real.evalHyps_holds (ρ := ρU (mapLenvA LU) (strictGood_RU EU.mapA))).appSplit _ _ _).2 ⟨r, a, hr, ha, hv⟩
  obtain ⟨w, hw, hvw⟩ := sim EU.mapA hev (.app q a') (.app hu.an haa) (by simp [closedn, closedn_an, hcl, hac])
  exact ⟨v, w, by have : (D true).re (g x) v := hre; rwa [(hD true).1] at this, hw, hvw⟩

end value

/-! ## The computed premises -/

/-- The declarations against which the type of data `T` is checked. The block of `Nat` is the one of the decoded program, and no other type may use its
name. -/
def lenvAt (L : GlobalDeclarations) (T : Name) : GlobalDeclarations :=
  if T = ``Nat then .cons (natK, natDecl) .nil else L.filter fun d => d.1 != natK

theorem lookupInd_filter {L : GlobalDeclarations} {i : InductiveId} {r} (h : lookupInd (L.filter fun d => d.1 != natK) i = some r) :
    i.mutualBlockName ≠ natK ∧ lookupInd L i = some r := by
  unfold lookupInd at h ⊢
  rw [List.find?_filter] at h
  by_cases hi : i.mutualBlockName = natK
  · rw [List.find?_eq_none.2 (by rintro ⟨n, d⟩ -; simp [hi])] at h
    cases h
  · refine ⟨hi, ?_⟩
    rwa [show (fun d : Kername × GlobalDecl => decide ((d.1 != natK) = true ∧ (d.1 == i.mutualBlockName) = true)) =
      fun d => d.1 == i.mutualBlockName from funext fun d => by
        by_cases hd : d.1 = i.mutualBlockName
        · simp [hd, hi]
        · simp [hd]] at h

/-- The types of data have their names and declarations in the decoded program. -/
theorem named_of_lenvAt {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} {T : Prop} {LU L : GlobalDeclarations} (EU : EnvUR T LU L)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B) {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0)) {N : Names ζ}
    (hN : NamesOfG P B N) (hd : DeclaredBlock (mapLenvA LU) N ηN false) {S : List At} {c : Name} (h : namedB P B P (lenvAt L c) c = true) :
    Named B N (declAllow (mapLenvA LU) N (KeptBy B S)) (idOf P) c := by
  intro ι η s hB
  obtain ⟨h1, -, h3⟩ := named_of_check (S := S) henv hE hQ (fun _ hci => CasesWhred.findDecl_of_nodup henv.fresh hci) hN h hB
  have key : DeclaredBlock (mapLenvA LU) N η false := by
    by_cases hc : c = ``Nat
    · subst hc; rw [hNat] at hB; cases hB; exact hd
    · intro si j
      obtain ⟨b, cd, e1, e2, e3⟩ := h1 (zpat fun _ => .zero) si j
      refine ⟨b, cd, ?_, e2, e3⟩
      rw [lenvAt, ite_eq_right hc, NaturalModel.Struct3.Anon.ctorIsPropParsDecl_mapA] at e1
      rw [NaturalModel.Struct3.Anon.ctorIsPropParsDecl_mapA, ← e1]
      unfold ctorIsPropParsDecl lookupCtor at e1 ⊢
      cases hl : lookupInd (L.filter fun d => d.1 != natK) (N.ctor η si j).ind with
      | none => rw [hl] at e1; cases e1
      | some r =>
        obtain ⟨h4, h5⟩ := lookupInd_filter hl
        rw [← EU.ind _ h4, h5]
  exact ⟨fun _ => key, fun _ si j => by
    obtain ⟨b, cd, e1, e2, e3⟩ := key si j
    exact ⟨b, cd, e1, e2, fun _ => rfl⟩, h3⟩

variable {X : Bool → Type}

/-- **The declarations of the types `Ts` that the program `L` does not have**: those that the eraser gives for a constructor (`ctorRef`). A program that only
passes data on does not declare their types. Nothing is proved about this choice, since the checks run on the program with the additions. -/
def tysFor (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (L : GlobalDeclarations) : List Name → GlobalDeclarations
  | .nil => .nil
  | .cons T Ts =>
    let A := tysFor P view cfg L Ts
    let kn := (idOf P T).mutualBlockName
    if T == ``Nat || (A ++ L).any (·.1 == kn) then A else match runM view cfg (ctorRef T) with
      | some (_, lN, _) => lN.filter (·.1 == kn) ++ A
      | none => A

/-- What `acceptDeclsM` checks: `RunM` without the run. -/
def Decoded (P : List ConstantInfo) (yg : Name → Bool) (e : Lean.Expr) (lenv : GlobalDeclarations) (tb : LBTerm) : Prop :=
  ∃ (ds : List ConstantInfo) (lu : GlobalDeclarations) (ub : LBTerm) (S₀ : List At) (sws : List SelfW),
    SubEnv ds P ∧ EnvUR (NatTest lenv) lu lenv ∧ UR (NatTest lenv) ub tb ∧ closedn 0 ub = true ∧ natCk ds lu = true ∧ opsCk ds lu = true ∧
      checkProgM walkY yg ds lu S₀ sws e ub = .ok ()

/-- The checks of `acceptRunM` on the program `(lenv, tb)`, which need not be the output of the front. -/
def acceptDeclsM (yg : Name → Bool) (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) (decls : List ConstantInfo)
    (lenv : GlobalDeclarations) (tb : LBTerm) : Except String (PLift (Decoded P yg e lenv tb)) :=
  match hu : decEnv (natTest? lenv) lenv, decC (natTest? lenv) tb with
  | some lu, some ub =>
    let eqs := eqnsOf view cfg decls lu
    let ds := declsIn P (decls ++ eqs.1)
    let bodied := fun S : List At => S.filter fun a => (bodyOf? lu (toKername a.1)).isSome
    if h : (axResOKB lenv = true ∧ axResOKB lu = true) ∧ natCk ds lu = true ∧ opsCk ds lu = true then
      have hok : ∀ S₀, checkProgM walkC yg ds lu S₀ eqs.2 e ub.1 = .ok () → Decoded P yg e lenv tb := fun S₀ hc =>
        ⟨ds, xpEnv lu, xp ub.1, S₀, eqs.2, declsIn_sub P _, envUR_of_dec id hu h.1.1 h.1.2, ub.2.1, (closedn_xp _ _).trans ub.2.2,
          natCk_xp h.2.1, opsCk_xp h.2.2, checkProgM_xp hc⟩
      match h : checkProgM walkC yg ds lu (bodied (findS ds lu eqs.2 e ub.1)) eqs.2 e ub.1 with
      | .ok () => .ok ⟨hok _ h⟩
      | .error m => match h : checkProgM walkC yg ds lu (bodied (srcS' ds e)) eqs.2 e ub.1 with
        | .ok () => .ok ⟨hok _ h⟩
        | .error _ => .error m
    else .error "operations or Nat"
  | _, _ => .error "decoding"

/-- **`acceptFunM` for a main term between two types of data**: the main term has this type, and the types are declared (`namedB`). The result is the
erased program with the declarations `tysFor`, and the checks are about its form `f` (`unRec` of `MachRecr.lean`, for the recursor of numbers). -/
def acceptDataM (f : GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm) (chk : ∀ {P : List ConstantInfo}, GEnv P → Bool) (k : Nat)
    (P : List ConstantInfo) (view : EnvView)
    (cfg : ErasureConfig) (e : Lean.Expr) (ts : ∀ i, DTy (X i)) : Except String (GlobalDeclarations × LBTerm) :=
  match buildEnvQ k P.length P with
  | .error m => .error s!"environment: {m}"
  | .ok g => match pre? g.E, natHeadE? g.E g.B, termAtD ts g k e (.arr (.data false) (.data true)) with
    | some _, some _, some _ => if eqB g.E g.B && natCtorsB P && (g.B ``Nat.add).isSome && chk g then
        match runM view cfg e with
          | none => .error "the front refuses"
          | some (decls, L₀, tb) =>
            let L := L₀ ++ tysFor P view cfg L₀ (headsOf ts)
            match acceptDeclsM (youngB g.B) P view cfg e decls (f (L, tb)).1 (f (L, tb)).2 with
            | .error m => .error s!"erased program: {m}"
            | .ok _ => if (headsOf ts).all fun c => namedB P g.B P (lenvAt (f (L, tb)).1 c) c then .ok (L, tb) else .error "types of data"
      else .error "Eq, Nat or the kernel operations"
    | none, _, _ => .error "axioms"
    | _, none, _ => .error "Nat"
    | _, _, none => .error "main term"

/-- **`value_data` with computed premises.** `hdec`: the source decides the predicates of the subtypes. -/
theorem data_of_acceptDataM {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {f : GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm} {chk : ∀ {P : List ConstantInfo}, GEnv P → Bool} (hchk : ∀ {P : List ConstantInfo} (g : GEnv P), chk g = true → OpsSound g.E g.B)
    {k : Nat} {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr} {ts : ∀ i, DTy (X i)} {L : GlobalDeclarations} {tb : LBTerm}
    (hdec : ∀ {ζ : Sigs} {E : Env ζ} {B : Binds ζ} (h : (i : Bool) → (ts i).Hd ζ), ProgEnv P ζ E B → EnvWF E → (∀ i, (ts i).At (idOf P) E B (h i)) →
      ∀ i, (ts i).Dec (idOf P) E (h i))
    (h : acceptDataM f chk k P view cfg e ts = .ok (L, tb)) :
    ∃ (T : Prop) (LU : GlobalDeclarations) (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (h : (i : Bool) → (ts i).Hd ζ) (t : Metalean.Expr ζ 0 0),
      EnvUR T LU (f (L, tb)).1 ∧ ProgEnv P ζ E B ∧ EnvWF E ∧ (∀ i, (ts i).At (idOf P) E B (h i)) ∧ TrM E B .nil .nil .nil e t ∧
        E[.nil] ⊢ t : KleeneReal.tm (fun i => ((ts i).data (idOf P) (h i)).T) (.arr (.data false) (.data true)) ∧
      ∀ g : X false → X true, Denotes.{u} E (fun i => (ts i).data (idOf P) (h i)) (.arr (.data false) (.data true)) g t →
        ∀ x a a', (ts false).re (idOf P) x a → EvU (mapLenvA LU) a a → closedn 0 a = true → UR T a a' →
          ∃ v w, (ts true).re (idOf P) (g x) v ∧ EvM (f (L, tb)).1 (.app (f (L, tb)).2 a') w ∧ UR T v w := by
  unfold acceptDataM at h
  split at h
  · cases h
  rename_i g _
  split at h
  · rename_i p η q _ _ _
    split at h
    case isFalse => cases h
    rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hQ, hct⟩, had⟩, hck⟩ := hc
    split at h
    · cases h
    dsimp only at h
    split at h
    · cases h
    rename_i o _
    split at h
    case isFalse => cases h
    rename_i hty
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨ds, lu, ub, S₀, sws, hsub, EU, hub, hcl, h3, h4, h5⟩ := o.down
    refine ⟨_, lu, g.ζ, g.E, g.B, q.1.1, q.1.2, EU, g.henv, g.hwf, q.2.1, q.2.2.1, q.2.2.2, fun G hG x a a' hx ha hac haa => ?_⟩
    have := value_data hm hi EU g.henv g.hwf (eqOK_of_B hQ) (NaturalModel.Tower.Cmp.towerModels_of_classical_extension hm hi p.1 p.2 g.hwf)
      η.2.1 η.2.2 hct (hchk g hck) had hsub h3 h4 (d := fun i => (ts i).data (idOf P) (q.1.1 i))
      (fun hN hdecl i => (ts i).ok g.hwf _ (q.2.1 i) (hdec q.1.1 g.henv g.hwf q.2.1 i) fun T hT =>
        named_of_lenvAt EU g.henv g.hwf (eqOK_of_B hQ) η.2.1 hN hdecl (List.all_eq_true.1 hty T (mem_headsOf hT)))
      q.2.2.1 q.2.2.2 hub hcl h5 hG (x := x) (by rw [DTy.data_re]; exact hx) ha hac haa
    simpa only [DTy.data_re] using this
  all_goals cases h

end NaturalModel.E4.Gen.Mach
