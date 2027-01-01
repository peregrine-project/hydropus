import NaturalModel.Tower.EvStrict
import NaturalModel.Tower.NatBlock
import LcnfProof.PassBN.GuardedD

/-!
# The run-time operations of `Nat`, and an erasure of `Nat` by them

* `strictGood_RNatS`: the results of the realised operations evaluate to themselves when the λ□
  environment declares the constructors of `Bool` and `Decidable` that they use (`AxResOK`, which
  `axResOKB` decides).
* `ρNS lenv h`: the parameters of the tower over the evaluation of the compiler passes,
  `LBEvalS RNatS defaultFlags lenv`.
* `OpRun ρ c op`: the constant `c` computes the operation `op` on arguments with numbers as values.
  `opRun_strict` proves it for every operation that `lenv` declares as an axiom.
* `NatOps ρ`: `ρ` computes `Nat.add`, `Nat.sub` and `Nat.beq` and declares `Bool`. `csNE`, `rNE`: the
  erasure of `Nat.zero` to `enc 0`, of `Nat.succ a` to `Nat.add a 1`, and of `Nat.rec` to a fixpoint
  that tests with `Nat.beq · 0` and descends with `Nat.sub · 1`. `erNat_NE`: this erasure is
  correct (`ErNat`).
-/

set_option autoImplicit false

open EraseProof AsmNat LcnfProof.Sim LcnfProof.PassB.N
open LcnfProof.LBEnv.G0.N (AxResOK RNatS_inv)
open EraseProof.TargetSubst (csubst_closedn)

namespace NaturalModel.Tower

open NaturalModel.SetModel.Real (RParams Final Ev)
open NaturalModel.Struct3 NaturalModel.Struct3.SK NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.SK.NT (ErNat ev_enc val_enc)
open NaturalModel.Struct3.NatRecEnc (ev_app_arg ev_app_fun)

/-! ## The results of the operations -/

section good

variable {fl : WcbvFlags} {lenv : GlobalDeclarations} {R : Realizer}

theorem evalS_enc (n : ℕ) : LBEvalS R fl lenv (enc n) (enc n) := by
  unfold enc
  split
  · exact .prim
  · exact .atom (by simp [limbVal, lbAtom])

theorem strictGood_RNatS (h : AxResOK lenv) : StrictGood RNatS defaultFlags lenv := by
  intro c ar g vs r hl hR hg
  obtain ⟨op, hop, rfl, rfl⟩ := RNatS_inv hR
  unfold gS at hg
  split at hg
  swap; · cases hg
  rename_i hlen
  simp only [Option.map_eq_some_iff] at hg
  obtain ⟨xs, hxs, rfl⟩ := hg
  have hxl : xs.length = op.ar := by
    rw [← hlen]; exact EraseProof.OracleInfer.mapM_length hxs
  have hok := h c op hl hop xs hxl
  have hb : ∀ b : Bool, (∃ mib oib cb, lookupCtor lenv boolInd (if b then 1 else 0) =
      some (mib, oib, cb) ∧ mib.npars + cb.nargs = 0) →
      LBEvalS RNatS defaultFlags lenv (boolT b) (boolT b) := by
    rintro b ⟨mib, oib, cb, hl', -⟩
    exact .atom (by simp [boolT, lbAtom, hl', defaultFlags])
  cases hr : op.f xs with
  | nat n => exact evalS_enc n
  | bool b => rw [hr] at hok; exact hb b hok
  | dec b =>
    rw [hr] at hok
    obtain ⟨⟨mib, oib, cb, hl', hn⟩, hbo⟩ := hok
    have h0 : LBEvalS RNatS defaultFlags lenv (.construct decInd 0 List.nil)
        (mkApps (.construct decInd 0 List.nil) List.nil) :=
      .atom (by simp [lbAtom, hl', defaultFlags])
    have hbx : LBEvalS RNatS defaultFlags lenv .box .box := .atom rfl
    have h1 := LBEvalS.construct rfl hl' h0 (by simp; omega) hbx
    have h2 := LBEvalS.construct (xargs := .box :: List.nil) rfl hl' h1 (by simp; omega) (hb b hbo)
    exact LBEvalS.construct (xargs := .box :: boolT b :: List.nil) rfl hl' h2 (by simp; omega) hbx

/-- **The parameters of the tower over the evaluation of the compiler passes.** -/
@[reducible] def ρNS (lenv : GlobalDeclarations) (h : AxResOK lenv) : RParams :=
  { fl := defaultFlags, lenv := lenv, pairV := fun _ _ => .box, nodeV := fun _ _ => .box
    sys := EvSys.strict RNatS defaultFlags lenv rfl (strictGood_RNatS h) }

theorem ev_ρNS {h : AxResOK lenv} {t v : LBTerm} :
    Ev (ρNS lenv h) t v ↔ LBEvalS RNatS defaultFlags lenv t v := Iff.rfl

end good

/-! ## The operations on evaluating arguments -/

/-- The constant `c` computes `op`. -/
def OpRun (ρ : RParams) (c : Kername) (op : NatOp) : Prop :=
  ∀ (as : List LBTerm) (xs : List ℕ), xs.length = op.ar →
    List.Forall₂ (fun a x => Ev ρ a (enc x)) as xs → Ev ρ (mkApps (.const c) as) (op.f xs).toLB

theorem mapM_decS_enc (xs : List ℕ) : (xs.map enc).mapM decS = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, decS_enc, ih]

theorem gS_enc (op : NatOp) (xs : List ℕ) (h : xs.length = op.ar) :
    gS op (xs.map enc) = some (op.f xs).toLB := by
  unfold gS
  rw [mapM_decS_enc]
  simp [h]

theorem opRun_strict {lenv : GlobalDeclarations} (h : AxResOK lenv) {c : Kername} {op : NatOp}
    (hop : natOpOf c = some op) (hl : lookupConst lenv c = some ⟨none⟩) (har : 0 < op.ar) :
    OpRun (ρNS lenv h) c op := by
  intro as xs hx has
  have hR : RNatS c = some (op.ar, gS op) := by
    unfold RNatS
    rw [show natOps.find? (fun op => toKername op.name == c) = natOpOf c from rfl, hop]; rfl
  have key : ∀ (as : List LBTerm) (xs ys : List ℕ) (f : LBTerm), ys.length + xs.length = op.ar →
      ys.length < op.ar → List.Forall₂ (fun a x => LBEvalS RNatS defaultFlags lenv a (enc x)) as xs →
      xs ≠ [] → LBEvalS RNatS defaultFlags lenv f (mkApps (.const c) (ys.map enc)) →
      LBEvalS RNatS defaultFlags lenv (mkApps f as) (op.f (ys ++ xs)).toLB := by
    intro as
    induction as with
    | nil => intro xs ys f _ _ hf hne; cases hf; exact absurd rfl hne
    | cons a as ih =>
      intro xs ys f hlen hlt hf _ hev
      cases hf with
      | @cons _ x _ xs hax hf =>
        by_cases hxs : xs = []
        · subst hxs
          cases hf
          refine .axFull hev hl hR (by simpa using hlen) hax ?_
          rw [← gS_enc op _ (by simpa using hlen)]
          simp
        · have hpos : 0 < xs.length := List.length_pos_iff.2 hxs
          have hstep := LBEvalS.axPartial hev hl hR
            (by simp only [List.length_map, List.length_cons] at hlen ⊢; omega) hax
          have := ih xs (ys ++ [x]) (.app f a) (by simp at hlen ⊢; omega)
            (by simp at hlen ⊢; omega) hf hxs (by simpa using hstep)
          simpa [mkApps] using this
  have hne : xs ≠ [] := by rintro rfl; simp at hx; omega
  rw [ev_ρNS]
  simpa [mkApps] using key as xs List.nil (.const c) (by simpa using hx) har has hne (.axConst hl hR har)

/-! ## The erasure of `Nat` by the operations -/

/-- What the erasure of `Nat` by the operations uses. -/
structure NatOps (ρ : RParams) : Prop where
  fl : ρ.fl = defaultFlags
  add : OpRun ρ (toKername ``Nat.add) opAdd
  sub : OpRun ρ (toKername ``Nat.sub) opSub
  beq : OpRun ρ (toKername ``Nat.beq) opBeq
  bool : ∀ b : Bool, ∃ cb, ctorIsPropParsDecl ρ.lenv boolInd (if b then 1 else 0) = some (false, 0, cb) ∧
    cb.nargs = 0

/-- `Nat.sub t 1`. -/
def predT (t : LBTerm) : LBTerm := .app (.app (.const (toKername ``Nat.sub)) t) (enc 1)

/-- The body of the recursor: `bvar 0` is the major premise, `bvar 1` the recursor itself. -/
def bodyNE (z s : LBTerm) : LBTerm :=
  .case (boolInd, 0) (.app (.app (.const (toKername ``Nat.beq)) (.bvar 0)) (enc 0))
    ((List.nil, .app (.app s (predT (.bvar 0))) (.app (.bvar 1) (predT (.bvar 0)))) ::
      (List.nil, z) :: List.nil)

/-- **The recursor of `Nat` by the operations.** -/
def recNE : LBTerm := .lambda .anon (.lambda .anon (fix1 (bodyNE (.bvar 3) (.bvar 2))))

/-- The erasure of the constructors. -/
def csNE (_ c : ℕ) (args : List LBTerm) : LBTerm :=
  match c with
  | 0 => enc 0
  | _ => .app (.app (.const (toKername ``Nat.add)) (args.getD 0 .box)) (enc 1)

/-- The erasure of the recursor. -/
def rNE (_ : ℕ) (xs : List LBTerm) (m : LBTerm) : LBTerm := .app (mkApps recNE xs) m

theorem recNE_closed : closedn 0 recNE = true := by
  simp [recNE, fix1, bodyNE, predT, closedn, closednD, closednB, enc_closed]

section runs

variable {ρ : RParams}

theorem csubst_enc (t : LBTerm) (k n : ℕ) : csubst t k (enc n) = enc n :=
  csubst_closedn t _ 0 k (enc_closed0 n) (Nat.zero_le _)

theorem op2_run {c : Kername} {op : NatOp} (h : OpRun ρ c op) (har : op.ar = 2) {a b : LBTerm}
    {x y : ℕ} (ha : Ev ρ a (enc x)) (hb : Ev ρ b (enc y)) :
    Ev ρ (.app (.app (.const c) a) b) (op.f (x :: y :: List.nil)).toLB :=
  h (a :: b :: List.nil) (x :: y :: List.nil) har.symm (.cons ha (.cons hb .nil))

theorem ev_predT (h : NatOps ρ) {a : LBTerm} {n : ℕ} (ha : Ev ρ a (enc (n + 1))) :
    Ev ρ (predT a) (enc n) := op2_run h.sub rfl ha (ev_enc ρ 1)

theorem ev_fix1_self (hfl : ρ.fl = defaultFlags) (b : LBTerm) : Ev ρ (fix1 b) (fix1 b) :=
  .atom (by rw [hfl]; rfl)

theorem ev_lam (na : BinderName) (b : LBTerm) : Ev ρ (.lambda na b) (.lambda na b) := .atom rfl

/-- The recursor at evaluating minor premises. -/
theorem ev_recNE (h : NatOps ρ) {x₀ x₁ z s : LBTerm} (h₀ : Ev ρ x₀ z) (hz : closedn 0 z = true)
    (h₁ : Ev ρ x₁ s) (hs : closedn 0 s = true) :
    Ev ρ (.app (.app recNE x₀) x₁) (fix1 (bodyNE z s)) := by
  refine .beta (.beta (ev_lam _ _) h₀ (ev_lam _ _)) h₁ ?_
  have e : csubst s 0 (csubst z 1 (fix1 (bodyNE (.bvar 3) (.bvar 2)))) = fix1 (bodyNE z s) := by
    simp [fix1, bodyNE, predT, csubst, csubstD, csubstB, csubst_enc,
      csubst_closedn _ _ 0 _ hz (Nat.zero_le _)]
  rw [e]
  exact ev_fix1_self h.fl _

/-- One unfolding of the recursor. -/
theorem ev_fixNE (h : NatOps ρ) {f a z s v : LBTerm} {n : ℕ} (hz : closedn 0 z = true)
    (hs : closedn 0 s = true) (hf : Ev ρ f (fix1 (bodyNE z s))) (ha : Ev ρ a (enc n))
    (hv : Ev ρ (if n = 0 then z else
      .app (.app s (predT (enc n))) (.app (fix1 (bodyNE z s)) (predT (enc n)))) v) :
    Ev ρ (.app f a) v := by
  refine ev_fix1X h.fl hf ha (ev_enc ρ n) ?_
  have e : csubst (enc n) 0 (csubst (fix1 (bodyNE z s)) 1 (bodyNE z s)) =
      .case (boolInd, 0) (.app (.app (.const (toKername ``Nat.beq)) (enc n)) (enc 0))
        ((List.nil, .app (.app s (predT (enc n))) (.app (fix1 (bodyNE z s)) (predT (enc n)))) ::
          (List.nil, z) :: List.nil) := by
    have hF : closedn 0 (fix1 (bodyNE z s)) = true := by
      simp [fix1, bodyNE, predT, closedn, closednD, closednB, enc_closed,
        TargetLift.closedn_mono _ 0 _ hz (Nat.zero_le _),
        TargetLift.closedn_mono _ 0 _ hs (Nat.zero_le _)]
    generalize fix1 (bodyNE z s) = F at hF ⊢
    simp [bodyNE, predT, csubst, csubstB, csubst_enc, csubst_closedn _ _ 0 _ hz (Nat.zero_le _),
      csubst_closedn _ _ 0 _ hs (Nat.zero_le _), csubst_closedn _ _ 0 _ hF (Nat.zero_le _)]
  rw [e]
  obtain ⟨cb, hcb, hn⟩ := h.bool (n == 0)
  have hd : Ev ρ (.app (.app (.const (toKername ``Nat.beq)) (enc n)) (enc 0))
      (mkApps (.construct boolInd (if (n == 0) then 1 else 0) List.nil) List.nil) :=
    op2_run h.beq rfl (ev_enc ρ n) (ev_enc ρ 0)
  by_cases h0 : n = 0
  · subst h0
    exact .iota (by rw [h.fl]; rfl) hd hcb rfl (by simp [hn]) rfl (by simpa [iotaRed, substl] using hv)
  · have hb : (n == 0) = false := by simpa using h0
    rw [hb] at hd hcb
    exact .iota (by rw [h.fl]; rfl) hd hcb rfl (by simp [hn]) rfl (by simpa [iotaRed, substl, h0] using hv)

/-- **The erasure of `Nat` by the operations is correct.** -/
theorem erNat_NE (h : NatOps ρ) : ErNat ρ csNE rNE where
  substC c args σ hσ := by
    rcases c with _ | c
    · exact SetModel.Real.substl_closed σ _ (enc_closed0 0)
    · simp only [csNE, SetModel.Real.substl_app]
      rw [SetModel.Real.substl_closed σ (.const _) rfl, SetModel.Real.substl_closed σ _ (enc_closed0 1)]
      cases args with
      | nil => simp [SetModel.Real.substl_closed σ .box rfl]
      | cons a as => simp
  zero := ev_enc ρ 0
  succ a n ha := op2_run h.add rfl ha (ev_enc ρ 1)
  substR x₀ x₁ m σ _ _ _ _ v hv := by
    simpa [rNE, mkApps, SetModel.Real.substl_app, SetModel.Real.substl_closed σ _ recNE_closed] using hv
  recZ x₀ x₁ m z s _ _ _ h₀ hz h₁ hs hm :=
    ev_fixNE h hz.2 hs.2 (ev_recNE h h₀ hz.2 h₁ hs.2) hm (by simpa using hz.1.1)
  recS x₀ x₁ m z s n _ _ _ h₀ hz h₁ hs hm v hv := by
    refine ev_fixNE h hz.2 hs.2 (ev_recNE h h₀ hz.2 h₁ hs.2) hm ?_
    rw [if_neg (Nat.succ_ne_zero n)]
    have hp := ev_predT h (ev_enc ρ (n + 1))
    refine ev_app_arg (fun w hw => ?_) (ev_app_fun (fun w hw => ev_app_arg (fun w hw => ?_) hw) hv)
    · refine ev_app_arg (fun w hw => ?_) (ev_app_fun (fun w hw => ?_) hw)
      · obtain rfl := (val_enc ρ n).1.2 _ hw; exact hp
      · obtain rfl := Ev.det (ev_recNE h hz.1.1 hz.2 hs.1.1 hs.2) hw
        exact ev_fix1_self h.fl _
    · obtain rfl := (val_enc ρ n).1.2 _ hw; exact hp

end runs

/-- The operations of a λ□ environment that declares them as axioms and declares `Bool`. -/
theorem natOps_strict {lenv : GlobalDeclarations} (h : AxResOK lenv)
    (hadd : lookupConst lenv (toKername ``Nat.add) = some ⟨none⟩)
    (hsub : lookupConst lenv (toKername ``Nat.sub) = some ⟨none⟩)
    (hbeq : lookupConst lenv (toKername ``Nat.beq) = some ⟨none⟩)
    (hb : ∀ b : Bool, ∃ cb, ctorIsPropParsDecl lenv boolInd (if b then 1 else 0) = some (false, 0, cb) ∧
      cb.nargs = 0) : NatOps (ρNS lenv h) where
  fl := rfl
  add := opRun_strict h rfl hadd (by decide)
  sub := opRun_strict h rfl hsub (by decide)
  beq := opRun_strict h rfl hbeq (by decide)
  bool := hb

end NaturalModel.Tower
