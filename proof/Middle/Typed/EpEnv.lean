import Middle.Typed.Connect
import NaturalModel.Struct3.HeadOC

/-!
# An erasure of the heads for every environment

`connect` asks an erasure of the heads with `EpOK`. `EpEnv E pf` is one, for every environment `E` and
oracle `pf`, by recursion on `E`: a definition without universe parameters is erased to the erasure of
its value; the constructors and the recursor of a block with the signature of `Bool` as those of the λ□
block `iidB` (the recursor is a `case`), those of every other block as those of `Nat` (`iidN`, `recHN`).

* `erS_map`: `erS` commutes with the extension of the environment;
* `epEnv_ok`: `EpOK E (EpEnv E pf) pf ηs`.

The clause for the inductive blocks other than `Nat` and `Bool` is a dummy: the fragment has no constructor
or recursor of them, so `connect` never reads it.
-/

open Lean hiding Level
open Erasure EraseProof
open Metalean (Env Entry Head Level Sigs Sig Ctx)
open NaturalModel.SetModel.Real (ErParams)
open NaturalModel.Struct3 (ProofOracle erS boxIf ErExtendsP erS_closed)
open NaturalModel.Struct3.NatI (iidN recHN closedn_mkApps')
open EraseProof.Test.NV1 (iidB)
open EraseProof.MachineEnv (boolSig?)

namespace Middle.Typed

/-- The oracle of an extension, on the terms of the smaller environment. -/
def pfMap {ζ₀ ζ : Sigs} (p : ζ₀ ⟶ ζ) (pf : ProofOracle ζ) : ProofOracle ζ₀ :=
  fun Γ e => pf (Γ.map p) (e.map p)

/-- **`erS` commutes with the extension of the environment.** -/
theorem erS_map {ζ₀ ζ : Sigs} {p : ζ₀ ⟶ ζ} {Ep₀ : ErParams ζ₀} {Ep : ErParams ζ}
    (hX : ErExtendsP p Ep₀ Ep) (pf : ProofOracle ζ) :
    ∀ {n : Nat} (Γ : Ctx ζ₀ 0 0 n) (e : Metalean.Expr ζ₀ 0 n),
      erS Ep pf (Γ.map p) (e.map p) = erS Ep₀ (pfMap p pf) Γ e := by
  intro n Γ e
  induction n, Γ, e using erS.induct <;>
    simp_all [erS, boxIf, hX.cst, hX.ctor, hX.recr, Metalean.Expr.map] <;> rfl

/-- The instance of every universe parameter by `0`. -/
def zeros {nl : Nat} : Fin nl → Level 0 := fun _ => Metalean.Level.zero

/-- The erasure of an entry read as a constant. -/
noncomputable def cstOf {ζ : Sigs} (Ep : ErParams ζ) (pf : ProofOracle ζ) :
    {sig : Sig} → Entry ζ sig → LBTerm
  | _, .def (ℓ := nl) _ e => erS Ep pf .nil (e{(zeros : Fin nl → Level 0)})
  | _, .axiom _ => .box
  | _, .opaque _ => .box
  | _, .inductive _ => .box
  | _, .quot _ => .box

/-- The λ□ name of a block, by its signature. -/
def indId (ι : Metalean.IndSig) : InductiveId := if (boolSig? ι).isSome then iidB else iidN

/-- The erasure of a recursor, by the signature of its block. -/
def recL (ι : Metalean.IndSig) (ms : List LBTerm) (m : LBTerm) : LBTerm :=
  if (boolSig? ι).isSome then .case (iidB, 0) m (ms.map fun x => (List.nil, x))
  else mkApps recHN (ms ++ m :: List.nil)

/-- **The erasure of the heads of an environment.** -/
noncomputable def EpEnv : {ζ : Sigs} → Env ζ → ProofOracle ζ → ErParams ζ
  | _, .nil, _ => ⟨fun _ => .box, fun {ι} _ _ c args => mkApps (.construct (indId ι) c List.nil) args,
      fun {ι} _ _ ms m => recL ι ms m⟩
  | _, .snoc E entry, pf =>
    { cst := fun η => match η.unstep with
        | some η' => (EpEnv E (pfMap (.step .refl) pf)).cst η'
        | none => cstOf (EpEnv E (pfMap (.step .refl) pf)) (pfMap (.step .refl) pf) entry
      ctor := fun {ι} _ _ c args => mkApps (.construct (indId ι) c List.nil) args
      recr := fun {ι} _ _ ms m => recL ι ms m }

theorem epEnv_ctor : ∀ {ζ : Sigs} (E : Env ζ) (pf : ProofOracle ζ) {ι : Metalean.IndSig}
    (η : Head ζ (.inductive ι)) s c args,
    (EpEnv E pf).ctor η s c args = mkApps (.construct (indId ι) c List.nil) args
  | _, .nil, _, _, _, _, _, _ => rfl
  | _, .snoc _ _, _, _, _, _, _, _ => rfl

theorem epEnv_recr : ∀ {ζ : Sigs} (E : Env ζ) (pf : ProofOracle ζ) {ι : Metalean.IndSig}
    (η : Head ζ (.inductive ι)) s ms m,
    (EpEnv E pf).recr η s ms m = recL ι ms m
  | _, .nil, _, _, _, _, _, _ => rfl
  | _, .snoc _ _, _, _, _, _, _, _ => rfl

theorem epEnv_step {ζ : Sigs} {sig : Sig} (E : Env ζ) (entry : Entry ζ sig)
    (pf : ProofOracle (ζ.snoc sig)) :
    ErExtendsP (.step .refl) (EpEnv E (pfMap (.step .refl) pf)) (EpEnv (E.snoc entry) pf) :=
  ⟨fun _ => rfl, fun _ _ _ _ => (epEnv_ctor E _ _ _ _ _).symm, fun _ _ _ _ => (epEnv_recr E _ _ _ _ _).symm⟩

theorem branches_closed {k : Nat} : ∀ {ms : List LBTerm}, (∀ a ∈ ms, closedn k a = true) →
    closednB k (ms.map fun x => ((List.nil : List BinderName), x)) = true
  | [], _ => rfl
  | a :: ms, h => by
    simp only [List.map_cons, closednB, List.length_nil, Nat.add_zero, Bool.and_eq_true]
    exact ⟨h a List.mem_cons_self, branches_closed fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

theorem recr_closed {ι : Metalean.IndSig} {k : Nat} {ms : List LBTerm} {m : LBTerm}
    (h1 : ∀ a ∈ ms, closedn k a = true) (h2 : closedn k m = true) : closedn k (recL ι ms m) = true := by
  unfold recL
  split
  · simp only [closedn, Bool.and_eq_true]
    exact ⟨h2, branches_closed h1⟩
  · refine closedn_mkApps' (TargetLift.closedn_mono _ 0 k rfl (Nat.zero_le _)) fun a ha => ?_
    rcases List.mem_append.1 ha with ha | ha
    · exact h1 a ha
    · rw [List.mem_singleton.1 ha]; exact h2

theorem epEnv_closed: ∀ {ζ : Sigs} (E : Env ζ) (pf : ProofOracle ζ), (EpEnv E pf).Closed := by
  intro ζ E
  induction E with
  | nil =>
    intro pf
    refine ⟨fun _ => rfl, fun _ _ _ _ _ h => ?_, fun _ _ k _ _ h1 h2 => ?_⟩
    · exact closedn_mkApps' rfl h
    · exact recr_closed h1 h2
  | snoc E entry ih =>
    intro pf
    refine ⟨fun η => ?_, fun _ _ _ _ _ h => ?_, fun _ _ k _ _ h1 h2 => ?_⟩
    · cases η with
      | here =>
        cases entry with
        | «def» t e => exact erS_closed (ih _) _ _
        | «axiom» => rfl
        | «opaque» => rfl
      | there η => exact (ih _).cst η
    · exact closedn_mkApps' rfl h
    · exact recr_closed h1 h2

theorem epEnv_cst : ∀ {ζ : Sigs} (E : Env ζ) (pf : ProofOracle ζ) {nl : Nat}
    (η : Head ζ (.const .def nl)) (ls : Fin nl → Level 0), nl = 0 →
    (EpEnv E pf).cst η = erS (EpEnv E pf) pf .nil (E.get η).defValue{ls} := by
  intro ζ E
  induction E with
  | nil => intro pf nl η; cases η
  | snoc E entry ih =>
    intro pf nl η ls h0
    cases η with
    | here =>
      cases entry with
      | «def» t e =>
        subst h0
        have hls : ls = zeros := funext fun i => i.elim0
        subst hls
        have := erS_map (epEnv_step E (.def t e) pf) pf .nil (e{(zeros : Fin 0 → Level 0)})
        rw [Metalean.Expr.map_instL] at this
        exact this.symm
    | there η =>
      have h := erS_map (epEnv_step E entry pf) pf .nil ((E.get η).defValue{ls})
      rw [Metalean.Expr.map_instL] at h
      have hv : ((E.snoc entry).get η.there).defValue = (E.get η).defValue.map (.step .refl) := by
        show ((E.get η).map (.step .refl)).defValue = _
        cases E.get η
        rfl
      rw [hv]
      exact (ih (pfMap (.step .refl) pf) η ls h0).trans h.symm

/-- **An erasure of the heads exists** for every environment, oracle and blocks of `Nat` and `Bool`. -/
theorem epEnv_ok {ζ : Sigs} (E : Env ζ) (pf : ProofOracle ζ) (ηs : Heads ζ) :
    EpOK E (EpEnv E pf) pf ηs :=
  ⟨epEnv_closed E pf, epEnv_ctor E pf ηs.N, epEnv_recr E pf ηs.N, epEnv_ctor E pf ηs.B,
    epEnv_recr E pf ηs.B, epEnv_cst E pf⟩

end Middle.Typed
