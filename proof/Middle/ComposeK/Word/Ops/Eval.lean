import Middle.ComposeK.Word.Unb.Sim
import LcnfProof.KlSim.Values
import LcnfProof.PassBN.GuardedD

/-!
# Inversions of the evaluation of λ□, and numerals

* `AppV L f a v`: what an application of the value `f` to the value `a` evaluates to; `evalS_app` is the inversion of the rules for an
  application, and `AppV.eval` the converse.
* Terms that `decS` reads as a number have no variables: `decS_fmap`, `decS_csubst`, `decS_closed`.

Counterpart: none.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.PassB.N (LBEvalS RNatS encLit? decS natOpOf gS)
open LcnfProof.KlSim (fmap fmapL fmapB fmapD fmap_mkApps)
open AsmNat (NatOp NatRes enc)
open Middle (mkApps_snoc')

namespace Middle.Word

open Middle.LBoxNat

/-- Evaluation of λ□ with the realised operations. -/
abbrev Ev (L : GlobalDeclarations) (t v : LBTerm) : Prop := LBEvalS RNatS defaultFlags L t v

variable {L : GlobalDeclarations}

/-! ## Applications -/

/-- The value `v` of the value `f` applied to the value `a`. -/
inductive AppV (L : GlobalDeclarations) : LBTerm → LBTerm → LBTerm → Prop
  | box {a : LBTerm} : AppV L .box a .box
  | beta {na : BinderName} {b a v : LBTerm} : encLit? (.lambda na b) = none → Ev L (csubst a 0 b) v → AppV L (.lambda na b) a v
  | fix {ds : List (@FixDef LBTerm)} {i : Nat} {as : List LBTerm} {fn a v : LBTerm} : cunfoldFix ds i = some (as.length, fn) →
      Ev L (.app (mkApps fn as) a) v → AppV L (mkApps (.fix ds i) as) a v
  | fixP {ds : List (@FixDef LBTerm)} {i n : Nat} {as : List LBTerm} {fn a : LBTerm} : cunfoldFix ds i = some (n, fn) →
      as.length < n → AppV L (mkApps (.fix ds i) as) a (.app (mkApps (.fix ds i) as) a)
  | ctor {i : InductiveId} {c : Nat} {as : List LBTerm} {a : LBTerm} {m : MutualInductiveBody} {o : OneInductiveBody}
      {cd : ConstructorBody} : lookupCtor L i c = some (m, o, cd) → as.length < m.npars + cd.nargs →
      AppV L (mkApps (.construct i c List.nil) as) a (.app (mkApps (.construct i c List.nil) as) a)
  | opP {c : Kername} {op : NatOp} {vs : List LBTerm} {a : LBTerm} : lookupConst L c = some ⟨none⟩ → natOpOf c = some op →
      vs.length + 1 < op.ar → AppV L (mkApps (.const c) vs) a (.app (mkApps (.const c) vs) a)
  | op {c : Kername} {op : NatOp} {vs : List LBTerm} {a : LBTerm} {xs : List Nat} : lookupConst L c = some ⟨none⟩ → natOpOf c = some op →
      vs.length + 1 = op.ar → (vs ++ [a]).mapM decS = some xs → AppV L (mkApps (.const c) vs) a (op.f xs).toLB

theorem rNatS_of_op {c : Kername} {op : NatOp} (h : natOpOf c = some op) : RNatS c = some (op.ar, gS op) := by
  show (natOpOf c).map _ = _
  rw [h]; rfl

theorem gS_some {op : NatOp} {vs : List LBTerm} {r : LBTerm} (h : gS op vs = some r) :
    vs.length = op.ar ∧ ∃ xs, vs.mapM decS = some xs ∧ r = (op.f xs).toLB := by
  unfold gS at h
  split at h
  · rename_i hl
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨xs, hx, rfl⟩ := h
    exact ⟨hl, xs, hx, rfl⟩
  · cases h

/-- **The inversion of the rules for an application.** -/
theorem evalS_app {f a v : LBTerm} (h : Ev L (.app f a) v) : ∃ f' a', Ev L f f' ∧ Ev L a a' ∧ AppV L f' a' v := by
  cases h with
  | box h₁ h₂ => exact ⟨_, _, h₁, h₂, .box⟩
  | beta h₁ hn h₂ h₃ => exact ⟨_, _, h₁, h₂, .beta hn h₃⟩
  | fix _ h₁ h₂ h₃ h₄ => exact ⟨_, _, h₁, h₂, .fix h₃ h₄⟩
  | fixValue _ h₁ h₂ h₃ h₄ => exact ⟨_, _, h₁, h₂, .fixP h₃ h₄⟩
  | fix' h => cases h
  | construct _ h₁ h₂ h₃ h₄ => exact ⟨_, _, h₂, h₄, .ctor h₁ h₃⟩
  | appCong h₁ h₂ _ =>
    have h₂' : shapeB L _ = false := h₂
    rw [evalS_shape h₁] at h₂'; cases h₂'
  | atom h => simp [lbAtom] at h
  | axPartial h₁ h₂ h₃ h₄ h₅ =>
    obtain ⟨op, ho, rfl, rfl⟩ := LcnfProof.LBEnv.G0.N.RNatS_inv h₃
    refine ⟨_, _, h₁, h₅, ?_⟩
    rw [mkApps_snoc']
    exact .opP h₂ ho h₄
  | axFull h₁ h₂ h₃ h₄ h₅ h₆ =>
    obtain ⟨op, ho, rfl, rfl⟩ := LcnfProof.LBEnv.G0.N.RNatS_inv h₃
    obtain ⟨-, xs, hx, rfl⟩ := gS_some h₆
    exact ⟨_, _, h₁, h₅, .op h₂ ho h₄ hx⟩

/-- The rules for an application. -/
theorem AppV.eval {f f' a a' v : LBTerm} (h : AppV L f' a' v) (hf : Ev L f f') (ha : Ev L a a') : Ev L (.app f a) v := by
  cases h with
  | box => exact .box hf ha
  | beta hn h => exact .beta hf hn ha h
  | fix h₁ h₂ => exact .fix rfl hf ha h₁ h₂
  | fixP h₁ h₂ => exact .fixValue rfl hf ha h₁ h₂
  | ctor h₁ h₂ => exact .construct rfl h₁ hf h₂ ha
  | opP h₁ h₂ h₃ =>
    rw [← mkApps_snoc']
    exact .axPartial hf h₁ (rNatS_of_op h₂) h₃ ha
  | op h₁ h₂ h₃ h₄ =>
    refine .axFull hf h₁ (rNatS_of_op h₂) h₃ ha ?_
    unfold gS
    rw [ite_eq_left (by simpa using h₃), h₄]; rfl

/-! ## The inversions by the head of the function -/

theorem headOf_apps (h : LBTerm) (as : List LBTerm) : headOf (mkApps h as) = headOf h := headOf_mkApps

theorem fixApps_inj {ds ds' : List (@FixDef LBTerm)} {i i' : Nat} {as as' : List LBTerm}
    (h : mkApps (.fix ds i) as = mkApps (.fix ds' i') as') : ds = ds' ∧ i = i' ∧ as = as' :=
  EraseProof.Test.LBEval.mkApps_fix_inj h

/-- Closes the cases of an application whose head is another one. -/
macro "head_ne" e:term : tactic =>
  `(tactic| (exfalso; have := congrArg headOf $e; simp [headOf_mkApps, headOf] at this))

theorem AppV.box_inv {a v : LBTerm} (h : AppV L .box a v) : v = .box := by
  generalize e : LBTerm.box = f at h
  cases h with
  | box => rfl
  | beta => cases e
  | fix | fixP | ctor | opP | op => head_ne e

theorem AppV.beta_inv {na : BinderName} {b a v : LBTerm} (h : AppV L (.lambda na b) a v) :
    encLit? (.lambda na b) = none ∧ Ev L (csubst a 0 b) v := by
  generalize e : LBTerm.lambda na b = f at h
  cases h with
  | box => cases e
  | beta hn h => cases e; exact ⟨hn, h⟩
  | fix | fixP | ctor | opP | op => head_ne e

theorem AppV.fix_inv {ds : List (@FixDef LBTerm)} {i : Nat} {as : List LBTerm} {a v : LBTerm} (h : AppV L (mkApps (.fix ds i) as) a v) :
    ∃ n fn, cunfoldFix ds i = some (n, fn) ∧
      ((n = as.length ∧ Ev L (.app (mkApps fn as) a) v) ∨ (as.length < n ∧ v = .app (mkApps (.fix ds i) as) a)) := by
  generalize e : mkApps (LBTerm.fix ds i) as = f at h
  cases h with
  | box => head_ne e
  | beta => head_ne e
  | fix h₁ h₂ => obtain ⟨rfl, rfl, rfl⟩ := fixApps_inj e; exact ⟨_, _, h₁, .inl ⟨rfl, h₂⟩⟩
  | fixP h₁ h₂ => obtain ⟨rfl, rfl, rfl⟩ := fixApps_inj e; exact ⟨_, _, h₁, .inr ⟨h₂, rfl⟩⟩
  | ctor | opP | op => head_ne e

theorem AppV.ctor_inv {i : InductiveId} {c : Nat} {as : List LBTerm} {a v : LBTerm} (h : AppV L (mkApps (.construct i c List.nil) as) a v) :
    ∃ m o cd, lookupCtor L i c = some (m, o, cd) ∧ as.length < m.npars + cd.nargs ∧ v = .app (mkApps (.construct i c List.nil) as) a := by
  generalize e : mkApps (LBTerm.construct i c List.nil) as = f at h
  cases h with
  | box => head_ne e
  | beta => head_ne e
  | ctor h₁ h₂ =>
    obtain ⟨rfl, rfl, rfl⟩ := Middle.PG.mkApps_ctor_inj e
    exact ⟨_, _, _, h₁, h₂, rfl⟩
  | fix | fixP | opP | op => head_ne e

theorem AppV.op_inv {c : Kername} {vs : List LBTerm} {a v : LBTerm} (h : AppV L (mkApps (.const c) vs) a v) :
    ∃ op, lookupConst L c = some ⟨none⟩ ∧ natOpOf c = some op ∧
      ((vs.length + 1 < op.ar ∧ v = .app (mkApps (.const c) vs) a) ∨
        (vs.length + 1 = op.ar ∧ ∃ xs, (vs ++ [a]).mapM decS = some xs ∧ v = (op.f xs).toLB)) := by
  generalize e : mkApps (LBTerm.const c) vs = f at h
  cases h with
  | box => head_ne e
  | beta => head_ne e
  | opP h₁ h₂ h₃ => obtain ⟨rfl, rfl⟩ := AsmNat.mkApps_const_inj e; exact ⟨_, h₁, h₂, .inl ⟨h₃, rfl⟩⟩
  | op h₁ h₂ h₃ h₄ => obtain ⟨rfl, rfl⟩ := AsmNat.mkApps_const_inj e; exact ⟨_, h₁, h₂, .inr ⟨h₃, _, h₄, rfl⟩⟩
  | fix | fixP | ctor => head_ne e

/-! ## Values are fixed -/

theorem ev_fixed {t v : LBTerm} (h : Ev L t v) : FixedS RNatS L v := evalS_fixed rNatS_fixed h

/-! ## Numerals have no variables -/

theorem primVal_some {t : LBTerm} {d : Nat} (h : AsmNat.primVal? t = some d) : ∃ b, t = .prim ⟨.primInt, b⟩ := by
  cases t with
  | prim p => obtain ⟨tg, b⟩ := p; cases tg; exact ⟨b, rfl⟩
  | _ => cases h

/-- A property of `x₀` and of applications to numerals holds for a limb spine. -/
theorem spine_ind {P : LBTerm → Prop} (h0 : P (.bvar 0)) (h1 : ∀ f b, P f → P (.app f (.prim ⟨.primInt, b⟩))) :
    ∀ {t : LBTerm} {ds : List Nat}, AsmNat.spine t = some ds → P t
  | .bvar 0, _, _ => h0
  | .bvar (n + 1), _, h => by cases h
  | .app f a, ds, h => by
    simp only [AsmNat.spine] at h
    split at h
    · rename_i ds' d hf ha
      obtain ⟨b, rfl⟩ := primVal_some ha
      exact h1 f b (spine_ind h0 h1 hf)
    · cases h
  | .box, _, h | .fvar _, _, h | .lambda .., _, h | .letIn .., _, h | .const _, _, h | .construct .., _, h | .case .., _, h
  | .proj .., _, h | .fix .., _, h | .prim _, _, h => by cases h

/-- What holds for a primitive number and for a `λ` over a limb spine holds for each term that is read as a number. -/
theorem decS_ind {P : LBTerm → Prop} (hp : ∀ b, P (.prim ⟨.primInt, b⟩)) (hl : ∀ na b ds, AsmNat.spine b = some ds → P (.lambda na b))
    {t : LBTerm} {x : Nat} (h : decS t = some x) : P t := by
  rcases decS_some h with ⟨b, rfl⟩ | ⟨na, b, rfl, he⟩
  · exact hp b
  · obtain ⟨ds, hd⟩ := encLit_some he
    exact hl na b ds hd

theorem decS_closed {t : LBTerm} {x : Nat} (h : decS t = some x) (k : Nat) : closedn k t = true := by
  refine decS_ind (P := fun t => closedn k t = true) (fun _ => rfl) (fun _ b ds hd => ?_) h
  show closedn (k + 1) b = true
  refine spine_ind (P := fun b => closedn (k + 1) b = true) (by simp [closedn]) (fun f b hf => ?_) hd
  simp only [closedn, hf, Bool.and_self]

theorem decS_fmap {t : LBTerm} {x : Nat} (h : decS t = some x) (g : FVarId → LBTerm) : fmap g t = t := by
  refine decS_ind (P := fun t => fmap g t = t) (fun _ => rfl) (fun _ b ds hd => ?_) h
  simp only [fmap]
  rw [spine_ind (P := fun b => fmap g b = b) rfl (fun f b hf => by simp only [fmap, hf]) hd]

theorem decS_eval {t : LBTerm} {x : Nat} (h : decS t = some x) : Ev L t t :=
  decS_ind (P := fun t => Ev L t t) (fun _ => .prim) (fun _ _ _ _ => .atom rfl) h

/-- A numeral is no application, no constructor and no `□`. -/
theorem decS_headOf {t : LBTerm} {x : Nat} (h : decS t = some x) : headOf t = t ∧ isConstructApp t = false :=
  decS_ind (P := fun t => headOf t = t ∧ isConstructApp t = false) (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ _ => ⟨rfl, rfl⟩) h

end Middle.Word
