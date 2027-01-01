import Middle.Typed.FullO
import Middle.FrontProg.EnvLit.CGen

/-!
# The checks on the Metalean environment, on a checkpoint literal

`typed_front_full_ops` has four premises about the Metalean environment of the program. If each
kernel run builds the environment again, a program with `==` (101 declarations, with Lean's proofs about
`Nat.decEq`) takes more than 20 GB. Here, as in `Iface18/Ckpt.lean`, the environment
is generated in runs of `n` items with a literal between two runs, and the checks are evaluated on the last
literal, each in a kernel run of its own.

* `OkAt P L`: the generation succeeds on `P` with the data of the literal `L`; `okAt_base`, `okAt_step`;
* `EnvChecks s L`: the checks on the literal; `premises_of_lit`: **they give the four premises**.

`mainB'`, `frontGen_of_cLit'`, `GenOn'`, `k1EnvRun_of_gen'`, `k1EnvCheck_of_gen'` restate lemmas of
`EraseProof/MachineEnv/DivM0.lean` and `DivM5.lean`, and `cutN'`, `restN'`, `OkAt`, `okAt_base`, `okAt_step`,
`decPart'`, `decOpB_of_parts'` those of `Iface18/Ckpt.lean`: these modules contain or import the kernel runs of other
programs, which are not built here.

Counterpart: none.
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.FrontProg.EnvLit
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open EraseProof.ProgModel.Gen Pipeline.Spec
open Metalean (Env Sigs EnvWF)

namespace Middle.Typed

/-! ## The generation in runs -/

/-- The newest `n` items of `P` and the older rest. -/
def cutN' (n : Nat) (P : List ConstantInfo) : List Item × List ConstantInfo :=
  match takeItems n P with
  | some ⟨x, _⟩ => x
  | none => (List.nil, P)

theorem cutN_eq' (n : Nat) (P : List ConstantInfo) : itemsOn (cutN' n P).2 (cutN' n P).1 = P := by
  unfold cutN'
  split
  · rename_i x hx _
    exact hx
  · rfl

/-- `P` without its newest `k * n` items. -/
def restN' (n : Nat) : Nat → List ConstantInfo → List ConstantInfo
  | 0, P => P
  | k + 1, P => (cutN' n (restN' n k P)).2

/-- The generation of the environment succeeds on `P`, with the data of `L`. -/
def OkAt (P : List ConstantInfo) (L : CLit) : Prop :=
  ∃ g : GEnv P, buildEnv 300 300 P.length P = .ok g ∧ cMatch g L = true

theorem OkAt.props {P : List ConstantInfo} {L : CLit} (h : OkAt P L) :
    ProgEnv P L.ζ L.E L.B ∧ EnvWF L.E := by
  obtain ⟨g, -, hm⟩ := h
  exact cLit_props hm

theorem okAt_base {P : List ConstantInfo} {L : CLit}
    (h : (buildEnv 300 300 P.length P).map (cMatch · L) = .ok true) : OkAt P L :=
  except_map_ok h

/-- **One run**: from the literal `L₀` of the older rest over the newest `n` items. -/
theorem okAt_step {P : List ConstantInfo} {n : Nat} {L₀ L : CLit} (h₀ : OkAt (cutN' n P).2 L₀)
    (hf : (cutN' n P).1.length + (cutN' n P).2.length ≤ P.length)
    (hr : (buildOnItems 300 300 (L₀.genv h₀.props) (cutN' n P).1).map (cMatch · L) = .ok true) :
    OkAt P L := by
  have hp := h₀.props
  have hr' : (buildOnItems 300 300 (L₀.genv hp) (cutN' n P).1).map (cMatch · L) = .ok true := hr
  obtain ⟨g, hA, hm⟩ := h₀
  obtain ⟨g', hB, hm'⟩ := checkpoint_step hA hm hp hr'
  have hB' := buildEnv_fuel_le hf hB
  revert g'
  rw [cutN_eq']
  intro g' _ hm' hB'
  exact ⟨g', hB', hm'⟩

/-- `#tlit L : s, n, k`: the literal `L` of `restN' n k s.P`. -/
macro "#tlit " L:ident " : " s:ident ", " n:num ", " k:num : command =>
  `(#clit $L := clitRun 300 300 (restN' $n $k (FrontSrc.P $s)).length (restN' $n $k (FrontSrc.P $s)) over
      sigsOf (restN' $n $k (FrontSrc.P $s)).length (restN' $n $k (FrontSrc.P $s)))

/-- `#tbase L h : s, n, k`: `h : OkAt (restN' n k s.P) L`, in one kernel run. -/
macro "#tbase " L:ident hL:ident " : " s:ident ", " n:num ", " k:num : command =>
  `(theorem $hL : OkAt (restN' $n $k (FrontSrc.P $s)) $L := okAt_base (by decide +kernel))

/-- `#tstep L h from L₀ h₀ : s, n, k`: `h : OkAt (restN' n k s.P) L`, by a kernel run from the literal `L₀` of
`restN' n (k + 1) s.P`. -/
macro "#tstep " L:ident hL:ident " from " L₀:ident h₀:ident " : " s:ident ", " n:num ", " k:num : command =>
  `(theorem $hL : OkAt (restN' $n $k (FrontSrc.P $s)) $L :=
      okAt_step (n := $n) (L₀ := $L₀) $h₀ (by decide +kernel) (by decide +kernel))

/-! ## The generated environment and the literal -/

/-- The checks of `frontGen` on the main term. -/
def mainB' (k tk : Nat) {ζ : Sigs} (E : Env ζ) (B : Binds ζ) (hE : EnvWF E) (e : Lean.Expr) : Bool :=
  match trAny E B hE k tk List.nil e with
  | none => false
  | some ⟨t, _⟩ => (EraseProof.ProgModel.SlowF.inferClosed
      (EraseProof.ProgModel.SlowW.recSel (k + 5 * litBound e)) hE t).toBool

/-- `frontGen` succeeds at `s`, and the checks of its environment have their values on `E`, `B`. -/
def GenOn' (s : FrontSrc) {ζ : Sigs} (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Prop :=
  ∃ r : FrontOK s, frontGen 300 300 s = .ok r ∧
    ∀ F : (ζ : Sigs) → (E : Env ζ) → EnvWF E → Binds ζ → Bool,
      F r.1.ζ r.1.E r.2.2.2.2.2.2.hwf r.1.B = F ζ E hE B

theorem frontGen_of_cLit' {s : FrontSrc} {L : CLit} {g : GEnv s.P}
    (hA : buildEnv 300 300 s.P.length s.P = .ok g) (hm : cMatch g L = true)
    (h : ProgEnv s.P L.ζ L.E L.B ∧ EnvWF L.E) (hv : viewNamesB s.view s.names = true)
    (hp : (preDefsCheck 300 300 L.E L.B h.2 s.view s.cfg s.P).toBool = true)
    (ht : mainB' 300 300 L.E L.B h.2 s.e = true) : GenOn' s L.E h.2 L.B := by
  obtain rfl := GEnv.eq_cLit hm h
  unfold mainB' at ht
  rcases hp' : preDefsCheck 300 300 L.E L.B h.2 s.view s.cfg s.P with e | ⟨⟨hpre⟩⟩
  · rw [hp'] at hp; cases hp
  rcases ht' : trAny L.E L.B h.2 300 300 List.nil s.e with _ | ⟨t, htr⟩
  · rw [ht'] at ht; cases ht
  rw [ht'] at ht
  simp only at ht
  rcases hi : EraseProof.ProgModel.SlowF.inferClosed
    (EraseProof.ProgModel.SlowW.recSel (300 + 5 * litBound s.e)) h.2 t with e | ⟨⟨hty⟩⟩
  · rw [hi] at ht; cases ht
  have key : frontGen 300 300 s = .ok ⟨⟨s.P, L.ζ, L.E, L.B, s.view, s.cfg, List.nil, s.e, t⟩,
      rfl, rfl, rfl, rfl, rfl, ⟨h.1, h.2, viewAgrees_of_B hv,
        PreDefsOK.toB ⟨hpre.1, fun P₁ ci P₀ pre h hp => hpre.2 P₁ ci P₀ pre h hp⟩ h.1, htr, hty⟩⟩ := by
    unfold frontGen
    rw [hA]
    simp only [CLit.genv, hv, hp', ht', hi, dite_true]
  exact ⟨_, key, fun _ => rfl⟩

section
variable {s : FrontSrc} {ζ : Sigs} {E : Env ζ} {hE : EnvWF E} {B : Binds ζ}

theorem k1EnvCheck_of_gen' (hg : GenOn' s E hE B)
    (h₁ : (machineSigmaB s.view s.cfg s.P && natBindsB B && boolBindsB B && boolNPB E B) = true)
    (h₂ : kernelOpsB 300 E hE B = true) (h₃ : foChecksB 300 E hE B = true) :
    k1EnvCheck 300 300 300 s = true := by
  obtain ⟨r, hr, hF⟩ := hg
  unfold k1EnvCheck
  rw [hr]
  show k1EnvB 300 r = true
  obtain ⟨hP, hv, hc, -⟩ := r.2
  have h := hF fun _ E hE B => machineSigmaB s.view s.cfg s.P && natBindsB B && boolBindsB B &&
    boolNPB E B && kernelOpsB 300 E hE B && foChecksB 300 E hE B
  unfold k1EnvB
  rw [hP, hv, hc]
  refine h.trans ?_
  simp only [h₁, h₂, h₃, Bool.and_self]

/-- A check `f` of the generated environment, from its value `F` on `E`, `B`. -/
theorem k1EnvRun_of_gen' (hg : GenOn' s E hE B) (f : ∀ {s : FrontSrc}, FrontOK s → Bool)
    (F : (ζ : Sigs) → (E : Env ζ) → EnvWF E → Binds ζ → Bool)
    (hf : ∀ r : FrontOK s, f r = F r.1.ζ r.1.E r.2.2.2.2.2.2.hwf r.1.B) (h : F ζ E hE B = true) :
    k1EnvRun f 300 300 s = true := by
  obtain ⟨r, hr, hF⟩ := hg
  unfold k1EnvRun
  rw [hr]
  exact (hf r).trans ((hF F).trans h)

end

/-! ## The comparisons in three runs -/

/-- `decOpB` at the comparison `o`, with the test `f` in place of its three. -/
def decPart' {ζ : Sigs} (E : Env ζ) (B : Binds ζ) (o : DecOp)
    (f : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → ι = Metalean.Nat.sig → Bool) :
    Bool :=
  (B o.op).isNone || (decNPB E B &&
    match B ``Nat with
    | some (.ind (ι := ι) ηN s) =>
      match natSig? ι with
      | some ⟨h⟩ => s.val == 0 && f ηN h
      | none => false
    | _ => false)

/-- The type of the propositions of the comparisons. -/
def decB1 {ζ : Sigs} (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  decOps.all fun o => decPart' E B o fun ηN h => MachineEnv.typedB 300 300 E hE B (pDec o.op) (tyP3 ηN h)

/-- The type of the proofs of the comparisons. -/
def decB2 {ζ : Sigs} (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  decOps.all fun o => decPart' E B o fun ηN h => MachineEnv.typedB 300 300 E hE B (hDec o.op) (tyP3 ηN h)

/-- The equations of the comparisons. -/
def decB3 {ζ : Sigs} (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  decOps.all fun o => decPart' E B o fun ηN _ => eqnB 300 300 E hE B ηN o.op

/-- **The three tests of the comparisons give `decOpB`.** -/
theorem decOpB_of_parts' {ζ : Sigs} {E : Env ζ} {hE : EnvWF E} {B : Binds ζ}
    (d1 : decB1 E hE B = true) (d2 : decB2 E hE B = true) (d3 : decB3 E hE B = true) :
    decOpB 300 300 E hE B = true := by
  unfold decOpB
  rw [List.all_eq_true]
  intro o ho
  have h1 := List.all_eq_true.1 d1 o ho
  have h2 := List.all_eq_true.1 d2 o ho
  have h3 := List.all_eq_true.1 d3 o ho
  unfold decPart' at h1 h2 h3
  by_cases hn : (B o.op).isNone = true
  · rw [hn]; rfl
  · rw [Bool.eq_false_iff.2 hn, Bool.false_or, Bool.and_eq_true] at h1 h2 h3 ⊢
    refine ⟨h1.1, ?_⟩
    replace h1 := h1.2
    replace h2 := h2.2
    replace h3 := h3.2
    generalize B ``Nat = b at h1 h2 h3 ⊢
    split at h1
    · rename_i ι ηN s
      generalize hx : natSig? ι = x at h1 h2 h3 ⊢
      cases x with
      | none => cases h1
      | some p =>
        obtain ⟨hp⟩ := p
        simp only [hx, Bool.and_eq_true] at h1 h2 h3 ⊢
        exact ⟨⟨⟨h1.1, h1.2⟩, h2.2⟩, h3.2⟩
    · cases h1

/-! ## The premises -/

/-- The equations of the operations that are not listed one by one in `EnvChecks`. -/
def opsRestB {ζ : Sigs} (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  powEqB 300 E hE B && DivGo.divEqB 300 E hE B && shrEqB 300 E hE B && ModGo.modEqB 300 E hE B &&
    GcdFix.gcdEqB 300 E hE B && BitFix.bitEqB 300 E hE B ``Nat.land and &&
    BitFix.bitEqB 300 E hE B ``Nat.lor or && BitFix.bitEqB 300 E hE B ``Nat.xor bne

/-- `fragR` on an environment. -/
def fragOn (fb : Bool) (A : STy) (s : FrontSrc) (ζ : Sigs) (E : Env ζ) (_ : EnvWF E) (B : Binds ζ) : Bool :=
  match headsOf B with
  | some ηs => decide (inferO fb (evalEnvOf s.view s.cfg s.P) E B ηs 200 List.nil s.e = some A)
  | none => false

/-- The check of the fragment on the generated environment, from its value on `E`, `B`. -/
theorem fragR_of_gen {s : FrontSrc} {ζ : Sigs} {E : Env ζ} {hE : EnvWF E} {B : Binds ζ} {fb : Bool} {A : STy}
    (hg : GenOn' s E hE B) (h : fragOn fb A s ζ E hE B = true) :
    k1EnvRun (fun r => fragR fb A r) 300 300 s = true :=
  k1EnvRun_of_gen' hg _ (fragOn fb A s) (fun r => by unfold fragR fragOn; cases headsOf r.1.B <;> rfl) h

/-- **The checks of the source `s` on the environment of the literal**, one kernel run each. -/
structure EnvChecks (s : FrontSrc) {ζ : Sigs} (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) (fb : Bool) (A : STy) :
    Prop where
  names : viewNamesB s.view s.names = true
  pre : (preDefsCheck 300 300 E B hE s.view s.cfg s.P).toBool = true
  main : mainB' 300 300 E B hE s.e = true
  sigma : (machineSigmaB s.view s.cfg s.P && natBindsB B && boolBindsB B && boolNPB E B) = true
  all : (kernelOps.all fun op =>
    op.name == ``Nat.ble || op.name == ``Nat.add || op.name == ``Nat.beq ||
      moreOps.contains op.name || (decOp? op.name).isSome || (B op.name).isNone) = true
  ble : bleEqB 300 E hE B = true
  add : addEqB 300 E hE B = true
  beq : beqEqB 300 E hE B = true
  sub : subEqB 300 E hE B = true
  mul : mulEqB 300 E hE B = true
  shl : shlEqB 300 E hE B = true
  rest : opsRestB E hE B = true
  dec1 : decB1 E hE B = true
  dec2 : decB2 E hE B = true
  dec3 : decB3 E hE B = true
  fo : foChecksB 300 E hE B = true
  types : EraseProof.Machine.Iface2.opTypesB 300 E hE B = true
  binds : bindsB B = true
  frag : fragOn fb A s ζ E hE B = true

/-- **The checks on the literal give the four premises of `typed_front_full_ops`.** -/
theorem premises_of_lit {s : FrontSrc} {L : CLit} {fb : Bool} {A : STy} (h : OkAt s.P L)
    (c : EnvChecks s L.E h.props.2 L.B fb A) :
    k1EnvCheck 300 300 300 s = true ∧
      k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR 300 r) 300 300 s = true ∧
      k1EnvRun (fun r => bindsB r.1.B) 300 300 s = true ∧
      k1EnvRun (fun r => fragR fb A r) 300 300 s = true := by
  have hg : GenOn' s L.E h.props.2 L.B := by
    have hp := h.props
    obtain ⟨g, hA, hm⟩ := id h
    exact frontGen_of_cLit' hA hm hp c.names c.pre c.main
  have hr := c.rest
  simp only [opsRestB, Bool.and_eq_true] at hr
  have hk : kernelOpsB 300 L.E h.props.2 L.B = true := by
    simp only [kernelOpsB, moreEqB, Bool.and_eq_true, c.ble, c.add, c.beq, c.sub, c.mul, c.shl, hr,
      decOpB_of_parts' c.dec1 c.dec2 c.dec3, c.all, and_self]
  exact ⟨k1EnvCheck_of_gen' hg c.sigma hk c.fo,
    k1EnvRun_of_gen' hg _ (fun _ E hE B => EraseProof.Machine.Iface2.opTypesB 300 E hE B) (fun _ => rfl) c.types,
    k1EnvRun_of_gen' hg _ (fun _ _ _ B => bindsB B) (fun _ => rfl) c.binds,
    fragR_of_gen hg c.frag⟩

end Middle.Typed
