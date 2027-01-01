import Hydropus.CorrectTotal
import Middle.AllProg.NatBody

/-!
# The theorem of the command for operations that keep their Lean body

The operations of the table `natOps` are computed by the run-time system, and `boxB` asks that they are constants without a body. The
front emits some of them with their Lean body (`Nat.pred`, `Nat.blt`, the operations of the machine words), so `boxB` refuses these
programs. The pass `natBody` renames such a constant, which is then an ordinary function.

* `evalS_natBody`: the renamed program has the same value, in the evaluation with machine numbers (`LBEvalS`). The lemma
  `lbeval_natBody` is for the evaluation without them.
* `kernelPureR`: `kernelPure` with this pass, only where `axNoBodyB` fails; otherwise the output is that of `kernelPure`
  (`kernelPureR_eq`).
* `compile_correct_total_rn`: `compile_correct_total_box_std` for `kernelPureR`.

The command runs `kernelPure`; it does not run `kernelPureR`.
-/

set_option autoImplicit false

namespace Hydropus

universe u

section sem
open Lean Erasure EraseProof AsmNat LcnfProof.PassB.N Middle.AllProg.NatBody

variable {σ : Kername → Kername} {lenv : GlobalDeclarations}

/-! ## The renaming and the encodings -/

theorem spine_rn : ∀ t : LBTerm, AsmNat.spine (rn σ t) = AsmNat.spine t
  | .app f a => by
    have h : primVal? (rn σ a) = primVal? a := by cases a <;> rfl
    simp only [rn, AsmNat.spine, spine_rn f, h]
  | .bvar _ => rfl
  | .box => rfl
  | .fvar _ => rfl
  | .lambda _ _ => rfl
  | .letIn _ _ _ => rfl
  | .const _ => rfl
  | .construct _ _ _ => rfl
  | .case _ _ _ => rfl
  | .proj _ _ => rfl
  | .fix _ _ => rfl
  | .prim _ => rfl

theorem encLit_rn (na : BinderName) (b : LBTerm) : encLit? (.lambda na (rn σ b)) = encLit? (.lambda na b) := by
  cases na with
  | anon => rfl
  | named s => simp only [encLit?, spine_rn]

theorem decS_rn (t : LBTerm) : decS (rn σ t) = decS t := by
  cases t with
  | lambda na b => exact encLit_rn na b
  | _ => rfl

theorem mapM_decS_rn : ∀ vs : List LBTerm, (vs.map (rn σ)).mapM decS = vs.mapM decS
  | .nil => rfl
  | v :: vs => by simp only [List.map_cons, List.mapM_cons, decS_rn, mapM_decS_rn vs]

theorem rn_enc (n : Nat) : rn σ (enc n) = enc n := by
  unfold enc
  split
  · rfl
  · unfold limbVal
    simp only [rn, rn_mkApps, List.map_map]
    rfl

theorem rn_toLB (r : NatRes) : rn σ r.toLB = r.toLB := by
  cases r with
  | nat n => exact rn_enc n
  | bool b => cases b <;> rfl
  | dec b => cases b <;> rfl

theorem gS_rn {op : NatOp} {vs : List LBTerm} {r : LBTerm} (h : gS op vs = some r) :
    gS op (vs.map (rn σ)) = some (rn σ r) := by
  unfold gS at h ⊢
  rw [List.length_map, mapM_decS_rn]
  split at h
  · rename_i hl
    rw [ite_eq_left (by exact hl)]
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [hx, rn_toLB]; rfl
  · cases h

/-! ## The operations without a body keep their name -/

theorem sig_ax {c : Kername} (h : lookupConst lenv c = some ⟨none⟩) : sig lenv c = c := by
  simp [sig, bodied, h]

theorem lookup_ax (hf : freshB lenv = true) {c : Kername} (h : lookupConst lenv c = some ⟨none⟩) :
    lookupConst (rnEnv (sig lenv) lenv) c = some ⟨none⟩ := by
  have := lookupConst_sig hf h
  rwa [sig_ax h] at this

/-- An operation that is an axiom of the renamed environment is one of the old environment. -/
theorem isRAxApp_rn (hf : freshB lenv = true) {t : LBTerm} (h : isRAxApp RNatS lenv t = false) :
    isRAxApp RNatS (rnEnv (sig lenv) lenv) (rn (sig lenv) t) = false := by
  unfold isRAxApp at h ⊢
  rw [headOf_rn]
  cases hh : headOf t with
  | const c =>
    rw [hh] at h
    simp only [rn] at h ⊢
    by_cases hb : bodied lenv c = true
    · have : RNatS (sig lenv c) = none := by
        have h1 := natOpOf_freshK c
        unfold natOpOf at h1
        simp only [sig, hb, ite_true, RNatS, h1, Option.map_none]
      rw [this]; simp
    · have hs : sig lenv c = c := by simp [sig, hb]
      cases hR : (RNatS c).isSome with
      | false => rw [hs, hR]; simp
      | true =>
        rw [hR, Bool.and_true] at h
        rw [hs, hR, Bool.and_true]
        cases hl : lookupConst lenv c with
        | some cb =>
          have := lookupConst_sig hf hl
          rw [hs] at this
          rw [this]
          rw [hl] at h
          simpa using h
        | none =>
          -- `c` is not a fresh name, so an entry with the new name `c` has the old name `c`
          have hfr : ∀ d, freshK d ≠ c := by
            rintro d rfl
            have h1 := natOpOf_freshK d
            unfold natOpOf at h1
            simp [RNatS, h1] at hR
          have hi : ∀ e ∈ lenv, sig lenv e.1 = sig lenv c → e.1 = c := by
            intro e _ he
            rw [hs] at he
            unfold sig at he
            split at he
            · exact absurd he (hfr _)
            · exact he
          have hfind := find_rnEnv hi
          rw [hs] at hfind
          unfold lookupConst at hl ⊢
          rw [hfind]
          cases hf' : lenv.find? (·.1 == c) with
          | none => rfl
          | some e =>
            obtain ⟨k, d⟩ := e
            cases d with
            | constantDecl cb => rw [hf'] at hl; cases hl
            | inductiveDecl m => rfl
  | _ => rfl

theorem rn_axApps {c : Kername} (h : lookupConst lenv c = some ⟨none⟩) (vs : List LBTerm) :
    rn (sig lenv) (mkApps (.const c) vs) = mkApps (.const c) (vs.map (rn (sig lenv))) := by
  rw [rn_mkApps]
  simp only [rn, sig_ax h]

/-- **The renaming keeps the evaluation with machine numbers.** -/
theorem evalS_natBody {fl : WcbvFlags} (hf : freshB lenv = true) {t v : LBTerm} (h : LBEvalS RNatS fl lenv t v) :
    LBEvalS RNatS fl (rnEnv (sig lenv) lenv) (rn (sig lenv) t) (rn (sig lenv) v) := by
  induction h with
  | box _ _ ih1 ih2 => exact .box ih1 ih2
  | beta _ hn _ _ ih1 ih2 ih3 =>
    rw [rn_csubst] at ih3
    exact .beta ih1 (by rw [encLit_rn]; exact hn) ih2 ih3
  | zeta _ _ ih1 ih2 =>
    rw [rn_csubst] at ih2
    exact .zeta ih1 ih2
  | iota a _ c d e f _ ih1 ih2 =>
    rw [rn_ctorApps] at ih1
    rw [rn_iotaRed] at ih2
    exact .iota a ih1 (ctorIsPropParsDecl_sig hf c) (rnB_get d) (by simpa using e) (by simpa using f) ih2
  | iotaSing a _ c d _ ih1 ih2 =>
    subst d
    rw [rn_substl] at ih2
    refine .iotaSing a ih1 (indIsPropAndPars_sig hf c) rfl ?_
    simpa [List.map_replicate, rn] using ih2
  | fix a _ _ d _ ih1 ih2 ih3 =>
    rw [rn_fixApps] at ih1
    simp only [rn, rn_mkApps] at ih3
    exact .fix a ih1 ih2 (by simpa using rn_cunfoldFix d) ih3
  | fixValue a _ _ d e ih1 ih2 =>
    rw [rn_fixApps] at ih1
    simp only [rn, rn_fixApps]
    exact .fixValue a ih1 ih2 (rn_cunfoldFix d) (by simpa using e)
  | fix' a _ c _ _ ih1 ih2 ih3 => exact .fix' a ih1 (rn_cunfoldFix c) ih2 ih3
  | delta a b _ ih => exact .delta (lookupConst_sig hf a) (by simp [b]) ih
  | proj a _ c d e _ ih1 ih2 =>
    rw [rn_ctorApps] at ih1
    exact .proj a ih1 (ctorIsPropParsDecl_sig hf c) (by simpa using d) (by simp [List.getElem?_map, e]) ih2
  | projProp a _ c ih => exact .projProp a ih (indIsPropAndPars_sig hf c)
  | construct a b _ d _ ih1 ih2 =>
    rw [rn_ctorApps] at ih1
    simp only [rn, rn_ctorApps]
    exact .construct a (lookupCtor_sig hf b) ih1 (by simpa using d) ih2
  | appCong _ b _ ih1 ih2 =>
    refine .appCong ih1 ?_ ih2
    simp only [Bool.or_eq_false_iff] at b ⊢
    rw [isLambdaT_rn, isFixApp_rn, isFixT_rn, isBoxT_rn, isConstructApp_rn, isPrimApp_rn]
    exact ⟨b.1, isRAxApp_rn hf b.2⟩
  | prim => exact .prim
  | @atom t' a =>
    refine .atom ?_
    cases t' with
    | construct i c args =>
      cases args with
      | nil =>
        simp only [lbAtom] at a
        simp only [rn, rnL, lbAtom]
        cases hl : lookupCtor lenv i c with
        | none => simp [hl] at a
        | some y => rw [lookupCtor_sig hf hl]; simpa [hl] using a
      | cons _ _ => simp [lbAtom] at a
    | _ => simp [lbAtom, rn] at a ⊢
  | axConst a b c =>
    simp only [rn, sig_ax a]
    exact .axConst (lookup_ax hf a) b c
  | axPartial _ b c d _ ih1 ih2 =>
    rw [rn_axApps b] at ih1 ⊢
    simp only [rn, List.map_append, List.map_cons, List.map_nil]
    exact .axPartial ih1 (lookup_ax hf b) c (by simpa using d) ih2
  | axFull _ b c d _ f ih1 ih2 =>
    rw [rn_axApps b] at ih1
    have c' := c
    unfold RNatS at c'
    obtain ⟨op, -, hop⟩ := Option.map_eq_some_iff.1 c'
    cases hop
    have := gS_rn (σ := sig lenv) f
    simp only [List.map_append, List.map_cons, List.map_nil] at this
    exact .axFull ih1 (lookup_ax hf b) c (by simpa using d) ih2 this

end sem

/-! ## The route with the pass -/

section route
open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open PureVeir.Compiler PureVeir.Proof Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E Middle.M4 Middle.EmitWf
open Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.EtaOps
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK Middle.ComposeK.Iface5 Middle.ComposeK.Iface9 Middle.ComposeK.Iface15
open Middle.AllProg.NatBody (natBody freshB)
open NaturalModel.E4.Gen.Mach (classP KernelNat KernelNatStd)

/-- **The pass**: `natBody`, only if an operation of the table has a body. -/
def rnOps (L : LProg) : LProg := if LcnfProof.PassB.N.axNoBodyB L.1 then L else natBody L

/-- **The condition of the pass**: no operation of the table has a body, or no constant of the program has a name that the pass gives. -/
def rnOkB (L : LProg) : Bool := LcnfProof.PassB.N.axNoBodyB L.1 || freshB L.1

/-- The refusal where `rnOkB` does not hold, with the constants whose name ends as those of the pass. -/
def freshRefusal (L : LProg) : Refusal :=
  ⟨"renaming of the operations", "the name of a constant of the program is reserved for the compiler: " ++
    ", ".intercalate ((L.1.filter fun e => e.1.id == "natBody_").map fun e => reprStr e.1)⟩

/-- **`kernelPure` with the pass `rnOps`** before `etaOps`. It refuses a program that does not satisfy the condition `rnOkB` of the
pass: the renaming would identify a constant of the user with an operation (`FreshTest.lean`). `st`: the stage after `etaOps`, as in
`kernelPure`. -/
def kernelPureR (box : Middle.Red.BoxOpts) (s : FrontSrc) (st : Middle.Word.Stage := Middle.Word.stageFor s) :
    Except Refusal (Array (Decl .impure)) :=
  match frontMDOf s.view s.cfg s.e with
  | .error err => .error (frontRefusal s err)
  | .ok L => if rnOkB L then match (tailK4 rounds box).compile (st.f (etaOps (rnOps L))) with
      | .ok ds => .ok ds
      | .error _ => .error (tailRefusalHint box (rnOps L) st.f)
    else .error (freshRefusal L)

/-- **An output of `kernelPureR` satisfies the condition of the pass.** -/
theorem kernelPureR_ok {box : Middle.Red.BoxOpts} {s : FrontSrc} {st : Middle.Word.Stage} {ds : Array (Decl .impure)}
    (h : kernelPureR box s st = .ok ds) :
    ∃ L, frontMDOf s.view s.cfg s.e = .ok L ∧ rnOkB L = true ∧ (tailK4 rounds box).compile (st.f (etaOps (rnOps L))) = .ok ds := by
  unfold kernelPureR at h
  split at h
  · cases h
  · rename_i L hL
    split at h
    · rename_i hf
      split at h
      · rename_i ds' hds
        cases h
        exact ⟨L, hL, hf, hds⟩
      · cases h
    · cases h

/-- Where no operation has a body, the output is that of the command, at every stage. -/
theorem kernelPureR_eq {box : Middle.Red.BoxOpts} {s : FrontSrc} {st : Middle.Word.Stage} {L : LProg}
    (hL : frontMDOf s.view s.cfg s.e = .ok L) (h : LcnfProof.PassB.N.axNoBodyB L.1 = true) :
    kernelPureR box s st = kernelPure box s st := by
  have e : rnOps L = L := by simp only [rnOps, h, ite_true]
  unfold kernelPureR kernelPure Middle.Word.runKS
  simp only [hL, e, rnOkB, h, Bool.true_or, ite_true]
  cases (tailK4 rounds box).compile (st.f (etaOps L)) <;> rfl

/-- **The check of the λ□ program after the pass.** The condition `rnOkB` of the pass is not part of it: `kernelPureR` checks it. -/
def boxRB (s : FrontSrc) : Bool :=
  match frontMDOf s.view s.cfg s.e with
  | .ok L => wfLBNB (rnOps L) && opsDeclPB (rnOps L)
  | .error _ => false

theorem rnOps_eval {L : LProg} {n : Nat} (hf : rnOkB L = true) (h : LBoxN.Eval L n) :
    LBoxN.Eval (rnOps L) n := by
  unfold rnOkB at hf
  unfold rnOps
  split
  · exact h
  · rename_i hb
    have hf : freshB L.1 = true := by simpa [hb] using hf
    have := evalS_natBody hf h
    rw [rn_enc] at this
    exact this

/-- `pure_of_front_value` at a λ□ program, at every stage. -/
theorem pure_of_box {L : LProg} {st : Middle.Word.Stage} {n₀ n : Nat} {b : Middle.Red.BoxOpts} {ds : Array (Decl .impure)}
    (hwn : WfLBN L) (hod : OpsDeclP L) (hev : LBoxN.Eval L n) (hds : (tailK4 n₀ b).compile (st.f (etaOps L)) = .ok ds) :
    PureN.Eval ds n ∧ WfPure ds := by
  have hwq : WfLB (etaOps L) := etaOps_wfLB_decl hwn hod
  have hw' := st.sound.1 _ _ hwq rfl
  obtain ⟨w, hw, e⟩ := st.sound.2 _ _ (enc n) hwq rfl (etaOps_firstOrder hwn hev)
  cases e n rfl
  obtain ⟨m, hm, hR⟩ := (tailK4 n₀ b).correct hw' hds hw
  have e : m = n := by
    obtain ⟨_, u₄, -, ⟨_, u₃, -, ⟨_, u₂, -, ⟨_, u₁, -, e₁, e₂⟩, e₃⟩, e₄⟩, e₅⟩ := hR
    exact e₅.trans (e₄.trans (e₃.trans (e₂.trans e₁)))
  exact ⟨e ▸ hm, (tailK4 n₀ b).wf hw' hds⟩

/-- **`compile_correct_total_box_std` for `kernelPureR`**: also programs in which an operation of the table keeps its Lean body. -/
theorem compile_correct_total_rn {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config}
    {s : FrontSrc} {ds : Array (Decl .impure)} {o : Output} (hbox : boxRB s = true)
    {k : Nat} {ns : List Name} {v : EnvView} (hcl : inClass k ns v s = true)
    (hp : kernelPureR c.route.box s = .ok ds) (ho : emit c ds = .ok o) :
    ∃ n : Nat, o.Correct c n ∧ KernelNatStd.{u} (classP v ns) s.e n := by
  obtain ⟨lenv, tb, ⟨decls, inl, hcd, hep⟩, n, hev, hn⟩ := runs_of_inClass hm hi hcl
  have hL : frontMDOf s.view s.cfg s.e = .ok (lenv, tb) := by simp only [frontMDOf, hcd, hep]
  unfold boxRB at hbox
  rw [hL] at hbox
  simp only [Bool.and_eq_true] at hbox
  obtain ⟨h2, h3⟩ := hbox
  obtain ⟨L, hL', h1, hds⟩ := kernelPureR_ok hp
  cases hL.symm.trans hL'
  obtain ⟨hpure, hw⟩ := pure_of_box (n := n) (wfLBN_of_B h2) (opsDeclP_of_B h3) (rnOps_eval h1 hev) hds
  exact ⟨n, emit_correct hpure hw.wcheck ho, hn⟩

end route

end Hydropus
