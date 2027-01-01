import Middle.Inline.Accept.Repair
import Middle.Inline.Accept.Counter
import Middle.Inline.Big.ClassWhy
import Middle.M4.NamesSplit

/-!
# The class of the program that the front returns

Every λpure program of the kernel front has `WfPure` (the postcondition of `tailK4`). **`class_of_wf`** splits the class `classB` in three parts:

* what follows from `WfPure`: distinct names of declarations and of symbols, no clash with the code of a closure, a main function without parameters, and no
  function with the symbol of an operation on `Nat` other than `Nat.pred`;
* `boundB`: two bounds on sizes;
* `restB`: the rest. It does **not** follow from `WfPure` and bounds (`emits_of_wf_false`): `WfPure` has no check of the scope of a variable, and it admits a
  function with the symbol `pg_inc`.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcMain.Gate
open Pipeline.Spec E2E.NatW E2E.NatE2E
open LcnfProof.PassB (mainName)
open Middle.Inline.Hyd Middle.Inline.Big

namespace Middle.Inline.Accept

/-! ## `WfPure` is not enough -/

theorem incName_wf : WfPure incName := (Middle.M4.NamesSplit.wfPure_iff_E _).mpr (by decide +kernel)

theorem emit_incName : ¬ ∃ o, Hydropus.emit plain incName = .ok o := by
  rintro ⟨o, h⟩
  have h1 : Middle.Inline.Tag.rcCheckB plain.route.kind (plain.route.dsBig incName) = false := by decide +kernel
  have h2 : plain.route.gate incName = false := by decide +kernel
  rcases gate_of_emit h with h | h
  · rw [h1] at h; cases h
  · rw [h2] at h; cases h

/-- **Also with the whole postcondition of the front in place of `wcheck` the statement is false**, for every bound `B` that this program with two functions meets. -/
theorem emits_of_wf_false {B : Hydropus.Config → Array (Decl .impure) → Prop} (hB : B plain incName) :
    ¬ ∀ c ds, WfPure ds → B c ds → ∃ o, Hydropus.emit c ds = .ok o :=
  fun h => emit_incName (h plain incName incName_wf hB)

/-! ## The parts of the class -/

/-- The declarations that the main function reaches. -/
def reached (ds : Array (Decl .impure)) : List (Decl .impure) := keep (reachD mainName (srcA ds)) (srcA ds)

/-- **The bounds on sizes**: a function of which the program makes a closure has fewer than 8190 parameters, and the program has fewer than `5·10^11` calls and
constructors. The bounds on a constructor (number below 245, fewer than 256 fields) and on a literal (below `2^63`) are in `restB`, in the typing of the code. -/
def boundB (ds : Array (Decl .impure)) : Bool :=
  ((reached ds).all fun d => !(cloN (reached ds)).contains d.name || decide (d.params.size < 8190)) && decide (sizeP (reached ds) < 500000000000)

/-- **What is left**: the called names are functions of the program or operations with code, the code is typed and closed, closures are of functions of the program,
jumps are in scope with the right number of arguments, the tags of a `match` are those of an object, and no function has a symbol of the emitter or of the
run-time system. -/
def restB (on : Bool) (ds : Array (Decl .impure)) : Bool :=
  let S := srcA ds
  let Ks := reached ds
  ((bsOf (reachD mainName S) S).all fun f => decide (f ∈ natPrimsC)) && (Ks.all fun d => tyD (tP .nil S) natPrimsC d) &&
    (Ks.all fun d => !rtSym (sy d.name)) && (Ks.all fun d => !fixSyms.contains (sy d.name)) &&
    ((cloN Ks).all fun g => (Ks.map (·.name)).contains g) && Ks.all lblD && jarS mainName S && tagsS mainName S &&
    (!on || Ks.all fun d => decide (sy ``Nat.pred ≠ sy d.name))

theorem nodupS_of {l : List String} (h : l.Nodup) : nodupS l = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    show (!l.contains a && nodupS l) = true
    rw [ih h2, Bool.and_true]
    simpa using h1

theorem natPrims_spec : ∀ f ∈ natPrimsC, f ∈ specPrims := by
  have h : (natPrimsC.all fun f => specPrims.contains f) = true := by decide +kernel
  intro f hf
  simpa using List.all_eq_true.1 h f hf

theorem natPrims_fix : ∀ f ∈ natPrimsC, fixSyms.contains (sy f) = false := by
  have h : (natPrimsC.all fun f => !fixSyms.contains (sy f)) = true := by decide +kernel
  intro f hf
  simpa using List.all_eq_true.1 h f hf

theorem natPrims_nodup : (natPrimsC.map sy).Nodup := nodupS_sound (by decide +kernel)

theorem natTag_spec : ∀ g ∈ natTagPrims, g ∈ specPrims ∨ g = ``Nat.pred := by decide +kernel

theorem apD_name (d : Decl .impure) : (Uniq.apD d).name = d.name := by unfold Uniq.apD; split <;> rfl
theorem apD_params (d : Decl .impure) : (Uniq.apD d).params = d.params := by unfold Uniq.apD; split <;> rfl

theorem reachL_nodup (l : List (Decl .impure)) : ∀ (n : Nat) (todo don : List Name), don.Nodup → (reachL l n todo don).Nodup
  | 0, _, _, h => h
  | _ + 1, .nil, _, h => h
  | n + 1, .cons f fs, don, h => by
    show (if don.contains f = true then reachL l n fs don else reachL l n (refsN l f ++ fs) (List.cons f don)).Nodup
    split
    · exact reachL_nodup l n _ _ h
    · rename_i hc
      exact reachL_nodup l n _ _ (List.nodup_cons.2 ⟨by simpa using hc, h⟩)

theorem reachL_mono (l : List (Decl .impure)) : ∀ (n : Nat) (todo don : List Name), ∀ f ∈ don, f ∈ reachL l n todo don
  | 0, _, _, _, h => h
  | _ + 1, .nil, _, _, h => h
  | n + 1, .cons g fs, don, f, h => by
    show f ∈ if don.contains g = true then reachL l n fs don else reachL l n (refsN l g ++ fs) (List.cons g don)
    split
    · exact reachL_mono l n _ _ f h
    · exact reachL_mono l n _ _ f (List.mem_cons_of_mem _ h)

/-- The worklist reaches a name once. -/
theorem reachD_nodup (root : Name) (l : List (Decl .impure)) : (reachD root l).Nodup := reachL_nodup l _ _ _ List.nodup_nil

/-- The worklist reaches the root. -/
theorem root_reachD (root : Name) (l : List (Decl .impure)) : root ∈ reachD root l :=
  reachL_mono l ((l.map fun d => (refsD d).length).sum + 1) (refsN l root ++ List.nil) (List.cons root List.nil) root List.mem_cons_self

theorem nodup_inj {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (e : f a = f b) : a = b := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with ea | ha' <;> rcases List.mem_cons.1 hb with eb | hb'
    · exact ea.trans eb.symm
    · exact (h.1 (List.mem_map.2 ⟨b, hb', by rw [← e, ea]⟩)).elim
    · exact (h.1 (List.mem_map.2 ⟨a, ha', by rw [e, eb]⟩)).elim
    · exact ih h.2 ha' hb'

theorem nodup_map_on {α β : Type} {f : α → β} {l : List α} (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons c l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih (fun a ha b hb => hf a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) h.2⟩
    obtain ⟨a, ha, e⟩ := List.mem_map.1 hm
    exact h.1 (hf a (List.mem_cons_of_mem _ ha) c List.mem_cons_self e ▸ ha)

/-- The facts on names in `WfPure`, for a list of declarations. -/
structure NamesOK (l : List (Decl .impure)) : Prop where
  nd : (l.map (fun d => sy d.name) ++ l.map fun d => sy d.name ++ "._clo").Nodup
  spec : ∀ g ∈ specPrims, ∀ d ∈ l, sy d.name ≠ sy g ∧ sy d.name ++ "._clo" ≠ sy g
  specClo : ∀ g ∈ specPrims, ∀ d ∈ l, sy d.name ≠ sy g ++ "._clo"

theorem namesOK {l : List (Decl .impure)} (h : namesP2 l = true) : NamesOK l := by
  unfold namesP2 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, -⟩, -⟩, h2⟩, -⟩, -⟩ := h
  unfold namesB2 at h1
  rw [Bool.and_eq_true] at h1
  have key : ∀ g ∈ specPrims, ∀ d ∈ l, sy d.name ≠ sy g ∧ sy d.name ++ "._clo" ≠ sy g ∧ sy d.name ≠ sy g ++ "._clo" := by
    intro g hg d hd
    have h3 := List.all_eq_true.1 h2 g hg
    simp only [Bool.and_eq_true] at h3
    have h4 := List.all_eq_true.1 h3.2 d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
    exact ⟨h4.1.1.1, h4.1.1.2, h4.1.2⟩
  exact ⟨of_decide_eq_true h1.1, fun g hg d hd => ⟨(key g hg d hd).1, (key g hg d hd).2.1⟩, fun g hg d hd => (key g hg d hd).2.2⟩

/-- **A program with good names, a main function, the bounds and the rest is of the class.** -/
theorem class_of_names {on : Bool} {ds : Array (Decl .impure)} (hnm : namesP2 (wrapDs ds) = true) (hm : ∃ d ∈ wrapDs ds, d.name = mainName ∧ d.params.size = 0)
    (hb : boundB ds = true) (hr : restB on ds = true) : classB on ds = true := by
  have hN := namesOK hnm
  unfold restB at hr
  simp only [Bool.and_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r6⟩, r7⟩, r8⟩, r9⟩, r10⟩ := hr
  unfold boundB at hb
  rw [Bool.and_eq_true] at hb
  -- a reached declaration is one of the front, with another body
  have hmem : ∀ d ∈ srcA ds, ∃ d' ∈ wrapDs ds, d.name = d'.name ∧ d.params = d'.params := by
    intro d hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact ⟨d', hd', apD_name d', apD_params d'⟩
  have hsub : ∀ d ∈ reached ds, d ∈ srcA ds := fun d hd => (List.mem_filter.1 hd).1
  have hnames : (srcA ds).map (fun d => sy d.name) = (wrapDs ds).map fun d => sy d.name := by
    show ((wrapDs ds).map Uniq.apD).map (fun d => sy d.name) = _
    rw [List.map_map]
    exact List.map_congr_left fun d _ => by show sy (Uniq.apD d).name = _; rw [apD_name]
  have hndS : ((srcA ds).map fun d => sy d.name).Nodup := by rw [hnames]; exact (List.nodup_append.1 hN.nd).1
  have hndN : ((srcA ds).map (·.name)).Nodup := by
    have e : (srcA ds).map (fun d => sy d.name) = ((srcA ds).map (·.name)).map sy := by rw [List.map_map]; rfl
    rw [e] at hndS
    exact hndS.of_map _
  have hspec : ∀ g ∈ specPrims, ∀ d ∈ srcA ds, sy d.name ≠ sy g ∧ sy d.name ++ "._clo" ≠ sy g := by
    intro g hg d hd
    obtain ⟨d', hd', e, -⟩ := hmem d hd
    rw [e]
    exact hN.spec g hg d' hd'
  have hclo : ∀ d ∈ srcA ds, ∀ d₁ ∈ srcA ds, sy d.name ++ "._clo" ≠ sy d₁.name := by
    intro d hd d₁ hd₁ e
    obtain ⟨d', hd', e1, -⟩ := hmem d hd
    obtain ⟨d₁', hd₁', e2, -⟩ := hmem d₁ hd₁
    rw [e1, e2] at e
    exact (List.nodup_append.1 hN.nd).2.2 _ (List.mem_map.2 ⟨d₁', hd₁', rfl⟩) _ (List.mem_map.2 ⟨d', hd', rfl⟩) e.symm
  have hBs : ∀ f ∈ bsOf (reachD mainName (srcA ds)) (srcA ds), f ∈ natPrimsC := fun f hf => of_decide_eq_true (List.all_eq_true.1 r1 f hf)
  -- the names of the module
  have hfilter : ((bsOf (reachD mainName (srcA ds)) (srcA ds)).filter fun f => !(([] : List MemCall).any fun e => e.name == f)) =
      bsOf (reachD mainName (srcA ds)) (srcA ds) := List.filter_eq_self.2 fun f _ => rfl
  have g5 : ((reached ds).any fun d => decide (d.name = mainName) && decide (d.params.size = 0)) = true := by
    obtain ⟨d', hd', hn, h0⟩ := hm
    refine List.any_eq_true.2 ⟨Uniq.apD d', List.mem_filter.2 ⟨List.mem_map.2 ⟨d', hd', rfl⟩, ?_⟩, ?_⟩
    · rw [apD_name, hn]
      simpa using root_reachD mainName (srcA ds)
    · rw [apD_name, apD_params, hn]
      simpa using h0
  have hL : ∀ f ∈ (reached ds).map (·.name) ++ (bsOf (reachD mainName (srcA ds)) (srcA ds) ++ ([] : List MemCall).map (·.name)),
      (∃ d ∈ reached ds, d.name = f) ∨ f ∈ natPrimsC := by
    intro f hf
    rw [List.map_nil, List.append_nil] at hf
    rcases List.mem_append.1 hf with hf | hf
    · exact .inl (List.mem_map.1 hf)
    · exact .inr (hBs f hf)
  have g1 : decide ((srcA ds).map (·.name)).Nodup = true := decide_eq_true hndN
  have gK : ((reached ds).all fun d => tyD (tP [] (srcA ds)) natPrimsC d && !rtSym (sy d.name) &&
      (!(cloN (reached ds)).contains d.name || decide (d.params.size < 8190))) = true := by
    refine List.all_eq_true.2 fun d hd => ?_
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨List.all_eq_true.1 r2 d hd, List.all_eq_true.1 r3 d hd⟩, List.all_eq_true.1 hb.1 d hd⟩
  have g6 : nodupS (((reached ds).map (·.name) ++ (bsOf (reachD mainName (srcA ds)) (srcA ds) ++ ([] : List MemCall).map (·.name))).map sy) = true := by
    refine nodupS_of ?_
    rw [List.map_nil, List.append_nil, List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_map]
      exact hndS.sublist (List.filter_sublist.map _)
    · refine nodup_map_on (fun a ha b hb e => ?_) (List.Nodup.filter _ (reachD_nodup mainName (srcA ds)))
      exact nodup_inj natPrims_nodup (hBs a ha) (hBs b hb) e
    · intro a ha b hb e
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hb
      exact (hspec g (natPrims_spec g (hBs g hg)) d (hsub d hd)).1 e
  have g7 : (((reached ds).map (·.name) ++ (bsOf (reachD mainName (srcA ds)) (srcA ds) ++ ([] : List MemCall).map (·.name))).all
      fun f => !fixSyms.contains (sy f)) = true := by
    refine List.all_eq_true.2 fun f hf => ?_
    rcases hL f hf with ⟨d, hd, rfl⟩ | h
    · exact List.all_eq_true.1 r4 d hd
    · rw [natPrims_fix f h]; rfl
  have g8 : ((cloN (reached ds)).all fun g => ((reached ds).map (·.name) ++ (bsOf (reachD mainName (srcA ds)) (srcA ds) ++
      ([] : List MemCall).map (·.name))).all fun f => decide (sy g ++ "._clo" ≠ sy f)) = true := by
    refine List.all_eq_true.2 fun g hg => List.all_eq_true.2 fun f hf => decide_eq_true ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (by simpa using List.all_eq_true.1 r6 g hg : g ∈ (reached ds).map (·.name))
    rcases hL f hf with ⟨d₁, hd₁, rfl⟩ | h
    · exact hclo d (hsub d hd) d₁ (hsub d₁ hd₁)
    · exact (hspec f (natPrims_spec f h) d (hsub d hd)).2
  have hR : classR mainName (srcA ds) = true := by
    unfold classR classS classX
    dsimp only
    rw [hfilter]
    change (((((((((decide ((srcA ds).map (·.name)).Nodup && (bsOf (reachD mainName (srcA ds)) (srcA ds)).all fun f => decide (f ∈ natPrimsC)) &&
      (reached ds).all fun d => tyD (tP [] (srcA ds)) natPrimsC d && !rtSym (sy d.name) &&
        (!(cloN (reached ds)).contains d.name || decide (d.params.size < 8190))) &&
      (reached ds).any fun d => decide (d.name = mainName) && decide (d.params.size = 0)) && _) && _) && _) &&
      decide (sizeP (reached ds) < 500000000000)) && (cloN (reached ds)).all fun g => ((reached ds).map (·.name)).contains g) && (reached ds).all lblD) = true
    rw [g1, r1, gK, g5, hb.2, r6, r7]
    simp only [Bool.true_and, Bool.and_true]
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨g6, g7⟩, g8⟩
  have hNat : natS on mainName (srcA ds) = true := by
    unfold natS
    rw [Bool.or_eq_true] at r10 ⊢
    refine r10.imp id fun h => List.all_eq_true.2 fun d hd => List.all_eq_true.2 fun g hg => decide_eq_true ?_
    rcases natTag_spec g hg with h' | rfl
    · exact fun e => (hspec g h' d (hsub d hd)).1 e.symm
    · exact of_decide_eq_true (List.all_eq_true.1 h d hd)
  unfold Middle.Inline.Big.classB
  dsimp only
  rw [hR, r8, hNat, r9]
  rfl

/-- **A program with `WfPure`, the bounds and the rest is of the class.** -/
theorem class_of_wf {on : Bool} {ds : Array (Decl .impure)} (hw : WfPure ds) (hb : boundB ds = true) (hr : restB on ds = true) : classB on ds = true := by
  refine class_of_names hw.names ?_ hb hr
  have hs := hw.sig
  unfold sigBP at hs
  cases hf : (IProg.ofDeclsP (wrapDs ds)).decl? mainName with
  | none => rw [hf] at hs; cases hs
  | some d' =>
    rw [hf] at hs
    obtain ⟨hm, e⟩ := IProg.ofDeclsP_decl hf
    simp only [Bool.and_eq_true] at hs
    exact ⟨d', hm, e, by simpa using hs.1.2⟩

/-! ## The statement for a program of the front -/

/-- **A program with the postcondition of the front, the bounds and the rest gets a text**, for every configuration and whatever the passes do, if VeIR reads the
module back. -/
theorem emits_of_wf {c : Hydropus.Config} {ds : Array (Decl .impure)} (hw : WfPure ds) (hb : boundB ds = true) (hr : restB c.route.natTag ds = true)
    (hR : Reads (bare c).route ds) : ∃ c' o, emitAny c ds = .ok (c', o) :=
  emitAny_of_class (class_of_wf hw hb hr) hR

end Middle.Inline.Accept
