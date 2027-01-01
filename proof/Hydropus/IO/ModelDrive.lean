import Hydropus.IO.ModelNum

/-!
# The driver of a kit on the model

The driver keeps the closure of `main`, `ask` and the tree. For each use it takes one more reference with `pg_inc`, which the call then consumes, and at
the end it gives its own references back with `pg_dec`. The state after each step is `St` (`Heap.lean`) with the values that the driver holds.

* `retain_ideal`, `release_ideal`, `askNode_ideal`: the steps. `askNode_ideal`: `ask` at a node leaves what the driver holds as it was.
* `driveFrom_ideal`: the loop, by induction on the trace. `drive_ideal`: the whole run, after which the driver holds nothing.
* **`model_drive`**: the same on the model of the module, by `Transfer.lean`.

**The largest count.** `pg_inc` at the largest count fails (`St.inc` gives `OkOrFail`), so no premise on the number of references is needed.
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcRlink
open Middle.Inline.Hyd (Route)
open Middle.RouteRR.RcM (VBuilt FewFuncs)
open Middle.Inline.Big (NumLink tableB)

namespace Hydropus.IO

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local instance 2000] PureVeir.Proof.RcMain.Free.Reu.rankAny
set_option linter.concreteInstances false

theorem unbox_wd {n : Nat} (h : n < 2 ^ 63) : unbox (wd (2 * n + 1)) = some n := by
  have e : (UInt64.ofNat (2 * n + 1)).toNat = 2 * n + 1 := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  show (if (UInt64.ofNat (2 * n + 1)).toNat % 2 = 1 then some ((UInt64.ofNat (2 * n + 1)).toNat / 2) else none) = some n
  rw [e, ite_eq_left (by omega)]
  congr 1
  omega

theorem Trace.head {N : Obs → Nat → Prop} {t : Obs} {rs : List Nat} {ops : List (Nat × Nat)} {res : Option Nat} (H : Trace N t rs ops res) :
    ∃ n, N (t.ask 0) n := by
  cases H with
  | done h _ => exact ⟨_, h⟩
  | wait h _ => exact ⟨_, h⟩
  | step h _ _ => exact ⟨_, h⟩

/-- The values of the parts of `ask t i`. -/
theorem ValObs.ask_parts {P : IProg} {t : Obs} {i : Nat} {v : IVal} (h : ValObs P (t.ask i) v) :
    ∃ va vt vg, ValObs P (.app .main (.num 1)) va ∧ ValObs P t vt ∧ ValObs P (.app (.app .main (.num 1)) t) vg := by
  cases h with
  | app hg _ _ =>
    have hg' := hg
    cases hg' with
    | app ha ht _ => exact ⟨_, _, _, ha, ht, hg⟩

section
variable [L : Free.LiveB] {R : RtCtx} [NoKinds R] [Free.Reu.CntR R] {P : IProg} {Cs : List Name} {ar : Name → Nat} {E : CallOracle}

omit [NoKinds R] [Free.Reu.CntR R] in
theorem retain_ideal (I : Ideal R P Cs ar E) {m : MemoryState} {T : List (IVal × Nat)} {v : IVal} {a : Nat} (h : St R Cs ar m T) (hm : (v, a) ∈ T) :
    OkOrFail (retain E (wd a) m) fun m' => St R Cs ar m' ((v, a) :: T) :=
  okOrFail_bind (h.inc I hm) fun r hr => .inr ⟨r.1, rfl, hr⟩

omit [NoKinds R] [Free.Reu.CntR R] in
theorem release_ideal (I : Ideal R P Cs ar E) {m : MemoryState} {T : List (IVal × Nat)} {v : IVal} {a : Nat} (h : St R Cs ar m ((v, a) :: T)) :
    OkOrFail (release E (wd a) m) fun m' => St R Cs ar m' T :=
  okOrFail_bind (h.dec I) fun r hr => .inr ⟨r.1, rfl, hr⟩

/-- An application to a number. -/
theorem applyNum_ideal (I : Ideal R P Cs ar E) {m : MemoryState} {T : List (IVal × Nat)} {f : Obs} {vc w : IVal} {c n : Nat} (hn : n < 2 ^ 63)
    (h : St R Cs ar m ((vc, c) :: T)) (hf : ValObs P f vc) (hv : ValObs P (.app f (.num n)) w) :
    OkOrFail (apply E (wd c) (box n) m) fun r => ∃ p, r.2 = wd p ∧ St R Cs ar r.1 ((w, p) :: T) :=
  apply_ideal I ((h.box hn).perm (List.Perm.swap _ _ _)) hf .num hv

/-- **`ask` at a node**: the driver gets the number and holds what it held before. -/
theorem askNode_ideal (I : Ideal R P Cs ar E) {m : MemoryState} {T : List (IVal × Nat)} {o : Obs} {va vt : IVal} {a t i n : Nat} (hi : i < 2 ^ 63)
    (hn : n < 2 ^ 63) (h : St R Cs ar m T) (ha : (va, a) ∈ T) (ht : (vt, t) ∈ T) (oa : ValObs P (.app .main (.num 1)) va) (ot : ValObs P o vt)
    (hv : ValObs P (o.ask i) (.num n)) : OkOrFail (askNode E (wd a) (wd t) i m) fun r => r.2 = n ∧ St R Cs ar r.1 T := by
  obtain ⟨-, -, vg, -, -, og⟩ := hv.ask_parts
  unfold askNode
  refine okOrFail_bind (retain_ideal I h ha) fun m1 h1 => ?_
  refine okOrFail_bind (retain_ideal I h1 (List.mem_cons_of_mem _ ht)) fun m2 h2 => ?_
  refine okOrFail_bind (apply_ideal I (h2.perm (List.Perm.swap _ _ _)) oa ot og) ?_
  rintro ⟨m3, _⟩ ⟨g, rfl, h3⟩
  refine okOrFail_bind (applyNum_ideal I hi h3 og hv) ?_
  rintro ⟨m4, _⟩ ⟨p, rfl, h4⟩
  obtain ⟨rfl, h5⟩ := h4.small hn
  dsimp only
  rw [unbox_wd hn]
  exact .inr ⟨_, rfl, rfl, h5⟩

/-- **The loop of the driver**: it gives the operations and the result, and takes the reference to the tree. -/
theorem driveFrom_ideal (I : Ideal R P Cs ar E) {T : List (IVal × Nat)} {vk va : IVal} {k a : Nat} (hk : (vk, k) ∈ T) (ha : (va, a) ∈ T)
    (om : ValObs P .main vk) (oa : ValObs P (.app .main (.num 1)) va) {o : Obs} {rs : List Nat} {ops : List (Nat × Nat)} {res : Option Nat}
    (H : Trace (fun a n => ValObs P a (.num n)) o rs ops res) : SmallTrace rs ops res → ∀ {m : MemoryState} {vt : IVal} {t : Nat}, ValObs P o vt →
      St R Cs ar m ((vt, t) :: T) → OkOrFail (driveFrom E (wd k) (wd a) rs (wd t) m) fun r => r.2 = (ops, res) ∧ St R Cs ar r.1 T := by
  induction H with
  | @done o rs n h0 h1 =>
    intro hs m vt t ot h
    have ha' := List.mem_cons_of_mem (vt, t) ha
    unfold driveFrom
    refine okOrFail_bind (askNode_ideal I (by omega) (by omega) h ha' List.mem_cons_self oa ot h0) ?_
    rintro ⟨m1, _⟩ ⟨rfl, h2⟩
    refine okOrFail_bind (askNode_ideal I (by omega) (hs.2.2 n rfl) h2 ha' List.mem_cons_self oa ot h1) ?_
    rintro ⟨m2, _⟩ ⟨rfl, h3⟩
    exact okOrFail_bind (release_ideal I h3) fun m3 h4 => .inr ⟨_, rfl, rfl, h4⟩
  | @wait o c x h0 h1 =>
    intro hs m vt t ot h
    have ha' := List.mem_cons_of_mem (vt, t) ha
    obtain ⟨s1, s2⟩ := hs.2.1 _ List.mem_cons_self
    unfold driveFrom
    refine okOrFail_bind (askNode_ideal I (by omega) s1 h ha' List.mem_cons_self oa ot h0) ?_
    rintro ⟨m1, _⟩ ⟨rfl, h2⟩
    refine okOrFail_bind (askNode_ideal I (by omega) s2 h2 ha' List.mem_cons_self oa ot h1) ?_
    rintro ⟨m2, _⟩ ⟨rfl, h3⟩
    exact okOrFail_bind (release_ideal I h3) fun m3 h4 => .inr ⟨_, rfl, rfl, h4⟩
  | @step o c x r rs ops res h0 h1 H ih =>
    intro hs m vt t ot h
    have ha' := List.mem_cons_of_mem (vt, t) ha
    obtain ⟨s1, s2⟩ := hs.2.1 _ List.mem_cons_self
    have s3 : r < 2 ^ 63 := hs.1 _ List.mem_cons_self
    have hs' : SmallTrace rs ops res := ⟨fun r h => hs.1 r (List.mem_cons_of_mem _ h), fun o h => hs.2.1 o (List.mem_cons_of_mem _ h), hs.2.2⟩
    obtain ⟨_, h2⟩ := H.head
    obtain ⟨-, vn, -, -, on, -⟩ := h2.ask_parts
    have on' := on
    cases on' with
    | app o3 _ _ =>
    have o3' := o3
    cases o3' with
    | app o2 _ _ =>
    have o2' := o2
    cases o2' with
    | app o1 _ _ =>
    unfold driveFrom
    refine okOrFail_bind (askNode_ideal I (by omega) s1 h ha' List.mem_cons_self oa ot h0) ?_
    rintro ⟨m1, _⟩ ⟨rfl, h2⟩
    refine okOrFail_bind (askNode_ideal I (by omega) s2 h2 ha' List.mem_cons_self oa ot h1) ?_
    rintro ⟨m2, _⟩ ⟨rfl, h3⟩
    dsimp only
    rw [ite_eq_right (by omega)]
    refine okOrFail_bind (retain_ideal I h3 (List.mem_cons_of_mem _ hk)) fun m3 h4 => ?_
    refine okOrFail_bind (applyNum_ideal I (by omega) h4 om o1) ?_
    rintro ⟨m4, _⟩ ⟨p1, rfl, h5⟩
    refine okOrFail_bind (apply_ideal I h5 o1 ot o2) ?_
    rintro ⟨m5, _⟩ ⟨p2, rfl, h6⟩
    refine okOrFail_bind (applyNum_ideal I s3 h6 o2 o3) ?_
    rintro ⟨m6, _⟩ ⟨p3, rfl, h7⟩
    refine okOrFail_bind (applyNum_ideal I (by omega) h7 o3 on) ?_
    rintro ⟨m7, _⟩ ⟨p4, rfl, h8⟩
    refine okOrFail_bind (ih hs' on h8) ?_
    rintro ⟨m8, _⟩ ⟨rfl, h9⟩
    exact .inr ⟨_, rfl, rfl, h9⟩

/-- **The driver of a kit**, on a model that is `Ideal`: at the end it holds nothing. -/
theorem drive_ideal (I : Ideal R P Cs ar E) {rs : List Nat} {ops : List (Nat × Nat)} {res : Option Nat}
    (H : Trace (fun a n => ValObs P a (.num n)) .start rs ops res) (hs : SmallTrace rs ops res) {m : MemoryState} (h : St R Cs ar m List.nil) :
    OkOrFail (drive E rs m) fun r => r.2 = (ops, res) ∧ St R Cs ar r.1 List.nil := by
  obtain ⟨_, h0⟩ := H.head
  obtain ⟨va, vt, -, oa, ot, -⟩ := h0.ask_parts
  have ot' := ot
  cases ot' with
  | app om _ _ =>
  unfold drive
  refine okOrFail_bind (main_ideal I h om) ?_
  rintro ⟨m1, _⟩ ⟨k, rfl, h1⟩
  refine okOrFail_bind (retain_ideal I h1 List.mem_cons_self) fun m2 h2 => ?_
  refine okOrFail_bind (retain_ideal I h2 List.mem_cons_self) fun m3 h3 => ?_
  refine okOrFail_bind (applyNum_ideal I (by omega) h3 om ot) ?_
  rintro ⟨m4, _⟩ ⟨t, rfl, h4⟩
  refine okOrFail_bind (applyNum_ideal I (by omega) (h4.perm (List.Perm.swap _ _ _)) om oa) ?_
  rintro ⟨m5, _⟩ ⟨a, rfl, h5⟩
  refine okOrFail_bind (driveFrom_ideal I (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self om oa H hs ot
    (h5.perm (List.Perm.swap _ _ _))) ?_
  rintro ⟨m6, _⟩ ⟨rfl, h6⟩
  refine okOrFail_bind (release_ideal I h6) fun m7 h7 => ?_
  exact okOrFail_bind (release_ideal I h7) fun m8 h8 => .inr ⟨_, rfl, rfl, h8⟩
end

/-- **From λpure to the model for the driver of a kit.** After the run no object of the program is live, also if a response is missing. -/
theorem model_drive {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt} {rs : List Nat}
    {ops : List (Nat × Nat)} {res : Option Nat} (hd : r.direct = false)
    (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true) (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q)
    (hg : Middle.Inline.Checks.gateT r ds C = true) (hs : SmallTrace rs ops res) (hw : E2E.NatW.wcheck (r.dsBig ds) = true)
    (h : Trace (PureNum (r.dsBig ds)) .start rs ops res)
    (L : NumLink) (μ : MemoryState) (hμ : Middle.Inline.FromStart (q.M L.rt) μ) (F fi fuel lv : Nat) :
    OkOrFail (drive (model r ds C q L F fi fuel lv) rs μ) (KitFreed ops res μ) := by
  obtain ⟨M, E, hK, hO, hi, hgl, I⟩ := model_ideal hd hk hq hl hg L μ hμ F fi fuel lv
  let _ : Free.LiveB := ⟨μ.objects.size⟩
  have h0 := drive_ideal I (h.mono (fun a n _ hn => pureNum_counted hw hk hn) .start) hs (St.start hi hgl (Nat.le_refl _))
  refine okOrFail_mono (drive_over hO hK.start _ h0) ?_
  rintro ⟨m₁, _⟩ ⟨⟨m₂, _⟩, ⟨rfl, h1⟩, rfl, h2⟩
  exact ⟨rfl, hK.freed h2 fun i o ho hi hf => h1.dead i o ho hi hf, hK.kept h2⟩

end Hydropus.IO
