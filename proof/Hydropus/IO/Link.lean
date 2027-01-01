import Hydropus.IO.Run

/-!
# From the model to VeIR, for a driver

pure-veir's model of the module is below VeIR's interpreter: a typed call that returns in the model returns the same in VeIR (`knotP_below`).

* `Linked E E'`: this property for the calls of a driver: `main`, `pg_apply_1`, `pg_inc` and `pg_dec` at pointers.
* `model_linked`: the model and VeIR's interpreter are `Linked`, from the computed premises of today.
* `runObs_link`, `drive_link`: then a run of the driver that returns in the model returns the same in VeIR.
* **`runs_of_model`**: so `Runs` follows from a statement about the model alone.
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Ren PureVeir.Proof.Loop
open Middle.Inline.Hyd (Route)
open Middle.RouteRR.RcM (VBuilt FewFuncs)
open Middle.Inline.Big (NumLink tableB)

namespace Hydropus.IO

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart

/-! ## A run of the driver -/

/-- The value is a pointer or a tagged word. -/
def IsPtr (v : RuntimeValue) : Prop := v.Conforms (E2E.Tm .ptr)

theorem isPtr_box (n : Nat) : IsPtr (box n) := trivial

/-- A call of the driver that returns under `E` returns the same under `E'`, from a memory without memory of a stack frame (`NLA`). A call keeps this property
of the memory, and the memory at the start has it (`nla_ofModule`), so it is no premise on a run. -/
structure Linked (E E' : CallOracle) : Prop where
  nla : OracleNLA E
  main : ∀ m r, NLA m → E E2E.rootSym #[] m = .ok r → E' E2E.rootSym #[] m = .ok r ∧ RsConform E2E.Tm .ptr r.2
  inc : ∀ v m r, NLA m → IsPtr v → E (sym "pg_inc") #[v] m = .ok r → E' (sym "pg_inc") #[v] m = .ok r
  dec : ∀ v m r, NLA m → IsPtr v → E (sym "pg_dec") #[v] m = .ok r → E' (sym "pg_dec") #[v] m = .ok r
  app : ∀ c x m r, NLA m → IsPtr c → IsPtr x → E (sym "pg_apply_1") #[c, x] m = .ok r →
    E' (sym "pg_apply_1") #[c, x] m = .ok r ∧ RsConform E2E.Tm .ptr r.2

theorem bind_ok {α β : Type} {x : Interp α} {f : α → Interp β} {b : β} : (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind]

variable {E E' : CallOracle}

theorem call1_link (L : Linked E E') {f : ByteArray} {args : Array RuntimeValue} {m : MemoryState} {r : MemoryState × RuntimeValue} (hm : NLA m)
    (h : ∀ r, E f args m = .ok r → E' f args m = .ok r ∧ RsConform E2E.Tm .ptr r.2) (H : call1 E f args m = .ok r) :
    call1 E' f args m = .ok r ∧ IsPtr r.2 ∧ NLA r.1 := by
  unfold call1 at H ⊢
  obtain ⟨⟨m', rs⟩, h1, h2⟩ := bind_ok.1 H
  obtain ⟨h3, h4⟩ := h _ h1
  have h5 := (L.nla _ _ _ _ h1 hm).1
  refine ⟨bind_ok.2 ⟨_, h3, h2⟩, ?_⟩
  dsimp only at h2
  split at h2
  · rename_i v e
    cases h2
    exact ⟨h4 v (by rw [e]; exact List.mem_cons_self), h5⟩
  · cases h2

theorem apply_link (L : Linked E E') {c x : RuntimeValue} {m : MemoryState} {r : MemoryState × RuntimeValue} (hm : NLA m) (hc : IsPtr c) (hx : IsPtr x)
    (H : apply E c x m = .ok r) : apply E' c x m = .ok r ∧ IsPtr r.2 ∧ NLA r.1 :=
  call1_link L hm (fun r h => L.app c x m r hm hc hx h) H

theorem retain_link (L : Linked E E') {v : RuntimeValue} {m m' : MemoryState} (hm : NLA m) (hv : IsPtr v) (H : retain E v m = .ok m') :
    retain E' v m = .ok m' ∧ NLA m' := by
  unfold retain at H ⊢
  obtain ⟨r, h1, h2⟩ := bind_ok.1 H
  refine ⟨bind_ok.2 ⟨r, L.inc v m r hm hv h1, h2⟩, ?_⟩
  cases h2
  exact (L.nla _ _ _ _ h1 hm).1

theorem release_link (L : Linked E E') {v : RuntimeValue} {m m' : MemoryState} (hm : NLA m) (hv : IsPtr v) (H : release E v m = .ok m') :
    release E' v m = .ok m' ∧ NLA m' := by
  unfold release at H ⊢
  obtain ⟨r, h1, h2⟩ := bind_ok.1 H
  refine ⟨bind_ok.2 ⟨r, L.dec v m r hm hv h1, h2⟩, ?_⟩
  cases h2
  exact (L.nla _ _ _ _ h1 hm).1

/-- **The driver of one observation.** -/
theorem runObs_link (L : Linked E E') : ∀ (a : Obs) (m : MemoryState) (r : MemoryState × RuntimeValue), NLA m → runObs E a m = .ok r →
    runObs E' a m = .ok r ∧ IsPtr r.2 ∧ NLA r.1
  | .main, m, r, hm, H => call1_link L hm (fun r h => L.main m r hm h) H
  | .num n, m, r, hm, H => by
    unfold runObs at H ⊢
    split at H
    · rename_i hn
      cases H
      exact ⟨ite_eq_left hn, isPtr_box n, hm⟩
    · cases H
  | .app f x, m, r, hm, H => by
    unfold runObs at H ⊢
    obtain ⟨⟨m1, c⟩, h1, H⟩ := bind_ok.1 H
    obtain ⟨⟨m2, v⟩, h2, H⟩ := bind_ok.1 H
    obtain ⟨e1, p1, n1⟩ := runObs_link L f m _ hm h1
    obtain ⟨e2, p2, n2⟩ := runObs_link L x m1 _ n1 h2
    obtain ⟨e3, p3⟩ := apply_link L n2 p1 p2 H
    exact ⟨bind_ok.2 ⟨_, e1, bind_ok.2 ⟨_, e2, e3⟩⟩, p3⟩

theorem askNode_link (L : Linked E E') {ask t : RuntimeValue} {i : Nat} {m : MemoryState} {r : MemoryState × Nat} (hm : NLA m) (ha : IsPtr ask)
    (ht : IsPtr t) (H : askNode E ask t i m = .ok r) : askNode E' ask t i m = .ok r ∧ NLA r.1 := by
  unfold askNode at H ⊢
  obtain ⟨m1, h1, H⟩ := bind_ok.1 H
  obtain ⟨m2, h2, H⟩ := bind_ok.1 H
  obtain ⟨⟨m3, g⟩, h3, H⟩ := bind_ok.1 H
  obtain ⟨⟨m4, v⟩, h4, H⟩ := bind_ok.1 H
  obtain ⟨e1, n1⟩ := retain_link L hm ha h1
  obtain ⟨e2, n2⟩ := retain_link L n1 ht h2
  obtain ⟨e3, p3, n3⟩ := apply_link L n2 ha ht h3
  obtain ⟨e4, -, n4⟩ := apply_link L n3 p3 (isPtr_box i) h4
  refine ⟨bind_ok.2 ⟨_, e1, bind_ok.2 ⟨_, e2, bind_ok.2 ⟨_, e3, bind_ok.2 ⟨_, e4, H⟩⟩⟩⟩, ?_⟩
  dsimp only at H
  split at H
  · cases H; exact n4
  · cases H

theorem driveFrom_link (L : Linked E E') {c ask : RuntimeValue} (hc : IsPtr c) (ha : IsPtr ask) :
    ∀ (rs : List Nat) (t : RuntimeValue) (m : MemoryState) (r : MemoryState × List (Nat × Nat) × Option Nat), NLA m → IsPtr t →
      driveFrom E c ask rs t m = .ok r → driveFrom E' c ask rs t m = .ok r ∧ NLA r.1 := by
  intro rs
  induction rs with
  | nil =>
    intro t m r hm ht H
    unfold driveFrom at H ⊢
    obtain ⟨⟨m1, k⟩, h1, H⟩ := bind_ok.1 H
    obtain ⟨⟨m2, a⟩, h2, H⟩ := bind_ok.1 H
    obtain ⟨e1, n1⟩ := askNode_link L hm ha ht h1
    obtain ⟨e2, n2⟩ := askNode_link L n1 ha ht h2
    cases k with
    | zero =>
      obtain ⟨m3, h3, H⟩ := bind_ok.1 H
      obtain ⟨e3, n3⟩ := release_link L n2 ht h3
      refine ⟨bind_ok.2 ⟨_, e1, bind_ok.2 ⟨_, e2, bind_ok.2 ⟨_, e3, H⟩⟩⟩, ?_⟩
      cases H; exact n3
    | succ k =>
      obtain ⟨m3, h3, H⟩ := bind_ok.1 H
      obtain ⟨e3, n3⟩ := release_link L n2 ht h3
      refine ⟨bind_ok.2 ⟨_, e1, bind_ok.2 ⟨_, e2, bind_ok.2 ⟨_, e3, H⟩⟩⟩, ?_⟩
      cases H; exact n3
  | cons x rs ih =>
    intro t m r hm ht H
    unfold driveFrom at H ⊢
    obtain ⟨⟨m1, k⟩, h1, H⟩ := bind_ok.1 H
    obtain ⟨⟨m2, a⟩, h2, H⟩ := bind_ok.1 H
    obtain ⟨e1, n1⟩ := askNode_link L hm ha ht h1
    obtain ⟨e2, n2⟩ := askNode_link L n1 ha ht h2
    refine And.imp_left (fun h => bind_ok.2 ⟨_, e1, bind_ok.2 ⟨_, e2, h⟩⟩) ?_
    cases k with
    | zero =>
      obtain ⟨m3, h3, H⟩ := bind_ok.1 H
      obtain ⟨e3, n3⟩ := release_link L n2 ht h3
      refine ⟨bind_ok.2 ⟨_, e3, H⟩, ?_⟩
      cases H; exact n3
    | succ k =>
      dsimp only at H ⊢
      split at H
      · cases H
      · rename_i hx
        rw [ite_eq_right hx]
        obtain ⟨m3, h3, H⟩ := bind_ok.1 H
        obtain ⟨⟨m4, n⟩, h4, H⟩ := bind_ok.1 H
        obtain ⟨⟨m5, g⟩, h5, H⟩ := bind_ok.1 H
        obtain ⟨⟨m6, g'⟩, h6, H⟩ := bind_ok.1 H
        obtain ⟨⟨m7, t'⟩, h7, H⟩ := bind_ok.1 H
        obtain ⟨⟨m8, o⟩, h8, H⟩ := bind_ok.1 H
        obtain ⟨e3, n3⟩ := retain_link L n2 hc h3
        obtain ⟨e4, p4, n4⟩ := apply_link L n3 hc (isPtr_box 2) h4
        obtain ⟨e5, p5, n5⟩ := apply_link L n4 p4 ht h5
        obtain ⟨e6, p6, n6⟩ := apply_link L n5 p5 (isPtr_box x) h6
        obtain ⟨e7, p7, n7⟩ := apply_link L n6 p6 (isPtr_box 0) h7
        obtain ⟨e8, n8⟩ := ih _ _ _ n7 p7 h8
        refine ⟨bind_ok.2 ⟨_, e3, bind_ok.2 ⟨_, e4, bind_ok.2 ⟨_, e5, bind_ok.2 ⟨_, e6, bind_ok.2 ⟨_, e7, bind_ok.2 ⟨_, e8, H⟩⟩⟩⟩⟩⟩, ?_⟩
        cases H; exact n8

/-- **The driver of a kit.** -/
theorem drive_link (L : Linked E E') {rs : List Nat} {m : MemoryState} {r : MemoryState × List (Nat × Nat) × Option Nat}
    (hm : NLA m) (H : drive E rs m = .ok r) : drive E' rs m = .ok r := by
  unfold drive at H ⊢
  obtain ⟨⟨m1, k⟩, h1, H⟩ := bind_ok.1 H
  obtain ⟨m2, h2, H⟩ := bind_ok.1 H
  obtain ⟨m3, h3, H⟩ := bind_ok.1 H
  obtain ⟨⟨m4, t⟩, h4, H⟩ := bind_ok.1 H
  obtain ⟨⟨m5, ask⟩, h5, H⟩ := bind_ok.1 H
  obtain ⟨⟨m7, o⟩, h7, H⟩ := bind_ok.1 H
  obtain ⟨m8, h8, H⟩ := bind_ok.1 H
  obtain ⟨m9, h9, H⟩ := bind_ok.1 H
  obtain ⟨e1, p1, n1⟩ := call1_link L hm (fun r h => L.main _ r hm h) h1
  obtain ⟨e2, n2⟩ := retain_link L n1 p1 h2
  obtain ⟨e3, n3⟩ := retain_link L n2 p1 h3
  obtain ⟨e4, p4, n4⟩ := apply_link L n3 p1 (isPtr_box 0) h4
  obtain ⟨e5, p5, n5⟩ := apply_link L n4 p1 (isPtr_box 1) h5
  obtain ⟨e7, n7⟩ := driveFrom_link L p1 p5 _ _ _ _ n5 p4 h7
  obtain ⟨e8, n8⟩ := release_link L n7 p5 h8
  exact bind_ok.2 ⟨_, e1, bind_ok.2 ⟨_, e2, bind_ok.2 ⟨_, e3, bind_ok.2 ⟨_, e4, bind_ok.2 ⟨_, e5,
    bind_ok.2 ⟨_, e7, bind_ok.2 ⟨_, e8, bind_ok.2 ⟨_, (release_link L n8 p1 h9).1, H⟩⟩⟩⟩⟩⟩⟩⟩

/-! ## The types of `main` and `pg_apply_1` in the module -/

/-- What the passes on the module do to one function. -/
abbrev passFn (on lp : Bool) (f : MFunc) : MFunc := RcTag.tagFn on (Arena.alcFn false (inlineDec (loopFnIf lp f)))

theorem loopFnIf_ty (lp : Bool) (f : MFunc) : (loopFnIf lp f).name = f.name ∧ (loopFnIf lp f).params = f.params ∧ (loopFnIf lp f).ret = f.ret := by
  unfold loopFnIf
  split
  · unfold loopFn
    split
    · exact ⟨rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem inlineDec_ty (f : MFunc) : (inlineDec f).name = f.name ∧ (inlineDec f).params = f.params ∧ (inlineDec f).ret = f.ret := by
  unfold inlineDec
  split <;> exact ⟨rfl, rfl, rfl⟩

/-- A function that `natTag` does not replace keeps its type. -/
theorem passFn_ty {on lp : Bool} {f : MFunc} (h : (natTagFns.find? fun g => g.name == f.name) = none) :
    (passFn on lp f).params = f.params ∧ (passFn on lp f).ret = f.ret := by
  obtain ⟨a1, a2, a3⟩ := loopFnIf_ty lp f
  obtain ⟨b1, b2, b3⟩ := inlineDec_ty (loopFnIf lp f)
  have e : passFn on lp f = inlineDec (loopFnIf lp f) := by
    unfold passFn RcTag.tagFn Arena.alcFn
    split
    · unfold natTagFn
      simp only [Bool.false_eq_true, ite_false]
      rw [b1, a1, h]
      rfl
    · rfl
  rw [e]
  exact ⟨b2.trans a2, b3.trans a3⟩

theorem tag_main : (natTagFns.find? fun g => g.name == mangle (nameStr LcnfProof.PassB.mainName)) = none :=
  Option.isNone_iff_eq_none.1 (by decide +kernel)

theorem tag_apply : (natTagFns.find? fun g => g.name == applyRCLit.name) = none :=
  Option.isNone_iff_eq_none.1 (by decide +kernel)

/-- The function of a name in a table without double names, after the passes. -/
theorem find_key {on lp : Bool} {fuel : Nat} {s : ByteArray} {f : MFunc} : ∀ {t : List (ByteArray × MFunc)}, (t.map (·.1)).Nodup → (s, f) ∈ t →
    (fueled fuel (tableLT false on lp t)).find? (fun q => q.1 == s) = some (s, fuel, passFn on lp f)
  | [], _, h => by cases h
  | q :: t, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    have e : fueled fuel (tableLT false on lp (q :: t)) = (q.1, fuel, passFn on lp q.2) :: fueled fuel (tableLT false on lp t) := rfl
    rw [e, List.find?_cons]
    rcases List.mem_cons.1 h with h | h
    · subst h
      simp
    · have hne : (q.1 == s) = false := by
        rw [beq_eq_false_iff_ne]
        rintro rfl
        exact hn.1 (List.mem_map.2 ⟨_, h, rfl⟩)
      simp only [hne]
      exact find_key hn.2 h

theorem sgRC_key {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray} {q : ByteArray × Nat × MFunc} (h0 : sgRt s = none)
    (h : fns.find? (fun q => q.1 == s) = some q) : sgRC fns s = some (q.2.2.params, q.2.2.ret) := by
  unfold sgRC
  rw [h0, h]

theorem compileDecl_ret {P : PureVeir.Impure.IProg} {d : Decl .impure} {fn : MFunc} {ms : ModState} (h : PureVeir.Compiler.compileDecl P {} d = .ok (fn, ms)) :
    ∃ r, rtyOf d.type = .ok r ∧ fn.ret = r.mty ∧ fn.name = mangle (nameStr d.name) := by
  unfold PureVeir.Compiler.compileDecl at h
  split at h
  · simp only [bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i r hr
        split at h
        · cases h
        · cases h; exact ⟨_, hr, rfl, rfl⟩
  · cases h

/-! ## The model and VeIR's interpreter -/

/-- **A call of the driver that returns in the model returns the same in VeIR.** -/
theorem model_linked {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt} (hd : r.direct = false)
    (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true) (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q)
    (hg : Middle.Inline.Checks.gateT r ds C = true) (L : NumLink) (F fi fuel lv : Nat) :
    Linked (model r ds C q L F fi fuel lv) (interpretSym (q.M L.rt)) := by
  obtain ⟨g2, g5⟩ := Middle.Inline.Checks.shapes_of_gate hk hq hg (M := q.M L.rt) rfl
  have P := Middle.Inline.Big.facts hq hl (Middle.Inline.Checks.gateT_linked hq hg) 0 L
  simp only [Middle.Inline.Checks.gateT, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨-, g3⟩, g4⟩, -⟩, -⟩ := hg
  have hT : TOK E2E.Tm := ⟨E2E.tm_ptr, E2E.tm_int⟩
  have h0 := (Middle.RouteRR.RcR.rcCheckR0_parts hk).1
  simp only [rcCheckR, Bool.and_eq_true] at h0
  have hgate := h0.1.2
  have G := cntGate_sound hgate
  have FR := Live.Reu.rcFragR_sound G.frag
  have hty : typedRC (fueled (fuel + 4) (tableLT false r.natTag r.loops (tableB r ds C))) = true := by
    rw [typedRC_fueled]
    simp only [rcOutL, Bool.and_eq_true] at g4
    exact g4.1.1.2
  have hrt := Middle.Inline.Checks.linked_numRtA' (lp := r.loops) hT P.numHandlers g2 P.kernels F
  have hB := RcNumR.knotP_below (fi := fi) hT P.handlers hrt.below hrt.nla hty (g5 (fuel + 4)) lv
  have ht : tableB r ds C = tableGR LcnfProof.PassB.mainName (Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)) := by
    simp [tableB, Middle.Inline.Big.tableOn, tableSD, hd]
  have hnd : ((tableB r ds C).map (·.1)).Nodup := by
    rw [ht]
    unfold tableGR
    rw [Live.Reu.tableR_fst]
    exact FR.nodup.map fun a b h => sym_inj h
  have hroot := rootR hgate
  have hrt0 : sgRt E2E.rootSym = none := by
    show sgRt (sym (mangle (nameStr LcnfProof.PassB.mainName))) = none
    unfold sgRt
    rw [ite_eq_right hroot.2.1, ite_eq_right hroot.2.2.1, ite_eq_right hroot.2.2.2.1, ite_eq_right hroot.2.2.2.2]
  have hap0 : sgRt (sym "pg_apply_1") = none := by
    unfold sgRt
    rw [ite_eq_right (fun h => absurd (sym_inj h) (by decide)), ite_eq_right (fun h => absurd (sym_inj h) (by decide)),
      ite_eq_right (fun h => absurd (sym_inj h) (by decide)), ite_eq_right (fun h => absurd (sym_inj h) (by decide))]
  have hmain : ∃ ps, sgRC (fueled (fuel + 4) (tableLT false r.natTag r.loops (tableB r ds C))) E2E.rootSym = some (ps, MTy.ptr) := by
    obtain ⟨d0, hd0, hn0⟩ := List.mem_map.1 G.root_decl
    obtain ⟨d', hd', -, hn', b, tys, D⟩ := FR.decl d0 hd0
    have hs : (Live.Reu.compCR (Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)).dr (Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)).ss d').isSome = true :=
      List.all_eq_true.1 (emit_linkR (K := r.kind) rfl hgate P.emitted).1 d' hd'
    obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.1 hs
    have hc := hfn
    unfold Live.Reu.compCR at hc
    split at hc
    · rename_i ms hfn'
      cases hc
      obtain ⟨ty, h1, h2, h3⟩ := compileDecl_ret hfn'
      rw [D.res] at h1
      cases h1
      have hnm : d'.name = LcnfProof.PassB.mainName := hn'.trans hn0
      rw [hnm] at h3
      have hmem : (E2E.rootSym, fn) ∈ tableB r ds C := by
        rw [ht]
        unfold tableGR Live.Reu.tableR
        refine List.mem_append_left _ (List.mem_map.2 ⟨d', hd', ?_⟩)
        rw [hfn, hnm]
        rfl
      have hf := passFn_ty (on := r.natTag) (lp := r.loops) (f := fn) (by rw [h3]; exact tag_main)
      exact ⟨_, (sgRC_key hrt0 (find_key hnd hmem)).trans (by rw [hf.2, h2]; rfl)⟩
    · cases hc
  have happ : sgRC (fueled (fuel + 4) (tableLT false r.natTag r.loops (tableB r ds C))) (sym "pg_apply_1") = some ([MTy.ptr, MTy.ptr], MTy.ptr) := by
    have hmem : (sym "pg_apply_1", applyRCLit) ∈ tableB r ds C := by
      rw [ht]
      unfold tableGR Live.Reu.tableR
      exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
    have hf := passFn_ty (on := r.natTag) (lp := r.loops) tag_apply
    refine (sgRC_key hap0 (find_key hnd hmem)).trans ?_
    rw [hf.1, hf.2]
    rfl
  have hN : ∀ {E : CallOracle} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState} {x : MemoryState × Array RuntimeValue},
      NLA m → E s a m = .ok x → nlaO E s a m = .ok x := fun hm h => (ite_eq_left hm).trans h
  refine ⟨RcNumR.knotP_nla hrt.nla _ _, fun m x hm h => ?_, fun v m x hm hv h => ?_, fun v m x hm hv h => ?_, fun c x m y hm hc hx h => ?_⟩
  · obtain ⟨t, ht'⟩ := Arena.knotR_nullary hrt.below hty hrt0 h
    obtain ⟨ps, hps⟩ := hmain
    rw [hps] at ht'
    cases ht'
    exact hB.dir _ _ _ _ _ _ hps (by simp [ConfL]) (hN hm h)
  · exact (hB.ind rfl _ _ _ _ hv (hN hm h)).1
  · exact (hB.ind rfl _ _ _ _ hv (hN hm h)).1
  · exact hB.dir _ _ _ _ _ _ happ (by simp only [ConfL]; exact ⟨hc, hx, trivial⟩) (hN hm h)

/-- **`Runs` from the model**: it is enough that the driver, on the model at every bound, gives a result with `Q` or fails. -/
theorem runs_of_model {β : Type} {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt}
    {d : CallOracle → MemoryState → Interp β} {Q : MemoryState → β → Prop}
    (hd : r.direct = false) (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true) (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q)
    (hg : Middle.Inline.Checks.gateT r ds C = true)
    (link : ∀ E E', Linked E E' → ∀ m x, NLA m → d E m = .ok x → d E' m = .ok x)
    (H : ∀ (L : NumLink) (μ : MemoryState), Middle.Inline.FromStart (q.M L.rt) μ → ∀ F fi fuel lv, OkOrFail (d (model r ds C q L F fi fuel lv) μ) (Q μ)) :
    Runs r ds C q d Q := by
  intro L μ hμ
  by_cases h : ∃ F fi fuel lv x, d (model r ds C q L F fi fuel lv) μ = .ok x
  · obtain ⟨F, fi, fuel, lv, x, hx⟩ := h
    refine .inl ⟨x, link _ _ (model_linked hd hk hq hl hg L F fi fuel lv) _ _ (Middle.Inline.Big.start_facts hq hl L hμ).2.2 hx, ?_⟩
    rcases H L μ hμ F fi fuel lv with ⟨op, e⟩ | ⟨y, e, hy⟩
    · rw [hx] at e; cases e
    · rw [hx] at e; cases e; exact hy
  · refine .inr fun F fi fuel lv => ?_
    rcases H L μ hμ F fi fuel lv with e | ⟨y, e, -⟩
    · exact e
    · exact absurd ⟨F, fi, fuel, lv, y, e⟩ h

end Hydropus.IO
