import Hydropus.CorrectTotal
import Hydropus.IO.DataSize
import Hydropus.IO.FrontErase
import Hydropus.IO.ReturnsTyModel
import Hydropus.IO.RunsDat
import Middle.MachineFrag.FOReal
import NaturalModel.Er.Gen.MachProgData
import NaturalModel.Er.Gen.MachRecr

/-!
# From the Lean source to the module, for functions of data

* `Ty.toD`: the type of data in the kernel end. It has numbers, `Bool`, products and lists, and neither sums nor `Option`.
* `headOK`: the check that λ□ declares a type of data as in Lean. `dat_src`, `dat_val`: with it, the realizers of the kernel end are the λ□ data
  `boxA`, `boxP`.
* `classDataB`, `dataPure`: the class, and the λpure program of a source of the class. `pure_dat`: the λpure program of a term of the class has the value `g x` at each `x`.
* `dataSrc`: its program of the gate, which has to be that of the command's λpure program.
* **`data_of_runs`**: the end theorem.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat KleeneReal
open Pipeline Pipeline.Spec
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.FrontProg.Inst Middle.FrontProg.Closed
open Middle.EtaOps (etaOps)
open NaturalModel.E4.Gen (iidB iidB_eq numLB)
open NaturalModel.E4.Gen.Mach (NU simR unRec unRec_ok acceptDataM data_of_acceptDataM opsChk opsChk_snd runM_ok classP UR EnvUR EvU natIndP natK evU_numP)
open NaturalModel.Struct3.Anon (mapLenvA)

namespace Hydropus.IO

universe u

/-- The types that the kernel end has. -/
def Ty.kB : Ty → Bool
  | .nat | .bool => true
  | .prod a b => a.kB && b.kB
  | .list a => a.kB
  | .sum _ _ | .option _ => false

def Ty.toD : (a : Ty) → a.kB = true → DTy a.El
  | .nat, _ => .nat
  | .bool, _ => .bool
  | .prod a b, h => .prod (a.toD (Bool.and_eq_true_iff.1 h).1) (b.toD (Bool.and_eq_true_iff.1 h).2)
  | .list a, h => .list (a.toD h)
  | .sum _ _, h => nomatch h
  | .option _, h => nomatch h

/-! ## The declarations -/

/-- λ□ declares the type of data `T` with its name, `n` parameters, and the fields of the Lean type. -/
def headOK (P : List ConstantInfo) (L : GlobalDeclarations) (T : Name) (n : ℕ) : Bool :=
  iidB (idOf P T) (dataId T) && (dataId T).mutualBlockName != natK && npOf L T == n && arity.all fun x => x.1 != T ||
    match lookupCtor L (dataId T) x.2.1 with
    | some (m, _, cd) => m.npars + cd.nargs == n + x.2.2
    | none => false

def Ty.headsB (P : List ConstantInfo) (L : GlobalDeclarations) : Ty → Bool
  | .nat => iidB (idOf P ``Nat) natIndP
  | .bool => headOK P L ``Bool 0
  | .prod a b => headOK P L ``Prod 2 && a.headsB P L && b.headsB P L
  | .list a => headOK P L ``List 1 && a.headsB P L
  | .sum _ _ | .option _ => false

/-- What the kernel end needs of a realizer `t` of an argument, and its machine term `v`. -/
structure SrcT (T : Prop) (LU : GlobalDeclarations) (t v : LBTerm) : Prop where
  rel : UR T t v
  self : EvU LU t t
  closed : closedn 0 t = true

section
variable {P : List ConstantInfo} {T₀ : Prop} {LU L : GlobalDeclarations}

theorem headOK_ok {T : Name} {n : ℕ} (h : headOK P L T n = true) : idOf P T = dataId T ∧ (dataId T).mutualBlockName ≠ natK ∧ npOf L T = n ∧
    ∀ c k, (T, c, k) ∈ arity → ∃ m o cd, lookupCtor L (dataId T) c = some (m, o, cd) ∧ m.npars + cd.nargs = n + k := by
  simp only [headOK, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  refine ⟨iidB_eq h.1.1.1, h.1.1.2, h.1.2, fun c k hk => ?_⟩
  have := List.all_eq_true.1 h.2 _ hk
  simp only [bne_self_eq_false, Bool.false_or] at this
  split at this
  · exact ⟨_, _, _, ‹_›, by simpa using this⟩
  · cases this

theorem src_con (EU : EnvUR T₀ LU L) {T : Name} {n c k : ℕ} (h : headOK P L T n = true) (hc : (T, c, k) ∈ arity) {xs ys : List LBTerm}
    (hl : xs.length = k) (hx : List.Forall₂ (SrcT T₀ LU) xs ys) :
    SrcT T₀ LU (spineD T c (.replicate n .box ++ xs)) (spineD T c (.replicate (npOf L T) .box ++ ys)) := by
  obtain ⟨-, hne, hn, hd⟩ := headOK_ok h
  obtain ⟨m, o, cd, h1, h2⟩ := hd c k hc
  rw [hn]
  have H : List.Forall₂ (SrcT T₀ LU) (.replicate n .box ++ xs) (.replicate n .box ++ ys) :=
    List.rel_append (List.forall₂_same.2 fun x hx => List.eq_of_mem_replicate hx ▸ ⟨.box, .atom rfl, rfl⟩) hx
  have hm : ∀ x ∈ List.replicate n LBTerm.box ++ xs, ∃ y, SrcT T₀ LU x y := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨_, (List.forall₂_iff_get.1 H).2 i hi (H.length_eq ▸ hi)⟩
  refine ⟨UR.mkApps (.construct hne) (H.imp fun _ _ h => h.rel), ?_, closedn_mkApps' _ _ 0 rfl fun x hx => (hm x hx).elim fun _ h => h.closed⟩
  exact Middle.MachineFrag.ctorSpine_self (by unfold lookupCtor; rw [← EU.ind _ hne]; exact h1) _ (by simp; omega) fun x hx => (hm x hx).elim fun _ h => h.self

theorem numLB_natIndP : ∀ n, numLB natIndP n = NaturalModel.E4.Gen.Mach.numP n
  | 0 => rfl
  | n + 1 => congrArg (LBTerm.app _) (numLB_natIndP n)

/-- **The argument**: the canonical realizer and its machine term. -/
theorem dat_src (EU : EnvUR T₀ LU L) : ∀ (a : Ty) (hk : a.kB = true), a.headsB P L = true → ∀ x : a.El,
    SrcT T₀ LU ((a.toD hk).box (idOf P) x) (a.rep (boxA (npOf L)) x)
  | .nat, _, h, n => by
    show SrcT T₀ LU (numLB (idOf P ``Nat) n) (enc n)
    rw [iidB_eq h, numLB_natIndP]
    exact ⟨.num n, evU_numP EU n, NaturalModel.E4.Gen.Mach.numP_closed n⟩
  | .bool, _, h, x => by
    show SrcT T₀ LU (.construct (idOf P ``Bool) x.toNat .nil) _
    rw [(headOK_ok h).1]
    exact src_con EU h (c := x.toNat) (k := 0) (by cases x <;> simp [arity]) rfl .nil
  | .prod a b, hk, h, x => by
    simp only [Ty.headsB, Bool.and_eq_true] at h
    have := src_con EU h.1.1 (c := 0) (k := 2) (by simp [arity]) rfl (.cons (dat_src EU a (Bool.and_eq_true_iff.1 hk).1 h.1.2 x.1)
      (.cons (dat_src EU b (Bool.and_eq_true_iff.1 hk).2 h.2 x.2) .nil))
    show SrcT T₀ LU (.app (.app (.app (.app (.construct (idOf P ``Prod) 0 .nil) .box) .box) _) _) _
    rw [(headOK_ok h.1.1).1]
    exact this
  | .list a, hk, h, l => by
    simp only [Ty.headsB, Bool.and_eq_true] at h
    show SrcT T₀ LU (listBox (idOf P ``List) ((a.toD hk).box (idOf P)) l) _
    rw [(headOK_ok h.1).1]
    induction l with
    | nil => exact src_con EU h.1 (c := 0) (k := 0) (by simp [arity]) rfl .nil
    | cons x l ih => exact src_con EU h.1 (c := 1) (k := 2) (by simp [arity]) rfl (.cons (dat_src EU a hk h.2 x) (.cons ih .nil))

theorem val_con {T : Name} {n c : ℕ} (h : headOK P L T n = true) {tps xs : List LBTerm} {Xs : List (LBTerm → Prop)} {v : LBTerm} (ht : tps.length = n)
    (hX : List.Forall₂ (fun X x => ∀ w, UR T₀ x w → X w) Xs xs) (hv : UR T₀ (mkApps (.construct (idOf P T) c .nil) (tps ++ xs)) v) :
    (boxP (npOf L)).con T c Xs v := by
  obtain ⟨hi, hne, hn, -⟩ := headOK_ok h
  rw [hi] at hv
  obtain ⟨as, rfl, hl⟩ := hv.inv_ctorSpine hne
  have h1 := hl.length_eq
  rw [List.length_append] at h1
  refine ⟨as, rfl, by rw [hn, hX.length_eq]; omega, fun k X hk => ?_⟩
  obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 hk
  have h2 := hX.length_eq
  have h3 : n + k < as.length := by omega
  refine ⟨as[n + k], by rw [hn, List.getElem?_drop, List.getElem?_eq_getElem h3], (List.forall₂_iff_get.1 hX).2 k hk' (h2 ▸ hk') _ ?_⟩
  have := (List.forall₂_iff_get.1 hl).2 (n + k) (by rw [hl.length_eq]; exact h3) h3
  simpa [List.getElem_append_right, ht] using this

/-- **The result**: the machine term of a realizer. -/
theorem dat_val : ∀ (a : Ty) (hk : a.kB = true), a.headsB P L = true → ∀ (x : a.El) (v w : LBTerm), (a.toD hk).re (idOf P) x v → UR T₀ v w →
    a.rep (boxP (npOf L)) x w
  | .nat, _, h, n, v, w, hv, hw => by
    cases (show v = numLB (idOf P ``Nat) n from hv)
    rw [iidB_eq h, numLB_natIndP] at hw
    exact hw.inv_numP
  | .bool, _, h, x, v, w, hv, hw => by
    cases x <;> obtain ⟨tps, h1, rfl⟩ := hv <;> exact val_con h h1 .nil hw
  | .prod a b, hk, h, x, v, w, hv, hw => by
    simp only [Ty.headsB, Bool.and_eq_true] at h
    obtain ⟨tps, y, z, h1, rfl, h2, h3⟩ : prodRe _ _ _ x v := hv
    exact val_con h.1.1 h1 (.cons (fun w => dat_val a _ h.1.2 _ _ w h2) (.cons (fun w => dat_val b _ h.2 _ _ w h3) .nil)) hw
  | .list a, hk, h, l, v, w, hv, hw => by
    simp only [Ty.headsB, Bool.and_eq_true] at h
    change listRe _ _ _ l v at hv
    induction l generalizing v w with
    | nil => obtain ⟨tps, h1, rfl⟩ := hv; exact val_con h.1 h1 .nil hw
    | cons x l ih =>
      obtain ⟨tps, y, z, h1, rfl, h2, h3⟩ := hv
      exact val_con h.1 h1 (.cons (fun w => dat_val a hk h.2 _ _ w h2) (.cons (fun w hw => ih _ w hw h3) .nil)) hw
end

/-- **An observation of the program without the recursor of numbers is one of the program.** -/
theorem unRec_dat (q : LProg) {a : DObs} {d : Dat} (h : BoxDat (unRec q) a d) : BoxDat q a d := by
  rcases unRec_ok q with e | ⟨E, hu, h1, h2⟩
  · rwa [e] at h
  · refine (Kp.of_rel (z := True) (Q := NU q.1) E.ind (fun _ _ _ _ => .app) hu (fun np d => ?_) (fun a v h r => ?_)
      (fun n w h => (h.inv_num (LcnfProof.PassB.N.decS_enc n)).2) fun _ _ _ _ _ h => h.ctorSpine).dat a d h
    · exact Ty.rep_rel (G := boxA np) (G' := boxA np) .enc (fun T c xs ys _ h => NU.mkApps (.construct _ _)
        (List.rel_append (List.forall₂_same.2 fun x hx => List.eq_of_mem_replicate hx ▸ .box) h)) d.ty d.el
    · obtain ⟨n, h⟩ := EraseProof.Machine.Rec.LBEvalS.toN h
      exact simR E n h _ r (closed_box h1 a) (closed_box h2 a)

/-! ## The class -/

/-- The two types of a function. -/
abbrev Ty.two (a b : Ty) (ha : a.kB = true) (hb : b.kB = true) : (i : Bool) → DTy (bif i then b.El else a.El)
  | false => a.toD ha
  | true => b.toD hb

/-- **The class** for a main term of the type `a → b`, as a check of the erased program `q` of `acceptDataM`, which has the declarations of `a` and `b`: it
declares the types as in Lean, it is well formed, and in a program with copies of word operations no type of data is represented by its field. The walk runs on `unRec q`, in which
an application of the recursor of numbers has the form of the other recursors. -/
def classDataB (P : List ConstantInfo) (a b : Ty) (q : LProg) : Bool :=
  a.headsB P (unRec q).1 && b.headsB P (unRec q).1 && denvB q.1 && wfLBNB q && Middle.EtaOps.opsDeclPB q &&
    (!Middle.Word.hasCopies (etaOps q) || arity.all fun x => (Middle.Word.setOf (Middle.Word.tyList (etaOps q)) (dataId x.1)).isNone)

/-- The part of `kernelPure` after the front, on an erased program `q`. -/
def tailPure (bo : Middle.Red.BoxOpts) (s : FrontSrc) (q : LProg) : Option (Array (Decl .impure)) :=
  match (Middle.ComposeK.tailK4 rounds bo).compile ((Middle.Word.stageFor s).f (etaOps q)) with
  | .ok ds => some ds
  | .error _ => none

/-- **The λpure program of a source of the class**, compiled from the erased program with the declarations of `a` and `b`. `none`: the class refuses the
source. -/
def dataPure (k : Nat) (ns : List Name) (v : EnvView) (bo : Middle.Red.BoxOpts) (s : FrontSrc) (a b : Ty) (ha : a.kB = true) (hb : b.kB = true) :
    Option (Array (Decl .impure)) :=
  match acceptDataM unRec (opsChk (opsKB k)) k (classP v ns) s.view s.cfg s.e (Ty.two a b ha hb) with
  | .ok q => if classDataB (classP v ns) a b q then tailPure bo s q else none
  | .error _ => none

/-- **The λpure program of a source that computes `g` has the value `g x` at each `x`.** -/
theorem pure_dat {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {s : FrontSrc}
    {bo : Middle.Red.BoxOpts} {ds : Array (Decl .impure)} {k : Nat} {ns : List Name} {v : EnvView}
    {a b : Ty} (ha : a.kB = true) (hb : b.kB = true) (hcl : dataPure k ns v bo s a b ha hb = some ds)
    {g : a.El → b.El} (hr : RunsAtD (classP v ns) s.e (a.toD ha) (b.toD hb) g) :
    E2E.NatW.wcheck ds = true ∧ ∀ x, PureDat ds (.app .main (.dat ⟨a, x⟩)) ⟨b, g x⟩ := by
  unfold dataPure at hcl
  split at hcl
  case h_2 => cases hcl
  rename_i q hq
  split at hcl
  case isFalse => cases hcl
  rename_i hc
  unfold tailPure at hcl
  split at hcl
  case h_2 => cases hcl
  rename_i hds
  cases hcl
  simp only [classDataB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c5⟩, c6⟩, c4⟩ := hc
  have h5 := wfLBN_of_B c5
  have h6 := Middle.EtaOps.opsDeclP_of_B c6
  obtain ⟨T, LU, ζ, E, B, hh, t, EU, henv, hE, hat, ht, hty, H⟩ := data_of_acceptDataM hm hi
    (fun g hg => opsChk_snd (fun h => opsK_of_B g h) hg) (fun k henv hE hat i => match i with
      | false => hr.decides.1.dec henv hE (subEnv_self henv) (hat false)
      | true => hr.decides.2.dec henv hE (subEnv_self henv) (hat true)) hq
  refine ⟨((Middle.ComposeK.tailK4 _ _).wf ((Middle.Word.stageFor s).sound.1 _ _ (Middle.EtaOps.etaOps_wfLB_decl h5 h6) rfl) hds).wcheck,
    fun x => (tail_dat h5 h6 hds).2 (denv_of_B c3) (fun hs y hy => by
      simpa using List.all_eq_true.1 (c4.resolve_left (by rw [hs]; exact Bool.noConfusion)) y hy) _ _ ?_⟩
  have S := dat_src EU.mapA a ha c1 x
  obtain ⟨v, w, e1, e2, e3⟩ := H g (RunsAtD.denotes (ts := Ty.two a b ha hb) hr hh henv hE hat ht hty) x _ _ (DTy.re_box _ _ x) S.self S.closed S.rel
  exact unRec_dat q ⟨w, e2, dat_val b hb c2 _ v w e1 e3⟩

/-- **The program of the gate for a source of the class**: `dataPure` after the passes, which has to pass the gate, without the functions that `main` does not
reach. The command compiles the program without the added declarations. Pass B writes a function for each declared constructor, so the two λpure programs
can differ, but only in functions that are not used: `data_of_runs` has as a premise that their programs of the gate are equal. -/
def dataSrc (k : Nat) (ns : List Name) (v : EnvView) (r : Middle.Inline.Hyd.Route) (s : FrontSrc) (a b : Ty) (ha : a.kB = true) (hb : b.kB = true) :
    Option (List (Decl .impure)) :=
  match dataPure k ns v r.box s a b ha hb with
  | some ds => if Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) then some (srcOf (r.dsBig ds)) else none
  | none => none

/-- **The emitted module of a source that computes `g` computes `g`**, for data built from numbers, `Bool`, products and lists. If the main term computes
`g` in the source semantics (`RunsAtD`, which `#real_fun` proves), then the module returns a word that represents `g x`, at each `x` in memory, with the
room that `Output.ComputesTy` says. All other premises but the tower of cardinals are computations, made once. `hcl`: the class accepts the source, and the
program of the gate is the same if the erased program also declares the types `a` and `b`, which a program that only passes data on does not do. The checks of
the source (`checksB`) are no premise: `dataPure` computes on the erased program what they would prove. What `code_of_runs_word` says about the linked
side, the prepared main term and the computed premises holds here too. -/
theorem data_of_runs {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config}
    {s : FrontSrc} {ds : Array (Decl .impure)} {o : Output} {k : Nat}
    {ns : List Name} {v : EnvView} {a b : Ty} (ha : a.kB = true) (hb : b.kB = true)
    (hcl : dataSrc k ns v c.route s a b ha hb = (kernelPure c.route.box s).toOption.map fun ds => srcOf (c.route.dsBig ds))
    (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) (hw : o.whole = true) (hio : ioShapeB a b (c.route.dsBig ds) = true)
    (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) {g : a.El → b.El} (hr : RunsAtD (classP v ns) s.e (a.toD ha) (b.toD hb) g) :
    o.ComputesTy c dataId a b (fun _ => True) g := by
  rw [hp] at hcl
  unfold dataSrc at hcl
  split at hcl
  case h_2 => cases hcl
  rename_i ds' h1
  split at hcl
  case isFalse => cases hcl
  rename_i hk
  obtain ⟨hwc, H⟩ := pure_dat hm hi ha hb h1 hr
  refine computes_of_cost ho hw hc fun x _ => ?_
  obtain ⟨v, hv, hy⟩ := valAt_src (dsBig_wcheck hwc) hk (passes_dat _ _ _ _ (H x))
  rw [Option.some.inj hcl] at hv
  exact data_shape (emit_big ho hw).2.1 hio hv hy

end Hydropus.IO
