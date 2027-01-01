import Asm.WeakForm
import E2E.Bridge
import PureVeir.WeakForm.Realizes

/-!
# From realizability in the assembly model to the emitted code

A λ□ term `tb` that computes a realizer of a function `F` in the assembly model (`Comp ρ (api ρ A B) F tb`) is compiled by pass B, the
counting pass and the emitter with counts. The theorems say what the emitted program does, and what a client gets that applies the
closure which the program returns.

* `bridge`: the two copies of the λpure semantics, as a pass in the weak form.
* `chain`: the passes from λ□ to the source of the counted route: the change of semantics and pass B (`AsmF.runAB`), `bridge`, and the
  builtins (`ofDeclsRun`). Its parts are fixed; no theorem here quantifies over them.
* `FoData`, `FoData.Exact`: a code of the assembly model whose elements are first-order data.
* `realizable_code_data`: the end theorem for a function on first-order data. `erased_code_data`: the same for the output of the eraser.
* `realizable_program`, `realizable_apply`: the end theorems for results and arguments that are functions.

All statements are about runs that succeed, on the model `knotRC` of the emitted code.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure LcnfProof.LBEnv LcnfProof.PassB
open NaturalModel.Asm NaturalModel.SetModel
open NaturalModel.SetModel.Real (RParams Ev Final)
open Metalean (Defeq)
open Veir (MemoryState RuntimeValue TypeAttr)
open PureVeir.Compiler (MTy sym mangle nameStr)
open PureVeir.WeakForm (CntLinked CVal CW El Maps pureStr)
open PureVeir.Proof (costF PapBudget Extends)
open PureVeir.Proof.RcMain (fueled progC arC tableC)
open PureVeir.Proof.RcMain.Free (NumM LiveB NumRt knotRC)

namespace RealCode

universe u

/-! ## The passes -/

/-- An application structure with a program, in the copy of the definitions of the package pure-veir. -/
abbrev strPV (P : RunStr.{0}) : PureVeir.WeakForm.RunStr.{0} := ⟨⟨P.str.V, P.str.app⟩, P.Res⟩

/-- A pass, in that copy. -/
def runPV {P Q : RunStr.{0}} (m : RunMor P Q) : PureVeir.WeakForm.RunMor (strPV P) (strPV Q) where
  γ := m.γ
  compat := m.compat
  run := m.run

/-- **The two copies of the λpure semantics**, as a pass: the relation is the graph of the translation `toPV` of values. -/
def bridge (ds : Array (Decl .impure)) : PureVeir.WeakForm.RunMor (strPV (AsmF.pureRun (progOfDecls ds)))
    (PureVeir.WeakForm.pureRun (PureVeir.Proof.IProg.ofDecls ds.toList) mainName) where
  γ v w := w = E2E.toPV v
  compat := by
    rintro f _ a _ r rfl rfl ⟨n, h⟩
    have e := (E2E.eval_toPV (E2E.progCorr_ofDecls ds) n).2.2.2 f (List.cons a List.nil)
    rw [h] at e
    exact ⟨_, ⟨n, e.ok_eq⟩, rfl⟩
  run := by
    rintro f ⟨n, h⟩
    exact ⟨_, ⟨n, E2E.evalDecl_toPV_ok (E2E.progCorr_ofDecls ds) h⟩, rfl⟩

section
variable {lenv : GlobalDeclarations} {tb : LBTerm} {out : PassBOut}

/-- **The passes from λ□ to the source of the counted route.** -/
def chain (hcl : BodiesClosedL lenv) (hwl : G0.LenvWfix lenv) (hc : closedn 0 tb = true) (hw : G0.wfix tb = true)
    (hout : passBOut lenv tb = .ok out) (hin : inputCheck lenv tb = true) :
    PureVeir.WeakForm.RunMor (strPV (AsmF.lboxRun lenv tb)) (PureVeir.WeakForm.pureRun (progC out.decls.toList) mainName) :=
  ((runPV (AsmF.runAB hcl hwl hc hw hout hin)).comp (bridge out.decls)).comp (PureVeir.WeakForm.ofDeclsRun _ _)

/-- The relation of the passes: that of `AsmF.morAB`, then the translation of values. -/
theorem chain_γ {hcl : BodiesClosedL lenv} {hwl : G0.LenvWfix lenv} {hc : closedn 0 tb = true} {hw : G0.wfix tb = true}
    {hout : passBOut lenv tb = .ok out} {hin : inputCheck lenv tb = true} {t : LBTerm} {v : PureVeir.Impure.IVal} :
    (chain hcl hwl hc hw hout hin).γ t v ↔ ∃ w, (AsmF.morAB hcl hwl hout hin).γ t w ∧ v = E2E.toPV w :=
  ⟨fun ⟨_, ⟨w, h1, h2⟩, h3⟩ => ⟨w, h1, h3 ▸ h2⟩, fun ⟨w, h1, h2⟩ => ⟨_, ⟨w, h1, h2⟩, rfl⟩⟩

end

/-! ## Codes of the assembly model -/

/-- `t` is a closed final realizer of `x`. The clause `Final` says that `t` evaluates to itself and to nothing else. -/
def RealF (ρ : RParams) {ℓ : Nat} (c : AU.{u} ℓ) (x : AEl c) (t : LBTerm) : Prop := c.rel x t ∧ Final ρ t ∧ closedn 0 t = true

/-- **First-order data**: each element of the code `c` is realised by the λ□ form of the first-order value `val x`, and `img x` is the λpure
    value that pass B gives to `val x`. For given data `rep` follows from a computed check (`wB_sound`), and `final` from a run. -/
structure FoData (ρ : RParams) (out : PassBOut) {ℓ : Nat} (c : AU.{u} ℓ) where
  /-- The value of an element. -/
  val : AEl c → EVal
  /-- Its λpure form. -/
  img : AEl c → LcnfProof.Impure.IVal
  fo : ∀ x, FOVal (val x)
  real : ∀ x, c.rel x (rbE (val x))
  final : ∀ x, Final ρ (rbE (val x))
  rep : ∀ x, W ρ.lenv (originOf out) (val x) (img x)

/-- Each closed final realizer of `x` is the value of `x`. So the realizers of two elements with different values are different.
    Two elements can have the same value; then the conclusion does not distinguish them. -/
def FoData.Exact {ρ : RParams} {out : PassBOut} {ℓ : Nat} {c : AU.{u} ℓ} (d : FoData ρ out c) : Prop :=
  ∀ x t, RealF ρ c x t → t = rbE (d.val x)

/-- The λpure value of `x`, in the copy of the package pure-veir. -/
def FoData.enc {ρ : RParams} {out : PassBOut} {ℓ : Nat} {c : AU.{u} ℓ} (d : FoData ρ out c) (x : AEl c) : PureVeir.Impure.IVal :=
  E2E.toPV (d.img x)

/-- The function that an element of a code of `Π` is. -/
noncomputable abbrev fn {ρ : RParams} {ℓ ℓ' : Nat} {A : AU.{u} ℓ} {B : AEl A → AU.{u} ℓ'} (F : AEl (api ρ A B)) (x : AEl A) : AEl (B x) :=
  spiEquiv A.car (fun x => (B x).car) F x

section
variable {ρ : RParams} {tb : LBTerm} {out : PassBOut}

/-- The passes reach each element of first-order data. -/
theorem FoData.reach {hcl : BodiesClosedL ρ.lenv} {hwl : G0.LenvWfix ρ.lenv} {hc : closedn 0 tb = true}
    {hw : G0.wfix tb = true} {hout : passBOut ρ.lenv tb = .ok out} {hin : inputCheck ρ.lenv tb = true}
    {ℓ : Nat} {c : AU.{u} ℓ} (d : FoData ρ out c) (x : AEl c) :
    ∃ a, RealF ρ c x a ∧ (chain hcl hwl hc hw hout hin).γ a (d.enc x) :=
  ⟨_, ⟨d.real x, d.final x, G0.ReprG.closed (AsmF.FOVal.reprG (d.fo x))⟩, chain_γ.mpr ⟨_, AsmF.image_of_fo (d.fo x) (d.rep x), rfl⟩⟩

/-- The passes determine the value of an element of exact first-order data. -/
theorem FoData.Exact.unique {hcl : BodiesClosedL ρ.lenv} {hwl : G0.LenvWfix ρ.lenv} {hc : closedn 0 tb = true}
    {hw : G0.wfix tb = true} {hout : passBOut ρ.lenv tb = .ok out} {hin : inputCheck ρ.lenv tb = true}
    {ℓ : Nat} {c : AU.{u} ℓ} {d : FoData ρ out c} (h : d.Exact) (y : AEl c) (t : LBTerm)
    (v : PureVeir.Impure.IVal) (ht : RealF ρ c y t) (hγ : (chain hcl hwl hc hw hout hin).γ t v) : v = d.enc y := by
  obtain ⟨w, h1, rfl⟩ := chain_γ.mp hγ
  obtain rfl := h y t ht
  obtain ⟨rv, hfo, hrb, hrel⟩ := AsmF.fo_image (AsmF.FOVal.foTerm (d.fo y)) h1
  obtain rfl : rv = d.val y := hfo.rbE_inj (d.fo y) hrb
  rw [FoData.enc, hrel.2 _ _ (d.rep y)]

/-- **The λ□ side**: a term with `Comp` returns a closed final realizer. -/
theorem comp_real (hρ : AsmF.Std ρ) {ℓ : Nat} {c : AU.{u} ℓ} {x : AEl c} (hx : Comp ρ c x tb) :
    ∃ t, (strPV (AsmF.lboxRun ρ.lenv tb)).Res t ∧ RealF ρ c x t := by
  obtain ⟨⟨f, hf⟩, hall⟩ := hx
  obtain ⟨h1, h2, h3⟩ := hall f hf
  exact ⟨f, hρ.ref hf, h3, h1, h2⟩

/-- A realizer of `F` at a code of `Π` maps closed final realizers of `x` to closed final realizers of `F x`. -/
theorem real_maps (hρ : AsmF.Std ρ) {ℓ ℓ' : Nat} {A : AU.{u} ℓ} {B : AEl A → AU.{u} ℓ'} {F : AEl (api ρ A B)} {t : LBTerm}
    (h : RealF ρ (api ρ A B) F t) :
    Maps (strPV (AsmF.lboxRun ρ.lenv tb)).str (fun x => RealF ρ A x) (fun x y => RealF ρ (B x) y) (fn F) t := by
  intro x a ⟨h4, h5, h6⟩
  obtain ⟨⟨z, hz⟩, hall⟩ := h.1.2.2 x a h5 h6 h4
  obtain ⟨a1, a2, a3⟩ := hall z hz
  exact ⟨z, hρ.ref hz, a3, a1, a2⟩

/-! ## The end theorems -/

variable [NumM] [LiveB] [NumRt] {T : MTy → TypeAttr} {Cs Bs : List Name}

/-- **From realizability to the emitted code, for a function on first-order data.** The λ□ term `tb` computes a realizer of `F`. Then there is
    a λpure closure `g`, the value of `main`, such that

    * `g` maps the λpure value of `x` to that of `F x`;
    * each run of the emitted `main` from a well-formed world with room for the counts that succeeds returns one reference to a
      representation of `g`;
    * each run from such a world that succeeds of an application of such a closure, by a client, to a representation of `x` returns one
      reference to a representation of the value `(dB x).enc (fn F x)`, which determines `F x` if the encoding separates the values (as
      for `Bool`; `Exact` does not give this).

    Premises:
    * `hρ`: the assembly model uses the reference evaluation of λ□. By `rfl`.
    * `hcl hwl hc hw hout hin`: pass B accepts the program. `erased_code_data` proves all but `hout` for the output of the eraser.
    * `hx`: `tb` computes a realizer of `F`.
    * `dA dB hB`: the domain and the codomain are first-order data.
    * `H`: the checks on the declarations that pass B returned, and the runtime.

    The budget `w.b` counts the references that a run adds. The client chooses the room `k` that is left. -/
theorem realizable_code_data (hρ : AsmF.Std ρ) (hcl : BodiesClosedL ρ.lenv) (hwl : G0.LenvWfix ρ.lenv) (hc : closedn 0 tb = true)
    (hw : G0.wfix tb = true) (hout : passBOut ρ.lenv tb = .ok out) (hin : inputCheck ρ.lenv tb = true)
    {ℓ ℓ' : Nat} {A : AU.{u} ℓ} {B : AEl A → AU.{u} ℓ'} {F : AEl (api ρ A B)} (hx : Comp ρ (api ρ A B) F tb)
    (dA : FoData ρ out A) (dB : ∀ x, FoData ρ out (B x)) (hB : ∀ x, (dB x).Exact)
    (H : CntLinked T out.decls.toList Cs Bs mainName) (fi fuel n : Nat) :
    let ds := out.decls.toList
    let K := knotRC T fi (fueled fuel (tableC ds Cs Bs)) n
    ∃ g, (PureVeir.WeakForm.pureRun (progC ds) mainName).Res g ∧
      (∀ x, (pureStr (progC ds)).app g (dA.enc x) ((dB x).enc (fn F x))) ∧
      (∀ {w : CW} {k : Nat} {r : MemoryState × Array RuntimeValue}, w.b = costF (progC ds) mainName List.nil + k →
        K (sym (mangle (nameStr mainName))) #[] w.m = .ok r →
        ∃ (w' : CW) (p : Nat), w'.m = r.1 ∧ w'.T = p :: w.T ∧ w'.b = k ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
          Extends w.view w'.view ∧ CVal ds Cs w' g p) ∧
      ∀ (x : AEl A) {w : CW} {c y k : Nat} {Tx : List Nat} {r : MemoryState × Array RuntimeValue},
        CVal ds Cs w g c → CVal ds Cs w (dA.enc x) y → w.T = c :: y :: Tx →
        w.b = PapBudget (arC ds) (costF (progC ds)) g (dA.enc x) + k →
        K (sym "pg_apply_1") #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat y⟩)] w.m = .ok r →
        ∃ (w' : CW) (p : Nat), w'.m = r.1 ∧ w'.T = p :: Tx ∧ w'.b = k ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
          Extends w.view w'.view ∧ CVal ds Cs w' ((dB x).enc (fn F x)) p :=
  PureVeir.WeakForm.code_data (chain hcl hwl hc hw hout hin) H fi fuel n dA.enc (fun x => (dB x).enc) dA.reach
    (fun x => (hB x).unique) (let ⟨t, h1, h2⟩ := comp_real hρ hx; ⟨t, h1, real_maps hρ h2⟩)

/-- **A program at any code**, also of functions of functions: each run of the emitted `main` that succeeds returns one reference to a word
    that represents a closed final realizer of `x`, through the passes. -/
theorem realizable_program (hρ : AsmF.Std ρ) {hcl : BodiesClosedL ρ.lenv} {hwl : G0.LenvWfix ρ.lenv} {hc : closedn 0 tb = true}
    {hw : G0.wfix tb = true} {hout : passBOut ρ.lenv tb = .ok out} {hin : inputCheck ρ.lenv tb = true}
    {ℓ : Nat} {c : AU.{u} ℓ} {x : AEl c} (hx : Comp ρ c x tb)
    (H : CntLinked T out.decls.toList Cs Bs mainName) (fi fuel n : Nat) {w : CW} {k : Nat} {r : MemoryState × Array RuntimeValue}
    (hb : w.b = costF (progC out.decls.toList) mainName List.nil + k)
    (hrun : knotRC T fi (fueled fuel (tableC out.decls.toList Cs Bs)) n (sym (mangle (nameStr mainName))) #[] w.m = .ok r) :
    ∃ (w' : CW) (p : Nat) (g : PureVeir.Impure.IVal), w'.m = r.1 ∧ w'.T = p :: w.T ∧ w'.b = k ∧
      r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ Extends w.view w'.view ∧
      El (chain hcl hwl hc hw hout hin) Cs w' (RealF ρ c x) g p :=
  PureVeir.WeakForm.emitted_realizes _ H fi fuel n (comp_real hρ hx) hb hrun

/-- **A client applies a result**, at any code of `Π`. If the word `c` represents a realizer of `F` and the word `y` one of `x`, each run of
    the application that succeeds returns one reference to a representation of a realizer of `F x`. If `B x` is again a code of `Π`, the
    theorem applies to the result.

    **If the argument is a function, it is a closure of the same program.** `El` asks that `y` represents a λ□ value, through the passes of
    this program, and that each closure in it is one of a declaration in `Cs`. A closure of another module, or code that the client writes
    itself, does not satisfy this premise. -/
theorem realizable_apply (hρ : AsmF.Std ρ) {hcl : BodiesClosedL ρ.lenv} {hwl : G0.LenvWfix ρ.lenv} {hc : closedn 0 tb = true}
    {hw : G0.wfix tb = true} {hout : passBOut ρ.lenv tb = .ok out} {hin : inputCheck ρ.lenv tb = true}
    {ℓ ℓ' : Nat} {A : AU.{u} ℓ} {B : AEl A → AU.{u} ℓ'} {F : AEl (api ρ A B)} {x : AEl A}
    (H : CntLinked T out.decls.toList Cs Bs mainName) (fi fuel n : Nat) {w : CW} {g b : PureVeir.Impure.IVal} {c y k : Nat}
    {Tx : List Nat} {r : MemoryState × Array RuntimeValue}
    (hg : El (chain hcl hwl hc hw hout hin) Cs w (RealF ρ (api ρ A B) F) g c)
    (hy : El (chain hcl hwl hc hw hout hin) Cs w (RealF ρ A x) b y) (hT : w.T = c :: y :: Tx)
    (hb : w.b = PapBudget (arC out.decls.toList) (costF (progC out.decls.toList)) g b + k)
    (hrun : knotRC T fi (fueled fuel (tableC out.decls.toList Cs Bs)) n (sym "pg_apply_1")
      #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat y⟩)] w.m = .ok r) :
    ∃ (w' : CW) (p : Nat) (v : PureVeir.Impure.IVal), w'.m = r.1 ∧ w'.T = p :: Tx ∧ w'.b = k ∧
      r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ Extends w.view w'.view ∧
      El (chain hcl hwl hc hw hout hin) Cs w' (RealF ρ (B x) (fn F x)) v p :=
  PureVeir.WeakForm.apply_realizes (chain hcl hwl hc hw hout hin) H fi fuel n (RX := fun x => RealF ρ A x)
    (RY := fun x y => RealF ρ (B x) y) (F := fn F) (x := x)
    ⟨let ⟨t, h1, h2⟩ := hg.1; ⟨t, real_maps hρ h1, h2⟩, hg.2⟩ hy hT hb hrun

/-! ## The output of the eraser -/

/-- **`realizable_code_data` for the output of the eraser.** The premises on the environment, the source term and its translation are those
    of the eraser's correctness. They give the side conditions of the passes. `hx`, that the emitted term computes a realizer, remains. -/
theorem erased_code_data {P decls : List ConstantInfo} {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {Bi : Binds ζ} {view : EnvView}
    {cfg : ErasureConfig} {lps : List Name} {e : Expr} {t : Metalean.Expr ζ lps.length 0} {inl : List Kername}
    (henv : ProgEnv P ζ E Bi) (hwf : Metalean.EnvWF E) (hview : ViewAgrees view P) (hpre : PreDefsB E Bi view cfg P)
    (he : TrM E Bi lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T) (hfrag : collectDeps view cfg e = .ok decls)
    (hrun : eraseEntry view cfg e = pure (.untyped ρ.lenv (some tb), inl)) (hout : passBOut ρ.lenv tb = .ok out) (hρ : AsmF.Std ρ)
    {ℓ ℓ' : Nat} {A : AU.{u} ℓ} {B : AEl A → AU.{u} ℓ'} {F : AEl (api ρ A B)} (hx : Comp ρ (api ρ A B) F tb)
    (dA : FoData ρ out A) (dB : ∀ x, FoData ρ out (B x)) (hB : ∀ x, (dB x).Exact)
    (H : CntLinked T out.decls.toList Cs Bs mainName) (fi fuel n : Nat) :
    let ds := out.decls.toList
    let K := knotRC T fi (fueled fuel (tableC ds Cs Bs)) n
    ∃ g, (PureVeir.WeakForm.pureRun (progC ds) mainName).Res g ∧
      (∀ x, (pureStr (progC ds)).app g (dA.enc x) ((dB x).enc (fn F x))) ∧
      (∀ {w : CW} {k : Nat} {r : MemoryState × Array RuntimeValue}, w.b = costF (progC ds) mainName List.nil + k →
        K (sym (mangle (nameStr mainName))) #[] w.m = .ok r →
        ∃ (w' : CW) (p : Nat), w'.m = r.1 ∧ w'.T = p :: w.T ∧ w'.b = k ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
          Extends w.view w'.view ∧ CVal ds Cs w' g p) ∧
      ∀ (x : AEl A) {w : CW} {c y k : Nat} {Tx : List Nat} {r : MemoryState × Array RuntimeValue},
        CVal ds Cs w g c → CVal ds Cs w (dA.enc x) y → w.T = c :: y :: Tx →
        w.b = PapBudget (arC ds) (costF (progC ds)) g (dA.enc x) + k →
        K (sym "pg_apply_1") #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat y⟩)] w.m = .ok r →
        ∃ (w' : CW) (p : Nat), w'.m = r.1 ∧ w'.T = p :: Tx ∧ w'.b = k ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
          Extends w.view w'.view ∧ CVal ds Cs w' ((dB x).enc (fn F x)) p :=
  let ⟨hcl, hwl, hc, hw, hin⟩ := AsmF.erase_side henv hwf hview hpre he hty hfrag hrun
  realizable_code_data hρ hcl hwl hc hw hout hin hx dA dB hB H fi fuel n

end

end RealCode
