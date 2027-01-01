import Middle.RouteRR.Rc0.FastRc

/-!
# Faster code for the counting passes of pure-veir

Each function here is equal to one of pure-veir, and `@[csimp]` lets the compiler use it in every module that imports this one. The
definitions of pure-veir, and what the theorems say, stay as they are.

* `rcProgB` gives a program that computes a function again at each look-up. It gets a table with the functions (`memo`).
* The callers in pure-veir are compiled again with these (`value_of%`).
* pure-veir has its own fast forms of `rcProgB`, `compileProgRCBR`, `rcDecl`, `rcProg` and `rcDeclB` (`EmitFast`). Those here are 4 to 19 times faster
  on programs from λ□ files, and are the ones in use, as this module is imported later. For `rrProg` pure-veir's form is used.

The checks of the gate and the callers `cntOf` and `emitR` have their fast forms in `Inline/Hyd/Fast/Gate.lean` and `Inline/Hyd/Fast/Own.lean`:
each function has one.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcRlink PureVeir.Proof.RcLink

namespace Middle.RouteRR.Fast

/-! ## Programs with a table of the functions -/

abbrev Decls := Std.HashMap Name (Option (Decl .impure))

/-- The program with the table `m` in front. -/
def withTable (m : Decls) (P : IProg) : IProg where
  decl? n := match m[n]? with
    | some d => d
    | none => P.decl? n
  prim? := P.prim?

/-- `P` with the functions `l` computed. -/
def memo (l : List Name) (P : IProg) : IProg := withTable (l.foldl (fun m n => m.insert n (P.decl? n)) ∅) P

theorem withTable_eq {P : IProg} {m : Decls} (h : ∀ n d, m[n]? = some d → d = P.decl? n) : withTable m P = P := by
  have : (withTable m P).decl? = P.decl? := by
    funext n
    simp only [withTable]
    split
    · exact h _ _ ‹_›
    · rfl
  cases P
  simp_all [withTable]

theorem memo_eq (l : List Name) (P : IProg) : memo l P = P := by
  refine withTable_eq ?_
  suffices ∀ (l : List Name) (m : Decls), (∀ n d, m[n]? = some d → d = P.decl? n) →
      ∀ n d, (l.foldl (fun m n => m.insert n (P.decl? n)) m)[n]? = some d → d = P.decl? n from this l ∅ (by simp)
  intro l
  induction l with
  | nil => exact fun _ h => h
  | cons a l ih =>
    refine fun m h => ih _ fun n d hd => ?_
    rw [Std.HashMap.getElem?_insert] at hd
    split at hd
    · rename_i e
      cases hd
      rw [eq_of_beq e]
    · exact h n d hd

def rcProgB' (P : IProg) (S : RCB.Sig) (init projB : Bool) : IProg :=
  memo (S.map (·.1)) { decl? := fun f => (P.decl? f).map fun d => RCB.rcDeclB P S d init projB, prim? := P.prim? }

@[csimp] theorem rcProgB_eq : @RCB.rcProgB = @rcProgB' := by
  funext P S init projB
  simp only [rcProgB', memo_eq]
  rfl

/-- `declC` with the counted program `Pg`; `declC` computes a function of it again at each call. For measurements of the stages. -/
def declCWith (Pg P : IProg) (Cs Bs : List Name) (d : Decl .impure) : Bool :=
  match d.value, d.params.toList.mapM (fun p => rtyOf p.type), rtyOf d.type with
  | .code b, .ok tys, .ok .obj =>
    let C := RC.declCtx P d true
    (tys.all fun t => decide (t = RTy.obj)) && RcMain.nodupB (declParams d) && (declParams d).all C.isObj &&
      !hasSelfTail d.name (altTail C (declParams d) b) && dsynB Pg C.isObj (RC.paramFlags P) Cs Bs (tParams [] (declParams d)) b
  | _, _, _ => false

theorem declCWith_eq (P : IProg) (Cs Bs : List Name) (d : Decl .impure) : declCWith (RC.rcProg P true) P Cs Bs d = declC P Cs Bs d := by
  unfold declCWith declC
  rfl

/-! ## The callers -/

def passR' := value_of% passR
@[csimp] theorem passR_eq : @passR = @passR' := rfl

def compileProgRCBR' := value_of% compileProgRCBR
@[csimp] theorem compileProgRCBR_eq : @compileProgRCBR = @compileProgRCBR' := rfl

end Middle.RouteRR.Fast
