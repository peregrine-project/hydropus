/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import MetaleanExt.Compat.Frontend.Translate
public import MetaleanExt.Compat.Level.Kernel

/-!
# Compatibility: `translateSpecial` with the kernel-reducible level decisions

`translateSpecialK` is `Metalean.Frontend.translateSpecial` (`Metalean/Compat/Frontend/Translate.lean`)
with the same body, elaborated with the instances of `Metalean.Compat.Level.Kernel` (priority
`high`): in the Lean-elimination mode, whether a recursor takes a motive level
(`Level.one ≤ I.level ∨ ι.nsorts = 1 ∧ I.Subsingleton`) is decided by `Level.decLeK` and
`Inductive.Subsingleton.instDecidableK`, which the kernel evaluates. `translateSpecialK_eq`: it is
`translateSpecial`.

Counterpart: none (an implementation device for kernel evaluation).
-/

@[expose] public section

namespace Metalean.Frontend

open Lean (Name)

variable {ζ : Sigs} {ℓ n : Nat}

def translateSpecialK (leanElim : Bool) (E : Env ζ) (lps : List Name) {n : Nat}
    (us : List Export.Level) (args : List (Expr ζ lps.length n)) :
    Binding → Except Failure (Expr ζ lps.length n)
  | .const _ => throw .internal
  | .quot pos kind => do
    let some ⟨.quot, η⟩ := ζ.lookup pos | throw .internal
    let us ← us.mapM (translateLevel lps)
    let eqHead := (E.get η).eqHead
    let eta := fun _ : Unit => quotTerm η eqHead kind us
    match kind, us with
    | .type, [u] => saturate 2 args (fun a => pure (.quot η u (a 0) (a 1))) eta
    | .ctor, [u] => saturate 3 args (fun a => pure (.quotMk η u (a 0) (a 1) (a 2))) eta
    | .lift, [u, v] =>
      saturate 6 args (fun a => pure (.quotLift η u v (a 0) (a 1) (a 2) (a 3) (a 4) (a 5))) eta
    | .ind, [u] => saturate 5 args (fun a => pure (.quotInd η u (a 0) (a 1) (a 2) (a 3) (a 4))) eta
    | _, _ => throw (.reject .arity)
  | .ind pos s => do
    let some ⟨.inductive ι, η⟩ := ζ.lookup pos | throw .internal
    let I := (E.get η).block
    if hs : s < ι.nsorts then
      let s : Fin ι.nsorts := ⟨s, hs⟩
      let ls ← translateLevels lps ι.nlevels us
      saturate (ι.nparams + ι.nindices s) args
        (fun a => pure (.ind η s ls (fun p => a (p.castAdd _)) fun i => a (Fin.natAdd _ i)))
        fun _ => pure (indTerm I η s ls)
    else throw .internal
  | .ctor pos s c metaOrder => do
    let some ⟨.inductive ι, η⟩ := ζ.lookup pos | throw .internal
    let I := (E.get η).block
    if hs : s < ι.nsorts then
      let s : Fin ι.nsorts := ⟨s, hs⟩
      if hc : c < ι.nctors s then
        let c : Fin (ι.nctors s) := ⟨c, hc⟩
        let csig := ι.ctors s c
        let ls ← translateLevels lps ι.nlevels us
        saturate (ι.nparams + (csig.nfields + csig.nrecFields)) args
          (fun a => do
            let some (_, πinv) := orderMaps? metaOrder.metaList (csig.nfields + csig.nrecFields)
              | throw .internal
            let fieldArg (o : Fin (csig.nfields + csig.nrecFields)) :
                Option (Expr ζ lps.length n) :=
              (πinv o).map fun j => a (Fin.natAdd ι.nparams j)
            let some fds := Fin.mapM fun f => fieldArg (f.castAdd csig.nrecFields)
              | throw .internal
            let some recFds := Fin.mapM fun r => fieldArg (Fin.natAdd csig.nfields r)
              | throw .internal
            pure (.ctor η s c ls (fun p => a (p.castAdd _)) fds recFds))
          fun _ => ctorTerm I η s c ls metaOrder.metaList
      else throw .internal
    else throw .internal
  | .recr pos s orders => do
    let some ⟨.inductive ι, η⟩ := ζ.lookup pos | throw .internal
    let I := (E.get η).block
    if hs : s < ι.nsorts then
      let s : Fin ι.nsorts := ⟨s, hs⟩
      let large :=
        if leanElim then decide (Level.one ≤ I.level ∨ ι.nsorts = 1 ∧ I.Subsingleton)
        else us.length == ι.nlevels + 1
      let (l, rest) ←
        if large then
          match us with
          | u :: rest => do pure (← translateLevel lps u, rest)
          | [] => throw (.reject .arity)
        else pure (Level.zero, us)
      let ls ← translateLevels lps ι.nlevels rest
      let some metaOrders := Fin.mapM fun t : Fin ι.nsorts =>
          Fin.mapM fun c : Fin (ι.nctors t) => orders[t.val]?.bind (·[c.val]?)
        | throw .internal
      saturate (ι.recrEnd s) args
        (fun a => do
          let ps : Fin ι.nparams → Expr ζ lps.length n :=
            fun p => a (IndSig.RecrBinder.param (s := s) p).resolve
          let ms : Fin ι.nsorts → Expr ζ lps.length n :=
            fun t => a (IndSig.RecrBinder.motive (s := s) t).resolve
          let some mins := Fin.mapM fun t => Fin.mapM fun c =>
              (wrapCase I η ls ps ms t c (metaOrders t c).metaList
                (a (IndSig.RecrBinder.case (s := s) t c).resolve)).toOption
            | throw .internal
          pure (.recr η s ls l ps ms mins
            (fun i => a (IndSig.RecrBinder.index i).resolve)
            (a (IndSig.RecrBinder.major (ι := ι) (s := s)).resolve)))
        fun _ => recrTerm I η s ls l (fun t c => (metaOrders t c).metaList)
    else throw .internal

theorem translateSpecialK_eq (leanElim : Bool) (E : Env ζ) (lps : List Name) {n : Nat}
    (us : List Export.Level) (args : List (Expr ζ lps.length n)) (b : Binding) :
    translateSpecialK leanElim E lps us args b = translateSpecial leanElim E lps us args b := by
  cases b with
  | recr pos s orders =>
    simp only [translateSpecialK, translateSpecial]
    congr!
  | _ => rfl

end Metalean.Frontend
