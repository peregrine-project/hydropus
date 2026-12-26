import EraseProof.Spec
import EraseProof.Bridge.Basic
import LcnfProof.ProgModel.ExprEq
import EraseProof.MachineEnv.LitLazy

/-!
# The translation `TrM` by computation

`trGen B lps Δ e` computes the Metalean term that `TrM E B lps Γ Δ e` relates `e` to, for the
terms built from bound and free variables, sorts, constants bound to plain constants
(`MBinding.const`), saturated applications of inductive types and constructors (`SatTr.indSat`,
`SatTr.ctorSat`), their η-terms when they are applied to fewer arguments (`SatTr.indEta`,
`SatTr.ctorEta`), applications of recursors, saturated (`SatTr.recrSat`) or not (their η-terms,
`SatTr.recrEta`), given `large`, Nat literals (`trLit`, `TrM.lit`), other applications whose head
is not a saturating binding (`SpecialHead`), λ, Π, `let`, metadata and quotient constants (`SatTr.quotType`,
`quotMk`, `quotLift`, `quotInd`, `quotEta`). It returns `none` on projections (`TrM.projStruct` needs a typing of the
major in `Γ`; `trTL`, `TrGenTL.lean`, handles them).
`trGen_sound`: a result is a `TrM` derivation, in every environment `E` and context `Γ`. The
functions are structural, so the kernel evaluates them on a concrete term. The computed
term need not be definitionally equal to a hand-written one: the
argument functions out of `Fin k` are lookups in the argument list.
-/

open Lean

namespace EraseProof.ProgModel

variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)

/-- The head of `e` is a constant with a saturating binding (decides `SpecialHead`). -/
def specialB (e : Lean.Expr) : Bool :=
  match e.getAppFn with
  | .const c _ => match B c with
    | some b => b.isSpecial
    | none => false
  | _ => false

theorem not_specialHead {e : Lean.Expr} (h : specialB B e = false) : ¬ SpecialHead B e := by
  rintro ⟨c, us, b, hf, hb, hs⟩
  simp only [specialB, hf, hb, hs] at h
  cases h

/-- The translation of a constant bound to a plain constant. -/
def trConst {ℓ n : Nat} (lps : List Name) (h : ℓ = lps.length) (c : Name) (us : List Lean.Level) :
    Option (Metalean.Expr ζ ℓ n) :=
  match B c with
  | some (@MBinding.const _ _ nl η) => (TrLevels lps us nl).map fun ls => h ▸ .const η ls
  | _ => none

/-- The arguments `A` split as `List.ofFn ps ++ List.ofFn is ++ rest` with `np` and `ni` leading
arguments. -/
theorem ofFn_split {α : Type} (A : List α) (np ni : Nat) (h : np + ni ≤ A.length) :
    List.ofFn (fun i : Fin np => A[i.val]'(by omega)) ++
      List.ofFn (fun j : Fin ni => A[np + j.val]'(by omega)) ++ A.drop (np + ni) = A := by
  apply List.ext_getElem
  · simp; omega
  · intro k h1 h2
    simp only [List.getElem_append, List.length_append, List.length_ofFn, List.getElem_ofFn,
      List.getElem_drop]
    split
    · split
      · rfl
      · congr 1; omega
    · congr 1; omega

/-- The value of `x`, or `d`. -/
def okOr {ε α : Type} (x : Except ε α) (d : α) : α :=
  match x with
  | .ok m => m
  | .error _ => d

/-- The motive's level and the block's level arguments of a recursor: with `large = some true`, the
first level argument is the motive's (`RecrLevels`); with `none`, the recursor is not
translated. -/
def recrLevels (large : Option Bool) (us : List Lean.Level) :
    Option (Metalean.Level lps.length × List Lean.Level) :=
  match large with
  | some true =>
    match us with
    | u :: us' => (TrLevel lps u).map fun l => (l, us')
    | [] => none
  | some false => some (.zero, us)
  | none => none

/-- The application of an inductive type, a constructor or a recursor to the translated arguments
`A`: saturated (`SatTr.indSat`, `ctorSat`, `recrSat`) or, for an inductive type or a constructor
with fewer arguments, its η-term applied to them (`SatTr.indEta`, `ctorEta`); `none` otherwise. -/
def trSat {n : Nat} (large : Option Bool) (b : MBinding ζ) (us : List Lean.Level)
    (A : List (Metalean.Expr ζ lps.length n)) : Option (Metalean.Expr ζ lps.length n) :=
  match b with
  | @MBinding.ind _ ι η s =>
    if h : ι.nparams + ι.nindices s ≤ A.length then
      (TrLevels lps us ι.nlevels).map fun ls =>
        (Metalean.Expr.ind η s ls (fun i => A[i.val]'(by omega))
          (fun j => A[ι.nparams + j.val]'(by omega))).appList (A.drop (ι.nparams + ι.nindices s))
    else
      (TrLevels lps us ι.nlevels).map fun ls =>
        (Metalean.Frontend.indTerm (E.get η).block η s ls).wkClosed.appList A
  | @MBinding.ctor _ ι η s c order =>
    let nf := (ι.ctors s c).nfields
    let nr := (ι.ctors s c).nrecFields
    if h : ι.nparams + (nf + nr) ≤ A.length then
      let fs := (A.drop ι.nparams).take (nf + nr)
      let G : Fin (nf + nr) → Metalean.Expr ζ lps.length n := fun o =>
        ((order[o.val]?).bind (fs[·]?)).getD (.sort .zero)
      if order.length = nf + nr ∧ (List.finRange (nf + nr)).all
          (fun o => ((order[o.val]?).bind (fs[·]?)).isSome) then
        (TrLevels lps us ι.nlevels).map fun ls =>
          (Metalean.Expr.ctor η s c ls (fun i => A[i.val]'(by omega))
            (fun i => G (Fin.castAdd nr i)) (fun i => G (Fin.natAdd nf i))).appList
            (A.drop (ι.nparams + (nf + nr)))
      else none
    else
      match TrLevels lps us ι.nlevels with
      | none => none
      | some ls =>
        match Metalean.Frontend.ctorTerm (E.get η).block η s c ls order with
        | .ok t₀ => some (t₀.wkClosed.appList A)
        | .error _ => none
  | @MBinding.recr _ ι η s orders =>
    match recrLevels lps large us with
    | none => none
    | some (l, us') =>
      if h : ι.recrEnd s ≤ A.length then
        match TrLevels lps us' ι.nlevels with
        | none => none
        | some ls =>
          let Af : Fin (ι.recrEnd s) → Metalean.Expr ζ lps.length n := fun i => A[i.val]'(by omega)
          let ps := fun p => Af (Metalean.IndSig.RecrBinder.param (s := s) p).resolve
          let ms := fun t => Af (Metalean.IndSig.RecrBinder.motive (s := s) t).resolve
          let mo : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat := fun t c =>
            (orders[t.val]?.bind (·[c.val]?)).getD []
          let wc := fun (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) =>
            Metalean.Frontend.wrapCase (E.get η).block η ls ps ms t c (mo t c)
              (Af (Metalean.IndSig.RecrBinder.case (s := s) t c).resolve)
          if (List.finRange ι.nsorts).all (fun t => (List.finRange (ι.nctors t)).all fun c =>
              (orders[t.val]?.bind (·[c.val]?)).isSome && (wc t c).toBool) then
            some ((Metalean.Expr.recr η s ls l ps ms
              (fun t c => okOr (wc t c) (.sort .zero))
              (fun i => Af (Metalean.IndSig.RecrBinder.index i).resolve)
              (Af (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve)).appList
              (A.drop (ι.recrEnd s)))
          else none
      else
        match TrLevels lps us' ι.nlevels with
        | none => none
        | some ls =>
          if (List.finRange ι.nsorts).all (fun t => (List.finRange (ι.nctors t)).all fun c =>
              (orders[t.val]?.bind (·[c.val]?)).isSome) then
            match Metalean.Frontend.recrTerm (E.get η).block η s ls l
                (fun t c => (orders[t.val]?.bind (·[c.val]?)).getD []) with
            | .ok t₀ => some (t₀.wkClosed.appList A)
            | .error _ => none
          else none
  | .quot η kind =>
    match us.mapM (TrLevel lps) with
    | none => none
    | some ls =>
      if A.length < quotArity kind then
        match Metalean.Frontend.quotTerm η (E.get η).eqHead kind ls with
        | .ok t₀ => some (t₀.wkClosed.appList A)
        | .error _ => none
      else
        match kind, ls, A with
        | .type, [u], α :: r :: rest => some ((Metalean.Expr.quot η u α r).appList rest)
        | .ctor, [u], α :: r :: a :: rest => some ((Metalean.Expr.quotMk η u α r a).appList rest)
        | .lift, [u, v], α :: r :: β :: f :: h :: a :: rest =>
          some ((Metalean.Expr.quotLift η u v α r β f h a).appList rest)
        | .ind, [u], α :: r :: β :: f :: a :: rest =>
          some ((Metalean.Expr.quotInd η u α r β f a).appList rest)
        | _, _, _ => none
  | _ => none

/-- A Nat literal (`TrM.lit`): the unary numeral over the heads that `B` binds to `Nat`,
`Nat.zero` and `Nat.succ`, with its derivation. -/
def trLit {n : Nat} (k : Nat) : Option {t : Metalean.Expr ζ lps.length n //
    ∀ (Γ : Metalean.Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n),
      TrM E B lps Γ Δ (.lit (.natVal k)) t} :=
  match hN : B ``Nat with
  | some (.ind (ι := ι) η s) =>
    if hι : ι = natSig then by
      subst hι
      exact
        if hs : s = 0 then
          match hZ : B ``Nat.zero, hS : B ``Nat.succ with
          | some (.ctor (ι := ι₀) η₀ s₀ c₀ o₀), some (.ctor (ι := ι₁) η₁ s₁ c₁ o₁) =>
            if h0 : hidx η₀ = hidx η ∧ s₀.val = 0 ∧ c₀.val = 0 ∧ hidx η₁ = hidx η ∧ s₁.val = 0 ∧
                c₁.val = 1 then
              some ⟨natLitM η k, fun _ _ => TrM.lit (o₀ := o₀) (o₁ := o₁) (by rw [hN, hs])
                (by
                  obtain ⟨hsig, hh⟩ := hidx_inj η₀ η h0.1
                  cases hsig
                  cases eq_of_heq hh
                  have e1 : s₀ = 0 := Fin.ext h0.2.1
                  subst e1
                  have e2 : c₀ = 0 := Fin.ext h0.2.2.1
                  subst e2
                  exact hZ)
                (by
                  obtain ⟨hsig, hh⟩ := hidx_inj η₁ η h0.2.2.2.1
                  cases hsig
                  cases eq_of_heq hh
                  have e1 : s₁ = 0 := Fin.ext h0.2.2.2.2.1
                  subst e1
                  have e2 : c₁ = 1 := Fin.ext h0.2.2.2.2.2
                  subst e2
                  exact hS)⟩
            else none
          | _, _ => none
        else none
    else none
  | _ => none

mutual
/-- `TrM` as a function on variables, sorts, plain constants, saturated applications of
inductive types and constructors, other applications, λ, Π and metadata. -/
def trGen (large : Name → Option Bool) : {n : Nat} → MLCtx ζ lps.length n → Lean.Expr → Option (Metalean.Expr ζ lps.length n)
  | _, Δ, .bvar i => Δ.findB i
  | _, Δ, .fvar x => Δ.findF x
  | _, _, .sort u => (TrLevel lps u).map .sort
  | _, _, .const c us =>
    match B c with
    | some b => if b.isSpecial then trSat E lps (large c) b us [] else trConst B lps rfl c us
    | none => none
  | _, Δ, .app f a =>
    match trGen large Δ a with
    | none => none
    | some a' =>
      if specialB B f then trSpine large Δ f [a'] else
        match trGen large Δ f with
        | some f' => some (.app f' a')
        | none => none
  | _, Δ, .lam _ A b _ =>
    match trGen large Δ A, trGen large (Δ.pushLam none) b with
    | some A', some b' => some (.lam A' b')
    | _, _ => none
  | _, Δ, .forallE _ A b _ =>
    match trGen large Δ A, trGen large (Δ.pushLam none) b with
    | some A', some b' => some (.forallE A' b')
    | _, _ => none
  | _, Δ, .letE _ T v b _ =>
    match trGen large Δ T, trGen large Δ v with
    | some T', some v' =>
      match trGen large ((none, .vlet v') :: Δ) b with
      | some b' => some (.letE T' v' b'.wk)
      | none => none
    | _, _ => none
  | _, Δ, .mdata _ e => trGen large Δ e
  | _, _, .lit (.natVal k) => (trLit E B lps k).map (·.1)
  | _, _, _ => none

/-- The spine of a saturated special head: the translated arguments `acc` of the arguments
already passed are prepended with those of `e`'s own arguments. -/
def trSpine (large : Name → Option Bool) : {n : Nat} → MLCtx ζ lps.length n → Lean.Expr → List (Metalean.Expr ζ lps.length n) →
    Option (Metalean.Expr ζ lps.length n)
  | _, Δ, .app f a, acc =>
    match trGen large Δ a with
    | some a' => trSpine large Δ f (a' :: acc)
    | none => none
  | _, _, .const c us, acc =>
    match B c with
    | some b => if b.isSpecial then trSat E lps (large c) b us acc else none
    | none => none
  | _, _, _, _ => none
end
theorem trConst_sound {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {c : Name} {us : List Lean.Level} {t : Metalean.Expr ζ lps.length n}
    (h : trConst B lps rfl c us = some t) : TrM E B lps Γ Δ (.const c us) t := by
  unfold trConst at h
  split at h
  · rename_i nl η hb
    obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .const hb hls
  · cases h

theorem ofFn_split' {α : Type} (A : List α) (np k : Nat) (h : np + k ≤ A.length) :
    List.ofFn (fun i : Fin np => A[i.val]'(by omega)) ++ (A.drop np).take k ++ A.drop (np + k) =
      A := by
  apply List.ext_getElem
  · simp; omega
  · intro m h1 h2
    simp only [List.getElem_append, List.length_append, List.length_ofFn, List.getElem_ofFn,
      List.getElem_drop, List.getElem_take, List.length_take, List.length_drop]
    split
    · split
      · rfl
      · congr 1; omega
    · congr 1; omega

theorem except_ok_of_toBool {ε α : Type} (x : Except ε α) (d : α) (h : x.toBool = true) :
    x = .ok (okOr x d) :=
  match x, h with
  | .ok _, _ => rfl
  | .error _, h => by cases h

theorem satTr_args {n : Nat} {b : MBinding ζ} {us : List Lean.Level}
    {A A' : List (Metalean.Expr ζ lps.length n)} {t : Metalean.Expr ζ lps.length n}
    (h : SatTr E lps b us A' t) (he : A' = A) : SatTr E lps b us A t := he ▸ h

/-- **Soundness of `trSat`.** -/
theorem trSat_sound {n : Nat} {large : Option Bool} {b : MBinding ζ} {us : List Lean.Level}
    {A : List (Metalean.Expr ζ lps.length n)} {t : Metalean.Expr ζ lps.length n}
    (hlarge : ∀ {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {os : List (List (List Nat))}, b = .recr η s os →
      ∀ v, large = some v → (v = true ↔ LeanLargeElim (E.get η).block))
    (h : trSat E lps large b us A = some t) : SatTr E lps b us A t := by
  unfold trSat at h
  split at h
  · rename_i ι η s
    split at h
    · rename_i hl
      obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.1 h
      have := SatTr.indSat (E := E) (lps := lps) (η := η) (s := s) (us := us)
        (fun i => A[i.val]'(by omega)) (fun j => A[ι.nparams + j.val]'(by omega))
        (A.drop (ι.nparams + ι.nindices s)) hls
      rwa [ofFn_split A _ _ hl] at this
    · rename_i hl
      obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.1 h
      exact SatTr.indEta hls (by omega)
  · rename_i ι η s c order
    dsimp only at h
    split at h
    · rename_i hl
      split at h
      · rename_i hc
        obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.1 h
        have hfs : ((A.drop ι.nparams).take ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)).length
            = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields := by
          simp; omega
        let k := (ι.ctors s c).nfields + (ι.ctors s c).nrecFields
        let G : Fin k → Metalean.Expr ζ lps.length n := fun o =>
          ((order[o.val]?).bind (((A.drop ι.nparams).take k)[·]?)).getD (.sort .zero)
        have := SatTr.ctorSat (E := E) (lps := lps) (η := η) (s := s) (c := c) (us := us)
          (order := order) (fun i => A[i.val]'(by omega))
          ((A.drop ι.nparams).take k) (A.drop (ι.nparams + k))
          (fun i => G (Fin.castAdd _ i)) (fun i => G (Fin.natAdd _ i)) hls hfs
          hc.1 (fun o => by
            have ho := List.all_eq_true.1 hc.2 o (List.mem_finRange o)
            obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ho
            obtain ⟨j, hj, hja⟩ := Option.bind_eq_some_iff.1 ha
            refine ⟨j, a, hj, hja, ?_⟩
            rw [Fin.append_castAdd_natAdd]
            show ((order[o.val]?).bind (((A.drop ι.nparams).take k)[·]?)).getD _ = a
            rw [ha]; rfl)
        rwa [ofFn_split' A _ _ hl] at this
      · cases h
    · rename_i hl
      split at h
      · cases h
      · rename_i ls hls
        split at h
        · rename_i t₀ hct
          cases h
          exact SatTr.ctorEta hls (by omega) hct
        · cases h
  · rename_i ι η s orders
    split at h
    · cases h
    · rename_i l us' hrl
      have hRL : RecrLevels (E.get η).block lps us l us' := by
        have hL := hlarge (ι := ι) (η := η) (s := s) (os := orders) rfl
        unfold recrLevels at hrl
        split at hrl
        · rename_i hlg
          have hL' := hL true rfl
          split at hrl
          · rename_i u us''
            obtain ⟨l', hl', he⟩ := Option.map_eq_some_iff.1 hrl
            cases he
            exact Or.inl ⟨hL'.1 rfl, u, rfl, hl'⟩
          · cases hrl
        · rename_i hlg
          have hL' := hL false rfl
          simp only [Option.some.injEq, Prod.mk.injEq] at hrl
          obtain ⟨rfl, rfl⟩ := hrl
          exact Or.inr ⟨fun h => absurd (hL'.2 h) (by simp), rfl, rfl⟩
        · cases hrl
      split at h
      · rename_i hle
        split at h
        · cases h
        · rename_i ls hls
          dsimp only at h
          split at h
          · rename_i hall
            cases h
            have hall' := List.all_eq_true.1 hall
            have hsplit : List.ofFn (fun i : Fin (ι.recrEnd s) => A[i.val]'(by omega)) ++
                A.drop (ι.recrEnd s) = A := by
              have := ofFn_split A (ι.recrEnd s) 0 (by omega)
              simpa using this
            refine satTr_args E lps (SatTr.recrSat (E := E) (lps := lps) (η := η) (s := s) (us := us)
              (us' := us') (orders := orders) (ls := ls) (l := l)
              (fun t c => (orders[t.val]?.bind (·[c.val]?)).getD [])
              (fun i => A[i.val]'(by omega)) (A.drop (ι.recrEnd s)) _ hRL hls
              (fun t c => by
                have := List.all_eq_true.1 (hall' t (List.mem_finRange t)) c (List.mem_finRange c)
                simp only [Bool.and_eq_true] at this
                obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 this.1
                rw [hm]; rfl) ?_) hsplit
            intro t c
            have := List.all_eq_true.1 (hall' t (List.mem_finRange t)) c (List.mem_finRange c)
            simp only [Bool.and_eq_true] at this
            exact except_ok_of_toBool _ _ this.2
          · cases h
      · rename_i hle
        split at h
        · cases h
        · rename_i ls hls
          split at h
          · rename_i hall
            split at h
            · rename_i t₀ hrt
              cases h
              have hall' := List.all_eq_true.1 hall
              exact SatTr.recrEta (fun t c => (orders[t.val]?.bind (·[c.val]?)).getD []) hRL hls
                (fun t c => by
                  have := List.all_eq_true.1 (hall' t (List.mem_finRange t)) c
                    (List.mem_finRange c)
                  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 this
                  rw [hm]; rfl) (by omega) hrt
            · cases h
          · cases h
  · split at h
    · cases h
    · rename_i ls hls
      split at h
      · rename_i hlt
        split at h
        · rename_i t₀ hq
          cases h
          exact SatTr.quotEta hls hlt hq
        · cases h
      · split at h
        · cases h; exact SatTr.quotType hls
        · cases h; exact SatTr.quotMk hls
        · cases h; exact SatTr.quotLift hls
        · cases h; exact SatTr.quotInd hls
        · cases h
  · cases h

/-- `mkAppN` with one argument more, at the front of the list. -/
theorem mkAppN_cons_toArray (f a : Lean.Expr) (l : List Lean.Expr) :
    mkAppN f (a :: l).toArray = mkAppN (.app f a) l.toArray := by
  rw [EraseProof.mkAppN_toArray, EraseProof.mkAppN_toArray, List.foldl_cons]

/-- `large c = some v` tells, for a constant `c` bound to a recursor, whether its block eliminates
into every sort (`LeanLargeElim`), which decides the recursor's level arguments (`RecrLevels`);
`none` leaves the recursor untranslated. `fun _ => none` satisfies it. -/
def LargeOK (large : Name → Option Bool) : Prop :=
  ∀ c {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {os : List (List (List Nat))}, B c = some (.recr η s os) →
      ∀ v, large c = some v → (v = true ↔ LeanLargeElim (E.get η).block)

theorem LargeOK.none : LargeOK E B (fun _ => none) := fun _ _ _ _ _ _ _ h => by cases h

theorem LargeOK.of {large : Name → Option Bool} (hL : LargeOK E B large) {c : Name}
    {b : MBinding ζ} (hb : B c = some b) {ι : Metalean.IndSig}
    {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts} {os : List (List (List Nat))}
    (he : b = .recr η s os) : ∀ v, large c = some v → (v = true ↔ LeanLargeElim (E.get η).block) :=
  hL c (he ▸ hb)

variable (large : Name → Option Bool) (hL : LargeOK E B large)
include hL

mutual
/-- **Soundness of `trGen`.** -/
theorem trGen_sound : ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {e : Lean.Expr} {t : Metalean.Expr ζ lps.length n},
    trGen E B lps large Δ e = some t → TrM E B lps Γ Δ e t
  | _, _, Δ, .bvar i, t, h => .bvar (by simpa [trGen] using h)
  | _, _, Δ, .fvar x, t, h => .fvar (by simpa [trGen] using h)
  | _, _, _, .sort u, t, h => by
    simp only [trGen] at h
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .sort hl
  | _, Γ, Δ, .const c us, t, h => by
    simp only [trGen] at h
    split at h
    · rename_i b hb
      split at h
      · rename_i hs
        exact TrM.special (as := []) (as' := []) hb hs rfl (fun _ _ _ h => nomatch h)
          (trSat_sound E lps (hL.of E B hb) h)
      · exact trConst_sound E B lps h
    · cases h
  | _, Γ, Δ, .app f a, t, h => by
    simp only [trGen] at h
    split at h
    · cases h
    · rename_i a' ha
      split at h
      · have := trSpine_sound (Γ := Γ) (accL := [a]) h rfl (fun i x x' hx hx' => by
          match i, hx, hx' with
          | 0, hx, hx' => cases hx; cases hx'; exact trGen_sound ha)
        rw [mkAppN_cons_toArray] at this
        exact this
      · rename_i hs
        split at h
        · rename_i f' hf
          cases h
          exact .app (not_specialHead B (by simpa using hs)) (trGen_sound hf) (trGen_sound ha)
        · cases h
  | _, Γ, Δ, .lam x A b bi, t, h => by
    simp only [trGen] at h
    split at h
    · rename_i A' b' hA hb
      cases h
      exact .lam (trGen_sound hA) (trGen_sound hb)
    · cases h
  | _, Γ, Δ, .forallE x A b bi, t, h => by
    simp only [trGen] at h
    split at h
    · rename_i A' b' hA hb
      cases h
      exact .forallE (trGen_sound hA) (trGen_sound hb)
    · cases h
  | _, _, Δ, .mdata d e, t, h => .mdata (trGen_sound (e := e) (by simpa [trGen] using h))
  | _, _, _, .mvar _, t, h => by simp [trGen] at h
  | _, Γ, Δ, .letE x T v b nd, t, h => by
    simp only [trGen] at h
    split at h
    · rename_i T' v' hT hv
      split at h
      · rename_i b' hb
        cases h
        exact .letE (trGen_sound hT) (trGen_sound hv) (trGen_sound hb)
      · cases h
    · cases h
  | _, Γ, Δ, .lit (.natVal k), t, h => by
    simp only [trGen] at h
    obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact r.2 Γ Δ
  | _, _, _, .lit (.strVal _), t, h => by simp [trGen] at h
  | _, _, _, .proj .., t, h => by simp [trGen] at h

/-- **Soundness of `trSpine`**: with Lean arguments `accL` that translate pointwise to `acc`, the
spine `e` applied to them translates to the result. -/
theorem trSpine_sound : ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {e : Lean.Expr} {acc : List (Metalean.Expr ζ lps.length n)} {accL : List Lean.Expr}
    {t : Metalean.Expr ζ lps.length n},
    trSpine E B lps large Δ e acc = some t → accL.length = acc.length →
    (∀ (i : Nat) a a', accL[i]? = some a → acc[i]? = some a' → TrM E B lps Γ Δ a a') →
    TrM E B lps Γ Δ (mkAppN e accL.toArray) t
  | _, Γ, Δ, .app f a, acc, accL, t, h, hl, hargs => by
    simp only [trSpine] at h
    split at h
    · rename_i a' ha
      have := trSpine_sound (Γ := Γ) (accL := a :: accL) h (by simp [hl]) (fun i x x' hx hx' => by
        match i, hx, hx' with
        | 0, hx, hx' => cases hx; cases hx'; exact trGen_sound (Γ := Γ) ha
        | i + 1, hx, hx' => exact hargs i x x' hx hx')
      rwa [mkAppN_cons_toArray] at this
    · cases h
  | _, Γ, Δ, .const c us, acc, accL, t, h, hl, hargs => by
    simp only [trSpine] at h
    split at h
    · rename_i b hb
      split at h
      · rename_i hs
        exact TrM.special hb hs hl hargs (trSat_sound E lps (hL.of E B hb) h)
      · cases h
    · cases h
  | _, _, _, .bvar _, _, _, _, h, _, _ | _, _, _, .fvar _, _, _, _, h, _, _
  | _, _, _, .mvar _, _, _, _, h, _, _ | _, _, _, .sort _, _, _, _, h, _, _
  | _, _, _, .lam .., _, _, _, h, _, _ | _, _, _, .forallE .., _, _, _, h, _, _
  | _, _, _, .letE .., _, _, _, h, _, _ | _, _, _, .lit _, _, _, _, h, _, _
  | _, _, _, .mdata .., _, _, _, h, _, _ | _, _, _, .proj .., _, _, _, h, _, _ => by
    simp [trSpine] at h
end

/-- A translation exists when `trGen` returns one (`decide` on `isSome` by kernel evaluation). -/
theorem trGen_exists {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {e : Lean.Expr} (h : (trGen E B lps large Δ e).isSome = true) : ∃ t, TrM E B lps Γ Δ e t := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  exact ⟨t, trGen_sound E B lps large hL ht⟩

end EraseProof.ProgModel
