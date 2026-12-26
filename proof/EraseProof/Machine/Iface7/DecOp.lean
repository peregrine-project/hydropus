import EraseProof.Machine.Trav.RGood
import EraseProof.Machine.Iface4.StateX

/-!
# `AxResOK` and `ResDeps` with `Decidable` asked only for a `Decidable`-valued operation

`AxResOK` and `ResDeps` describe the results of the realised operations in the λ□ environment. The
condition `DecDeclM` (`Decidable` is declared as in Lean) is false on programs whose closure has no
`Decidable`, so it cannot be asked of every program. The λ□ facts need `Decidable`'s constructor
only for the results of a realised operation with a `Decidable` result (`decEq`,
`decLt`, `decLe` of `Nat` and of the fixed-width types), and the λ□
environment declares such an operation as an axiom only when the closure declares it.
This module states the conditional forms:

* `DecOpIn decls`: the closure declares a realised operation with a `Decidable` result;
* `DecOpL lenv`: the λ□ environment holds such an operation as an axiom;
* `axResOK_of_partsD`, `resDeps_resD`: `AxResOK` and the first conjunct of `ResDeps` with the
  `Decidable` part asked under `DecOpL` only;
* `StateOKMX.const_src`: under `StateOKMX`, a constant the λ□ environment holds is the kername of
  a declaration of the closure (a block's entry is an inductive declaration), so `DecOpL` of a
  reachable state gives `DecOpIn` (`decOpIn_of_decOpL`);
* `decidable_of_decDeclM`: `DecDeclM` gives `Decidable`'s declaration.

Counterpart: none (MetaRocq's λ□ has no realised axioms).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Iface4

/-- **The closure declares a realised operation with a `Decidable` result**: a declaration whose
kername names an operation of `natOps` that returns a `Decidable` at some arguments of its arity.
Counterpart: none. -/
def DecOpIn (decls : List ConstantInfo) : Prop :=
  ∃ c ci op, findDecl decls c = some ci ∧ natOpOf (toKername c) = some op ∧
    ∃ xs : List Nat, xs.length = op.ar ∧ ∃ b, op.f xs = .dec b

/-- **The λ□ environment holds a realised operation with a `Decidable` result as an axiom.**
Counterpart: none. -/
def DecOpL (lenv : GlobalDeclarations) : Prop :=
  ∃ c op, lookupConst lenv c = some ⟨none⟩ ∧ natOpOf c = some op ∧
    ∃ xs : List Nat, xs.length = op.ar ∧ ∃ b, op.f xs = .dec b

/-- **`AxResOK` from the `Bool` part and the `Decidable` part under `DecOpL`**: the
`Decidable` constructor is read only at the result of an operation with a `Decidable` result.
Counterpart: none. -/
theorem axResOK_of_partsD {lenv : GlobalDeclarations}
    (hb : ∀ b : Bool, ∃ mib oib cb, lookupCtor lenv boolInd (if b then 1 else 0) =
      some (mib, oib, cb) ∧ mib.npars + cb.nargs = 0)
    (hd : DecOpL lenv →
      ∃ mib oib cb, lookupCtor lenv decInd 0 = some (mib, oib, cb) ∧ mib.npars + cb.nargs = 3) :
    LcnfProof.LBEnv.G0.N.AxResOK lenv := by
  intro c op hl hop xs hxs
  cases hf : op.f xs with
  | nat _ => trivial
  | bool b => exact hb b
  | dec b => exact ⟨hd ⟨c, op, hl, hop, xs, hxs, b, hf⟩, hb b⟩

/-- The list of a successful `mapM` in `Option` has the length of its argument. -/
theorem length_of_mapM_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → l'.length = l.length
  | [], l', h => by
    simp only [List.mapM_nil] at h
    cases h
    rfl
  | a :: l, l', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, -, bs, hbs, rfl⟩ := h
    simp [length_of_mapM_some hbs]

/-- **The first conjunct of `ResDeps` with `Decidable` asked under `DecOpL`**: a result is a
number (`enc`), a `Bool`, or a `Decidable` over a `Bool`, the last only for an operation with a
`Decidable` result. Counterpart: none. -/
theorem resDeps_resD {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
    {lenv : GlobalDeclarations} (hbd : BoolDecl σ) (hEB : ErasesInd E B σ lenv ``Bool)
    (hdd : DecOpL lenv → DecDeclM σ ∧ ErasesInd E B σ lenv ``Decidable) :
    ∀ c ar g vs r, lookupConst lenv c = some ⟨none⟩ → RNatS c = some (ar, g) → g vs = some r →
      ErasesDepsM E B σ lenv r := by
  intro c ar g vs r hl hc hg
  obtain ⟨op, hop, -, rfl⟩ := LcnfProof.LBEnv.G0.N.RNatS_inv hc
  unfold gS at hg
  split at hg
  · rename_i hlen
    obtain ⟨xs, hxs, rfl⟩ := Option.map_eq_some_iff.1 hg
    cases hf : op.f xs with
    | nat n => exact Machine.deps_enc n
    | bool b => exact .construct hbd.1 hEB (by simp)
    | dec b =>
      obtain ⟨hdd', hED⟩ :=
        hdd ⟨c, op, hl, hop, xs, by rw [length_of_mapM_some hxs, hlen], b, hf⟩
      exact .app (.app (.app (.construct hdd'.1 hED (by simp)) .box)
        (.construct hbd.1 hEB (by simp))) .box
  · cases hg

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}

/-- **A constant of the λ□ environment of a `StateOKMX` state is a declaration of the closure**:
the entry `lookupConst` finds belongs to a registered constant (an inductive block's entry is an
inductive declaration, which a constant lookup does not return). Counterpart: none. -/
theorem StateOKMX.const_src {st : ErasureState} (hok : StateOKMX E B σ st) {kn : Kername}
    {cb : ConstantBody} (hl : lookupConst st.gdecls kn = some cb) :
    ∃ c ci, kn = toKername c ∧ findDecl σ.decls c = some ci := by
  have hf := hl
  unfold lookupConst at hf
  split at hf
  · rename_i k cb' hfind
    cases hf
    have hmem := List.mem_of_find?_eq_some hfind
    have hk : (k == kn) = true := by simpa using List.find?_some hfind
    rcases hok.entries _ hmem with ⟨c, hc⟩ | ⟨T, r, hT, hname⟩
    · obtain ⟨hkc, ci, -, hci, -⟩ := hok.registered c _ hc
      have hk' := StateLemmas.kername_eq_of_beq hk
      simp only at hk' hkc
      exact ⟨c, ci, by rw [← hk', hkc], hci⟩
    · obtain ⟨hid, ⟨iv, hiv, hall⟩, -⟩ := hok.inductives T r hT
      unfold IndIdOf at hid
      rw [hiv] at hid
      obtain ⟨j, hj, hjr⟩ := Option.map_eq_some_iff.1 hid
      have hjv : iv.all[j]? = some T := by
        obtain ⟨hlt, heq, -⟩ := List.idxOf?_eq_some_iff.mp hj
        rw [List.getElem?_eq_getElem hlt]
        simpa using heq
      obtain ⟨-, mib, ob, -, hli, -⟩ := hall j T hjv
      have hk' := StateLemmas.kername_eq_of_beq hk
      simp only at hk' hname
      unfold lookupInd at hli
      rw [← hjr] at hname
      simp only at hname
      rw [hname, hk', hfind] at hli
      cases hli
  · cases hf

/-- **`DecOpL` of a `StateOKMX` state gives `DecOpIn` of the closure.** Counterpart: none. -/
theorem decOpIn_of_decOpL {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {st : ErasureState} (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
    (h : DecOpL st.gdecls) : DecOpIn decls := by
  obtain ⟨kn, op, hl, hop, hx⟩ := h
  obtain ⟨c, ci, rfl, hci⟩ := StateOKMX.const_src hok hl
  exact ⟨c, ci, op, hci, hop, hx⟩

end

/-- **`Decidable`'s declaration from `DecDeclM`**: its `IndIdOf` is defined.
Counterpart: none. -/
theorem decidable_of_decDeclM {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    (hdd : DecDeclM (evalEnvOf view cfg decls)) :
    ∃ iv, findDecl decls ``Decidable = some (.inductInfo iv) := by
  obtain ⟨h, -⟩ := hdd
  unfold IndIdOf at h
  split at h
  · rename_i iv hiv
    exact ⟨iv, hiv⟩
  · cases h

end EraseProof.Machine.Iface7
