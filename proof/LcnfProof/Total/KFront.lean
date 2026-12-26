import LcnfProof.Total.TyFront
import Front.Lcnf.FrontN

/-!
# The checked front with a table of proved callee obligations

`chk` checks the body of a callee at every call site, so that the kernel evaluation of the check
of a program with many calls (for example quicksort, which calls `length`, `partition`, …) grows
with the call tree and exceeds the memory. `chk` takes a table `K` of callee obligations
(`CKey`, `Check.lean`) that it uses in place of the callee's body; each is proved once
(`keyHolds_of_chk`, one kernel evaluation of `keyChk` per key, with the table of its callees).
`fullKey P g i`: the key of `g` with its parameters that have a run-time type as typed
parameters. `hyp_of_keys`: `LcnfHyp` from the decided base
facts (`baseB`), the keys and the check of the main declaration with the table (`codeHypBK`);
`frontK` is the composite to λ□ (`lcnfFront.correct`). `frontKB` decides the base facts, a
table of keys in order and the main declaration; `lcnfFrontK` is the pass with that check, and
`lcnfFrontKN` the same pass on every kernel value (`LeanLcnfCN`, `FrontN.lean`), which covers
values with `Nat` literals.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF EraseProof.Nest
open LcnfProof LcnfProof.Keq LcnfProof.Sim LcnfProof.Checked Pipeline LcnfProof.Total
open Front.Lcnf.Ex9 (freshB fresh_top)

namespace Front.Lcnf.Check

/-- The key of `g` in the mode `i`, at the universe level `0` for each level parameter of `g`, with
the parameters whose LCNF type has a run-time type (`Nat` among them, as `nat`; a type parameter, as
`erased`) as typed parameters and no number parameters: a call site gives
the typed parameters when its arguments have these types (`tgOf`), which covers arguments that
are calls (the number parameters of `app` need number denotations). -/
def fullKey (P : Prog) (g : Name) (i : Option Nat) : CKey :=
  match P.decl? g with
  | some d => ⟨g, d.levelParams.map fun _ => .zero, i, [],
      d.params.toList.filterMap fun p => (tyOfLcnf p.type).map (p.fvarId, ·)⟩
  | none => ⟨g, [], i, [], []⟩

/-- The check of a key with the table `K` of its callees. -/
noncomputable def keyChk (p : LcnfSrc) (K : List CKey) (k : CKey) : Bool :=
  match keyQ p.toProg.σ p.toProg.progS k with
  | some q => chk p.toProg.σ p.toProg.progS p.sig p.tsig K p.chkFuel q
  | none => false

/-- The decided facts of `LcnfHyp` other than the code relation, and the signatures. -/
noncomputable def baseB (p : LcnfSrc) : Bool :=
  lcnfCheck p.toProg && ctorsWFB p.pc.decls && natOKB p.toProg.σ p.toProg.prog &&
    sigOKB p.sig p.toProg.progS freshFuel && tsigOKB p.toProg.progS p.tsig freshFuel

theorem keyHolds_of_chk {p : LcnfSrc} {K : List CKey} {k : CKey} (hb : baseB p = true)
    (hK : ∀ k ∈ K, k.Holds p.toProg.σ p.C p.toProg.progS) (h : keyChk p K k = true) :
    k.Holds p.toProg.σ p.C p.toProg.progS := by
  simp only [baseB, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨-, -⟩, hn⟩, hsig⟩, htsig⟩ := hb
  refine holds_of_keyQ fun q hq => ?_
  unfold keyChk at h
  rw [hq] at h
  exact chk_sound (succOK_of_B hn) (natOK_of_B hn) hsig htsig hK _ q h

/-- The code hypothesis of `LcnfHyp`, decided by `chk` with the table `K`. -/
noncomputable def codeHypBK (p : LcnfSrc) (K : List CKey) : Bool :=
  match p.toProg.prog.decl? p.f, p.toProg.σ.unfold? p.f with
  | some d, some (ci, e) =>
    d.params.isEmpty &&
      match d.value with
      | .code body =>
        chk p.toProg.σ p.toProg.progS p.sig p.tsig K p.chkFuel
            (.code [] RCtx.none [] (Pure.instLevels ci.levelParams [] e) body) &&
          freshB freshFuel [] body
      | _ => false
  | _, _ => false

/-- **`LcnfHyp` from the base facts, the proved keys and the check of the main declaration.** -/
theorem hyp_of_keys {p : LcnfSrc} {K : List CKey} (hb : baseB p = true)
    (hK : ∀ k ∈ K, k.Holds p.toProg.σ p.C p.toProg.progS) (h : codeHypBK p K = true) :
    LcnfHyp p.toProg := by
  simp only [baseB, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨-, hwf⟩, hn⟩, hsig⟩, htsig⟩ := hb
  refine { hdecls := fun _ => rfl
           hwf := ctorsWF_of hwf
           hN := natOK_of_B hn
           hcode := ?_ }
  unfold codeHypBK at h
  cases hd : p.toProg.prog.decl? p.f with
  | none => simp [hd] at h
  | some d =>
    cases hu : p.toProg.σ.unfold? p.f with
    | none => simp [hd, hu] at h
    | some ce =>
      obtain ⟨ci, e⟩ := ce
      simp only [hd, hu, Bool.and_eq_true] at h
      obtain ⟨hp, h⟩ := h
      cases hv : d.value with
      | extern _ => simp [hv] at h
      | code body =>
        simp only [hv, Bool.and_eq_true] at h
        exact ⟨d, body, ci, e, hd, hp, hv, hu,
          chk_sound (C := p.C) (succOK_of_B hn) (natOK_of_B hn) hsig htsig hK _ _ h.1,
          fresh_top h.2⟩

/-- **The composite with a table of proved callee obligations**: for every result of the
translation, the λ□ program evaluates to the reading of every first-order kernel value. -/
theorem frontK {p : LcnfSrc} {K : List CKey} (hb : baseB p = true)
    (hK : ∀ k ∈ K, k.Holds p.toProg.σ p.C p.toProg.progS) (h : codeHypBK p K = true)
    {q : LBoxPT.Prog} (hq : lcnfCompile p.toProg = .ok q) {v : Expr}
    (hv : SrcEval p.toProg.σ p.C (.const p.f []) v ∧ FirstOrderValue p.toProg.σ v) :
    ∃ w, LBoxPT.Eval q w ∧ w = srcErase p.toProg.σ v [] := by
  have hc : lcnfCheck p.toProg = true := by
    simp only [baseB, Bool.and_eq_true] at hb
    exact hb.1.1.1.1
  exact lcnfFront.correct (p := ⟨p.toProg, hyp_of_keys hb hK h⟩) hc hq hv

/-! ## A table for a whole program -/

/-- The keys of a list of declarations with their modes (`fullKey`). -/
def keysOf (P : Prog) (gs : List (Name × Option Nat)) : List CKey :=
  gs.map fun gi => fullKey P gi.1 gi.2

/-- Each key checks with the table of the keys before it (`keyChk`). -/
noncomputable def chainChk (p : LcnfSrc) : List CKey → List CKey → Bool
  | _, [] => true
  | K, k :: ks => keyChk p K k && chainChk p (K ++ [k]) ks

theorem chain_holds {p : LcnfSrc} (hb : baseB p = true) :
    ∀ (ks K : List CKey), (∀ k ∈ K, k.Holds p.toProg.σ p.C p.toProg.progS) →
      chainChk p K ks = true → ∀ k ∈ K ++ ks, k.Holds p.toProg.σ p.C p.toProg.progS
  | [], K, hK, _ => by simpa using hK
  | k :: ks, K, hK, h => by
    simp only [chainChk, Bool.and_eq_true] at h
    have hk := keyHolds_of_chk hb hK h.1
    have hK' : ∀ k' ∈ K ++ [k], k'.Holds p.toProg.σ p.C p.toProg.progS := by
      intro k' hk'
      rcases List.mem_append.mp hk' with hk' | hk'
      · exact hK k' hk'
      · rw [List.mem_singleton] at hk'; subst hk'; exact hk
    have := chain_holds hb ks (K ++ [k]) hK' h.2
    simpa using this

/-- The decided facts for a program with the table `keysOf … gs`: the base facts, the keys in
order, the main declaration. -/
noncomputable def frontKB (p : LcnfSrc) (gs : List (Name × Option Nat)) : Bool :=
  baseB p && chainChk p [] (keysOf p.toProg.progS gs) &&
    codeHypBK p (keysOf p.toProg.progS gs)

/-- **`LcnfHyp` for a program whose decided facts hold with a table of its declarations.** -/
theorem hyp_of_frontKB {p : LcnfSrc} {gs : List (Name × Option Nat)} (h : frontKB p gs = true) :
    LcnfHyp p.toProg := by
  simp only [frontKB, Bool.and_eq_true] at h
  obtain ⟨⟨hb, hc⟩, hm⟩ := h
  exact hyp_of_keys hb (by simpa using chain_holds hb _ [] (fun _ h => by cases h) hc) hm

/-- **The LCNF front with a table of proved callee obligations**, as a pass: the check is
`lcnfCheck` and `frontKB` with the table that `tableOf` gives for the program (computed outside
the logic; any table is sound). -/
noncomputable def lcnfFrontK (tableOf : LcnfSrc → List (Name × Option Nat)) :
    Pipeline.Pass LeanLcnfC LBoxPT where
  Err := EraseError
  compile p := lcnfCompile p.toProg
  check p := frontKB p (tableOf p)
  Rel p v w := w = srcErase p.toProg.σ v []
  correct := by
    intro p q v hk hq hv
    have hc : lcnfCheck p.toProg = true := by
      simp only [frontKB, baseB, Bool.and_eq_true] at hk
      exact hk.1.1.1.1.1.1
    exact lcnfFront.correct (p := ⟨p.toProg, hyp_of_frontKB hk⟩) hc hq hv

/-- **`lcnfFrontK` on every kernel value** (`LeanLcnfCN`: values with `Nat` literals as well),
by the proof of `lcnfFrontN`. -/
noncomputable def lcnfFrontKN (tableOf : LcnfSrc → List (Name × Option Nat)) :
    Pipeline.Pass LeanLcnfCN LBoxPT where
  Err := EraseError
  compile p := lcnfCompile p.toProg
  check p := frontKB p (tableOf p)
  Rel p v w := w = srcErase p.toProg.σ v []
  correct := by
    intro p q v hk hq hv
    have hc : lcnfCheck p.toProg = true := by
      simp only [frontKB, baseB, Bool.and_eq_true] at hk
      exact hk.1.1.1.1.1.1
    exact lcnfFrontN.correct (p := ⟨p.toProg, hyp_of_frontKB hk⟩) hc hq hv

end Front.Lcnf.Check
