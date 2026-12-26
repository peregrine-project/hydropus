import Middle.Feat.Array.LcnfRun
import LcnfProof.Main
import LcnfProof.Sim.AdequacyProg
import LcnfProof.Sim.AdequacyGlobalsRec

/-!
# The LCNF front for programs with `Array` operations

The front theorem `LcnfProof.erase_lcnf_correct_evalDeclTD`
(`proof/LcnfProof/Main.lean`) relates the typed run of an LCNF program whose builtins are the
`Nat` operations (`progOfComps`, `natPrims63`) to the λ□ run of its translation under
`natRealizer`. Its adequacy lemmas read the fragment condition `InFragment` in two places, both to
place a component entry without LCNF code among the builtins: `globalsEnv_rec_of` (the head of
such an entry is an axiom of the translation) and `progOk_of` (`Nat.succ` is not an entry). This
file states both with `InFragmentA` (the operations of the realiser table admitted as entries
without code) and proves the front theorem for the program `progA` (the table's LCNF bodies and
the `Nat` builtins) and the realizer `RA` (`RAI`'s functions and `natRealizer`):

* `globalsEnvA_rec_of`: the translation's environment satisfies `GlobalsEnvA`;
* `progOk_ofA`: `ProgOk` under `InFragmentA`;
* `erase_lcnf_correct_arr`: **the LCNF front's correctness for programs with `Array`
  operations**: a first-order value of the typed run of `progA` is the value of the λ□ run of the
  translation under `RA`.

The proofs are those of the front theorem with the case of an entry without code split into a `Nat` builtin and an
operation of the table; the rest of the adequacy (`globals_run_rec`, `lookup_of_inv`,
`fixMember_of`, `envOk_of`, `root_of`) is used unchanged.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF
open LcnfProof (Val Prog ctorTab natTerm natBound natPrims63 builtinNames progOfComps readback
  FirstOrder Env.find?)
open LcnfProof.Sim LcnfProof.Sim.Adequacy

namespace Middle.Feat.Array

open Middle.MachineFrag

/-- `Nat.succ` is not an operation of the table. -/
theorem succ_not_ai : (aiOps.find? fun e => e.1 == ``Nat.succ).isSome = false := rfl

/-- `progOk_of` under `InFragmentA`. -/
theorem progOk_ofA {pc : PureCtx} {Γ : Ctx} (hF : Γ.F = findConst pc.decls) (hE : EnvWf pc)
    {comps : List Component} (hfrag : InFragmentA comps) :
    ProgOk Γ (progOfComps Γ.F comps) where
  ctor c np nf h := by
    simp only [progOfComps] at h
    split at h
    · cases h
    · rename_i hs
      refine ⟨by simpa using hs, ?_⟩
      split at h
      · rename_i ci hci
        cases h
        rw [hF] at hci ⊢
        obtain ⟨iv, hiv, -, -⟩ := hE.ctor _ _ hci
        exact ⟨_, _, ctorTab_of hci hiv⟩
      · cases h
  ctorOf c ind cidx np nf h hs := by
    simp only [progOfComps, show (c == ``Nat.succ) = false by simpa using hs]
    simp only [ctorTab] at h
    split at h
    · rename_i ci hci
      split at h
      · cases h; simp
      · cases h
    · cases h
  zero := by
    obtain ⟨ci, hci, -, h1, h2⟩ := hE.natZero
    simp [progOfComps, hF, hci, h1, h2]
  succDecl := by
    simp only [progOfComps]
    cases h : comps.flatten.find? (·.1 == ``Nat.succ) with
    | none => rfl
    | some p =>
      have hp := List.find?_some h
      have hm := List.mem_of_find?_eq_some h
      simp only [beq_iff_eq] at hp
      rcases hfrag p hm with (⟨-, hne, -⟩ | ⟨hb, -⟩) | ⟨ha, -⟩
      · exact absurd hp hne
      · rw [hp] at hb; simp [builtinNames] at hb
      · rw [hp, succ_not_ai] at ha; cases ha
  succPrim := rfl

/-- **`globals` with the operations of the table**: the λ□ environment of the translation
satisfies `GlobalsEnvA` (`globalsEnv_rec_of` under `InFragmentA`, with the builtin
arities of `primsA` and the named signature in agreement with the program's constructors). -/
theorem globalsEnvA_rec_of {pc : PureCtx} {Γ : Ctx} {ns : NSig} {sig : Sig} (hE : EnvWf pc)
    (hΓF : Γ.F = findConst pc.decls)
    {comps : List Component} (hfrag : InFragmentA comps) (hH : HeadsRec Γ comps)
    (hD : ∀ c, Γ.D c = (progOfComps Γ.F comps).decl? c)
    (hAr : ∀ c, Γ.Ar c = (primsA ns sig c).map (·.1))
    (hbool : indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (hdec : ∃ ind cidx, ctorTab Γ.F ``Decidable.intro = some (ind, cidx, 1, 2))
    (hC : CompsOk pc comps) (hNP : NoPure comps)
    (hinj : ∀ n m, KAll pc comps n → KAll pc comps m → toKername n = toKername m → n = m)
    (hblk : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) →
      ∀ m ∈ comps.flatten.map (·.1), mutualBlockKername iv.all ≠ toKername m)
    (hCC : CompsC (findConst pc.decls) Γ comps)
    (hres : ∀ c ∈ comps.flatten.map (·.1), c ∈ boolBuiltins →
      Γ.C ``Bool.false ∧ Γ.C ``Bool.true ∧ (c ∈ decBuiltins → Γ.C ``Decidable.intro))
    (hA : NsAgree Γ ns)
    {f : Name} {lenv main ws}
    (htr : eraseLcnfPure pc {} .base comps f = .ok (.untyped lenv (some main), ws)) :
    GlobalsEnvA Γ ns sig comps lenv := by
  obtain ⟨s, rfl, hI⟩ := globals_run_rec hE hΓF hH hD hbool hC hNP hCC htr
  have hGD : ∀ n d, GDrec Γ (comps.flatten.map (·.1)) n d → ∃ cb, d = .constantDecl cb := by
    intro n d h
    rcases h with (⟨-, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩) | ⟨_, _, rfl, _⟩ <;> exact ⟨_, rfl⟩
  have hlk : ∀ c, c ∈ comps.flatten.map (·.1) → ∃ cb, lookupConst s.gdecls (toKername c) = some cb ∧
      GDrec Γ (comps.flatten.map (·.1)) c (.constantDecl cb) :=
    fun c hc => lookup_of_inv hI hc (fun n hn h => hinj n c hn (.inl hc) h)
      (fun n iv hn => hblk n iv hn c hc) hGD
  have hHfix : ∀ c defs j, FixShape Γ (comps.flatten.map (·.1)) c defs j → Γ.H c (.fix defs j) := by
    intro c defs j hs
    obtain ⟨names, ids, hj, hFD⟩ := hs
    exact (hH c _).mpr ⟨(hFD.2.2.2.2 j c hj).1, .inr ⟨defs, j, rfl, names, ids, hj, hFD⟩⟩
  have hHc : ∀ c ∈ comps.flatten.map (·.1), Γ.H c (.const (toKername c)) :=
    fun c hc => (hH c _).mpr ⟨hc, .inl rfl⟩
  refine ⟨hD, hAr, fun c h d body hh hDc hd => ?_, fun c h hh hDn hnc hns => ?_, hdec,
    fun c h hh _ hb => hres c ((hH c h).mp hh).1 hb, hA⟩
  · obtain ⟨hc, hh'⟩ := (hH c h).mp hh
    rcases hh' with rfl | ⟨defs, j, rfl, names, ids, hj, hFD⟩
    · obtain ⟨cb, hl, hg⟩ := hlk c hc
      rcases hg with (⟨hn, -⟩ | ⟨dd, body', tb, hdd, hb', htb, hnf, hcb⟩) |
        ⟨defs, i, hcb, names, ids, hi, hFD⟩
      · rw [hDc] at hn; cases hn
      · rw [hDc] at hdd; cases hdd
        rw [hd] at hb'; cases hb'
        cases hcb
        exact .inl ⟨_, tb, _, rfl, hl, htb, lambdas_Lams _ _, hnf⟩
      · cases hcb
        obtain ⟨-, d', body', tb, nm, hd', hb', -, -, -, -, -, -, hne⟩ := hFD.2.2.2.2 i c hi
        rw [hDc] at hd'; cases hd'
        exact .inr ⟨hne, defs, i, fixMember_of hHfix hHc hFD hi hDc hd, .inr ⟨_, rfl, hl⟩⟩
    · obtain ⟨-, d', body', tb, nm, hd', hb', -, -, -, -, -, -, hne⟩ := hFD.2.2.2.2 j c hj
      rw [hDc] at hd'; cases hd'
      exact .inr ⟨hne, defs, j, fixMember_of hHfix hHc hFD hj hDc hd, .inl rfl⟩
  · obtain ⟨hc, hh'⟩ := (hH c h).mp hh
    rcases hh' with rfl | ⟨defs, j, rfl, names, ids, hj, hFD⟩
    · obtain ⟨⟨c', e⟩, hm, hce⟩ := List.mem_map.mp hc
      simp only at hce; subst hce
      have he : e = none := by rw [← decl_of_mem (F := Γ.F) hC.nodup hm, ← hD]; exact hDn
      subst he
      refine ⟨?_, rfl, ?_⟩
      · rcases hfrag _ hm with (⟨-, -, d, -, hd, -⟩ | ⟨hb, -⟩) | ⟨ha, -⟩
        · cases hd
        · exact .inl hb
        · exact .inr ha
      · obtain ⟨cb, hl, hg⟩ := hlk _ hc
        rcases hg with (⟨-, hcb⟩ | ⟨dd, _, _, hdd, _⟩) | ⟨defs, i, hcb, names, ids, hi, hFD⟩
        · cases hcb; exact hl
        · rw [hDn] at hdd; cases hdd
        · obtain ⟨-, d', -, -, -, hd', -⟩ := hFD.2.2.2.2 i c' hi
          rw [hDn] at hd'; cases hd'
    · obtain ⟨-, d', -, -, -, hd', -⟩ := hFD.2.2.2.2 j c hj
      rw [hDn] at hd'; cases hd'

/-- **The LCNF front's correctness for programs with `Array` operations**:
`erase_lcnf_correct_evalDeclTD` for the program `progA` (the operations of the realiser table as
builtins, with their LCNF bodies read off the table, before the `Nat` builtins) and the realizer
`RA` (`RAI`'s functions before `natRealizer`), under the fragment condition `InFragmentA` and a
named signature `ns` in agreement with the program's constructors. A first-order value of the
typed run of the source program is the value of the λ□ run of its translation. -/
theorem erase_lcnf_correct_arr (pc : PureCtx) (comps : List Component) (f : Name) (fuel : Nat)
    (v : Val) (ns : NSig) (sig : Sig)
    (hfrag : InFragmentA comps)
    (hfo : FirstOrder v)
    (Γ : Ctx) (hF : Γ.F = findConst pc.decls)
    (hE : EnvWf pc) (hH : HeadsRec Γ comps)
    (hbool : indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (hD : ∀ c, Γ.D c = (progOfComps Γ.F comps).decl? c)
    (hAr : ∀ c, Γ.Ar c = (primsA ns sig c).map (·.1))
    (hCs : ∀ c, Γ.C c ↔ CtorMet (findConst pc.decls) comps c)
    (hdec : ∃ ind cidx, ctorTab Γ.F ``Decidable.intro = some (ind, cidx, 1, 2))
    (hC : CompsOk pc comps) (hNP : NoPure comps)
    (hlast : ∃ pre d0, comps = pre ++ [[(f, some d0)]])
    (hnc : ∀ ci, findConst pc.decls f ≠ some (.ctorInfo ci))
    (hinj : ∀ n m, KAll pc comps n → KAll pc comps m → toKername n = toKername m → n = m)
    (hblk : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) →
      ∀ m, KAll pc comps m → mutualBlockKername iv.all ≠ toKername m)
    (hBR : ∀ c ∈ comps.flatten.map (·.1), c ∈ boolBuiltins →
      CtorMet (findConst pc.decls) comps ``Bool.false ∧
      CtorMet (findConst pc.decls) comps ``Bool.true ∧
      (c ∈ decBuiltins → CtorMet (findConst pc.decls) comps ``Decidable.intro))
    (hProp : ∀ m n iv, CompMet (findConst pc.decls) comps m n →
      findConst pc.decls n = some (.inductInfo iv) →
      Erasure.Pure.isPropFormerType ⟨pc.decls⟩ oracleFuel List.nil iv.type = .ok false)
    (hA : NsAgree Γ ns)
    (hTyped : evalDeclT Γ.F (progA ns sig Γ.F comps) fuel f = .ok v)
    (hTrans : ∃ lenv main ws,
      eraseLcnfPure pc {} .base comps f = .ok (.untyped lenv (some main), ws)) :
    ∃ lenv main ws,
      eraseLcnfPure pc {} .base comps f = .ok (.untyped lenv (some main), ws) ∧
      LBEvalPD (RA sig (findConst pc.decls)) defaultFlags lenv main
        (readback (findConst pc.decls) v) := by
  obtain ⟨lenv, main, ws, htr⟩ := hTrans
  refine ⟨lenv, main, ws, htr, ?_⟩
  have heads : HeadOk Γ := fun c h hc => hH.closed hc
  have hCC : CompsC (findConst pc.decls) Γ comps :=
    fun m d body hm hb c ci hc hmt => (hCs c).mpr ⟨ci, hc, m, d, body, hm, hb, hmt⟩
  have hres : ∀ c ∈ comps.flatten.map (·.1), c ∈ boolBuiltins →
      Γ.C ``Bool.false ∧ Γ.C ``Bool.true ∧ (c ∈ decBuiltins → Γ.C ``Decidable.intro) := by
    intro c hc hb
    obtain ⟨h1, h2, h3⟩ := hBR c hc hb
    exact ⟨(hCs _).mpr h1, (hCs _).mpr h2, fun hd => (hCs _).mpr (h3 hd)⟩
  have henv : EnvOk Γ lenv := envOk_of hF hE hbool
    (envCtor_of hE hF hH hD hbool hC hNP hCC (fun m hm n iv hn => hblk n iv hn m hm)
      (fun c hc => (hCs c).mp hc) hProp htr)
  have hglob := globalsEnvA_rec_of (sig := sig) hE hF hfrag hH hD hAr hbool hdec hC hNP hinj
    (fun n iv hn m hm => hblk n iv hn m (.inl hm)) hCC hres hA htr
  have hsim := simulation_arr hF hE hfrag hbool heads henv (progOk_ofA hF hE hfrag) hglob
  unfold evalDeclT at hTyped
  split at hTyped
  · rename_i d hd
    split at hTyped
    · rename_i body hb
      split at hTyped
      · rename_i hp
        obtain ⟨tb, htb, hmain⟩ := root_of hE hF
          (fun c hc => (hH c _).mpr ⟨hc, .inl rfl⟩) (fun c h hc => hH.closed hc) hbool hC hlast hnc
          hCC htr (RA sig Γ.F) d body hd hb hp
        have hρ : EnvRel Γ List.nil (fun _ => .box) :=
          ⟨fun x w h => by simp [Env.find?] at h, fun _ => ⟨rfl, fun _ => rfl⟩⟩
        obtain ⟨t, e, hv⟩ := (hsim fuel).1 List.nil _ body tb v hρ htb hTyped
        have := LcnfProof.V.readback hv hfo
        rw [← hF, ← this]
        exact hmain t e
      · cases hTyped; cases hfo
    · cases hTyped
  · cases hTyped

end Middle.Feat.Array
