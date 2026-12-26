import Middle.Uncurry.WfSpecDecl

/-!
# The specialization table from the source's fragment check (P3)

Every entry `(g₂, i, h)` of the table comes from a W2 body `let F := pap h []; let r := pap g₂ zs;
return r` of the source (`candOf`), possibly passed on through W1 bodies `let r := pap g' zs;
return r` (`propOf`, `closeCands`). The check of these bodies in the source gives an
object signature of `g₂` and one of `h` with a positive arity (`tab_sig`), the facts that
`declB_specC` takes for the specialized global of the entry.

Counterpart: none (CertiRocq has no check of the code generator's fragment).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.Known.Wf (decl?_wrapDs mem_wrapDs_left)
open Middle.Uncurry.Wf (PU decl?_PU inFragment_mem)

namespace Middle.Uncurry.WfC

open Middle.Uncurry Middle.M4.Uncurry

/-- The check of `let x := pap f zs; k` gives an object signature of `f` with more than
`zs.size` parameters. -/
theorem chk_pap_sig {R : RtCtx} {Pg : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} {pd : LetDecl .impure} {f : Name}
    {zs : Array (Arg .impure)} {hh : Purity.impure = Purity.impure} {k : Code .impure}
    (hv : pd.value = .pap f zs hh) (h : chkB false R Pg sl Δ rt Γ (.let pd k) = true) :
    ∃ dd, objSigB Pg f = some dd ∧ zs.size < dd.params.size ∧ chkB false R Pg sl Δ rt Γ k = true := by
  unfold chkB at h
  simp only [hv] at h
  split at h
  · rename_i dd hdd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨dd, hdd, h.1.1.1, h.2⟩
  · cases h

/-- `declB` gives the check of the body (with some self-loop name). -/
theorem declB_chk {R : RtCtx} {Pg : IProg} {d : Decl .impure} {b : Code .impure}
    (hv : d.value = .code b) (h : declB R Pg d = true) :
    ∃ sl Δ rt Γ, chkB false R Pg sl Δ rt Γ b = true := by
  unfold declB at h
  rw [hv] at h
  simp only at h
  split at h
  · simp only [Bool.and_eq_true] at h
    split at h
    · exact ⟨_, _, _, _, h.2⟩
    · exact ⟨_, _, _, _, h.2⟩
  · cases h

/-- The facts of an entry: object signatures of `rn g₂` and of `rn h`, the latter with a
positive arity. -/
def TabJ (Pg : IProg) (e : Name × Nat × Name) : Prop :=
  (∃ dd, objSigB Pg (rn e.1) = some dd) ∧ (∃ dd, objSigB Pg (rn e.2.2) = some dd ∧ 0 < dd.params.size)

section
variable {R : RtCtx} {ds : Array (Decl .impure)}
  (hfr : InFragment R (IProg.ofDeclsP (wrapDs ds)) (wrapDs ds) = true)
include hfr

theorem tabJ_cand {d : Decl .impure} (hd : d ∈ ds.toList) {e : Name × Nat × Name}
    (he : candOf d = some e) : TabJ (IProg.ofDeclsP (wrapDs ds)) e := by
  have hD := inFragment_mem hfr (mem_wrapDs_left hd)
  unfold candOf at he
  split at he
  · rename_i d₁ d₂ r hb
    split at he
    · rename_i h hs hh' g₂ zs hh hv1 hv2
      split at he
      · rename_i hs0
        split at he
        · rename_i i _
          cases he
          have hw : (wrapDecl d).value = .code (wrapC (.let d₁ (.let d₂ (.return r)))) := by
            simp [wrapDecl, hb]
          obtain ⟨sl, Δ, rt, Γ, hc⟩ := declB_chk hw hD
          simp only [wrapC] at hc
          obtain ⟨dd, hdd, hlt, hc2⟩ := chk_pap_sig (f := rn h) (zs := hs) (hh := rfl) (by simp [wrapLV, hv1]) hc
          obtain ⟨dd', hdd', -, -⟩ := chk_pap_sig (f := rn g₂) (zs := zs) (hh := rfl) (by simp [wrapLV, hv2]) hc2
          simp only [beq_iff_eq] at hs0
          exact ⟨⟨dd', hdd'⟩, ⟨dd, hdd, by omega⟩⟩
        · cases he
      · cases he
    · cases he
  · cases he

theorem tabJ_prop {e e' : Name × Nat × Name} (hj : TabJ (IProg.ofDeclsP (wrapDs ds)) e)
    (he : propOf (PU ds) e = some e') : TabJ (IProg.ofDeclsP (wrapDs ds)) e' := by
  obtain ⟨g, i, h⟩ := e
  unfold propOf at he
  simp only at he
  rw [decl?_PU] at he
  split at he
  · rename_i d hfd
    have hD := inFragment_mem hfr (mem_wrapDs_left (List.mem_of_find?_eq_some hfd))
    split at he
    · rename_i d₁ r hb
      split at he
      · rename_i g' zs hh hv1
        obtain ⟨i', -, rfl⟩ := Option.map_eq_some_iff.mp he
        have hw : (wrapDecl d).value = .code (wrapC (.let d₁ (.return r))) := by
          simp [wrapDecl, hb]
        obtain ⟨sl, Δ, rt, Γ, hc⟩ := declB_chk hw hD
        simp only [wrapC] at hc
        obtain ⟨dd, hdd, -, -⟩ := chk_pap_sig (f := rn g') (zs := zs) (hh := rfl) (by simp [wrapLV, hv1]) hc
        exact ⟨⟨dd, hdd⟩, hj.2⟩
      · cases he
    · cases he
  · cases he

theorem tabJ_close : ∀ (n : Nat) (l : List (Name × Nat × Name)),
    (∀ e ∈ l, TabJ (IProg.ofDeclsP (wrapDs ds)) e) →
    ∀ e ∈ closeCands (PU ds) n l, TabJ (IProg.ofDeclsP (wrapDs ds)) e := by
  intro n
  induction n with
  | zero => intro l hl; exact hl
  | succ n ih =>
    intro l hl
    unfold closeCands
    simp only
    split
    · exact hl
    · apply ih
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hl e he
      · simp only [List.mem_filter, List.mem_filterMap] at he
        obtain ⟨⟨e0, he0, hp⟩, -⟩ := he
        exact tabJ_prop hfr (hl e0 he0) hp

/-- **The table's facts from the source**: for each entry `(g₂, i, h)`, object signatures of
`g₂` and of `rn h` (positive arity) in the source program. -/
theorem tab_sig {e : Name × Nat × Name} (he : e ∈ stabOfP Middle.M4.PB true ds) :
    TabJ (IProg.ofDeclsP (wrapDs ds)) e := by
  simp only [stabOfP, ↓reduceIte, List.mem_filter] at he
  refine tabJ_close hfr _ _ ?_ e he.1
  intro e he'
  obtain ⟨d, hd, hc⟩ := List.mem_filterMap.mp he'
  exact tabJ_cand hfr hd hc

end

end Middle.Uncurry.WfC
