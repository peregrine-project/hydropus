import NaturalModel.EraseSim3.RecFixShape
import NaturalModel.EraseSim2.TermsD

/-!
# A concrete recursor encoding and the recursor spine in the term relation

`recEnc Ep₀ Fr`: the erasure parameters of `Ep₀` with the recursor encoded as the nested β-form
over a fixpoint `Fr η s` (closed under the minors), `Ep.recr η s ms m =
(λ m₁. … (λ m_N. Fr η s (m↑N)) e_N↑ …) e₁` (`recApps`). With `Fr η s` the pipeline's `recFix`, the
recursor spine `visitRec` emits (`recLets` over the same fixpoint, without indices
and extra arguments) is related by `ORelD` to the erasure of Metalean's `recr` node
(`orelD_recSpine`), given the minors and the major premise related, the typed condition `P` on the
left major values, and `FixRel` (`fixRel_recFix`).
-/

namespace NaturalModel.EraseSim3

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
  NaturalModel.Asm

variable {ζ : Metalean.Sigs}

/-- The fixpoint of the encoding, used only when it is closed under the minors. -/
def recBody (N : Nat) (F : LBTerm) : LBTerm := if closedn N F = true then F else .box

/-- **The concrete recursor encoding.** -/
def recEnc (Ep₀ : ErParams ζ)
    (Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm) : ErParams ζ where
  cst := Ep₀.cst
  ctor := Ep₀.ctor
  recr η s ms m := recApps 0 ms (.app (recBody ms.length (Fr η s)) (lbLift ms.length 0 m))

theorem closedn_recApps (k : Nat) : ∀ (es : List LBTerm) (d : Nat) (b : LBTerm),
    (∀ e ∈ es, closedn k e = true) → closedn (k + d + es.length) b = true →
    closedn (k + d) (recApps d es b) = true
  | [], d, b, _, hb => by simpa [recApps] using hb
  | e :: es, d, b, he, hb => by
    simp only [recApps, closedn, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · have := closedn_recApps k es (d + 1) b (fun x hx => he x (List.mem_cons_of_mem _ hx))
        (by simpa [Nat.add_assoc, Nat.add_comm 1] using hb)
      simpa [Nat.add_assoc] using this
    · exact TargetLift.closedn_lbLift d e k 0 (he e List.mem_cons_self) (Nat.zero_le _)

theorem closedn_recLets (k : Nat) : ∀ (L : List (LBTerm × Erasure.RecMinor)) (d : Nat) (b : LBTerm),
    (∀ p ∈ L, closedn k p.1 = true) → closedn (k + d + L.length) b = true →
    closedn (k + d) (recLets d L b) = true
  | [], d, b, _, hb => by simpa [recLets] using hb
  | (e, mi) :: L, d, b, he, hb => by
    simp only [recLets, closedn, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · exact TargetLift.closedn_lbLift d e k 0 (he _ List.mem_cons_self) (Nat.zero_le _)
    · have := closedn_recLets k L (d + 1) b (fun x hx => he x (List.mem_cons_of_mem _ hx))
        (by simpa [Nat.add_assoc, Nat.add_comm 1] using hb)
      simpa [Nat.add_assoc] using this

theorem closedn_recBody (N : Nat) (F : LBTerm) : closedn N (recBody N F) = true := by
  unfold recBody; split
  · assumption
  · rfl

theorem recEnc_closed {Ep₀ : ErParams ζ} (hc : Ep₀.Closed)
    (Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm) :
    (recEnc Ep₀ Fr).Closed where
  cst := hc.cst
  ctor := hc.ctor
  recr η s k ms m hms hm := by
    show closedn k (recApps 0 ms _) = true
    refine closedn_recApps k ms 0 _ hms ?_
    simp only [closedn, Bool.and_eq_true, Nat.add_zero]
    refine ⟨TargetLift.closedn_mono _ _ _ (closedn_recBody _ _) (by omega), ?_⟩
    have := TargetLift.closedn_lbLift ms.length m k 0 hm (Nat.zero_le _)
    exact this

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- **The recursor spine in the term relation** (let-bound minors, without indices and extra
arguments, against `erG` of Metalean's `recr` node under `recEnc`). -/
theorem orelD_recSpine (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Ep₀ : ErParams ζ} (hc₀ : Ep₀.Closed)
    {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Metalean.Level ℓ} {l : Metalean.Level ℓ}
    {ps : Fin ι.nparams → Metalean.Expr ζ ℓ n} {ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n}
    {mins : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Metalean.Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Metalean.Expr ζ ℓ n} {maj : Metalean.Expr ζ ℓ n}
    (minsL : List LBTerm) (minors : List Erasure.RecMinor) (maj' F : LBTerm) {P : LBTerm → Prop}
    (hlen : minors.length = minsL.length)
    (hlen' : minsL.length = (List.ofFn fun t => List.ofFn fun c => erG (recEnc Ep₀ Fr) (mins t c)).flatten.length)
    (hm : ∀ (i : Nat) (a e : LBTerm), minsL[i]? = some a →
      (List.ofFn fun t => List.ofFn fun c => erG (recEnc Ep₀ Fr) (mins t c)).flatten[i]? = some e →
      closedn Δ.length a = true ∧ OR fl lenv (SD fl lenv (recEnc Ep₀ Fr) Δ) a e)
    (hmaj : ORelD fl lenv (recEnc Ep₀ Fr) Δ maj' maj)
    (hP : ∀ k σl σr, SD fl lenv (recEnc Ep₀ Fr) Δ k σl σr → ∀ v,
      LBEval fl lenv (substl σl maj') v → P v)
    (hFr : Fr η s.val = F) (hF : closedn minsL.length F = true)
    (hfix : FixRel fl lenv minsL.length P F F) :
    ORelD fl lenv (recEnc Ep₀ Fr) Δ (recLets 0 (minsL.zip minors) (.app F (lbLift minsL.length 0 maj')))
      (.recr η s ls l ps ms mins is maj) := by
  have hc := recEnc_closed hc₀ Fr
  have hzl : (minsL.zip minors).length = minsL.length := by simp [hlen]
  set es := (List.ofFn fun t => List.ofFn fun c => erG (recEnc Ep₀ Fr) (mins t c)).flatten with hes
  have her : erG (recEnc Ep₀ Fr) (.recr η s ls l ps ms mins is maj) =
      recApps 0 es (.app (recBody es.length (Fr η s.val)) (lbLift es.length 0 (erG (recEnc Ep₀ Fr) maj))) :=
    rfl
  have hbody : recBody es.length (Fr η s.val) = F := by
    rw [hFr, recBody, ← hlen', ite_eq_left hF]
  refine ⟨?_, ?_⟩
  · have hcm : ∀ a ∈ minsL, closedn Δ.length a = true := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hi' : i < es.length := by rw [← hlen']; exact hi
      exact (hm i _ es[i] (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi')).1
    have := closedn_recLets Δ.length (minsL.zip minors) 0 (.app F (lbLift minsL.length 0 maj'))
      (fun p hp => hcm _ (List.of_mem_zip hp).1) ?_
    · simpa using this
    · rw [hzl]; simp only [closedn, Bool.and_eq_true, Nat.add_zero]
      exact ⟨TargetLift.closedn_mono _ _ _ hF (by omega),
        TargetLift.closedn_lbLift minsL.length maj' Δ.length 0 hmaj.1 (Nat.zero_le _)⟩
  · rw [her, hbody, ← hlen']
    have := or_recSpine hcl hfl (SD.ok Δ) (minsL.zip minors) es (by rw [hzl, hlen'])
      (fun i a mi e h₁ h₂ => by
        have ha : minsL[i]? = some a := by
          rw [List.getElem?_zip_eq_some] at h₁; exact h₁.1
        obtain ⟨x₁, x₂⟩ := hm i a e ha h₂
        refine ⟨x₁, ?_, x₂⟩
        have hmem := List.mem_of_getElem? h₂
        rw [List.mem_flatten] at hmem
        obtain ⟨L', hL, he⟩ := hmem
        obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hL
        obtain ⟨c, rfl⟩ := List.mem_ofFn.mp he
        exact erG_closed hc _)
      (by rwa [hzl]) (by rwa [hzl]) hmaj.1 (erG_closed hc maj) hmaj.2 hP (by rwa [hzl])
    rwa [hzl] at this

end NaturalModel.EraseSim3
