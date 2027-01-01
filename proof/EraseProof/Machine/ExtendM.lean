import EraseProof.Machine.Main
import EraseProof.Relation.Extend
import EraseProof.FixBlockFacts

/-!
# Weakening of the environment for the erasure relation `ErasesM`

`ErasesM.extend`: an erasure at the evaluation environment of a dependency-closed
sub-environment `decls` of the program is one at the program's. The `.machine` rules read
`casesOn?` (`casesNat`), the recursor's declaration (`natRec`) and nothing else of `σ`; the limb
split of a big literal mentions `Nat.add` and `Nat.shiftLeft`, which the hypothesis `hnat` puts in
`decls` (the closure of the `.machine` eraser adds them, `natMachineDeps`).

Counterpart: `erases_extends` (`MR E/ESubstitution.v:73`), weakening of the global environment.
-/

open Lean Erasure EraseProof
open Pipeline.Spec
open EraseProof.Extend

namespace EraseProof.Machine

/-- Moving the relation from a dependency-closed sub-environment to the program (the final
theorem's last step): the relation reads, about the constants of the term and of the compiled
pre-definitions of `decls` that are not recognized `casesOn` (the bodies of `ErasesM.constFix`),
only what `decls` and `P` agree on. Reference: `erases_extends` (`MR E/ESubstitution.v:73`),
weakening of the global environment. -/
theorem ErasesM.extend {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
    {decls P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {tb : LBTerm}
    (hsub : SubEnv decls P) (hcl : DepClosed decls)
    (hpcl : ∀ ci ∈ decls, ∀ pre, preDef? view cfg ci = some pre →
      (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone →
      ConstsIn (fun c => (findDecl decls c).isSome) pre)
    (hnat : (findDecl decls ``Nat.add).isSome ∧ (findDecl decls ``Nat.shiftLeft).isSome)
    (hc : ConstsIn (fun c => (findDecl decls c).isSome) e)
    (h : ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ e tb) :
    ErasesM E B lps (evalEnvOf view cfg P) Γ Δ e tb := by
  have mem : ∀ {l : List Lean.Expr} {i : Nat} {x : Lean.Expr}, l[i]? = some x → x ∈ l :=
    fun h => List.mem_of_getElem? h
  refine ErasesM.rec
    (motive_1 := fun Γ Δ e tb _ => ConstsIn (fun c => (findDecl decls c).isSome) e →
      ErasesM E B lps (evalEnvOf view cfg P) Γ Δ e tb)
    (motive_2 := fun Γ Δ k e br _ => ConstsIn (fun c => (findDecl decls c).isSome) e →
      ErasesAltM E B lps (evalEnvOf view cfg P) Γ Δ k e br)
    ?bvar ?fvar ?lam ?letE ?app ?const ?fixVar ?constFix ?ctor ?cases ?casesReduced ?eta ?proj
    ?litSmall ?litBig ?litVal ?natZero ?natSucc ?casesNat ?natRec ?quotMk ?quotLift ?recLet ?recFix ?mdata ?box ?done ?alam ?intro h hc
  case bvar => intros; exact .bvar
  case fvar => intros; exact .fvar
  case lam => intro _ _ _ _ _ _ _ _ _ hA hAt _ ih hC; exact .lam hA hAt (ih hC.2)
  case letE =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv hvt _ _ ihv ihb hC
    exact .letE hv hvt (ihv hC.2.1) (ihb hC.2.2)
  case app =>
    intro _ _ _ _ _ _ _ hns _ _ ihf iha hC
    exact .app (fun hs => hns (specialSpine_of_agree hsub hcl hC.1 hs)) (ihf hC.1) (iha hC.2)
  case const =>
    intro c _ _ _ _ hat hsa hnr hC
    refine .const ?_ ?_ fun rv hrv => hnr rv ?_
    · exact (isAtom_agree (a := axiomatized view cfg) hsub hcl hC).symm.trans hat
    · exact (specialArity_agree (a := axiomatized view cfg) hsub hcl hC).symm.trans hsa
    · exact (findDecl_agree hsub hC).trans hrv
  case fixVar =>
    intro c _ _ _ _ _ _ hat hTr hF hC
    exact .fixVar ((isAtom_agree (a := axiomatized view cfg) hsub hcl hC).symm.trans hat) hTr hF
  case constFix =>
    intro c ci pre _ _ _ _ _ _ _ hci hdef hcas hat hax hpre hB hi hn _ hcl' hfv ih hC
    refine .constFix (findDecl_sub hsub hci) hdef
      ((casesOn?_agree hsub hcl hC _ _).symm.trans hcas)
      ((isAtom_agree (a := axiomatized view cfg) hsub hcl hC).symm.trans hat) hax hpre
      (hB.sub fun c' ci' h' => ?_) hi hn (fun m' hm' => ih m' hm' (ConstsIn_instLevels ?_)) hcl' hfv
    · have hC' : (findDecl decls c').isSome := by
        rw [show findDecl decls c' = some ci' from h']; rfl
      exact ⟨findDecl_sub hsub h', fun h => (casesOn?_agree hsub hcl hC' _ _).symm.trans h,
        fun h => (isAtom_agree (a := axiomatized view cfg) hsub hcl hC').symm.trans h, id, fun _ => id⟩
    · obtain ⟨ci', hci', hpre', -⟩ := hB.decl m' hm'
      refine hpcl ci' (findDecl_eq_some hci').1 m'.pre hpre' ?_
      rw [(findDecl_eq_some hci').2]
      refine Option.isNone_iff_eq_none.2 ?_
      rcases hB.multi with h1 | h1
      · obtain ⟨m₀, rfl⟩ := List.length_eq_one_iff.1 h1
        rw [List.mem_singleton.1 hm', ← List.mem_singleton.1 (List.mem_of_getElem? hi), hn]
        exact hcas
      · exact (h1 m' hm').2.1
  case ctor =>
    intro _ _ _ _ _ _ _ as _ hcv hnN hnp hid hle hlen _ ih hC
    have has := (ConstsIn_mkAppN.1 hC).2
    exact .ctor (findDecl_sub hsub hcv) hnN hnp (IndIdOf_sub hsub hid) hle hlen
      fun i a a' ha ha' => ih i a a' ha ha' (has a (mem ha))
  case cases =>
    intro c iv _ _ _ _ _ _ _ pre alts extra _ _ hco hnN hnr hss hid hpre halts _ hbrs hcf _ hlex _
      ihm iha ihe hC
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hC
    have hco' : (evalEnvOf view cfg P).casesOn? c = some iv :=
      (casesOn?_agree hsub hcl hcD _ _).symm.trans hco
    refine .cases hco' hnN hnr hss (IndIdOf_sub hsub hid) hpre halts (ihm (has _ (by simp))) hbrs
      (fun i cn h => ?_) (fun i cn alt br k h1 h2 h3 h4 => ?_) hlex
      (fun i a a' ha ha' => ihe i a a' ha ha' (has a (by simp [mem ha])))
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hcf i cn h)
      exact (ctorFields_sub (a := axiomatized view cfg) hsub hk).symm ▸ rfl
    · obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 (hcf i cn h1)
      have := (ctorFields_sub hsub hk').symm.trans h4
      cases this
      exact iha i cn alt br k h1 h2 h3 hk' (has alt (by simp [mem h2]))
  case casesReduced =>
    intro c iv _ _ _ _ _ alt _ _ _ _ extra _ hco hfe hcs hcv hidx hpre _ hlex _ iha ihe hC
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hC
    have hco' : (evalEnvOf view cfg P).casesOn? c = some iv :=
      (casesOn?_agree hsub hcl hcD _ _).symm.trans hco
    exact .casesReduced hco' hfe hcs (findDecl_sub hsub hcv) hidx hpre (iha (has alt (by simp)))
      hlex fun i a a' ha ha' => ihe i a a' ha ha' (has a (by simp [mem ha]))
  case eta =>
    intro _ _ _ _ _ _ _ _ heta _ ih hC
    obtain ⟨heta', hC'⟩ := etaSpine?_sub hsub hcl heta hC
    exact .eta heta' (ih hC')
  case proj =>
    intro _ _ _ _ _ _ _ _ _ hss hid hS hsort _ ih hC
    exact .proj hss (IndIdOf_sub hsub hid) (findDecl_sub hsub hS) hsort (ih hC.2)
  case litSmall => intros; exact .litSmall ‹_›
  case litBig =>
    intro _ _ _ _ _ hk _ ih _
    exact .litBig hk (ih (by simp [natLimbSplit, mkApp2, ConstsIn, hnat.1, hnat.2]))
  case litVal => intros; exact .litVal
  case natZero => intros; exact .natZero
  case natSucc => intro _ _ _ _ _ _ _ ih hC; exact .natSucc (ih hC.2)
  case casesNat =>
    intros; rename_i hco hnat' _ _ _ hlex _ ihd ihz ihs ihe hC
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hC
    have hco' : (evalEnvOf view cfg P).casesOn? _ = some _ :=
      (casesOn?_agree hsub hcl hcD _ _).symm.trans hco
    exact .casesNat hco' hnat' (ihd (has _ (by simp))) (ihz (has _ (by simp))) (ihs (has _ (by simp)))
      hlex fun i a a' ha ha' => ihe i a a' ha ha' (has a (by simp [mem ha]))
  case natRec =>
    intro _ _ _ _ _ _ as _ hcr hall hlen _ ih hC
    have has := (ConstsIn_mkAppN.1 hC).2
    exact .natRec (findDecl_sub hsub hcr) hall hlen
      fun i a a' ha ha' => ih i a a' ha ha' (has a (mem ha))
  case quotMk =>
    intros; rename_i hcq hk _ hlex _ iha ihe hC
    obtain ⟨-, has⟩ := ConstsIn_mkAppN.1 hC
    exact .quotMk (findDecl_sub hsub hcq) hk (iha (has _ (by simp))) hlex
      fun i a a' ha ha' => ihe i a a' ha ha' (has a (by simp [mem ha]))
  case quotLift =>
    intros; rename_i hcq hk _ _ hlex _ ihf ihq ihe hC
    obtain ⟨-, has⟩ := ConstsIn_mkAppN.1 hC
    exact .quotLift (findDecl_sub hsub hcq) hk (ihf (has _ (by simp))) (ihq (has _ (by simp)))
      hlex fun i a a' ha ha' => ihe i a a' ha ha' (has a (by simp [mem ha]))
  case recLet =>
    intros; rename_i hcr hnN hF hps hms hmins his hlm _ hli _ _ hle _ ihmin ihis ihmaj ihext hC
    obtain ⟨-, has⟩ := ConstsIn_mkAppN.1 hC
    exact .recLet (findDecl_sub hsub hcr) hnN (RecFixOf.sub hsub hF) hps hms hmins his hlm
      (fun i x x' h1 h2 => ihmin i x x' h1 h2 (has x (by simp [mem h1]))) hli
      (fun i x x' h1 h2 => ihis i x x' h1 h2 (has x (by simp [mem h1])))
      (ihmaj (has _ (by simp))) hle
      (fun i x x' h1 h2 => ihext i x x' h1 h2 (has x (by simp [mem h1])))
  case recFix =>
    intros; rename_i hcr hnN hF hps hms hmins his hlw _ hws hli _ _ hle _ ihmin ihis ihmaj ihext hC
    obtain ⟨-, has⟩ := ConstsIn_mkAppN.1 hC
    exact .recFix (findDecl_sub hsub hcr) hnN (RecFixOf.sub hsub hF) hps hms hmins his hlw
      (fun i x x' h1 h2 => ihmin i x x' h1 h2 (has x (by simp [mem h1]))) hws hli
      (fun i x x' h1 h2 => ihis i x x' h1 h2 (has x (by simp [mem h1])))
      (ihmaj (has _ (by simp))) hle
      (fun i x x' h1 h2 => ihext i x x' h1 h2 (has x (by simp [mem h1])))
  case mdata => intro _ _ _ _ _ _ _ ih hC; exact .mdata (ih hC)
  case box => intro _ _ _ _ hb _; exact .box hb
  case done => intro _ _ _ _ _ _ ih hC; exact .done (ih hC)
  case alam => intro _ _ _ _ _ _ _ _ _ _ _ hA hAt _ ih hC; exact .lam hA hAt (ih hC.2)
  case intro =>
    intro _ _ _ _ _ _ _ _ _ _ _ he hty _ ih hC
    exact .intro he hty (ih ⟨ConstsIn_lift hC, trivial⟩)

end EraseProof.Machine
