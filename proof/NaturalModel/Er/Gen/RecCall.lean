import NaturalModel.Er.Gen.RecBlock
import NaturalModel.Er.Gen.WalkCases

/-!
# The recursive calls of the fixpoint of a recursor

In the branch of a constructor the fixpoint of a recursor calls itself at the recursive fields. `recCall_dc`: these calls
are at smaller arguments (`subT_field`, `dcG_recr`). `recCall_er`: a call is an erasure of the induction hypothesis.
The block has no indices, and the recursive field is no function.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.Struct3 NaturalModel.E4

variable {ζ : Sigs} {E : Env ζ}

section call

variable {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
  {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
  {ms : Fin ι.nsorts → Expr ζ 0 n} {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}

/-- Weakening from the context of a fixpoint to the branch of the constructor `c` of its member of the sort `s`. -/
def recWk (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Subst ζ 0 n (n + (ι.nindices s + 1) + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields) :=
  fun v => wkF s c ((Expr.var v).wkN (ι.nindices s + 1))

theorem recWk_subst (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (e : Expr ζ 0 n) :
    e.subst (recWk s c) = wkF s c (e.wkN (ι.nindices s + 1)) := by
  unfold recWk
  rw [wkF_subst (fun v => (Expr.var v).wkN _), subst_wkN (fun v => .var v)]
  congr 2
  exact Expr.subst_id e

theorem wkF_ind {n : Nat} {s t : Fin ι.nsorts} {c : Fin (ι.nctors s)} (ps : Fin ι.nparams → Expr ζ 0 n)
    (is : Fin (ι.nindices t) → Expr ζ 0 n) :
    wkF s c (.ind η t ls ps is) = .ind η t ls (fun p => wkF s c (ps p)) fun i => wkF s c (is i) := by
  rw [wkF_eq]
  show Expr.ind η t ls (fun p => (ps p).subst _) (fun i => (is i).subst _) = _
  simp only [← wkF_eq]

/-- The context of the branch. -/
abbrev brTele (E : Env ζ) (Γ : Ctx ζ 0 0 n) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0)
    (ps : Fin ι.nparams → Expr ζ 0 n) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Ctx ζ 0 0 (n + (ι.nindices s + 1) + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields) :=
  Γ ++ recTele E η ls ps s ++ ((E.get η).block.ctors s c).fieldTele η ls (fun p => (ps p).wkN (ι.nindices s + 1))

theorem RecArgs.hpsR (h : RecArgs E Γ η ls l ps ms mins) (s : Fin ι.nsorts) (p : Fin ι.nparams) :
    E[Γ ++ recTele E η ls ps s] ⊢ (ps p).wkN (ι.nindices s + 1) :
      (E.get η).block.paramType ls (fun p => (ps p).wkN (ι.nindices s + 1)) p := by
  have := (h.hps p).wkN (k := ι.nindices s + 1) (Δ := recTele E η ls ps s)
  rwa [Inductive.paramType_wkN] at this

theorem RecArgs.br_ok (hE : EnvWF E) (h : RecArgs E Γ η ls l ps ms mins) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    E[brTele E Γ η ls ps s c] ⊢ ok :=
  TeleWF.appendCtxWF (((hE.entryWF η).block.ctors s c).fieldTele rfl (h.vars hE s).1 (h.hpsR s)) (h.vars hE s).1

theorem RecArgs.wk (hE : EnvWF E) (h : RecArgs E Γ η ls l ps ms mins) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    SubstWF E Γ (brTele E Γ η ls ps s c) (recWk s c) := fun v => by
  rw [recWk_subst]
  exact wk2_typed ((h.ctx.var v).wkN)

/-- The recursive field of the branch, at the sort of its type. -/
theorem RecArgs.field (hE : EnvWF E) (h : RecArgs E Γ η ls l ps ms mins) (hni : ∀ t, ι.nindices t = 0)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (j : Fin (ι.ctors s c).nrecFields)
    (har : (ι.ctors s c).recursiveArity j = 0) {t : Fin ι.nsorts} (ht : t = (ι.ctors s c).recursiveTarget j)
    (is : Fin (ι.nindices t) → Expr ζ 0 _) :
    E[brTele E Γ η ls ps s c] ⊢ (ι.ctors s c).fieldRecursive j :
      .ind η t ls (fun p => (ps p).subst (recWk s c)) is := by
  have hB : InductiveWF E (E.get η).block := (hE.entryWF η).block
  have hf := (hB.ctors s c).fieldRecursive (η := η) (ls := ls) j (h.vars hE s).1 (h.hpsR s)
  subst ht
  obtain ⟨is', e⟩ := (((E.get η).block.ctors s c).recursive j).instantiatedType_of_arity_eq_zero har η ls
    ((ι.ctors s c).fieldParams fun p => (ps p).wkN (ι.nindices s + 1))
    (Fin.append ((ι.ctors s c).fieldParams fun p => (ps p).wkN (ι.nindices s + 1)) (ι.ctors s c).fieldOrdinary)
  have hp : (fun p => (ps p).subst (recWk s c)) = (ι.ctors s c).fieldParams fun p => (ps p).wkN (ι.nindices s + 1) := by
    funext p; rw [recWk_subst]; rfl
  rw [hp, show is = is' from funext fun i => absurd i.isLt (by have := hni ((ι.ctors s c).recursiveTarget j); omega), ← e]
  exact hf

/-- **A recursive call is at smaller arguments.** -/
theorem recCall_dc (hE : EnvWF E) (h : RecArgs E Γ η ls l ps ms mins) (hni : ∀ t, ι.nindices t = 0)
    (hd : ∀ (t : Fin ι.nsorts) l', E[Γ ++ recTele E η ls ps t] ⊢ .ind η t ls (fun p => (ps p).wkN (ι.nindices t + 1))
      (fun i => .var (Fin.natAdd n i.castSucc)) : .sort l' → l'.eval ν0 ≠ 0)
    (so : Nat → Fin ι.nsorts) (i t' N : Nat) (c : Fin (ι.nctors (so i))) (j : Fin (ι.ctors (so i) c).nrecFields)
    (har : (ι.ctors (so i) c).recursiveArity j = 0) (ht : so t' = (ι.ctors (so i) c).recursiveTarget j)
    (G : Guards ζ _) (is' : Fin (ι.nindices (so t')) → Expr ζ 0 _) :
    DcG E (brTele E Γ η ls ps (so i) c)
      ((wkF (so i) c (.var (Fin.natAdd n (Fin.last (ι.nindices (so i))))),
        fieldNode η (so i) c ls fun p => (ps p).wkN (ι.nindices (so i) + 1)) ::
        (indexGuards E η (so i) c ls (fun p => (ps p).wkN (ι.nindices (so i) + 1))
          (fun x => .var (Fin.natAdd n x.castSucc)) ++ G))
      ⟨.str (recLab E Γ η ls ps so), t', N, List.ofFn (recWk (so i) c), i,
        List.ofFn fun a => wkF (so i) c (.var (Fin.natAdd n a))⟩
      (List.ofFn (ixMaj is' ((ι.ctors (so i) c).fieldRecursive j))) := by
  have hB : InductiveWF E (E.get η).block := (hE.entryWF η).block
  obtain ⟨hokR, hiR, hmR⟩ := h.vars hE (so i)
  have hokD := h.br_ok hE (so i) c
  have hp : (fun p => (ps p).subst (recWk (so i) c)) = fun p => wkF (so i) c ((ps p).wkN (ι.nindices (so i) + 1)) :=
    funext fun p => recWk_subst _ _ _
  have ecur : (fun a => wkF (so i) c (.var (Fin.natAdd n a)) : Fin (ι.nindices (so i) + 1) → Expr ζ 0 _) =
      ixMaj (fun x => wkF (so i) c (.var (Fin.natAdd n x.castSucc)))
        (wkF (so i) c (.var (Fin.natAdd n (Fin.last (ι.nindices (so i)))))) := by
    funext a
    refine Fin.lastCases ?_ (fun a => ?_) a
    · exact (Fin.snoc_last (α := fun _ => Expr ζ 0 _) _ _).symm
    · exact (Fin.snoc_castSucc (α := fun _ => Expr ζ 0 _) (wkF (so i) c (.var (Fin.natAdd n (Fin.last (ι.nindices (so i))))))
        (fun x => wkF (so i) c (.var (Fin.natAdd n x.castSucc))) a).symm
  rw [ecur]
  refine dcG_recr hE h so (h.wk hE (so i) c) t' i N
    (fun x => absurd x.isLt (by have := hni (so t'); omega)) (h.field hE hni (so i) c j har ht is')
    (fun x => absurd x.isLt (by have := hni (so i); omega)) ?_ ?_
  · rw [hp]; exact wkF_ind (c := c) .. ▸ wk2_typed hmR
  · -- the smaller element, by the general theorem at the identity
    have hfo := fun x => (hB.ctors (so i) c).fieldOrdinary (η := η) (ls := ls) x (h.hpsR (so i))
    have hpp := fun p => CtorWF.fieldParams ((E.get η).block.ctors (so i) c) p (h.hpsR (so i))
    have hσ : SubstWF E (((E.get η).block.params ++ ((E.get η).block.ctors (so i) c).ordinaryTele){ls})
        (brTele E Γ η ls ps (so i) c) (Fin.append (fun q => (wkF (so i) c ((ps q).wkN (ι.nindices (so i) + 1))).subst Subst.id)
          fun x => ((ι.ctors (so i) c).fieldOrdinary x).subst Subst.id) := by
      simp only [Expr.subst_id]
      exact fun v => Ctor.forall_ordinarySubst (motive := fun e₁ _ T => E[brTele E Γ η ls ps (so i) c] ⊢ e₁ ≡ e₁ : T)
        (ps₂ := (ι.ctors (so i) c).fieldParams fun p => (ps p).wkN (ι.nindices (so i) + 1))
        (fds₂ := (ι.ctors (so i) c).fieldOrdinary) le_rfl hpp hfo v
    have key := subT_field (G := G) (Δ := brTele E Γ η ls ps (so i) c) (τ := Subst.id) hE hokR c hmR (hd (so i))
      (SubstWF.id hokD) j (fun a => absurd a.isLt (by omega)) (substWF_tele0 har hσ)
    rw [apps0 har] at key
    simp only [Expr.subst_id, Prod.mk.eta, List.map_id'] at key
    rw [hp]
    have epair : ∀ {t₁ t₂ : Fin ι.nsorts} (_ : t₁ = t₂) (is₁ : Fin (ι.nindices t₁) → Expr ζ 0
        (n + (ι.nindices (so i) + 1) + (ι.ctors (so i) c).nfields + (ι.ctors (so i) c).nrecFields)) (is₂),
        (⟨t₁, is₁⟩ : Σ s : Fin ι.nsorts, Fin (ι.nindices s) → Expr ζ 0 _) = ⟨t₂, is₂⟩ := by
      intro t₁ t₂ e is₁ is₂
      subst e
      congr 1
      funext x
      exact absurd x.isLt (by have := hni t₁; omega)
    rw [epair ht is' _]
    exact key

end call

end NaturalModel.E4.Gen
