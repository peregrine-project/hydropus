import LcnfProof.KlSim.Rec

/-!
# Blocks of mutually recursive declarations

The kernel front erases a block of mutually recursive definitions to constants `kn_j` whose bodies
are `fix defs j` (one fixpoint per member, the whole block `defs` in each); the LCNF front to
declarations `g_j` that call each other by name. As for one declaration (`Rec.lean`), a call is
simulated by unfolding on both sides, by induction on the finite approximations of the block
(`apxDefs defs l`, NaturalModel's `Unwind`, with `UnwindP.simP` for any principal arguments):

* `MemOK`: the hypotheses on member `j`: its constant, its LCNF declaration, and its body with the
  recursive references replaced by the free variables `r_i` of the members
  (`substl (rsT ms) fd.body`), opened at the parameters and related to the code by `ECode` with the
  calls `C` and the recursive calls `(r_i, g_i)`.
* `callOK_apxB`: for every level `l`, a call of member `j` of the approximation of level `l` is
  simulated (induction on `l`; the free variables `r_i` are bound to the members of level `l`).
* `callOK_fixB`, `callOK_constB`: a call of the fixpoint, of the constant.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.KlSim
open EraseProof NaturalModel.Unwind UnwindP

variable {T : Tab} {C : List (LBTerm × Name × Bool × List Bool)}

/-- A member of a block: the kernel constant, the LCNF declaration, the flags of the result and of
the parameters, and the free variable of its recursive references. -/
structure BMem where
  kn : Kername
  g : Name
  b : Bool
  nb : List Bool
  r : FVarId

/-- The call of a member by its constant. -/
def BMem.call (m : BMem) : LBTerm × Name × Bool × List Bool := (.const m.kn, m.g, m.b, m.nb)

/-- The call of a member by its recursive reference. -/
def BMem.rcall (m : BMem) : LBTerm × Name × Bool × List Bool := (.fvar m.r, m.g, m.b, m.nb)

/-- The recursive references, in the order of `fixSubst`. -/
def rsT (ms : List BMem) : List LBTerm := (ms.map fun m => LBTerm.fvar m.r).reverse

/-- The hypotheses on member `j` of the block `defs`. -/
def MemOK (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (defs : List (@FixDef LBTerm))
    (ms : List BMem) (j : Nat) (m : BMem) : Prop :=
  ∃ (fd : @FixDef LBTerm) (d : Decl .pure) (body : Code .pure) (ns : List BinderName) (B1 : LBTerm),
    defs[j]? = some fd ∧
    (∃ cb, lookupConst T.lenv m.kn = some cb ∧ cb.cst_body = some (.fix defs j)) ∧
    fd.principalArgIdx < m.nb.length ∧ 0 < m.nb.length ∧ T.P.ctor? m.g = none ∧
    T.P.decl? m.g = some d ∧ d.value = .code body ∧ (declParams d).length = m.nb.length ∧
    (declParams d).Nodup ∧ (∀ p ∈ declParams d, ∀ m' ∈ ms, p ≠ m'.r) ∧
    substl (rsT ms) fd.body = lams ns B1 ∧ ns.length = m.nb.length ∧
    ECode { T with ty := T.tyd m.g } (C ++ ms.map BMem.rcall) m.b (declParams d) (natPs (declParams d) m.nb) List.nil
      (substl ((declParams d).map .fvar).reverse B1) body

/-- The hypotheses on a block. -/
structure RecBlock (T : Tab) (C : List (LBTerm × Name × Bool × List Bool))
    (defs : List (@FixDef LBTerm)) (ms : List BMem) : Prop where
  hlen : ms.length = defs.length
  hcl : closednD defs.length defs = true
  hnf : ∀ d ∈ defs, ∀ x, hasFVar x d.body = false
  hlnf : LenvNoFV T.lenv
  hrnd : (ms.map (·.r)).Nodup
  hCnf : ∀ e ∈ C, ∀ x, hasFVar x e.1 = false
  hC : ∀ e ∈ C, CallOK T e.1 e.2.1 e.2.2.1 e.2.2.2
  hm : ∀ j m, ms[j]? = some m → MemOK T C defs ms j m

section
variable {defs : List (@FixDef LBTerm)} {ms : List BMem}

theorem RecBlock.uhyps (H : RecBlock T C defs ms) : UHypsP defaultFlags T.lenv defs where
  guarded := rfl
  noBlock := rfl
  closed := H.hcl
  noHole := fun d hd k => hge_of_noFVar k _ (H.hnf d hd)
  lenvNoHole := fun kn cb b h1 h2 k => hge_of_noFVar k b (H.hlnf kn cb b h1 h2)

/-- The members of level `l` for the recursive references. -/
def thetaL (defs : List (@FixDef LBTerm)) (ms : List BMem) (l : Nat) : List (FVarId × LBTerm) :=
  ((ms.map (·.r)).zip ((List.range ms.length).map fun i => LBTerm.fix (apxDefs defs l) i)).reverse
    ++ List.nil

theorem thetaL_find (H : RecBlock T C defs ms) (l : Nat) {i : Nat} {m : BMem}
    (hi : ms[i]? = some m) : tfind (thetaL defs ms l) m.r = some (.fix (apxDefs defs l) i) := by
  have hil : i < ms.length := by
    rcases Nat.lt_or_ge i ms.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hi; cases hi
  have hl : (ms.map (·.r)).length = ((List.range ms.length).map fun i =>
      LBTerm.fix (apxDefs defs l) i).length := by simp
  have e := afind_zip_rev (List.nil) H.hrnd hl i (by simpa using hil)
  have em : (ms.map (·.r))[i]'(by simpa using hil) = m.r := by
    rw [List.getElem_map]
    rw [List.getElem?_eq_getElem hil] at hi
    cases hi; rfl
  rw [em] at e
  rw [tfind_eq, thetaL, e]
  simp

theorem closed_fix_apxB (H : RecBlock T C defs ms) (l i : Nat) :
    closedn 0 (.fix (apxDefs defs l) i) = true := by
  have := closed_apxDefs H.hcl l
  simpa [closedn] using this

theorem closedS_thetaL (H : RecBlock T C defs ms) (l : Nat) : ClosedS (thetaL defs ms l) := by
  intro y u hy
  rw [tfind_eq, thetaL] at hy
  simp only [afind, Option.map_eq_some_iff] at hy
  obtain ⟨⟨y', u'⟩, hf, rfl⟩ := hy
  have hm := List.mem_of_find?_eq_some hf
  simp only [List.append_nil, List.mem_reverse] at hm
  have hm2 := (List.of_mem_zip hm).2
  simp only [List.mem_map, List.mem_range] at hm2
  obtain ⟨k, -, hk⟩ := hm2
  rw [← hk]
  exact closed_fix_apxB H l k

theorem fsub_lams (θ : List (FVarId × LBTerm)) : ∀ (ns : List BinderName) (b : LBTerm),
    fsub θ (lams ns b) = lams ns (fsub θ b)
  | [], _ => rfl
  | na :: ns, b => by
    show LBTerm.lambda na (fsub θ (lams ns b)) = _
    rw [fsub_lams θ ns b]; rfl

theorem hasFVar_lams (x : FVarId) : ∀ (ns : List BinderName) (b : LBTerm),
    hasFVar x (lams ns b) = hasFVar x b
  | [], _ => rfl
  | _ :: ns, b => by simp only [lams, hasFVar]; exact hasFVar_lams x ns b

theorem hasFVar_substl (x : FVarId) : ∀ (ts : List LBTerm) (b : LBTerm),
    (∀ t ∈ ts, hasFVar x t = false) → hasFVar x b = false → hasFVar x (substl ts b) = false
  | [], _, _, hb => hb
  | t :: ts, b, ht, hb => by
    show hasFVar x (substl ts (csubst t 0 b)) = false
    exact hasFVar_substl x ts _ (fun u hu => ht u (List.mem_cons_of_mem _ hu))
      (EraseProof.TargetLift.hasFVar_csubst x (ht t List.mem_cons_self) b 0 hb)

/-- The recursive references bound to level `l` are the members of level `l`. -/
theorem fsub_rsT (H : RecBlock T C defs ms) (l : Nat) :
    (rsT ms).map (fsub (thetaL defs ms l)) = fixSubst (apxDefs defs l) := by
  unfold rsT fixSubst
  rw [List.map_reverse, List.map_reverse, length_apxDefs, ← H.hlen]
  congr 1
  rw [List.map_map]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hil : i < ms.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, Function.comp]
  have hi : ms[i]? = some ms[i] := List.getElem?_eq_getElem hil
  exact fsub_fvar_of (thetaL_find H l hi)

theorem fsub_body (H : RecBlock T C defs ms) (l : Nat) {j : Nat} {fd : @FixDef LBTerm}
    (hd : defs[j]? = some fd) :
    fsub (thetaL defs ms l) (substl (rsT ms) fd.body) = substl (fixSubst (apxDefs defs l)) fd.body := by
  rw [fsub_eq, fmap_substl (closedS_fsubF (closedS_thetaL H l)), ← fsub_eq,
    fsub_noFV (H.hnf fd (List.mem_of_getElem? hd))]
  congr 1
  simpa [fsub_eq] using fsub_rsT H l

/-- Level `0` diverges. -/
theorem callOK_apx0B (hN : NatOK T) {j : Nat} {m : BMem} {fd : @FixDef LBTerm}
    (hd : defs[j]? = some fd) (hpr : fd.principalArgIdx < m.nb.length) :
    CallOK T (.fix (apxDefs defs 0) j) m.g m.b m.nb := by
  intro ρ us args as ws v hargs hrel hal hnat hev
  have hva := valArgs_of_rel hN hrel
  have hcu : cunfoldFix (apxDefs defs 0) j =
      some (fd.principalArgIdx, .lambda .anon omegaT) := by
    simp only [cunfoldFix, apxDefs, List.getElem?_map, hd, Option.map_some]
    rw [substl_closed0 _ _ rfl]
  have h0 := fix_apps_inv hcu as (by rw [hal]; exact hpr) hva v hev
  obtain ⟨a, as', rfl⟩ : ∃ a as', as = a :: as' := by
    cases as with
    | nil => simp at hal; omega
    | cons a as' => exact ⟨a, as', rfl⟩
  obtain ⟨r1, h1⟩ := mkApps_head_eval (T := T) as' (h := .app (.lambda .anon omegaT) a) h0
  have h3 := beta_inv (hva a List.mem_cons_self).2 h1
  simp only [csubst, omegaT] at h3
  exact (omega_stuck h3).elim

/-- **The approximations of a block.** For every level `l`, a call of member `j` of the
approximation of level `l` is simulated by the member's code. -/
theorem callOK_apxB (hN : NatOK T) (H : RecBlock T C defs ms) :
    ∀ l j m, ms[j]? = some m → CallOK T (.fix (apxDefs defs l) j) m.g m.b m.nb
  | 0, j, m, hj => by
    obtain ⟨fd, d, body, ns, B1, hd, -, hpr, -⟩ := H.hm j m hj
    exact callOK_apx0B hN hd hpr
  | l + 1, j, m, hj => by
    have ih := callOK_apxB hN H l
    obtain ⟨fd, d, body, ns, B1, hd, -, hpr, hpos, hcg, hdecl, hv, hlen, hnd, hpr', hB, hns, hE⟩ :=
      H.hm j m hj
    have hcu := cunfold_apxP H.uhyps (j := j) (d := fd) (l := l) hd
    rw [← fsub_body H l hd, hB, fsub_lams] at hcu
    have hθ := closedS_thetaL H l
    have hfrB : ∀ p ∈ declParams d, hasFVar p B1 = false := by
      intro p hp
      have : hasFVar p (substl (rsT ms) fd.body) = false := by
        refine hasFVar_substl p _ _ (fun t ht => ?_) (H.hnf fd (List.mem_of_getElem? hd) p)
        simp only [rsT, List.mem_reverse, List.mem_map] at ht
        obtain ⟨m', hm', rfl⟩ := ht
        simp only [hasFVar]
        cases hb : (p == m'.r)
        · rfl
        · exact absurd ((fv_beq_iff p m'.r).mp hb) (hpr' p hp m' hm')
      rwa [hB, hasFVar_lams] at this
    refine callOK_of_body hN (θr := thetaL defs ms l) hcg hdecl hv hlen hpos hnd hθ
      (fun as r' hal hva hev => ?_) hE (fun e he x hx => ?_) (fun e he => ?_)
    · have h1 := fix_apps_inv hcu as (by rw [hal]; exact hpr) hva r' hev
      have h2 := beta_lams (T := T) as ns _ r' (by rw [hal, hns]) hva h1
      have hfs : as.all (closedn 0) = true := by
        simp only [List.all_eq_true]; exact fun x hx => (hva x hx).1
      rw [fsub_fields hθ hnd (by rw [hlen, hal]) hfs hfrB]
      exact h2
    · rcases List.mem_append.mp he with he | he
      · exact H.hCnf e he x
      · simp only [List.mem_map] at he
        obtain ⟨m', hm', rfl⟩ := he
        simp only [BMem.rcall, hasFVar]
        cases hb : (x == m'.r)
        · rfl
        · exact absurd ((fv_beq_iff x m'.r).mp hb) (hpr' x hx m' hm')
    · rcases List.mem_append.mp he with he | he
      · rw [fsub_noFV (H.hCnf e he)]; exact H.hC e he
      · simp only [List.mem_map] at he
        obtain ⟨m', hm', rfl⟩ := he
        obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hm'
        have hi' : ms[i]? = some m' := by rw [List.getElem?_eq_getElem hi, e]
        simp only [BMem.rcall]
        rw [fsub_fvar_of (thetaL_find H l hi')]
        exact ih i m' hi'

theorem hge_holeAppsJ {j u : Nat} {as : List LBTerm} (has : ∀ a ∈ as, ∀ x, hasFVar x a = false) :
    hge (0 + u) (mkApps (holeV j u) as) = true := by
  rw [hge_mkApps]
  simp only [hge, holeV, holeOf?_holeName, Nat.zero_add, le_refl, decide_true, Bool.true_and,
    List.all_eq_true]
  exact fun a ha => hge_of_noFVar u a (has a ha)

theorem fill_holeAppsJ (G : Nat → Nat → LBTerm) {j u : Nat} {as : List LBTerm}
    (has : ∀ a ∈ as, ∀ x, hasFVar x a = false) :
    fill G (mkApps (holeV j u) as) = mkApps (G j u) as := by
  rw [fill_mkApps]
  congr 1
  rw [List.map_congr_left (g := id) fun a ha => fill_noHole G a fun k => hge_of_noFVar k a (has a ha),
    List.map_id]

/-- **A call of member `j` of the block.** -/
theorem callOK_fixB (hN : NatOK T) (H : RecBlock T C defs ms) {j : Nat} {m : BMem}
    (hj : ms[j]? = some m) : CallOK T (.fix defs j) m.g m.b m.nb := by
  intro ρ us args as ws v hargs hrel hal hnat hev hsa
  have has : ∀ a ∈ as, ∀ x, hasFVar x a = false := by
    intro a ha x
    have := VRelEL.noFV hrel x
    simp only [List.any_eq_false] at this
    simpa using this a ha
  obtain ⟨u, hs⟩ := simP H.uhyps hev
  obtain ⟨S', -, e, ev⟩ := hs 0 (mkApps (holeV j u) as) (hge_holeAppsJ has)
    (by rw [fill_holeAppsJ _ has]; rfl)
  rw [fill_holeAppsJ _ has] at ev
  obtain ⟨n, w, h1, h2, h3, h4⟩ :=
    callOK_apxB hN H u j m hj ρ us args as ws _ hargs hrel hal hnat ev hsa
  have e2 : fill (fixG defs) S' = fill (apxG defs) S' :=
    fill_eq_of_dataV (fixVal_apxG _) (fixVal_fixG _) h2.dataV
  rw [← e, e2]
  exact ⟨n, w, h1, h2, h3, h4⟩

/-- **A call of the constant of member `j`.** -/
theorem callOK_constB (hN : NatOK T) (H : RecBlock T C defs ms) {j : Nat} {m : BMem}
    (hj : ms[j]? = some m) : CallOK T (.const m.kn) m.g m.b m.nb := by
  intro ρ us args as ws v hargs hrel hal hnat hev
  obtain ⟨fd, d, body, ns, B1, hd, ⟨cb, hl, hb⟩, -⟩ := H.hm j m hj
  exact callOK_fixB hN H hj ρ us args as ws v hargs hrel hal hnat
    (mkApps_congr (T := T) (fun r hr => const_inv hl hb hr) as v hev)

/-- **Every member of the block.** -/
theorem callOK_block (hN : NatOK T) (H : RecBlock T C defs ms) :
    ∀ m ∈ ms, CallOK T (.const m.kn) m.g m.b m.nb := by
  intro m hm
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hm
  exact callOK_constB hN H (j := i) (by rw [List.getElem?_eq_getElem hi, e])

end

end LcnfProof.KlSim
