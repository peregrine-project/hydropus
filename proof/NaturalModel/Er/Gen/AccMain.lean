import NaturalModel.Er.Gen.AccRun
import EraseProof.Core.StepsB
import EraseProof.BErase.EraseEq

/-!
# A successful run of the eraser on a program of the class is accepted

**`accept_of_erase`**: if the program `e` is in the class (`InClass`, a computation on the source) and the shipped functions
`collectDeps` and `erasePure` have an answer, then `acceptAll` accepts this answer. So the value theorem follows from the run
alone: **`value_of_erase`**. The setting is `structural := .kernel`.

The induction over the traversal is `visit_ok` (`AccVisit`). Here are the facts on the declarations that it reads
(`setting_of`), and the assembly.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Env Sigs Head Defeq)
open EraseProof.StateLemmas (kername_beq_self)
open EraseProof.CollectSpec (closureStep_spec recognize_iff collectDeps_ok exprConsts_ok)
open EraseProof.Test.NVL (nSig mN)
open NaturalModel.Struct3 NaturalModel.Struct3.Anon NaturalModel.Struct3.EmitDefK

universe u

/-! ## The declarations of a run -/

/-- The closure of the fragment test has declarations of the view. -/
theorem closure_view {view : EnvView} {cfg : ErasureConfig} :
    ∀ {f : Nat} {todo : List Name} {acc : List ConstantInfo} {cases : List Name} {skip : Bool} {res : List ConstantInfo × List Name},
      closure view cfg f todo acc cases skip = .ok res → (∀ ci ∈ acc, view.find? ci.name = some ci) →
      ∀ ci ∈ res.1, view.find? ci.name = some ci
  | 0, todo, acc, cases, skip, res, h, hacc => by
    rw [closure] at h
    obtain ⟨todo', -, h⟩ := OracleWhnf.ok_of_bind h
    split at h
    · cases h; exact hacc
    · cases h
  | f + 1, todo, acc, cases, skip, res, h, hacc => by
    rw [closure] at h
    obtain ⟨todo', -, h⟩ := OracleWhnf.ok_of_bind h
    cases todo' with
    | nil => cases h; exact hacc
    | cons n todo'' =>
      dsimp only at h
      cases hf : view.find? n with
      | none => rw [hf] at h; cases h
      | some ci =>
        rw [hf] at h
        dsimp only at h
        by_cases hname : (ci.name != n) = true
        · rw [ite_eq_left hname] at h; cases h
        rw [ite_eq_right hname] at h
        have hn : ci.name = n := by simpa using hname
        obtain ⟨⟨ns, ro⟩, hcs, h⟩ := OracleWhnf.ok_of_bind h
        have hacc' : ∀ cj ∈ ci :: acc, view.find? cj.name = some cj := by
          intro cj hcj
          rcases List.mem_cons.1 hcj with rfl | hcj
          · rw [hn]; exact hf
          · exact hacc cj hcj
        cases ro with
        | none => exact closure_view h hacc'
        | some r =>
          dsimp only at h
          split at h
          · exact closure_view h hacc'
          · obtain ⟨tys, -, h⟩ := OracleWhnf.ok_of_bind h
            refine closure_view h fun cj hcj => ?_
            rcases List.mem_cons.1 hcj with rfl | hcj
            · -- the recursor that belongs to a match or to an inductive type
              have hcs' := (CollectSub.closureStep_cases hcs).resolve_right fun ⟨_, h0, _⟩ => nomatch h0
              obtain ⟨-, -, -, hd, -, hi, -, hk⟩ := closureStep_spec hcs'
              rcases (hk _ rfl).2 with ⟨d, rfl⟩ | ⟨iv, rfl⟩
              · rcases hd d rfl with ⟨-, h1, -⟩ | ⟨I, R, ctors, h1, -, h2, -⟩
                · cases h1
                · cases h2
                  obtain ⟨T, -, -, h3, -⟩ := recognize_iff.1 h1
                  obtain ⟨h4, h5⟩ := CollectSub.viewFind_eq h3
                  rw [h5]; exact h4
              · obtain ⟨-, h3, -⟩ := (hi iv rfl).2 _ rfl
                obtain ⟨h4, h5⟩ := CollectSub.viewFind_eq h3
                rw [h5]; exact h4
            · exact hacc' cj hcj

theorem collectDeps_view {view : EnvView} {cfg : ErasureConfig} {e : Expr} {decls : List ConstantInfo}
    (h : collectDeps view cfg e = .ok decls) : ∀ ci ∈ decls, view.find? ci.name = some ci := by
  obtain ⟨cs, cases, skip, -, h, -⟩ := collectDeps_ok h
  exact closure_view h fun _ hci => nomatch hci

theorem modelDecl_same {ci : ConstantInfo} (h : sameInModel ci = true) : modelDecl ci = ci := by
  cases ci with
  | quotInfo q => cases h
  | axiomInfo a =>
    have hn : ¬ (a.name == ``Quot.sound) = true := by simpa [sameInModel] using h
    exact ite_eq_right hn
  | defnInfo d =>
    unfold sameInModel at h
    rw [Bool.and_eq_true] at h
    have h1 : d.all = d.name :: .nil := by simpa using h.1
    have h2 : quotTy? d.type d.value = none := by simpa using h.2
    unfold modelDecl noBlock
    dsimp only
    rw [h2, ← h1]
  | thmInfo d =>
    have : d.all = d.name :: .nil := by simpa [sameInModel] using h
    unfold modelDecl noBlock
    dsimp only
    rw [← this]
  | opaqueInfo d =>
    have : d.all = d.name :: .nil := by simpa [sameInModel] using h
    unfold modelDecl noBlock
    dsimp only
    rw [← this]
  | _ => rfl

/-- **The declarations of a run in the class are those of the program.** -/
theorem subEnv_of {view : EnvView} {cfg : ErasureConfig} {P decls : List ConstantInfo} {e : Expr} (hP : FromView view P)
    (hd : collectDeps view cfg e = .ok decls) (hsame : ∀ ci ∈ decls, sameInModel ci = true)
    (hin : ∀ ci ∈ decls, (findDecl P ci.name).isSome = true) : SubEnv decls P := by
  intro ci hci
  obtain ⟨ci', h1⟩ := Option.isSome_iff_exists.1 (hin ci hci)
  obtain ⟨h2, h3⟩ := findDecl_eq_some h1
  obtain ⟨ci₀, h4, h5⟩ := hP ci' h2
  rw [h3, collectDeps_view hd ci hci] at h4
  cases h4
  rw [h1, h5, modelDecl_same (hsame ci hci)]

theorem declsIn_eq {P decls : List ConstantInfo} (h : SubEnv decls P) : declsIn P decls = decls := by
  unfold declsIn
  have : ∀ l : List ConstantInfo, (∀ ci ∈ l, findDecl P ci.name = some ci) → l.filterMap (fun ci => findDecl P ci.name) = l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons ci l ih =>
      intro hl
      rw [List.filterMap_cons, hl ci List.mem_cons_self]
      dsimp only
      rw [ih fun ci hci => hl ci (List.mem_cons_of_mem _ hci)]
  exact this decls h

/-! ## The facts that the induction reads -/

/-- Without pre-definitions a set is closed if the values of its definitions are in it. -/
theorem scoped_kernel {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} (hk : cfg.structural = .kernel)
    {own : Name → Prop} {mem : List Name}
    (h : ∀ c d, own c → findConst decls c = some (.defnInfo d) → ConstsIn own d.value) : Scoped decls view cfg ⟨own, mem⟩ := by
  intro c d hc hd
  rw [valOf_none (preDef?_kernel hk _), blockOf_none (preDef?_kernel hk _)]
  exact ⟨h c d hc hd, nofun⟩

theorem natCtors_of {decls : List ConstantInfo} (h : natCtorsB decls = true) : Steps.NatCtorNames decls := by
  unfold natCtorsB at h
  rw [Bool.and_eq_true] at h
  refine ⟨fun cv hcv => ?_, fun cv hcv => ?_⟩
  · have h1 := h.1
    rw [show findConst decls ``Nat.zero = _ from hcv] at h1
    simpa [and_assoc] using h1
  · have h1 := h.2
    rw [show findConst decls ``Nat.succ = _ from hcv] at h1
    simpa [and_assoc] using h1

section setting

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {P decls : List ConstantInfo} (henv : ProgEnv P ζ E B) (hE : EnvWF E)
  (hsub : SubEnv decls P)
include henv hsub

theorem findP {c : Name} {ci : ConstantInfo} (h : findConst decls c = some ci) : findDecl P c = some ci :=
  Extend.findDecl_sub hsub h

include hE in
/-- The types and the values of the declarations are closed. -/
theorem closedDecls_of : ClosedDecls decls := by
  intro ci hci x hx
  have hm := (findDecl_eq_some (hsub ci hci)).1
  have hval : ∀ v, ci.value? (allowOpaque := true) = some v → IsThm ci = false → FVarsIn (fun _ => False) v := by
    intro v hv ht
    obtain ⟨_, _, htr, -⟩ := Steps.ProgEnv.value_typed henv hE hm hv ht
    exact AbsFV.FVarsIn.mono (fun _ h => by simp [MLCtx.findF] at h) htr.fvarsIn
  rcases hx with (rfl | ⟨d, rfl, rfl, -⟩ | ⟨o, rfl, rfl⟩) | ⟨d, rfl, rfl⟩
  · obtain ⟨_, _, _, _, hT⟩ := AbsFV.ProgEnv.typeTr henv ci hm
    exact AbsFV.FVarsIn.mono (fun _ h => by simp [MLCtx.findF] at h) hT.fvarsIn
  · exact hval _ rfl rfl
  · exact hval _ rfl rfl
  · exact hval _ rfl rfl

/-- **A definition has a scope without it**: the declarations after it in the program. -/
theorem scope_of {c : Name} {d : DefinitionVal} (h : findConst decls c = some (.defnInfo d)) :
    ∃ Sc : Name → Prop, (∀ c' d', Sc c' → findConst decls c' = some (.defnInfo d') → ConstsIn Sc d'.value) ∧
      ConstsIn Sc d.value ∧ ¬ Sc c := by
  have hnd := ProgEnv.fresh henv
  obtain ⟨hm, hn⟩ := findDecl_eq_some (findP henv hsub h)
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hm
  refine ⟨(· ∈ post.map (·.name)), ?_, Steps.ProgEnv.value_suffix henv rfl rfl pre post hsplit, fun hc => ?_⟩
  · intro c' d' hc' hd'
    obtain ⟨cd, hcd, hn'⟩ := List.mem_map.1 hc'
    obtain ⟨hmP, hnP⟩ := findDecl_eq_some (findP henv hsub hd')
    have heq : cd = .defnInfo d' := List.inj_on_of_nodup_map hnd
      (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hcd)) hmP (hn'.trans hnP.symm)
    subst heq
    obtain ⟨post₁, post₂, hpost⟩ := List.append_of_mem hcd
    have := Steps.ProgEnv.value_suffix (ci := .defnInfo d') henv rfl rfl (pre ++ .defnInfo d :: post₁) post₂
      (by rw [hsplit, hpost]; simp)
    refine NonRec.ConstsIn_mono (fun x hx => ?_) this
    rw [hpost, List.map_append]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
  · rw [hsplit, List.map_append, List.map_cons] at hnd
    have := (List.nodup_append.1 hnd).2.1
    rw [List.nodup_cons, hn] at this
    exact this.1 hc

include hE in
/-- **What the induction reads of the declarations, from the environment of the program and the class.** -/
theorem setting_of {view : EnvView} {cfg : ErasureConfig} {e : Expr} {S : List At} (hd : collectDeps view cfg e = .ok decls)
    (hone : ∀ d, ConstantInfo.defnInfo d ∈ decls → d.all = d.name :: .nil)
    (h1 : cfg.nat = .peano) (h2 : cfg.structural = .kernel) (h3 : cfg.extern = .preferLogical)
    (h4 : ∃ iv, findConst decls ``Nat = some (.inductInfo iv)) (h5 : natCtorsB decls = true)
    (h6 : ∀ c p, (c, p) ∈ S → ∃ d as, findConst decls c = some (.defnInfo d) ∧ p.length = d.levelParams.length ∧
      srcOK (sAt decls d.levelParams p) travFuel true .nil 0 d.value = .ok as ∧ InS decls S as) : Setting decls S view cfg where
  nat := h1
  ext := h3
  irr := let ⟨iv, h⟩ := h4; Steps.collectDeps_irr hd iv ⟨_, (findDecl_eq_some h).1, rfl⟩
  inj := let ⟨_, _, _, _, _, _, h, _⟩ := collectDeps_ok hd; CollectSpec.KernameInj.of_findCollision h
  bn := let ⟨_, _, _, _, _, _, _, h⟩ := collectDeps_ok hd; CollectSpec.BlockNamesInj.of_findBlockCollision h
  closed := closedDecls_of henv hE hsub
  natInd := h4
  natCtors := natCtors_of h5
  all := by
    intro T iv hT
    obtain ⟨k1, k2, k3⟩ := RegisterInd.ProgEnv.ind_all henv (findP henv hsub hT)
    refine ⟨k1, k2, fun n hn iv' hiv' => ?_⟩
    obtain ⟨iv'', k4, k5⟩ := k3 n hn
    rw [findP henv hsub hiv'] at k4
    cases k4; exact k5
  ctor := by
    intro T iv hT k c cv hk hcv
    have hTP := findP henv hsub hT
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 hk
    obtain ⟨ι, η, s, hB, hp, -, hlen⟩ := ProgEnv.lookup_ind henv hTP
    obtain ⟨cv', k1, k2, -, k3, k4, k5⟩ := SimInd.ind_ctor henv hB hTP ⟨k, hlen ▸ hlt⟩
    dsimp only at k1
    rw [hk] at k1
    have hn : c = cv'.name := by simpa using k1
    rw [← hn, findP henv hsub hcv] at k2
    cases k2
    exact ⟨k5, k3.trans hp.symm, k4⟩
  ctorOf := by
    intro c cv iv hcv hiv
    obtain ⟨ι, η, s, k, o, hB, hc, -, -, -, hI⟩ := ProgEnv.lookup_ctor henv (findP henv hsub hcv)
    obtain ⟨cv', k1, k2, -, -, k3, k4⟩ := SimInd.ind_ctor henv hI (findP henv hsub hiv) k
    -- a constructor of the model has one name
    have : cv'.name = c := by
      obtain ⟨ι', η', s', k', o', hB', hc', -, -, -, hI'⟩ := ProgEnv.lookup_ctor henv k2
      rw [k3, hI] at hI'
      cases hI'
      obtain rfl : k = k' := Fin.ext (k4.symm.trans hc')
      exact ProgEnv.ctor_inj henv hB' hB
    rw [hc, k1, this]
  single := by
    intro c d hd' _
    exact hone d (findDecl_eq_some hd').1
  block := by
    intro c d e _ hp
    rw [preDef?_kernel h2] at hp; cases hp
  valFV := by
    intro c d hd'
    rw [valOf_none (preDef?_kernel h2 _)]
    exact closedDecls_of henv hE hsub (.defnInfo d) (findDecl_eq_some hd').1 d.value (.inr ⟨d, rfl, rfl⟩)
  scope := by
    intro c d hd'
    obtain ⟨own, k1, k2, k3⟩ := scope_of henv hsub hd'
    rw [blockOf_none (preDef?_kernel h2 _)]
    refine ⟨own, scoped_kernel h2 k1, k3, fun m dm hm hdm => ?_⟩
    obtain rfl := hm.resolve_right List.not_mem_nil
    rw [hd'] at hdm; cases hdm
    rw [valOf_none (preDef?_kernel h2 _)]
    exact ⟨k3, NonRec.ConstsIn_mono (fun _ h => .inl h) k2⟩
  src := by
    intro c p hcp
    obtain ⟨d, as, k1, k2, k3, k4⟩ := h6 c p hcp
    refine ⟨d, as, k1, k2, ?_, k4, fun m hm => ?_⟩
    · rw [valOf_none (preDef?_kernel h2 _)]; exact k3
    · rw [blockOf_none (preDef?_kernel h2 _)] at hm; cases hm

end setting

/-! ## The theorem -/

/-- Without pre-definitions the entries are those of the values. -/
theorem srcS_kernel {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} (hk : cfg.structural = .kernel) (e : Expr) :
    srcSV view cfg decls e = srcS decls e := by
  unfold srcSV srcS
  rw [show valOf view cfg = (·.value) from funext fun d => valOf_none (preDef?_kernel hk _),
    show blockOf view cfg = fun _ => .nil from funext fun d => blockOf_none (preDef?_kernel hk _)]

/-- `Nat` is declared at the end of a run that keeps it. -/
theorem RunOK.nat {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {e : Expr} {S₀ : List At}
    {st : ErasureState} {tb : LBTerm} (R : RunOK decls view cfg e S₀ st tb) (hnat : (``Nat, .nil) ∈ S₀) {iv : InductiveVal}
    (hiv : findConst decls ``Nat = some (.inductInfo iv)) (hc : Src.ind (sAt decls .nil .nil) iv false = .ok ()) :
    natId? decls st.gdecls = some (WCtx.iid iv) := by
  have hdecl : (WCtx.mk decls st.gdecls .nil .nil .nil none).declB iv false = true := by
    rcases R.reg _ hnat with h | h
    · obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.1 h
      exact (R.inv.iidEq hr' hiv).2.2 st.gdecls (.refl _) false hc
    · obtain ⟨kn, hkn⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨-, d, b, hd, -⟩ := R.inv.cst _ kn hkn
      rw [hiv] at hd; cases hd
  unfold natId?
  rw [hiv]
  dsimp only
  rw [ite_eq_left hdecl]

/-- **The checks on the emitted program**, for a run whose declarations are those of the program. -/
theorem acceptNat_of {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {P decls : List ConstantInfo} (henv : ProgEnv P ζ E B)
    (hE : EnvWF E) (hsub : SubEnv decls P) {view : EnvView} {cfg : ErasureConfig} {e : Expr}
    (h1 : cfg.nat = .peano) (h2 : cfg.structural = .kernel) (h3 : cfg.extern = .preferLogical)
    (hc : constructsOK decls e = .ok ()) (hd : collectDeps view cfg e = .ok decls) {lenv : GlobalDeclarations} {tb : LBTerm}
    {inl : List Kername} (hr : erasePure view cfg decls e = .ok (.untyped lenv (some tb), inl)) :
    ∃ i, natId? decls lenv = some i ∧ acceptNat decls lenv (srcS' decls e) .nil e tb i = true := by
  -- the class
  unfold constructsOK at hc
  split at hc
  · cases hc
  rename_i hf
  have hone : ∀ d, ConstantInfo.defnInfo d ∈ decls → d.all = d.name :: .nil := fun d hd' => by
    have h : sameInModel (.defnInfo d) = true := by simpa using List.find?_eq_none.1 hf _ hd'
    unfold sameInModel at h
    rw [Bool.and_eq_true] at h
    simpa using h.1
  obtain ⟨S, hS, hc⟩ := bind_ok hc
  obtain ⟨u1, hnat, hc⟩ := bind_ok hc
  have hnat : (``Nat, .nil) ∈ S := by simpa using need_ok hnat
  obtain ⟨u2, hct, hc⟩ := bind_ok hc
  have hct := need_ok hct
  split at hc
  case h_2 => cases hc
  rename_i iv hiv
  have hSf : srcS' decls e = keptS decls S := by unfold srcS' keptS; rw [hS]
  rw [hSf]
  rw [← srcS_kernel (view := view) h2] at hS
  have hSet : Setting decls (keptS decls S) view cfg := by
    refine setting_of henv hE hsub hd hone h1 h2 h3 ⟨iv, hiv⟩ hct fun c p hcp => ?_
    obtain ⟨d, as, h5, h6, h7, h8, -⟩ := src_of_close hS (fun _ m hm => by
      rw [blockOf_none (preDef?_kernel h2 _)] at hm; cases hm) c p hcp
    rw [valOf_none (preDef?_kernel h2 _)] at h7
    exact ⟨d, as, h5, h6, h7, h8⟩
  obtain ⟨st', rfl, R⟩ := run_ok hS hSet hd hr
  have hid := R.nat hnat hiv hc
  refine ⟨_, hid, ?_⟩
  unfold acceptNat
  rw [hid]
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, by simp [iidB]⟩, ?_⟩
  · -- the declared bodies are closed
    unfold lenvClosedB mapLenvA
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨⟨kn, d⟩, hx', rfl⟩ := List.mem_map.1 hx
    cases d with
    | inductiveDecl m => rfl
    | constantDecl cb =>
      obtain ⟨o⟩ := cb
      cases o with
      | none => rfl
      | some b =>
        obtain ⟨h5, h6⟩ := R.inv.bodies kn b hx'
        show (closedn 0 (an b) && noFV (an b)) = true
        rw [closedn_an, h5, noFV_an_of b h6]; rfl
  · unfold checkProg
    rw [Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨d, b, hd', hb, -, hp⟩ := R.body ha
      have hw := hp a.2 ha
      have hbo : bodyOf? st'.gdecls (toKername a.1) = some b := by unfold bodyOf?; rw [hb]
      have hval : checkValAt decls st'.gdecls (keptS decls S) a = true := by
        obtain ⟨d', as, h5, h6, -⟩ := hSet.src a.1 a.2 ha
        rw [hd'] at h5; cases h5
        unfold checkValAt
        rw [hd', hbo]
        dsimp only
        rw [h6, beq_self_eq_true, Bool.true_and]
        exact hw (preDef?_kernel h2 _) _ (.refl _)
      unfold checkAt
      split
      · rw [hval, Bool.or_true]
      · exact hval
    · exact R.acc st'.gdecls (.refl _)

/-- What the class says. -/
theorem inClass_ok {k : Nat} {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {e : Expr}
    {decls : List ConstantInfo} (hc : InClass k P view cfg e) (hd : collectDeps view cfg e = .ok decls) :
    cfg.nat = .peano ∧ cfg.structural = .kernel ∧ cfg.extern = .preferLogical ∧ constructsOK decls e = .ok () ∧
      (∀ ci ∈ decls, (findDecl P ci.name).isSome = true) ∧ srcTyped k P e = true := by
  unfold InClass inClass at hc
  obtain ⟨_, h1, hc⟩ := bind_ok hc
  obtain ⟨_, h2, hc⟩ := bind_ok hc
  obtain ⟨_, h3, hc⟩ := bind_ok hc
  rw [hd] at hc
  obtain ⟨_, h4, hc⟩ := bind_ok hc
  obtain ⟨_, h5, hc⟩ := bind_ok hc
  have h1 := need_ok h1
  have h2 := need_ok h2
  have h3 := need_ok h3
  refine ⟨?_, ?_, ?_, h4, List.all_eq_true.1 (need_ok h5), need_ok hc⟩
  · cases h : cfg.nat <;> rw [h] at h1 <;> first | rfl | cases h1
  · cases h : cfg.structural <;> rw [h] at h2 <;> first | rfl | cases h2
  · cases h : cfg.extern <;> rw [h] at h3 <;> first | rfl | cases h3

/-- **A successful run of the shipped eraser on a program of the class is accepted.** Premises: `P` is taken from the view
(`hP`, true by construction: `fromView_names`), the program is in the class, a computation on the source (`hc`), and the two
shipped functions have an answer (`hd`, `hr`). -/
theorem accept_of_erase {k : Nat} {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {e : Expr}
    {decls : List ConstantInfo} {lenv : GlobalDeclarations} {tb : LBTerm} {inl : List Kername} (hP : FromView view P)
    (hc : InClass k P view cfg e) (hd : collectDeps view cfg e = .ok decls)
    (hr : erasePure view cfg decls e = .ok (.untyped lenv (some tb), inl)) :
    ∃ i, acceptAll k P view cfg e = .ok (lenv, tb, i) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := inClass_ok hc hd
  have hsame : ∀ ci ∈ decls, sameInModel ci = true := by
    unfold constructsOK at h4
    split at h4
    · cases h4
    · rename_i hf
      intro ci hci
      simpa using List.find?_eq_none.1 hf ci hci
  have hsub := subEnv_of hP hd hsame h5
  unfold srcTyped at h6
  unfold acceptAll
  cases hb : buildEnvQ k P.length P with
  | error m => rw [hb] at h6; cases h6
  | «ok» g =>
    rw [hb] at h6
    dsimp only at h6 ⊢
    rw [Bool.and_eq_true, Bool.and_eq_true] at h6
    obtain ⟨⟨h6, h7⟩, h8⟩ := h6
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h6
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h8
    obtain ⟨i, h9, h10⟩ := acceptNat_of g.henv g.hwf hsub h1 h2 h3 h4 hd hr
    have ha : acceptProg P view cfg e = some (lenv, tb, i) := by
      unfold acceptProg runData eqnsOf
      rw [hd]
      dsimp only
      rw [hr, h2]
      dsimp only
      rw [List.append_nil, declsIn_eq hsub, h9]
      dsimp only
      rw [h10, Bool.or_true]
      rfl
    refine ⟨i, ?_⟩
    rw [hp]
    dsimp only
    rw [ite_eq_left h7, hq]
    dsimp only
    rw [ha]

/-- **The value theorem for the eraser itself**, for the class. If the shipped eraser gives an answer `(lenv, tb)` for a
program of the class, then the emitted program has exactly one value, a numeral `n`, and `n` is the numeral that is equal to
the main term in the environment of the program, by computation or by a proof, if there is one. The conclusion is that of
`value_of_acceptAll`; the only premise that is no computation is the tower of inaccessible cardinals. -/
theorem value_of_erase {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {k : Nat} {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {e : Expr} {decls : List ConstantInfo}
    {lenv : GlobalDeclarations} {tb : LBTerm} {inl : List Kername} (hP : FromView view P) (hc : InClass k P view cfg e)
    (hd : collectDeps view cfg e = .ok decls) (hr : erasePure view cfg decls e = .ok (.untyped lenv (some tb), inl)) :
    ∃ (i : InductiveId) (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (t : Metalean.Expr ζ 0 0),
      ProgEnv P ζ E B ∧ EnvWF E ∧ B ``Nat = some (.ind ηN 0) ∧ TrM E B .nil .nil .nil e t ∧ E[.nil] ⊢ t : mN ηN ∧
      ∃ n : ℕ, (∀ v, LBEval defaultFlags lenv tb v ↔ v = numLB i n) ∧
        (∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = n) ∧ ∀ j : ℕ, ProvEq E ηN t j → j = n := by
  obtain ⟨i, h⟩ := accept_of_erase hP hc hd hr
  obtain ⟨-, h⟩ := value_of_acceptAll hm hi h
  exact ⟨i, h⟩

end NaturalModel.E4.Gen
