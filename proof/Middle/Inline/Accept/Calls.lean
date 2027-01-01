import Middle.Inline.Accept.Names

/-!
# The calls of the front's program

Two parts of `restB` hold for every program with `WfPure` that does not call `getObjTagNat` (pass B and P1–P5 give no such call):

* **`bs_of_wf`**: a name that the main function reaches and that is no function of the program is an operation with code (`natPrimsC`);
* **`clo_of_wf`**: a closure is of a function that the main function reaches.

The second one needs that the worklist `reachD` is closed under calls (**`reachD_closed`**): its number of rounds suffices.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcMain.Gate
open Pipeline.Spec E2E.NatW E2E.NatE2E
open LcnfProof.PassB (mainName)
open Middle.Inline.Hyd Middle.Inline.Big
open Middle.EmitWf (callsB)

namespace Middle.Inline.Accept

/-! ## The worklist is closed -/

/-- The calls of the functions that are not done. -/
def left (l : List (Decl .impure)) (don : List Name) : Nat := ((l.filter fun d => !don.contains d.name).map fun d => (refsD d).length).sum

theorem left_cons (f : Name) (don : List Name) (hf : f ∉ don) : ∀ l : List (Decl .impure),
    left l (f :: don) + (match l.find? fun d => d.name == f with | some d => (refsD d).length | none => 0) ≤ left l don
  | .nil => Nat.le_refl _
  | .cons d l => by
    have ih := left_cons f don hf l
    unfold left at ih ⊢
    by_cases h : d.name = f
    · subst h
      have h1 : (d.name :: don).contains d.name = true := by simp
      have h2 : don.contains d.name = false := by simpa using hf
      rw [List.filter_cons, List.filter_cons, List.find?_cons]
      simp only [h1, h2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, BEq.rfl, List.map_cons, List.sum_cons]
      have : ((l.filter fun d' => !(d.name :: don).contains d'.name).map fun d => (refsD d).length).sum ≤
          ((l.filter fun d => !don.contains d.name).map fun d => (refsD d).length).sum := Nat.le_trans (Nat.le_add_right _ _) ih
      omega
    · have h1 : (f :: don).contains d.name = don.contains d.name := by simp [h]
      have h2 : (d.name == f) = false := by simpa using h
      rw [List.filter_cons, List.filter_cons, List.find?_cons]
      simp only [h1, h2]
      by_cases h3 : don.contains d.name = true
      · simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact ih
      · have h3 : don.contains d.name = false := by simpa using h3
        simp only [h3, Bool.not_false, ↓reduceIte, List.map_cons, List.sum_cons]
        omega

theorem refsN_eq (l : List (Decl .impure)) (f : Name) : (refsN l f).length = match l.find? fun d => d.name == f with | some d => (refsD d).length | none => 0 := by
  show (match l.find? fun d : Decl .impure => d.name == f with | some d => refsD d | none => List.nil).length = _
  cases l.find? fun d : Decl .impure => d.name == f <;> rfl

/-- With enough rounds the result contains the work, and is closed under calls. -/
theorem reachL_closed (l : List (Decl .impure)) : ∀ (n : Nat) (todo don : List Name), todo.length + left l don ≤ n →
    (∀ f ∈ don, ∀ g ∈ refsN l f, g ∈ don ∨ g ∈ todo) →
    (∀ f ∈ todo, f ∈ reachL l n todo don) ∧ ∀ f ∈ reachL l n todo don, ∀ g ∈ refsN l f, g ∈ reachL l n todo don
  | 0, .nil, don, _, hc => ⟨fun _ h => (nomatch h), fun f hf g hg => (hc f hf g hg).elim id fun h => (nomatch h)⟩
  | 0, .cons _ _, _, h, _ => by simp at h
  | _ + 1, .nil, don, _, hc => ⟨fun _ h => (nomatch h), fun f hf g hg => (hc f hf g hg).elim id fun h => (nomatch h)⟩
  | n + 1, .cons f fs, don, h, hc => by
    have e : reachL l (n + 1) (.cons f fs) don = if don.contains f = true then reachL l n fs don else reachL l n (refsN l f ++ fs) (List.cons f don) := rfl
    rw [List.length_cons] at h
    by_cases hf : don.contains f = true
    · rw [e, ite_eq_left hf]
      have hf' : f ∈ don := List.contains_iff_mem.1 hf
      obtain ⟨h1, h2⟩ := reachL_closed l n fs don (by omega) fun a ha g hg => by
        rcases hc a ha g hg with h | h
        · exact .inl h
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inl hf'
          · exact .inr h
      refine ⟨fun a ha => ?_, h2⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact reachL_mono l n fs don _ hf'
      · exact h1 a ha
    · rw [e, ite_eq_right hf]
      have hf' : f ∉ don := fun h => hf (List.contains_iff_mem.2 h)
      have hl := left_cons f don hf' l
      rw [← refsN_eq] at hl
      obtain ⟨h1, h2⟩ := reachL_closed l n (refsN l f ++ fs) (List.cons f don) (by rw [List.length_append]; omega) fun a ha g hg => by
        rcases List.mem_cons.1 ha with rfl | ha
        · exact .inr (List.mem_append_left _ hg)
        · rcases hc a ha g hg with h | h
          · exact .inl (List.mem_cons_of_mem _ h)
          · rcases List.mem_cons.1 h with rfl | h
            · exact .inl List.mem_cons_self
            · exact .inr (List.mem_append_right _ h)
      refine ⟨fun a ha => ?_, h2⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact reachL_mono l n _ _ _ List.mem_cons_self
      · exact h1 a (List.mem_append_right _ ha)

/-- **The worklist is closed under calls.** -/
theorem reachD_closed (root : Name) (l : List (Decl .impure)) : ∀ f ∈ reachD root l, ∀ g ∈ refsN l f, g ∈ reachD root l := by
  have h0 : left l List.nil = (l.map fun d => (refsD d).length).sum := by
    have e : (l.filter fun d => !(List.nil : List Name).contains d.name) = l := List.filter_eq_self.2 fun d _ => rfl
    unfold left
    rw [e]
  refine (reachL_closed l ((l.map fun d => (refsD d).length).sum + 2) (List.cons root List.nil) List.nil ?_ fun _ h => (nomatch h)).2
  rw [h0]
  show 1 + _ ≤ _
  omega

/-! ## The calls of code -/

theorem effC_ret (x : FVarId) : effC (.return x) = List.nil := by simp [effC]
theorem effC_jmp (j : FVarId) (as : Array (Arg .impure)) : effC (.jmp j as) = List.nil := by simp [effC]
theorem effC_unr (t : Lean.Expr) : effC (.unreach t) = List.nil := by simp [effC]
theorem effC_oset (x : FVarId) (i : Nat) (y : Arg .impure) (k : Code .impure) (h) : effC (.oset x i y k h) = List.nil := by simp [effC]
theorem effC_setTag (x : FVarId) (i : Nat) (k : Code .impure) (h) : effC (.setTag x i k h) = List.nil := by simp [effC]
theorem effC_del (x : FVarId) (k : Code .impure) (h) : effC (.del x k h) = List.nil := by simp [effC]

mutual
/-- The split of an application to several arguments changes no call. -/
theorem effC_apC : ∀ c : Code .impure, effC (Uniq.apC c) = effC c
  | .let d k => by
    rw [Uniq.apC]
    have hk := effC_apC k
    have hch : ∀ (as : List (Arg .impure)) (f : FVarId), effC (Uniq.chA d (Uniq.apC k) f as) = effC k := by
      intro as
      induction as with
      | nil => intro f; exact hk
      | cons a as ih =>
        intro f
        rw [Uniq.chA, effC]
        exact ih _
    have h0 : effC (.let d (Uniq.apC k)) = effC (.let d k) := by rw [effC, effC, hk]
    unfold Uniq.apL
    split
    · rename_i f as hv
      split
      · rw [hch, effC, hv]; rfl
      · exact h0
    · exact h0
  | .jp (.mk j b ps t v) k => by
    rw [Uniq.apC, effC, effC, effC_apC k]
    exact congrArg _ (effC_apC v)
  | .cases (.mk tn t x ⟨l⟩) => by
    rw [Uniq.apC, effC_cases_eq, effC_cases_eq]
    exact effC_apAl l
  | .uset _ _ _ k _ => by rw [Uniq.apC, effC, effC, effC_apC k]
  | .sset _ _ _ _ _ k _ => by rw [Uniq.apC, effC, effC, effC_apC k]
  | .inc _ _ _ _ k _ => by rw [Uniq.apC, effC, effC, effC_apC k]
  | .dec _ _ _ _ _ k _ => by rw [Uniq.apC, effC, effC, effC_apC k]
  | .jmp _ _ => rfl
  | .return _ => rfl
  | .unreach _ => rfl
  | .fun _ _ h => nomatch h
  | .oset _ _ _ _ _ => rfl
  | .setTag _ _ _ _ => rfl
  | .del _ _ _ => rfl

theorem effC_apAl : ∀ l : List (Alt .impure), (Uniq.apAl l).flatMap (fun a => effC a.getCode) = l.flatMap fun a => effC a.getCode
  | .nil => rfl
  | .cons a l => by
    rw [Uniq.apAl, List.flatMap_cons, List.flatMap_cons, effC_apAl l, effC_apA a]

theorem effC_apA : ∀ a : Alt .impure, effC (Uniq.apA a).getCode = effC a.getCode
  | .ctorAlt _ c _ => effC_apC c
  | .default c => effC_apC c
  | .alt _ _ _ h => nomatch h
end

/-- `callsB` holds of every target. -/
theorem refs_of_callsB (p : Name → Bool) : ∀ (N : Nat) (c : Code .impure), sizeOf c < N → callsB p c = true → ∀ f, MEff.ref f ∈ effC c → p f = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN h f hf
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    rw [ComposeK.callsB_let', Bool.and_eq_true] at h
    rw [effC] at hf
    rcases List.mem_append.1 hf with hf | hf
    · have h1 := h.1
      cases hv : d.value with
      | fap g args hh =>
        rw [hv] at hf h1
        have e : f = g := by simpa [effL] using hf
        rw [e]; exact h1
      | pap g args hh =>
        rw [hv] at hf h1
        have e : f = g := by simpa [effL] using hf
        rw [e]; exact h1
      | _ => rw [hv] at hf; simp [effL] at hf
    · exact ih k hk h.2 f hf
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    rw [ComposeK.callsB_jp, Bool.and_eq_true] at h
    rw [effC] at hf
    rcases List.mem_append.1 hf with hf | hf
    · exact ih k hk h.2 f hf
    · exact ih v hv h.1 f hf
  | cases cs =>
    obtain ⟨tn, rty, dsc, ⟨l⟩⟩ := cs
    rw [ComposeK.callsB_cases_mk, List.all_eq_true] at h
    rw [effC_cases_eq] at hf
    obtain ⟨a, ha, hf⟩ := List.mem_flatMap.1 hf
    have hs := Middle.Known.Wf.sizeOf_mem_alt (cs := ⟨tn, rty, dsc, ⟨l⟩⟩) (Array.mem_toList_iff.mp ha)
    simp only [Code.cases.sizeOf_spec] at hcN
    exact ih _ (by omega) (h a ha) f hf
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    rw [callsB] at h; rw [effC] at hf
    exact ih k hk h f hf
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    rw [callsB] at h; rw [effC] at hf
    exact ih k hk h f hf
  | inc y n c' p' k hh =>
    have hk : sizeOf k < N := by simp only [Code.inc.sizeOf_spec] at hcN; omega
    rw [callsB] at h; rw [effC] at hf
    exact ih k hk h f hf
  | dec y n c' p' o k hh =>
    have hk : sizeOf k < N := by simp only [Code.dec.sizeOf_spec] at hcN; omega
    rw [callsB] at h; rw [effC] at hf
    exact ih k hk h f hf
  | jmp => rw [effC_jmp] at hf; cases hf
  | «return» => rw [effC_ret] at hf; cases hf
  | unreach => rw [effC_unr] at hf; cases hf
  | «fun» _ _ hh => cases hh
  | oset => simp [callsB] at h
  | setTag => simp [callsB] at h
  | del => simp [callsB] at h

/-- What the fragment says of a call: the target is declared or an operation of `specPrims`; the target of a closure is declared. -/
def EffOK (Pg : IProg) : MEff → Prop
  | .ref f => (∃ d, Pg.decl? f = some d) ∨ f ∈ specPrims
  | .clo f => ∃ d, Pg.decl? f = some d
  | .width _ _ _ => True

theorem eff_letOK2 {Pg : IProg} {v : LetValue .impure} (h : LetOK2 Pg v) : ∀ o ∈ effL v, EffOK Pg o := by
  cases h with
  | base e h0 =>
    cases h0 with
    | fap f args d hs _ =>
      intro o ho
      have e : o = .ref f := by simpa [effL] using ho
      subst e; exact .inl ⟨d, hs.1⟩
    | _ => intro o ho; cases ho
  | fvar => intro o ho; cases ho
  | pap f args d hs _ =>
    intro o ho
    have e : o = .ref f ∨ o = .clo f := by simpa [effL] using ho
    rcases e with rfl | rfl
    · exact .inl ⟨d, hs.1⟩
    · exact ⟨d, hs.1⟩

theorem effC_initChain {R : RtCtx} {Γ : Ctx} {x : FVarId} {i : CtorInfo} {keys : List Nat} {c k : Code .impure} (h : InitChain R Γ x i keys c k) :
    effC c = effC k := by
  induction h with
  | nil => rfl
  | sset _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => rw [effC]; exact ih
  | uset _ _ _ _ _ _ _ _ _ _ _ ih => rw [effC]; exact ih

/-- **The calls of fragment code.** -/
theorem eff_codeOKB {R : RtCtx} {Pg : IProg} {sl : Option (Name × List RTy)} {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx}
    (hsl : ∀ s ps, sl = some (s, ps) → ∃ d, Pg.decl? s = some d) {c : Code .impure} (h : CodeOKB false R Pg sl Δ rt Γ c) : ∀ o ∈ effC c, EffOK Pg o := by
  have hlet : ∀ {d : LetDecl .impure} {k : Code .impure}, (∀ o ∈ effL d.value, EffOK Pg o) → (∀ o ∈ effC k, EffOK Pg o) → ∀ o ∈ effC (.let d k), EffOK Pg o := by
    intro d k h1 h2 o ho
    rw [effC] at ho
    exact (List.mem_append.1 ho).elim (h1 o) (h2 o)
  have hno : ∀ {d : LetDecl .impure} {v : LetValue .impure}, d.value = v → effL v = List.nil → ∀ o ∈ effL d.value, EffOK Pg o := by
    intro d v e1 e2 o ho
    rw [e1, e2] at ho; cases ho
  induction h with
  | ret => intro o ho; rw [effC_ret] at ho; cases ho
  | «let» d k hl _ _ _ _ ih => exact hlet (eff_letOK2 hl) ih
  | cases cs _ _ _ _ ih =>
    intro o ho
    obtain ⟨j, hj, ho⟩ := mem_effC_cases.1 ho
    exact ih j hj o ho
  | jp _ _ _ _ _ _ _ _ ih1 ih2 =>
    intro o ho
    rw [effC] at ho
    exact (List.mem_append.1 ho).elim (ih2 o) (ih1 o)
  | jmp => intro o ho; rw [effC_jmp] at ho; cases ho
  | unreach => intro o ho; rw [effC_unr] at ho; cases ho
  | casesU cs w _ _ _ _ ih =>
    intro o ho
    obtain ⟨j, hj, ho⟩ := mem_effC_cases.1 ho
    exact ih j hj o ho
  | init d c k i args hv _ _ _ _ _ _ _ hch _ ih => exact hlet (hno hv rfl) (by rw [effC_initChain hch]; exact ih)
  | letUproj d k _ _ hv _ _ _ ih => exact hlet (hno hv rfl) ih
  | letSproj d k _ _ _ _ hv _ _ _ _ ih => exact hlet (hno hv rfl) ih
  | letLit d k _ _ _ hv _ _ _ _ ih => exact hlet (hno hv rfl) ih
  | letFapT d k f args dd ps rt' hv hfs _ _ _ _ _ _ ih =>
    refine hlet (fun o ho => ?_) ih
    rw [hv] at ho
    have e : o = .ref f := by simpa [effL] using ho
    subst e
    rcases hfs with hs | hs
    · exact .inl ⟨dd, hs.1⟩
    · exact .inr hs.2.1
  | inc _ _ _ _ _ _ _ _ _ _ ih => intro o ho; rw [effC] at ho; exact ih o ho
  | dec _ _ _ _ _ _ _ _ _ _ ih => intro o ho; rw [effC] at ho; exact ih o ho
  | letSelf d s ps args hsl' hv _ _ =>
    refine hlet (fun o ho => ?_) (fun o ho => by rw [effC_ret] at ho; cases ho)
    rw [hv] at ho
    have e : o = .ref s := by simpa [effL] using ho
    subst e; exact .inl (hsl s ps hsl')

/-! ## The program -/

theorem prim_goodW : ∀ f ∈ specPrims, ComposeK.tgtQ f = true → f ∈ goodW := by decide +kernel
theorem goodW_natC : ∀ f ∈ goodW, f ∈ natPrimsC := by decide +kernel

/-- The declared names of the translated program. -/
abbrev Declared (ds : Array (Decl .impure)) (f : Name) : Prop := ∃ d ∈ wrapDs ds, d.name = f

/-- What the calls of the translated program are. -/
theorem calls_of_wf {ds : Array (Decl .impure)} (hw : WfPure ds) (hnt : ComposeK.NoTagDs ds) {d : Decl .impure} (hd : d ∈ wrapDs ds) {b : Code .impure}
    (hb : d.value = .code b) : (∀ f, MEff.ref f ∈ effC b → Declared ds f ∨ f ∈ goodW) ∧ ∀ f, MEff.clo f ∈ effC b → Declared ds f := by
  have hdec : ∀ f, (∃ dd, (IProg.ofDeclsP (wrapDs ds)).decl? f = some dd) → Declared ds f := by
    rintro f ⟨dd, h⟩
    obtain ⟨hm, rfl⟩ := IProg.ofDeclsP_decl h
    exact ⟨dd, hm, rfl⟩
  have hself : ∃ dd, (IProg.ofDeclsP (wrapDs ds)).decl? d.name = some dd := by
    show ∃ dd, (wrapDs ds).find? (fun d' => d'.name == d.name) = some dd
    rw [← Option.isSome_iff_exists, List.find?_isSome]
    exact ⟨d, hd, by simp⟩
  have hE : ∀ o ∈ effC b, EffOK (IProg.ofDeclsP (wrapDs ds)) o := by
    obtain ⟨body, tys, rt, hv, -, -, Γ, Δ, -, hc⟩ := InFragment.sound hw.frag _ hd
    rw [hb] at hv
    cases hv
    rcases hc with ⟨-, hc⟩ | ⟨-, hc⟩
    · exact eff_codeOKB (fun s ps e => by cases e; exact hself) hc
    · exact eff_codeOKB (fun s ps e => by cases e) hc
  refine ⟨fun f hf => ?_, fun f hf => hdec f (hE _ hf)⟩
  rcases hE _ hf with h | h
  · exact .inl (hdec f h)
  · right
    have hd' := hd
    simp only [wrapDs, List.mem_append, List.mem_map] at hd'
    rcases hd' with ⟨d0, hd0, rfl⟩ | ⟨g, hg, rfl⟩
    · cases hv0 : d0.value with
      | code b0 =>
        have hb' := hb
        simp only [wrapDecl, hv0, DeclValue.code.injEq] at hb'
        subst hb'
        have hwc := hw.wcheck
        simp only [wcheck, Bool.and_eq_true, List.all_eq_true] at hwc
        have h2 : codeOK b0 = true := by simpa [hv0] using hwc.1 d0 hd0
        have h3 : Middle.Glob.Wf.noIncC b0 = true := by
          have := Middle.Glob.Wf.noIncDs_of_wfPure hw
          simp only [Middle.Glob.Wf.noIncDs, List.all_eq_true] at this
          simpa [hv0] using this d0 hd0
        have hq : callsB ComposeK.tgtQ (wrapC b0) = true :=
          ComposeK.callsB_wrapC ComposeK.tgtQ ComposeK.tgtQ_rn _ _ (Nat.lt_succ_self _)
            (ComposeK.callsB_and_codeOK ComposeK.noTag _ b0 (Nat.lt_succ_self _) (hnt d0 hd0 b0 hv0) h2 h3)
        exact prim_goodW f h (refs_of_callsB _ _ _ (Nat.lt_succ_self _) hq f hf)
      | extern e => simp [wrapDecl, hv0] at hb
    · have hq : callsB (fun f => goodW.contains f) b = true := by
        have hb := hb
        have hg' : goodW.contains g = true := List.contains_iff_mem.2 hg
        simp only [wrapper, LcnfProof.PassB.mkDecl] at hb
        split at hb <;> (simp only [DeclValue.code.injEq] at hb; subst hb) <;>
          simp only [wrapBody, wrapBodyB, boolAlt, ComposeK.callsB_let', ComposeK.callsB_cases_mk, ComposeK.lvB, hg', Alt.getCode, ComposeK.callsB_return,
            List.all_cons, List.all_nil, Bool.and_true]
      exact List.contains_iff_mem.1 (refs_of_callsB _ _ _ (Nat.lt_succ_self _) hq f hf)

/-- A closure is also a call. -/
theorem ref_of_clo : ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ f, MEff.clo f ∈ effC c → MEff.ref f ∈ effC c := by
  have hL : ∀ (v : LetValue .impure) (f : Name), MEff.clo f ∈ effL v → MEff.ref f ∈ effL v := by
    intro v f h
    cases v with
    | pap g args hh => have e : f = g := by simpa [effL] using h
                       subst e; simp [effL]
    | _ => simp [effL] at h
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN f hf
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    rw [effC] at hf ⊢
    exact List.mem_append.2 ((List.mem_append.1 hf).imp (hL _ f) (ih k hk f))
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    rw [effC] at hf ⊢
    exact List.mem_append.2 ((List.mem_append.1 hf).imp (ih k hk f) (ih v hv f))
  | cases cs =>
    obtain ⟨tn, rty, dsc, ⟨l⟩⟩ := cs
    rw [effC_cases_eq] at hf ⊢
    obtain ⟨a, ha, hf⟩ := List.mem_flatMap.1 hf
    have hs := Middle.Known.Wf.sizeOf_mem_alt (cs := ⟨tn, rty, dsc, ⟨l⟩⟩) (Array.mem_toList_iff.mp ha)
    simp only [Code.cases.sizeOf_spec] at hcN
    exact List.mem_flatMap.2 ⟨a, ha, ih _ (by omega) f hf⟩
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    rw [effC] at hf ⊢; exact ih k hk f hf
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    rw [effC] at hf ⊢; exact ih k hk f hf
  | inc y n c' p' k hh =>
    have hk : sizeOf k < N := by simp only [Code.inc.sizeOf_spec] at hcN; omega
    rw [effC] at hf ⊢; exact ih k hk f hf
  | dec y n c' p' o k hh =>
    have hk : sizeOf k < N := by simp only [Code.dec.sizeOf_spec] at hcN; omega
    rw [effC] at hf ⊢; exact ih k hk f hf
  | jmp => rw [effC_jmp] at hf; cases hf
  | «return» => rw [effC_ret] at hf; cases hf
  | unreach => rw [effC_unr] at hf; cases hf
  | «fun» _ _ hh => cases hh
  | oset => rw [effC_oset] at hf; cases hf
  | setTag => rw [effC_setTag] at hf; cases hf
  | del => rw [effC_del] at hf; cases hf

/-- The calls of a function of `srcA ds` are those of its source. -/
theorem srcA_calls {ds : Array (Decl .impure)} (hw : WfPure ds) (hnt : ComposeK.NoTagDs ds) {d : Decl .impure} (hd : d ∈ srcA ds) :
    ∃ b, d.value = .code b ∧ (∀ f, MEff.ref f ∈ effC b → Declared ds f ∨ f ∈ natPrimsC) ∧ ∀ f, MEff.clo f ∈ effC b → Declared ds f := by
  obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
  obtain ⟨b, -, -, hv, -⟩ := InFragment.sound hw.frag _ hd'
  refine ⟨Uniq.apC b, by unfold Uniq.apD; rw [hv], ?_⟩
  rw [effC_apC]
  obtain ⟨h1, h2⟩ := calls_of_wf hw hnt hd' hv
  exact ⟨fun f hf => (h1 f hf).imp id (goodW_natC f), h2⟩

theorem srcA_declared {ds : Array (Decl .impure)} {f : Name} (h : Declared ds f) : ∃ d ∈ srcA ds, d.name = f := by
  obtain ⟨d, hd, rfl⟩ := h
  exact ⟨Uniq.apD d, List.mem_map.2 ⟨d, hd, rfl⟩, apD_name d⟩

/-- **The names that the main function reaches are functions of the program or operations with code.** -/
theorem bs_of_wf {ds : Array (Decl .impure)} (hw : WfPure ds) (hnt : ComposeK.NoTagDs ds) :
    ((bsOf (reachD mainName (srcA ds)) (srcA ds)).all fun f => decide (f ∈ natPrimsC)) = true := by
  have hM : ∀ f ∈ reachD mainName (srcA ds), (∃ d ∈ srcA ds, d.name = f) ∨ f ∈ natPrimsC := by
    refine reachD_sound (M := fun f => (∃ d ∈ srcA ds, d.name = f) ∨ f ∈ natPrimsC) (.inl ?_) fun f _ g hg => ?_
    · have hs := hw.sig
      unfold sigBP at hs
      cases hf : (IProg.ofDeclsP (wrapDs ds)).decl? mainName with
      | none => rw [hf] at hs; cases hs
      | some d' =>
        obtain ⟨hm, e⟩ := IProg.ofDeclsP_decl hf
        exact srcA_declared ⟨d', hm, e⟩
    · have hg' : g ∈ (match (srcA ds).find? fun d => d.name == f with | some d => refsD d | none => List.nil) := hg
      split at hg'
      · rename_i d hd
        obtain ⟨b, hv, h1, -⟩ := srcA_calls hw hnt (List.mem_of_find?_eq_some hd)
        exact (h1 g ((mem_refsD hv).1 hg')).imp srcA_declared id
      · cases hg'
  refine List.all_eq_true.2 fun f hf => decide_eq_true ?_
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hf
  rcases hM f h1 with ⟨d, hd, e⟩ | h
  · have h3 : ((srcA ds).find? fun d => d.name == f).isNone = true := h2
    exact absurd (by simpa using e) (List.find?_eq_none.1 (Option.isNone_iff_eq_none.1 h3) d hd)
  · exact h

/-- **A closure is of a function that the main function reaches.** -/
theorem clo_of_wf {ds : Array (Decl .impure)} (hw : WfPure ds) (hnt : ComposeK.NoTagDs ds) :
    ((cloN (reached ds)).all fun g => ((reached ds).map (·.name)).contains g) = true := by
  have hndN : ((srcA ds).map (·.name)).Nodup := by
    have hN := namesOK hw.names
    have e : (srcA ds).map (fun d => sy d.name) = (wrapDs ds).map fun d => sy d.name := by
      show ((wrapDs ds).map Uniq.apD).map (fun d => sy d.name) = _
      rw [List.map_map]
      exact List.map_congr_left fun d _ => by show sy (Uniq.apD d).name = _; rw [apD_name]
    have h : ((srcA ds).map fun d => sy d.name).Nodup := by rw [e]; exact (List.nodup_append.1 hN.nd).1
    rw [show (srcA ds).map (fun d => sy d.name) = ((srcA ds).map (·.name)).map sy by rw [List.map_map]; rfl] at h
    exact h.of_map _
  refine List.all_eq_true.2 fun g hg => ?_
  obtain ⟨d, hd, hg⟩ := List.mem_flatMap.1 hg
  obtain ⟨hd1, hd2⟩ := List.mem_filter.1 hd
  obtain ⟨b, hv, -, h2⟩ := srcA_calls hw hnt hd1
  have hbd : bodyD d = b := by unfold bodyD; rw [hv]
  rw [hbd] at hg
  have hc := (effC_clos g b).2 hg
  obtain ⟨d1, hd3, rfl⟩ := srcA_declared (h2 g hc)
  have hf : (srcA ds).find? (fun d' => d'.name == d.name) = some d := by
    cases hf : (srcA ds).find? (fun d' => d'.name == d.name) with
    | none => exact absurd (by simp) (List.find?_eq_none.1 hf d hd1)
    | some d2 =>
      have e : d2.name = d.name := by simpa using List.find?_some hf
      rw [nodup_inj hndN (List.mem_of_find?_eq_some hf) hd1 e]
  have hr : d1.name ∈ refsN (srcA ds) d.name := by
    show d1.name ∈ (match (srcA ds).find? fun d' => d'.name == d.name with | some d => refsD d | none => List.nil)
    rw [hf]
    exact (mem_refsD hv).2 (ref_of_clo _ b (Nat.lt_succ_self _) _ hc)
  have hin := reachD_closed mainName (srcA ds) d.name (List.contains_iff_mem.1 hd2) _ hr
  exact List.contains_iff_mem.2 (List.mem_map.2 ⟨d1, List.mem_filter.2 ⟨hd3, List.contains_iff_mem.2 hin⟩, rfl⟩)

end Middle.Inline.Accept
