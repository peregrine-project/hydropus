import Middle.LPure.Link.Correct
import Middle.LPure.Link.Print
import Middle.LPure.Link.Rename

/-!
# The reader gives back the program that the printer writes

`readProg_printProg` (S1): if `printProg ds expected = .ok s`, then `readProg s` succeeds with a program `p`, and `passB.main` has the
number `n` in `ds` if and only if the entry of `p` has it, at the same fuel and with Peregrine's order of lookup.
The declarations of `p` are those of `ds` with renamed variables (`RDecl`).
-/

open Lean Lean.Compiler.LCNF

namespace Middle.LPure.Link

open LBBoundary.Parse (SX Good GoodL render parseSX parseSX_render)
open LcnfProof.Impure
open LcnfProof.PassB (mainName)
open LcnfProof.PassB.N (natPrimsB progOfDecls)

theorem bindE_ok {α β : Type} {x : E α} {f : α → E β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem pureE_ok {α : Type} {a b : α} : (pure a : E α) = .ok b ↔ a = b := by simp [pure, Except.pure]

/-- A list is read back element by element. -/
theorem mapM_read {α β γ : Type} {f : α → E β} {g : β → E γ} {Q : α → γ → Prop}
    (h : ∀ a b, f a = .ok b → ∃ c, g b = .ok c ∧ Q a c) :
    ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' → ∃ l'', l'.mapM g = .ok l'' ∧ List.Forall₂ Q l l''
  | [], l', e => by
    simp only [List.mapM_nil, pureE_ok] at e
    subst e
    exact ⟨[], by simp [pure, Except.pure], .nil⟩
  | a :: l, l', e => by
    simp only [List.mapM_cons, bindE_ok, pureE_ok] at e
    obtain ⟨b, h1, bs, h2, rfl⟩ := e
    obtain ⟨c, h3, hc⟩ := h a b h1
    obtain ⟨cs, h4, hcs⟩ := mapM_read h h2
    exact ⟨c :: cs, by simp only [List.mapM_cons, bindE_ok, pureE_ok]; exact ⟨c, h3, cs, h4, rfl⟩, .cons hc hcs⟩

/-! ## The parts of code -/

variable {L : List FVarId} {cs : List CtorInfo}

theorem rdNat_pNum (n : Nat) : rdNat (pNum n) = .ok n := by
  simp only [rdNat, pNum, Nat.toString_eq_repr, Nat.toNat?_repr]

theorem rdVar_pVar {x : FVarId} {e : SX} (h : pVar L x = .ok e) : x ∈ L ∧ rdVar e = .ok (ren L x) := by
  unfold pVar at h
  split at h
  · rename_i hx
    cases h
    exact ⟨hx, by simp only [rdVar, rdNat_pNum]; rfl⟩
  · cases h

theorem rdTy_pTy {t : Lean.Expr} {e : SX} (h : pTy t = .ok e) : ∃ t', rdTy e = .ok t' ∧ rdBTy e = .ok t' := by
  unfold pTy at h
  split at h
  · split at h
    · rename_i s m hf
      cases h
      have hm := List.mem_of_find?_eq_some hf
      have : ∀ p ∈ tyTable, (tyTable.lookup p.1).isSome = true := by decide
      have := this _ hm
      cases hl : tyTable.lookup s with
      | none => simp only [hl] at this; cases this
      | some n => exact ⟨tcon n, by simp only [rdTy, hl], by simp only [rdBTy, rdTy, hl]⟩
    · cases h
  · cases h

theorem rdArg_pArg {a : Arg .impure} {e : SX} (h : pArg L a = .ok e) : ∃ a', rdArg e = .ok a' ∧ RArg L a a' := by
  cases a with
  | fvar x =>
    simp only [pArg, bindE_ok, pureE_ok] at h
    obtain ⟨v, h1, rfl⟩ := h
    obtain ⟨hx, h2⟩ := rdVar_pVar h1
    exact ⟨_, by simp only [rdArg, bindE_ok, pureE_ok]; exact ⟨_, h2, rfl⟩, .fvar hx⟩
  | erased => simp only [pArg] at h; cases h; exact ⟨.erased, by simp only [rdArg], .other (by simp)⟩
  | type _ hp => cases hp

theorem rdArgs_pArgs {as : Array (Arg .impure)} {e : SX} (h : pArgs L as = .ok e) :
    ∃ as', rdArgs e = .ok as' ∧ RArgs L as as' := by
  simp only [pArgs, bindE_ok, pureE_ok] at h
  obtain ⟨es, h1, rfl⟩ := h
  obtain ⟨l, h2, h3⟩ := mapM_read (fun _ _ => rdArg_pArg) h1
  exact ⟨l.toArray, by simp only [rdArgs, h2]; rfl, h3⟩

theorem rdCI_pCI (name : String) (c s : Nat) :
    rdCI (pCI name c s) = .ok { name := rdName name, cidx := c, size := s, usize := 0, ssize := 0 } := by
  simp only [pCI, rdCI, rdStr, rdNat_pNum]
  rfl

theorem rdFn_pFn {f : Name} {e : SX} (h : pFn f = .ok e) : ∃ s, e = .str s ∧ rdName s = f := by
  unfold pFn at h
  split at h
  · cases h
  · split at h
    · rename_i hf; cases h; exact ⟨_, rfl, hf⟩
    · cases h

theorem rdLit_pNum {w n : Nat} (h : n < 2 ^ w) : rdLit w (pNum n) = .ok n := by
  simp only [rdLit, rdNat_pNum, bind, Except.bind, if_pos h]

theorem rdValue_pValue {v : LetValue .impure} {e : SX} (h : pValue L cs v = .ok e) :
    ∃ v', rdValue e = .ok v' ∧ RVal L v v' := by
  cases v with
  | lit l =>
    cases l with
    | nat n => cases h; exact ⟨.lit (.nat n), by simp only [rdValue, rdNat_pNum]; rfl, .lit rfl⟩
    | str s => cases h; exact ⟨.lit (.str s), by simp only [rdValue, rdStr]; rfl, .lit rfl⟩
    | uint8 n =>
      cases h
      exact ⟨.lit (.uint8 (.ofNat n.toNat)), by simp only [rdValue, rdLit_pNum n.toNat_lt]; rfl, .lit (by simp)⟩
    | uint16 n =>
      cases h
      exact ⟨.lit (.uint16 (.ofNat n.toNat)), by simp only [rdValue, rdLit_pNum n.toNat_lt]; rfl, .lit (by simp)⟩
    | uint32 n =>
      cases h
      exact ⟨.lit (.uint32 (.ofNat n.toNat)), by simp only [rdValue, rdLit_pNum n.toNat_lt]; rfl, .lit (by simp)⟩
    | uint64 n =>
      cases h
      exact ⟨.lit (.uint64 (.ofNat n.toNat)), by simp only [rdValue, rdLit_pNum n.toNat_lt]; rfl, .lit (by simp)⟩
    | usize n => cases h
  | erased => cases h; exact ⟨.erased, by simp only [rdValue], .erased⟩
  | proj _ _ _ hp => cases hp
  | const _ _ _ hp => cases hp
  | ctor i as =>
    simp only [pValue] at h
    split at h
    · simp only [bindE_ok, pureE_ok] at h
      obtain ⟨a, h1, rfl⟩ := h
      obtain ⟨as', h2, ha⟩ := rdArgs_pArgs h1
      exact ⟨.ctor { name := rdName (ctorName cs i), cidx := i.cidx, size := i.size, usize := 0, ssize := 0 } as',
        by simp only [rdValue, rdCI_pCI, h2, bind, Except.bind]; rfl, .ctor ⟨rfl, rfl⟩ ha⟩
    · cases h
  | oproj i x =>
    simp only [pValue, bindE_ok, pureE_ok] at h
    obtain ⟨a, h1, rfl⟩ := h
    obtain ⟨hx, h2⟩ := rdVar_pVar h1
    exact ⟨_, by simp only [rdValue, rdNat_pNum, h2, bind, Except.bind]; rfl, .oproj hx⟩
  | uproj i x =>
    simp only [pValue, bindE_ok, pureE_ok] at h
    obtain ⟨a, h1, rfl⟩ := h
    obtain ⟨hx, h2⟩ := rdVar_pVar h1
    exact ⟨_, by simp only [rdValue, rdNat_pNum, h2, bind, Except.bind]; rfl, .uproj hx⟩
  | sproj n o x =>
    simp only [pValue, bindE_ok, pureE_ok] at h
    obtain ⟨a, h1, rfl⟩ := h
    obtain ⟨hx, h2⟩ := rdVar_pVar h1
    exact ⟨_, by simp only [rdValue, rdNat_pNum, h2, bind, Except.bind]; rfl, .sproj hx⟩
  | fap f as =>
    simp only [pValue, bindE_ok, pureE_ok] at h
    obtain ⟨a, h1, b, h2, rfl⟩ := h
    obtain ⟨s, rfl, rfl⟩ := rdFn_pFn h1
    obtain ⟨as', h3, ha⟩ := rdArgs_pArgs h2
    exact ⟨_, by simp only [rdValue, rdStr, h3, bind, Except.bind]; rfl, .fap ha⟩
  | pap f as =>
    simp only [pValue, bindE_ok, pureE_ok] at h
    obtain ⟨a, h1, b, h2, rfl⟩ := h
    obtain ⟨s, rfl, rfl⟩ := rdFn_pFn h1
    obtain ⟨as', h3, ha⟩ := rdArgs_pArgs h2
    exact ⟨_, by simp only [rdValue, rdStr, h3, bind, Except.bind]; rfl, .pap ha⟩
  | fvar x as =>
    simp only [pValue, bindE_ok, pureE_ok] at h
    obtain ⟨a, h1, b, h2, rfl⟩ := h
    obtain ⟨hx, h3⟩ := rdVar_pVar h1
    obtain ⟨as', h4, ha⟩ := rdArgs_pArgs h2
    exact ⟨_, by simp only [rdValue, h3, h4, bind, Except.bind]; rfl, .fvar hx ha⟩
  | reset _ _ _ => cases h
  | reuse _ _ _ _ _ => cases h
  | box _ _ _ => cases h
  | unbox _ _ => cases h
  | isShared _ _ => cases h

/-- The parameters that are read back. -/
def RP (L : List FVarId) (p p' : Param .impure) : Prop := p.fvarId ∈ L ∧ p'.fvarId = ren L p.fvarId

theorem rdParams_read {ps : List (Param .impure)} {es : List SX} (h : ps.mapM (pParam L) = .ok es) :
    ∃ ps', rdParams (.list es) = .ok ps' ∧ (∀ x ∈ ps.map (·.fvarId), x ∈ L) ∧
      ps'.map (·.fvarId) = (ps.map (·.fvarId)).map (ren L) := by
  obtain ⟨ps', h1, h2⟩ := mapM_read (g := rdParam) (Q := RP L) (fun p e h => by
    simp only [pParam, bindE_ok, pureE_ok] at h
    obtain ⟨a, h1, b, h2, rfl⟩ := h
    obtain ⟨hx, h3⟩ := rdVar_pVar h1
    obtain ⟨t, -, h4⟩ := rdTy_pTy h2
    exact ⟨mkParam (ren L p.fvarId) t, by simp only [rdParam, h3, h4, bind, Except.bind]; rfl, hx, rfl⟩) h
  refine ⟨ps', h1, ?_, ?_⟩
  · clear h h1
    induction h2 with
    | nil => simp
    | cons h _ ih => intro x hx; simp only [List.map_cons, List.mem_cons] at hx; rcases hx with rfl | hx; exacts [h.1, ih x hx]
  · clear h h1
    induction h2 with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons, h.2, ih]

theorem rdLetTy_read {d : LetDecl .impure} {e : SX} (h : pLetTy d = .ok e) : ∃ t, rdBTy e = .ok t := by
  unfold pLetTy at h
  split at h
  · cases h; exact ⟨tcon ``UInt8, by simp [rdBTy, rdTy, tyTable, List.lookup]⟩
  · obtain ⟨t, -, h⟩ := rdTy_pTy h; exact ⟨t, h⟩

/-! ## Code -/

mutual
theorem rdCode_pCode : ∀ (c : Code .impure) {B : List FVarId} {e : SX}, pCode L cs B c = .ok e →
    ∃ c', rdCode e = .ok c' ∧ RC L c c'
  | .unreach t, B, e, h => by
    simp only [pCode] at h; cases h
    exact ⟨.unreach tobj, by simp only [rdCode], .unreach⟩
  | .let d k, B, e, h => by
    simp only [pCode, bindE_ok, pureE_ok] at h
    obtain ⟨x, h1, t, h2, v, h3, k1, h4, rfl⟩ := h
    obtain ⟨hx, e1⟩ := rdVar_pVar h1
    obtain ⟨t', e2⟩ := rdLetTy_read h2
    obtain ⟨v', e3, hv⟩ := rdValue_pValue h3
    obtain ⟨k', e4, hk⟩ := rdCode_pCode k h4
    exact ⟨_, by simp only [rdCode, e1, e2, e3, e4, bind, Except.bind]; rfl, .let hx rfl hv hk⟩
  | .jp (.mk j n ps t b) k, B, e, h => by
    simp only [pCode, bindE_ok, pureE_ok] at h
    obtain ⟨x, h1, qs, h2, b1, h3, k1, h4, rfl⟩ := h
    obtain ⟨hx, e1⟩ := rdVar_pVar h1
    obtain ⟨ps', e2, hp, hp'⟩ := rdParams_read h2
    obtain ⟨b', e3, hb⟩ := rdCode_pCode b h3
    obtain ⟨k', e4, hk⟩ := rdCode_pCode k h4
    exact ⟨.jp (.mk (ren L j) `jp ps'.toArray tobj b') k', by simp only [rdCode, e1, e2, e3, e4, bind, Except.bind]; rfl,
      .jp hx rfl hp (by simpa only [jpParams, FunDecl.params] using hp') hb hk⟩
  | .jmp j as, B, e, h => by
    simp only [pCode, bindE_ok, pureE_ok] at h
    obtain ⟨x, h1, a, h2, rfl⟩ := h
    obtain ⟨hx, e1⟩ := rdVar_pVar h1
    obtain ⟨as', e2, ha⟩ := rdArgs_pArgs h2
    exact ⟨_, by simp only [rdCode, e1, e2, bind, Except.bind]; rfl, .jmp hx ha⟩
  | .cases (.mk tn rt x ⟨l⟩), B, e, h => by
    simp only [pCode, pAs, bindE_ok, pureE_ok] at h
    obtain ⟨y, h1, es, h2, rfl⟩ := h
    obtain ⟨hx, e1⟩ := rdVar_pVar h1
    obtain ⟨l', e2, hl⟩ := rdAlts_pAl l h2
    exact ⟨.cases ⟨`passB, tobj, ren L x, l'.toArray⟩, by simp only [rdCode, e1, e2, bind, Except.bind]; rfl, .cases hx rfl hl⟩
  | .return x, B, e, h => by
    simp only [pCode, bindE_ok, pureE_ok] at h
    obtain ⟨y, h1, rfl⟩ := h
    obtain ⟨hx, e1⟩ := rdVar_pVar h1
    exact ⟨_, by simp only [rdCode, e1, bind, Except.bind]; rfl, .ret hx⟩
  | .uset _ _ _ _ _, _, _, h => by simp [pCode] at h
  | .sset _ _ _ _ _ _ _, _, _, h => by simp [pCode] at h
  | .fun _ _ hp, _, _, _ => by cases hp
  | .oset _ _ _ _ _, _, _, h => by simp [pCode] at h
  | .setTag _ _ _ _, _, _, h => by simp [pCode] at h
  | .inc _ _ _ _ _ _, _, _, h => by simp [pCode] at h
  | .dec _ _ _ _ _ _, _, _, h => by simp [pCode] at h
  | .del _ _ _, _, _, h => by simp [pCode] at h

theorem rdAlts_pAl : ∀ (l : List (Alt .impure)) {B : List FVarId} {isB : Bool} {es : List SX}, pAl L cs B isB l = .ok es →
    ∃ l', rdAlts es = .ok l' ∧ RAl L l l'
  | [], B, isB, es, h => by
    simp only [pAl] at h; cases h
    exact ⟨[], by simp only [rdAlts], .nil⟩
  | .ctorAlt i k _ :: l, B, isB, es, h => by
    simp only [pAl, pAlt, bindE_ok, pureE_ok] at h
    obtain ⟨a, ⟨k1, h1, rfl⟩, es', h2, rfl⟩ := h
    obtain ⟨k', e1, hk⟩ := rdCode_pCode k h1
    obtain ⟨l', e2, hl⟩ := rdAlts_pAl l h2
    have hi : ∃ i', rdCI (pAltCI cs isB i) = .ok i' ∧ i'.cidx = i.cidx := by
      unfold pAltCI; split <;> exact ⟨_, rdCI_pCI _ _ _, rfl⟩
    obtain ⟨i', e3, hi⟩ := hi
    exact ⟨_, by simp only [rdAlts, rdAlt, e1, e2, e3, bind, Except.bind]; rfl, .ctorAlt hi hk hl⟩
  | .default k :: l, B, isB, es, h => by
    simp only [pAl, pAlt, bindE_ok, pureE_ok] at h
    obtain ⟨a, ⟨k1, h1, rfl⟩, es', h2, rfl⟩ := h
    obtain ⟨k', e1, hk⟩ := rdCode_pCode k h1
    obtain ⟨l', e2, hl⟩ := rdAlts_pAl l h2
    exact ⟨_, by simp only [rdAlts, rdAlt, e1, e2, bind, Except.bind]; rfl, .default hk hl⟩
  | .alt _ _ _ hp :: _, _, _, _, _ => by cases hp
end

/-! ## Declarations and programs -/

theorem rdDecl_pDecl {d : Decl .impure} {e : SX} (h : pDecl cs d = .ok e) :
    ∃ d', rdDecl e = .ok (some d') ∧ RDecl d d' := by
  unfold pDecl at h
  split at h
  · cases h
  · rename_i b hb
    simp only [bindE_ok, pureE_ok] at h
    obtain ⟨f, h1, ps, h2, t, h3, b1, h4, rfl⟩ := h
    obtain ⟨s, rfl, hs⟩ := rdFn_pFn h1
    obtain ⟨ps', e2, hp, hp'⟩ := rdParams_read h2
    obtain ⟨t', e3, -⟩ := rdTy_pTy h3
    obtain ⟨b', e4, hc⟩ := rdCode_pCode b h4
    refine ⟨mkDecl (rdName s) ps' t' b', by simp only [rdDecl, rdStr, e2, e3, e4, bind, Except.bind]; rfl,
      by simp [mkDecl, hs], _, b, b', hb, rfl, hp, ?_, hc⟩
    simpa [declParams, mkDecl] using hp'

theorem goodB_good {x : SX} (h : goodB x = true) : Good x := go x h
where
  go : ∀ x : SX, goodB x = true → Good x
    | .raw s, h => by
      simp only [goodB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at h
      exact h
    | .str _, _ => trivial
    | .list l, h => goL l (by simpa only [goodB] using h)
  goL : ∀ l : List SX, goodBL l = true → GoodL l
    | [], _ => trivial
    | x :: xs, h => by
      simp only [goodBL, Bool.and_eq_true] at h
      exact ⟨go x h.1, goL xs h.2⟩

theorem find?_rel {l l' : List (Decl .impure)} (h : List.Forall₂ RDecl l l') (f : Name) :
    (l.find? (·.name == f) = none ∧ l'.find? (·.name == f) = none) ∨
    ∃ d d', l.find? (·.name == f) = some d ∧ l'.find? (·.name == f) = some d' ∧ RDecl d d' := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons d d' l l' hd _ ih =>
    simp only [List.find?_cons, hd.1]
    split
    · exact .inr ⟨d, d', rfl, rfl, hd⟩
    · exact ih

theorem names_rel {l l' : List (Decl .impure)} (h : List.Forall₂ RDecl l l') : l'.map (·.name) = l.map (·.name) := by
  induction h with
  | nil => rfl
  | cons hd _ ih => simp only [List.map_cons, hd.1, ih]

/-- **S1.** The reader reads what the printer writes. The program that it gives has the declarations of `ds` up to the renaming
`RDecl`, which does not compare types, and one of the two programs has the number `n` as its result if and only if the other has.
For a result that is not a number the last part says only that both have none. -/
theorem readProg_printProg {ds : Array (Decl .impure)} {expected : SX} {s : String} (h : printProg ds expected = .ok s) :
    ∃ p, readProg s = .ok p ∧ p.entry = mainName ∧ List.Forall₂ RDecl ds.toList p.decls.toList ∧
      ∀ k n, evalDecl (progOfDecls ds) k mainName = .ok (.num n) ↔
        evalDecl (builtinsFirst p.decls) k p.entry = .ok (.num n) := by
  unfold printProg at h
  simp only [bindE_ok] at h
  obtain ⟨e, h1, h2⟩ := h
  split at h2
  · rename_i hg
    cases h2
    simp only [progSX, bindE_ok, pureE_ok] at h1
    obtain ⟨u, h3, f, h4, es, h5, rfl⟩ := h1
    unfold progSX.namesOk' at h3
    split at h3
    · rename_i hnd
      split at h3
      · cases h3
      · rename_i hnb
        obtain ⟨sn, rfl, hsn⟩ := rdFn_pFn h4
        obtain ⟨os, h6, h7⟩ := mapM_read (g := rdDecl) (Q := fun d o => ∃ d', o = some d' ∧ RDecl d d')
          (fun d e h => by obtain ⟨d', h, hd⟩ := rdDecl_pDecl h; exact ⟨some d', h, d', rfl, hd⟩) h5
        have h8 : List.Forall₂ RDecl ds.toList (os.filterMap id) := by
          clear h5 h6 hnd
          generalize ds.toList = l at h7
          induction h7 with
          | nil => exact .nil
          | cons h _ ih => obtain ⟨d', rfl, hd⟩ := h; exact .cons hd ih
        have h9 : ((os.filterMap id).map (·.name)).Nodup := by rw [names_rel h8]; exact hnd
        refine ⟨⟨mainName, (os.filterMap id).toArray⟩, ?_, rfl, h8, fun k n => ?_⟩
        · simp only [readProg, parseSX_render _ (goodB_good hg), rdProg, h6, bind, Except.bind, if_pos h9, rdStr, hsn]
          rfl
        · refine evalDecl_num_iff ⟨rfl, rfl, fun f => ?_⟩ k mainName n
          have hr := find?_rel h8 f
          simp only [progOfDecls, builtinsFirst, List.find?_toArray]
          rw [← Array.find?_toList]
          split
          · rename_i hf
            refine .inl ⟨?_, rfl⟩
            rw [List.find?_eq_none]
            intro d hd e
            have e : d.name = f := by simpa using e
            have := Array.find?_eq_none.mp hnb d (by simpa using hd)
            rw [e] at this
            exact this hf
          · exact hr
    · cases h3
  · cases h2

end Middle.LPure.Link
