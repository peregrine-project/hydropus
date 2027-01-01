import Middle.Inline.Accept.Copy

/-!
# The passes P1 to P5 of the front keep the scope

`scDs z ds`: every declaration passes the scope check `scD z`. **`scP_iff`**: that is `scP z ds`, since the translation of the operations on `Nat` keeps the check and the
wrappers pass it. **`scDs_m4Ds`**: if the program of pass B passes the check without copies, then the program after P1 to P5 passes the one with copies, and the test
`okDecl` of the removal of copies succeeds. The passes P1 to P3 keep a partial application in mind and write its arguments at a later place; they forget it when one of
its variables is bound again, so its arguments are in scope there.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler hiding fresh
open PureVeir.Proof.RcMain hiding okC
open PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcLink PureVeir.Proof.RcMain.Gate
open Pipeline.Spec E2E.NatW E2E.NatE2E
open LcnfProof.PassB (mainName mkDecl letV tobjTy)
open Middle.Inline.Hyd Middle.Inline.Big
open Middle.Inline.Arr.Copy
open Middle.Known (argsMention)

namespace Middle.Inline.Accept

/-- Every declaration passes the scope check. -/
def scDs (z : Bool) (ds : Array (Decl .impure)) : Prop := ∀ d ∈ ds.toList, scD z d = true

/-! ## The operations on `Nat` -/

theorem scV_wrap (z : Bool) (T : TEnv) (t : RTy) (v : LetValue .impure) : scV z T t (wrapLV v) = scV z T t v := by cases v <;> rfl

theorem wrapA_tag (a : Alt .impure) : ctorTag? (wrapA a) = ctorTag? a := by cases a <;> rfl

theorem wrapAl_map : ∀ l : List (Alt .impure), wrapAl l = l.map wrapA
  | .nil => rfl
  | .cons a l => by rw [wrapAl, wrapAl_map l]; rfl

/-- A map of the alternatives that keeps the tags keeps the check of the scrutinee. -/
theorem scX_map (tn : Name) (g : Alt .impure → Alt .impure) (hg : ∀ a, ctorTag? (g a) = ctorTag? a) (l : List (Alt .impure)) (o : Option RTy) :
    scX tn (l.map g) o = scX tn l o := by
  have hall : ∀ {p : Option Nat → Bool} {q : Alt .impure → Bool}, (∀ a, q a = p (ctorTag? a)) → (l.map g).all q = l.all q := by
    intro p q hq
    rw [List.all_map]
    congr 1
    funext a
    show q (g a) = q a
    rw [hq, hq, hg]
  cases o with
  | none => rfl
  | some t =>
    cases t with
    | obj => rfl
    | u w =>
      unfold scX RcMain.tagsB
      dsimp only
      congr 1
      · exact hall (p := fun o => match o with | some k => decide (k < 2 ^ w) | none => true) (fun a => by cases ctorTag? a <;> rfl)
      · exact hall (p := fun o => match o with | some k => decide (k < 2 ^ 63) && decide (k ≠ 250) | none => true)
          (fun a => by unfold RcBig.tagNB; cases ctorTag? a <;> rfl)

theorem tags_map (g : Alt .impure → Alt .impure) (hg : ∀ a, ctorTag? (g a) = ctorTag? a) (l : List (Alt .impure)) :
    (l.map g).map ctorTag? = l.map ctorTag? := by
  rw [List.map_map]
  exact List.map_congr_left fun a _ => hg a

mutual
theorem scC_wrap (z : Bool) : ∀ (c : Code .impure) (T : TEnv) (K : JAr), scC z T K (wrapC c) = scC z T K c
  | .let d k, T, K => by
    rw [wrapC, scC, scC]
    dsimp only
    split
    · rw [scV_wrap, scC_wrap z k]
    · rfl
  | .jp (.mk j b ps t v) k, T, K => by rw [wrapC, scC, scC, scC_wrap z v, scC_wrap z k]
  | .cases (.mk tn t x ⟨l⟩), T, K => by
    rw [wrapC, wrapAs, scC, scC, scAs, scAs, scAl_wrap z l]
    dsimp only
    rw [wrapAl_map, scX_map tn _ wrapA_tag, tags_map _ wrapA_tag]
  | .uset _ _ _ _ _, _, _ => by simp [wrapC, scC]
  | .sset _ _ _ _ _ _ _, _, _ => by simp [wrapC, scC]
  | .inc _ _ _ _ _ _, _, _ => by simp [wrapC]
  | .dec _ _ _ _ _ _ _, _, _ => by simp [wrapC]
  | .jmp _ _, _, _ => by simp [wrapC]
  | .return _, _, _ => by simp [wrapC]
  | .unreach _, _, _ => by simp [wrapC]
  | .fun _ _ h, _, _ => nomatch h
  | .oset _ _ _ _ _, _, _ => by simp [wrapC]
  | .setTag _ _ _ _, _, _ => by simp [wrapC]
  | .del _ _ _, _, _ => by simp [wrapC]

theorem scAl_wrap (z : Bool) : ∀ (l : List (Alt .impure)) (T : TEnv) (K : JAr), scAl z T K (wrapAl l) = scAl z T K l
  | .nil, _, _ => by rw [wrapAl]
  | .cons a l, T, K => by rw [wrapAl, scAl, scAl, scA_wrap z a, scAl_wrap z l]

theorem scA_wrap (z : Bool) : ∀ (a : Alt .impure) (T : TEnv) (K : JAr), scA z T K (wrapA a) = scA z T K a
  | .ctorAlt _ c _, T, K => by rw [wrapA, scA, scA, scC_wrap z c]
  | .default c, T, K => by rw [wrapA, scA, scA, scC_wrap z c]
  | .alt _ _ _ h, _, _ => nomatch h
end

theorem scD_wrap (z : Bool) (d : Decl .impure) : scD z (wrapDecl d) = scD z d := by
  unfold scD wrapDecl bodyD
  cases hv : d.value with
  | code b => dsimp only; rw [scC_wrap]; rfl
  | extern e => rfl

theorem wrappers_sc (z : Bool) : ∀ g ∈ goodW, scD z (wrapper g) = true := by cases z <;> decide +kernel

/-- **The scope of the module's program is that of the program.** -/
theorem scP_iff {z : Bool} {ds : Array (Decl .impure)} : scP z ds = true ↔ scDs z ds := by
  unfold scP scDs wrapDs
  rw [List.all_append, Bool.and_eq_true, List.all_map, List.all_map]
  constructor
  · intro h d hd
    rw [← scD_wrap]; exact List.all_eq_true.1 h.1 d hd
  · intro h
    exact ⟨List.all_eq_true.2 fun d hd => by rw [Function.comp, scD_wrap]; exact h d hd, List.all_eq_true.2 fun g hg => wrappers_sc z g hg⟩

/-! ## Arguments and bindings -/

theorem argTy_cons {x : FVarId} {t : RTy} {T : TEnv} {a : Arg .impure} (h : ∀ y, a = .fvar y → y ≠ x) : argTy (List.cons (x, t) T) a = argTy T a := by
  cases a with
  | fvar y => show TEnv.find _ y = TEnv.find _ y; rw [find_cons, ite_eq_right (Ne.symm (h y rfl))]
  | erased => rfl
  | type _ hh => nomatch hh

theorem argTy_filter {x : FVarId} {T : TEnv} {a : Arg .impure} (h : ∀ y, a = .fvar y → y ≠ x) : argTy (T.filter fun q => q.1 != x) a = argTy T a := by
  cases a with
  | fvar y => show TEnv.find _ y = TEnv.find _ y; rw [find_filter, ite_eq_right (h y rfl)]
  | erased => rfl
  | type _ hh => nomatch hh

theorem mention_ne {x : FVarId} {zs : Array (Arg .impure)} (h : argsMention x zs = false) : ∀ a ∈ zs.toList, ∀ y, a = .fvar y → y ≠ x := by
  rintro a ha y rfl rfl
  unfold argsMention at h
  exact absurd (List.any_eq_true.2 ⟨_, ha, beq_self_eq_true y⟩) (by rw [h]; exact Bool.false_ne_true)

theorem allObj_bind {x : FVarId} {T : TEnv} {zs : Array (Arg .impure)} (hx : argsMention x zs = false) (h : allObj T zs = true) (t : RTy) :
    allObj (List.cons (x, t) T) zs = true :=
  List.all_eq_true.2 fun a ha => decide_eq_true ((argTy_cons (mention_ne hx a ha)).trans (of_decide_eq_true (List.all_eq_true.1 h a ha)))

theorem allObj_label {x : FVarId} {T : TEnv} {zs : Array (Arg .impure)} (hx : argsMention x zs = false) (h : allObj T zs = true) :
    allObj (T.filter fun q => q.1 != x) zs = true :=
  List.all_eq_true.2 fun a ha => decide_eq_true ((argTy_filter (mention_ne hx a ha)).trans (of_decide_eq_true (List.all_eq_true.1 h a ha)))

theorem allObj_append {T : TEnv} {as bs : Array (Arg .impure)} (h : allObj T as = true) (h' : allObj T bs = true) : allObj T (as ++ bs) = true := by
  unfold allObj at *
  rw [Array.toList_append, List.all_append, h, h']; rfl

/-- The parts of the check of an application. -/
theorem scV_fvar {z : Bool} {T : TEnv} {t : RTy} {y : FVarId} {as : Array (Arg .impure)} (h : scV z T t (.fvar y as) = true) :
    allObj T as = true ∧ t = .obj := by
  simp only [scV, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.2, h.2⟩

theorem scV_call {z : Bool} {T : TEnv} {f : Name} {as : Array (Arg .impure)} {hh} (h : allObj T as = true) : scV z T .obj (.fap f as hh) = true := by
  simp only [scV, h]; rfl

/-! ## P1: known partial applications -/

/-- The arguments of the known partial applications are in scope. -/
def KnO (T : TEnv) (K : Middle.Known.KEnv) : Prop := ∀ e ∈ K, allObj T e.2.2 = true

theorem KnO.kill {T : TEnv} {K : Middle.Known.KEnv} (h : KnO T K) (x : FVarId) (t : RTy) : KnO (List.cons (x, t) T) (Middle.Known.kill x K) := by
  intro e he
  obtain ⟨h1, h2⟩ := List.mem_filter.1 he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
  exact allObj_bind h2.2 (h e h1) t

theorem KnO.label {T : TEnv} {K : Middle.Known.KEnv} (h : KnO T K) (x : FVarId) : KnO (T.filter fun q => q.1 != x) (Middle.Known.kill x K) := by
  intro e he
  obtain ⟨h1, h2⟩ := List.mem_filter.1 he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
  exact allObj_label h2.2 (h e h1)

theorem KnO.params : ∀ {ps : List FVarId} {T : TEnv} {K : Middle.Known.KEnv}, KnO T K → KnO (tParams T ps) (Middle.Known.killAll ps K)
  | .nil, _, _, h => h
  | .cons p ps, _, _, h => by rw [tParams_cons]; exact KnO.params (h.kill p .obj)

theorem KnO.extend {z : Bool} {T : TEnv} {K : Middle.Known.KEnv} (h : KnO T K) (x : FVarId) {t : RTy} {v : LetValue .impure} (hv : scV z T t v = true) :
    KnO (List.cons (x, t) T) (Middle.Known.extendK K x v) := by
  cases v with
  | pap f zs hh =>
    unfold Middle.Known.extendK
    split
    · exact h.kill x t
    · rename_i hc
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · simp only [scV, Bool.and_eq_true] at hv
        exact allObj_bind (by simpa using hc) hv.1 t
      · exact h.kill x t e he
  | _ => exact h.kill x t

theorem scV_known {z : Bool} {ar : Name → Option Nat} {T : TEnv} {K : Middle.Known.KEnv} (h : KnO T K) {t : RTy} {v : LetValue .impure} (hv : scV z T t v = true) :
    scV z T t (Middle.Known.knownLV ar K v) = true := by
  unfold Middle.Known.knownLV
  split
  · rename_i y args
    split
    · rename_i f zs hl
      split
      · obtain ⟨h1, rfl⟩ := scV_fvar hv
        unfold Middle.Known.lookupK at hl
        obtain ⟨e, he, e2⟩ := Option.map_eq_some_iff.1 hl
        have h2 := h e (List.mem_of_find?_eq_some he)
        rw [e2] at h2
        exact scV_call (allObj_append h2 h1)
      · exact hv
    · exact hv
  · exact hv

theorem knownA_tag (ar : Name → Option Nat) (K : Middle.Known.KEnv) (a : Alt .impure) : ctorTag? (Middle.Known.knownA ar K a) = ctorTag? a := by cases a <;> rfl

theorem knownAl_map (ar : Name → Option Nat) (K : Middle.Known.KEnv) : ∀ l : List (Alt .impure), Middle.Known.knownAl ar K l = l.map (Middle.Known.knownA ar K)
  | .nil => by rw [Middle.Known.knownAl]; rfl
  | .cons a l => by rw [Middle.Known.knownAl, knownAl_map ar K l]; rfl

mutual
theorem sc_known {z : Bool} (ar : Name → Option Nat) : ∀ (c : Code .impure) (T : TEnv) (J : JAr) (K : Middle.Known.KEnv), KnO T K → scC z T J c = true →
    scC z T J (Middle.Known.knownC ar K c) = true
  | .let d k, T, J, K, h, hs => by
    rw [scC] at hs
    split at hs
    · rename_i t ht
      rw [Bool.and_eq_true] at hs
      rw [Middle.Known.knownC, scC]
      simp only [ht, Bool.and_eq_true]
      exact ⟨scV_known h hs.1, sc_known ar k _ _ _ (h.extend d.fvarId hs.1) hs.2⟩
    · cases hs
  | .jp (.mk j b ps t v) k, T, J, K, h, hs => by
    rw [scC, Bool.and_eq_true, Bool.and_eq_true] at hs
    rw [Middle.Known.knownC, scC, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hs.1.1, sc_known ar v _ _ _ h.params hs.1.2⟩, sc_known ar k _ _ _ (h.label j) hs.2⟩
  | .cases (.mk tn t x ⟨l⟩), T, J, K, h, hs => by
    rw [scC, Bool.and_eq_true, Bool.and_eq_true] at hs
    rw [Middle.Known.knownC, Middle.Known.knownAs, scC, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, scAl_known ar l T J K h hs.2⟩
    · dsimp only; rw [knownAl_map, scX_map tn _ (knownA_tag ar K)]; exact hs.1.1
    · dsimp only; rw [knownAl_map, tags_map _ (knownA_tag ar K)]; exact hs.1.2
  | .uset _ _ _ _ _, _, _, _, _, h => by simp [scC] at h
  | .sset _ _ _ _ _ _ _, _, _, _, _, h => by simp [scC] at h
  | .inc _ _ _ _ _ _, _, _, _, _, h => by simp [scC] at h
  | .dec _ _ _ _ _ _ _, _, _, _, _, h => by simp [scC] at h
  | .jmp _ _, _, _, _, _, h => by simpa [Middle.Known.knownC] using h
  | .return _, _, _, _, _, h => by simpa [Middle.Known.knownC] using h
  | .unreach _, _, _, _, _, h => by simpa [Middle.Known.knownC] using h
  | .fun _ _ h, _, _, _, _, _ => nomatch h
  | .oset _ _ _ _ _, _, _, _, _, h => by simp [scC] at h
  | .setTag _ _ _ _, _, _, _, _, h => by simp [scC] at h
  | .del _ _ _, _, _, _, _, h => by simp [scC] at h

theorem scAl_known {z : Bool} (ar : Name → Option Nat) : ∀ (l : List (Alt .impure)) (T : TEnv) (J : JAr) (K : Middle.Known.KEnv), KnO T K → scAl z T J l = true →
    scAl z T J (Middle.Known.knownAl ar K l) = true
  | .nil, _, _, _, _, _ => by rw [Middle.Known.knownAl, scAl]
  | .cons a l, T, J, K, h, hs => by
    rw [scAl, Bool.and_eq_true] at hs
    rw [Middle.Known.knownAl, scAl, Bool.and_eq_true]
    exact ⟨scA_known ar a T J K h hs.1, scAl_known ar l T J K h hs.2⟩

theorem scA_known {z : Bool} (ar : Name → Option Nat) : ∀ (a : Alt .impure) (T : TEnv) (J : JAr) (K : Middle.Known.KEnv), KnO T K → scA z T J a = true →
    scA z T J (Middle.Known.knownA ar K a) = true
  | .ctorAlt _ c _, T, J, K, h, hs => by rw [Middle.Known.knownA]; exact sc_known ar c T J K h hs
  | .default c, T, J, K, h, hs => by rw [Middle.Known.knownA]; exact sc_known ar c T J K h hs
  | .alt _ _ _ h, _, _, _, _, _ => nomatch h
end

/-- A translation of the body that keeps its check keeps the check of the declaration. -/
theorem scD_of {z z' : Bool} {d d' : Decl .impure} (hp : d'.params = d.params) (ht : d'.type = d.type)
    (hv : (∃ b b', d.value = .code b ∧ d'.value = .code b' ∧
      (scC z (tParams List.nil (declParams d)) JAr.nil b = true → scC z' (tParams List.nil (declParams d)) JAr.nil b' = true)) ∨ d'.value = d.value ∧ z' = z)
    (h : scD z d = true) : scD z' d' = true := by
  obtain ⟨h1, h2, h3⟩ := scD_iff.1 h
  have e : declParams d' = declParams d := by unfold declParams; rw [hp]
  refine scD_iff.2 ⟨by rw [hp]; exact h1, by rw [ht]; exact h2, ?_⟩
  rw [e]
  unfold bodyD at h3 ⊢
  rcases hv with ⟨b, b', e1, e2, h4⟩ | ⟨e1, rfl⟩
  · rw [e1] at h3; rw [e2]; exact h4 h3
  · rw [e1]; exact h3

theorem scDs_known {z : Bool} {ds : Array (Decl .impure)} (h : scDs z ds) : scDs z (Middle.Known.knownDs ds) := by
  intro d' hd'
  unfold Middle.Known.knownDs at hd'
  rw [Array.toList_map] at hd'
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
  refine scD_of (d := d) rfl rfl ?_ (h d hd)
  unfold Middle.Known.knownDecl
  cases hv : d.value with
  | code b => exact .inl ⟨b, _, rfl, rfl, sc_known _ b _ _ _ fun _ h => nomatch h⟩
  | extern e => exact .inr ⟨rfl, rfl⟩

/-! ## P2 and P3: wrappers and specialised functions -/

/-- The arguments of the known values are in scope. -/
def UnO (T : TEnv) (K : Middle.Uncurry.KEnv) : Prop := ∀ e ∈ K, allObj T e.zs = true

theorem UnO.kill {T : TEnv} {K : Middle.Uncurry.KEnv} (h : UnO T K) (x : FVarId) (t : RTy) : UnO (List.cons (x, t) T) (Middle.Uncurry.kill x K) := by
  intro e he
  obtain ⟨h1, h2⟩ := List.mem_filter.1 he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
  exact allObj_bind h2.2 (h e h1) t

theorem UnO.label {T : TEnv} {K : Middle.Uncurry.KEnv} (h : UnO T K) (x : FVarId) : UnO (T.filter fun q => q.1 != x) (Middle.Uncurry.kill x K) := by
  intro e he
  obtain ⟨h1, h2⟩ := List.mem_filter.1 he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
  exact allObj_label h2.2 (h e h1)

theorem UnO.params : ∀ {ps : List FVarId} {T : TEnv} {K : Middle.Uncurry.KEnv}, UnO T K → UnO (tParams T ps) (Middle.Uncurry.killAll ps K)
  | .nil, _, _, h => h
  | .cons p ps, _, _, h => by rw [tParams_cons]; exact UnO.params (h.kill p .obj)

/-- An argument of a wrapper at a call is an argument of the call or `□`. -/
theorem allObj_subst {T : TEnv} {act : List (Arg .impure)} (h : ∀ a ∈ act, decide (argTy T a = some .obj) = true) (ps : List FVarId) (zs : Array (Arg .impure)) :
    allObj T (zs.map (Middle.Uncurry.substArg ps act)) = true := by
  refine List.all_eq_true.2 fun a ha => ?_
  rw [Array.toList_map] at ha
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
  refine decide_eq_true ?_
  unfold Middle.Uncurry.substArg
  split
  · rename_i p
    unfold Middle.Uncurry.symFind
    cases hf : (ps.zip act).reverse.find? (·.1 == p) with
    | none => rfl
    | some e =>
      have h1 := List.mem_reverse.1 (List.mem_of_find?_eq_some hf)
      exact of_decide_eq_true (h _ (List.of_mem_zip h1).2)
  · rfl

theorem UnO.entry {z : Bool} {P : LcnfProof.Impure.IProg} {S : Middle.Uncurry.STab} {T : TEnv} {K : Middle.Uncurry.KEnv} (h : UnO T K) {t : RTy}
    {v : LetValue .impure} (hv : scV z T t v = true) {f : Name} {zs : Array (Arg .impure)} {sp : Option (Nat × Name)}
    (he : Middle.Uncurry.entryOf P S K v = some (f, zs, sp)) : allObj T zs = true := by
  have happ : ∀ {y : FVarId} {args : Array (Arg .impure)} {e : Middle.Uncurry.KE}, scV z T t (.fvar y args) = true → Middle.Uncurry.lookupK K y = some e →
      ∀ a ∈ (e.zs ++ args).toList, decide (argTy T a = some .obj) = true := fun h1 h2 =>
    List.all_eq_true.1 (allObj_append (h _ (List.mem_of_find?_eq_some h2)) (scV_fvar h1).1)
  unfold Middle.Uncurry.entryOf at he
  split at he
  · cases he
    simp only [scV, Bool.and_eq_true] at hv
    exact hv.1
  · split at he
    · split at he
      · cases he
        simp only [scV] at hv
        rw [Bool.and_eq_true] at hv
        exact allObj_subst (List.all_eq_true.1 hv.1) _ _
      · cases he
    · cases he
  · split at he
    · rename_i hl
      split at he
      · split at he
        · split at he
          · cases he; exact allObj_subst (happ hv hl) _ _
          · cases he
        · cases he
      · cases he
    · rename_i hl
      split at he
      · split at he
        · split at he
          · dsimp only at he
            split at he
            · cases he; exact allObj_subst (happ hv hl) _ _
            · cases he
          · cases he
        · cases he
      · cases he
    · cases he
  · cases he

theorem UnO.extend {z : Bool} {P : LcnfProof.Impure.IProg} {S : Middle.Uncurry.STab} {T : TEnv} {K : Middle.Uncurry.KEnv} (h : UnO T K) (x : FVarId) {t : RTy}
    {v : LetValue .impure} (hv : scV z T t v = true) : UnO (List.cons (x, t) T) (Middle.Uncurry.extendK P S K x v) := by
  unfold Middle.Uncurry.extendK
  split
  · rename_i f zs sp he
    split
    · exact h.kill x t
    · rename_i hc
      intro e hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact allObj_bind (by simpa using hc) (h.entry hv he) t
      · exact h.kill x t e hm
  · exact h.kill x t

theorem scV_tr {z : Bool} {P : LcnfProof.Impure.IProg} {T : TEnv} {K : Middle.Uncurry.KEnv} (h : UnO T K) {t : RTy} {v : LetValue .impure} (hv : scV z T t v = true) :
    scV z T t (Middle.Uncurry.trLV P K v) = true := by
  unfold Middle.Uncurry.trLV
  split
  · split
    · rename_i e hl
      split
      · obtain ⟨h1, rfl⟩ := scV_fvar hv
        exact scV_call (allObj_append (h e (List.mem_of_find?_eq_some hl)) h1)
      · exact hv
    · exact hv
  · exact hv

section
variable (P : LcnfProof.Impure.IProg) (S : Middle.Uncurry.STab)

theorem trA_tag (K : Middle.Uncurry.KEnv) (a : Alt .impure) : ctorTag? (Middle.Uncurry.trA P S K a) = ctorTag? a := by cases a <;> rfl

theorem trAl_map (K : Middle.Uncurry.KEnv) : ∀ l : List (Alt .impure), Middle.Uncurry.trAl P S K l = l.map (Middle.Uncurry.trA P S K)
  | .nil => by rw [Middle.Uncurry.trAl]; rfl
  | .cons a l => by rw [Middle.Uncurry.trAl, trAl_map K l]; rfl

mutual
theorem sc_tr {z : Bool} : ∀ (c : Code .impure) (T : TEnv) (J : JAr) (K : Middle.Uncurry.KEnv), UnO T K → scC z T J c = true →
    scC z T J (Middle.Uncurry.trC P S K c) = true
  | .let d k, T, J, K, h, hs => by
    rw [scC] at hs
    split at hs
    · rename_i t ht
      rw [Bool.and_eq_true] at hs
      rw [Middle.Uncurry.trC, scC]
      simp only [ht, Bool.and_eq_true]
      exact ⟨scV_tr h hs.1, sc_tr k _ _ _ (h.extend d.fvarId hs.1) hs.2⟩
    · cases hs
  | .jp (.mk j b ps t v) k, T, J, K, h, hs => by
    rw [scC, Bool.and_eq_true, Bool.and_eq_true] at hs
    rw [Middle.Uncurry.trC, scC, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hs.1.1, sc_tr v _ _ _ h.params hs.1.2⟩, sc_tr k _ _ _ (h.label j) hs.2⟩
  | .cases (.mk tn t x ⟨l⟩), T, J, K, h, hs => by
    rw [scC, Bool.and_eq_true, Bool.and_eq_true] at hs
    rw [Middle.Uncurry.trC, Middle.Uncurry.trAs, scC, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, scAl_tr l T J K h hs.2⟩
    · dsimp only; rw [trAl_map, scX_map tn _ (trA_tag P S K)]; exact hs.1.1
    · dsimp only; rw [trAl_map, tags_map _ (trA_tag P S K)]; exact hs.1.2
  | .uset _ _ _ _ _, _, _, _, _, h => by simp [scC] at h
  | .sset _ _ _ _ _ _ _, _, _, _, _, h => by simp [scC] at h
  | .inc _ _ _ _ _ _, _, _, _, _, h => by simp [scC] at h
  | .dec _ _ _ _ _ _ _, _, _, _, _, h => by simp [scC] at h
  | .jmp _ _, _, _, _, _, h => by simpa [Middle.Uncurry.trC] using h
  | .return _, _, _, _, _, h => by simpa [Middle.Uncurry.trC] using h
  | .unreach _, _, _, _, _, h => by simpa [Middle.Uncurry.trC] using h
  | .fun _ _ h, _, _, _, _, _ => nomatch h
  | .oset _ _ _ _ _, _, _, _, _, h => by simp [scC] at h
  | .setTag _ _ _ _, _, _, _, _, h => by simp [scC] at h
  | .del _ _ _, _, _, _, _, h => by simp [scC] at h

theorem scAl_tr {z : Bool} : ∀ (l : List (Alt .impure)) (T : TEnv) (J : JAr) (K : Middle.Uncurry.KEnv), UnO T K → scAl z T J l = true →
    scAl z T J (Middle.Uncurry.trAl P S K l) = true
  | .nil, _, _, _, _, _ => by rw [Middle.Uncurry.trAl, scAl]
  | .cons a l, T, J, K, h, hs => by
    rw [scAl, Bool.and_eq_true] at hs
    rw [Middle.Uncurry.trAl, scAl, Bool.and_eq_true]
    exact ⟨scA_tr a T J K h hs.1, scAl_tr l T J K h hs.2⟩

theorem scA_tr {z : Bool} : ∀ (a : Alt .impure) (T : TEnv) (J : JAr) (K : Middle.Uncurry.KEnv), UnO T K → scA z T J a = true →
    scA z T J (Middle.Uncurry.trA P S K a) = true
  | .ctorAlt _ c _, T, J, K, h, hs => by rw [Middle.Uncurry.trA]; exact sc_tr c T J K h hs
  | .default c, T, J, K, h, hs => by rw [Middle.Uncurry.trA]; exact sc_tr c T J K h hs
  | .alt _ _ _ h, _, _, _, _, _ => nomatch h
end

theorem scD_tr {z : Bool} {d : Decl .impure} (h : scD z d = true) : scD z (Middle.Uncurry.trDecl P S d) = true := by
  refine scD_of (d := d) rfl rfl ?_ h
  unfold Middle.Uncurry.trDecl
  cases hv : d.value with
  | code b => exact .inl ⟨b, _, rfl, rfl, sc_tr P S b _ _ _ fun _ h => nomatch h⟩
  | extern e => exact .inr ⟨rfl, rfl⟩
end

/-! ### More variables in scope, and a variable that is not read -/

/-- `T'` has the variables of `T` but for those of `N`, and the same for the labels. -/
structure Wk (N : FVarId → Prop) (T T' : TEnv) (J J' : JAr) : Prop where
  ty : ∀ x t, ¬ N x → T.find x = some t → T'.find x = some t
  lb : ∀ j n, ¬ N j → J j = some n → J' j = some n

theorem Wk.cons {N : FVarId → Prop} {T T' : TEnv} {J J' : JAr} (h : Wk N T T' J J') (x : FVarId) (t : RTy) :
    Wk N (List.cons (x, t) T) (List.cons (x, t) T') (off1 J x) (off1 J' x) := by
  refine ⟨fun y u hN hy => ?_, fun j n hN hj => ?_⟩
  · rw [find_cons] at hy ⊢
    split at hy
    · rename_i e; rw [ite_eq_left e]; exact hy
    · rename_i e; rw [ite_eq_right e]; exact h.ty y u hN hy
  · unfold off1 JAr.off at hj ⊢
    split at hj
    · cases hj
    · rename_i hc; rw [ite_eq_right hc]; exact h.lb j n hN hj

theorem Wk.params {N : FVarId → Prop} : ∀ {ps : List FVarId} {T T' : TEnv} {J J' : JAr}, Wk N T T' J J' → Wk N (tParams T ps) (tParams T' ps) (J.off ps) (J'.off ps)
  | .nil, _, _, _, _, h => by rw [off_nil, off_nil]; exact h
  | .cons p ps, _, _, _, _, h => by rw [tParams_cons, tParams_cons, off_cons, off_cons]; exact Wk.params (h.cons p .obj)

theorem Wk.label {N : FVarId → Prop} {T T' : TEnv} {J J' : JAr} (h : Wk N T T' J J') (j : FVarId) (n : Nat) :
    Wk N (T.filter fun q => q.1 != j) (T'.filter fun q => q.1 != j) (J.on j n) (J'.on j n) := by
  refine ⟨fun x t hN hx => ?_, fun i m hN hi => ?_⟩
  · rw [find_filter] at hx ⊢
    split at hx
    · cases hx
    · rename_i e; rw [ite_eq_right e]; exact h.ty x t hN hx
  · unfold JAr.on at hi ⊢
    split at hi
    · rename_i e; rw [ite_eq_left e]; exact hi
    · rename_i e; rw [ite_eq_right e]; exact h.lb i m hN hi

theorem Wk.args {N : FVarId → Prop} {T T' : TEnv} {J J' : JAr} (h : Wk N T T' J J') {as : Array (Arg .impure)} (hN : ∀ x, N x → argsMention x as = false)
    (ha : allObj T as = true) : allObj T' as = true := by
  refine List.all_eq_true.2 fun a hm => ?_
  have h1 := of_decide_eq_true (List.all_eq_true.1 ha a hm)
  refine decide_eq_true ?_
  cases a with
  | fvar x => exact h.ty x _ (fun hx => mention_ne (hN x hx) _ hm x rfl rfl) h1
  | erased => exact h1
  | type _ hh => nomatch hh

theorem Wk.val {z : Bool} {N : FVarId → Prop} {T T' : TEnv} {J J' : JAr} (h : Wk N T T' J J') {t : RTy} {v : LetValue .impure}
    (hN : ∀ x, N x → Middle.Dead.mentionsV x v = false) (hv : scV z T t v = true) : scV z T' t v = true := by
  cases v with
  | oproj i x hh =>
    simp only [scV, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    exact ⟨h.ty _ _ (fun hx => by simpa [Middle.Dead.mentionsV] using hN x hx) hv.1, hv.2⟩
  | ctor i as hh =>
    simp only [scV, Bool.and_eq_true] at hv ⊢
    exact ⟨⟨⟨⟨h.args hN hv.1.1.1.1, hv.1.1.1.2⟩, hv.1.1.2⟩, hv.1.2⟩, hv.2⟩
  | erased => exact hv
  | lit l => cases l <;> exact hv
  | fap f as hh =>
    simp only [scV] at hv ⊢
    rw [Bool.and_eq_true] at hv ⊢
    exact ⟨h.args hN hv.1, hv.2⟩
  | pap f as hh =>
    simp only [scV, Bool.and_eq_true] at hv ⊢
    exact ⟨h.args hN hv.1, hv.2⟩
  | fvar g as =>
    simp only [scV, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    have h2 : ∀ x, N x → (g == x) = false ∧ argsMention x as = false := fun x hx => by simpa [Middle.Dead.mentionsV] using hN x hx
    exact ⟨⟨⟨h.ty _ _ (fun hx => by simpa using (h2 g hx).1) hv.1.1.1, h.args (fun x hx => (h2 x hx).2) hv.1.1.2⟩, hv.1.2⟩, hv.2⟩
  | _ => cases hv

mutual
/-- **The check reads only the variables that the code mentions.** -/
theorem sc_wk {z : Bool} {N : FVarId → Prop} : ∀ (c : Code .impure) (T T' : TEnv) (J J' : JAr), Wk N T T' J J' → (∀ x, N x → Middle.Dead.mentionsC x c = false) →
    scC z T J c = true → scC z T' J' c = true
  | .let d k, T, T', J, J', h, hN, hs => by
    have hN : ∀ x, N x → Middle.Dead.mentionsV x d.value = false ∧ Middle.Dead.mentionsC x k = false := fun x hx => by
      simpa [Middle.Dead.mentionsC] using hN x hx
    rw [scC] at hs ⊢
    split at hs
    · rename_i t ht
      rw [Bool.and_eq_true] at hs
      simp only [Bool.and_eq_true]
      exact ⟨h.val (fun x hx => (hN x hx).1) hs.1, sc_wk k _ _ _ _ (h.cons d.fvarId t) (fun x hx => (hN x hx).2) hs.2⟩
    · cases hs
  | .jp (.mk j b ps t v) k, T, T', J, J', h, hN, hs => by
    have hN : ∀ x, N x → Middle.Dead.mentionsC x v = false ∧ Middle.Dead.mentionsC x k = false := fun x hx => by
      simpa [Middle.Dead.mentionsC] using hN x hx
    rw [scC, Bool.and_eq_true, Bool.and_eq_true] at hs ⊢
    exact ⟨⟨hs.1.1, sc_wk v _ _ _ _ h.params (fun x hx => (hN x hx).1) hs.1.2⟩, sc_wk k _ _ _ _ (h.label j ps.size) (fun x hx => (hN x hx).2) hs.2⟩
  | .cases (.mk tn t x ⟨l⟩), T, T', J, J', h, hN, hs => by
    have hN : ∀ y, N y → (x == y) = false ∧ Middle.Dead.mentionsAl y l = false := fun y hy => by
      simpa [Middle.Dead.mentionsC, Middle.Dead.mentionsAs] using hN y hy
    rw [scC, Bool.and_eq_true, Bool.and_eq_true] at hs ⊢
    refine ⟨⟨?_, hs.1.2⟩, scAl_wk l T T' J J' h (fun y hy => (hN y hy).2) hs.2⟩
    have h1 := hs.1.1
    cases hx : T.find x with
    | none => rw [hx] at h1; cases h1
    | some u => rw [hx] at h1; rw [h.ty x u (fun hy => by simpa using (hN x hy).1) hx]; exact h1
  | .uset _ _ _ _ _, _, _, _, _, _, _, h => by simp [scC] at h
  | .sset _ _ _ _ _ _ _, _, _, _, _, _, _, h => by simp [scC] at h
  | .inc _ _ _ _ _ _, _, _, _, _, _, _, h => by simp [scC] at h
  | .dec _ _ _ _ _ _ _, _, _, _, _, _, _, h => by simp [scC] at h
  | .jmp j as, T, T', J, J', h, hN, hs => by
    have hN : ∀ x, N x → (j == x) = false ∧ argsMention x as = false := fun x hx => by simpa [Middle.Dead.mentionsC] using hN x hx
    rw [scC, Bool.and_eq_true] at hs ⊢
    exact ⟨decide_eq_true (h.lb j _ (fun hy => by simpa using (hN j hy).1) (of_decide_eq_true hs.1)), h.args (fun x hx => (hN x hx).2) hs.2⟩
  | .return x, T, T', J, J', h, hN, hs => by
    rw [scC] at hs ⊢
    exact decide_eq_true (h.ty x _ (fun hy => by simpa [Middle.Dead.mentionsC] using hN x hy) (of_decide_eq_true hs))
  | .unreach _, _, _, _, _, _, _, _ => by simp [scC]
  | .fun _ _ h, _, _, _, _, _, _, _ => nomatch h
  | .oset _ _ _ _ _, _, _, _, _, _, _, h => by simp [scC] at h
  | .setTag _ _ _ _, _, _, _, _, _, _, h => by simp [scC] at h
  | .del _ _ _, _, _, _, _, _, _, h => by simp [scC] at h

theorem scAl_wk {z : Bool} {N : FVarId → Prop} : ∀ (l : List (Alt .impure)) (T T' : TEnv) (J J' : JAr), Wk N T T' J J' →
    (∀ x, N x → Middle.Dead.mentionsAl x l = false) → scAl z T J l = true → scAl z T' J' l = true
  | .nil, _, _, _, _, _, _, _ => by rw [scAl]
  | .cons a l, T, T', J, J', h, hN, hs => by
    have hN : ∀ x, N x → Middle.Dead.mentionsA x a = false ∧ Middle.Dead.mentionsAl x l = false := fun x hx => by
      simpa [Middle.Dead.mentionsAl] using hN x hx
    rw [scAl, Bool.and_eq_true] at hs ⊢
    exact ⟨scA_wk a T T' J J' h (fun x hx => (hN x hx).1) hs.1, scAl_wk l T T' J J' h (fun x hx => (hN x hx).2) hs.2⟩

theorem scA_wk {z : Bool} {N : FVarId → Prop} : ∀ (a : Alt .impure) (T T' : TEnv) (J J' : JAr), Wk N T T' J J' →
    (∀ x, N x → Middle.Dead.mentionsA x a = false) → scA z T J a = true → scA z T' J' a = true
  | .ctorAlt _ c _, T, T', J, J', h, hN, hs => sc_wk c T T' J J' h (fun x hx => by simpa [Middle.Dead.mentionsA] using hN x hx) hs
  | .default c, T, T', J, J', h, hN, hs => sc_wk c T T' J J' h (fun x hx => by simpa [Middle.Dead.mentionsA] using hN x hx) hs
  | .alt _ _ _ h, _, _, _, _, _, _, _ => nomatch h
end

theorem find_tParams {ps : List FVarId} : ∀ {T : TEnv} {x : FVarId}, x ∈ ps → (tParams T ps).find x = some .obj := by
  induction ps with
  | nil => intro _ _ h; cases h
  | cons p ps ih =>
    intro T x h
    rw [tParams_cons]
    by_cases hx : x ∈ ps
    · exact ih hx
    · rcases List.mem_cons.1 h with rfl | h
      · have hno : ∀ {qs : List FVarId} {T : TEnv}, x ∉ qs → (tParams T qs).find x = T.find x := by
          intro qs
          induction qs with
          | nil => intro T _; rfl
          | cons q qs ih2 =>
            intro T hq
            rw [tParams_cons, ih2 fun h => hq (List.mem_cons_of_mem _ h), find_cons, ite_eq_right]
            rintro rfl; exact hq List.mem_cons_self
        rw [hno hx, find_cons, ite_eq_left rfl]
      · exact absurd h hx

/-- The specialised function: one of its parameters is made again as a closure without arguments. -/
theorem scD_spec {z : Bool} {d : Decl .impure} (h : scD z d = true) (i : Nat) (hi : i < d.params.size) (g : Name) : scD z (Middle.Uncurry.specDecl0 d i g) = true := by
  refine scD_of (d := d) rfl rfl ?_ h
  unfold Middle.Uncurry.specDecl0
  cases hv : d.value with
  | code b =>
    refine .inl ⟨b, _, rfl, rfl, fun hb => ?_⟩
    unfold Middle.Uncurry.specBody
    have ho : rtyOf tobjTy = .ok .obj := by rfl
    rw [scC]
    simp only [ho, Bool.and_eq_true]
    refine ⟨by simp [scV, allObj], sc_wk (N := fun _ => False) b _ _ _ _ ⟨fun y t _ hy => ?_, fun _ _ _ h => by cases h⟩ (fun _ h => h.elim) hb⟩
    rw [find_cons]
    split
    · rename_i e
      subst e
      have hm : ((d.params[i]?.map (·.fvarId)).getD ⟨.anonymous⟩) ∈ declParams d := by
        rw [Array.getElem?_eq_getElem hi]
        exact List.mem_map.2 ⟨_, Array.getElem_mem_toList _, rfl⟩
      rw [find_tParams hm] at hy
      exact hy
    · exact hy
  | extern e => exact .inr ⟨rfl, rfl⟩

end Middle.Inline.Accept
