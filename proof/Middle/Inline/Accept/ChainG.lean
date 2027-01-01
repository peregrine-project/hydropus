import Middle.Inline.Accept.Chain

/-!
# The last two passes of the front keep the scope

P4 drops a `let` whose variable is not read (`sc_dead`). P5 makes a constant once, in the main function, gives it to the functions that need it as a parameter, and writes
each use of it as a copy (`sc_glob`); the test `okC` of the removal of copies succeeds, since a copy is of such a parameter and no other variable has its name (`ok_glob`).
**`scDs_m4Ds`**: the program after P1 to P5.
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
open Middle.Glob (gOf isG isG_gOf ne_gOf_of_isG)

namespace Middle.Inline.Accept

/-! ## P4: dead `let`s -/

section
variable (dr : LetValue .impure → Bool)

theorem deadA_tag (a : Alt .impure) : ctorTag? (Middle.Dead.deadA dr a) = ctorTag? a := by cases a <;> rfl

theorem deadAl_map : ∀ l : List (Alt .impure), Middle.Dead.deadAl dr l = l.map (Middle.Dead.deadA dr)
  | .nil => by rw [Middle.Dead.deadAl]; rfl
  | .cons a l => by rw [Middle.Dead.deadAl, deadAl_map l]; rfl

mutual
theorem sc_dead {z : Bool} : ∀ (c : Code .impure) (T : TEnv) (J : JAr), scC z T J c = true → scC z T J (Middle.Dead.deadC dr c) = true
  | .let d k, T, J, hs => by
    rw [scC] at hs
    split at hs
    · rename_i t ht
      rw [Bool.and_eq_true] at hs
      have ih := sc_dead k _ _ hs.2
      rw [Middle.Dead.deadC]
      dsimp only
      split
      · rw [scC]
        simp only [ht, Bool.and_eq_true]
        exact ⟨hs.1, ih⟩
      · rename_i hc
        have hm : Middle.Dead.mentionsC d.fvarId (Middle.Dead.deadC dr k) = false := by
          rw [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc; exact hc.1
        refine sc_wk (N := fun x => x = d.fvarId) _ _ _ _ _ ⟨fun x u hN hx => ?_, fun j n hN hj => ?_⟩ (fun x hx => by rw [hx]; exact hm) ih
        · rw [find_cons, ite_eq_right (Ne.symm hN)] at hx; exact hx
        · unfold off1 JAr.off at hj
          split at hj
          · cases hj
          · exact hj
    · cases hs
  | .jp (.mk j b ps t v) k, T, J, hs => by
    rw [scC, Bool.and_eq_true, Bool.and_eq_true] at hs
    rw [Middle.Dead.deadC, scC, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hs.1.1, sc_dead v _ _ hs.1.2⟩, sc_dead k _ _ hs.2⟩
  | .cases (.mk tn t x ⟨l⟩), T, J, hs => by
    rw [scC, Bool.and_eq_true, Bool.and_eq_true] at hs
    rw [Middle.Dead.deadC, Middle.Dead.deadAs, scC, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, scAl_dead l T J hs.2⟩
    · dsimp only; rw [deadAl_map, scX_map tn _ (deadA_tag dr)]; exact hs.1.1
    · dsimp only; rw [deadAl_map, tags_map _ (deadA_tag dr)]; exact hs.1.2
  | .uset _ _ _ _ _, _, _, h => by simp [scC] at h
  | .sset _ _ _ _ _ _ _, _, _, h => by simp [scC] at h
  | .inc _ _ _ _ _ _, _, _, h => by simp [scC] at h
  | .dec _ _ _ _ _ _ _, _, _, h => by simp [scC] at h
  | .jmp _ _, _, _, h => by simpa [Middle.Dead.deadC] using h
  | .return _, _, _, h => by simpa [Middle.Dead.deadC] using h
  | .unreach _, _, _, h => by simpa [Middle.Dead.deadC] using h
  | .fun _ _ h, _, _, _ => nomatch h
  | .oset _ _ _ _ _, _, _, h => by simp [scC] at h
  | .setTag _ _ _ _, _, _, h => by simp [scC] at h
  | .del _ _ _, _, _, h => by simp [scC] at h

theorem scAl_dead {z : Bool} : ∀ (l : List (Alt .impure)) (T : TEnv) (J : JAr), scAl z T J l = true → scAl z T J (Middle.Dead.deadAl dr l) = true
  | .nil, _, _, _ => by rw [Middle.Dead.deadAl, scAl]
  | .cons a l, T, J, hs => by
    rw [scAl, Bool.and_eq_true] at hs
    rw [Middle.Dead.deadAl, scAl, Bool.and_eq_true]
    exact ⟨scA_dead a T J hs.1, scAl_dead l T J hs.2⟩

theorem scA_dead {z : Bool} : ∀ (a : Alt .impure) (T : TEnv) (J : JAr), scA z T J a = true → scA z T J (Middle.Dead.deadA dr a) = true
  | .ctorAlt _ c _, T, J, hs => by rw [Middle.Dead.deadA]; exact sc_dead c T J hs
  | .default c, T, J, hs => by rw [Middle.Dead.deadA]; exact sc_dead c T J hs
  | .alt _ _ _ h, _, _, _ => nomatch h
end
end

theorem scDs_dead {z : Bool} {ds : Array (Decl .impure)} (h : scDs z ds) : scDs z (Middle.Dead.deadDs ds) := by
  intro d' hd'
  unfold Middle.Dead.deadDs at hd'
  rw [Array.toList_map] at hd'
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
  refine scD_of (d := d) rfl rfl ?_ (h d hd)
  unfold Middle.Dead.deadDecl
  cases hv : d.value with
  | code b => exact .inl ⟨b, _, rfl, rfl, sc_dead _ b _ _⟩
  | extern e => exact .inr ⟨rfl, rfl⟩

/-! ## P2 and P3, the whole program -/

theorem scDs_uncurry {z : Bool} {spec : Bool} {ds : Array (Decl .impure)} (h : scDs z ds) :
    scDs z (Middle.M4.Uncurry.uncurryDsP Middle.M4.PB spec ds) := by
  intro d' hd'
  unfold Middle.M4.Uncurry.uncurryDsP at hd'
  dsimp only at hd'
  rw [Array.toList_append, List.mem_append, Array.toList_map] at hd'
  rcases hd' with hd' | hd'
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    exact scD_tr _ _ (h d hd)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (show d' ∈ List.map _ _ from hd')
    refine scD_tr _ _ ?_
    unfold Middle.Uncurry.specDecls at hd
    obtain ⟨⟨g, i, q⟩, hS, he⟩ := List.mem_filterMap.1 hd
    obtain ⟨d0, h0, rfl⟩ := Option.map_eq_some_iff.1 he
    have hv : Middle.Uncurry.validEntry (Middle.M4.progP Middle.M4.PB ds) (g, i, q) = true := by
      unfold Middle.M4.Uncurry.stabOfP at hS
      split at hS
      · exact (List.mem_filter.1 hS).2
      · cases hS
    unfold Middle.Uncurry.validEntry at hv
    dsimp only at h0 hv
    rw [h0] at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    have hm : d0 ∈ ds.toList := Array.mem_toList_iff.2 (Array.mem_of_find?_eq_some (show ds.find? _ = some d0 from h0))
    exact scD_spec (h d0 hm) i hv.1.1.1.1.2 q

/-! ## P5: shared constants -/

/-- Without copies the test of their removal succeeds. -/
theorem fresh_nil (x : FVarId) : fresh x List.nil = true := rfl

theorem isCopy_none {T : TEnv} {t : RTy} {v : LetValue .impure} (h : scV false T t v = true) : isCopy v = none := by
  cases hc : isCopy v with
  | none => rfl
  | some y => rw [isCopy_some hc] at h; simp [scV] at h

mutual
theorem ok_plain : ∀ (c : Code .impure) (T : TEnv) (J : JAr), scC false T J c = true → okC List.nil c = true
  | .let d k, T, J, hs => by
    rw [scC] at hs
    split at hs
    · rw [Bool.and_eq_true] at hs
      rw [okC, isCopy_none hs.1]
      exact ok_plain k _ _ hs.2
    · cases hs
  | .jp (.mk j b ps t v) k, T, J, hs => by
    rw [scC, Bool.and_eq_true, Bool.and_eq_true] at hs
    rw [okC, delAll_nil, freshAll_nil, fresh_nil, ok_plain v _ _ hs.1.2, Bool.true_and, Bool.true_and]
    exact ok_plain k _ _ hs.2
  | .cases (.mk tn t x ⟨l⟩), T, J, hs => by
    rw [scC, Bool.and_eq_true] at hs
    rw [okC, okAs]; exact okAl_plain l T J hs.2
  | .uset _ _ _ _ _, _, _, h => by simp [scC] at h
  | .sset _ _ _ _ _ _ _, _, _, h => by simp [scC] at h
  | .inc _ _ _ _ _ _, _, _, h => by simp [scC] at h
  | .dec _ _ _ _ _ _ _, _, _, h => by simp [scC] at h
  | .jmp _ _, _, _, _ => by simp [okC]
  | .return _, _, _, _ => by simp [okC]
  | .unreach _, _, _, _ => by simp [okC]
  | .fun _ _ h, _, _, _ => nomatch h
  | .oset _ _ _ _ _, _, _, h => by simp [scC] at h
  | .setTag _ _ _ _, _, _, h => by simp [scC] at h
  | .del _ _ _, _, _, h => by simp [scC] at h

theorem okAl_plain : ∀ (l : List (Alt .impure)) (T : TEnv) (J : JAr), scAl false T J l = true → okAl List.nil l = true
  | .nil, _, _, _ => by rw [okAl]
  | .cons a l, T, J, hs => by
    rw [scAl, Bool.and_eq_true] at hs
    rw [okAl, okA_plain a T J hs.1, okAl_plain l T J hs.2]; rfl

theorem okA_plain : ∀ (a : Alt .impure) (T : TEnv) (J : JAr), scA false T J a = true → okA List.nil a = true
  | .ctorAlt _ c _, T, J, hs => by rw [okA]; exact ok_plain c T J hs
  | .default c, T, J, hs => by rw [okA]; exact ok_plain c T J hs
  | .alt _ _ _ h, _, _, _ => nomatch h
end

/-- The replacements that the copies of P5 make: a variable of the program by the parameter of a constant. -/
def SuG (σ : Su) : Prop := ∀ e ∈ σ, isG e.1 = false ∧ isG e.2 = true

theorem SuG.del {σ : Su} (h : SuG σ) (x : FVarId) : SuG (del x σ) := fun e he => h e (List.mem_filter.1 he).1

theorem SuG.delAll {σ : Su} : ∀ (ps : List FVarId) {σ : Su}, SuG σ → SuG (delAll ps σ)
  | .nil, _, h => h
  | .cons p ps, _, h => SuG.delAll (σ := σ) ps (h.del p)

theorem SuG.fresh {σ : Su} (h : SuG σ) {x : FVarId} (hx : isG x = false) : fresh x σ = true := by
  refine List.all_eq_true.2 fun e he => ?_
  have h1 := (h e he).2
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  rintro rfl; rw [hx] at h1; cases h1

theorem SuG.freshAll : ∀ {ps : List FVarId} {σ : Su}, SuG σ → (∀ p ∈ ps, isG p = false) → freshAll ps σ = true
  | .nil, _, _, _ => rfl
  | .cons p ps, _, h, hp => by
    rw [Middle.Inline.Arr.Copy.freshAll, h.fresh (hp p List.mem_cons_self), Bool.true_and]
    exact SuG.freshAll (h.del p) fun q hq => hp q (List.mem_cons_of_mem _ hq)

theorem SuG.ap {x : FVarId} (hx : isG x = true) : ∀ {σ : Su}, SuG σ → ap σ x = x
  | .nil, _ => rfl
  | .cons (a, b) σ, h => by
    have h1 := (h (a, b) List.mem_cons_self).1
    have e : (a == x) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; rw [hx] at h1; cases h1
    rw [Middle.Inline.Arr.Copy.ap, e]
    exact SuG.ap hx fun e he => h e (List.mem_cons_of_mem _ he)

section
variable (K E : List Name)

theorem gA_tag (a : Alt .impure) : ctorTag? (Middle.Glob.gA K E a) = ctorTag? a := by cases a <;> rfl

theorem gAl_map : ∀ l : List (Alt .impure), Middle.Glob.gAl K E l = l.map (Middle.Glob.gA K E)
  | .nil => by rw [Middle.Glob.gAl]; rfl
  | .cons a l => by rw [Middle.Glob.gAl, gAl_map l]; rfl

/-- What P5 makes of an operand: a copy of the parameter of a constant, or no copy. -/
theorem gLV_copy {T : TEnv} {t : RTy} {v : LetValue .impure} (h : scV false T t v = true) :
    (∃ f, Middle.Glob.gLV K E v = .fvar (gOf f) #[]) ∨ isCopy (Middle.Glob.gLV K E v) = none := by
  have h0 := isCopy_none h
  unfold Middle.Glob.gLV
  split
  · split
    · exact .inl ⟨_, rfl⟩
    · split <;> exact .inr rfl
  · split <;> exact .inr rfl
  · exact .inr h0

mutual
theorem ok_glob : ∀ (c : Code .impure) (T : TEnv) (J : JAr) (σ : Su), SuG σ → Middle.Glob.bOKC c = true → scC false T J c = true →
    okC σ (Middle.Glob.gC K E c) = true
  | .let d k, T, J, σ, h, hb, hs => by
    rw [scC] at hs
    rw [Middle.Glob.bOKC, Bool.and_eq_true, Bool.not_eq_true'] at hb
    split at hs
    · rw [Bool.and_eq_true] at hs
      rw [Middle.Glob.gC, okC]
      dsimp only
      rcases gLV_copy K E hs.1 with ⟨f, e⟩ | e
      · rw [e]
        refine ok_glob k _ _ _ (fun e he => ?_) hb.2 hs.2
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨hb.1, by rw [SuG.ap (isG_gOf f) h]; exact isG_gOf f⟩
        · exact h.del _ e he
      · rw [e]
        dsimp only
        rw [h.fresh hb.1, Bool.true_and]
        exact ok_glob k _ _ _ (h.del _) hb.2 hs.2
    · cases hs
  | .jp (.mk j b ps t v) k, T, J, σ, h, hb, hs => by
    rw [scC, Bool.and_eq_true, Bool.and_eq_true] at hs
    rw [Middle.Glob.bOKC] at hb
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    have hp : ∀ p ∈ ps.toList.map (·.fvarId), isG p = false := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      simpa using List.all_eq_true.1 hb.1.1.2 q hq
    rw [Middle.Glob.gC, okC, h.freshAll hp, h.fresh hb.1.1.1, ok_glob v _ _ _ (SuG.delAll (σ := σ) _ h) hb.1.2 hs.1.2, Bool.true_and, Bool.true_and]
    exact ok_glob k _ _ _ (h.del _) hb.2 hs.2
  | .cases (.mk tn t x ⟨l⟩), T, J, σ, h, hb, hs => by
    rw [scC, Bool.and_eq_true] at hs
    rw [Middle.Glob.bOKC, Middle.Glob.bOKAs] at hb
    rw [Middle.Glob.gC, Middle.Glob.gAs, okC, okAs]
    exact okAl_glob l T J σ h hb hs.2
  | .uset _ _ _ _ _, _, _, _, _, _, h => by simp [scC] at h
  | .sset _ _ _ _ _ _ _, _, _, _, _, _, h => by simp [scC] at h
  | .inc _ _ _ _ _ _, _, _, _, _, _, h => by simp [scC] at h
  | .dec _ _ _ _ _ _ _, _, _, _, _, _, h => by simp [scC] at h
  | .jmp _ _, _, _, _, _, _, _ => by simp [Middle.Glob.gC, okC]
  | .return _, _, _, _, _, _, _ => by simp [Middle.Glob.gC, okC]
  | .unreach _, _, _, _, _, _, _ => by simp [Middle.Glob.gC, okC]
  | .fun _ _ h, _, _, _, _, _, _ => nomatch h
  | .oset _ _ _ _ _, _, _, _, _, _, h => by simp [scC] at h
  | .setTag _ _ _ _, _, _, _, _, _, h => by simp [scC] at h
  | .del _ _ _, _, _, _, _, _, h => by simp [scC] at h

theorem okAl_glob : ∀ (l : List (Alt .impure)) (T : TEnv) (J : JAr) (σ : Su), SuG σ → Middle.Glob.bOKAl l = true → scAl false T J l = true →
    okAl σ (Middle.Glob.gAl K E l) = true
  | .nil, _, _, _, _, _, _ => by rw [Middle.Glob.gAl, okAl]
  | .cons a l, T, J, σ, h, hb, hs => by
    rw [scAl, Bool.and_eq_true] at hs
    rw [Middle.Glob.bOKAl, Bool.and_eq_true] at hb
    rw [Middle.Glob.gAl, okAl, okA_glob a T J σ h hb.1 hs.1, okAl_glob l T J σ h hb.2 hs.2]; rfl

theorem okA_glob : ∀ (a : Alt .impure) (T : TEnv) (J : JAr) (σ : Su), SuG σ → Middle.Glob.bOKA a = true → scA false T J a = true →
    okA σ (Middle.Glob.gA K E a) = true
  | .ctorAlt _ c _, T, J, σ, h, hb, hs => by rw [Middle.Glob.gA, okA]; exact ok_glob c T J σ h (by simpa [Middle.Glob.bOKA] using hb) hs
  | .default c, T, J, σ, h, hb, hs => by rw [Middle.Glob.gA, okA]; exact ok_glob c T J σ h (by simpa [Middle.Glob.bOKA] using hb) hs
  | .alt _ _ _ h, _, _, _, _, _, _ => nomatch h
end

/-- The parameters of the constants are in scope. -/
def GIn (T : TEnv) : Prop := ∀ c ∈ K, T.find (gOf c) = some .obj

variable {K}

theorem GIn.cons {T : TEnv} (h : GIn K T) {x : FVarId} (hx : isG x = false) (t : RTy) : GIn K (List.cons (x, t) T) := fun c hc => by
  rw [find_cons, ite_eq_right (ne_gOf_of_isG hx c)]; exact h c hc

theorem GIn.label {T : TEnv} (h : GIn K T) {x : FVarId} (hx : isG x = false) : GIn K (T.filter fun q => q.1 != x) := fun c hc => by
  rw [find_filter, ite_eq_right (Ne.symm (ne_gOf_of_isG hx c))]; exact h c hc

theorem GIn.params : ∀ {ps : List FVarId} {T : TEnv}, GIn K T → (∀ p ∈ ps, isG p = false) → GIn K (tParams T ps)
  | .nil, _, h, _ => h
  | .cons p ps, _, h, hp => by
    rw [tParams_cons]
    exact GIn.params (h.cons (hp p List.mem_cons_self) .obj) fun q hq => hp q (List.mem_cons_of_mem _ hq)

theorem GIn.args {T : TEnv} (h : GIn K T) {as : Array (Arg .impure)} (ha : allObj T as = true) : allObj T (Middle.Glob.gArgs K ++ as) = true := by
  refine allObj_append (List.all_eq_true.2 fun a hm => ?_) ha
  unfold Middle.Glob.gArgs at hm
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (show a ∈ List.map _ _ from hm)
  exact decide_eq_true (h c hc)

variable {E}

theorem scV_glob {T T' : TEnv} {J J' : JAr} (hw : Wk (fun _ => False) T T' J J') (hK : ∀ c ∈ K, boolW c = false) {t : RTy} {v : LetValue .impure}
    (hG : GIn K T' ∨ Middle.Glob.usesLV K E v = false) (hv : scV false T t v = true) : scV true T' t (Middle.Glob.gLV K E v) = true := by
  have hv' : scV false T' t v = true := hw.val (fun _ h => h.elim) hv
  have hz : ∀ v : LetValue .impure, scV false T' t v = true → scV true T' t v = true := by
    intro v h
    cases v with
    | fvar g as =>
      simp only [scV, Bool.and_eq_true, Bool.or_eq_true, Bool.false_and, Bool.true_and] at h ⊢
      exact ⟨⟨h.1.1, .inl (h.1.2.resolve_right Bool.false_ne_true)⟩, h.2⟩
    | lit l => cases l <;> exact h
    | _ => exact h
  unfold Middle.Glob.gLV
  split
  · rename_i f args hh
    simp only [scV] at hv'
    rw [Bool.and_eq_true] at hv'
    split
    · rename_i hc
      rw [Bool.and_eq_true] at hc
      have hf : f ∈ K := List.contains_iff_mem.1 hc.2
      have hG := hG.resolve_right (by simp only [Middle.Glob.usesLV, hc.1, hc.2]; simp)
      have ht : t = .obj := by
        have h1 := hv'.2
        rw [hK f hf, Bool.or_false] at h1
        exact of_decide_eq_true h1
      subst ht
      simp [scV, hG f hf, allObj]
    · split
      · rename_i he
        have hG := hG.resolve_right (by simp only [Middle.Glob.usesLV, he]; simp)
        simp only [scV]
        rw [Bool.and_eq_true]
        exact ⟨hG.args hv'.1, hv'.2⟩
      · exact hz _ (by simp only [scV]; rw [Bool.and_eq_true]; exact hv')
  · rename_i f args hh
    split
    · rename_i he
      have hG := hG.resolve_right (by simp only [Middle.Glob.usesLV, he]; simp)
      simp only [scV, Bool.and_eq_true] at hv' ⊢
      exact ⟨hG.args hv'.1, hv'.2⟩
    · exact hz _ hv'
  · exact hz _ hv'

mutual
/-- **The code after P5 is in scope**, with the parameters of the constants if it needs them. -/
theorem sc_glob (hK : ∀ c ∈ K, boolW c = false) : ∀ (c : Code .impure) (T T' : TEnv) (J J' : JAr), Wk (fun _ => False) T T' J J' →
    (GIn K T' ∨ Middle.Glob.usesC K E c = false) → Middle.Glob.bOKC c = true → scC false T J c = true → scC true T' J' (Middle.Glob.gC K E c) = true
  | .let d k, T, T', J, J', h, hG, hb, hs => by
    rw [scC] at hs
    rw [Middle.Glob.bOKC, Bool.and_eq_true, Bool.not_eq_true'] at hb
    rw [Middle.Glob.usesC, Bool.or_eq_false_iff] at hG
    split at hs
    · rename_i t ht
      rw [Bool.and_eq_true] at hs
      rw [Middle.Glob.gC, scC]
      simp only [ht, Bool.and_eq_true]
      exact ⟨scV_glob h hK (hG.imp id (·.1)) hs.1, sc_glob hK k _ _ _ _ (h.cons d.fvarId t) (hG.imp (fun g => g.cons hb.1 t) (·.2)) hb.2 hs.2⟩
    · cases hs
  | .jp (.mk j b ps t v) k, T, T', J, J', h, hG, hb, hs => by
    rw [scC, Bool.and_eq_true, Bool.and_eq_true] at hs
    rw [Middle.Glob.bOKC] at hb
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    rw [Middle.Glob.usesC, Bool.or_eq_false_iff] at hG
    have hp : ∀ p ∈ ps.toList.map (·.fvarId), isG p = false := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      simpa using List.all_eq_true.1 hb.1.1.2 q hq
    rw [Middle.Glob.gC, scC, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hs.1.1, sc_glob hK v _ _ _ _ h.params (hG.imp (fun g => g.params hp) (·.1)) hb.1.2 hs.1.2⟩,
      sc_glob hK k _ _ _ _ (h.label j ps.size) (hG.imp (fun g => g.label hb.1.1.1) (·.2)) hb.2 hs.2⟩
  | .cases (.mk tn t x ⟨l⟩), T, T', J, J', h, hG, hb, hs => by
    rw [scC, Bool.and_eq_true, Bool.and_eq_true] at hs
    rw [Middle.Glob.bOKC, Middle.Glob.bOKAs] at hb
    rw [Middle.Glob.usesC, Middle.Glob.usesAs] at hG
    rw [Middle.Glob.gC, Middle.Glob.gAs, scC, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, scAl_glob hK l T T' J J' h hG hb hs.2⟩
    · dsimp only; rw [gAl_map, scX_map tn _ (gA_tag K E)]
      have h1 := hs.1.1
      cases hx : T.find x with
      | none => rw [hx] at h1; cases h1
      | some u => rw [hx] at h1; rw [h.ty x u id hx]; exact h1
    · dsimp only; rw [gAl_map, tags_map _ (gA_tag K E)]; exact hs.1.2
  | .uset _ _ _ _ _, _, _, _, _, _, _, _, h => by simp [scC] at h
  | .sset _ _ _ _ _ _ _, _, _, _, _, _, _, _, h => by simp [scC] at h
  | .inc _ _ _ _ _ _, _, _, _, _, _, _, _, h => by simp [scC] at h
  | .dec _ _ _ _ _ _ _, _, _, _, _, _, _, _, h => by simp [scC] at h
  | .jmp j as, _, _, _, _, h, _, _, hs => by
    rw [scC, Bool.and_eq_true] at hs
    rw [Middle.Glob.gC, scC, Bool.and_eq_true]
    · exact ⟨decide_eq_true (h.lb j _ id (of_decide_eq_true hs.1)), h.args (fun _ h => h.elim) hs.2⟩
    all_goals simp
  | .return x, _, _, _, _, h, _, _, hs => by
    rw [scC] at hs
    rw [Middle.Glob.gC, scC]
    · exact decide_eq_true (h.ty x _ id (of_decide_eq_true hs))
    all_goals simp
  | .unreach _, _, _, _, _, _, _, _, _ => by simp [Middle.Glob.gC, scC]
  | .fun _ _ h, _, _, _, _, _, _, _, _ => nomatch h
  | .oset _ _ _ _ _, _, _, _, _, _, _, _, h => by simp [scC] at h
  | .setTag _ _ _ _, _, _, _, _, _, _, _, h => by simp [scC] at h
  | .del _ _ _, _, _, _, _, _, _, _, h => by simp [scC] at h

theorem scAl_glob (hK : ∀ c ∈ K, boolW c = false) : ∀ (l : List (Alt .impure)) (T T' : TEnv) (J J' : JAr), Wk (fun _ => False) T T' J J' →
    (GIn K T' ∨ Middle.Glob.usesAl K E l = false) → Middle.Glob.bOKAl l = true → scAl false T J l = true → scAl true T' J' (Middle.Glob.gAl K E l) = true
  | .nil, _, _, _, _, _, _, _, _ => by rw [Middle.Glob.gAl, scAl]
  | .cons a l, T, T', J, J', h, hG, hb, hs => by
    rw [scAl, Bool.and_eq_true] at hs
    rw [Middle.Glob.bOKAl, Bool.and_eq_true] at hb
    rw [Middle.Glob.usesAl, Bool.or_eq_false_iff] at hG
    rw [Middle.Glob.gAl, scAl, Bool.and_eq_true]
    exact ⟨scA_glob hK a T T' J J' h (hG.imp id (·.1)) hb.1 hs.1, scAl_glob hK l T T' J J' h (hG.imp id (·.2)) hb.2 hs.2⟩

theorem scA_glob (hK : ∀ c ∈ K, boolW c = false) : ∀ (a : Alt .impure) (T T' : TEnv) (J J' : JAr), Wk (fun _ => False) T T' J J' →
    (GIn K T' ∨ Middle.Glob.usesA K E a = false) → Middle.Glob.bOKA a = true → scA false T J a = true → scA true T' J' (Middle.Glob.gA K E a) = true
  | .ctorAlt _ c _, T, T', J, J', h, hG, hb, hs => by
    rw [Middle.Glob.gA]; exact sc_glob hK c T T' J J' h (by simpa [Middle.Glob.usesA] using hG) (by simpa [Middle.Glob.bOKA] using hb) hs
  | .default c, T, T', J, J', h, hG, hb, hs => by
    rw [Middle.Glob.gA]; exact sc_glob hK c T T' J J' h (by simpa [Middle.Glob.usesA] using hG) (by simpa [Middle.Glob.bOKA] using hb) hs
  | .alt _ _ _ h, _, _, _, _, _, _, _, _ => nomatch h
end
end

/-! ### The whole program -/

theorem scV_z {T : TEnv} {t : RTy} {v : LetValue .impure} (h : scV false T t v = true) : scV true T t v = true := by
  cases v with
  | fvar g as =>
    simp only [scV, Bool.and_eq_true, Bool.or_eq_true, Bool.false_and, Bool.true_and] at h ⊢
    exact ⟨⟨h.1.1, .inl (h.1.2.resolve_right Bool.false_ne_true)⟩, h.2⟩
  | lit l => cases l <;> exact h
  | _ => exact h

mutual
theorem scC_z : ∀ (c : Code .impure) (T : TEnv) (J : JAr), scC false T J c = true → scC true T J c = true
  | .let d k, T, J, hs => by
    rw [scC] at hs ⊢
    split at hs
    · simp only [Bool.and_eq_true] at hs ⊢; exact ⟨scV_z hs.1, scC_z k _ _ hs.2⟩
    · cases hs
  | .jp (.mk j b ps t v) k, T, J, hs => by
    rw [scC, Bool.and_eq_true, Bool.and_eq_true] at hs ⊢
    exact ⟨⟨hs.1.1, scC_z v _ _ hs.1.2⟩, scC_z k _ _ hs.2⟩
  | .cases (.mk tn t x ⟨l⟩), T, J, hs => by
    rw [scC, Bool.and_eq_true] at hs ⊢
    exact ⟨hs.1, scAl_z l T J hs.2⟩
  | .uset _ _ _ _ _, _, _, h => by simp [scC] at h
  | .sset _ _ _ _ _ _ _, _, _, h => by simp [scC] at h
  | .inc _ _ _ _ _ _, _, _, h => by simp [scC] at h
  | .dec _ _ _ _ _ _ _, _, _, h => by simp [scC] at h
  | .jmp _ _, _, _, h => by rw [scC] at h ⊢; exact h
  | .return _, _, _, h => by rw [scC] at h ⊢; exact h
  | .unreach _, _, _, _ => by simp [scC]
  | .fun _ _ h, _, _, _ => nomatch h
  | .oset _ _ _ _ _, _, _, h => by simp [scC] at h
  | .setTag _ _ _ _, _, _, h => by simp [scC] at h
  | .del _ _ _, _, _, h => by simp [scC] at h

theorem scAl_z : ∀ (l : List (Alt .impure)) (T : TEnv) (J : JAr), scAl false T J l = true → scAl true T J l = true
  | .nil, _, _, _ => by rw [scAl]
  | .cons a l, T, J, hs => by
    rw [scAl, Bool.and_eq_true] at hs ⊢
    exact ⟨scA_z a T J hs.1, scAl_z l T J hs.2⟩

theorem scA_z : ∀ (a : Alt .impure) (T : TEnv) (J : JAr), scA false T J a = true → scA true T J a = true
  | .ctorAlt _ c _, T, J, hs => scC_z c T J hs
  | .default c, T, J, hs => scC_z c T J hs
  | .alt _ _ _ h, _, _, _ => nomatch h
end

theorem scD_z {d : Decl .impure} (h : scD false d = true) : scD true d = true :=
  let ⟨h1, h2, h3⟩ := scD_iff.1 h
  scD_iff.2 ⟨h1, h2, scC_z _ _ _ h3⟩

/-- The variables of a list of parameters. -/
theorem find_params_nil : ∀ {ps : List FVarId} {x : FVarId} {t : RTy}, (tParams List.nil ps).find x = some t → x ∈ ps ∧ t = .obj := by
  intro ps x t h
  by_cases hx : x ∈ ps
  · rw [find_tParams hx] at h; cases h; exact ⟨hx, rfl⟩
  · exfalso
    unfold tParams TEnv.find at h
    obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.1 h
    have h1 := List.mem_of_find?_eq_some he
    simp only [List.append_nil, List.mem_reverse, List.mem_map] at h1
    obtain ⟨y, hy, rfl⟩ := h1
    have h2 : y = x := by simpa using List.find?_some he
    exact hx (h2 ▸ hy)

theorem find_tParams_not {x : FVarId} : ∀ {ps : List FVarId} {T : TEnv}, x ∉ ps → (tParams T ps).find x = T.find x
  | .nil, _, _ => rfl
  | .cons p ps, _, h => by
    rw [tParams_cons, find_tParams_not fun h' => h (List.mem_cons_of_mem _ h'), find_cons, ite_eq_right]
    rintro rfl; exact h List.mem_cons_self

theorem initCode_sc {k : Code .impure} : ∀ (L : List Name) (T : TEnv), scC true (tParams T (L.map gOf)) JAr.nil k = true →
    scC true T JAr.nil (Middle.Glob.initCode L k) = true
  | .nil, _, h => h
  | .cons c L, T, h => by
    rw [List.map_cons, tParams_cons] at h
    rw [Middle.Glob.initCode]
    show scC true T JAr.nil (.let { fvarId := gOf c, binderName := `x, type := tobjTy, value := .fap c #[] } (Middle.Glob.initCode L k)) = true
    have ho : rtyOf tobjTy = .ok .obj := rfl
    have hJ : off1 JAr.nil (gOf c) = JAr.nil := by funext i; simp [off1, JAr.off, JAr.nil]
    rw [scC]
    simp only [ho, Bool.and_eq_true]
    exact ⟨by simp [scV, allObj], by rw [hJ]; exact initCode_sc L _ h⟩

theorem initCode_ok {k : Code .impure} (h : okC List.nil k = true) : ∀ L : List Name, okC List.nil (Middle.Glob.initCode L k) = true
  | .nil => h
  | .cons c L => by
    rw [Middle.Glob.initCode]
    show okC List.nil (.let { fvarId := gOf c, binderName := `x, type := tobjTy, value := .fap c #[] } (Middle.Glob.initCode L k)) = true
    rw [okC]
    exact initCode_ok h L

/-- The selected constants are functions of the program. -/
theorem selK_names (P : LcnfProof.Impure.IProg) (names : List Name) : ∀ c ∈ Middle.Glob.selK P names, c ∈ names := by
  have key : ∀ (l : List Name) (K : List Name), (∀ c ∈ K, c ∈ names) → (∀ c ∈ l, c ∈ names) →
      ∀ c ∈ l.foldl (fun K c => if K.length < Middle.Glob.maxK && Middle.Glob.constOK P K c then K ++ [c] else K) K, c ∈ names := by
    intro l
    induction l with
    | nil => intro K hK _ c hc; exact hK c hc
    | cons a l ih =>
      intro K hK hl
      rw [List.foldl_cons]
      refine ih _ ?_ fun c hc => hl c (List.mem_cons_of_mem _ hc)
      split
      · intro c hc
        rcases List.mem_append.1 hc with hc | hc
        · exact hK c hc
        · rw [List.mem_singleton.1 hc]; exact hl a List.mem_cons_self
      · exact hK
  exact key names List.nil (fun _ h => nomatch h) fun _ h => h

theorem okDecl_plain {d : Decl .impure} (h : scD false d = true) : okDecl d = true := by
  obtain ⟨-, -, h3⟩ := scD_iff.1 h
  unfold bodyD at h3
  unfold okDecl
  split
  · rename_i b hv; rw [hv] at h3; exact ok_plain b _ _ h3
  · rfl

/-- **P5 on a function**: the scope, and the test of the removal of copies. `E` has every function that reads a constant. -/
theorem scD_glob {K E : List Name} {d : Decl .impure} (hK : ∀ c ∈ K, boolW c = false) (h : scD false d = true) (hb : Middle.Glob.bOKD d = true)
    (hE : Middle.Glob.ext K d.name = false ∨ E.contains d.name = true ∨ Middle.Glob.usesD K E d = false) :
    scD true (Middle.Glob.gDecl K E d) = true ∧ okDecl (Middle.Glob.gDecl K E d) = true := by
  obtain ⟨h1, h2, h3⟩ := scD_iff.1 h
  unfold Middle.Glob.bOKD at hb
  rw [Bool.and_eq_true] at hb
  have hps : ∀ p ∈ declParams d, isG p = false := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    simpa using List.all_eq_true.1 hb.1 q hq
  unfold Middle.Glob.gDecl
  split
  · exact ⟨scD_z h, okDecl_plain h⟩
  · rename_i hc
    unfold bodyD at h3
    cases hv : d.value with
    | extern e =>
      rw [hv] at h3
      split
      · exact ⟨scD_iff.2 ⟨h1, h2, scC_z _ _ _ h3⟩, rfl⟩
      · split
        · refine ⟨scD_iff.2 ⟨?_, h2, ?_⟩, rfl⟩
          · show ((Middle.Glob.gParams K ++ d.params).toList.all fun p => Live.Reu.isObjTy p.type) = true
            rw [Array.toList_append, List.all_append, h1, Bool.and_true]
            refine List.all_eq_true.2 fun p hp => ?_
            unfold Middle.Glob.gParams at hp
            obtain ⟨c, -, rfl⟩ := List.mem_map.1 (show p ∈ List.map _ _ from hp)
            rfl
          · have h4 := scC_z _ _ _ h3
            rw [scC] at h4
            obtain ⟨hm, -⟩ := find_params_nil (of_decide_eq_true h4)
            show scC true (tParams List.nil (declParams { d with params := Middle.Glob.gParams K ++ d.params, value := .extern e })) JAr.nil (.return ⟨.anonymous⟩) = true
            rw [scC]
            refine decide_eq_true (find_tParams ?_)
            unfold declParams at hm ⊢
            rw [Array.toList_append, List.map_append]
            exact List.mem_append_right _ hm
        · exact ⟨scD_iff.2 ⟨h1, h2, scC_z _ _ _ h3⟩, rfl⟩
    | code b =>
      rw [hv] at h3 hb
      have hb2 : Middle.Glob.bOKC b = true := hb.2
      split
      · -- the main function
        refine ⟨scD_iff.2 ⟨h1, h2, ?_⟩, initCode_ok (ok_glob K E b _ _ _ (fun _ h => nomatch h) hb2 h3) K⟩
        refine initCode_sc K _ (sc_glob hK b _ _ _ _ ⟨fun x t _ hx => ?_, fun _ _ _ h => h⟩ (.inl fun c hc => ?_) hb2 h3)
        · obtain ⟨hm, rfl⟩ := find_params_nil hx
          have hno : x ∉ K.map Middle.Glob.gOf := by
            intro hm'
            obtain ⟨c, -, rfl⟩ := List.mem_map.1 hm'
            have := hps _ hm
            rw [isG_gOf] at this; cases this
          exact (find_tParams_not hno).trans hx
        · exact find_tParams (List.mem_map_of_mem hc)
      · rename_i hmain
        split
        · -- a function with the parameters of the constants
          refine ⟨scD_iff.2 ⟨?_, h2, ?_⟩, ok_glob K E b _ _ _ (fun _ h => nomatch h) hb2 h3⟩
          · show ((Middle.Glob.gParams K ++ d.params).toList.all fun p => Live.Reu.isObjTy p.type) = true
            rw [Array.toList_append, List.all_append, h1, Bool.and_true]
            refine List.all_eq_true.2 fun p hp => ?_
            unfold Middle.Glob.gParams at hp
            obtain ⟨c, -, rfl⟩ := List.mem_map.1 (show p ∈ List.map _ _ from hp)
            rfl
          · have e : declParams { d with params := Middle.Glob.gParams K ++ d.params, value := .code (Middle.Glob.gC K E b) } = K.map Middle.Glob.gOf ++ declParams d := by
              unfold declParams Middle.Glob.gParams
              simp [LcnfProof.PassB.mkParam, Function.comp_def]
            show scC true (tParams List.nil (declParams { d with params := Middle.Glob.gParams K ++ d.params, value := .code (Middle.Glob.gC K E b) })) JAr.nil
              (Middle.Glob.gC K E b) = true
            rw [e]
            refine sc_glob hK b _ _ _ _ ⟨fun x t _ hx => ?_, fun _ _ _ h => h⟩ (.inl fun c hc => ?_) hb2 h3
            · obtain ⟨hm, rfl⟩ := find_params_nil hx
              exact find_tParams (List.mem_append_right _ hm)
            · exact find_tParams (List.mem_append_left _ (List.mem_map_of_mem hc))
        · rename_i hne
          refine ⟨scD_iff.2 ⟨h1, h2, ?_⟩, ok_glob K E b _ _ _ (fun _ h => nomatch h) hb2 h3⟩
          refine sc_glob hK b _ _ _ _ ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩ (.inr ?_) hb2 h3
          rcases hE with he | he | he
          · unfold Middle.Glob.ext at he
            rw [Bool.not_eq_true] at hc
            rw [hc, Bool.not_false, Bool.true_and] at he
            exact absurd (by simpa using he) (by simpa using hmain)
          · exact absurd he hne
          · unfold Middle.Glob.usesD at he
            rw [hv] at he; exact he

/-- **P5 on the program.** -/
theorem scDs_glob {ds : Array (Decl .impure)} (h : scDs false ds) (hn : ∀ d ∈ ds.toList, boolW d.name = false) :
    scDs true (Middle.M4.Glob.globDsP Middle.M4.PB ds) ∧ (Middle.M4.Glob.globDsP Middle.M4.PB ds).all okDecl = true := by
  unfold Middle.M4.Glob.globDsP
  split
  · rename_i hok
    have hK : ∀ c ∈ Middle.M4.Glob.kOfP Middle.M4.PB ds, boolW c = false := by
      intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (selK_names _ _ c hc)
      exact hn d hd
    have hE : ∀ d ∈ ds.toList, Middle.Glob.ext (Middle.M4.Glob.kOfP Middle.M4.PB ds) d.name = false ∨ (Middle.M4.Glob.eOfP Middle.M4.PB ds).contains d.name = true ∨
        Middle.Glob.usesD (Middle.M4.Glob.kOfP Middle.M4.PB ds) (Middle.M4.Glob.eOfP Middle.M4.PB ds) d = false := by
      intro d hd
      unfold Middle.M4.Glob.eOfP
      dsimp only
      split
      · rename_i hcl
        have h1 := Array.all_eq_true_iff_forall_mem.1 hcl d (Array.mem_toList_iff.1 hd)
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
        exact h1.elim (fun h => h.elim .inl fun h => .inr (.inl h)) fun h => .inr (.inr h)
      · exact .inr (.inl (List.contains_iff_mem.2 (List.mem_map_of_mem hd)))
    have key := fun d (hd : d ∈ ds.toList) => scD_glob hK (h d hd) (Array.all_eq_true_iff_forall_mem.1 hok d (Array.mem_toList_iff.1 hd)) (hE d hd)
    refine ⟨fun d' hd' => ?_, Array.all_eq_true_iff_forall_mem.2 fun d' hd' => ?_⟩
    · rw [Array.toList_map] at hd'
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
      exact (key d hd).1
    · obtain ⟨d, hd, rfl⟩ := Array.mem_map.1 hd'
      exact (key d (Array.mem_toList_iff.2 hd)).2
  · exact ⟨fun d hd => scD_z (h d hd), Array.all_eq_true_iff_forall_mem.2 fun d hd => okDecl_plain (h d (Array.mem_toList_iff.2 hd))⟩

theorem gDecl_name (K E : List Name) (d : Decl .impure) : (Middle.Glob.gDecl K E d).name = d.name := by
  unfold Middle.Glob.gDecl; split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- **The scope after the passes P1 to P5.** -/
theorem scDs_m4Ds {ds : Array (Decl .impure)} (h : scDs false ds) (hw : WfPure (Middle.M4.m4Ds ds)) :
    scDs true (Middle.M4.m4Ds ds) ∧ (Middle.M4.m4Ds ds).all okDecl = true := by
  have h4 := scDs_dead (scDs_uncurry (spec := true) (scDs_uncurry (spec := false) (scDs_known h)))
  refine scDs_glob h4 fun d hd => ?_
  have hN := hw.wcheck
  unfold wcheck at hN
  rw [Bool.and_eq_true] at hN
  have hm : ∃ d' ∈ (Middle.M4.m4Ds ds).toList, d'.name = d.name := by
    unfold Middle.M4.m4Ds Middle.M4.Glob.globDsP
    split
    · rw [Array.toList_map]
      exact ⟨_, List.mem_map_of_mem hd, gDecl_name _ _ d⟩
    · exact ⟨d, hd, rfl⟩
  obtain ⟨d', hd', e⟩ := hm
  have h1 := List.all_eq_true.1 hN.2 d' hd'
  rw [Bool.and_eq_true, Bool.not_eq_true', e] at h1
  rw [← Bool.not_eq_true]
  intro hc
  unfold boolW at hc
  obtain ⟨op, ho, h2⟩ := List.any_eq_true.1 hc
  rw [Bool.and_eq_true] at h2
  have h3 : (AsmNat.natOps.any fun op => op.name == d.name) = true := List.any_eq_true.2 ⟨op, ho, h2.2⟩
  rw [h1.1] at h3; cases h3

end Middle.Inline.Accept
