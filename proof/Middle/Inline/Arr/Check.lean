import Middle.Inline.Arr.Entry

/-!
# The linked program and its check

* `linkD`: the linked program of the declarations `qs`: each entry of the list `ents` (a function of `qs` and its builtin) gets a body that
  calls the builtin; the other declarations stay.
* `linkB`: the check, by evaluation. It has the flow check of pure-veir for the linked program.
* `linkB_sound`: the check and `ListOK` for each entry give the premises `Linked`.
* `sup_call`: a program with more builtins has the same runs.
* **`link_full`**: a run of `qs` with arrays as lists that returns a number is a run of the linked program in `progFull`, which is what the theorems of
  pure-veir start from (`used_rcFrontA_src_start`, `lib_rcFrontA_src_start`).
-/

open Lean Lean.Compiler.LCNF
open PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.ArrFront PureVeir.Proof.ArrFront.Fl
open PureVeir.Proof.RcRlink (Tags KOK tagIn tagsA prms argV)

namespace Middle.Inline.Arr

/-! ## The linked program -/

/-- The entry of the function `g`. -/
def entOf (ents : List (Name × Ent)) (g : Name) : Option Ent := (ents.find? (·.1 == g)).map (·.2)

/-- One declaration of the linked program. -/
def linkQ (ents : List (Name × Ent)) (q : Decl .impure) : Decl .impure :=
  match entOf ents q.name with
  | some e => wrapD e q
  | none => q

/-- **The linked program.** -/
def linkD (ents : List (Name × Ent)) (qs : List (Decl .impure)) : List (Decl .impure) := qs.map (linkQ ents)

/-- The interface as the check sees it: the representations, and the signature of each builtin. -/
structure Sigs where
  reps : List Rep
  sig : Name → Option PrimSig

/-- The tags of the opaque objects: only an entry makes one, in the variable `rV` of its body. -/
def sitesOf (I : Sigs) (ents : List (Name × Ent)) : Sites where
  reps := I.reps
  tag _ y := match ents.find? fun q => decide (rV q.1 = y) with
    | some q => ((I.sig q.2.b).bind (·.res)).getD .anonymous
    | none => .anonymous

theorem sitesOf_ent {I : Sigs} {ents : List (Name × Ent)} {g : Name} {e : Ent} (h : entOf ents g = some e) {S : PrimSig} (hS : I.sig e.b = some S)
    (i : Name) (o : Name) (ho : S.res = some o) : (sitesOf I ents).tag i (rV g) = o := by
  obtain ⟨q, h1, h2⟩ := Option.map_eq_some_iff.1 h
  have h3 : (fun q : Name × Ent => decide (rV q.1 = rV g)) = fun q => q.1 == g := by
    funext q; rw [Bool.eq_iff_iff]; simp [rV]
  simp only [sitesOf, h3, h1, h2, hS, Option.bind_some, ho, Option.getD_some]

/-! ## The check -/

/-- The check of one declaration: the builtin of an entry has a signature, and the variables of its body are different. -/
def declB (I : Sigs) (ents : List (Name × Ent)) (q : Decl .impure) : Bool :=
  match entOf ents q.name with
  | some e => (match I.sig e.b with | some S => decide (S.b = e.b) && decide (∀ r ∈ S.uses, Knows I.reps r) | none => false) &&
      decide (declParams q).Nodup && decide (zV q.name ∉ declParams q) && decide (dV q.name ∉ declParams q)
  | none => true

/-- The check of one instance of the table: the parameters of an entry have the right kinds. -/
def instOK (I : Sigs) (A : Tab) (P : IProg) (ents : List (Name × Ent)) (i : Name) : Bool :=
  match entOf ents (fnOf A i) with
  | some e => match I.sig e.b with
    | some S => kindsB A (sitesOf I ents) i (prms P (fnOf A i)) (e.kinds S.kinds) e.m
    | none => false
  | none => true

/-- **The check of a linked program.** -/
def linkB (I : Sigs) (A : Tab) (fuel : Nat) (root : Name) (ents : List (Name × Ent)) (qs : List (Decl .impure)) : Bool :=
  let P := progS (linkD ents qs)
  flowA A fuel root (linkD ents qs) && qs.all (declB I ents) && decide (root ∈ qs.map (·.name)) &&
    (A .insts).all fun | .clo i _ => instOK I A P ents i | _ => true

/-- What `flowA` gives. -/
theorem flOK_of {A : Tab} {fuel : Nat} {root : Name} {ds : List (Decl .impure)} (h : flowA A fuel root ds = true) :
    FlOK ds A ∧ instB A root = true ∧ fnOf A root = root := by
  simp only [flowA, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hA, h1⟩, h2⟩, h3⟩, h4⟩, h⟩ := h
  refine ⟨⟨hA, fun g hg => ?_, opN_both h4.1 h4.2, fun i d b hi hd hb => ⟨fuel, fun q hq => h q (List.mem_flatMap.2 ⟨.clo i 0, ?_, ?_⟩)⟩⟩, h1, h2⟩
  · refine List.find?_eq_none.2 fun d hd hn => ?_
    have := h3 d hd
    rw [beq_iff_eq.1 hn, hg] at this; cases this
  · exact of_decide_eq_true hi
  · simp only [hd, hb]; exact hq

variable {ents : List (Name × Ent)} {qs : List (Decl .impure)}

theorem linkQ_name (q : Decl .impure) : (linkQ ents q).name = q.name := by unfold linkQ; split <;> rfl
theorem linkQ_params (q : Decl .impure) : (linkQ ents q).params = q.params := by unfold linkQ; split <;> rfl

theorem linkD_find (g : Name) : (progS (linkD ents qs)).decl? g = ((IProg.ofDecls qs).decl? g).map (linkQ ents) := by
  show (qs.map (linkQ ents)).find? _ = (qs.find? _).map _
  rw [List.find?_map]
  congr 2
  funext q
  simp [linkQ_name]

theorem natC_noA : ∀ f ∈ natPrimsC, isA f = false := by decide

/-- **The check gives the premises**, up to the code on lists. -/
theorem linkB_sound {I : Sigs} {E : Enc} {A : Tab} {fuel : Nat} {root : Name} (h : linkB I A fuel root ents qs = true)
    (hL : ∀ g e S, entOf ents g = some e → I.sig e.b = some S → ListOK E (progC qs) S.kinds g e) :
    Linked E (progC qs) (linkD ents qs) A (sitesOf I ents)
      (fun g => ∃ q e, (IProg.ofDecls qs).decl? g = some q ∧ entOf ents g = some e) 6 := by
  simp only [linkB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := h
  obtain ⟨hF, -, -⟩ := flOK_of h1
  have hN : ∀ {g q}, (IProg.ofDecls qs).decl? g = some q → q ∈ qs ∧ q.name = g := fun h => IProg.ofDecls_decl h
  refine ⟨hF, ?_, ?_, ?_, ?_⟩
  · intro g d hg hd
    rw [linkD_find] at hd
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hd
    obtain ⟨hm, rfl⟩ := hN hq
    have hn : entOf ents q.name = none := by
      cases he : entOf ents q.name with
      | none => rfl
      | some b => exact absurd ⟨q, b, hq, he⟩ hg
    have e : linkQ ents q = q := by unfold linkQ; rw [hn]
    rw [e]; exact hq
  · intro g hd
    rw [linkD_find, Option.map_eq_none_iff] at hd
    refine ⟨hd, fun p hp => ?_⟩
    simp only [progC] at hp
    split at hp
    · rename_i hf
      exact ⟨natC_noA g hf, by rw [progL_prim]; simp [hf, hp]⟩
    · cases hp
  · intro g ar har
    unfold IProg.arity? at har ⊢
    rw [linkD_find]
    show (match ((IProg.ofDecls qs).decl? g).map (linkQ ents) with | some d => some d.params.size | none => _) = _
    have har' : (match (IProg.ofDecls qs).decl? g with | some d => some d.params.size | none => ((progC qs).prim? g).map (·.1)) = some ar := har
    cases hq : (IProg.ofDecls qs).decl? g with
    | some q => rw [hq] at har'; simpa [linkQ_params] using har'
    | none =>
      rw [hq] at har'
      simp only [Option.map_none]
      simp only [progC] at har'
      split at har'
      · rename_i hf
        rw [progS_prim (natC_noA g hf), progL_prim]; simpa [hf] using har'
      · cases har'
  · rintro g ⟨q, b, hq, hb⟩ i hi hg n vs w hps hr
    obtain ⟨hm, hqn⟩ := hN hq
    have h5 := h2 q hm
    rw [← hqn] at hb
    simp only [declB, hb, Bool.and_eq_true, decide_eq_true_eq] at h5
    obtain ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩ := h5
    obtain ⟨S, hS, h5, h9⟩ : ∃ S, I.sig b.b = some S ∧ S.b = b.b ∧ ∀ r ∈ S.uses, Knows I.reps r := by
      cases hS : I.sig b.b with
      | none => rw [hS] at h5; cases h5
      | some S =>
        rw [hS] at h5
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
        exact ⟨S, rfl, h5⟩
    have hd : (progS (linkD ents qs)).decl? g = some (wrapD b q) := by
      rw [linkD_find, hq]; simp only [Option.map_some, linkQ, hb]
    have hpr : prms (progS (linkD ents qs)) g = declParams q := by simp only [prms, hd, wrapD_params]
    have hs := sitesOf_ent (I := I) hb hS i
    have hk : kindsB A (sitesOf I ents) i (declParams q) (b.kinds S.kinds) b.m = true := by
      have := h4 _ (of_decide_eq_true hi)
      rw [hqn] at hb
      simpa only [instOK, hg, hb, hS, hpr] using this
    have hl : vs.length = (declParams q).length := by
      have := call_len (P := progC qs) hq hr
      simpa using this
    have hQ := hL g b S (by rw [← hqn]; exact hb) hS
    rw [hpr] at hps
    cases hj : b.j with
    | none => exact entry_direct hF hi hg hd h5 h9 hj h6 h7 hk hs hQ hps hl hr
    | some p => exact entry_field hF hi hg hd h5 h9 hj h6 h7 h8 hk hs hQ hps hl hr

/-! ## More builtins -/

/-- **A program with more builtins has the same runs.** -/
theorem sup_aux {P P' : IProg} (hd : ∀ f, P'.decl? f = P.decl? f) (hp : ∀ f p, P.prim? f = some p → P'.prim? f = some p) : ∀ n,
    (∀ ρ c v, evalCode P n ρ c = .ok v → evalCode P' n ρ c = .ok v) ∧
    (∀ ρ l v, evalLet P n ρ l = .ok v → evalLet P' n ρ l = .ok v) ∧
    (∀ f vs v, callDecl P n f vs = .ok v → callDecl P' n f vs = .ok v) ∧
    (∀ u vs v, applyVal P n u vs = .ok v → applyVal P' n u vs = .ok v) := by
  have har : ∀ f ar, P.arity? f = some ar → P'.arity? f = some ar := by
    intro f ar h
    unfold IProg.arity? at h ⊢
    rw [hd]
    cases hf : P.decl? f with
    | some d => rw [hf] at h; exact h
    | none =>
      rw [hf] at h
      obtain ⟨p, h1, h2⟩ := Option.map_eq_some_iff.1 h
      simp only [hp f p h1, Option.map_some, h2]
  intro n
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _ _ h <;> simp [evalCode, evalLet, callDecl, applyVal] at h
  | succ n ih =>
    obtain ⟨ihC, ihL, ihD, ihA⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ρ c v h
      cases c with
      | «let» d k =>
        rw [evalCode_let] at h ⊢
        obtain ⟨a, ha, hk⟩ := bind_ok_inv h
        rw [ihL _ _ _ ha, Res.bind_ok]; exact ihC _ _ _ hk
      | jp d k => rw [evalCode_jp] at h ⊢; exact ihC _ _ _ h
      | jmp j args =>
        rw [evalCode_jmp] at h ⊢
        obtain ⟨vs, hvs, hb⟩ := bind_ok_inv h
        rw [hvs, Res.bind_ok]
        split at hb
        · split at hb
          · rw [ite_eq_left ‹_›]; exact ihC _ _ _ hb
          · cases hb
        · cases hb
      | cases cs =>
        rw [evalCode_cases] at h ⊢
        split at h
        · split at h
          · exact ihC _ _ _ h
          · cases h
        · cases h
      | «return» x => rw [evalCode_return] at h ⊢; exact h
      | uset x i y k =>
        rw [evalCode_uset] at h ⊢
        obtain ⟨ρ', h1, h2⟩ := bind_ok_inv h
        rw [h1, Res.bind_ok]; exact ihC _ _ _ h2
      | sset x i off y ty k =>
        rw [evalCode_sset] at h ⊢
        obtain ⟨ρ', h1, h2⟩ := bind_ok_inv h
        rw [h1, Res.bind_ok]; exact ihC _ _ _ h2
      | inc x m c p k => rw [evalCode_inc] at h ⊢; exact ihC _ _ _ h
      | dec x m c p o k => rw [evalCode_dec] at h ⊢; exact ihC _ _ _ h
      | _ => simp [evalCode] at h
    · intro ρ l v h
      cases l with
      | lit l => rw [Impure.evalLet_lit] at h ⊢; exact h
      | erased => rw [Impure.evalLet_erased] at h ⊢; exact h
      | ctor i args => rw [Impure.evalLet_ctor] at h ⊢; exact h
      | oproj i x => rw [Impure.evalLet_oproj] at h ⊢; exact h
      | uproj i x => rw [Impure.evalLet_uproj] at h ⊢; exact h
      | sproj m off x => rw [Impure.evalLet_sproj] at h ⊢; exact h
      | fap f args =>
        rw [Impure.evalLet_fap] at h ⊢
        obtain ⟨vs, hvs, hb⟩ := bind_ok_inv h
        rw [hvs, Res.bind_ok]; exact ihD _ _ _ hb
      | pap f args =>
        rw [Impure.evalLet_pap] at h ⊢
        obtain ⟨vs, hvs, hb⟩ := bind_ok_inv h
        rw [hvs, Res.bind_ok]
        cases ha : P.arity? f with
        | none => rw [ha] at hb; cases hb
        | some ar => rw [ha] at hb; rw [har _ _ ha]; exact hb
      | fvar f args =>
        rw [Impure.evalLet_fvar] at h ⊢
        obtain ⟨vs, hvs, hb⟩ := bind_ok_inv h
        rw [hvs, Res.bind_ok]
        split at hb
        · exact ihA _ _ _ hb
        · cases hb
      | _ => simp [evalLet] at h
    · intro f vs v h
      rw [callDecl_succ] at h ⊢
      rw [hd]
      cases hf : P.decl? f with
      | some d =>
        rw [hf] at h
        simp only at h ⊢
        split at h
        · split at h
          · rw [ite_eq_left ‹_›]; exact ihC _ _ _ h
          · cases h
        · cases h
      | none =>
        rw [hf] at h
        simp only at h ⊢
        cases hq : P.prim? f with
        | none => rw [hq] at h; cases h
        | some p => rw [hq] at h; rw [hp f p hq]; exact h
    · intro u vs v h
      cases vs with
      | nil => rw [applyVal_nil] at h ⊢; exact h
      | cons w ws =>
        cases u with
        | pap f us =>
          rw [applyVal_cons] at h ⊢
          cases ha : P.arity? f with
          | none => rw [ha] at h; cases h
          | some ar =>
            rw [ha] at h; rw [har _ _ ha]
            simp only at h ⊢
            split at h
            · rw [ite_eq_left ‹_›]; exact h
            · rw [ite_eq_right ‹_›]
              obtain ⟨x, hr, hk⟩ := bind_ok_inv h
              rw [ihD _ _ _ hr, Res.bind_ok]; exact ihA _ _ _ hk
        | _ => simp [applyVal] at h

/-- **A run with arrays as lists is a run of the linked program** with the builtins of λpure. -/
theorem link_full {I : Sigs} {E : Enc} {A : Tab} {fuel : Nat} {root : Name} (h : linkB I A fuel root ents qs = true)
    (hL : ∀ g e S, entOf ents g = some e → I.sig e.b = some S → ListOK E (progC qs) S.kinds g e) {n k : Nat} (hr : callDecl (progC qs) n root [] = .ok (.num k)) :
    callDecl (progFull (linkD ents qs)) (6 + n) root [] = .ok (.num k) := by
  have h' := h
  simp only [linkB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h'
  obtain ⟨-, h1, h2⟩ := flOK_of h'.1.1.1
  obtain ⟨q, hq, hn⟩ := List.mem_map.1 h'.1.2
  have hroot : ((progS (linkD ents qs)).decl? root).isSome := by
    rw [linkD_find, Option.isSome_map]
    show (qs.find? fun d => d.name == root).isSome
    rw [List.find?_isSome]; exact ⟨q, hq, by simpa using hn⟩
  have h3 := link_run (linkB_sound h hL) h1 h2 hroot hr
  refine (sup_aux (P := progL (linkD ents qs)) (P' := progFull (linkD ents qs)) (fun _ => rfl) (fun f p hp => ?_) (6 + n)).2.2.1 _ _ _ h3
  simp only [progL] at hp
  split at hp
  · exact hp
  · cases hp

end Middle.Inline.Arr
