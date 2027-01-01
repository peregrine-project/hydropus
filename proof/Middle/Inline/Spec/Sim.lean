import Middle.Inline.Spec.Prog
import Middle.M4.GlobSim

/-!
# Specialisation on function arguments: the simulation

The values of the source `progP pr ds` and of the target `PT S T pr ds` are related by `W` (`Val.lean`): where the source has a partial application of `f`, the
target may have one of a copy of `f`. A step of the source with fuel `n` is simulated with some fuel: the target needs more, since a copy builds its known
arguments again.

`CallSim` is the point of the proof: the call of `f` is simulated by the call of `f` in the target, **and by the call of every copy whose
forms the arguments have**. The second part is used for a call that the pass rewrites, and for an application of a partial application of a copy.

`CodeSim` has three environments: `ρ` of the source, `ρ'` of the target, and `ρ₀`, which has the bindings of `ρ` and those that only a copy has. The source runs
in `ρ`; what is known speaks about `ρ₀`.

* `letsPs_run`: from an environment that binds the open places, the start of a copy leads to one that binds the parameters of the function.
* `specWith_num`: **the program with the copies returns the same number**, for every table.

It is not shown that a program that runs forever still does so. No theorem of the route asks for it.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Spec

open LcnfProof.Impure
open Middle.M4 (Prims NumPrims progP ofOption_eq_ok)
open Middle.Known (find?_cons_eq find?_cons_ne)

/-! ## Alternatives -/

theorem ctorSel_spec (on : Bool) (T : Table) (P : IProg) (K : KEnv) (t : Nat) : ∀ l : List (Alt .impure),
    (specAl on T P K l).findSome? (Middle.M4.Known.ctorSel t) = (l.findSome? (Middle.M4.Known.ctorSel t)).map (specC on T P K)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [specAl, specA, List.findSome?_cons, Middle.M4.Known.ctorSel]
      by_cases e : (i.cidx == t) = true
      · simp [e]
      · simp only [e]; exact ctorSel_spec on T P K t l
    | default c =>
      simp only [specAl, specA, List.findSome?_cons, Middle.M4.Known.ctorSel]
      exact ctorSel_spec on T P K t l

theorem defSel_spec (on : Bool) (T : Table) (P : IProg) (K : KEnv) : ∀ l : List (Alt .impure),
    (specAl on T P K l).findSome? Middle.M4.Known.defSel = (l.findSome? Middle.M4.Known.defSel).map (specC on T P K)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [specAl, specA, List.findSome?_cons, Middle.M4.Known.defSel]
      exact defSel_spec on T P K l
    | default c => simp only [specAl, specA, List.findSome?_cons, Middle.M4.Known.defSel, Option.map_some]

theorem evalCode_cases (P : IProg) (n : Nat) (ρ : IEnv) (tn : Name) (rt : Expr) (x : FVarId) (l : List (Alt .impure)) :
    evalCode P (n + 1) ρ (.cases ⟨tn, rt, x, ⟨l⟩⟩) = match (ρ.find? x).bind tagOf with
      | some t => (match altForTag l t with
        | some c => evalCode P n ρ c
        | none => .stuck)
      | none => .stuck := by
  simp only [evalCode]
  rfl

/-- The rewriting commutes with the choice of an alternative. -/
theorem altForTag_spec (on : Bool) (T : Table) (P : IProg) (K : KEnv) (l : List (Alt .impure)) (t : Nat) :
    altForTag (specAl on T P K l) t = (altForTag l t).map (specC on T P K) := by
  rw [Middle.M4.Known.altForTag_eq, Middle.M4.Known.altForTag_eq, ctorSel_spec, defSel_spec]
  cases l.findSome? (Middle.M4.Known.ctorSel t) <;> rfl


/-! ## The statements -/

section Sim

variable (T : Table) (pr : Prims) (ds : Array (Decl .impure))

/-- The value relation. -/
abbrev VS : IVal → IVal → Prop := W (TT T pr ds) (progP pr ds)
abbrev VSL : List IVal → List IVal → Prop := WL (TT T pr ds) (progP pr ds)
abbrev VSE : IEnv → IEnv → Prop := WE (TT T pr ds) (progP pr ds)

def CodeSim (S : Std.HashSet Name) (T : Table) (pr : Prims) (ds : Array (Decl .impure)) (n : Nat) : Prop :=
  ∀ (on : Bool) ρ ρ₀ ρ' K c w, Ext ρ ρ₀ → VSE T pr ds ρ₀ ρ' → Inv K ρ₀ → evalCode (progP pr ds) n ρ c = .ok w →
  ∃ m w', evalCode (PT S T pr ds) m ρ' (specC on (TT T pr ds) (progP pr ds) K c) = .ok w' ∧ VS T pr ds w w'

def LetSim (S : Std.HashSet Name) (T : Table) (pr : Prims) (ds : Array (Decl .impure)) (n : Nat) : Prop :=
  ∀ (on : Bool) ρ₀ ρ' K e w, VSE T pr ds ρ₀ ρ' → Inv K ρ₀ → evalLet (progP pr ds) n ρ₀ e = .ok w →
    ∃ m w', evalLet (PT S T pr ds) m ρ' (if on then specLV (TT T pr ds) (progP pr ds) K e else e) = .ok w' ∧ VS T pr ds w w'

/-- A call, and also the call of every copy whose forms the arguments have. -/
def CallSim (S : Std.HashSet Name) (T : Table) (pr : Prims) (ds : Array (Decl .impure)) (n : Nat) : Prop :=
  ∀ f vs w, callDecl (progP pr ds) n f vs = .ok w →
  (∀ vs', VSL T pr ds vs vs' → ∃ m w', callDecl (PT S T pr ds) m f vs' = .ok w' ∧ VS T pr ds w w') ∧
  ∀ e ∈ TT T pr ds, e.fn = f → ∀ us us', PVs e.pats vs us → VSL T pr ds us us' →
    ∃ m w', callDecl (PT S T pr ds) m e.name us' = .ok w' ∧ VS T pr ds w w'

def ApplySim (S : Std.HashSet Name) (T : Table) (pr : Prims) (ds : Array (Decl .impure)) (n : Nat) : Prop :=
  ∀ v v' vs vs' w, VS T pr ds v v' → VSL T pr ds vs vs' →
  applyVal (progP pr ds) n v vs = .ok w → ∃ m w', applyVal (PT S T pr ds) m v' vs' = .ok w' ∧ VS T pr ds w w'

variable {T pr ds} {S : Std.HashSet Name}

/-! ## Partial applications -/

section Pap

variable {ρ₀ ρ' : IEnv} {K : KEnv} {v : LV} {f : Name} {ts : List KT} {n : Nat} {w : IVal}

/-- A partial application of a copy stands for that of the function. -/
theorem pap_copy (hρ : VSE T pr ds ρ₀ ρ') (hK : Inv K ρ₀) (h : papOf (progP pr ds) K v = some (f, ts))
    (hw : evalLet (progP pr ds) n ρ₀ v = .ok w) {g : Name} {bs : List Ar} (hg : findCopyP K f ts (TT T pr ds) = some (g, bs)) :
    ∃ w', evalLet (PT S T pr ds) 1 ρ' (.pap g bs.toArray) = .ok w' ∧ VS T pr ds w w' := by
  obtain ⟨vs, a, hts, rfl, -, -⟩ := papOf_ok hK h hw
  obtain ⟨e, he, qs, k, rfl, rfl, hq, hk, hm⟩ := findCopyP_ok hg
  obtain ⟨us, e1, hu⟩ := matchPs_ok hK hm hts
  obtain ⟨us', e2, hus⟩ := args_rel hρ e1
  refine ⟨_, evalLet_pap_ok e2 (arity?_copy he hq hu).2 ?_ 0, .pap (.copy he hq hk hu) hus⟩
  rw [← hus.length]; omega

/-- A partial application whose captured values are arguments. -/
theorem pap_args (hρ : VSE T pr ds ρ₀ ρ') (hK : Inv K ρ₀) (h : papOf (progP pr ds) K v = some (f, ts))
    (hw : evalLet (progP pr ds) n ρ₀ v = .ok w) {as : List Ar} (ha : argsOf ts = some as) :
    ∃ w', evalLet (PT S T pr ds) 1 ρ' (.pap f as.toArray) = .ok w' ∧ VS T pr ds w w' := by
  obtain ⟨vs, a, hts, rfl, har, hlt⟩ := papOf_ok hK h hw
  obtain ⟨vs', e2, hvs⟩ := args_rel hρ (argsOf_ok ha hts)
  exact ⟨_, evalLet_pap_ok e2 (arity?_ok har) (hvs.length ▸ hlt) 0, .pap (.same _ _) hvs⟩

/-- The `let` of a partial application in the code. -/
theorem pap_let (on : Bool) (hρ : VSE T pr ds ρ₀ ρ') (hK : Inv K ρ₀) {as : Array Ar} {hp : (.impure : Purity) = .impure}
    (hw : evalLet (progP pr ds) n ρ₀ (.pap f as hp) = .ok w) :
    ∃ w', evalLet (PT S T pr ds) 1 ρ' (if on then specLV (TT T pr ds) (progP pr ds) K (.pap f as hp) else .pap f as hp) = .ok w' ∧
      VS T pr ds w w' := by
  have hpo : papOf (progP pr ds) K (.pap f as hp) = some (f, vars as) := rfl
  have ha : argsOf (vars as) = some as.toList := argsOf_vars _
  cases on with
  | false => exact pap_args hρ hK hpo hw ha
  | true =>
    simp only [ite_true, specLV, callOf, hpo, ha]
    split
    · rename_i g bs hg
      exact pap_copy hρ hK hpo hw hg
    · exact pap_args hρ hK hpo hw ha

end Pap

/-! ## The start of a copy -/

section Run

/-- Every run of the rewritten code from `ρ₁'` gives a run of the rewritten `f c` from `ρ'`. -/
def Leads (S : Std.HashSet Name) (on : Bool) (T : Table) (pr : Prims) (ds : Array (Decl .impure)) (ρ' ρ₁' : IEnv) (K K₁ : KEnv) (f : Cd → Cd) : Prop :=
  ∀ k m r, evalCode (PT S T pr ds) m ρ₁' (specC on (TT T pr ds) (progP pr ds) K₁ k) = .ok r →
    ∃ m', evalCode (PT S T pr ds) m' ρ' (specC on (TT T pr ds) (progP pr ds) K (f k)) = .ok r

variable {on : Bool}

/-- One `let`. -/
theorem let_leads {ρ' : IEnv} {K : KEnv} {x : FVarId} {e : LV} {v' : IVal}
    (he : evalLet (PT S T pr ds) 1 ρ' (if on then specLV (TT T pr ds) (progP pr ds) K e else e) = .ok v') :
    Leads S on T pr ds ρ' ((x, v') :: ρ') K (bindK (progP pr ds) K x e) (.let (objLet x e)) := by
  intro k m r h
  refine ⟨m + 2, ?_⟩
  simp only [specC, objLet, evalCode]
  exact bind_eq_ok.mpr ⟨v', Middle.M4.Glob.evalLet_mono he (by omega), evalCode_mono h (Nat.le_succ _)⟩

mutual
/-- The lets of one form: they bind `x` to a value of the form. -/
theorem lets_run : ∀ {p : Pat} {x : FVarId} {v : IVal} {us : List IVal}, PV p v us → okPat (progP pr ds).arity? p = true →
    (binds p x).Nodup → ∀ {K : KEnv} {ρ ρ' : IEnv}, VSE T pr ds ρ ρ' → Inv K ρ → Bound ρ (holes p x) us →
    ∃ ρ₁ ρ₁' K₁, ρ₁.find? x = some v ∧ VSE T pr ds ρ₁ ρ₁' ∧ Inv K₁ ρ₁ ∧ (∀ y, y ∉ binds p x → ρ₁.find? y = ρ.find? y) ∧
      Leads S on T pr ds ρ' ρ₁' K K₁ (lets p x)
  | .any, x, v, _, .any _, _, _, K, ρ, ρ', hρ, hK, hb => by
    refine ⟨ρ, ρ', K, ?_, hρ, hK, fun _ _ => rfl, fun k m r h => ⟨m, h⟩⟩
    simpa [Bound, holes] using hb
  | .pap f ps, x, _, us, .pap (vs := vs) hv, hok, hnd, K, ρ, ρ', hρ, hK, hb => by
    simp only [okPat, Bool.and_eq_true] at hok
    obtain ⟨hf, hok⟩ := hok
    simp only [binds, List.nodup_cons] at hnd
    obtain ⟨ρ₁, ρ₁', K₁, ha, hρ₁, hK₁, hsame, hl⟩ := letsL_run (x := x) (i := 0) hv hok hnd.2 hρ hK hb
    cases har : (progP pr ds).arity? f with
    | none => rw [har] at hf; cases hf
    | some a =>
      rw [har] at hf
      have hlt : vs.length < a := by rw [hv.length]; simpa using hf
      have he := evalLet_pap_ok (as := (subs x 0 ps).toArray) ha har hlt 0
      obtain ⟨w', e', hw⟩ := pap_let (S := S) on hρ₁ hK₁ he
      refine ⟨(x, .pap f vs) :: ρ₁, (x, w') :: ρ₁', bindK (progP pr ds) K₁ x (.pap f (subs x 0 ps).toArray), find?_cons_eq, hρ₁.cons hw,
        hK₁.bindK x he, ?_, ?_⟩
      · intro y hy
        simp only [binds, List.mem_cons, not_or] at hy
        rw [find?_cons_ne (Ne.symm hy.1)]
        exact hsame y hy.2
      · intro k m r h
        obtain ⟨m₁, h₁⟩ := let_leads e' k m r h
        exact hl _ m₁ r h₁
  | .ctor i ps, x, _, us, .ctor (vs := vs) hv, hok, hnd, K, ρ, ρ', hρ, hK, hb => by
    simp only [okPat, Bool.and_eq_true] at hok
    obtain ⟨hf, hok⟩ := hok
    simp only [binds, List.nodup_cons] at hnd
    obtain ⟨ρ₁, ρ₁', K₁, ha, hρ₁, hK₁, hsame, hl⟩ := letsL_run (x := x) (i := 0) hv hok hnd.2 hρ hK hb
    have hi : vs.length = i.size := by rw [hv.length]; simpa using hf
    have he := evalLet_ctor_ok (P' := progP pr ds) (as := (subs x 0 ps).toArray) ha hi 0
    obtain ⟨vs', ha', hvs⟩ := args_rel hρ₁ ha
    have he' : evalLet (PT S T pr ds) 1 ρ₁' (if on then specLV (TT T pr ds) (progP pr ds) K₁ (.ctor i (subs x 0 ps).toArray) else
        .ctor i (subs x 0 ps).toArray) = .ok (.ctor i vs' []) := by
      rw [specLV_ctor, ite_self]
      exact evalLet_ctor_ok (as := (subs x 0 ps).toArray) ha' (hvs.length ▸ hi) 0
    refine ⟨(x, .ctor i vs []) :: ρ₁, (x, .ctor i vs' []) :: ρ₁', bindK (progP pr ds) K₁ x (.ctor i (subs x 0 ps).toArray), find?_cons_eq,
      hρ₁.cons (.ctor hvs), hK₁.bindK x he, ?_, ?_⟩
    · intro y hy
      simp only [binds, List.mem_cons, not_or] at hy
      rw [find?_cons_ne (Ne.symm hy.1)]
      exact hsame y hy.2
    · intro k m r h
      obtain ⟨m₁, h₁⟩ := let_leads he' k m r h
      exact hl _ m₁ r h₁
/-- The lets of the fields `i, i+1, …` of `x`. -/
theorem letsL_run : ∀ {ps : List Pat} {x : FVarId} {i : Nat} {vs us : List IVal}, PVs ps vs us →
    okPats (progP pr ds).arity? ps = true → (bindsL ps x i).Nodup → ∀ {K : KEnv} {ρ ρ' : IEnv}, VSE T pr ds ρ ρ' → Inv K ρ →
    Bound ρ (holesL ps x i) us →
    ∃ ρ₁ ρ₁' K₁, (subs x i ps).mapM (argVal ρ₁) = .ok vs ∧ VSE T pr ds ρ₁ ρ₁' ∧ Inv K₁ ρ₁ ∧
      (∀ y, y ∉ bindsL ps x i → ρ₁.find? y = ρ.find? y) ∧ Leads S on T pr ds ρ' ρ₁' K K₁ (letsL ps x i)
  | [], _, _, _, _, .nil, _, _, K, ρ, ρ', hρ, hK, _ => ⟨ρ, ρ', K, rfl, hρ, hK, fun _ _ => rfl, fun k m r h => ⟨m, h⟩⟩
  | p :: ps, x, i, _, _, .cons (v := v) (us := us) hv hvs, hok, hnd, K, ρ, ρ', hρ, hK, hb => by
    simp only [okPats, Bool.and_eq_true] at hok
    simp only [bindsL] at hnd
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hnd
    obtain ⟨b1, b2⟩ := Bound.append hb (hv.holes (sub x i))
    obtain ⟨ρ₁, ρ₁', K₁, e1, hρ₁, hK₁, hs1, hl1⟩ := lets_run hv hok.1 n1 hρ hK b1
    have b2 : Bound ρ₁ (holesL ps x (i + 1)) _ := b2.congr fun y hy =>
      hs1 y fun hm => n3 y hm y ((holesL_sub ps x (i + 1)).subset hy) rfl
    obtain ⟨ρ₂, ρ₂', K₂, e2, hρ₂, hK₂, hs2, hl2⟩ := letsL_run hvs hok.2 n2 hρ₁ hK₁ b2
    refine ⟨ρ₂, ρ₂', K₂, mapM_cons_ok ?_ e2, hρ₂, hK₂, ?_, ?_⟩
    · simp only [argVal]
      rw [hs2 _ fun hm => n3 _ (self_mem p (sub x i)) _ hm rfl, e1]
      rfl
    · intro y hy
      simp only [bindsL, List.mem_append, not_or] at hy
      rw [hs2 y hy.2, hs1 y hy.1]
    · intro k m r h
      obtain ⟨m₁, h₁⟩ := hl2 k m r h
      exact hl1 _ m₁ r h₁
end

/-- **The start of a copy.** From environments that bind the open places, the lets of `letsPs` lead to environments that bind the
parameters of the function to the arguments of the call, where what the rewriting knows is true. -/
theorem letsPs_run : ∀ {ps : List Pat} {xs : List FVarId} {vs us : List IVal}, PVs ps vs us →
    ps.length = xs.length → okPats (progP pr ds).arity? ps = true → (bindsPs ps xs).Nodup → ∀ {K : KEnv} {ρ ρ' : IEnv},
    VSE T pr ds ρ ρ' → Inv K ρ → Bound ρ (holesPs ps xs) us →
    ∃ ρ₁ ρ₁' K₁, Bound ρ₁ xs vs ∧ VSE T pr ds ρ₁ ρ₁' ∧ Inv K₁ ρ₁ ∧ (∀ y, y ∉ bindsPs ps xs → ρ₁.find? y = ρ.find? y) ∧
      Leads S on T pr ds ρ' ρ₁' K K₁ (letsPs ps xs)
  | [], [], _, _, .nil, _, _, _, K, ρ, ρ', hρ, hK, _ => ⟨ρ, ρ', K, rfl, hρ, hK, fun _ _ => rfl, fun k m r h => ⟨m, h⟩⟩
  | [], _ :: _, _, _, _, hl, _, _, _, _, _, _, _, _ => by cases hl
  | _ :: _, [], _, _, _, hl, _, _, _, _, _, _, _, _ => by cases hl
  | p :: ps, x :: xs, _, _, .cons (v := v) (us := us) hv hvs, hl, hok, hnd, K, ρ, ρ', hρ, hK, hb => by
    simp only [okPats, Bool.and_eq_true] at hok
    simp only [bindsPs] at hnd
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hnd
    obtain ⟨b1, b2⟩ := Bound.append hb (hv.holes x)
    obtain ⟨ρ₁, ρ₁', K₁, e1, hρ₁, hK₁, hs1, hl1⟩ := lets_run hv hok.1 n1 hρ hK b1
    have b2 : Bound ρ₁ (holesPs ps xs) _ := b2.congr fun y hy =>
      hs1 y fun hm => n3 y hm y ((holesPs_sub ps xs).subset hy) rfl
    obtain ⟨ρ₂, ρ₂', K₂, e2, hρ₂, hK₂, hs2, hl2⟩ := letsPs_run hvs (Nat.succ.inj hl) hok.2 n2 hρ₁ hK₁ b2
    refine ⟨ρ₂, ρ₂', K₂, Bound.cons ?_ e2, hρ₂, hK₂, ?_, ?_⟩
    · rw [hs2 _ fun hm => n3 _ (self_mem p x) _ hm rfl, e1]
    · intro y hy
      simp only [bindsPs, List.mem_append, not_or] at hy
      rw [hs2 y hy.2, hs1 y hy.1]
    · intro k m r h
      obtain ⟨m₁, h₁⟩ := hl2 k m r h
      exact hl1 _ m₁ r h₁

end Run

/-! ## Calls -/

theorem call_succ (hpr : NumPrims pr) {n : Nat} (hc : CodeSim S T pr ds n) : CallSim S T pr ds (n + 1) := by
  intro f vs w h
  simp only [callDecl] at h
  cases hd : (progP pr ds).decl? f with
  | none =>
    rw [hd] at h
    refine ⟨fun vs' hvs => ?_, fun e he hf => ?_⟩
    · cases hp : pr f with
      | none => simp [progP, hp] at h
      | some ag =>
        obtain ⟨a, g⟩ := ag
        have hn := decl?_none (S := S) (T := T) hd (a := a) (by unfold IProg.arity?; rw [hd]; simp [progP, hp])
        simp only [progP, hp] at h
        split at h
        · rename_i hl
          have hg := ofOption_eq_ok h
          obtain ⟨⟨ns, rfl⟩, k, rfl⟩ := hpr f a g hp _ w hg
          obtain rfl := hvs.nums
          refine ⟨1, .num k, ?_, .num k⟩
          simp only [callDecl]
          rw [hn]
          simp only [progP, hp]
          rw [ite_eq_left hl, hg]
          rfl
        · cases h
    · obtain ⟨d, _, h1, _⟩ := okEntry_ok (okTable_ok he)
      rw [hf, hd] at h1; cases h1
  | some d =>
    rw [hd] at h
    simp only at h
    cases hv : d.value with
    | extern _ => rw [hv] at h; cases h
    | code b =>
      rw [hv] at h
      simp only at h
      split at h
      · rename_i hl
        have hl : (declParams d).length = vs.length := by simpa [declParams] using hl
        refine ⟨fun vs' hvs => ?_, fun e he hf us us' hu hus => ?_⟩
        · obtain ⟨m, w', e1, hw⟩ := hc (!S.contains d.name) _ _ _ [] b w (Ext.refl _) (WE.params hvs hl (WE.nil [])) (Inv.nil _) h
          refine ⟨m + 1, w', ?_, hw⟩
          simp only [callDecl, decl?_some hd, specDecl, hv]
          rw [ite_eq_left (by rw [← hvs.length, ← hl]; simp [declParams])]
          exact e1
        · obtain ⟨d', b', h1, h2, h3, h4, h5, -⟩ := okEntry_ok (okTable_ok he)
          rw [hf, hd] at h1
          cases h1
          rw [hv] at h2
          cases h2
          have hul : (holesPs e.pats (declParams d)).length = us.length := (hu.holesPs h3).symm
          have hE0 : VSE T pr ds ((holesPs e.pats (declParams d)).zip us).reverse ((holesPs e.pats (declParams d)).zip us').reverse := by
            simpa only [bindParams, List.append_nil] using WE.params hus hul (WE.nil [])
          obtain ⟨ρ₁, ρ₁', K₁, hb, hρ₁, hK₁, -, hlead⟩ := letsPs_run (S := S) (on := !S.contains e.name) hu h3 h5 h4 hE0 (Inv.nil _)
            (bound_params ((holesPs_sub _ _).nodup h4) hul)
          have hpn : (declParams d).Nodup := (params_sub _ _ h3).nodup h4
          -- the environment of the copy has the bindings of that of the function
          have hE : Ext (bindParams [] (declParams d) vs) ρ₁ := by
            intro y v hy
            simp only [bindParams, List.append_nil] at hy
            by_cases hm : y ∈ declParams d
            · rw [hb.eq (bound_params hpn hl) y hm]; exact hy
            · rw [params_none hm] at hy; cases hy
          obtain ⟨m, w', e1, hw⟩ := hc (!S.contains e.name) _ _ _ K₁ b w hE hρ₁ hK₁ h
          obtain ⟨m', e2⟩ := hlead b m w' e1
          refine ⟨m' + 1, w', ?_, hw⟩
          have hd' := decl?_copy (S := S) he (hf ▸ hd)
          have hp : (copyDecl d e).params.size = us'.length := by
            rw [← hus.length, ← hul, ← declParams_copy]; simp [declParams]
          have hp' : declParams (specDecl S (TT T pr ds) (progP pr ds) (copyDecl d e)) = holesPs e.pats (declParams d) :=
            declParams_copy d e
          simp only [callDecl, hd', hp']
          simp only [specDecl, copyDecl, hv]
          simp only [copyDecl] at hp
          rw [ite_eq_left (by simpa using hp)]
          simpa only [bindParams, List.append_nil] using e2
      · cases h

/-! ## Applications -/

theorem apply_succ {n : Nat} (hc : CallSim S T pr ds n) (ha : ApplySim S T pr ds n) : ApplySim S T pr ds (n + 1) := by
  intro v v' vs vs' w hv hvs h
  cases hvs with
  | nil =>
    simp only [applyVal] at h
    cases h
    exact ⟨1, v', applyVal_nil _ _ _, hv⟩
  | @cons a a' as as' h1 has =>
    have hvs : VSL T pr ds (a :: as) (a' :: as') := .cons h1 has
    cases hv with
    | @pap f g vs₀ us us' hP hus =>
      cases hP with
      | same =>
        simp only [applyVal] at h
        cases har : (progP pr ds).arity? f with
        | none => rw [har] at h; cases h
        | some a0 =>
          rw [har] at h
          simp only at h
          have har' := arity?_ok (S := S) (T := T) har
          have hall := hus.append hvs
          have hl := hall.length
          split at h
          · rename_i hlt
            cases h
            refine ⟨1, _, ?_, .pap (.same _ _) hall⟩
            simp only [applyVal, har']
            rw [ite_eq_left (hl ▸ hlt)]
          · rename_i hlt
            obtain ⟨r, h2, h3⟩ := bind_eq_ok.mp h
            obtain ⟨m1, r', e1, hr⟩ := (hc _ _ _ h2).1 _ (hall.take a0)
            obtain ⟨m2, w', e2, hw⟩ := ha _ _ _ _ _ hr (hall.drop a0) h3
            refine ⟨max m1 m2 + 1, w', ?_, hw⟩
            simp only [applyVal, har']
            rw [ite_eq_right (hl ▸ hlt)]
            exact bind_eq_ok.mpr ⟨r', callDecl_mono e1 (Nat.le_max_left _ _), applyVal_mono e2 (Nat.le_max_right _ _)⟩
      | @copy e qs k _ _ he hq hk hu =>
        obtain ⟨har, har'⟩ := arity?_copy (S := S) he hq hu
        have hlu := hus.length
        have hla := hvs.length
        simp only [applyVal, har] at h
        split at h
        · -- still partial: more places are filled with the arguments themselves
          rename_i hlt
          cases h
          have hlt : (a :: as).length < k := by simp only [List.length_append] at hlt; omega
          refine ⟨1, .pap e.name (us' ++ a' :: as'), ?_, .pap (.copy (qs := qs ++ List.replicate (a :: as).length .any)
            (k := k - (a :: as).length) he ?_ (by omega) (hu.append (PVs.anys _))) (hus.append hvs)⟩
          · simp only [applyVal, har']
            rw [ite_eq_left (by simp only [List.length_append]; omega)]
          · rw [List.append_assoc, List.replicate_append_replicate, hq]
            congr 2; omega
        · rename_i hlt
          have hlt : k ≤ (a :: as).length := by simp only [List.length_append] at hlt; omega
          obtain ⟨r, h2, h3⟩ := bind_eq_ok.mp h
          rw [List.take_length_add_append] at h2
          rw [List.drop_length_add_append] at h3
          have hk' : ((a :: as).take k).length = k := by rw [List.length_take]; omega
          have hz : PVs e.pats (vs₀ ++ (a :: as).take k) (us ++ (a :: as).take k) := by
            have := PVs.anys ((a :: as).take k)
            rw [hk'] at this
            rw [hq]; exact hu.append this
          obtain ⟨m1, r', e1, hr⟩ := (hc _ _ _ h2).2 e he rfl _ _ hz (hus.append (hvs.take k))
          obtain ⟨m2, w', e2, hw⟩ := ha _ _ _ _ _ hr (hvs.drop k) h3
          refine ⟨max m1 m2 + 1, w', ?_, hw⟩
          simp only [applyVal, har']
          rw [ite_eq_right (by simp only [List.length_append]; omega), hlu, List.take_length_add_append, List.drop_length_add_append]
          exact bind_eq_ok.mpr ⟨r', callDecl_mono e1 (Nat.le_max_left _ _), applyVal_mono e2 (Nat.le_max_right _ _)⟩
    | _ => simp [applyVal] at h

/-! ## `let` values -/

/-- A `let` value that the rewriting leaves as it is. -/
theorem let_same {n : Nat} {ρ ρ' : IEnv} (hc : CallSim S T pr ds n) (ha : ApplySim S T pr ds n) (hρ : VSE T pr ds ρ ρ')
    {e : LV} {w : IVal} (h : evalLet (progP pr ds) (n + 1) ρ e = .ok w) :
    ∃ m w', evalLet (PT S T pr ds) m ρ' e = .ok w' ∧ VS T pr ds w w' := by
  cases e with
  | lit l =>
    simp only [evalLet] at h; cases h
    exact ⟨1, _, by simp only [evalLet], .lit l⟩
  | erased =>
    simp only [evalLet] at h; cases h
    exact ⟨1, _, by simp only [evalLet], .erased⟩
  | proj _ _ _ hp => cases hp
  | const _ _ _ hp => cases hp
  | ctor i args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := args_rel hρ h1
    split at h2
    · rename_i hl
      cases h2
      exact ⟨1, _, evalLet_ctor_ok e1 (by rw [← hvs.length]; simpa using hl) 0, .ctor hvs⟩
    · cases h2
  | oproj i x hp =>
    simp only [evalLet] at h
    cases ex : ρ.find? x with
    | none => rw [ex] at h; cases h
    | some v =>
      rw [ex] at h
      obtain ⟨v', ex', hv⟩ := hρ.find ex
      cases hv with
      | ctor hobjs =>
        obtain ⟨u', eg', hu⟩ := hobjs.get (ofOption_eq_ok h)
        exact ⟨1, u', by simp only [evalLet, ex', eg']; rfl, hu⟩
      | _ => cases h
  | uproj i x hp =>
    simp only [evalLet] at h
    obtain ⟨e, hw⟩ := scalarAt_rel hρ h
    exact ⟨1, w, by simp only [evalLet]; exact e, hw⟩
  | sproj m off x hp =>
    simp only [evalLet] at h
    obtain ⟨e, hw⟩ := scalarAt_rel hρ h
    exact ⟨1, w, by simp only [evalLet]; exact e, hw⟩
  | fap f args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := args_rel hρ h1
    obtain ⟨m, w', e2, hw⟩ := (hc _ _ _ h2).1 _ hvs
    exact ⟨m + 1, w', by simp only [evalLet]; exact bind_eq_ok.mpr ⟨vs', e1, e2⟩, hw⟩
  | pap f args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := args_rel hρ h1
    split at h2
    · rename_i a har
      split at h2
      · rename_i hlt
        cases h2
        exact ⟨1, _, evalLet_pap_ok e1 (arity?_ok har) (hvs.length ▸ hlt) 0, .pap (.same _ _) hvs⟩
      · cases h2
    · cases h2
  | fvar y args =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := args_rel hρ h1
    cases ey : ρ.find? y with
    | none => rw [ey] at h2; cases h2
    | some v0 =>
      rw [ey] at h2
      obtain ⟨v0', ey', hv0⟩ := hρ.find ey
      obtain ⟨m, w', e2, hw⟩ := ha _ _ _ _ _ hv0 hvs h2
      exact ⟨m + 1, w', by simp only [evalLet]; exact bind_eq_ok.mpr ⟨vs', e1, by simp only [ey']; exact e2⟩, hw⟩
  | reset _ _ _ => simp [evalLet] at h
  | reuse _ _ _ _ _ => simp [evalLet] at h
  | box _ _ _ => simp [evalLet] at h
  | unbox _ _ => simp [evalLet] at h
  | isShared _ _ => simp [evalLet] at h

theorem let_succ {n : Nat} (hc : ∀ m, m ≤ n → CallSim S T pr ds m) (ha : ApplySim S T pr ds n) : LetSim S T pr ds (n + 1) := by
  intro on ρ ρ' K e w hρ hK h
  have same := let_same (hc n (Nat.le_refl _)) ha hρ h
  cases on with
  | false => exact same
  | true =>
  rw [ite_eq_left rfl]
  unfold specLV
  split
  · rename_i f ts hf
    obtain ⟨vs, m, hm, hts, h1⟩ := callOf_ok hK hf h
    obtain ⟨hcall, hcopy⟩ := hc m (Nat.le_of_lt_succ hm) _ _ _ h1
    split
    · rename_i g bs hg
      obtain ⟨en, he, hfn, rfl, hmt⟩ := findCopy_ok hg
      obtain ⟨us, e1, hu⟩ := matchPs_ok hK hmt hts
      obtain ⟨us', e1', hus⟩ := args_rel hρ e1
      obtain ⟨m', w', e2, hw⟩ := hcopy en he hfn us us' hu hus
      exact ⟨m' + 1, w', by simp only [evalLet]; exact bind_eq_ok.mpr ⟨us', e1', e2⟩, hw⟩
    · split
      · rename_i as has
        obtain ⟨vs', e1', hvs⟩ := args_rel hρ (argsOf_ok has hts)
        obtain ⟨m', w', e2, hw⟩ := hcall vs' hvs
        exact ⟨m' + 1, w', by simp only [evalLet]; exact bind_eq_ok.mpr ⟨vs', e1', e2⟩, hw⟩
      · exact same
  · split
    · rename_i f ts hf
      split
      · rename_i g bs hg
        exact ⟨1, pap_copy hρ hK hf h hg⟩
      · split
        · rename_i as has
          exact ⟨1, pap_args hρ hK hf h has⟩
        · exact same
    · exact same

/-! ## Code -/

theorem code_succ {n : Nat} (hc : CodeSim S T pr ds n) (hl : LetSim S T pr ds n) : CodeSim S T pr ds (n + 1) := by
  intro on ρ ρ₀ ρ' K c w hx hρ hK h
  cases c with
  | «let» d k =>
    simp only [evalCode] at h
    obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp h
    have h1 := evalLet_ext hx h1
    obtain ⟨m1, a', e1, ha⟩ := hl on _ _ _ _ _ hρ hK h1
    obtain ⟨m2, w', e2, hw⟩ := hc _ _ _ _ _ _ _ (hx.cons d.fvarId a) (hρ.cons ha) (hK.bindK d.fvarId h1) h2
    refine ⟨max m1 m2 + 1, w', ?_, hw⟩
    simp only [specC, evalCode]
    exact bind_eq_ok.mpr ⟨a', Middle.M4.Glob.evalLet_mono e1 (Nat.le_max_left _ _), evalCode_mono e2 (Nat.le_max_right _ _)⟩
  | jp d k =>
    obtain ⟨x, nm, ps, t, v⟩ := d
    simp only [evalCode] at h
    have hj : VS T pr ds (.jp ρ (ps.toList.map (·.fvarId)) v) (.jp ρ' (ps.toList.map (·.fvarId))
        (specC on (TT T pr ds) (progP pr ds) (Spec.killAll (ps.toList.map (·.fvarId)) K) v)) := .jp hx hρ ⟨on, K, hK, rfl⟩
    obtain ⟨m, w', e, hw⟩ := hc _ _ _ _ _ _ _ (hx.cons x _) (hρ.cons hj) (hK.kill x _) h
    refine ⟨m + 1, w', ?_, hw⟩
    simp only [specC, evalCode]
    exact e
  | jmp j as =>
    simp only [evalCode] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := args_rel hρ (args_ext hx h1)
    cases ej : ρ.find? j with
    | none => rw [ej] at h2; cases h2
    | some v0 =>
      rw [ej] at h2
      obtain ⟨v0', ej', hv0⟩ := hρ.find (hx _ _ ej)
      cases hv0 with
      | @jp env env₀ env' ps body body' hE hE' hJ =>
        obtain ⟨on0, K0, hK0, rfl⟩ := hJ
        simp only at h2
        split at h2
        · rename_i hlen
          have hlen : ps.length = vs.length := by simpa using hlen
          obtain ⟨m, w', e2, hw⟩ := hc _ _ _ _ _ _ _ (hE.params ps vs) (WE.params hvs hlen hE') (hK0.killAll ps vs) h2
          refine ⟨m + 1, w', ?_, hw⟩
          simp only [specC, evalCode]
          refine bind_eq_ok.mpr ⟨vs', e1, ?_⟩
          simp only [ej']
          rw [ite_eq_left (by rw [← hvs.length]; simpa using hlen)]
          exact e2
        · cases h2
      | _ => cases h2
  | cases cs =>
    obtain ⟨tn, rt, dsc, ⟨l⟩⟩ := cs
    rw [evalCode_cases] at h
    cases ex : ρ.find? dsc with
    | none => rw [ex] at h; cases h
    | some v =>
      obtain ⟨v', ex', hv⟩ := hρ.find (hx _ _ ex)
      rw [ex] at h
      split at h
      · rename_i t htag
        split at h
        · rename_i code hcode
          obtain ⟨m, w', e, hw⟩ := hc _ _ _ _ _ _ _ hx hρ hK h
          refine ⟨m + 1, w', ?_, hw⟩
          have ht' : (some v').bind tagOf = some t := by rw [← htag]; exact hv.tag
          simp only [specC, specAs]
          rw [evalCode_cases, ex', ht']
          simp only
          rw [altForTag_spec, hcode]
          exact e
        · cases h
      · cases h
  | «return» x =>
    simp only [evalCode] at h
    obtain ⟨v', ex', hv⟩ := hρ.find (hx _ _ (ofOption_eq_ok h))
    exact ⟨1, v', by simp only [specC, evalCode, ex']; rfl, hv⟩
  | uset x i y k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨u, u', rfl, e1, hu⟩ := setScalar_rel hx hρ h1
    obtain ⟨m, w', e2, hw⟩ := hc _ _ _ _ _ _ _ (hx.cons x u) (hρ.cons hu) (hK.kill x u) h2
    exact ⟨m + 1, w', by simp only [specC, evalCode]; exact bind_eq_ok.mpr ⟨_, e1, e2⟩, hw⟩
  | sset x i off y ty k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨u, u', rfl, e1, hu⟩ := setScalar_rel hx hρ h1
    obtain ⟨m, w', e2, hw⟩ := hc _ _ _ _ _ _ _ (hx.cons x u) (hρ.cons hu) (hK.kill x u) h2
    exact ⟨m + 1, w', by simp only [specC, evalCode]; exact bind_eq_ok.mpr ⟨_, e1, e2⟩, hw⟩
  | «fun» _ _ hp => cases hp
  | unreach => simp [evalCode] at h
  | oset => simp [evalCode] at h
  | setTag => simp [evalCode] at h
  | inc => simp [evalCode] at h
  | dec => simp [evalCode] at h
  | del => simp [evalCode] at h

/-! ## All together -/

theorem sim (hpr : NumPrims pr) (n : Nat) : CodeSim S T pr ds n ∧ LetSim S T pr ds n ∧ CallSim S T pr ds n ∧ ApplySim S T pr ds n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero =>
      exact ⟨fun _ _ _ _ _ _ _ _ _ _ h => by simp [evalCode] at h, fun _ _ _ _ _ _ _ _ h => by simp [evalLet] at h,
        fun _ _ _ h => by simp [callDecl] at h, fun _ _ _ _ _ _ _ h => by simp [applyVal] at h⟩
    | succ n =>
      obtain ⟨h1, h2, h3, h4⟩ := ih n (Nat.lt_succ_self _)
      exact ⟨code_succ h1 h2, let_succ (fun m hm => (ih m (Nat.lt_succ_of_le hm)).2.2.1) h4, call_succ hpr h1, apply_succ h3 h4⟩

/-- The value of a declaration, up to `W`. -/
theorem specWith_evalDecl (hpr : NumPrims pr) {f : Name} {n : Nat} {w : IVal} (h : evalDecl (progP pr ds) n f = .ok w) :
    ∃ m w', evalDecl (PT S T pr ds) m f = .ok w' ∧ VS T pr ds w w' := by
  unfold evalDecl at h
  cases hd : (progP pr ds).decl? f with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    simp only at h
    cases hv : d.value with
    | extern _ => rw [hv] at h; cases h
    | code b =>
      rw [hv] at h
      simp only at h
      split at h
      · rename_i he
        obtain ⟨m, w', e, hw⟩ := (sim (S := S) (T := T) hpr n).1 (!S.contains d.name) [] [] [] [] b w (Ext.refl _) (WE.nil _) (Inv.nil _) h
        refine ⟨m, w', ?_, hw⟩
        simp only [evalDecl, decl?_some hd, specDecl, hv]
        rw [ite_eq_left he]
        exact e
      · rename_i he
        cases h
        refine ⟨0, .pap f [], ?_, .pap (.same _ _) .nil⟩
        simp only [evalDecl, decl?_some hd, specDecl, hv]
        rw [ite_eq_right he]

end Sim

/-- **The main theorem: the program with the copies has the same value**, for every set `S` of functions that stay, every table `T`, every program
and every declaration `f` of it. The premise on the builtins (they read and return numbers) holds for those of the release, `natPrimsB_num`. -/
theorem specWith_num {pr : Prims} (hpr : NumPrims pr) (S : Std.HashSet Name) (T : Table) (ds : Array (Decl .impure)) {f : Name} {n : Nat}
    (h : ∃ k, evalDecl (progP pr ds) k f = .ok (.num n)) :
    ∃ k, evalDecl (progP pr (specWith S T (progP pr ds) ds)) k f = .ok (.num n) := by
  obtain ⟨k, h⟩ := h
  obtain ⟨m, w', e, hw⟩ := specWith_evalDecl (S := S) (T := T) hpr h
  cases hw
  exact ⟨m, e⟩

end Middle.Inline.Spec
