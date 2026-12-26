import Middle.Inline.Hyd.FlowC

/-!
# The check that the sizes agree, with contexts: the proof

**`sizes_of_flowC`**: if `flowCB pk m` holds, for any choice `pk` of the contexts and any table `m`, then every result of
the evaluator is a result of the evaluator with sizes. This is `sizes_of_flow` of pure-veir (`RcRlink/Flow.lean`) with a
context for each function. The proof follows the one there. The new part is the demand `Tc.fn q`: the body of a function
is checked only in the contexts in which the table says that it is called (`RCH`).
-/

namespace Middle.Inline.Hyd.FlowC

open Lean Lean.Compiler.LCNF PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcRlink (altSz isTag Tags tagIn tagsA argV prms KOK altOf altOf_code szOK evalCodeS evalLetS callDeclS
  applyValS listRel_drop listRel_len mapM_get)

variable {C : Type}

section
variable {A : Tab C}

theorem Holds.left {G G' : Gen C} (h : Holds A (G ++ G')) : Holds A G :=
  fun q hq => h q (List.mem_append_left _ hq)
theorem Holds.right {G G' : Gen C} (h : Holds A (G ++ G')) : Holds A G' :=
  fun q hq => h q (List.mem_append_right _ hq)
theorem Holds.flat {α : Type} {l : List α} {F : α → Gen C} (h : Holds A (l.flatMap F)) {a : α} (ha : a ∈ l) :
    Holds A (F a) := fun q hq => h q (List.mem_flatMap.2 ⟨a, ha, hq⟩)
theorem Holds.sub {t : Tc C} {S : List (Ic C)} (h : Holds A (toG t S)) : ∀ i ∈ S, i ∈ A t :=
  fun i hi => h (t, i) (List.mem_map.2 ⟨i, hi, rfl⟩)
theorem Holds.bad (hA : A .bad = []) (h : Holds A badG) : False := by
  have := h _ List.mem_cons_self
  simp only [hA] at this; cases this

end

variable [DecidableEq C]

/-! ## The meaning of the table -/

/-- The table meets the demands of the code. -/
def COK (P : IProg) (pk : Pick C) (A : Tab C) (f : Name × C) (K : Tags) (b : Code .impure) : Prop :=
  ∃ n, Holds A (genC P pk A f n K b)

mutual
/-- The value is one of the set. -/
inductive VOK (P : IProg) (pk : Pick C) (A : Tab C) : List (Ic C) → IVal → Prop
  | erased (S : List (Ic C)) : VOK P pk A S .erased
  | str (S : List (Ic C)) (s : String) : VOK P pk A S (.str s)
  | num (S : List (Ic C)) (n : Nat) : Ic.num ∈ S → VOK P pk A S (.num n)
  | ctor (S : List (Ic C)) (ci : CtorInfo) (os : List IVal) (g : Name × C) (as : List (Option FVarId)) :
      Ic.obj g ci.cidx ci.size as ∈ S → os.length = as.length →
      (∀ (i : Nat) (o : IVal), os[i]? = some o → as[i]? = some none → o = .erased) →
      (∀ (i : Nat) (o : IVal) (z : FVarId), os[i]? = some o → as[i]? = some (some z) →
        VOK P pk A (A (.var g z)) o) → VOK P pk A S (.ctor ci os [])
  | pap (S : List (Ic C)) (g : Name × C) (us : List IVal) (ar : Nat) : Ic.clo g us.length ∈ S →
      P.arity? g.1 = some ar → us.length < ar →
      (∀ (i : Nat) (o : IVal) (z : FVarId), us[i]? = some o → (prms P g.1)[i]? = some z →
        VOK P pk A (A (.var g z)) o) → VOK P pk A S (.pap g.1 us)
  | jp (S : List (Ic C)) (g : Name × C) (ρ : List (FVarId × IVal)) (ps : List FVarId) (b : Code .impure)
      (K : Tags) : Ic.jps g ps ∈ S → EOK P pk A g ρ → KOK K ρ → (∀ q ∈ K, q.1 ∉ ps) → COK P pk A g K b →
      VOK P pk A S (.jp ρ ps b)

/-- Each variable of the environment has a value of its set. -/
inductive EOK (P : IProg) (pk : Pick C) (A : Tab C) : Name × C → List (FVarId × IVal) → Prop
  | nil (g : Name × C) : EOK P pk A g []
  | cons (g : Name × C) (y : FVarId) (v : IVal) (ρ : List (FVarId × IVal)) : VOK P pk A (A (.var g y)) v →
      EOK P pk A g ρ → EOK P pk A g ((y, v) :: ρ)
end

/-- The values are in the sets of the parameters. -/
def PsOK (P : IProg) (pk : Pick C) (A : Tab C) (g : Name × C) (ps : List FVarId) (vs : List IVal) : Prop :=
  ∀ (i : Nat) (o : IVal) (z : FVarId), vs[i]? = some o → ps[i]? = some z → VOK P pk A (A (.var g z)) o

variable {P : IProg} {pk : Pick C} {A : Tab C}

theorem VOK.mono {S S' : List (Ic C)} {v : IVal} (h : VOK P pk A S v) (hs : ∀ i ∈ S, i ∈ S') : VOK P pk A S' v := by
  cases h with
  | erased => exact .erased _
  | str => exact .str _ _
  | num _ _ h => exact .num _ _ (hs _ h)
  | ctor _ _ _ g as h h1 h2 h3 => exact .ctor _ _ _ g as (hs _ h) h1 h2 h3
  | pap _ _ _ ar h h1 h2 h3 => exact .pap _ _ _ ar (hs _ h) h1 h2 h3
  | jp _ g _ _ _ K h h1 h2 h3 h4 => exact .jp _ g _ _ _ K (hs _ h) h1 h2 h3 h4

theorem EOK.look {g : Name × C} : ∀ {ρ : IEnv}, EOK P pk A g ρ → ∀ {x : FVarId} {v : IVal}, ρ.find? x = some v →
    VOK P pk A (A (.var g x)) v
  | [], _, _, _, h => by cases h
  | (y, u) :: ρ, h, x, v, hv => by
    cases h with
    | cons _ _ _ _ h1 h2 =>
      rw [IEnv.find?_cons] at hv
      by_cases hy : (y == x) = true
      · simp only [hy, ite_true, Option.some.injEq] at hv
        subst hv; rw [← beq_iff_eq.1 hy]; exact h1
      · simp only [hy] at hv; exact EOK.look h2 hv

theorem EOK.arg {g : Name × C} {ρ : IEnv} (h : EOK P pk A g ρ) {a : Arg .impure} {v : IVal}
    (hv : argVal ρ a = .ok v) : VOK P pk A (argS A g a) v := by
  cases a with
  | erased => simp only [argVal] at hv; cases hv; exact .erased _
  | fvar x => simp only [argVal] at hv; exact h.look (ofOption_ok hv)
  | type => simp only [argVal] at hv; cases hv; exact .erased _

theorem EOK.args {g : Name × C} {ρ : IEnv} (h : EOK P pk A g ρ) : ∀ {as : List (Arg .impure)} {vs : List IVal},
    as.mapM (argVal ρ) = .ok vs → ListRel (VOK P pk A) (as.map (argS A g)) vs
  | [], vs, hv => by simp only [List.mapM_nil] at hv; cases hv; exact .nil
  | a :: as, vs, hv => by
    rw [List.mapM_cons] at hv
    obtain ⟨u, hu, hv⟩ := bind_ok_inv hv
    obtain ⟨us, hus, hv⟩ := bind_ok_inv hv
    cases hv
    exact .cons (h.arg hu) (EOK.args h hus)

theorem psOK_nil {g : Name × C} {vs : List IVal} : PsOK P pk A g [] vs := fun i o z _ h => by simp at h

theorem PsOK.cons {g : Name × C} {p : FVarId} {ps : List FVarId} {v : IVal} {vs : List IVal}
    (h : VOK P pk A (A (.var g p)) v) (hr : PsOK P pk A g ps vs) : PsOK P pk A g (p :: ps) (v :: vs) := by
  intro i o z h1 h2
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1 h2; exact h
  | succ i => exact hr i o z (by simpa using h1) (by simpa using h2)

theorem flow_ok {g : Name × C} : ∀ {ps : List FVarId} {Ss : List (List (Ic C))} {vs : List IVal},
    ListRel (VOK P pk A) Ss vs → Holds A (flow g ps Ss) → PsOK P pk A g ps vs
  | [], _, _, _, _ => psOK_nil
  | _ :: _, [], [], .nil, _ => fun i o z h _ => by simp at h
  | p :: ps, S :: Ss, v :: vs, .cons h hr, hh => by
    simp only [flow] at hh
    exact .cons (h.mono hh.left.sub) (flow_ok hr hh.right)

theorem PsOK.app {g : Name × C} : ∀ {us vs : List IVal} {ps : List FVarId}, PsOK P pk A g ps us →
    PsOK P pk A g (ps.drop us.length) vs → PsOK P pk A g ps (us ++ vs)
  | [], _, _, _, h => by simpa using h
  | u :: us, vs, [], _, _ => psOK_nil
  | u :: us, vs, p :: ps, h, h' => by
    refine PsOK.cons (h 0 u p rfl rfl) (PsOK.app (fun i o z h1 h2 => ?_) (by simpa using h'))
    exact h (i + 1) o z (by simpa using h1) (by simpa using h2)

theorem PsOK.take {g : Name × C} {ps : List FVarId} {vs : List IVal} (h : PsOK P pk A g ps vs) (n : Nat) :
    PsOK P pk A g ps (vs.take n) := by
  intro i o z h1 h2
  refine h i o z ?_ h2
  rw [List.getElem?_take] at h1
  split at h1
  · exact h1
  · cases h1

theorem PsOK.bind {g : Name × C} : ∀ {ps : List FVarId} {vs : List IVal} {ρ : IEnv}, PsOK P pk A g ps vs →
    EOK P pk A g ρ → EOK P pk A g (bindParams ρ ps vs)
  | [], vs, ρ, _, h => by simpa [bindParams] using h
  | p :: ps, [], ρ, _, h => by simpa [bindParams] using h
  | p :: ps, v :: vs, ρ, hp, h => by
    rw [Impure.bindParams_cons]
    exact PsOK.bind (fun i o z h1 h2 => hp (i + 1) o z (by simpa using h1) (by simpa using h2))
      (.cons g p v ρ (hp 0 v p rfl rfl) h)

/-! ## The evaluator with sizes returns -/

/-- What the induction says at the fuel `n`. -/
structure FlowN (P : IProg) (pk : Pick C) (A : Tab C) (n : Nat) : Prop where
  code : ∀ f K ρ c v, EOK P pk A f ρ → KOK K ρ → COK P pk A f K c → evalCode P n ρ c = .ok v →
    VOK P pk A (A (.res f)) v ∧ ∃ b, evalCodeS P n ρ c = .ok (v, b)
  call : ∀ (g : Name × C) vs v, PsOK P pk A g (prms P g.1) vs → Holds A (fnG g) → Holds A (primG P g) →
    callDecl P n g.1 vs = .ok v → VOK P pk A (A (.res g)) v ∧ ∃ b, callDeclS P n g.1 vs = .ok (v, b)
  app : ∀ k S v Ss vs t w, VOK P pk A S v → ListRel (VOK P pk A) Ss vs → Holds A (genA P A k S Ss t) →
    applyVal P n v vs = .ok w → VOK P pk A (A t) w ∧ ∃ b, applyValS P n v vs = .ok (w, b)

/-- The value of a `let`. -/
theorem flow_let {n : Nat} (hA : A .bad = []) (ih : ∀ m, m < n → FlowN P pk A m) {f : Name × C} {ρ : IEnv}
    {K : Tags} {y : FVarId} {l : LetValue .impure} {v : IVal} (he : EOK P pk A f ρ) (hk : KOK K ρ)
    (hg : Holds A (genL P pk A f K y l))
    (hv : evalLet P n ρ l = .ok v) :
    VOK P pk A (A (.var f y)) v ∧ ∃ b, evalLetS P n ρ l = .ok (v, b) := by
  cases n with
  | zero => simp [evalLet] at hv
  | succ n =>
  have ihm := ih n (Nat.lt_succ_self n)
  cases l with
  | lit l =>
    simp only [evalLet] at hv; cases hv
    refine ⟨?_, _, by simp only [evalLetS]; rfl⟩
    have h := hg _ List.mem_cons_self
    cases l <;> first | exact .num _ _ h | exact .str _ _
  | erased =>
    simp only [evalLet] at hv; cases hv
    exact ⟨.erased _, _, by simp only [evalLetS]; rfl⟩
  | ctor ci as =>
    simp only [evalLet] at hv
    obtain ⟨vs, hvs, hv⟩ := bind_ok_inv hv
    split at hv
    · rename_i hl
      cases hv
      obtain ⟨h1, h2⟩ := mapM_get hvs
      refine ⟨.ctor _ ci vs f (as.toList.map argV) (hg _ List.mem_cons_self) (by simp [h1])
        (fun i o h3 h4 => ?_) (fun i o z h3 h4 => ?_), _, by simp only [evalLetS, hvs, bind, Res.bind, hl, ite_true]; rfl⟩
      · rw [List.getElem?_map] at h4
        obtain ⟨a, h5, h6⟩ := Option.map_eq_some_iff.1 h4
        have h7 := h2 i o a h3 h5
        cases a with
        | erased => simp only [argVal] at h7; cases h7; rfl
        | fvar x => cases h6
        | type => simp only [argVal] at h7; cases h7; rfl
      · rw [List.getElem?_map] at h4
        obtain ⟨a, h5, h6⟩ := Option.map_eq_some_iff.1 h4
        have h7 := h2 i o a h3 h5
        cases a with
        | erased => cases h6
        | fvar x => cases h6; simp only [argVal] at h7; exact he.look (ofOption_ok h7)
        | type => cases h6
    · cases hv
  | oproj i x =>
    simp only [evalLet] at hv
    split at hv
    · rename_i ci os sc hx
      have hi := ofOption_ok hv
      refine ⟨?_, _, by simp only [evalLetS, hx, hi]; rfl⟩
      have h1 := he.look hx
      cases h1 with
      | ctor _ _ _ g as h2 h3 h4 h5 =>
        have h6 := Holds.flat hg h2
        simp only [hk.tagIn hx, ite_true] at h6
        have h7 : i < as.length := by rw [← h3]; exact (List.getElem?_eq_some_iff.1 hi).1
        have h8 := List.getElem?_eq_getElem h7
        cases h9 : as[i] with
        | none => rw [h9] at h8; rw [h4 i v hi h8]; exact .erased _
        | some z =>
          rw [h9] at h8
          simp only [h8] at h6
          exact (h5 i v z hi h8).mono h6.sub
    · cases hv
  | fap g as =>
    simp only [evalLet] at hv
    obtain ⟨vs, hvs, hv⟩ := bind_ok_inv hv
    simp only [genL] at hg
    obtain ⟨h1, b, h2⟩ := ihm.call (g, pk f.2 f.1 y g) vs v (flow_ok (he.args hvs) hg.left) hg.right.left
      hg.right.right.left hv
    exact ⟨h1.mono hg.right.right.right.sub, _, by simp only [evalLetS, hvs, bind, Res.bind, h2]; rfl⟩
  | pap g as =>
    simp only [evalLet] at hv
    obtain ⟨vs, hvs, hv⟩ := bind_ok_inv hv
    simp only [genL] at hg
    split at hv
    · rename_i ar har
      split at hv
      · rename_i hl
        cases hv
        have hlen : vs.length = as.size := by rw [(mapM_get hvs).1, Array.length_toList]
        exact ⟨.pap _ (g, pk f.2 f.1 y g) vs ar (by rw [hlen]; exact hg.right _ List.mem_cons_self) har hl
          (flow_ok (he.args hvs) hg.left), _,
          by simp only [evalLetS, hvs, bind, Res.bind, har, hl, ite_true]; rfl⟩
      · cases hv
    · cases hv
  | fvar h as =>
    simp only [evalLet] at hv
    obtain ⟨vs, hvs, hv⟩ := bind_ok_inv hv
    split at hv
    · rename_i u hu
      obtain ⟨h1, b, h2⟩ := ihm.app 16 _ u _ vs _ v (he.look hu) (he.args hvs) hg hv
      exact ⟨h1, _, by simp only [evalLetS, hvs, bind, Res.bind, hu, h2]; rfl⟩
    · cases hv
  | _ => exact (Holds.bad hA hg).elim

/-- An alternative of the right size. -/
theorem szOK_of {S : List (Ic C)} {v : IVal} {t : Nat} {l : List (Alt .impure)} {a : Alt .impure}
    (hA : A .bad = []) (hv : VOK P pk A S v) (ht : tagOf v = some t) (ha : altOf l t = some a)
    (hg : Holds A (szG S a)) : szOK v a = true := by
  unfold szG at hg
  unfold szOK
  by_cases hz : altSz a = 0
  · simp [hz]
  · rw [ite_eq_right hz] at hg
    have htag : isTag t a = true := by
      unfold altOf at ha
      rcases Option.or_eq_some_iff.1 ha with h1 | ⟨-, h2⟩
      · exact List.find?_some h1
      · have := List.find?_some h2
        cases a with
        | default => exact absurd rfl hz
        | ctorAlt => cases this
        | alt => cases this
    cases hv with
    | num _ m h => exact (Holds.bad hA (Holds.flat hg h)).elim
    | ctor _ ci os g as h =>
      have h1 := Holds.flat hg h
      cases ht
      by_cases hs : ci.size = altSz a
      · simp [hs]
      · have : (isTag ci.cidx a && ci.size != altSz a) = true := by simp [htag, hs]
        simp only [this, ite_true] at h1
        exact (Holds.bad hA h1).elim
    | _ => cases ht

/-- **Every result of the evaluator is one of the evaluator with sizes.** `hG`: a function is checked in each context in
which the table says that it is called. -/
theorem flowN (hA : A .bad = []) (hpr : PrimNum P)
    (hG : ∀ (g : Name × C) d b, Ic.num ∈ A (.fn g) → P.decl? g.1 = some d → d.value = .code b → COK P pk A g [] b) :
    ∀ n, FlowN P pk A n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  cases n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ h; simp [evalCode] at h
    · intro _ _ _ _ _ _ h; simp [callDecl] at h
    · intro _ _ _ _ _ _ _ _ _ _ h; simp [applyVal] at h
  | succ n =>
    have ihn := ih n (Nat.lt_succ_self n)
    refine ⟨?_, ?_, ?_⟩
    · intro f K ρ c v he hk ⟨m, hm⟩ hev
      cases m with
      | zero => exact (Holds.bad hA (by simpa only [genC] using hm)).elim
      | succ m =>
      cases c with
      | «let» d k =>
        simp only [genC] at hm
        simp only [evalCode] at hev
        obtain ⟨u, hu, hev⟩ := bind_ok_inv hev
        obtain ⟨h1, b, h2⟩ := flow_let hA (fun j hj => ih j (by omega)) he hk hm.left hu
        obtain ⟨h3, b', h4⟩ := ihn.code f _ _ k v (.cons f d.fvarId u ρ h1 he) (hk.cons d.fvarId u)
          ⟨m, hm.right⟩ hev
        exact ⟨h3, _, by simp only [evalCodeS, h2, bind, Res.bind, h4]; rfl⟩
      | jp d k =>
        simp only [genC] at hm
        simp only [evalCode] at hev
        have h0 := hm _ List.mem_cons_self
        have h1 : Holds A (genC P pk A f m (K.filter fun q => !(jpParams d).contains q.1) d.value ++
            genC P pk A f m (K.filter fun q => q.1 != d.fvarId) k) :=
          fun q hq => hm q (List.mem_cons_of_mem _ hq)
        obtain ⟨h3, b', h4⟩ := ihn.code f _ _ k v
          (.cons f d.fvarId _ ρ (.jp _ f ρ (jpParams d) d.value _ h0 he
            (fun q hq => hk q (List.mem_filter.1 hq).1)
            (fun q hq => by simpa using (List.mem_filter.1 hq).2) ⟨m, h1.left⟩) he)
          (hk.cons d.fvarId _) ⟨m, h1.right⟩ hev
        exact ⟨h3, _, by simp only [evalCodeS]; exact h4⟩
      | jmp j as =>
        simp only [genC] at hm
        simp only [evalCode] at hev
        obtain ⟨vs, hvs, hev⟩ := bind_ok_inv hev
        split at hev
        · rename_i ρ' ps b hj
          split at hev
          · rename_i hl
            have h1 := he.look hj
            cases h1 with
            | jp _ g _ _ _ K' h2 h3 hk' hn h4 =>
              have h5 := Holds.flat hm h2
              by_cases hgf : g = f
              · subst hgf
                simp only [ite_true] at h5
                obtain ⟨h6, b', h7⟩ := ihn.code g _ _ b v ((flow_ok (he.args hvs) h5).bind h3)
                  (hk'.params hn) h4 hev
                exact ⟨h6, _, by simp only [evalCodeS, hvs, bind, Res.bind, hj, hl, ite_true, h7]; rfl⟩
              · simp only [hgf, ite_false] at h5
                exact (Holds.bad hA h5).elim
          · cases hev
        · cases hev
      | cases cs =>
        simp only [genC] at hm
        simp only [evalCode] at hev
        split at hev
        · rename_i t ht
          obtain ⟨u, hu, ht'⟩ := Option.bind_eq_some_iff.1 ht
          rw [altOf_code] at hev
          cases ha : altOf cs.alts.toList t with
          | none => rw [ha] at hev; cases hev
          | some a =>
            rw [ha] at hev
            have hmem : a ∈ cs.alts.toList := by
              unfold altOf at ha
              rcases Option.or_eq_some_iff.1 ha with h1 | ⟨-, h1⟩ <;> exact List.mem_of_find?_eq_some h1
            have h1 := Holds.flat hm hmem
            have h2 := szOK_of hA (he.look hu) ht' ha h1.left
            obtain ⟨h3, b', h4⟩ := ihn.code f _ ρ a.getCode v he (hk.alt hu ht' ha) ⟨m, h1.right⟩ hev
            exact ⟨h3, _, by
              simp only [evalCodeS, hu, ht', Option.bind_some, ha, h2, ite_true, h4, bind, Res.bind]; rfl⟩
        · cases hev
      | «return» x =>
        simp only [genC] at hm
        simp only [evalCode] at hev
        have hx := ofOption_ok hev
        exact ⟨(he.look hx).mono hm.sub, _, by simp only [evalCodeS, hx]; rfl⟩
      | _ => exact (Holds.bad hA (by simpa only [genC] using hm)).elim
    · intro g vs v hps hfn hpg hev
      simp only [callDecl] at hev
      split at hev
      · rename_i d hd
        split at hev
        · rename_i b hb
          split at hev
          · rename_i hl
            have hp : prms P g.1 = declParams d := by simp only [prms, hd]
            rw [hp] at hps
            obtain ⟨h1, b', h2⟩ := ihn.code g [] _ b v (hps.bind (.nil g))
              (fun q hq => by cases hq) (hG g d b (hfn _ List.mem_cons_self) hd hb) hev
            exact ⟨h1, b', by simp only [callDeclS, hd, hb, hl, ite_true]; exact h2⟩
          · cases hev
        · cases hev
      · rename_i hd
        split at hev
        · rename_i ar q hp
          split at hev
          · rename_i hl
            have hq := ofOption_ok hev
            obtain ⟨-, m, rfl⟩ := hpr g.1 ar q hp vs v hq
            refine ⟨.num _ _ (hpg _ (by simp only [primG, hd]; exact List.mem_cons_self)), 0, ?_⟩
            simp only [callDeclS, hd, hp, hl, ite_true, hq]
          · cases hev
        · cases hev
    · intro k S v Ss vs t w hv hrel hg hev
      cases hrel with
      | nil =>
        simp only [applyVal] at hev; cases hev
        have hg' : Holds A (toG t S) := by cases k <;> simpa only [genA] using hg
        exact ⟨hv.mono hg'.sub, _, by simp only [applyValS]; rfl⟩
      | cons h1 hr =>
        rename_i Sa u Ss us
        cases k with
        | zero => exact (Holds.bad hA (by simpa only [genA] using hg)).elim
        | succ k =>
        cases hv with
        | pap _ g ps ar hc har hlt hps =>
          simp only [genA] at hg
          have h2 := Holds.flat hg hc
          simp only [har] at h2
          have hrel : ListRel (VOK P pk A) (Sa :: Ss) (u :: us) := .cons h1 hr
          have hall : PsOK P pk A g (prms P g.1) (ps ++ u :: us) := PsOK.app hps (flow_ok hrel h2.left)
          have hlen : (ps ++ u :: us).length = ps.length + (Ss.length + 1) := by
            simp [listRel_len hr]
          simp only [applyVal, har] at hev
          split at hev
          · rename_i hl
            cases hev
            rw [hlen] at hl
            have h3 := h2.right
            rw [ite_eq_left hl] at h3
            refine ⟨.pap _ g _ ar (by rw [hlen]; exact h3 _ List.mem_cons_self) har (by rw [hlen]; exact hl)
              hall, _, by simp only [applyValS, har, hlen, hl, ite_true]; rfl⟩
          · rename_i hl
            obtain ⟨r, hr', hev⟩ := bind_ok_inv hev
            have hl' := hl
            rw [hlen] at hl'
            have h3 := h2.right
            rw [ite_eq_right hl'] at h3
            obtain ⟨h4, b, h5⟩ := ihn.call g _ r (hall.take ar) h3.left h3.right.left hr'
            have hdrop : (ps ++ u :: us).drop ar = (u :: us).drop (ar - ps.length) := by
              rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
            have h6 := listRel_drop (ar - ps.length) hrel
            rw [← hdrop] at h6
            obtain ⟨h7, b', h8⟩ := ihn.app k _ r _ _ t w h4 h6 h3.right.right hev
            exact ⟨h7, _, by simp only [applyValS, har, hl, ite_false, bind, Res.bind, h5, h8]; rfl⟩
        | _ => simp [applyVal] at hev

/-! ## The check -/

variable [Hashable C]

theorem hasC_mem {m : Map C} {t : Tc C} {i : Ic C} (h : hasC m t i = true) : i ∈ tabC m t :=
  Std.HashSet.mem_toList.2 (Std.HashSet.mem_iff_contains.2 h)

/-- A function that the table says is called is in the list that the check visits. -/
theorem called_mem {m : Map C} {g : Name × C} (h : Ic.num ∈ tabC m (.fn g)) : g ∈ calledC m := by
  unfold tabC at h
  rw [Std.HashMap.getD_eq_getD_getElem?] at h
  cases hm : m[Tc.fn g]? with
  | none => simp [hm] at h
  | some S => exact List.mem_filterMap.2 ⟨(.fn g, S), Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hm, rfl⟩

/-- **The sizes agree in a program that passes the check with contexts**: every result of the evaluator is a result of
the evaluator with sizes. -/
theorem sizes_of_flowC {ds : List (Decl .impure)} {fuel : Nat} {m : Map C} {root : Name × C}
    (h : flowCB pk m fuel (progC ds) root = true) (hroot : root.1 ∈ ds.map (·.name)) {n : Nat} {v : IVal}
    (hev : callDecl (progC ds) n root.1 [] = .ok v) :
    ∃ b, callDeclS (progC ds) n root.1 [] = .ok (v, b) := by
  simp only [flowCB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hA, hr⟩, h⟩ := h
  have hA' : tabC m .bad = [] := by
    unfold tabC
    refine List.eq_nil_iff_forall_not_mem.2 fun i hi => ?_
    have := Std.HashSet.mem_toList.1 hi
    simp_all [Std.HashSet.isEmpty_iff_forall_not_mem]
  have hG : ∀ (g : Name × C) d b, Ic.num ∈ tabC m (.fn g) → (progC ds).decl? g.1 = some d → d.value = .code b →
      COK (progC ds) pk (tabC m) g [] b := by
    intro g d b hg hd hb
    refine ⟨fuel, fun q hq => hasC_mem (h g (called_mem hg) q ?_)⟩
    unfold declG
    simp only [hd, hb]
    exact hq
  refine ((flowN hA' (primNum_progC ds) hG n).call root [] v (fun i o z h _ => by simp at h) ?_ ?_ hev).2
  · intro q hq
    cases List.mem_singleton.1 hq
    exact hasC_mem hr
  · intro q hq
    unfold primG at hq
    split at hq
    · cases hq
    · rename_i hn
      obtain ⟨d, hd, he⟩ := List.mem_map.1 hroot
      exact absurd he (by simpa using List.find?_eq_none.1 hn d hd)

/-- The computed check. -/
theorem sizeK_sound {ds : List (Decl .impure)} {fuel lim visits : Nat} {ks : List Nat} {root : Name}
    (h : sizeK fuel lim visits ks ds root = true) (hroot : root ∈ ds.map (·.name)) {n : Nat} {v : IVal}
    (hev : callDecl (progC ds) n root [] = .ok v) :
    ∃ b, callDeclS (progC ds) n root [] = .ok (v, b) := by
  obtain ⟨k, -, h⟩ := List.any_eq_true.1 h
  exact sizes_of_flowC h hroot hev

end Middle.Inline.Hyd.FlowC
