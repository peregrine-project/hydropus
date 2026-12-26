import PureVeir.Proof.RcLink.MainLink
import Middle.RouteRR.Rc0.TypS
import Middle.RouteRR.Rc0.TypT

/-!
# `rcTypB` for every checked program

`rcTypB ds Cs Bs` asks that every function of the counted knot's table be typed (`fnTyB`). It was evaluated
for each program; here it is a theorem about the emitter:

* `fnTyB_of`: distinct registers and labels, typed operands and jumps, and calls at the callee's
  signature give `fnTyB`;
* `compileDecl_typed`: the emitted function of a declaration without a self tail call is typed;
* `cloLitN_typed`, `applyRC_typed`, `primOK_true`: the companions, `pg_apply_1` and the builtins of `natPrimsC`;
* **`rcTypB_of_frag`**: `rcFragB` and `compB` give `rcTypB`; **`rcTypB_of_check`**: `rcCheckB` and a successful run of the emitter give it.
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Impure
open Middle.RtHandlers
open Middle.RtHandlers.TypedGen
open PureVeir.Proof.RcMain PureVeir.Proof.RcLink

namespace Middle.RouteRR.Rc0.Typ

/-! ## From the invariants to the check -/

theorem lookup_mem : ∀ {l : List (String × MTy)} {x : String} {t : MTy}, (l.map (·.1)).Nodup →
    (x, t) ∈ l → l.lookup x = some t
  | [], _, _, _, h => by cases h
  | (y, u) :: l, x, t, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.lookup_cons]
    rcases List.mem_cons.mp h with e | h
    · cases e; simp
    · have hne : (x == y) = false :=
        beq_eq_false_iff_ne.mpr fun e => hn.1 (e ▸ List.mem_map.mpr ⟨_, h, rfl⟩)
      rw [hne]; exact lookup_mem hn.2 h

theorem flatMap_congr' {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      flatMap_congr' fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem filterMap_congr' {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) →
    l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self,
      filterMap_congr' fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem opDef_eq {Rt : String → List MTy → MTy → Prop} {o : MOp} (h : retOp Rt o) :
    opDef o = defTyAll o := by
  cases o <;> first | rfl | exact False.elim h

/-- A call at the signature that `sg` gives. -/
abbrev SgRt (sg : Sigs) : String → List MTy → MTy → Prop := fun f ts t => sg.ty (sym f) = some (ts, t)

/-- **`fnTyB` from the invariants of the generator.** -/
theorem fnTyB_of {sg : Sigs} {fn : MFunc} {b0 : MBlock} {more : List MBlock} (hb : fn.blocks = b0 :: more)
    (hn : ((fn.blocks.flatMap blockDefs).map (·.1)).Nodup) (hl : (fn.blocks.map (·.label)).Nodup)
    (hp : b0.args.map (·.2) = fn.params)
    (hr : ∀ b ∈ fn.blocks, ∀ op ∈ b.ops.toList, retOp (SgRt sg) op)
    (ht : ∀ b ∈ fn.blocks, blockIn (fun _ _ => True) ⟨fn.blocks.flatMap blockDefs, more.map lab⟩ fn.ret b) :
    fnTyB sg fn = true := by
  have hg : gam fn = fn.blocks.flatMap blockDefs := by
    unfold gam
    refine flatMap_congr' fun b hbm => ?_
    unfold blockDefs opsDefs
    rw [filterMap_congr' fun o ho => opDef_eq (hr b hbm o ho)]
  unfold fnTyB
  rw [hg, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun b hbm => ?_, by rw [hb]; simpa using hp⟩
  have hG : ∀ a : String × MTy, a ∈ fn.blocks.flatMap blockDefs →
      (fn.blocks.flatMap blockDefs).lookup a.1 = some a.2 := fun a ha => lookup_mem hn ha
  have hargs : ∀ args : List MArg, (∀ a ∈ args, a ∈ fn.blocks.flatMap blockDefs) →
      RcLink.argsTyB (fun s => (fn.blocks.flatMap blockDefs).lookup s) args (args.map (·.2)) = true := by
    intro args ha
    unfold RcLink.argsTyB
    rw [decide_eq_true_eq, List.map_map]
    exact List.map_congr_left fun a h => hG a (ha a h)
  have hjump : ∀ (l : String) (args : List MArg), (∀ a ∈ args, a ∈ fn.blocks.flatMap blockDefs) →
      (l, args.map (·.2)) ∈ more.map lab →
      jumpTyB (fun s => (fn.blocks.flatMap blockDefs).lookup s) fn.blocks l args = true := by
    intro l args ha hlm
    obtain ⟨b', hb', e⟩ := List.mem_map.mp hlm
    simp only [lab, Prod.mk.injEq] at e
    unfold jumpTyB
    split
    · rename_i b1 hb1
      obtain ⟨h1, h2⟩ := find?_some_mem (l := fn.blocks) hb1
      simp only [beq_iff_eq] at h2
      have : b1 = b' := nodup_map_inj hl h1 (by rw [hb]; exact List.mem_cons_of_mem _ hb') (h2.trans e.1.symm)
      rw [this, e.2]; exact hargs args ha
    · rfl
  have hbd : ∀ a ∈ blockDefs b, a ∈ fn.blocks.flatMap blockDefs := fun a ha =>
    List.mem_flatMap.mpr ⟨b, hbm, ha⟩
  obtain ⟨hops, hterm⟩ := ht b hbm
  unfold blockTyB
  simp only [Bool.and_eq_true]
  refine ⟨⟨hargs _ fun a ha => hbd a (List.mem_append_left _ ha), List.all_eq_true.mpr fun o ho => ?_⟩, ?_⟩
  · have hro := hr b hbm o ho
    have hoo := hops o ho
    unfold RcLink.opTyB
    rw [Bool.and_eq_true, opDef_eq hro]
    refine ⟨?_, ?_⟩
    · split
      · rename_i r t hd
        exact decide_eq_true (hG (r, t) (hbd _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨o, ho, hd⟩))))
      · rfl
    · cases o with
      | call r t f args =>
        have h1 : sg.ty (sym f) = some (args.map (·.2), t) := hro
        simp only [opCallB, h1, decide_true, Bool.true_and]
        exact hargs args hoo.1
      | callInd => exact False.elim hro
      | _ => rfl
  · match h : b.term, hterm with
    | .ret (v, t), ⟨h1, h2⟩ => subst h2; exact decide_eq_true (hG _ h1)
    | .br l args, ⟨h1, h2⟩ => exact hjump l args h1 h2
    | .condBr c t ta e ea, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ =>
      simp only [RcLink.termTyB, Bool.and_eq_true]; exact ⟨hjump t ta h1 h2, hjump e ea h3 h4⟩
    | .switch v ty d cs, ⟨h1, h2⟩ =>
      simp only [RcLink.termTyB, Bool.and_eq_true, List.all_eq_true]
      exact ⟨hjump d List.nil (by simp) h1, fun c hc => hjump c.2 List.nil (by simp) (h2 c hc)⟩
    | .unreachable, _ => rfl

/-! ## The emitted function of a declaration -/

theorem flatMap_blockN (l : List MBlock) : (l.flatMap blockDefs).map (·.1) = l.flatMap blockN := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.flatMap_cons, List.map_append, ih, List.flatMap_cons]; rfl

/-- **The emitted function of a declaration without a self tail call is typed.** -/
theorem compileDecl_typed {P : IProg} {ms ms' : ModState} {d : Decl .impure} {body : Code .impure}
    {fn : MFunc} {sg : Sigs} {K : RetK} (hK : K.Rt = SgRt sg) (hv : d.value = .code body)
    (hself : hasSelfTail d.name body = false) (hF : ∀ f, MEff.ref f ∈ effC body → FapSig P f)
    (hR : ∀ f, MEff.ref f ∈ effC body → ∀ pr, SigRes P f pr →
      K.Rt (mangle (nameStr f)) (pr.1.map RTy.mty) pr.2.mty)
    (h : PureVeir.Compiler.compileDecl P ms d false = .ok (fn, ms')) : fnTyB sg fn = true := by
  unfold PureVeir.Compiler.compileDecl at h
  simp only [hv, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i ps hps
  split at h
  · cases h
  rename_i r hr
  split at h
  · cases h
  rename_i v hrun
  obtain ⟨blocks, ms1⟩ := v
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  obtain ⟨fs, hg, hbl⟩ := runFn_run hrun
  obtain ⟨names, fs1, ms2, hn, h2⟩ := GenM.bind_ok hg
  rw [mapM_fresh_run] at hn; cases hn
  have hnames : (List.map (fun k => toString "x" ++ toString k) (List.range ps.length)) =
      (List.range' 0 ps.length).map (nm "x") := by
    rw [List.range_eq_range']; rfl
  subst hbl
  simp only [hself, ite_false, Bool.false_eq_true] at h2
  obtain ⟨hle, new, term, more, e, hlab, -⟩ := genCode_struct (T := fun _ => default)
    (call := fun _ _ _ => .fail none) (fun _ _ => True) _ body _ _ _ _ h2
  obtain ⟨-, new', term', more', e', hN, r1, r2⟩ := gnc_genCode (K := K) (by simp) rfl _ body hR _ _ _ _ h2
  obtain ⟨rfl, rfl, rfl⟩ := close_unique (e.symm.trans e')
  rw [hK] at r1 r2
  have hbs : fs.blocks.toList = closeBlock { next := 0 + ps.length, curArgs := (List.map (fun k => toString "x" ++ toString k) (List.range ps.length)).zip (List.map RTy.mty ps) } new term :: more := by
    rw [e]; simp
  have hsnd : ((List.map (fun k => toString "x" ++ toString k) (List.range ps.length)).zip
      (List.map RTy.mty ps)).map (·.2) = ps.map RTy.mty := List.map_snd_zip (by simp)
  have hN' : NamesIn (0 + ps.length) fs.next (opsN new ++ more.flatMap blockN) := hN
  obtain ⟨new', term', more', e', kT⟩ := gb_genCode (K := K0 rfl)
    (S := ⟨fs.blocks.toList.flatMap blockDefs, more.map lab⟩) (by simp) (rtyOf_ok hr) (fun _ _ => trivial)
    _ body (envOK_params (ps := ps) fun a ha => by
      rw [hbs, List.flatMap_cons]
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      rw [← hnames] at ha
      exact ha) (fun j l ps' hx => by simp at hx) hF _ _ _ _ h2
  obtain ⟨rfl, rfl, rfl⟩ := close_unique (e.symm.trans e')
  obtain ⟨o1, t1, m1⟩ := kT trivial (fun x hx => by
      rw [hbs, List.flatMap_cons]
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      simpa [closeBlock, opsDefs] using hx)
    fun b hb => ⟨fun x hx => by
        rw [hbs, List.flatMap_cons]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb, hx⟩),
      List.mem_map.mpr ⟨b, hb, rfl⟩⟩
  refine fnTyB_of hbs ?_ ?_ hsnd (fun b hb => ?_) (fun b hb => ?_)
  · rw [flatMap_blockN]
    show (fs.blocks.toList.flatMap blockN).Nodup
    have hp : NamesIn 0 (0 + ps.length) ((((List.map (fun k => toString "x" ++ toString k)
        (List.range ps.length)).zip (List.map RTy.mty ps)).map (·.1))) := by
      rw [hnames]; exact (namesIn_range digitFree_x _ _).sublist (zip_fst_sublist _ _)
    have := (hp.append hN' (Nat.zero_le _) hle).1
    rw [hbs]
    simpa [List.flatMap_cons, blockN, blockDefs, closeBlock, opsN, List.append_assoc] using this
  · show (fs.blocks.toList.map (·.label)).Nodup
    rw [hbs, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, hlab.1⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    have := hlab.2 b hb
    rw [he] at this
    exact entry_not_new this
  · have hb' : b ∈ fs.blocks.toList := hb
    rw [hbs] at hb'
    rcases List.mem_cons.mp hb' with rfl | hb'
    · simpa [closeBlock] using r1
    · exact r2 b hb'
  · have hb' : b ∈ fs.blocks.toList := hb
    rw [hbs] at hb'
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact ⟨by simpa [closeBlock, K0] using o1, t1⟩
    · exact m1 b hb'

/-- The signature of the emitted function. -/
theorem compileDecl_sig {P : IProg} {ms ms' : ModState} {d : Decl .impure} {N : Bool} {fn : MFunc}
    (h : PureVeir.Compiler.compileDecl P ms d N = .ok (fn, ms')) :
    ∃ ps r, d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps ∧ rtyOf d.type = .ok r ∧
      fn.params = ps.map RTy.mty ∧ fn.ret = r.mty := by
  unfold PureVeir.Compiler.compileDecl at h
  cases hv : d.value with
  | extern e => simp [hv] at h
  | code body =>
    simp only [hv, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    rename_i ps hps
    split at h
    · cases h
    rename_i r hr
    split at h
    · cases h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨ps, r, hps, hr, rfl, rfl⟩

/-! ## The companions, `pg_apply_1` and the builtins -/

theorem cloLoads_names : ∀ k, NamesIn 1 (2 * (k + 1)) (opsN (cloLoads (k + 1)))
  | 0 => by
    have : opsN (cloLoads (0 + 1)) = nm "v" 1 :: List.nil := rfl
    rw [this]
    exact NamesIn.cons digitFree_v (NamesIn.nil _ _) (Nat.le_refl _) (by omega)
  | k + 1 => by
    have e : opsN (cloLoads (k + 1 + 1)) = opsN (cloLoads (k + 1)) ++
        (nm "a" (2 * (k + 1)) :: nm "v" (2 * (k + 1) + 1) :: List.nil) := by
      rw [cloLoads, opsN_append]; rfl
    rw [e]
    refine (cloLoads_names k).append (n₃ := 2 * (k + 1 + 1)) ?_ (by omega) (by omega)
    exact NamesIn.cons digitFree_a (NamesIn.cons digitFree_v (NamesIn.nil _ _) (Nat.le_refl _) (by omega))
      (Nat.le_refl _) (by omega)

theorem cloArgs_mem : ∀ n, ∀ a ∈ cloArgs n, a ∈ opsDefs (cloLoads n)
  | 0, a, h => by cases h
  | n + 1, a, h => by
    rw [cloArgs] at h
    rw [cloLoads, opsDefs_append]
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (cloArgs_mem n a h)
    · refine List.mem_append_right _ ?_
      simp only [List.mem_singleton] at h
      subst h
      cases n <;> simp [cloLoad, opsDefs, defTyAll]

theorem cloArgs_ty : ∀ n, (cloArgs n).map (·.2) = List.replicate n MTy.ptr
  | 0 => rfl
  | n + 1 => by rw [cloArgs, List.map_append, cloArgs_ty n, List.replicate_succ']; rfl

theorem cloLoads_ret {Rt : String → List MTy → MTy → Prop} : ∀ n, ∀ op ∈ cloLoads n, retOp Rt op ∧
    ∀ D, opLoc (fun _ _ => True) D op
  | 0, op, h => by cases h
  | n + 1, op, h => by
    rw [cloLoads] at h
    rcases List.mem_append.mp h with h | h
    · exact cloLoads_ret n op h
    · cases n with
      | zero => simp only [cloLoad, List.mem_singleton] at h; subst h; exact ⟨trivial, fun _ => trivial⟩
      | succ n =>
        simp only [cloLoad, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> exact ⟨trivial, fun _ => trivial⟩

/-- **The companion of a function with `n` object parameters is typed.** -/
theorem cloLitN_typed {sg : Sigs} {s : String} {n : Nat} (hn : 0 < n)
    (hs : sg.ty (sym s) = some (List.replicate n MTy.ptr, MTy.ptr)) : fnTyB sg (cloLitN s n) = true := by
  have hD : (cloLitN s n).blocks.flatMap blockDefs =
      ("x0", MTy.ptr) :: (opsDefs (cloLoads n) ++ ((nm "v" (2 * n), MTy.ptr) :: List.nil)) := by
    simp [cloLitN, cloBlockN, blockDefs, opsDefs, defTyAll]
  refine fnTyB_of (b0 := cloBlockN s n) (more := List.nil) rfl ?_ (by simp [cloLitN]) rfl
    (fun b hb op hop => ?_) (fun b hb => ?_)
  · rw [hD]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 : NamesIn (2 * (k + 1)) (2 * (k + 1) + 1) (nm "v" (2 * (k + 1)) :: List.nil) :=
      NamesIn.cons digitFree_v (NamesIn.nil _ _) (Nat.le_refl _) (Nat.le_refl _)
    have := (NamesIn.cons digitFree_x (n := 0) ((cloLoads_names k).append h1 (by omega) (by omega))
      (Nat.le_refl _) (by omega)).1
    rw [nm_x0] at this
    simpa [opsN] using this
  · simp only [cloLitN, List.mem_singleton] at hb
    subst hb
    simp only [cloBlockN, List.toList_toArray, List.mem_append, List.mem_singleton] at hop
    rcases hop with hop | rfl
    · exact (cloLoads_ret n op hop).1
    · show sg.ty (sym s) = some ((cloArgs n).map (·.2), MTy.ptr)
      rw [cloArgs_ty]; exact hs
  · simp only [cloLitN, List.mem_singleton] at hb
    subst hb
    refine ⟨fun op hop => ?_, ?_, rfl⟩
    · simp only [cloBlockN, List.toList_toArray, List.mem_append, List.mem_singleton] at hop
      rcases hop with hop | rfl
      · exact (cloLoads_ret (Rt := fun _ _ _ => True) n op hop).2 _
      · refine ⟨fun a ha => ?_, trivial⟩
        show a ∈ (cloLitN s n).blocks.flatMap blockDefs
        rw [hD]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (cloArgs_mem n a ha))
    · show _ ∈ (cloLitN s n).blocks.flatMap blockDefs
      rw [hD]; simp

/-- `pg_apply_1` calls only the counted runtime functions. -/
theorem applyRC_typed (fns : List (ByteArray × Nat × MFunc)) :
    fnTyB (sgOf fns applyRCLit) applyRCLit = true := by
  have h : fnTyB ⟨sgRt, true, fun _ => false⟩ applyRCLit = true := by decide +kernel
  unfold sgOf; rw [ite_eq_left (by decide)]; exact h

theorem fnTyB_mono {sg sg' : Sigs} (h : ∀ s x, sg.ty s = some x → sg'.ty s = some x) (hc : sg.ci = false)
    {fn : MFunc} (hf : fnTyB sg fn = true) : fnTyB sg' fn = true := by
  unfold fnTyB at hf ⊢
  rw [Bool.and_eq_true] at hf ⊢
  refine ⟨List.all_eq_true.mpr fun b hb => ?_, hf.2⟩
  have h1 := List.all_eq_true.mp hf.1 b hb
  unfold blockTyB at h1 ⊢
  simp only [Bool.and_eq_true] at h1 ⊢
  refine ⟨⟨h1.1.1, List.all_eq_true.mpr fun o ho => ?_⟩, h1.2⟩
  have h2 := List.all_eq_true.mp h1.1.2 o ho
  unfold RcLink.opTyB at h2 ⊢
  rw [Bool.and_eq_true] at h2 ⊢
  refine ⟨h2.1, ?_⟩
  have h3 := h2.2
  cases o with
  | call r t f args =>
    simp only [opCallB] at h3 ⊢
    split at h3
    · rename_i ps rt hs
      rw [h _ _ hs]; exact h3
    · cases h3
  | callInd => simp [opCallB, hc] at h3
  | _ => rfl

/-- The signatures of the runtime without `pg_unsupported`, whose name a program may use. -/
def sgP (s : ByteArray) : Option (List MTy × MTy) :=
  if s = sym "pg_unsupported" then none else sgRC List.nil s

/-- The emitted builtins, typed against the runtime alone, with the signatures of `builtinSig`. They do
not call `pg_unsupported`. A builtin of one parameter (`Nat.log2`) maps a pointer to a pointer, as a closure call does. -/
def primOK (f : Name) : Bool :=
  match primLit f, builtinSig f with
  | some fn, some pr => fnTyB ⟨sgP, false, fun _ => false⟩ fn && decide (fn.params = pr.1.map RTy.mty) &&
      decide (fn.ret = pr.2.mty) && decide (fn.params.length ≠ 1 ∨ fn.params = [MTy.ptr] ∧ fn.ret = MTy.ptr)
  | _, _ => false

theorem primOK_true : natPrimsC.all primOK = true := by decide +kernel

/-! ## The table -/

/-- The callees of the fragment: declarations, or builtins of the table. -/
theorem refs_dsyn {Pg : IProg} {io : FVarId → Bool} {pf : Name → Option (List Bool)} {Cs Bs : List Name}
    {Γ : TEnv} {c : Code .impure} (h : DSynP Pg io pf Cs Bs Γ c) :
    ∀ f, MEff.ref f ∈ effC c → (Pg.decl? f).isSome = true ∨ f ∈ Bs := by
  have alts : ∀ (cs : Cases .impure), (∀ a ∈ cs.alts.toList, ∀ f, MEff.ref f ∈ effC a.getCode →
      (Pg.decl? f).isSome = true ∨ f ∈ Bs) → ∀ f, MEff.ref f ∈ effC (.cases cs) →
      (Pg.decl? f).isSome = true ∨ f ∈ Bs := by
    intro cs ih f hf
    obtain ⟨j, hj, hf⟩ := mem_effC_cases.mp hf
    exact ih _ (by simp) f hf
  induction h with
  | ret Γ x => intro f hf; exact absurd hf (by simp [effC])
  | «let» Γ d k t hl _ _ _ _ ih =>
    intro f hf
    rw [effC] at hf
    rcases List.mem_append.mp hf with hf | hf
    · generalize d.value = v at hl hf
      cases hl with
      | call g args xs fd ps fl _ _ hs =>
        simp only [effL, List.mem_singleton, MEff.ref.injEq] at hf
        subst hf; left; rw [hs.1]; rfl
      | prim g args xs ps rt _ _ _ hB =>
        simp only [effL, List.mem_singleton, MEff.ref.injEq] at hf
        subst hf; exact Or.inr hB
      | pap g args xs fd ps _ _ _ hs =>
        simp only [effL, List.mem_cons, MEff.ref.injEq, reduceCtorEq, List.not_mem_nil, or_false] at hf
        subst hf; left; rw [hs.1]; rfl
      | _ => simp [effL] at hf
    · exact ih f hf
  | casesO Γ cs _ _ _ ih => exact alts cs ih
  | casesS Γ cs w _ _ _ ih => exact alts cs ih
  | jp Γ d k ps _ _ _ _ _ _ _ _ _ ihb ihk =>
    intro f hf
    rw [effC] at hf
    exact (List.mem_append.mp hf).elim (ihk f) (ihb f)
  | jmp Γ j args xs => intro f hf; exact absurd hf (by simp [effC])

section
variable {ds : List (Decl .impure)} {Cs Bs : List Name}

/-- The knot's table without fuel. -/
abbrev tab (ds : List (Decl .impure)) (Cs Bs : List Name) : List (ByteArray × Nat × MFunc) :=
  fueled 0 (tableC ds Cs Bs)

theorem names_nodup (h : rcFragB ds Cs Bs = true) : (namesC ds Cs Bs).Nodup := by
  simp only [rcFragB, Bool.and_eq_true] at h
  exact nodupS_sound h.1.2

theorem names_ok (h : rcFragB ds Cs Bs = true) {s : String} (hs : s ∈ namesC ds Cs Bs) :
    s ∉ rcNames ∧ s ∉ rtNames := by
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.2 s hs

theorem sgRt_name {s : String} (h : s ∉ rcNames) : sgRt (sym s) = none := by
  obtain ⟨h1, h2, h3, h4⟩ := rcNames_sound h
  simp [sgRt, h1, h2, h3, h4]

theorem mem_names {s : String} {fn : MFunc} (hm : (sym s, fn) ∈ tableC ds Cs Bs) :
    s ∈ namesC ds Cs Bs := by
  have : sym s ∈ (tableC ds Cs Bs).map (·.1) := List.mem_map.mpr ⟨_, hm, rfl⟩
  rw [tableC_fst] at this
  obtain ⟨s', hs', e⟩ := List.mem_map.mp this
  exact sym_inj e ▸ hs'

/-- The signature of a function of the table. -/
theorem sgRC_mem (h : rcFragB ds Cs Bs = true) {s : String} {fn : MFunc}
    (hm : (sym s, fn) ∈ tableC ds Cs Bs) : sgRC (tab ds Cs Bs) (sym s) = some (fn.params, fn.ret) := by
  have hnd : ((tableC ds Cs Bs).map (·.1)).Nodup := by
    rw [tableC_fst]
    exact List.Pairwise.map _ (fun a b hab e => hab (sym_inj e)) (names_nodup h)
  unfold sgRC
  rw [sgRt_name (names_ok h (mem_names hm)).1, fueled_find 0 (find_of_mem hnd hm)]

/-- A declaration of a checked program. -/
theorem frag_decl (h : rcFragB ds Cs Bs = true) {d : Decl .impure} (hd : d ∈ ds) :
    (progC ds).decl? d.name = some d ∧ declC (progC ds) Cs Bs d = true := by
  have h0 := h
  simp only [rcFragB, Bool.and_eq_true] at h
  have h1 := List.all_eq_true.mp h.1.1.1.1 d hd
  split at h1
  · rename_i d' hd'
    obtain ⟨hm, hn⟩ := IProg.ofDecls_decl (ds := ds) hd'
    have hnd : (ds.map fun d => mangle (nameStr d.name)).Nodup :=
      (List.nodup_append.mp (names_nodup h0)).1
    have : d' = d := nodup_map_inj hnd hm hd (by rw [hn])
    subst this
    exact ⟨hd', h1⟩
  · cases h1

theorem rcDecl_params (P : IProg) (d : Decl .impure) :
    (RC.rcDecl P d true).params = d.params ∧ (RC.rcDecl P d true).type = d.type := by
  unfold RC.rcDecl; split <;> exact ⟨rfl, rfl⟩

/-- The emitted function of a declaration: its run and its signature (objects). -/
theorem decl_run (h : rcFragB ds Cs Bs = true) (hc : compB ds = true) {d : Decl .impure} (hd : d ∈ ds) :
    ∃ fn ms', PureVeir.Compiler.compileDecl (RC.rcProg (progC ds) true) {} (RC.rcDecl (progC ds) d true)
        false = .ok (fn, ms') ∧ (compC (progC ds) d).getD default = fn ∧
      fn.params = List.replicate d.params.size MTy.ptr ∧ fn.ret = MTy.ptr := by
  have hs := List.all_eq_true.mp hc d hd
  obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.mp hs
  have hfn' := hfn
  unfold compC at hfn
  split at hfn
  · rename_i fn' ms' hrun
    cases hfn
    obtain ⟨ps, r, h1, h2, h3, h4⟩ := compileDecl_sig hrun
    rw [(rcDecl_params _ d).1] at h1
    rw [(rcDecl_params _ d).2] at h2
    have hdc := (frag_decl h hd).2
    unfold declC at hdc
    split at hdc
    · rename_i b tys _ htys hty
      rw [htys] at h1; cases h1
      rw [hty] at h2; cases h2
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdc
      refine ⟨fn, ms', hrun, by rw [hfn']; rfl, ?_, h4⟩
      rw [h3]
      refine List.eq_replicate_iff.mpr ⟨by simp [mapM_len htys], fun t ht => ?_⟩
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      rw [hdc.1.1.1.1 t' ht']; rfl
    · cases hdc
  · cases hfn

theorem decl_mem {d : Decl .impure} (hd : d ∈ ds) : (sym (mangle (nameStr d.name)),
    (compC (progC ds) d).getD default) ∈ tableC ds Cs Bs :=
  List.mem_append_left _ (List.mem_map.mpr ⟨d, hd, rfl⟩)

/-- The condition on the calls: the callee's signature in the table or in the runtime. -/
def tabK (h : rcFragB ds Cs Bs = true) : RetK where
  Rt := SgRt ⟨sgRC (tab ds Cs Bs), false, fun _ => false⟩
  alloc := sgRC_of_rt (fns := tab ds Cs Bs) (show sgRt (sym "pg_alloc") = some (MTy.i 64 :: List.nil, MTy.ptr) by decide +kernel)
  apply1 := sgRC_mem h (s := "pg_apply_1") (fn := applyRCLit) (by simp [tableC])
  inc := sgRC_of_rt (fns := tab ds Cs Bs) (show sgRt (sym "pg_inc") = some (MTy.ptr :: List.nil, MTy.ptr) by decide +kernel)
  dec := sgRC_of_rt (fns := tab ds Cs Bs) (show sgRt (sym "pg_dec") = some (MTy.ptr :: List.nil, MTy.ptr) by decide +kernel)

theorem prim_facts (h : rcFragB ds Cs Bs = true) {f : Name} (hf : f ∈ Bs) :
    ∃ fn pr, primLit f = some fn ∧ builtinSig f = some pr ∧
      fnTyB ⟨sgP, false, fun _ => false⟩ fn = true ∧ fn.params = pr.1.map RTy.mty ∧ fn.ret = pr.2.mty ∧
      (fn.params.length ≠ 1 ∨ fn.params = [MTy.ptr] ∧ fn.ret = MTy.ptr) := by
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have := List.all_eq_true.mp primOK_true f (h.1.1.2 f hf)
  unfold primOK at this
  split at this
  · rename_i fn pr h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨fn, pr, h1, h2, this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  · cases this

theorem prim_mem {f : Name} (hf : f ∈ Bs) :
    (sym (mangle (nameStr f)), (primLit f).getD default) ∈ tableC ds Cs Bs :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, hf, rfl⟩)))

/-- **A call of the code of a checked program is at the callee's signature in the table.** -/
theorem fap_sig (h : rcFragB ds Cs Bs = true) (hc : compB ds = true) {f : Name}
    (hf : ((progC ds).decl? f).isSome = true ∨ f ∈ Bs) {pr : List RTy × RTy}
    (hs : SigRes (RC.rcProg (progC ds) true) f pr) :
    (tabK h).Rt (mangle (nameStr f)) (pr.1.map RTy.mty) pr.2.mty := by
  show sgRC (tab ds Cs Bs) (sym (mangle (nameStr f))) = some (pr.1.map RTy.mty, pr.2.mty)
  have nodecl : (RC.rcProg (progC ds) true).decl? f = none → f ∈ Bs := fun hn => by
    refine hf.resolve_left fun hsome => ?_
    have hn' : ((progC ds).decl? f).map (RC.rcDecl (progC ds) · true) = none := hn
    rw [Option.map_eq_none_iff.mp hn'] at hsome
    cases hsome
  rcases hs with ⟨dd, b, hdd, -, hps, hr⟩ | ⟨hn, hb⟩ | ⟨hn, hb, -⟩
  · have hdd' : ((progC ds).decl? f).map (RC.rcDecl (progC ds) · true) = some dd := hdd
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hdd'
    obtain ⟨hm, rfl⟩ := IProg.ofDecls_decl (ds := ds) hd
    obtain ⟨fn, ms', hrun, hfn, -, -⟩ := decl_run h hc hm
    obtain ⟨ps, r, h1, h2, h3, h4⟩ := compileDecl_sig hrun
    rw [hps] at h1; cases h1
    rw [hr] at h2; cases h2
    rw [sgRC_mem h (decl_mem hm), hfn, h3, h4]
  · obtain ⟨fn, pr', h1, h2, -, h3, h4, -⟩ := prim_facts h (nodecl hn)
    rw [hb] at h2; cases h2
    rw [sgRC_mem h (prim_mem (nodecl hn)), h1, ← h3, ← h4]; rfl
  · obtain ⟨fn, pr', -, h2, -⟩ := prim_facts h (nodecl hn)
    rw [hb] at h2; cases h2

theorem sgOf_name (h : rcFragB ds Cs Bs = true) {fn : MFunc} (hm : fn.name ∈ namesC ds Cs Bs)
    (ha : fn.name ≠ "pg_apply_1") : sgOf (tab ds Cs Bs) fn = ⟨sgRC (tab ds Cs Bs), false, fun _ => false⟩ := by
  unfold sgOf
  rw [ite_eq_right]
  intro hr
  have := (names_ok h hm).1
  simp only [rtBodies, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr
  · rw [hr] at this; exact this (by decide)
  · rw [hr] at this; exact this (by decide)
  · exact ha hr

/-- **The typing of the table**: every function of the counted knot's table of a checked program is typed. -/
theorem rcTypB_of_frag (h : rcFragB ds Cs Bs = true) (hc : compB ds = true) : rcTypB ds Cs Bs = true := by
  have hnd := names_nodup h
  have hnd' : (ds.map (fun d => mangle (nameStr d.name)) ++ (Cs.map (fun g => mangle (nameStr g) ++ "._clo") ++
    ("pg_apply_1" :: Bs.map (fun f => mangle (nameStr f))))).Nodup := hnd
  obtain ⟨-, hnd2, hd1⟩ := List.nodup_append.mp hnd'
  obtain ⟨-, hnd3, hd2⟩ := List.nodup_append.mp hnd2
  have hd3 := (List.nodup_cons.mp hnd3).1
  unfold rcTypB typedRC
  refine List.all_eq_true.mpr fun q hq => ?_
  obtain ⟨⟨s, fn⟩, hq0, rfl⟩ := List.mem_map.mp hq
  clear hq
  simp only [Bool.and_eq_true]
  rcases List.mem_append.mp hq0 with hq | hq
  · -- a declaration
    obtain ⟨d, hd, e⟩ := List.mem_map.mp hq
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨fn, ms', hrun, hfn, hp, hr⟩ := decl_run h hc hd
    rw [hfn]
    have hname : fn.name = mangle (nameStr d.name) := by
      rw [compileDecl_name hrun, rcDecl_name]
    have hmem : mangle (nameStr d.name) ∈ namesC ds Cs Bs := mem_names (decl_mem hd)
    have hna : mangle (nameStr d.name) ≠ "pg_apply_1" :=
      hd1 _ (List.mem_map.mpr ⟨d, hd, rfl⟩) _ (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨b, b', hb, hb', hself, heff, -⟩ := rcDecl_code (frag_decl h hd).2
    have hrefs : ∀ f, MEff.ref f ∈ effC b' → ((progC ds).decl? f).isSome = true ∨ f ∈ Bs := by
      intro f hf
      rw [heff] at hf
      have hdc := (frag_decl h hd).2
      unfold declC at hdc
      rw [hb] at hdc
      split at hdc
      · rename_i b1 tys hv _ _
        cases hv
        simp only [Bool.and_eq_true] at hdc
        rcases refs_dsyn (dsynB_sound _ _ hdc.2) f hf with h1 | h1
        · left
          have h2 : (((progC ds).decl? f).map (RC.rcDecl (progC ds) · true)).isSome = true := h1
          rwa [Option.isSome_map] at h2
        · exact Or.inr h1
      · cases hdc
    refine ⟨⟨?_, by rw [hname]; exact decide_eq_true rfl⟩, ?_⟩
    · rw [sgOf_name h (by rw [hname]; exact hmem) (by rw [hname]; exact hna)]
      refine compileDecl_typed (K := tabK h) rfl hb' hself (fun f hf => ?_)
        (fun f hf pr hs => fap_sig h hc (hrefs f hf) hs) hrun
      rcases hrefs f hf with h1 | h1
      · left
        show (((progC ds).decl? f).map (RC.rcDecl (progC ds) · true)).isSome = true
        rwa [Option.isSome_map]
      · right
        have h2 := h
        simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h2
        have h3 : natPrimsC.all (fun f => decide (f ∈ specPrims)) = true := by decide +kernel
        simpa using List.all_eq_true.mp h3 f (h2.1.1.2 f h1)
    · rw [hp, hr]
      by_cases h1 : d.params.size = 1
      · rw [h1]; decide
      · simp [h1]
  rcases List.mem_append.mp hq with hq | hq
  · -- a companion
    obtain ⟨g, hg, e⟩ := List.mem_map.mp hq
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hname : (cloLitN (mangle (nameStr g)) (arC ds g)).name = mangle (nameStr g) ++ "._clo" := rfl
    have hmem : mangle (nameStr g) ++ "._clo" ∈ namesC ds Cs Bs :=
      List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨g, hg, rfl⟩))
    have hna : mangle (nameStr g) ++ "._clo" ≠ "pg_apply_1" :=
      hd2 _ (List.mem_map.mpr ⟨g, hg, rfl⟩) _ List.mem_cons_self
    have h2 := h
    simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h2
    obtain ⟨⟨hgd, h0⟩, -⟩ := h2.1.1.1.2 g hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hgd
    obtain ⟨fn, ms', hrun, hfn, hp, hr⟩ := decl_run h hc hd
    have har : arC ds d.name = d.params.size := by
      unfold arC IProg.arity?; rw [(frag_decl h hd).1]; rfl
    refine ⟨⟨?_, decide_eq_true rfl⟩, by rfl⟩
    rw [sgOf_name h (by rw [hname]; exact hmem) (by rw [hname]; exact hna)]
    refine cloLitN_typed h0 ?_
    show sgRC (tab ds Cs Bs) _ = _
    rw [sgRC_mem h (decl_mem hd), hfn, hp, hr, har]
  rcases List.mem_cons.mp hq with e | hq
  · -- `pg_apply_1`
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨⟨applyRC_typed _, decide_eq_true rfl⟩, by decide⟩
  · -- a builtin
    obtain ⟨f, hf, e⟩ := List.mem_map.mp hq
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨fn, pr, h1, -, ht, -, -, hlen⟩ := prim_facts h hf
    rw [h1]
    have hname : fn.name = mangle (nameStr f) := primLit_name h1
    have hmem : mangle (nameStr f) ∈ namesC ds Cs Bs := mem_names (prim_mem hf)
    have hna : mangle (nameStr f) ≠ "pg_apply_1" := fun e => hd3 (e ▸ List.mem_map.mpr ⟨f, hf, rfl⟩)
    refine ⟨⟨?_, by show decide (sym fn.name = _) = true; rw [hname]; exact decide_eq_true rfl⟩, ?_⟩
    case refine_2 =>
      simp only [Option.getD_some]
      rcases hlen with hlen | ⟨h3, h4⟩
      · show (decide (fn.params.length ≠ 1) || _) = true
        rw [decide_eq_true hlen]; rfl
      · show (_ || (decide (fn.params = [MTy.ptr]) && decide (fn.ret = MTy.ptr))) = true
        rw [decide_eq_true h3, decide_eq_true h4, Bool.and_self, Bool.or_true]
    show fnTyB (sgOf (tab ds Cs Bs) fn) fn = true
    rw [sgOf_name h (by rw [hname]; exact hmem) (by rw [hname]; exact hna)]
    refine fnTyB_mono (sg := ⟨sgP, false, fun _ => false⟩) (fun s x hs => ?_) rfl ht
    -- a symbol of the runtime is no symbol of the table
    have hfind : ∀ s', s' ∉ namesC ds Cs Bs →
        (tab ds Cs Bs).find? (fun q => q.1 == sym s') = none := by
      intro s' hs'
      refine List.find?_eq_none.mpr fun q hq he => hs' ?_
      obtain ⟨⟨s2, fn2⟩, hq2, rfl⟩ := List.mem_map.mp hq
      simp only [beq_iff_eq] at he
      subst he
      exact mem_names hq2
    show sgRC (tab ds Cs Bs) s = some x
    have hs' : sgP s = some x := hs
    unfold sgP at hs'
    split at hs'
    · cases hs'
    rename_i hsu
    unfold sgRC at hs' ⊢
    split at hs'
    · exact hs'
    · simp only [List.find?_nil, hsu, ite_false] at hs'
      obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hs'
      obtain ⟨hem, hes⟩ := find?_some_mem he
      simp only [beq_iff_eq] at hes
      subst hes
      rw [hfind e.name fun hm => (names_ok h hm).2 (List.mem_map.mpr ⟨e, hem, rfl⟩)]
      simp only [hsu, ite_false]
      exact hs'

end

/-- **`rcTypB` from the check of the λpure program and one successful run of the emitter.** -/
theorem rcTypB_of_check {e : FVarId} {root : Name} {ds : List (Decl .impure)} {C : Compiled}
    (h : rcCheckB e root ds = true) (hC : emitRC0 e root ds = .ok C) :
    rcTypB (dsOf e (reachD root ds) ds) (csOf (reachD root ds) ds) (bsOf (reachD root ds) ds) = true := by
  have G := gateR_sound h
  exact rcTypB_of_frag G.frag (emit_link h hC).1

end Middle.RouteRR.Rc0.Typ
