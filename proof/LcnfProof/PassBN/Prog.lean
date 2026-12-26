import LcnfProof.PassBN.Correct3
import LcnfProof.PassBN.Check

/-!
# The run of pass B on a program

What a successful compilation of a program gives, for the correctness theorems of `Prog1.lean` to
`Prog3.lean`.

* `compileProgramM_inv`: a successful run of `compileProgramM` emits the global of every reachable
  constant, the global `mainName` of the main term, and the global `boxName`, each from its code.
* `progCheck`: computed checks on a compiled program: distinct names, a closed main term, closed
  bodies, the reachable constants closed under references, and no declaration with the name of an
  operation on numbers. In such a program every declaration is found under its name (`stIn_final`),
  and the operations are builtins (`progOfDecls_nat`).
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure AsmNat

/-! ## Closed terms -/

mutual
theorem occ_of_closedn : ∀ (t : LBTerm) (k i : Nat), closedn k t = true → k ≤ i → occ i t = false
  | .box, _, _, _, _ | .fvar _, _, _, _, _ | .const _, _, _, _, _ | .prim _, _, _, _, _ => by
    simp [occ]
  | .bvar n, k, i, h, hi => by simp [closedn] at h; simp [occ]; omega
  | .lambda _ b, k, i, h, hi => by
    simp only [closedn] at h; simp only [occ]; exact occ_of_closedn b _ _ h (by omega)
  | .letIn _ b b', k, i, h, hi => by
    simp only [closedn, Bool.and_eq_true] at h
    simp only [occ, Bool.or_eq_false_iff]
    exact ⟨occ_of_closedn b _ _ h.1 hi, occ_of_closedn b' _ _ h.2 (by omega)⟩
  | .app u v, k, i, h, hi => by
    simp only [closedn, Bool.and_eq_true] at h
    simp only [occ, Bool.or_eq_false_iff]
    exact ⟨occ_of_closedn u _ _ h.1 hi, occ_of_closedn v _ _ h.2 hi⟩
  | .construct _ _ as, k, i, h, hi => by
    simp only [closedn] at h; simp only [occ]; exact occL_of_closednL as _ _ h hi
  | .case _ c brs, k, i, h, hi => by
    simp only [closedn, Bool.and_eq_true] at h
    simp only [occ, Bool.or_eq_false_iff]
    exact ⟨occ_of_closedn c _ _ h.1 hi, occB_of_closednB brs _ _ h.2 hi⟩
  | .proj _ c, k, i, h, hi => by
    simp only [closedn] at h; simp only [occ]; exact occ_of_closedn c _ _ h hi
  | .fix defs _, k, i, h, hi => by
    simp only [closedn] at h; simp only [occ]; exact occD_of_closednD defs _ _ h (by omega)
theorem occL_of_closednL : ∀ (ts : List LBTerm) (k i : Nat), closednL k ts = true → k ≤ i →
    occL i ts = false
  | [], _, _, _, _ => by simp [occL]
  | t :: ts, k, i, h, hi => by
    simp only [closednL, Bool.and_eq_true] at h
    simp only [occL, Bool.or_eq_false_iff]
    exact ⟨occ_of_closedn t _ _ h.1 hi, occL_of_closednL ts _ _ h.2 hi⟩
theorem occB_of_closednB : ∀ (bs : List (List BinderName × LBTerm)) (k i : Nat),
    closednB k bs = true → k ≤ i → occB i bs = false
  | [], _, _, _, _ => by simp [occB]
  | (ns, t) :: bs, k, i, h, hi => by
    simp only [closednB, Bool.and_eq_true] at h
    simp only [occB, Bool.or_eq_false_iff]
    exact ⟨occ_of_closedn t _ _ h.1 (by omega), occB_of_closednB bs _ _ h.2 hi⟩
theorem occD_of_closednD : ∀ (ds : List (@FixDef LBTerm)) (k i : Nat),
    closednD k ds = true → k ≤ i → occD i ds = false
  | [], _, _, _, _ => by simp [occD]
  | ⟨_, b, _⟩ :: ds, k, i, h, hi => by
    simp only [closednD, Bool.and_eq_true] at h
    simp only [occD, Bool.or_eq_false_iff]
    exact ⟨occ_of_closedn b _ _ h.1 hi, occD_of_closednD ds _ _ h.2 hi⟩
end

/-! ## Lookups in the output -/

theorem find?_of_nodup {α β : Type} [BEq β] [LawfulBEq β] {key : α → β} :
    ∀ {l : List α} {a : α}, (l.map key).Nodup → a ∈ l → l.find? (fun x => key x == key a) = some a
  | [], _, _, h => by simp at h
  | b :: l, a, hn, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rw [List.find?_cons]
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have hne : (key b == key a) = false := by
        simp only [beq_eq_false_iff_ne]
        intro e; exact hn.1 ⟨a, h, e.symm⟩
      rw [hne]
      exact find?_of_nodup hn.2 h

theorem stIn_final {s : St} (hn : (s.decls.toList.map (·.name)).Nodup)
    (ho : (s.origins.map (·.1)).Nodup) :
    StIn (progOfDecls s.decls) (originOf ⟨s.decls, s.origins⟩) s := by
  refine ⟨fun d hd => ?_, fun f o hf => ?_⟩
  · show s.decls.find? (·.name == d.name) = some d
    rw [← Array.find?_toList]
    exact find?_of_nodup (key := (·.name)) hn hd
  · simp only [originOf]
    have := find?_of_nodup (key := (·.1)) ho hf
    simp only at this
    rw [this]; rfl

/-! ## Loops -/

/-- A loop whose body always continues runs the body of each element between its start and its
end. -/
theorem forIn_each {lenv : GlobalDeclarations} {α β : Type} {body : α → β → M (ForInStep β)} :
    ∀ (l : List α) (b : β) {st st' : St} {r : β},
    runM (ForIn.forIn l b body) lenv st = .ok (r, st') → (∀ a b, Mono (body a b)) →
    (∀ a b st r st', runM (body a b) lenv st = .ok (r, st') → ∃ b', r = .yield b') →
    ∀ a ∈ l, ∃ b0 s1 r1 s2, St.Le st s1 ∧ runM (body a b0) lenv s1 = .ok (r1, s2) ∧ St.Le s2 st'
  | [], _, _, _, _, _, _, _, a, ha => by simp at ha
  | c :: l, b, st, st', r, h, hm, hy, a, ha => by
    simp only [List.forIn_cons] at h
    obtain ⟨r1, st1, h1, h2⟩ := runM_bind_ok.mp h
    obtain ⟨b', rfl⟩ := hy _ _ _ _ _ h1
    simp only at h2
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, st, _, st1, St.Le.refl _, h1, (Mono.forIn hm l _).le _ _ _ _ h2⟩
    · obtain ⟨b0, s1, r1', s2, hl1, hr, hl2⟩ := forIn_each l b' h2 hm hy a ha
      exact ⟨b0, s1, r1', s2, ((hm c b).le _ _ _ _ h1).trans hl1, hr, hl2⟩

theorem Mono.wrapDecl (ind : InductiveId) (c : Nat) : Mono (PassB.wrapDecl ind c) := by
  unfold PassB.wrapDecl; repeat nmono_step'

theorem Mono.boxDecl : Mono PassB.boxDecl := by
  unfold PassB.boxDecl; repeat nmono_step'

theorem St.Le.mem_decls {st st' : St} {d : Decl .impure} (h : St.Le st st')
    (hd : d ∈ st.decls.toList) : d ∈ st'.decls.toList := by
  obtain ⟨⟨ds, hds⟩, _, _⟩ := h
  rw [hds]; exact List.mem_append_left _ hd

theorem runM_throw_ne {α β : Type} {e : PassBError} {f : α → M β} {lenv : GlobalDeclarations}
    {st st' : St} {b : β} : runM ((throw e : M α) >>= f) lenv st ≠ .ok (b, st') := by
  intro h
  obtain ⟨a, s, h1, _⟩ := runM_bind_ok.mp h
  cases h1

theorem runM_emitDecl_inv {lenv : GlobalDeclarations} {d : Decl .impure} {st st' : St} {u : Unit}
    (h : runM (emitDecl d) lenv st = .ok (u, st')) : St.Le st st' ∧ d ∈ st'.decls.toList := by
  rw [runM_emitDecl] at h
  cases h
  exact ⟨⟨⟨[d], by simp⟩, ⟨[], by simp⟩, Nat.le_refl _⟩, by simp⟩

/-! ## The run of `compileProgramM` -/

/-- What a successful run of `compileProgramM t` emits: the global of each reachable constant,
compiled from its body; the global `mainName`, compiled from `t`; and the global `boxName`. -/
theorem compileProgramM_inv {lenv : GlobalDeclarations} {t : LBTerm} {st s : St} {u : Unit}
    (h : runM (compileProgramM t) lenv st = .ok (u, s)) :
    (∀ kn ∈ reachable lenv t, ∀ decl b, lookupConst lenv kn = some decl → decl.cst_body = some b →
      ∃ s0 s1 s2 c0 a0 c x, runM (compileTerm [] b) lenv s0 = .ok ((c0, a0), s1) ∧
        runM (mat (c0, a0)) lenv s1 = .ok ((c, x), s2) ∧ St.Le s2 s ∧
        mkDecl (constName lenv kn) [] (c (.return x)) ∈ s.decls.toList) ∧
    (∃ s0 s1 s2 c0 a0 c x, runM (compileTerm [] t) lenv s0 = .ok ((c0, a0), s1) ∧
        runM (mat (c0, a0)) lenv s1 = .ok ((c, x), s2) ∧ St.Le s2 s ∧
        mkDecl mainName [] (c (.return x)) ∈ s.decls.toList) ∧
    (∃ x y, mkDecl boxName [x] (letV y (.pap boxName #[]) (.return y)) ∈ s.decls.toList) := by
  simp only [compileProgramM] at h
  obtain ⟨l, st0, h0, h1⟩ := runM_bind_ok.mp h
  cases h0
  obtain ⟨u1, st1, h2, h3⟩ := runM_bind_ok.mp h1
  obtain ⟨⟨c0, a0⟩, st2, h4, h5⟩ := runM_bind_ok.mp h3
  obtain ⟨⟨c, x⟩, st3, h6, h7⟩ := runM_bind_ok.mp h5
  obtain ⟨u2, st4, h8, h9⟩ := runM_bind_ok.mp h7
  obtain ⟨le4, hmain⟩ := runM_emitDecl_inv h8
  obtain ⟨bd, st5, h10, h11⟩ := runM_bind_ok.mp h9
  obtain ⟨u3, st6, h12, h13⟩ := runM_bind_ok.mp h11
  obtain ⟨le6, hbox⟩ := runM_emitDecl_inv h12
  obtain ⟨u4, st7, h14, h15⟩ := runM_bind_ok.mp h13
  simp only [runM_pure_ok] at h15
  obtain ⟨-, rfl⟩ := h15
  have le7 : St.Le st6 st7 := (Mono.forIn (fun _ _ => by
    repeat (first | exact Mono.wrapDecl _ _ | nmono_step')) _ _).le _ _ _ _ h14
  have le5 := Mono.boxDecl.le _ _ _ _ h10
  have le47 := le4.trans (le5.trans (le6.trans le7))
  refine ⟨?_, ⟨st1, st2, st3, c0, a0, c, x, h4, h6, le47, ?_⟩, ?_⟩
  · intro kn hkn decl b hl hb
    obtain ⟨b0, s1, r1, s2, hl1, hr, hl2⟩ := forIn_each _ _ h2
      (fun a b => by repeat (first | exact compileTerm_mono _ _ | nmono_step'))
      (fun a b st r st' h => by
        split at h
        · obtain ⟨_, _, _, h'⟩ := runM_bind_ok.mp h
          obtain ⟨_, _, _, h'⟩ := runM_bind_ok.mp h'
          obtain ⟨_, _, _, h'⟩ := runM_bind_ok.mp h'
          simp only [runM_pure_ok] at h'
          exact ⟨_, h'.1.symm⟩
        · split at h
          · exact absurd h runM_throw_ne
          · simp only [runM_pure_ok] at h
            exact ⟨_, h.1.symm⟩
        · exact absurd h runM_throw_ne) kn hkn
    simp only [hl] at hr
    obtain ⟨bd'⟩ := decl
    simp only at hb; subst hb
    dsimp only at hr
    obtain ⟨⟨c0', a0'⟩, s3, h16, h17⟩ := runM_bind_ok.mp hr
    obtain ⟨⟨c', x'⟩, s4, h18, h19⟩ := runM_bind_ok.mp h17
    obtain ⟨u5, s5, h20, h21⟩ := runM_bind_ok.mp h19
    obtain ⟨le20, hmem⟩ := runM_emitDecl_inv h20
    simp only [runM_pure_ok] at h21
    obtain ⟨-, rfl⟩ := h21
    have le_end : St.Le s5 _ := hl2.trans ((compileTerm_mono _ _).le _ _ _ _ h4 |>.trans
      ((Mono.mat _).le _ _ _ _ h6 |>.trans le47))
    exact ⟨s1, s3, s4, c0', a0', c', x', h16, h18, le20.trans le_end, le_end.mem_decls hmem⟩
  · exact (le5.trans (le6.trans le7)).mem_decls hmain
  · simp only [boxDecl, bindV] at h10
    obtain ⟨x1, s1, h16, h17⟩ := runM_bind_ok.mp h10
    obtain ⟨⟨c1, y1⟩, s2, h18, h19⟩ := runM_bind_ok.mp h17
    obtain ⟨y2, s3, h20, h21⟩ := runM_bind_ok.mp h18
    obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h20
    simp only [runM_pure_ok, Prod.mk.injEq] at h21 h19
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h21
    obtain ⟨rfl, rfl⟩ := h19
    exact ⟨x1, pbVar s1.nextVar, le7.mem_decls hbox⟩

/-! ## Programs -/

/-- Membership of a kername, by `DecidableEq`. -/
def memK (kn : Kername) (l : List Kername) : Bool := l.any fun k => decide (k = kn)

theorem memK_iff {kn : Kername} {l : List Kername} : memK kn l = true ↔ kn ∈ l := by
  simp [memK]

/-- The decidable checks on a compiled program: unique names of the globals and of the origins,
a closed main term, closed bodies of the reachable constants, the reachable constants closed
under the constants of their bodies (`reachable` iterates `lenv.length + 1` rounds; the check
confirms the fixed point on the program at hand), and no declaration named as an operation of
`natOps`. -/
def progCheck (lenv : GlobalDeclarations) (t : LBTerm) (out : PassBOut) : Bool :=
  decide ((out.decls.toList.map (·.name)).Nodup) && decide ((out.origins.map (·.1)).Nodup) &&
  closedn 0 t && (constsOf t).all (fun kn => memK kn (reachable lenv t)) &&
  ((reachable lenv t).all fun kn => match lookupConst lenv kn with
    | some { cst_body := some b } =>
      closedn 0 b && (constsOf b).all (fun kn' => memK kn' (reachable lenv t))
    | _ => true) &&
  natOps.all fun op => out.decls.toList.all fun d => !(d.name == op.name)

/-- The builtin of each operation of `natOps` is `gI op`. -/
theorem natPrimsB_op : ∀ op ∈ natOps, natPrimsB op.name = some (op.ar, gI op) := by
  intro op hop
  simp only [natPrimsB, find?_name_of_nodup natOps_nodup hop, Option.map_some]

/-- The builtins of a program whose declarations do not use the names of `natOps`. -/
theorem progOfDecls_nat {ds : Array (Decl .impure)}
    (h : ∀ op ∈ natOps, ∀ d ∈ ds.toList, (d.name == op.name) = false) :
    ∀ op ∈ natOps, (progOfDecls ds).decl? op.name = none ∧
      (progOfDecls ds).prim? op.name = some (op.ar, gI op) := by
  intro op hop
  refine ⟨?_, natPrimsB_op op hop⟩
  simp only [progOfDecls]
  rw [Array.find?_eq_none]
  intro d hd
  have := h op hop d (by simpa using hd)
  simpa using this

/-- The hypotheses of `passB_correct`: the checks, the shape of the constructor wrappers, the code
of the globals lifted from `λ`s (`LamCode`), and the hypothesis per fixpoint global
(`CalleeSim`). -/
structure ProgHyp (lenv : GlobalDeclarations) (t : LBTerm) (out : PassBOut) : Prop where
  check : progCheck lenv t out = true
  wrap : ∀ (ind : InductiveId) (c : Nat) mib oib cb, lookupCtor lenv ind c = some (mib, oib, cb) →
    0 < mib.npars + cb.nargs →
    WrapSem (progOfDecls out.decls) (ctorWrapName lenv ind c) (ctorInfo ind c (mib.npars + cb.nargs))
  lamCode : ∀ f n b, originOf out f = some (.lam n b) →
    LamCode lenv (progOfDecls out.decls) (originOf out) (reachable lenv t) f n b
  fixCallee : ∀ f n mfix i, originOf out f = some (.fix n mfix i) →
    CalleeSim lenv (progOfDecls out.decls) (originOf out) f (.fix n mfix i)

theorem passBOut_inv {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (h : passBOut lenv t = .ok out) :
    ∃ s, runM (compileProgramM t) lenv {} = .ok ((), s) ∧ out = ⟨s.decls, s.origins⟩ := by
  simp only [passBOut] at h
  cases hr : (((compileProgramM t).run {}).run lenv) with
  | error e => rw [hr] at h; cases h
  | «ok» p =>
    rw [hr] at h
    obtain ⟨u, s⟩ := p
    cases h
    exact ⟨s, hr, rfl⟩

/-- **Pass B is correct on programs** (`PassBCorrect` of `PassB/Spec.lean` under `ProgHyp`): if
the main term evaluates in λ□env to `v` and `passBOut` compiles the program, the entry
`mainName` of the λpure program evaluates, with enough fuel, to a value related to `v`. -/
theorem passB_correct {lenv : GlobalDeclarations} {t : LBTerm} {v : EVal} {out : PassBOut}
    (h : EvalEnv lenv [] t v) (hout : passBOut lenv t = .ok out) (HP : ProgHyp lenv t out) :
    ∃ n w, Impure.evalDecl (progOfDecls out.decls) n mainName = .ok w ∧
      W lenv (originOf out) v w := by
  have HL := HP.lamCode
  have HF := HP.fixCallee
  have HW := HP.wrap
  have hchk := HP.check
  obtain ⟨s, hs, rfl⟩ := passBOut_inv hout
  simp only [progCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, memK_iff] at hchk
  obtain ⟨⟨⟨⟨⟨hn, ho⟩, hcl⟩, hmain⟩, hreach⟩, hnat⟩ := hchk
  have hst := stIn_final hn ho
  obtain ⟨hconsts, ⟨s0, s1, s2, c0, a0, c, x, h1, h2, hle, hmem⟩, ⟨bx, by_, hbox⟩⟩ :=
    compileProgramM_inv hs
  have H : CodeHyp lenv (progOfDecls s.decls) := ⟨⟨bx, by_, hst.1 _ hbox⟩, HW,
    progOfDecls_nat fun op hop d hd => by simpa using hnat op hop d hd⟩
  have HK : ConstCode lenv (progOfDecls s.decls) (originOf ⟨s.decls, s.origins⟩)
      (reachable lenv t) := by
    intro kn decl b hkn hl hb
    have hr := hreach kn hkn
    rw [hl] at hr
    obtain ⟨bd⟩ := decl
    simp only at hb; subst hb
    simp only [Bool.and_eq_true, List.all_eq_true, memK_iff] at hr
    obtain ⟨t0, t1, t2, d0, e0, d, y, k1, k2, kle, kmem⟩ := hconsts kn hkn _ b hl rfl
    exact ⟨hr.2, fun i => occ_of_closedn b 0 i hr.1 (Nat.zero_le _),
      t0, t1, t2, d0, e0, d, y, k1, k2, hst.mono kle, hst.1 _ kmem⟩
  obtain ⟨n, w, hn', hW⟩ := lbox_pure_correct H HK HL HF h (Γ := []) (σ := [])
    (fun kn hk => hmain kn hk) (fun i hi => by
      have := occ_of_closedn t 0 i hcl (Nat.zero_le _)
      rw [this] at hi; cases hi) EnvRel.nil FreshFrom.nil rfl h1 h2 (hst.mono hle)
  refine ⟨n, w, ?_, hW⟩
  have hd : (progOfDecls s.decls).decl? mainName = some (mkDecl mainName [] (c (.return x))) :=
    hst.1 _ hmem
  simp only [Impure.evalDecl, hd, mkDecl]
  simpa using hn'

end LcnfProof.PassB.N
