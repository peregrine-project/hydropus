import Middle.Shrink.One.Defs
import Middle.Shrink.Red.Rel

/-!
# The relation of the pass for types with one kept field

`OF T t t'`: `t'` is `t` with the types of the table `T` replaced by their kept field. Three rules are not congruences:

* `ctorU`: a constructor application of a type of `T`, whose arguments are related to `xs'`, is related to `xs'[k]`, if the others are `□`;
* `caseU`: a `match` is related to a `let` of the kept field, with `□` for the other variables;
* `projU`, `projB`: the projection of the kept field is the value; that of another field computes the value and is `□`.

The relation has no premise on environments. It is closed under closed substitution (`OF.csubst`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.EraseSim2
open LcnfProof.PassB.N (encLit?)

namespace Middle.One

open Middle (csubstB_get closednB_get mkApps_snoc')
open Middle.InstSpec (csubst_ctorApps)
open Middle.LBoxNat

/-- All elements except the one at `k` are `□`. -/
def OthersBox (k : Nat) (xs : List LBTerm) : Prop := ∀ j x, xs[j]? = some x → j ≠ k → x = .box

mutual
/-- The relation of the pass (see the head of the file). -/
inductive OF (T : Tab) : LBTerm → LBTerm → Prop
  | box : OF T .box .box
  | bvar (n : Nat) : OF T (.bvar n) (.bvar n)
  | fvar (x : FVarId) : OF T (.fvar x) (.fvar x)
  | lambda {na : BinderName} {b b' : LBTerm} : OF T b b' → isLimbs na = false → OF T (.lambda na b) (.lambda na b')
  | letIn {na : BinderName} {b b' c c' : LBTerm} : OF T b b' → OF T c c' → OF T (.letIn na b c) (.letIn na b' c')
  | app {f f' a a' : LBTerm} : OF T f f' → OF T a a' → OF T (.app f a) (.app f' a')
  | const (kn : Kername) : OF T (.const kn) (.const kn)
  | construct {i : InductiveId} {c : Nat} : T.get i = none → OF T (.construct i c .nil) (.construct i c .nil)
  | case {i : InductiveId} {p : Nat} {d d' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} : T.get i = none →
      OF T d d' → OFB T bs bs' → OF T (.case (i, p) d bs) (.case (i, p) d' bs')
  | proj {p : ProjectionInfo} {d d' : LBTerm} : T.get p.indType = none → OF T d d' → OF T (.proj p d) (.proj p d')
  | fix {ds ds' : List (@FixDef LBTerm)} {i : Nat} : OFD T ds ds' → OF T (.fix ds i) (.fix ds' i)
  | prim (p : PrimVal) : OF T (.prim p) (.prim p)
  | enc {na : BinderName} {b : LBTerm} : encLit? (.lambda na b) ≠ none → closedn 0 (.lambda na b) = true →
      OF T (.lambda na b) (.lambda na b)
  | ctorU {i : InductiveId} {n k : Nat} {xs xs' : List LBTerm} {a' : LBTerm} : T.get i = some (n, k) → OFL T xs xs' →
      xs'.length = n → xs'[k]? = some a' → OthersBox k xs' → OF T (mkApps (.construct i 0 .nil) xs) a'
  | caseU {i : InductiveId} {n k : Nat} {na : BinderName} {d d' b b' : LBTerm} {ns : List BinderName} : T.get i = some (n, k) →
      ns.length = n → k < n → OF T d d' → OF T b b' → OF T (.case (i, 0) d ((ns, b) :: .nil)) (.letIn na d' (boxSub n k b'))
  | projU {p : ProjectionInfo} {n : Nat} {d d' : LBTerm} : T.get p.indType = some (n, p.fieldIdx) → p.paramCount = 0 →
      OF T d d' → OF T (.proj p d) d'
  | projB {p : ProjectionInfo} {n k : Nat} {na : BinderName} {d d' : LBTerm} : T.get p.indType = some (n, k) → p.paramCount = 0 →
      p.fieldIdx ≠ k → OF T d d' → OF T (.proj p d) (.letIn na d' .box)
/-- `OF` on argument lists. -/
inductive OFL (T : Tab) : List LBTerm → List LBTerm → Prop
  | nil : OFL T .nil .nil
  | cons {a a' : LBTerm} {as as' : List LBTerm} : OF T a a' → OFL T as as' → OFL T (a :: as) (a' :: as')
/-- `OF` on case branches (same binders). -/
inductive OFB (T : Tab) : List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Prop
  | nil : OFB T .nil .nil
  | cons {ns : List BinderName} {b b' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} : OF T b b' → OFB T bs bs' →
      OFB T ((ns, b) :: bs) ((ns, b') :: bs')
/-- `OF` on fixpoint bodies (same names and indices). -/
inductive OFD (T : Tab) : List (@FixDef LBTerm) → List (@FixDef LBTerm) → Prop
  | nil : OFD T .nil .nil
  | cons {nm : BinderName} {b b' : LBTerm} {r : Nat} {ds ds' : List (@FixDef LBTerm)} : OF T b b' → OFD T ds ds' →
      OFD T (⟨nm, b, r⟩ :: ds) (⟨nm, b', r⟩ :: ds')
end

variable {T : Tab}

/-! ## Lengths and lookups -/

theorem OFL.length : ∀ {as as' : List LBTerm}, OFL T as as' → as.length = as'.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [OFL.length h]

theorem OFD.length : ∀ {ds ds' : List (@FixDef LBTerm)}, OFD T ds ds' → ds.length = ds'.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [OFD.length h]

theorem OFL.get {as as' : List LBTerm} (h : OFL T as as') {i : Nat} {a : LBTerm}
    (hi : as[i]? = some a) : ∃ a', as'[i]? = some a' ∧ OF T a a' := by
  induction as generalizing as' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem OFB.get {bs bs' : List (List BinderName × LBTerm)} (h : OFB T bs bs') {i : Nat}
    {br : List BinderName × LBTerm} (hi : bs[i]? = some br) : ∃ b', bs'[i]? = some (br.1, b') ∧ OF T br.2 b' := by
  induction bs generalizing bs' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem OFD.get {ds ds' : List (@FixDef LBTerm)} (h : OFD T ds ds') {i : Nat} {d : @FixDef LBTerm} (hi : ds[i]? = some d) :
    ∃ b', ds'[i]? = some ⟨d.name, b', d.principalArgIdx⟩ ∧ OF T d.body b' := by
  induction ds generalizing ds' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem OFL.append : ∀ {as as' bs bs' : List LBTerm}, OFL T as as' → OFL T bs bs' → OFL T (as ++ bs) (as' ++ bs')
  | [], [], _, _, .nil, h' => h'
  | _ :: _, _ :: _, _, _, .cons ha h, h' => .cons ha (OFL.append h h')

theorem OFL.drop : ∀ {as as' : List LBTerm}, OFL T as as' → ∀ n : Nat, OFL T (as.drop n) (as'.drop n)
  | [], [], .nil, _ => by simp only [List.drop_nil]; exact .nil
  | _ :: _, _ :: _, .cons ha h, 0 => .cons ha h
  | _ :: _, _ :: _, .cons _ h, n + 1 => OFL.drop h n

theorem OFL.reverse : ∀ {as as' : List LBTerm}, OFL T as as' → OFL T as.reverse as'.reverse
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons ha h => by
    simp only [List.reverse_cons]
    exact (OFL.reverse h).append (.cons ha .nil)

/-- Related spines. -/
theorem OF.mkApps : ∀ {as as' : List LBTerm}, OFL T as as' → ∀ {f f' : LBTerm}, OF T f f' →
    OF T (EraseProof.mkApps f as) (EraseProof.mkApps f' as')
  | [], [], .nil, _, _, hf => hf
  | _ :: _, _ :: _, .cons ha h, _, _, hf => OF.mkApps h (.app hf ha)

/-! ## `□` for variables -/

theorem closedn_boxN {k j : Nat} (hj : j ≤ k) : ∀ (m : Nat) {b : LBTerm}, closedn (k + m) b = true → closedn k (boxN m j b) = true
  | 0, _, h => h
  | m + 1, _, h => closedn_boxN hj m (closedn_csubst rfl _ _ _ (by rwa [Nat.add_assoc]) (by omega))

theorem closedn_boxSub {n k K : Nat} (hk : k < n) {b : LBTerm} (h : closedn (K + n) b = true) : closedn (K + 1) (boxSub n k b) = true :=
  closedn_boxN (by omega) k (closedn_boxN (Nat.zero_le _) (n - 1 - k) (by rwa [show K + 1 + k + (n - 1 - k) = K + n by omega]))

theorem csubst_boxN {u : LBTerm} (hu : closedn 0 u = true) {M j : Nat} (hj : j ≤ M) : ∀ (m : Nat) (b : LBTerm),
    csubst u M (boxN m j b) = boxN m j (csubst u (M + m) b)
  | 0, _ => rfl
  | m + 1, b => by
    rw [boxN, csubst_boxN hu hj m, csubst_comm hu rfl b j (M + m) (by omega)]; rfl

theorem csubst_boxSub {u : LBTerm} (hu : closedn 0 u = true) {n k K : Nat} (hk : k < n) (b : LBTerm) :
    csubst u (K + 1) (boxSub n k b) = boxSub n k (csubst u (K + n) b) := by
  unfold boxSub
  rw [csubst_boxN hu (by omega), csubst_boxN hu (Nat.zero_le _), show K + 1 + k + (n - 1 - k) = K + n by omega]

/-! ## The other fields -/

theorem OthersBox.map {k : Nat} {xs : List LBTerm} (h : OthersBox k xs) {g : LBTerm → LBTerm} (hg : g .box = .box) :
    OthersBox k (xs.map g) := by
  intro j x hx hj
  rw [List.getElem?_map, Option.map_eq_some_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [h j y hy hj, hg]

theorem csubstL_map (u : LBTerm) (K : Nat) : ∀ as : List LBTerm, csubstL u K as = as.map (csubst u K)
  | [] => rfl
  | a :: as => by rw [csubstL, csubstL_map u K as]; rfl

/-! ## Closedness -/

mutual
/-- `OF` keeps closedness. -/
theorem OF.closedn {t t' : LBTerm} : OF T t t' → ∀ K, closedn K t = true → closedn K t' = true
  | .box, _, h => h
  | .bvar _, _, h => h
  | .fvar _, _, h => h
  | .enc _ _, _, h => h
  | .lambda hb _, K, h => by
    simp only [EraseProof.closedn] at h ⊢; exact OF.closedn hb _ h
  | .letIn hb hc, K, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨OF.closedn hb _ h.1, OF.closedn hc _ h.2⟩
  | .app hf ha, K, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨OF.closedn hf _ h.1, OF.closedn ha _ h.2⟩
  | .const _, _, h => h
  | .construct _, _, h => h
  | .case _ hd hbs, K, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨OF.closedn hd _ h.1, OFB.closedn hbs _ h.2⟩
  | .proj _ hd, K, h => by
    simp only [EraseProof.closedn] at h ⊢; exact OF.closedn hd _ h
  | .fix hds, K, h => by
    simp only [EraseProof.closedn] at h ⊢
    rw [← OFD.length hds]; exact OFD.closedn hds _ h
  | .prim _, _, h => h
  | .ctorU _ hxs _ ha _, K, h => OFL.closedn hxs K (cl_mkApps.mp h).2 _ (List.mem_of_getElem? ha)
  | .caseU _ hn hk hd hb, K, h => by
    simp only [EraseProof.closedn, closednB, Bool.and_eq_true] at h ⊢
    exact ⟨OF.closedn hd _ h.1, closedn_boxSub hk (OF.closedn hb _ (hn ▸ h.2.1))⟩
  | .projU _ _ hd, K, h => by
    simp only [EraseProof.closedn] at h; exact OF.closedn hd _ h
  | .projB _ _ _ hd, K, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢; exact ⟨OF.closedn hd _ h, trivial⟩
termination_by structural h => h
theorem OFL.closedn {as as' : List LBTerm} : OFL T as as' → ∀ K, (∀ a ∈ as, EraseProof.closedn K a = true) →
    ∀ a ∈ as', EraseProof.closedn K a = true
  | .nil, _, h => h
  | .cons ha has, K, h => List.forall_mem_cons.mpr
    ⟨OF.closedn ha K (h _ List.mem_cons_self), OFL.closedn has K (fun a m => h a (List.mem_cons_of_mem _ m))⟩
termination_by structural h => h
theorem OFB.closedn {bs bs' : List (List BinderName × LBTerm)} : OFB T bs bs' → ∀ K,
    closednB K bs = true → closednB K bs' = true
  | .nil, _, h => h
  | .cons hb hbs, K, h => by
    simp only [closednB, Bool.and_eq_true] at h ⊢
    exact ⟨OF.closedn hb _ h.1, OFB.closedn hbs _ h.2⟩
termination_by structural h => h
theorem OFD.closedn {ds ds' : List (@FixDef LBTerm)} : OFD T ds ds' → ∀ K,
    closednD K ds = true → closednD K ds' = true
  | .nil, _, h => h
  | .cons hb hds, K, h => by
    simp only [closednD, Bool.and_eq_true] at h ⊢
    exact ⟨OF.closedn hb _ h.1, OFD.closedn hds _ h.2⟩
termination_by structural h => h
end

/-! ## Closed substitution -/

mutual
/-- **`OF` is closed under the closed substitution of related closed terms.** -/
theorem OF.csubst {u u' : LBTerm} (hu' : EraseProof.closedn 0 u' = true) (huu : OF T u u') {t t' : LBTerm} :
    OF T t t' → ∀ K, OF T (EraseProof.csubst u K t) (EraseProof.csubst u' K t')
  | .box, _ => .box
  | .bvar n, K => by
    simp only [EraseProof.csubst]
    split
    · exact huu
    · split
      · exact .bvar _
      · exact .bvar _
  | .fvar x, _ => .fvar x
  | .lambda hb hn, K => .lambda (OF.csubst hu' huu hb (K + 1)) hn
  | .enc he hc, K => by
    rw [csubst_closedn u _ 0 K hc (Nat.zero_le _), csubst_closedn u' _ 0 K hc (Nat.zero_le _)]
    exact .enc he hc
  | .letIn hb hc, K => .letIn (OF.csubst hu' huu hb K) (OF.csubst hu' huu hc (K + 1))
  | .app hf ha, K => .app (OF.csubst hu' huu hf K) (OF.csubst hu' huu ha K)
  | .const kn, _ => .const kn
  | .construct hi, _ => .construct hi
  | .case hi hd hbs, K => .case hi (OF.csubst hu' huu hd K) (OFB.csubst hu' huu hbs K)
  | .proj hi hd, K => .proj hi (OF.csubst hu' huu hd K)
  | .fix hds, K => by
    simp only [EraseProof.csubst]
    rw [← OFD.length hds]
    exact .fix (OFD.csubst hu' huu hds _)
  | .prim p, _ => .prim p
  | .ctorU hi hxs hl ha ho, K => by
    rw [csubst_ctorApps]
    exact .ctorU hi (OFL.csubst hu' huu hxs K) (by rw [List.length_map]; exact hl) (by rw [List.getElem?_map, ha]; rfl) (ho.map rfl)
  | .caseU (b' := b') hi hn hk hd hb, K => by
    simp only [EraseProof.csubst, csubstB, hn]
    rw [csubst_boxSub hu' hk b']
    exact .caseU hi hn hk (OF.csubst hu' huu hd K) (OF.csubst hu' huu hb _)
  | .projU hi hp hd, K => .projU hi hp (OF.csubst hu' huu hd K)
  | .projB hi hp hk hd, K => .projB hi hp hk (OF.csubst hu' huu hd K)
theorem OFL.csubst {u u' : LBTerm} (hu' : EraseProof.closedn 0 u' = true) (huu : OF T u u') {as as' : List LBTerm} :
    OFL T as as' → ∀ K, OFL T (as.map (EraseProof.csubst u K)) (as'.map (EraseProof.csubst u' K))
  | .nil, _ => .nil
  | .cons ha has, K => .cons (OF.csubst hu' huu ha K) (OFL.csubst hu' huu has K)
theorem OFB.csubst {u u' : LBTerm} (hu' : EraseProof.closedn 0 u' = true) (huu : OF T u u')
    {bs bs' : List (List BinderName × LBTerm)} : OFB T bs bs' → ∀ K, OFB T (csubstB u K bs) (csubstB u' K bs')
  | .nil, _ => .nil
  | .cons hb hbs, K => .cons (OF.csubst hu' huu hb _) (OFB.csubst hu' huu hbs K)
theorem OFD.csubst {u u' : LBTerm} (hu' : EraseProof.closedn 0 u' = true) (huu : OF T u u')
    {ds ds' : List (@FixDef LBTerm)} : OFD T ds ds' → ∀ K, OFD T (csubstD u K ds) (csubstD u' K ds')
  | .nil, _ => .nil
  | .cons hb hds, K => .cons (OF.csubst hu' huu hb K) (OFD.csubst hu' huu hds K)
end

/-- `OF` is closed under `substl` of related closed terms. -/
theorem OF.substl : ∀ {us us' : List LBTerm}, OFL T us us' → (∀ u ∈ us', EraseProof.closedn 0 u = true) →
    ∀ {t t' : LBTerm}, OF T t t' → OF T (EraseProof.substl us t) (EraseProof.substl us' t')
  | [], [], _, _, _, _, h => h
  | _ :: us, _ :: us', .cons hu hus, hc, _, _, h =>
    OF.substl (us := us) (us' := us') hus (fun v hv => hc v (List.mem_cons_of_mem _ hv))
      (OF.csubst (hc _ List.mem_cons_self) hu h 0)

/-! ## The branch at a value -/

theorem substl_boxes {b : LBTerm} : ∀ (l : List LBTerm), (∀ x ∈ l, x = .box) → substl l b = boxN l.length 0 b := by
  intro l
  induction l generalizing b with
  | nil => intro _; rfl
  | cons x l ih =>
    intro h
    rw [h x List.mem_cons_self]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem boxN_csubst {a : LBTerm} (ha : closedn 0 a = true) : ∀ (m : Nat) (c : LBTerm),
    boxN m 0 (csubst a 0 c) = csubst a 0 (boxN m 1 c)
  | 0, _ => rfl
  | m + 1, c => by rw [boxN, csubst_comm rfl ha c 0 0 (Nat.le_refl _), boxN_csubst ha m]; rfl

/-- **The fields in a branch**, if all but the one at `k` are `□`: `boxSub`, and then the field. -/
theorem substl_others {k : Nat} {xs : List LBTerm} {a b : LBTerm} (ha : closedn 0 a = true) (hk : xs[k]? = some a)
    (ho : OthersBox k xs) : substl xs.reverse b = csubst a 0 (boxSub xs.length k b) := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hk
  have e : xs = xs.take k ++ a :: xs.drop (k + 1) := by
    rw [← hget, List.getElem_cons_drop, List.take_append_drop]
  have h1 : ∀ x ∈ (xs.take k).reverse, x = .box := by
    intro x hx
    obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_reverse.mp hx)
    have hjk : j < k := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      rw [List.length_take] at this; omega
    rw [List.getElem?_take_of_lt hjk] at hj
    exact ho j x hj (by omega)
  have h2 : ∀ x ∈ (xs.drop (k + 1)).reverse, x = .box := by
    intro x hx
    obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_reverse.mp hx)
    rw [List.getElem?_drop] at hj
    exact ho _ x hj (by omega)
  have hs : substl xs.reverse b = substl (xs.take k).reverse (csubst a 0 (substl (xs.drop (k + 1)).reverse b)) := by
    conv => lhs; rw [e]
    simp [substl, List.foldl_append]
  rw [hs, substl_boxes _ h2, substl_boxes _ h1, boxN_csubst ha]
  unfold boxSub
  rw [List.length_reverse, List.length_reverse, List.length_take, List.length_drop, Nat.min_eq_left (by omega),
    show xs.length - (k + 1) = xs.length - 1 - k by omega]

end Middle.One
