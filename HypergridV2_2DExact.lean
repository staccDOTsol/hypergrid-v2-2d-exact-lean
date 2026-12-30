/-
  Exact single-point induced saturation spectrum for the V_2 poset (and dual
  Lambda_2 poset) in EVERY 2D hypergrid [t1] x [t2]:

    For ALL t1 >= 1 and ALL t2 >= 1, EVERY duplicate-free induced-V_2-saturated
    subset F of [t1] x [t2] has the EXACT same cardinality:

      |F| = t1 + t2 - 1

    In particular, sat*([t1] x [t2], V_2) = SAT*([t1] x [t2], V_2) = t1 + t2 - 1
    and sat*([t]^2, V_2) = SAT*([t]^2, V_2) = 2 * t - 1 for all t >= 1.

  Proof outline (elementary bipartite forest/tree characterization):
  1. Existence (canonChain2): The L-shaped maximal chain
     {(x, 0) : x < t1} union {(t1 - 1, y) : 0 < y < t2} has exact size
     t1 + t2 - 1, is V_2-free, and every missing (x, y) has x < t1 - 1 and
     y > 0, forming an induced V_2 with (0, 0) and (t1 - 1, 0).
  2. Upper bound (v2_free_length_le): Every V_2-free family F in [t1] x [t2]
     satisfies |F| <= t1 + t2 - 1. Proof by induction on |F|: take p = (x, y) in F
     minimizing x + y; then either no other point of F shares column x or no
     other point of F shares row y (else (x, y) < (x, y'), (x', y) forms a V_2).
     Deleting p shrinks the active column+row support by at least 1.
  3. Lower bound (sat_grid2_V2_ge): Every V_2-saturated family F in [t1] x [t2]
     satisfies t1 + t2 - 1 <= |F|:
     - top = (t1 - 1, t2 - 1) lies in F.
     - Full coordinate projection (empty_col_has_free_pt, grid2_hit_every_col,
       grid2_hit_every_row): if column c is empty, let ys in [t2] maximize y
       among those safe from right-side witnesses (no a in F_<, w in F_> with
       a < (c, y), a < w, w.2 < y); then (c, ys) is V_2-free in F. Rows follow
       by coordinate swap symmetry.
     - Bipartite connectivity (grid2_bipartite_connected): for any nontrivial
       bipartition [t1] = A1 + B1, [t2] = A2 + B2 with F subset (A1 x A2) union
       (B1 x B2), pick a comparable cross-pair (p, q) in F with p < q minimizing
       q.1 + q.2 and then maximizing p.2; then Z = (q.1, p.2) is mixed (not in F)
       and V_2-free in F.
     - Spanning edge count (grow_spanning_edges): t1 + t2 - 1 <= |F|.
  4. Order-duality corollary: exact single-point spectrum for Lambda_2 via
     coordinate reversal (x, y) -> (t1 - 1 - x, t2 - 1 - y).

  Standalone Lean 4.37.1 proof (-DautoImplicit=false, zero imports, zero
  Mathlib, zero Std, zero set_option, zero sorry, zero native_decide;
  standard axioms only).

  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace HypergridV2_2DExact

-- ============================================================================
-- Section 0: Small Init-only List Helpers
-- ============================================================================

theorem erase_length_of_mem {α : Type} [DecidableEq α] {a : α} {l : List α}
    (h : a ∈ l) : (l.erase a).length + 1 = l.length := by
  induction l with
  | nil => cases h
  | cons b bs ih =>
    rw [List.erase_cons]
    by_cases hba : b = a
    · subst hba; simp
    · have hbeq : (b == a) = false := beq_false_of_ne hba
      rw [hbeq]
      simp only [Bool.false_eq_true, ite_false, List.length_cons]
      have ha' : a ∈ bs := (List.mem_cons.mp h).resolve_left (fun e => hba e.symm)
      have := ih ha'
      omega

theorem erase_nodup {α : Type} [DecidableEq α] {a : α} {l : List α}
    (hnd : l.Nodup) : (l.erase a).Nodup := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    have ⟨hbn, hbs⟩ := List.nodup_cons.mp hnd
    rw [List.erase_cons]
    by_cases hba : b = a
    · subst hba; simpa using hbs
    · have hbeq : (b == a) = false := beq_false_of_ne hba
      rw [hbeq]
      simp only [Bool.false_eq_true, ite_false]
      exact List.nodup_cons.mpr ⟨fun hm => hbn (List.mem_of_mem_erase hm), ih hbs⟩

theorem nodup_filter_ok {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp h
    rw [List.filter_cons]
    cases hp : p a
    · exact ih has
    · exact List.nodup_cons.mpr ⟨fun hm => han (List.mem_filter.mp hm).1, ih has⟩

theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih has⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
    have := hf b a hfb
    subst this
    exact han hb

theorem nodup_append_disjoint {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hd : ∀ x, x ∈ l1 → x ∉ l2) :
    (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => simpa using h2
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp h1
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih has (fun x hx => hd x (List.mem_cons_of_mem a hx))⟩
    rcases List.mem_append.mp hm with hm1 | hm2
    · exact han hm1
    · exact hd a (List.mem_cons_self ..) hm2

theorem fin_list_length_le {m : Nat} {l : List (Fin m)} (hnd : l.Nodup) :
    l.length ≤ m := by
  have hsub : ∀ x ∈ l, x ∈ List.finRange m := fun x _ => List.mem_finRange x
  have hlen : ∀ (xs ys : List (Fin m)), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
    intro xs
    induction xs with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a as ih =>
      intro ys hnd' hs
      have ⟨han, has⟩ := List.nodup_cons.mp hnd'
      have ha : a ∈ ys := hs a (List.mem_cons_self ..)
      have h1 := ih (ys.erase a) has (fun x hx =>
        (List.mem_erase_of_ne (fun e => han (by rw [← e]; exact hx))).mpr (hs x (List.mem_cons_of_mem a hx)))
      have h2 := erase_length_of_mem ha
      simp only [List.length_cons]
      omega
  have := hlen l (List.finRange m) hnd hsub
  simpa using this

theorem not_mem_erase_of_nodup {α : Type} [DecidableEq α] {a : α} {l : List α}
    (hnd : l.Nodup) : a ∉ l.erase a := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    have ⟨hbn, hbs⟩ := List.nodup_cons.mp hnd
    rw [List.erase_cons]
    by_cases hba : b = a
    · subst hba; simpa using hbn
    · have hbeq : (b == a) = false := beq_false_of_ne hba
      rw [hbeq]; simp only [Bool.false_eq_true, ite_false]
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact hba rfl
      · exact ih hbs hm'

theorem exists_max_by {α : Type} {l : List α} (hne : l ≠ []) (f : α → Nat) :
    ∃ m ∈ l, ∀ x ∈ l, f x ≤ f m := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil =>
      refine ⟨a, List.mem_cons_self .., fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | h
      · exact Nat.le_refl _
      · cases h
    | cons b bs =>
      obtain ⟨m, hm, hmax⟩ := ih (List.cons_ne_nil b bs)
      by_cases h : f m ≤ f a
      · refine ⟨a, List.mem_cons_self .., fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax x hx') h
      · refine ⟨m, List.mem_cons_of_mem a hm, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hmax x hx'

theorem exists_min_by {α : Type} {l : List α} (hne : l ≠ []) (f : α → Nat) :
    ∃ m ∈ l, ∀ x ∈ l, f m ≤ f x := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil =>
      refine ⟨a, List.mem_cons_self .., fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | h
      · exact Nat.le_refl _
      · cases h
    | cons b bs =>
      obtain ⟨m, hm, hmin⟩ := ih (List.cons_ne_nil b bs)
      by_cases h : f a ≤ f m
      · refine ⟨a, List.mem_cons_self .., fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Nat.le_refl _
        · exact Nat.le_trans h (hmin x hx')
      · refine ⟨m, List.mem_cons_of_mem a hm, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hmin x hx'

-- ============================================================================
-- Section 1: 2D Hypergrid, V_2, Lambda_2, and Saturation Definitions
-- ============================================================================

abbrev Pt (t1 t2 : Nat) : Type := Fin t1 × Fin t2

def lePt {t1 t2 : Nat} (a b : Pt t1 t2) : Prop :=
  a.1.val ≤ b.1.val ∧ a.2.val ≤ b.2.val

def ltPt {t1 t2 : Nat} (a b : Pt t1 t2) : Prop :=
  lePt a b ∧ a ≠ b

def incPt {t1 t2 : Nat} (a b : Pt t1 t2) : Prop :=
  ¬ lePt a b ∧ ¬ lePt b a

def swapPt {t1 t2 : Nat} (p : Pt t1 t2) : Pt t2 t1 := (p.2, p.1)

def revPt {t1 t2 : Nat} (p : Pt t1 t2) : Pt t1 t2 :=
  (⟨t1 - 1 - p.1.val, by have := p.1.isLt; omega⟩,
   ⟨t2 - 1 - p.2.val, by have := p.2.isLt; omega⟩)

theorem lePt_refl {t1 t2 : Nat} (a : Pt t1 t2) : lePt a a :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem lePt_trans {t1 t2 : Nat} {a b c : Pt t1 t2}
    (h1 : lePt a b) (h2 : lePt b c) : lePt a c :=
  ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩

theorem lePt_antisymm {t1 t2 : Nat} {a b : Pt t1 t2}
    (h1 : lePt a b) (h2 : lePt b a) : a = b :=
  Prod.ext (Fin.ext (Nat.le_antisymm h1.1 h2.1)) (Fin.ext (Nat.le_antisymm h1.2 h2.2))

theorem ltPt_trans {t1 t2 : Nat} {a b c : Pt t1 t2}
    (h1 : ltPt a b) (h2 : ltPt b c) : ltPt a c :=
  ⟨lePt_trans h1.1 h2.1, fun heq => h1.2 (lePt_antisymm h1.1 (heq ▸ h2.1))⟩

theorem incPt_symm {t1 t2 : Nat} {a b : Pt t1 t2} (h : incPt a b) : incPt b a :=
  ⟨h.2, h.1⟩

theorem incPt_of_lt1_gt2 {t1 t2 : Nat} {a b : Pt t1 t2}
    (h1 : a.1.val < b.1.val) (h2 : b.2.val < a.2.val) : incPt a b :=
  ⟨fun h => by have := h.2; omega, fun h => by have := h.1; omega⟩

theorem incPt_of_gt1_lt2 {t1 t2 : Nat} {a b : Pt t1 t2}
    (h1 : b.1.val < a.1.val) (h2 : a.2.val < b.2.val) : incPt a b :=
  incPt_symm (incPt_of_lt1_gt2 h1 h2)

theorem incPt_split {t1 t2 : Nat} {a b : Pt t1 t2} (h : incPt a b) :
    (a.1.val < b.1.val ∧ b.2.val < a.2.val) ∨
    (b.1.val < a.1.val ∧ a.2.val < b.2.val) := by
  have h1 : ¬ (a.1.val ≤ b.1.val ∧ a.2.val ≤ b.2.val) := h.1
  have h2 : ¬ (b.1.val ≤ a.1.val ∧ b.2.val ≤ a.2.val) := h.2
  by_cases hx : a.1.val < b.1.val
  · left; exact ⟨hx, by omega⟩
  · by_cases hy : a.2.val < b.2.val
    · right; exact ⟨by omega, hy⟩
    · omega

theorem swapPt_swapPt {t1 t2 : Nat} (p : Pt t1 t2) : swapPt (swapPt p) = p := rfl

theorem swapPt_inj {t1 t2 : Nat} {a b : Pt t1 t2} (h : swapPt a = swapPt b) : a = b :=
  Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

theorem lePt_swapPt_iff {t1 t2 : Nat} {a b : Pt t1 t2} :
    lePt (swapPt a) (swapPt b) ↔ lePt a b :=
  ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

theorem ltPt_swapPt_iff {t1 t2 : Nat} {a b : Pt t1 t2} :
    ltPt (swapPt a) (swapPt b) ↔ ltPt a b :=
  ⟨fun ⟨hl, hn⟩ => ⟨lePt_swapPt_iff.mp hl, fun e => hn (congrArg swapPt e)⟩,
   fun ⟨hl, hn⟩ => ⟨lePt_swapPt_iff.mpr hl, fun e => hn (swapPt_inj e)⟩⟩

theorem incPt_swapPt_iff {t1 t2 : Nat} {a b : Pt t1 t2} :
    incPt (swapPt a) (swapPt b) ↔ incPt a b :=
  ⟨fun ⟨h1, h2⟩ => ⟨fun h => h1 (lePt_swapPt_iff.mpr h), fun h => h2 (lePt_swapPt_iff.mpr h)⟩,
   fun ⟨h1, h2⟩ => ⟨fun h => h1 (lePt_swapPt_iff.mp h), fun h => h2 (lePt_swapPt_iff.mp h)⟩⟩

theorem revPt_revPt {t1 t2 : Nat} (p : Pt t1 t2) : revPt (revPt p) = p := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · dsimp [revPt]; have := p.1.isLt; omega
  · dsimp [revPt]; have := p.2.isLt; omega

theorem revPt_inj {t1 t2 : Nat} {a b : Pt t1 t2} (h : revPt a = revPt b) : a = b := by
  have := congrArg revPt h
  simpa [revPt_revPt] using this

theorem lePt_revPt_iff {t1 t2 : Nat} {a b : Pt t1 t2} :
    lePt (revPt a) (revPt b) ↔ lePt b a := by
  constructor
  · intro ⟨h1, h2⟩; dsimp [revPt, lePt] at h1 h2 ⊢
    have := a.1.isLt; have := b.1.isLt; have := a.2.isLt; have := b.2.isLt
    exact ⟨by omega, by omega⟩
  · intro ⟨h1, h2⟩; dsimp [revPt, lePt] at h1 h2 ⊢
    have := a.1.isLt; have := b.1.isLt; have := a.2.isLt; have := b.2.isLt
    exact ⟨by omega, by omega⟩

theorem ltPt_revPt_iff {t1 t2 : Nat} {a b : Pt t1 t2} :
    ltPt (revPt a) (revPt b) ↔ ltPt b a :=
  ⟨fun ⟨hl, hn⟩ => ⟨lePt_revPt_iff.mp hl, fun e => hn (congrArg revPt e.symm)⟩,
   fun ⟨hl, hn⟩ => ⟨lePt_revPt_iff.mpr hl, fun e => hn (revPt_inj e).symm⟩⟩

theorem incPt_revPt_iff {t1 t2 : Nat} {a b : Pt t1 t2} :
    incPt (revPt a) (revPt b) ↔ incPt a b :=
  ⟨fun ⟨h1, h2⟩ => ⟨fun h => h2 (lePt_revPt_iff.mpr h), fun h => h1 (lePt_revPt_iff.mpr h)⟩,
   fun ⟨h1, h2⟩ => ⟨fun h => h2 (lePt_revPt_iff.mp h), fun h => h1 (lePt_revPt_iff.mp h)⟩⟩

/-- Induced copy of V_2 (a < b, a < c, b || c) inside F. -/
def hasV2 {t1 t2 : Nat} (F : List (Pt t1 t2)) : Prop :=
  ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, ltPt a b ∧ ltPt a c ∧ incPt b c

/-- Induced copy of Lambda_2 (b < a, c < a, b || c) inside F. -/
def hasLambda2 {t1 t2 : Nat} (F : List (Pt t1 t2)) : Prop :=
  ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, ltPt b a ∧ ltPt c a ∧ incPt b c

/-- Duplicate-free induced-V_2-saturated family in [t1] x [t2]. -/
def isGrid2V2Sat {t1 t2 : Nat} (F : List (Pt t1 t2)) : Prop :=
  F.Nodup ∧ ¬ hasV2 F ∧ ∀ z : Pt t1 t2, z ∉ F → hasV2 (z :: F)

/-- Duplicate-free induced-Lambda_2-saturated family in [t1] x [t2]. -/
def isGrid2Lambda2Sat {t1 t2 : Nat} (F : List (Pt t1 t2)) : Prop :=
  F.Nodup ∧ ¬ hasLambda2 F ∧ ∀ z : Pt t1 t2, z ∉ F → hasLambda2 (z :: F)

theorem hasV2_swap_iff {t1 t2 : Nat} {F : List (Pt t1 t2)} :
    hasV2 (F.map swapPt) ↔ hasV2 F := by
  constructor
  · rintro ⟨a', ha', b', hb', c', hc', hab, hac, hbc⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    exact ⟨a, ha, b, hb, c, hc, ltPt_swapPt_iff.mp hab, ltPt_swapPt_iff.mp hac, incPt_swapPt_iff.mp hbc⟩
  · rintro ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
    exact ⟨swapPt a, List.mem_map.mpr ⟨a, ha, rfl⟩,
           swapPt b, List.mem_map.mpr ⟨b, hb, rfl⟩,
           swapPt c, List.mem_map.mpr ⟨c, hc, rfl⟩,
           ltPt_swapPt_iff.mpr hab, ltPt_swapPt_iff.mpr hac, incPt_swapPt_iff.mpr hbc⟩

theorem isGrid2V2Sat_swap {t1 t2 : Nat} {F : List (Pt t1 t2)}
    (h : isGrid2V2Sat F) : isGrid2V2Sat (F.map swapPt) := by
  refine ⟨nodup_map_inj (fun _ _ e => swapPt_inj e) h.1,
          fun hv => h.2.1 (hasV2_swap_iff.mp hv),
          fun z hz => ?_⟩
  have hz' : swapPt z ∉ F := fun hm => hz (List.mem_map.mpr ⟨swapPt z, hm, swapPt_swapPt z⟩)
  have hv := h.2.2 (swapPt z) hz'
  rw [show z :: F.map swapPt = (swapPt z :: F).map swapPt by simp [swapPt_swapPt]]
  exact hasV2_swap_iff.mpr hv

theorem hasV2_rev_iff_hasLambda2 {t1 t2 : Nat} {F : List (Pt t1 t2)} :
    hasV2 (F.map revPt) ↔ hasLambda2 F := by
  constructor
  · rintro ⟨a', ha', b', hb', c', hc', hab, hac, hbc⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    exact ⟨a, ha, b, hb, c, hc, ltPt_revPt_iff.mp hab, ltPt_revPt_iff.mp hac, incPt_revPt_iff.mp hbc⟩
  · rintro ⟨a, ha, b, hb, c, hc, hba, hca, hbc⟩
    exact ⟨revPt a, List.mem_map.mpr ⟨a, ha, rfl⟩,
           revPt b, List.mem_map.mpr ⟨b, hb, rfl⟩,
           revPt c, List.mem_map.mpr ⟨c, hc, rfl⟩,
           ltPt_revPt_iff.mpr hba, ltPt_revPt_iff.mpr hca, incPt_revPt_iff.mpr hbc⟩

theorem isGrid2Lambda2Sat_iff_rev_V2Sat {t1 t2 : Nat} {F : List (Pt t1 t2)} :
    isGrid2Lambda2Sat F ↔ isGrid2V2Sat (F.map revPt) := by
  constructor
  · intro h
    refine ⟨nodup_map_inj (fun _ _ e => revPt_inj e) h.1,
            fun hv => h.2.1 (hasV2_rev_iff_hasLambda2.mp hv),
            fun z hz => ?_⟩
    have hz' : revPt z ∉ F := fun hm => hz (List.mem_map.mpr ⟨revPt z, hm, revPt_revPt z⟩)
    rw [show z :: F.map revPt = (revPt z :: F).map revPt by simp [revPt_revPt]]
    exact hasV2_rev_iff_hasLambda2.mpr (h.2.2 (revPt z) hz')
  · intro h
    refine ⟨?_, fun hl => h.2.1 (hasV2_rev_iff_hasLambda2.mpr hl), fun z hz => ?_⟩
    · have hnd := nodup_map_inj (f := revPt) (fun _ _ e => revPt_inj e) h.1
      simpa [List.map_map, Function.comp_def, revPt_revPt] using hnd
    · have hz' : revPt z ∉ F.map revPt := fun hm => by
        obtain ⟨q, hq, heq⟩ := List.mem_map.mp hm
        exact hz ((revPt_inj heq) ▸ hq)
      have hv := h.2.2 (revPt z) hz'
      rw [show revPt z :: F.map revPt = (z :: F).map revPt by simp] at hv
      exact hasV2_rev_iff_hasLambda2.mp hv

-- ============================================================================
-- Section 2: Explicit Witness canonChain2 (Attains t1 + t2 - 1)
-- ============================================================================

/-- Canonical L-shaped maximal chain in [t1] x [t2]:
    bottom row {(x, 0) : x < t1} union right column {(t1 - 1, y) : 0 < y < t2}. -/
def canonChain2 (t1 t2 : Nat) : List (Pt t1 t2) :=
  if h1 : 1 ≤ t1 then
    if h2 : 1 ≤ t2 then
      (List.finRange t1).map (fun x => (x, ⟨0, h2⟩)) ++
      ((List.finRange (t2 - 1)).map (fun y =>
        (⟨t1 - 1, by omega⟩, ⟨y.val + 1, by have := y.isLt; omega⟩)))
    else []
  else []

theorem canonChain2_length {t1 t2 : Nat} (h1 : 1 ≤ t1) (h2 : 1 ≤ t2) :
    (canonChain2 t1 t2).length = t1 + t2 - 1 := by
  simp only [canonChain2, dite_eq_left h1, dite_eq_left h2, List.length_append, List.length_map,
    List.length_finRange]
  omega

theorem canonChain2_nodup (t1 t2 : Nat) : (canonChain2 t1 t2).Nodup := by
  by_cases h1 : 1 ≤ t1
  · by_cases h2 : 1 ≤ t2
    · simp only [canonChain2, dite_eq_left h1, dite_eq_left h2]
      refine nodup_append_disjoint ?_ ?_ ?_
      · exact nodup_map_inj (fun _ _ e => congrArg Prod.fst e) (List.nodup_finRange t1)
      · refine nodup_map_inj (fun a b e => ?_) (List.nodup_finRange (t2 - 1))
        have := congrArg (fun p => p.2.val) e
        dsimp at this
        exact Fin.ext (by omega)
      · intro p hp1 hp2
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp1
        obtain ⟨y, _, heq⟩ := List.mem_map.mp hp2
        have := congrArg (fun q => q.2.val) heq
        simp at this
    · simp [canonChain2, h1, h2]
  · simp [canonChain2, h1]

theorem mem_canonChain2_iff {t1 t2 : Nat} (h1 : 1 ≤ t1) (h2 : 1 ≤ t2) (p : Pt t1 t2) :
    p ∈ canonChain2 t1 t2 ↔ p.2.val = 0 ∨ p.1.val = t1 - 1 := by
  simp only [canonChain2, dite_eq_left h1, dite_eq_left h2, List.mem_append, List.mem_map,
    List.mem_finRange, true_and]
  constructor
  · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (hy | hx)
    · left; exact ⟨p.1, Prod.ext rfl (Fin.ext hy.symm)⟩
    · by_cases hy0 : p.2.val = 0
      · left; exact ⟨p.1, Prod.ext rfl (Fin.ext hy0.symm)⟩
      · right
        refine ⟨⟨p.2.val - 1, by have := p.2.isLt; omega⟩, ?_⟩
        exact Prod.ext (Fin.ext hx.symm) (Fin.ext (by dsimp; omega))

theorem canonChain2_isGrid2V2Sat {t1 t2 : Nat} (h1 : 1 ≤ t1) (h2 : 1 ≤ t2) :
    isGrid2V2Sat (canonChain2 t1 t2) := by
  refine ⟨canonChain2_nodup t1 t2, ?_, ?_⟩
  · rintro ⟨a, _, b, hb, c, hc, _, _, hbc⟩
    have hbp := (mem_canonChain2_iff h1 h2 b).mp hb
    have hcp := (mem_canonChain2_iff h1 h2 c).mp hc
    have hblt := b.1.isLt; have hclt := c.1.isLt
    rcases hbp with hb0 | hbm <;> rcases hcp with hc0 | hcm
    · by_cases hle : b.1.val ≤ c.1.val
      · exact hbc.1 ⟨hle, by omega⟩
      · exact hbc.2 ⟨by omega, by omega⟩
    · exact hbc.1 ⟨by omega, by omega⟩
    · exact hbc.2 ⟨by omega, by omega⟩
    · by_cases hle : b.2.val ≤ c.2.val
      · exact hbc.1 ⟨by omega, hle⟩
      · exact hbc.2 ⟨by omega, by omega⟩
  · intro z hz
    have hnot : ¬ (z.2.val = 0 ∨ z.1.val = t1 - 1) :=
      fun h => hz ((mem_canonChain2_iff h1 h2 z).mpr h)
    have hzy : 0 < z.2.val := by omega
    have hzx : z.1.val < t1 - 1 := by have := z.1.isLt; omega
    let bot : Pt t1 t2 := (⟨0, h1⟩, ⟨0, h2⟩)
    let corner : Pt t1 t2 := (⟨t1 - 1, by omega⟩, ⟨0, h2⟩)
    have hbot : bot ∈ canonChain2 t1 t2 := (mem_canonChain2_iff h1 h2 bot).mpr (Or.inl rfl)
    have hcor : corner ∈ canonChain2 t1 t2 := (mem_canonChain2_iff h1 h2 corner).mpr (Or.inl rfl)
    refine ⟨bot, List.mem_cons_of_mem z hbot,
            z, List.mem_cons_self ..,
            corner, List.mem_cons_of_mem z hcor,
            ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, fun e => by have := congrArg (fun p => p.2.val) e; dsimp [bot] at this; omega⟩,
            ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, fun e => by have := congrArg (fun p => p.1.val) e; dsimp [bot, corner] at this; omega⟩,
            incPt_of_lt1_gt2 hzx hzy⟩

-- ============================================================================
-- Section 3: Exact Upper Bound |F| <= t1 + t2 - 1 (Bipartite Acyclicity)
-- ============================================================================

theorem hasV2_mono {t1 t2 : Nat} {F G : List (Pt t1 t2)}
    (hsub : ∀ p ∈ F, p ∈ G) (hv : hasV2 F) : hasV2 G := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hv
  exact ⟨a, hsub a ha, b, hsub b hb, c, hsub c hc, hab, hac, hbc⟩

/-- Every V_2-free list F whose coordinates lie in nodup support lists C, R
    satisfies |F| <= |C| + |R| - 1 (a 10-line acyclicity induction via the
    minimum-(x + y) leaf edge). -/
theorem v2_free_support_le {t1 t2 : Nat} :
    ∀ (n : Nat) (F : List (Pt t1 t2)) (C : List (Fin t1)) (R : List (Fin t2)),
      F.length = n + 1 → F.Nodup → ¬ hasV2 F →
      C.Nodup → R.Nodup →
      (∀ p ∈ F, p.1 ∈ C ∧ p.2 ∈ R) →
      F.length + 1 ≤ C.length + R.length := by
  intro n
  induction n with
  | zero =>
    intro F C R hlen _ _ _ _ hsup
    cases F with
    | nil => simp at hlen
    | cons p ps =>
      have hp := hsup p (List.mem_cons_self ..)
      have hClen := erase_length_of_mem hp.1
      have hRlen := erase_length_of_mem hp.2
      simp only [List.length_cons] at hlen ⊢
      omega
  | succ m ih =>
    intro F C R hlen hnd hfree hCnd hRnd hsup
    have hne : F ≠ [] := fun e => by simp [e] at hlen
    obtain ⟨p, hpF, hmin⟩ := exists_min_by hne (fun q : Pt t1 t2 => q.1.val + q.2.val)
    have ⟨hpC, hpR⟩ := hsup p hpF
    have hleaf : (∀ q ∈ F, q ≠ p → q.1 ≠ p.1) ∨ (∀ q ∈ F, q ≠ p → q.2 ≠ p.2) := by
      apply Classical.byContradiction
      intro hboth
      have h1 : ∃ q ∈ F, q ≠ p ∧ q.1 = p.1 := Classical.byContradiction (fun hn =>
        hboth (Or.inl (fun q hq hne' hx => hn ⟨q, hq, hne', hx⟩)))
      have h2 : ∃ r ∈ F, r ≠ p ∧ r.2 = p.2 := Classical.byContradiction (fun hn =>
        hboth (Or.inr (fun r hr hne' hy => hn ⟨r, hr, hne', hy⟩)))
      obtain ⟨q, hqF, hqne, hqx⟩ := h1
      obtain ⟨r, hrF, hrne, hry⟩ := h2
      have hqm : p.1.val + p.2.val ≤ q.1.val + q.2.val := hmin q hqF
      have hrm : p.1.val + p.2.val ≤ r.1.val + r.2.val := hmin r hrF
      have hqx_v : q.1.val = p.1.val := congrArg Fin.val hqx
      have hry_v : r.2.val = p.2.val := congrArg Fin.val hry
      have hqy : p.2.val < q.2.val := by
        by_cases hle : q.2.val ≤ p.2.val
        · exact absurd (Prod.ext hqx (Fin.ext (by omega))) hqne
        · omega
      have hrx : p.1.val < r.1.val := by
        by_cases hle : r.1.val ≤ p.1.val
        · exact absurd (Prod.ext (Fin.ext (by omega)) hry) hrne
        · omega
      exact hfree ⟨p, hpF, q, hqF, r, hrF,
        ⟨⟨by omega, by omega⟩, hqne.symm⟩,
        ⟨⟨by omega, by omega⟩, hrne.symm⟩,
        incPt_of_lt1_gt2 (by omega) (by omega)⟩
    have hF'_len : (F.erase p).length = m + 1 := by
      have := erase_length_of_mem hpF
      omega
    have hF'_nd : (F.erase p).Nodup := erase_nodup hnd
    have hF'_free : ¬ hasV2 (F.erase p) := fun hv => hfree (hasV2_mono (fun _ h => List.mem_of_mem_erase h) hv)
    rcases hleaf with hcol | hrow
    · have hC'_len := erase_length_of_mem hpC
      have hsup' : ∀ q ∈ F.erase p, q.1 ∈ C.erase p.1 ∧ q.2 ∈ R := fun q hq => by
        have hqF : q ∈ F := List.mem_of_mem_erase hq
        have hqne : q ≠ p := fun heq => not_mem_erase_of_nodup hnd (heq ▸ hq)
        exact ⟨(List.mem_erase_of_ne (hcol q hqF hqne)).mpr (hsup q hqF).1, (hsup q hqF).2⟩
      have := ih (F.erase p) (C.erase p.1) R hF'_len hF'_nd hF'_free (erase_nodup hCnd) hRnd hsup'
      omega
    · have hR'_len := erase_length_of_mem hpR
      have hsup' : ∀ q ∈ F.erase p, q.1 ∈ C ∧ q.2 ∈ R.erase p.2 := fun q hq => by
        have hqF : q ∈ F := List.mem_of_mem_erase hq
        have hqne : q ≠ p := fun heq => not_mem_erase_of_nodup hnd (heq ▸ hq)
        exact ⟨(hsup q hqF).1, (List.mem_erase_of_ne (hrow q hqF hqne)).mpr (hsup q hqF).2⟩
      have := ih (F.erase p) C (R.erase p.2) hF'_len hF'_nd hF'_free hCnd (erase_nodup hRnd) hsup'
      omega

/-- Upper bound for ALL V_2-free duplicate-free families in [t1] x [t2]. -/
theorem v2_free_length_le {t1 t2 : Nat} (_h1 : 1 ≤ t1) (_h2 : 1 ≤ t2)
    (F : List (Pt t1 t2)) (hnd : F.Nodup) (hfree : ¬ hasV2 F) :
    F.length ≤ t1 + t2 - 1 := by
  cases F with
  | nil => simp
  | cons p ps =>
    have h := v2_free_support_le ps.length (p :: ps)
      (List.finRange t1) (List.finRange t2) rfl hnd hfree
      (List.nodup_finRange t1) (List.nodup_finRange t2)
      (fun q _ => ⟨List.mem_finRange q.1, List.mem_finRange q.2⟩)
    simp only [List.length_finRange] at h
    omega

-- ============================================================================
-- Section 4: Exact Lower Bound t1 + t2 - 1 <= |F| (Projection + Connectivity)
-- ============================================================================

/-- The maximum element (t1 - 1, t2 - 1) lies in every V_2-saturated family. -/
theorem top_mem_of_V2Sat {t1 t2 : Nat} (h1 : 1 ≤ t1) (h2 : 1 ≤ t2)
    {F : List (Pt t1 t2)} (hsat : isGrid2V2Sat F) :
    (⟨t1 - 1, by omega⟩, ⟨t2 - 1, by omega⟩) ∈ F := by
  let top : Pt t1 t2 := (⟨t1 - 1, by omega⟩, ⟨t2 - 1, by omega⟩)
  apply Classical.byContradiction
  intro hnot
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hsat.2.2 top hnot
  have hle_top : ∀ p : Pt t1 t2, lePt p top := fun p =>
    ⟨by have := p.1.isLt; dsimp [top]; omega, by have := p.2.isLt; dsimp [top]; omega⟩
  rcases List.mem_cons.mp ha with rfl | haF
  · exact hab.2 (lePt_antisymm hab.1 (hle_top b))
  · rcases List.mem_cons.mp hb with rfl | hbF
    · exact hbc.2 (hle_top c)
    · rcases List.mem_cons.mp hc with rfl | hcF
      · exact hbc.1 (hle_top b)
      · exact hsat.2.1 ⟨a, haF, b, hbF, c, hcF, hab, hac, hbc⟩

/-- If column c is empty in a V_2-free family F, there exists y in [t2] such
    that F union {(c, y)} is still V_2-free. -/
theorem empty_col_has_free_pt {t1 t2 : Nat} (h2 : 1 ≤ t2)
    {F : List (Pt t1 t2)} (hfree : ¬ hasV2 F)
    (c : Fin t1) (hempty : ∀ p ∈ F, p.1 ≠ c) :
    ∃ y : Fin t2, ¬ hasV2 ((c, y) :: F) := by
  let safeR (y : Fin t2) : Prop :=
    ∀ a ∈ F, ∀ w ∈ F, a.1.val < c.val → c.val < w.1.val →
      ltPt a (c, y) → ltPt a w → y.val ≤ w.2.val
  let safeRB (y : Fin t2) : Bool :=
    F.all (fun a => F.all (fun w =>
      decide (¬ (a.1.val < c.val ∧ c.val < w.1.val ∧
        ((a.1.val ≤ c.val ∧ a.2.val ≤ y.val) ∧ a ≠ (c, y)) ∧
        ((a.1.val ≤ w.1.val ∧ a.2.val ≤ w.2.val) ∧ a ≠ w)) ∨ y.val ≤ w.2.val)))
  have safeRB_iff : ∀ y : Fin t2, safeRB y = true ↔ safeR y := by
    intro y
    simp only [safeRB, List.all_eq_true, decide_eq_true_eq, safeR, ltPt, lePt]
    constructor
    · intro h a ha w hw h1 h2 h3 h4
      rcases h a ha w hw with hn | hy
      · exact absurd ⟨h1, h2, h3, h4⟩ hn
      · exact hy
    · intro h a ha w hw
      by_cases hc : a.1.val < c.val ∧ c.val < w.1.val ∧
          ((a.1.val ≤ c.val ∧ a.2.val ≤ y.val) ∧ a ≠ (c, y)) ∧
          ((a.1.val ≤ w.1.val ∧ a.2.val ≤ w.2.val) ∧ a ≠ w)
      · exact Or.inr (h a ha w hw hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)
      · exact Or.inl hc
  let cand := (List.finRange t2).filter safeRB
  have h0_safe : safeR ⟨0, h2⟩ := fun _ _ _ _ _ _ _ _ => Nat.zero_le _
  have h0_mem : (⟨0, h2⟩ : Fin t2) ∈ cand :=
    List.mem_filter.mpr ⟨List.mem_finRange _, (safeRB_iff ⟨0, h2⟩).mpr h0_safe⟩
  have hne : cand ≠ [] := fun e => by simp [e] at h0_mem
  obtain ⟨ys, hys_mem, hys_max⟩ := exists_max_by hne (fun y : Fin t2 => y.val)
  have hys_safe : safeR ys := (safeRB_iff ys).mp (List.mem_filter.mp hys_mem).2
  have hsucc_unsafe : ∀ hlt : ys.val + 1 < t2,
      ∃ a ∈ F, ∃ w ∈ F, a.1.val < c.val ∧ c.val < w.1.val ∧
        ltPt a (c, ⟨ys.val + 1, hlt⟩) ∧ ltPt a w ∧ w.2.val ≤ ys.val := by
    intro hlt
    have hnot : ¬ safeR ⟨ys.val + 1, hlt⟩ := fun hs => by
      have hm : (⟨ys.val + 1, hlt⟩ : Fin t2) ∈ cand :=
        List.mem_filter.mpr ⟨List.mem_finRange _, (safeRB_iff ⟨ys.val + 1, hlt⟩).mpr hs⟩
      have := hys_max _ hm
      dsimp at this
      omega
    have hex : ∃ a ∈ F, ∃ w ∈ F, a.1.val < c.val ∧ c.val < w.1.val ∧
        ltPt a (c, ⟨ys.val + 1, hlt⟩) ∧ ltPt a w ∧ ¬ (ys.val + 1 ≤ w.2.val) :=
      Classical.byContradiction (fun hn => hnot (fun a ha w hw h1 h2 h3 h4 =>
        Classical.byContradiction (fun h5 => hn ⟨a, ha, w, hw, h1, h2, h3, h4, h5⟩)))
    obtain ⟨a, ha, w, hw, h1, h2, h3, h4, h5⟩ := hex
    exact ⟨a, ha, w, hw, h1, h2, h3, h4, by omega⟩
  let Z : Pt t1 t2 := (c, ys)
  have hleaf_contra : ∀ a ∈ F, ∀ w ∈ F, ltPt a Z → ltPt a w → incPt Z w → False := by
    intro a ha w hw haZ haw hZw
    have hax : a.1.val < c.val := by
      have hle : a.1.val ≤ c.val := haZ.1.1
      have hne' : a.1 ≠ c := hempty a ha
      have : a.1.val ≠ c.val := fun e => hne' (Fin.ext e)
      omega
    rcases incPt_split hZw with ⟨hcx, hwy⟩ | ⟨hwx, hyw⟩
    · -- c < w.1 and w.2 < ys: contradicts hys_safe!
      have := hys_safe a ha w hw hax hcx haZ haw
      dsimp [Z] at hwy
      omega
    · -- w.1 < c and ys < w.2: ys + 1 < t2, invoke maximality!
      have hlt : ys.val + 1 < t2 := by have := w.2.isLt; dsimp [Z] at hyw; omega
      obtain ⟨a', ha', w', hw', ha'x, hc'x, _, ha'w', hw'y⟩ := hsucc_unsafe hlt
      by_cases hw'lt : w'.2.val < ys.val
      · have ha'Z : ltPt a' Z :=
          ⟨⟨by dsimp [Z]; omega, by have hy' := ha'w'.1.2; dsimp [Z]; omega⟩,
           fun e => by have := congrArg (fun p => p.1.val) e; dsimp [Z] at this; omega⟩
        have := hys_safe a' ha' w' hw' ha'x hc'x ha'Z ha'w'
        omega
      · have hw'eq : w'.2.val = ys.val := by omega
        have haw' : ltPt a w' :=
          ⟨⟨by omega, by have := haZ.1.2; dsimp [Z] at this; omega⟩,
           fun e => by have := congrArg (fun p => p.1.val) e; omega⟩
        have hww' : incPt w w' :=
          incPt_of_lt1_gt2 (by dsimp [Z] at hwx; omega) (by dsimp [Z] at hyw; omega)
        exact hfree ⟨a, ha, w, hw, w', hw', haw, haw', hww'⟩
  refine ⟨ys, ?_⟩
  rintro ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩
  rcases List.mem_cons.mp ha with rfl | haF
  · rcases List.mem_cons.mp hb with rfl | hbF
    · exact hab.2 rfl
    · rcases List.mem_cons.mp hd with rfl | hdF
      · exact had.2 rfl
      · -- Z is the bottom element: b, d in F with Z < b, Z < d, b || d
        have hbx : c.val < b.1.val := by
          have hb1' : c.val ≤ b.1.val := hab.1.1
          have hne' := hempty b hbF
          have : b.1.val ≠ c.val := fun e => hne' (Fin.ext e)
          omega
        have hdx : c.val < d.1.val := by
          have hd1' : c.val ≤ d.1.val := had.1.1
          have hne' := hempty d hdF
          have : d.1.val ≠ c.val := fun e => hne' (Fin.ext e)
          omega
        have hby : ys.val ≤ b.2.val := hab.1.2
        have hdy : ys.val ≤ d.2.val := had.1.2
        rcases incPt_split hbd with ⟨hb1, hd2⟩ | ⟨hd1, hb2⟩
        · have hlt : ys.val + 1 < t2 := by have := b.2.isLt; omega
          obtain ⟨a', ha', w', hw', ha'x, _, _, ha'w', hw'y⟩ := hsucc_unsafe hlt
          have hwa' := ha'w'.1.2
          have ha'b : ltPt a' b :=
            ⟨⟨by omega, by omega⟩,
             fun e => by have := congrArg (fun p => p.1.val) e; omega⟩
          have ha'd : ltPt a' d :=
            ⟨⟨by omega, by omega⟩,
             fun e => by have := congrArg (fun p => p.1.val) e; omega⟩
          exact hfree ⟨a', ha', b, hbF, d, hdF, ha'b, ha'd, hbd⟩
        · have hlt : ys.val + 1 < t2 := by have := d.2.isLt; omega
          obtain ⟨a', ha', w', hw', ha'x, _, _, ha'w', hw'y⟩ := hsucc_unsafe hlt
          have hwa' := ha'w'.1.2
          have ha'b : ltPt a' b :=
            ⟨⟨by omega, by omega⟩,
             fun e => by have := congrArg (fun p => p.1.val) e; omega⟩
          have ha'd : ltPt a' d :=
            ⟨⟨by omega, by omega⟩,
             fun e => by have := congrArg (fun p => p.1.val) e; omega⟩
          exact hfree ⟨a', ha', b, hbF, d, hdF, ha'b, ha'd, hbd⟩
  · rcases List.mem_cons.mp hb with rfl | hbF
    · rcases List.mem_cons.mp hd with rfl | hdF
      · exact hbd.1 (lePt_refl _)
      · exact hleaf_contra a haF d hdF hab had hbd
    · rcases List.mem_cons.mp hd with rfl | hdF
      · exact hleaf_contra a haF b hbF had hab (incPt_symm hbd)
      · exact hfree ⟨a, haF, b, hbF, d, hdF, hab, had, hbd⟩

/-- Every V_2-saturated family in [t1] x [t2] hits every column. -/
theorem grid2_hit_every_col {t1 t2 : Nat} (h2 : 1 ≤ t2)
    {F : List (Pt t1 t2)} (hsat : isGrid2V2Sat F) (c : Fin t1) :
    ∃ p ∈ F, p.1 = c := by
  apply Classical.byContradiction
  intro hnot
  have hempty : ∀ p ∈ F, p.1 ≠ c := fun p hp heq => hnot ⟨p, hp, heq⟩
  obtain ⟨y, hy⟩ := empty_col_has_free_pt h2 hsat.2.1 c hempty
  have hmem : (c, y) ∉ F := fun hm => hempty (c, y) hm rfl
  exact hy (hsat.2.2 (c, y) hmem)

/-- Every V_2-saturated family in [t1] x [t2] hits every row (by swap symmetry). -/
theorem grid2_hit_every_row {t1 t2 : Nat} (h1 : 1 ≤ t1)
    {F : List (Pt t1 t2)} (hsat : isGrid2V2Sat F) (r : Fin t2) :
    ∃ p ∈ F, p.2 = r := by
  obtain ⟨q, hq, hqx⟩ := grid2_hit_every_col h1 (isGrid2V2Sat_swap hsat) r
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact ⟨p, hp, hqx⟩

/-- Bipartite connectivity of every V_2-saturated family in [t1] x [t2]:
    there is no nontrivial bipartition [t1] = A1 + B1, [t2] = A2 + B2 with
    F subset (A1 x A2) union (B1 x B2). -/
theorem grid2_bipartite_connected {t1 t2 : Nat} (h1 : 1 ≤ t1) (h2 : 1 ≤ t2)
    {F : List (Pt t1 t2)} (hsat : isGrid2V2Sat F)
    (col : Fin t1 → Bool) (row : Fin t2 → Bool)
    (hx1 : ∃ x : Fin t1, col x = true)
    (hx2 : ∃ x : Fin t1, col x = false)
    (hsplit : ∀ p ∈ F, col p.1 = row p.2) : False := by
  let top : Pt t1 t2 := (⟨t1 - 1, by omega⟩, ⟨t2 - 1, by omega⟩)
  have htop : top ∈ F := top_mem_of_V2Sat h1 h2 hsat
  obtain ⟨x1, hx1t⟩ := hx1
  obtain ⟨x2, hx2f⟩ := hx2
  let xopp : Fin t1 := if col top.1 = true then x2 else x1
  have hxopp_ne : col xopp ≠ col top.1 := by
    dsimp [xopp]
    cases hc : col top.1
    · simp [hx1t]
    · simp [hx2f]
  obtain ⟨q0, hq0F, hq0x⟩ := grid2_hit_every_col h2 hsat xopp
  have hq0_ne : col q0.1 ≠ col top.1 := by rw [hq0x]; exact hxopp_ne
  have hq0_lt : ltPt q0 top :=
    ⟨⟨by have := q0.1.isLt; dsimp [top]; omega, by have := q0.2.isLt; dsimp [top]; omega⟩,
     fun e => hq0_ne (by rw [e])⟩
  let crossB (p q : Pt t1 t2) : Bool :=
    decide (p.1.val ≤ q.1.val ∧ p.2.val ≤ q.2.val ∧ p ≠ q ∧ col p.1 ≠ col q.1)
  let pairs := F.flatMap (fun p => F.filterMap (fun q =>
    if crossB p q then some (p, q) else none))
  have mem_pairs_iff : ∀ pq : Pt t1 t2 × Pt t1 t2,
      pq ∈ pairs ↔ pq.1 ∈ F ∧ pq.2 ∈ F ∧ ltPt pq.1 pq.2 ∧ col pq.1.1 ≠ col pq.2.1 := by
    intro ⟨p, q⟩
    simp only [pairs, List.mem_flatMap, List.mem_filterMap]
    constructor
    · rintro ⟨a, ha, b, hb, hcond⟩
      split at hcond
      · rename_i hd
        simp at hcond
        obtain ⟨rfl, rfl⟩ := hcond
        have hd' := of_decide_eq_true hd
        exact ⟨ha, hb, ⟨⟨hd'.1, hd'.2.1⟩, hd'.2.2.1⟩, hd'.2.2.2⟩
      · cases hcond
    · intro ⟨hp, hq, hlt, hne⟩
      refine ⟨p, hp, q, hq, ?_⟩
      have hd : crossB p q = true := decide_eq_true ⟨hlt.1.1, hlt.1.2, hlt.2, hne⟩
      simp [hd]
  have hmem0 : (q0, top) ∈ pairs := (mem_pairs_iff (q0, top)).mpr ⟨hq0F, htop, hq0_lt, hq0_ne⟩
  have hne : pairs ≠ [] := fun e => by simp [e] at hmem0
  -- Minimize q.1 + q.2, then maximize p.2!
  let score (pq : Pt t1 t2 × Pt t1 t2) : Nat :=
    (pq.2.1.val + pq.2.2.val) * t2 + (t2 - 1 - pq.1.2.val)
  obtain ⟨⟨p, q⟩, hpq_mem, hmin⟩ := exists_min_by hne score
  have ⟨hpF, hqF, hlt, hcol_ne⟩ := (mem_pairs_iff (p, q)).mp hpq_mem
  have hrow_ne : row p.2 ≠ row q.2 := by
    rw [← hsplit p hpF, ← hsplit q hqF]; exact hcol_ne
  have hpx_lt : p.1.val < q.1.val := by
    have hle : p.1.val ≤ q.1.val := hlt.1.1
    have : p.1.val ≠ q.1.val := fun e => hcol_ne (by rw [Fin.ext e])
    omega
  have hpy_lt : p.2.val < q.2.val := by
    have hle : p.2.val ≤ q.2.val := hlt.1.2
    have : p.2.val ≠ q.2.val := fun e => hrow_ne (by rw [Fin.ext e])
    omega
  let Z : Pt t1 t2 := (q.1, p.2)
  have hZ_not_F : Z ∉ F := fun hm => by
    have := hsplit Z hm
    dsimp [Z] at this
    rw [← hsplit p hpF] at this
    exact hcol_ne this.symm
  have hpZ : ltPt p Z :=
    ⟨⟨Nat.le_of_lt hpx_lt, Nat.le_refl _⟩, fun e => by have := congrArg (fun r => r.1.val) e; dsimp [Z] at this; omega⟩
  have hZq : ltPt Z q :=
    ⟨⟨Nat.le_refl _, Nat.le_of_lt hpy_lt⟩, fun e => by have := congrArg (fun r => r.2.val) e; dsimp [Z] at this; omega⟩
  have hleaf_contra : ∀ a ∈ F, ∀ w ∈ F, ltPt a Z → ltPt a w → incPt Z w → False := by
    intro a haF w hwF haZ haw hZw
    have haq : ltPt a q := ltPt_trans haZ hZq
    rcases incPt_split hZw with ⟨hqx, hwy⟩ | ⟨hwx, hpy⟩
    · -- w.1 > q.1 and w.2 < p.2: (a, w, q) is a V_2 in F!
      have hwq : incPt w q := incPt_of_gt1_lt2 (by dsimp [Z] at hqx; omega) (by dsimp [Z] at hwy; omega)
      exact hsat.2.1 ⟨a, haF, w, hwF, q, hqF, haw, haq, hwq⟩
    · -- w.1 < q.1 and w.2 > p.2
      by_cases hwy_gt : q.2.val < w.2.val
      · have hwq : incPt w q := incPt_of_lt1_gt2 (by dsimp [Z] at hwx; omega) hwy_gt
        exact hsat.2.1 ⟨a, haF, w, hwF, q, hqF, haw, haq, hwq⟩
      · have hwy_le : w.2.val ≤ q.2.val := by omega
        by_cases hcw : col w.1 = col p.1
        · have hwq_lt : ltPt w q :=
            ⟨⟨by dsimp [Z] at hwx; omega, hwy_le⟩,
             fun e => by have := congrArg (fun r => r.1.val) e; dsimp [Z] at hwx; omega⟩
          have hwq_mem : (w, q) ∈ pairs :=
            (mem_pairs_iff (w, q)).mpr ⟨hwF, hqF, hwq_lt, by rw [hcw]; exact hcol_ne⟩
          have hle_s := hmin (w, q) hwq_mem
          dsimp [score] at hle_s
          have := w.2.isLt; have := p.2.isLt; dsimp [Z] at hpy
          omega
        · have hcw_eq : col w.1 = col q.1 := by
            cases hc1 : col w.1 <;> cases hc2 : col p.1 <;> cases hc3 : col q.1 <;> simp_all
          by_cases hpw : p.1.val ≤ w.1.val
          · have hpw_lt : ltPt p w :=
              ⟨⟨hpw, Nat.le_of_lt (by dsimp [Z] at hpy; exact hpy)⟩,
               fun e => by have := congrArg (fun r => r.2.val) e; dsimp [Z] at hpy; omega⟩
            have hpw_mem : (p, w) ∈ pairs :=
              (mem_pairs_iff (p, w)).mpr ⟨hpF, hwF, hpw_lt, by rw [hcw_eq]; exact hcol_ne⟩
            have hle_s := hmin (p, w) hpw_mem
            dsimp [score] at hle_s
            have hsum_lt : w.1.val + w.2.val + 1 ≤ q.1.val + q.2.val := by
              dsimp [Z] at hwx; omega
            have hmul : (w.1.val + w.2.val) * t2 + t2 ≤ (q.1.val + q.2.val) * t2 := by
              have := Nat.mul_le_mul_right t2 hsum_lt
              rwa [Nat.add_mul, Nat.one_mul] at this
            have := p.2.isLt
            omega
          · have hwp_lt : w.1.val < p.1.val := by omega
            have hap : ltPt a p :=
              ⟨⟨Nat.le_trans haw.1.1 (Nat.le_of_lt hwp_lt), by have := haZ.1.2; dsimp [Z] at this; exact this⟩,
               fun e => by have := congrArg (fun r => r.1.val) e; have := haw.1.1; omega⟩
            have hpw_inc : incPt p w := incPt_of_gt1_lt2 hwp_lt (by dsimp [Z] at hpy; exact hpy)
            exact hsat.2.1 ⟨a, haF, p, hpF, w, hwF, hap, haw, hpw_inc⟩
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := hsat.2.2 Z hZ_not_F
  rcases List.mem_cons.mp ha with rfl | haF
  · rcases List.mem_cons.mp hb with rfl | hbF
    · exact hab.2 rfl
    · rcases List.mem_cons.mp hd with rfl | hdF
      · exact had.2 rfl
      · exact hsat.2.1 ⟨p, hpF, b, hbF, d, hdF, ltPt_trans hpZ hab, ltPt_trans hpZ had, hbd⟩
  · rcases List.mem_cons.mp hb with rfl | hbF
    · rcases List.mem_cons.mp hd with rfl | hdF
      · exact hbd.1 (lePt_refl _)
      · exact hleaf_contra a haF d hdF hab had hbd
    · rcases List.mem_cons.mp hd with rfl | hdF
      · exact hleaf_contra a haF b hbF had hab (incPt_symm hbd)
      · exact hsat.2.1 ⟨a, haF, b, hbF, d, hdF, hab, had, hbd⟩

/-- Elementary spanning-tree lower bound: if every nontrivial bipartition
    [t1] = A1 + B1, [t2] = A2 + B2 has a crossing edge in F, then
    t1 + t2 - 1 <= F.length. -/
theorem grow_spanning_edges {t1 t2 : Nat} (h1 : 1 ≤ t1)
    {F : List (Pt t1 t2)}
    (hrow : ∀ r : Fin t2, ∃ p ∈ F, p.2 = r)
    (hconn : ∀ (col : Fin t1 → Bool) (row : Fin t2 → Bool),
      (∃ x : Fin t1, col x = true) → (∃ x : Fin t1, col x = false) →
      (∀ p ∈ F, col p.1 = row p.2) → False) :
    t1 + t2 - 1 ≤ F.length := by
  have step : ∀ (k : Nat) (A1 : List (Fin t1)) (A2 : List (Fin t2)) (E : List (Pt t1 t2)),
      A1.Nodup → A2.Nodup → E.Nodup →
      (∀ p ∈ E, p ∈ F) →
      (∀ p ∈ E, p.1 ∈ A1 ∧ p.2 ∈ A2) →
      E.length + 1 = A1.length + A2.length →
      1 ≤ A1.length →
      A1.length + A2.length + k = t1 + t2 →
      t1 + t2 - 1 ≤ F.length := by
    intro k
    induction k with
    | zero =>
      intro A1 A2 E _ _ _ hEF _ hEeq _ hsum
      have hle : E.length ≤ F.length := by
        have hsub : ∀ p ∈ E, p ∈ F := hEF
        have haux : ∀ (xs ys : List (Pt t1 t2)), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
          intro xs; induction xs with
          | nil => intro _ _ _; exact Nat.zero_le _
          | cons a as iha =>
            intro ys hnd' hs
            have ⟨han, has⟩ := List.nodup_cons.mp hnd'
            have ha := hs a (List.mem_cons_self ..)
            have h' := iha (ys.erase a) has (fun x hx =>
              (List.mem_erase_of_ne (fun e => han (by rw [← e]; exact hx))).mpr (hs x (List.mem_cons_of_mem a hx)))
            have := erase_length_of_mem ha
            simp only [List.length_cons]
            omega
        exact haux E F ‹E.Nodup› hsub
      omega
    | succ k' ih =>
      intro A1 A2 E hA1nd hA2nd hEnd hEF hEsub hEeq hA1pos hsum
      let col : Fin t1 → Bool := fun x => decide (x ∈ A1)
      let row : Fin t2 → Bool := fun y => decide (y ∈ A2)
      have hx1 : ∃ x : Fin t1, col x = true := by
        cases A1 with
        | nil => simp at hA1pos
        | cons x _ => exact ⟨x, decide_eq_true (List.mem_cons_self ..)⟩
      by_cases hfull1 : ∀ x : Fin t1, x ∈ A1
      · have hA1len : A1.length = t1 := by
          have hle := fin_list_length_le hA1nd
          have hge : t1 ≤ A1.length := by
            have haux : ∀ (xs ys : List (Fin t1)), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
              intro xs; induction xs with
              | nil => intro _ _ _; exact Nat.zero_le _
              | cons a as iha =>
                intro ys hnd' hs
                have ⟨han, has⟩ := List.nodup_cons.mp hnd'
                have ha := hs a (List.mem_cons_self ..)
                have h' := iha (ys.erase a) has (fun x hx =>
                  (List.mem_erase_of_ne (fun e => han (by rw [← e]; exact hx))).mpr (hs x (List.mem_cons_of_mem a hx)))
                have := erase_length_of_mem ha
                simp only [List.length_cons]
                omega
            simpa using haux (List.finRange t1) A1 (List.nodup_finRange t1) (fun x _ => hfull1 x)
          omega
        have hA2lt : A2.length < t2 := by omega
        have hex2 : ∃ r : Fin t2, r ∉ A2 := by
          apply Classical.byContradiction
          intro hn
          have hall2 : ∀ r : Fin t2, r ∈ A2 := fun r => Classical.byContradiction (fun hr => hn ⟨r, hr⟩)
          have haux : ∀ (xs ys : List (Fin t2)), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
            intro xs; induction xs with
            | nil => intro _ _ _; exact Nat.zero_le _
            | cons a as iha =>
              intro ys hnd' hs
              have ⟨han, has⟩ := List.nodup_cons.mp hnd'
              have ha := hs a (List.mem_cons_self ..)
              have h' := iha (ys.erase a) has (fun x hx =>
                (List.mem_erase_of_ne (fun e => han (by rw [← e]; exact hx))).mpr (hs x (List.mem_cons_of_mem a hx)))
              have := erase_length_of_mem ha
              simp only [List.length_cons]
              omega
          have : t2 ≤ A2.length := by simpa using haux (List.finRange t2) A2 (List.nodup_finRange t2) (fun r _ => hall2 r)
          omega
        obtain ⟨r, hrnot⟩ := hex2
        obtain ⟨p, hpF, hpr⟩ := hrow r
        have hp_not_E : p ∉ E := fun hm => hrnot (hpr ▸ (hEsub p hm).2)
        exact ih A1 (r :: A2) (p :: E) hA1nd
          (List.nodup_cons.mpr ⟨hrnot, hA2nd⟩) (List.nodup_cons.mpr ⟨hp_not_E, hEnd⟩)
          (fun q hq => by rcases List.mem_cons.mp hq with rfl | hq'; exact hpF; exact hEF q hq')
          (fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact ⟨hfull1 q.1, hpr ▸ List.mem_cons_self ..⟩
            · exact ⟨(hEsub q hq').1, List.mem_cons_of_mem r (hEsub q hq').2⟩)
          (by simp; omega) hA1pos (by simp; omega)
      · have hx2 : ∃ x : Fin t1, col x = false := by
          have hex : ∃ x : Fin t1, x ∉ A1 := Classical.byContradiction (fun hn => hfull1 (fun x =>
            Classical.byContradiction (fun h => hn ⟨x, h⟩)))
          obtain ⟨x, hx⟩ := hex
          exact ⟨x, decide_eq_false hx⟩
        have hcross : ∃ p ∈ F, col p.1 ≠ row p.2 :=
          Classical.byContradiction (fun hn => hconn col row hx1 hx2 (fun p hp =>
            Classical.byContradiction (fun hne => hn ⟨p, hp, hne⟩)))
        obtain ⟨p, hpF, hne⟩ := hcross
        by_cases h1in : p.1 ∈ A1
        · have h2not : p.2 ∉ A2 := fun h2in => hne (by simp [col, row, h1in, h2in])
          have hp_not_E : p ∉ E := fun hm => h2not (hEsub p hm).2
          exact ih A1 (p.2 :: A2) (p :: E) hA1nd
            (List.nodup_cons.mpr ⟨h2not, hA2nd⟩) (List.nodup_cons.mpr ⟨hp_not_E, hEnd⟩)
            (fun q hq => by rcases List.mem_cons.mp hq with rfl | hq'; exact hpF; exact hEF q hq')
            (fun q hq => by
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact ⟨h1in, List.mem_cons_self ..⟩
              · exact ⟨(hEsub q hq').1, List.mem_cons_of_mem p.2 (hEsub q hq').2⟩)
            (by simp; omega) hA1pos (by simp; omega)
        · have h2in : p.2 ∈ A2 := by
            apply Classical.byContradiction
            intro h2not
            exact hne (by simp [col, row, h1in, h2not])
          have hp_not_E : p ∉ E := fun hm => h1in (hEsub p hm).1
          exact ih (p.1 :: A1) A2 (p :: E)
            (List.nodup_cons.mpr ⟨h1in, hA1nd⟩) hA2nd (List.nodup_cons.mpr ⟨hp_not_E, hEnd⟩)
            (fun q hq => by rcases List.mem_cons.mp hq with rfl | hq'; exact hpF; exact hEF q hq')
            (fun q hq => by
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact ⟨List.mem_cons_self .., h2in⟩
              · exact ⟨List.mem_cons_of_mem p.1 (hEsub q hq').1, (hEsub q hq').2⟩)
            (by simp; omega) (by simp) (by simp; omega)
  exact step (t1 + t2 - 1) [⟨0, h1⟩] [] [] (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.nodup_nil⟩) List.nodup_nil
    List.nodup_nil (fun _ h => nomatch h) (fun _ h => nomatch h) (by simp) (by simp) (by simp; omega)

/-- Lower bound for ALL V_2-saturated duplicate-free families in [t1] x [t2]. -/
theorem sat_grid2_V2_ge {t1 t2 : Nat} (h1 : 1 ≤ t1) (h2 : 1 ≤ t2)
    {F : List (Pt t1 t2)} (hsat : isGrid2V2Sat F) :
    t1 + t2 - 1 ≤ F.length :=
  grow_spanning_edges h1 (grid2_hit_every_row h1 hsat)
    (fun col row hx1 hx2 hsplit => grid2_bipartite_connected h1 h2 hsat col row hx1 hx2 hsplit)

-- ============================================================================
-- Section 5: Headline Single-Point Saturation Spectrum Theorems
-- ============================================================================

/-- Complete single-point saturation spectrum for V_2 in EVERY 2D hypergrid
    [t1] x [t2] (t1, t2 >= 1):
    sat*([t1] x [t2], V_2) = SAT*([t1] x [t2], V_2) = t1 + t2 - 1. -/
theorem sat_grid2_V2_exact {t1 t2 : Nat} (h1 : 1 ≤ t1) (h2 : 1 ≤ t2) :
    isGrid2V2Sat (canonChain2 t1 t2) ∧
    (canonChain2 t1 t2).length = t1 + t2 - 1 ∧
    ∀ F : List (Pt t1 t2), isGrid2V2Sat F → F.length = t1 + t2 - 1 := by
  refine ⟨canonChain2_isGrid2V2Sat h1 h2, canonChain2_length h1 h2, fun F hF => ?_⟩
  have hge := sat_grid2_V2_ge h1 h2 hF
  have hle := v2_free_length_le h1 h2 F hF.1 hF.2.1
  omega

/-- Square hypergrid corollary: for ALL t >= 1, EVERY induced-V_2-saturated
    family in [t]^2 has exact cardinality 2 * t - 1. -/
theorem sat_grid_sq_V2_exact {t : Nat} (ht : 1 ≤ t) :
    isGrid2V2Sat (canonChain2 t t) ∧
    (canonChain2 t t).length = 2 * t - 1 ∧
    ∀ F : List (Pt t t), isGrid2V2Sat F → F.length = 2 * t - 1 := by
  have ⟨hs, hl, hall⟩ := sat_grid2_V2_exact ht ht
  exact ⟨hs, by rw [hl]; omega, fun F hF => by rw [hall F hF]; omega⟩

/-- Dual single-point saturation spectrum for Lambda_2 in EVERY 2D hypergrid
    [t1] x [t2] (t1, t2 >= 1):
    sat*([t1] x [t2], Lambda_2) = SAT*([t1] x [t2], Lambda_2) = t1 + t2 - 1. -/
theorem sat_grid2_Lambda2_exact {t1 t2 : Nat} (h1 : 1 ≤ t1) (h2 : 1 ≤ t2) :
    isGrid2Lambda2Sat ((canonChain2 t1 t2).map revPt) ∧
    ((canonChain2 t1 t2).map revPt).length = t1 + t2 - 1 ∧
    ∀ F : List (Pt t1 t2), isGrid2Lambda2Sat F → F.length = t1 + t2 - 1 := by
  have ⟨hs, hl, hall⟩ := sat_grid2_V2_exact h1 h2
  refine ⟨?_, by rw [List.length_map, hl], fun F hF => ?_⟩
  · refine isGrid2Lambda2Sat_iff_rev_V2Sat.mpr ?_
    simpa [List.map_map, Function.comp_def, revPt_revPt] using hs
  · have h := hall (F.map revPt) (isGrid2Lambda2Sat_iff_rev_V2Sat.mp hF)
    rwa [List.length_map] at h

/-- Dual square hypergrid corollary for Lambda_2 in [t]^2 (all t >= 1). -/
theorem sat_grid_sq_Lambda2_exact {t : Nat} (ht : 1 ≤ t) :
    isGrid2Lambda2Sat ((canonChain2 t t).map revPt) ∧
    ((canonChain2 t t).map revPt).length = 2 * t - 1 ∧
    ∀ F : List (Pt t t), isGrid2Lambda2Sat F → F.length = 2 * t - 1 := by
  have ⟨hs, hl, hall⟩ := sat_grid2_Lambda2_exact ht ht
  exact ⟨hs, by rw [hl]; omega, fun F hF => by rw [hall F hF]; omega⟩

end HypergridV2_2DExact
