import OMAStatements.S_oeis_a001523
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs

/-!
# Stacks & Zippers (OEIS A001523 / A342528)

Proof of Chaz Reid's conjecture (26 Nov 2026):
For every integer `n ≥ 2`,
  `a(n) - a(n - 1) = b(n - 1)`,
where:
- `a(n)` is the number of weakly unimodal compositions of `n` (Stacks, OEIS A001523),
- `b(n)` is the number of alternating weakly decreasing compositions of `n` (Zippers, OEIS A342528).
-/

namespace StacksZippers

/-- A composition of `n` is a list of positive integers summing to `n`. -/
def IsComposition (n : ℕ) (l : List ℕ) : Prop :=
  (∀ x ∈ l, 1 ≤ x) ∧ l.sum = n

/-- A weakly unimodal list: rises to some peak index `p`, then falls. -/
def IsUnimodal (l : List ℕ) : Prop :=
  ∃ p : Fin l.length,
    (∀ i j : Fin l.length, i ≤ j → j ≤ p → l[i] ≤ l[j]) ∧
    (∀ i j : Fin l.length, p ≤ i → i ≤ j → l[j] ≤ l[i])

/-- An alternating weakly decreasing list: `l[i] ≥ l[i + 2]` for all valid `i`. -/
def IsAltDec (l : List ℕ) : Prop :=
  ∀ i : Fin l.length, ∀ h : i.1 + 2 < l.length, l[i.1 + 2] ≤ l[i]

/-- A partition is a weakly decreasing list of positive integers. -/
def IsPart (l : List ℕ) : Prop :=
  (∀ x ∈ l, 1 ≤ x) ∧ l.Pairwise (· ≥ ·)

instance (l : List ℕ) : Decidable (IsUnimodal l) := by
  unfold IsUnimodal; infer_instance

instance (l : List ℕ) : Decidable (IsAltDec l) := by
  unfold IsAltDec; infer_instance

instance (l : List ℕ) : Decidable (IsPart l) := by
  unfold IsPart; infer_instance

/-! ### Self-contained list helpers -/

lemma sum_replicate_one (k : ℕ) : (List.replicate k 1).sum = k := by
  induction k with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]; omega

lemma sum_range_ite (M a : ℕ) (ha : a ≤ M) :
    ((List.range M).map (fun j => if j + 1 ≤ a then 1 else 0)).sum = a := by
  induction M with
  | zero => simp; omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases h : m + 1 ≤ a
    · have haeq : a = m + 1 := by omega
      subst haeq
      have h1 : ∀ j ∈ List.range m, (if j + 1 ≤ m + 1 then 1 else 0) = 1 := by
        intro j hj; have := List.mem_range.mp hj; simp; omega
      rw [List.map_congr_left h1, List.map_const', sum_replicate_one, List.length_range]
      simp
    · simp only [h, ↓reduceIte, Nat.add_zero]
      exact ih (by omega)

lemma mem_takeWhile_of_mem {p : ℕ → Bool} {l : List ℕ} {x : ℕ}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    cases hpa : p a with
    | false => simp [hpa] at hx
    | true =>
      simp only [List.takeWhile_cons, hpa, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hpa
      · exact ih hx

lemma dropWhile_head_false {p : ℕ → Bool} {l : List ℕ} {a : ℕ} {as : List ℕ}
    (h : l.dropWhile p = a :: as) : p a = false := by
  induction l with
  | nil => simp at h
  | cons b bs ih =>
    cases hpb : p b with
    | false =>
      simp [hpb] at h
      rw [← h.1]; exact hpb
    | true =>
      simp [hpb] at h
      exact ih h

lemma takeWhile_eq_self_of_all {p : ℕ → Bool} {l : List ℕ}
    (h : ∀ x ∈ l, p x = true) : l.takeWhile p = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha : p a = true := h a (by simp)
    simp [ha, ih (fun x hx => h x (by simp [hx]))]

lemma map_sub_add_one (l : List ℕ) (h : ∀ x ∈ l, 1 ≤ x) :
    (l.map (· - 1)).map (· + 1) = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha : 1 ≤ a := h a (by simp)
    simp only [List.map_cons, ih (fun x hx => h x (by simp [hx]))]
    congr 1; omega

/-! ### Finite enumeration of compositions and partitions -/

def allCompositions : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 =>
    ((List.range (n + 1)).attach).flatMap fun ⟨k, hk⟩ =>
      have hlt : n - k < n + 1 := by
        have := List.mem_range.mp hk
        omega
      (allCompositions (n - k)).map ((k + 1) :: ·)
termination_by n => n

lemma mem_allCompositions : ∀ n l, l ∈ allCompositions n ↔ IsComposition n l := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l
    cases n with
    | zero =>
      simp only [allCompositions, List.mem_singleton, IsComposition]
      constructor
      · rintro rfl; simp
      · rintro ⟨hpos, hsum⟩
        cases l with
        | nil => rfl
        | cons x xs =>
          have hx := hpos x (by simp)
          simp at hsum
          omega
    | succ m =>
      rw [allCompositions]
      simp only [List.mem_flatMap, List.mem_attach, true_and, List.mem_map, Subtype.exists,
        List.mem_range, IsComposition]
      constructor
      · rintro ⟨k, hk, t, ht, rfl⟩
        have ht' := (ih (m - k) (by omega) t).mp ht
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · exact ht'.1 x hx
        · simp only [List.sum_cons, ht'.2]; omega
      · rintro ⟨hpos, hsum⟩
        cases l with
        | nil => simp at hsum
        | cons x xs =>
          have hx1 : 1 ≤ x := hpos x (by simp)
          simp only [List.sum_cons] at hsum
          refine ⟨x - 1, by omega, xs, ?_, by congr 1; omega⟩
          rw [ih (m - (x - 1)) (by omega) xs]
          refine ⟨fun y hy => hpos y (by simp [hy]), by omega⟩

def unimodalFinset (n : ℕ) : Finset (List ℕ) :=
  (allCompositions n).toFinset.filter (fun l => IsUnimodal l)

def altDecFinset (n : ℕ) : Finset (List ℕ) :=
  (allCompositions n).toFinset.filter (fun l => IsAltDec l)

/-- `a(n)`: number of weakly unimodal compositions of `n` (OEIS A001523). -/
def a (n : ℕ) : ℕ := (unimodalFinset n).card

/-- `b(n)`: number of alternating weakly decreasing compositions of `n` (OEIS A342528). -/
def b (n : ℕ) : ℕ := (altDecFinset n).card

lemma mem_unimodalFinset {n : ℕ} {l : List ℕ} :
    l ∈ unimodalFinset n ↔ IsComposition n l ∧ IsUnimodal l := by
  simp [unimodalFinset, mem_allCompositions]

lemma mem_altDecFinset {n : ℕ} {l : List ℕ} :
    l ∈ altDecFinset n ↔ IsComposition n l ∧ IsAltDec l := by
  simp [altDecFinset, mem_allCompositions]

def allPartitionsList (s : ℕ) : List (List ℕ) :=
  (allCompositions s).filter (fun l => decide (l.Pairwise (· ≥ ·)))

lemma mem_allPartitionsList {s : ℕ} {l : List ℕ} :
    l ∈ allPartitionsList s ↔ IsPart l ∧ l.sum = s := by
  simp only [allPartitionsList, List.mem_filter, mem_allCompositions, decide_eq_true_eq,
    IsComposition, IsPart]
  tauto

def partPairFinset (m : ℕ) : Finset (List ℕ × List ℕ) :=
  ((List.range (m + 1)).flatMap fun s =>
    (allPartitionsList s).flatMap fun p1 =>
      (allPartitionsList (m - s)).map fun p2 => (p1, p2)).toFinset

lemma mem_partPairFinset {m : ℕ} {p : List ℕ × List ℕ} :
    p ∈ partPairFinset m ↔ IsPart p.1 ∧ IsPart p.2 ∧ p.1.sum + p.2.sum = m := by
  simp only [partPairFinset, List.mem_toFinset, List.mem_flatMap, List.mem_range, List.mem_map,
    mem_allPartitionsList]
  constructor
  · rintro ⟨s, hs, p1, ⟨h1, hs1⟩, p2, ⟨h2, hs2⟩, rfl⟩
    exact ⟨h1, h2, by dsimp only; omega⟩
  · rintro ⟨h1, h2, hsum⟩
    exact ⟨p.1.sum, by omega, p.1, ⟨h1, rfl⟩, p.2, ⟨h2, by omega⟩, by cases p; rfl⟩

def tallPairFinset (m : ℕ) : Finset (List ℕ × List ℕ) :=
  (partPairFinset m).filter (fun p => p.2.length < p.1.length)

def s0Finset (m : ℕ) : Finset (List ℕ × List ℕ) :=
  (partPairFinset m).filter (fun p => p.1.length = p.2.length)

def s1Finset (m : ℕ) : Finset (List ℕ × List ℕ) :=
  (partPairFinset m).filter (fun p => p.1.length = p.2.length + 1)

lemma mem_tallPairFinset {m : ℕ} {p : List ℕ × List ℕ} :
    p ∈ tallPairFinset m ↔ IsPart p.1 ∧ IsPart p.2 ∧ p.1.sum + p.2.sum = m ∧ p.2.length < p.1.length := by
  simp only [tallPairFinset, Finset.mem_filter, mem_partPairFinset]; tauto

lemma mem_s0Finset {m : ℕ} {p : List ℕ × List ℕ} :
    p ∈ s0Finset m ↔ IsPart p.1 ∧ IsPart p.2 ∧ p.1.sum + p.2.sum = m ∧ p.1.length = p.2.length := by
  simp only [s0Finset, Finset.mem_filter, mem_partPairFinset]; tauto

lemma mem_s1Finset {m : ℕ} {p : List ℕ × List ℕ} :
    p ∈ s1Finset m ↔ IsPart p.1 ∧ IsPart p.2 ∧ p.1.sum + p.2.sum = m ∧ p.1.length = p.2.length + 1 := by
  simp only [s1Finset, Finset.mem_filter, mem_partPairFinset]; tauto

/-! ### Partition helper lemmas & Ferrers conjugation -/

lemma isPart_getElem_antitone {l : List ℕ} (hl : IsPart l) {i j : ℕ}
    (hij : i ≤ j) (hj : j < l.length) : l[j] ≤ l[i] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hl.2 i j (by omega) hj hlt

lemma isPart_le_headD {l : List ℕ} (hl : IsPart l) {x : ℕ} (hx : x ∈ l) : x ≤ l.headD 0 := by
  cases l with
  | nil => simp at hx
  | cons a as =>
    simp only [List.headD_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | hx
    · exact le_rfl
    · exact (List.pairwise_cons.mp hl.2).1 x hx

lemma countP_ge_eq_of_isPart {l : List ℕ} (hl : IsPart l) (k : ℕ)
    (i : ℕ) (hi : i < l.length) :
    i + 1 ≤ l.countP (fun x => decide (k ≤ x)) ↔ k ≤ l[i] := by
  constructor
  · intro hc
    by_contra hlt
    push Not at hlt
    have hzero : (l.drop i).countP (fun x => decide (k ≤ x)) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨j, hj, rfl⟩
      simp only [List.getElem_drop, decide_eq_true_eq, not_le]
      have hlen : i + j < l.length := by simp at hj; omega
      have hle : l[i + j] ≤ l[i] := isPart_getElem_antitone hl (by omega) hlen
      omega
    have hsplit : l.countP (fun x => decide (k ≤ x)) =
        (l.take i).countP (fun x => decide (k ≤ x)) +
        (l.drop i).countP (fun x => decide (k ≤ x)) := by
      conv_lhs => rw [← List.take_append_drop i l]
      rw [List.countP_append]
    have hle : (l.take i).countP (fun x => decide (k ≤ x)) ≤ i := by
      calc (l.take i).countP (fun x => decide (k ≤ x)) ≤ (l.take i).length := List.countP_le_length
        _ ≤ i := List.length_take_le i l
    omega
  · intro hk
    have htake : (l.take (i + 1)).countP (fun x => decide (k ≤ x)) = i + 1 := by
      rw [List.countP_eq_length.mpr]
      · simp [Nat.min_eq_left (by omega : i + 1 ≤ l.length)]
      · intro x hx
        rw [List.mem_iff_getElem] at hx
        rcases hx with ⟨j, hj, rfl⟩
        simp only [List.getElem_take, decide_eq_true_eq]
        have hjlt : j < i + 1 := by simp at hj; omega
        have hle : l[i] ≤ l[j]'(by omega) := isPart_getElem_antitone hl (by omega) hi
        omega
    have hsplit : l.countP (fun x => decide (k ≤ x)) =
        (l.take (i + 1)).countP (fun x => decide (k ≤ x)) +
        (l.drop (i + 1)).countP (fun x => decide (k ≤ x)) := by
      conv_lhs => rw [← List.take_append_drop (i + 1) l]
      rw [List.countP_append]
    omega

/-- Ferrers conjugate of a partition. -/
def conjugate (l : List ℕ) : List ℕ :=
  (List.range (l.headD 0)).map (fun j => l.countP (fun x => decide (j + 1 ≤ x)))

lemma length_conjugate (l : List ℕ) : (conjugate l).length = l.headD 0 := by
  simp [conjugate]

lemma isPart_conjugate {l : List ℕ} (hl : IsPart l) : IsPart (conjugate l) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    simp only [conjugate, List.mem_map, List.mem_range] at hy
    rcases hy with ⟨j, hj, rfl⟩
    cases l with
    | nil => simp at hj
    | cons a as =>
      simp only [List.headD_cons] at hj
      have h1 : decide (j + 1 ≤ a) = true := decide_eq_true (by omega)
      simp [h1]
  · simp only [conjugate, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro j1 j2 _ _ hlt
    exact List.countP_mono_left fun _ _ hx => by
      simp only [decide_eq_true_eq] at hx ⊢; omega

lemma sum_conjugate_aux (l : List ℕ) (M : ℕ) (hM : ∀ x ∈ l, x ≤ M) :
    ((List.range M).map (fun j => l.countP (fun x => decide (j + 1 ≤ x)))).sum = l.sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha : a ≤ M := hM a (by simp)
    have has : ∀ x ∈ as, x ≤ M := fun x hx => hM x (by simp [hx])
    have hstep : ((List.range M).map (fun j => (a :: as).countP (fun x => decide (j + 1 ≤ x)))).sum =
        ((List.range M).map (fun j => if j + 1 ≤ a then 1 else 0)).sum +
        ((List.range M).map (fun j => as.countP (fun x => decide (j + 1 ≤ x)))).sum := by
      have hpt : ∀ j, (a :: as).countP (fun x => decide (j + 1 ≤ x)) =
          (if j + 1 ≤ a then 1 else 0) + as.countP (fun x => decide (j + 1 ≤ x)) := by
        intro j; by_cases h : j + 1 ≤ a <;> simp [h, Nat.add_comm]
      simp_rw [hpt]
      clear ih has ha hM
      induction (List.range M) with
      | nil => simp
      | cons j js ihj => simp [ihj]; omega
    rw [hstep, ih has, List.sum_cons, sum_range_ite M a ha]

lemma sum_conjugate {l : List ℕ} (hl : IsPart l) : (conjugate l).sum = l.sum :=
  sum_conjugate_aux l (l.headD 0) (fun x hx => isPart_le_headD hl hx)

lemma headD_conjugate {l : List ℕ} (hl : IsPart l) : (conjugate l).headD 0 = l.length := by
  cases l with
  | nil => simp [conjugate]
  | cons a as =>
    have ha : 1 ≤ a := hl.1 a (by simp)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by simp; omega : (a :: as).headD 0 ≠ 0)
    simp only [conjugate, hm, List.range_succ_eq_map, List.map_cons, List.headD_cons]
    rw [List.countP_eq_length.mpr]
    intro _x hx
    exact decide_eq_true (hl.1 _x hx)

lemma conjugate_involutive {l : List ℕ} (hl : IsPart l) : conjugate (conjugate l) = l := by
  apply List.ext_getElem
  · rw [length_conjugate, headD_conjugate hl]
  · intro i hi1 hi2
    simp only [conjugate, List.getElem_map, List.getElem_range]
    rw [List.countP_map]
    have hiff : ∀ j ∈ List.range (l.headD 0),
        ((fun x => decide (i + 1 ≤ x)) ∘ (fun j => l.countP (fun x => decide (j + 1 ≤ x)))) j = true ↔
        decide (j + 1 ≤ l[i]) = true := by
      intro j _
      simp only [Function.comp_apply, decide_eq_true_eq]
      exact countP_ge_eq_of_isPart hl (j + 1) i hi2
    rw [List.countP_congr hiff]
    have hle : l[i] ≤ l.headD 0 := isPart_le_headD hl (List.getElem_mem hi2)
    have hcnt : ∀ M k, k ≤ M → (List.range M).countP (fun j => decide (j + 1 ≤ k)) = k := by
      intro M k hk
      induction M with
      | zero => simp; omega
      | succ m ihm =>
        rw [List.range_succ, List.countP_append, List.countP_singleton]
        by_cases hkm : k = m + 1
        · subst hkm
          simp only [le_refl, decide_true, Nat.add_one_le_add_one_iff]
          have h1 : (List.range m).countP (fun j => decide (j ≤ m)) = m := by
            rw [List.countP_eq_length.mpr]
            · simp
            · intro j hj; exact decide_eq_true (by have := List.mem_range.mp hj; omega)
          simp [h1]
        · have hnot : ¬(m + 1 ≤ k) := by omega
          simp [hnot, ihm (by omega)]
    exact hcnt (l.headD 0) l[i] hle

/-! ### Lemma 1: Unimodal compositions ↔ Tall partition pairs -/

def splitPeak (l : List ℕ) : List ℕ × List ℕ :=
  let M := l.foldr max 0
  (l.dropWhile (fun x => decide (x < M)), (l.takeWhile (fun x => decide (x < M))).reverse)

lemma le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.mem_cons, List.foldr_cons] at hx ⊢
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)

lemma foldr_max_mem {l : List ℕ} (hne : l ≠ []) : l.foldr max 0 ∈ l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      change max a ((b :: bs).foldr max 0) ∈ a :: b :: bs
      rcases le_total a ((b :: bs).foldr max 0) with h | h
      · rw [max_eq_right h]; exact List.mem_cons_of_mem a (ih (by simp))
      · rw [max_eq_left h]; exact List.mem_cons_self ..

lemma splitPeak_props {n : ℕ} (hn : 1 ≤ n) {l : List ℕ}
    (hc : IsComposition n l) (hu : IsUnimodal l) :
    IsPart (splitPeak l).1 ∧ IsPart (splitPeak l).2 ∧
    (splitPeak l).1.sum + (splitPeak l).2.sum = n ∧
    (splitPeak l).2.headD 0 < (splitPeak l).1.headD 0 := by
  dsimp only [splitPeak]
  set M := l.foldr max 0 with hM_def
  set pre := l.takeWhile (fun x => decide (x < M))
  set suf := l.dropWhile (fun x => decide (x < M))
  have hcat : pre ++ suf = l := List.takeWhile_append_dropWhile
  have hne : l ≠ [] := by rintro rfl; have := hc.2; simp at this; omega
  have hM_mem : M ∈ l := hM_def ▸ foldr_max_mem hne
  have hM_pos : 1 ≤ M := hc.1 M hM_mem
  have hpre_lt : ∀ x ∈ pre, x < M := fun x hx =>
    of_decide_eq_true (mem_takeWhile_of_mem hx)
  have hsuf_ne : suf ≠ [] := by
    intro h0
    rw [h0, List.append_nil] at hcat
    have := hpre_lt M (hcat ▸ hM_mem)
    omega
  have hsuf_head : suf.headD 0 = M := by
    cases hs : suf with
    | nil => exact absurd hs hsuf_ne
    | cons a as =>
      have hfalse : decide (a < M) = false := dropWhile_head_false hs
      have ha_mem : a ∈ l := by rw [← hcat, hs]; simp
      have ha_le : a ≤ M := hM_def ▸ le_foldr_max ha_mem
      simp only [List.headD_cons, decide_eq_false_iff_not, not_lt] at hfalse ⊢
      omega
  rcases hu with ⟨p, hinc, hdec⟩
  have hp_eq : l[p] = M := by
    apply le_antisymm (hM_def ▸ le_foldr_max (List.getElem_mem p.2))
    rw [List.mem_iff_getElem] at hM_mem
    rcases hM_mem with ⟨idx, hidx, hval⟩
    rw [← hval]
    rcases le_total idx p.1 with hle | hle
    · exact hinc ⟨idx, hidx⟩ p hle le_rfl
    · exact hdec p ⟨idx, hidx⟩ le_rfl hle
  have hpre_le_p : pre.length ≤ p.1 := by
    by_contra hgt
    push Not at hgt
    have hp_in_pre : l[p] ∈ pre := by
      have : l[p] = pre[p.1]'(by omega) := by
        have := congrArg (fun u => u[p.1]?) hcat
        rw [List.getElem?_append_left (by omega)] at this
        simp only [List.getElem?_eq_getElem p.2, List.getElem?_eq_getElem (by omega : p.1 < pre.length)] at this
        exact Option.some.inj this.symm
      rw [this]; exact List.getElem_mem _
    have := hpre_lt _ hp_in_pre
    omega
  have hpre_inc : pre.Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < l.length := by rw [← hcat, List.length_append]; omega
    have hj' : j < l.length := by rw [← hcat, List.length_append]; omega
    have hgi : pre[i] = l[i] := by
      have := congrArg (fun u => u[i]?) hcat
      rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at this
      exact Option.some.inj this
    have hgj : pre[j] = l[j] := by
      have := congrArg (fun u => u[j]?) hcat
      rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'] at this
      exact Option.some.inj this
    rw [hgi, hgj]
    exact hinc ⟨i, hi'⟩ ⟨j, hj'⟩ (le_of_lt hij) (by show j ≤ p.1; omega)
  have hsuf_dec : suf.Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : pre.length + i < l.length := by rw [← hcat, List.length_append]; omega
    have hj' : pre.length + j < l.length := by rw [← hcat, List.length_append]; omega
    have hgi : suf[i] = l[pre.length + i] := by
      have := congrArg (fun u => u[pre.length + i]?) hcat
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at this
      exact Option.some.inj this
    have hgj : suf[j] = l[pre.length + j] := by
      have := congrArg (fun u => u[pre.length + j]?) hcat
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'] at this
      exact Option.some.inj this
    rw [hgi, hgj]
    have h0' : pre.length < l.length := by omega
    have hsuf_pos : 0 < suf.length := List.length_pos_iff.mpr hsuf_ne
    have h0s : suf[0] = l[pre.length] := by
      have := congrArg (fun u => u[pre.length]?) hcat
      rw [List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_eq_getElem hsuf_pos, List.getElem?_eq_getElem h0'] at this
      exact Option.some.inj this
    have h0eq : l[pre.length] = M := by
      rw [← h0s]
      have hhead0 : ∀ (u : List ℕ) (hu : 0 < u.length), u[0] = u.headD 0 := by
        intro u hu; cases u with | nil => simp at hu | cons a as => rfl
      rw [hhead0 suf hsuf_pos, hsuf_head]
    by_cases hip : pre.length + i ≤ p.1
    · have hval_i : l[pre.length + i] = M := by
        apply le_antisymm (hM_def ▸ le_foldr_max (List.getElem_mem hi'))
        rw [← h0eq]
        exact hinc ⟨pre.length, h0'⟩ ⟨pre.length + i, hi'⟩ (Nat.le_add_right _ _) hip
      rw [hval_i]
      exact hM_def ▸ le_foldr_max (List.getElem_mem hj')
    · exact hdec ⟨pre.length + i, hi'⟩ ⟨pre.length + j, hj'⟩ (by show p.1 ≤ pre.length + i; omega)
        (by show pre.length + i ≤ pre.length + j; omega)
  have hβ_part : IsPart pre.reverse := by
    refine ⟨fun x hx => hc.1 x (by rw [← hcat]; exact List.mem_append_left _ (List.mem_reverse.mp hx)), ?_⟩
    rw [List.pairwise_reverse]
    exact hpre_inc
  have hα_part : IsPart suf := by
    refine ⟨fun x hx => hc.1 x (by rw [← hcat]; exact List.mem_append_right _ hx), hsuf_dec⟩
  refine ⟨hα_part, hβ_part, ?_, ?_⟩
  · have hsum : pre.sum + suf.sum = l.sum := by rw [← List.sum_append, hcat]
    have hlsum : l.sum = n := hc.2
    rw [List.sum_reverse]; omega
  · rw [hsuf_head]
    cases hrev : pre.reverse with
    | nil => simp; omega
    | cons b bs =>
      have hb : b ∈ pre := List.mem_reverse.mp (by rw [hrev]; simp)
      simp only [List.headD_cons]
      exact hpre_lt b hb

lemma joinPeak_props {n : ℕ} {α β : List ℕ}
    (hα : IsPart α) (hβ : IsPart β) (hsum : α.sum + β.sum = n) (hmax : β.headD 0 < α.headD 0) :
    IsComposition n (β.reverse ++ α) ∧ IsUnimodal (β.reverse ++ α) ∧
    splitPeak (β.reverse ++ α) = (α, β) := by
  have hα_ne : α ≠ [] := by rintro rfl; simp at hmax
  set M := α.headD 0
  have hβ_lt : ∀ x ∈ β, x < M := fun x hx => lt_of_le_of_lt (isPart_le_headD hβ hx) hmax
  have hα_le : ∀ x ∈ α, x ≤ M := fun x hx => isPart_le_headD hα hx
  have hcomp : IsComposition n (β.reverse ++ α) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hβ.1 x (List.mem_reverse.mp hx)
      · exact hα.1 x hx
    · rw [List.sum_append, List.sum_reverse]; omega
  have hα_pos : 0 < α.length := List.length_pos_iff.mpr hα_ne
  have huni : IsUnimodal (β.reverse ++ α) := by
    refine ⟨⟨β.reverse.length, by rw [List.length_append]; omega⟩, ?_, ?_⟩
    · intro i j hij hjp
      simp only [Fin.getElem_fin]
      rcases lt_or_eq_of_le hjp with hjlt | hjeq
      · have hjlt' : j.1 < β.reverse.length := hjlt
        have hilt : i.1 < β.reverse.length := lt_of_le_of_lt hij hjlt'
        rw [List.getElem_append_left hilt, List.getElem_append_left hjlt']
        have hrev_inc : β.reverse.Pairwise (· ≤ ·) := by rw [List.pairwise_reverse]; exact hβ.2
        rcases eq_or_lt_of_le hij with h | h
        · subst h; exact le_rfl
        · exact List.pairwise_iff_getElem.mp hrev_inc i.1 j.1 hilt hjlt' h
      · have hjeq' : j.1 = β.reverse.length := congrArg Fin.val hjeq
        have hj_val : (β.reverse ++ α)[j.1] = M := by
          rw [List.getElem_append_right (by omega)]
          have hsub : j.1 - β.reverse.length = 0 := by omega
          simp only [hsub]
          have hhead0 : ∀ (u : List ℕ) (hu : 0 < u.length), u[0] = u.headD 0 := fun u hu => by
            cases u with | nil => simp at hu | cons a as => rfl
          exact hhead0 α hα_pos
        rw [hj_val]
        rcases lt_or_eq_of_le (le_trans hij hjp) with hilt | hieq
        · have hilt' : i.1 < β.reverse.length := hilt
          rw [List.getElem_append_left hilt']
          exact le_of_lt (hβ_lt _ (List.mem_reverse.mp (List.getElem_mem hilt')))
        · have : i = j := hieq.trans hjeq.symm
          subst this; rw [hj_val]
    · intro i j hpi hij
      simp only [Fin.getElem_fin]
      have h1 : β.reverse.length ≤ i.1 := hpi
      have h2 : β.reverse.length ≤ j.1 := le_trans hpi hij
      rw [List.getElem_append_right h1, List.getElem_append_right h2]
      have hj2 : j.1 < β.reverse.length + α.length := by simpa [List.length_append] using j.2
      exact isPart_getElem_antitone hα (by omega) (by omega)
  have hM_eq : (β.reverse ++ α).foldr max 0 = M := by
    apply le_antisymm
    · have hne' : β.reverse ++ α ≠ [] := by simp [hα_ne]
      have hmem := foldr_max_mem hne'
      rcases List.mem_append.mp hmem with h | h
      · exact le_of_lt (hβ_lt _ (List.mem_reverse.mp h))
      · exact hα_le _ h
    · apply le_foldr_max
      apply List.mem_append_right
      cases hαeq : α with
      | nil => exact absurd hαeq hα_ne
      | cons a as => simp [M, hαeq]
  have hsplit : splitPeak (β.reverse ++ α) = (α, β) := by
    dsimp only [splitPeak]
    rw [hM_eq]
    have htw : (β.reverse ++ α).takeWhile (fun x => decide (x < M)) = β.reverse := by
      rw [List.takeWhile_append]
      have hall : ∀ x ∈ β.reverse, decide (x < M) = true := fun x hx =>
        decide_eq_true (hβ_lt x (List.mem_reverse.mp hx))
      rw [takeWhile_eq_self_of_all hall]
      have hhead : α.takeWhile (fun x => decide (x < M)) = [] := by
        cases hαeq : α with
        | nil => simp
        | cons a as => simp [M, hαeq]
      simp [hhead]
    have hdw : (β.reverse ++ α).dropWhile (fun x => decide (x < M)) = α := by
      have hcat := @List.takeWhile_append_dropWhile _ (fun x => decide (x < M)) (β.reverse ++ α)
      rw [htw] at hcat
      exact List.append_cancel_left hcat
    rw [htw, hdw, List.reverse_reverse]
  exact ⟨hcomp, huni, hsplit⟩

def equivUnimodalTall (n : ℕ) (hn : 1 ≤ n) :
    { l // l ∈ unimodalFinset n } ≃ { p // p ∈ tallPairFinset n } where
  toFun x :=
    ⟨(conjugate (splitPeak x.1).1, conjugate (splitPeak x.1).2), by
      have hx := mem_unimodalFinset.mp x.2
      have hp := splitPeak_props hn hx.1 hx.2
      rw [mem_tallPairFinset]
      refine ⟨isPart_conjugate hp.1, isPart_conjugate hp.2.1, ?_, ?_⟩
      · rw [sum_conjugate hp.1, sum_conjugate hp.2.1]; exact hp.2.2.1
      · rw [length_conjugate, length_conjugate]; exact hp.2.2.2⟩
  invFun y :=
    ⟨(conjugate y.1.2).reverse ++ conjugate y.1.1, by
      have hy := mem_tallPairFinset.mp y.2
      have hα := isPart_conjugate hy.1
      have hβ := isPart_conjugate hy.2.1
      have hsum : (conjugate y.1.1).sum + (conjugate y.1.2).sum = n := by
        rw [sum_conjugate hy.1, sum_conjugate hy.2.1]; exact hy.2.2.1
      have hmax : (conjugate y.1.2).headD 0 < (conjugate y.1.1).headD 0 := by
        rw [headD_conjugate hy.1, headD_conjugate hy.2.1]; exact hy.2.2.2
      have hj := joinPeak_props hα hβ hsum hmax
      rw [mem_unimodalFinset]
      exact ⟨hj.1, hj.2.1⟩⟩
  left_inv x := by
    apply Subtype.ext
    have hx := mem_unimodalFinset.mp x.2
    have hp := splitPeak_props hn hx.1 hx.2
    dsimp only
    rw [conjugate_involutive hp.1, conjugate_involutive hp.2.1]
    dsimp only [splitPeak]
    rw [List.reverse_reverse, List.takeWhile_append_dropWhile]
  right_inv y := by
    apply Subtype.ext
    have hy := mem_tallPairFinset.mp y.2
    have hα := isPart_conjugate hy.1
    have hβ := isPart_conjugate hy.2.1
    have hsum : (conjugate y.1.1).sum + (conjugate y.1.2).sum = n := by
      rw [sum_conjugate hy.1, sum_conjugate hy.2.1]; exact hy.2.2.1
    have hmax : (conjugate y.1.2).headD 0 < (conjugate y.1.1).headD 0 := by
      rw [headD_conjugate hy.1, headD_conjugate hy.2.1]; exact hy.2.2.2
    have hj := joinPeak_props hα hβ hsum hmax
    dsimp only
    rw [hj.2.2]
    apply Prod.ext
    · exact conjugate_involutive hy.1
    · exact conjugate_involutive hy.2.1

/-! ### Lemma 2: Alternating weakly decreasing compositions ↔ `S₀ ⊕ S₁` (Zipper!) -/

def unzipList : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | x :: xs =>
    let (e, o) := unzipList xs
    (x :: o, e)

def zipList : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, ys => x :: zipList ys xs
termination_by xs ys => xs.length + ys.length

lemma zip_unzip (l : List ℕ) : zipList (unzipList l).1 (unzipList l).2 = l := by
  induction l with
  | nil => simp [unzipList, zipList]
  | cons x xs ih =>
    simp only [unzipList, zipList]
    congr 1

lemma unzip_zip : ∀ (xs ys : List ℕ),
    (xs.length = ys.length ∨ xs.length = ys.length + 1) →
    unzipList (zipList xs ys) = (xs, ys)
  | [], [], _ => by simp [zipList, unzipList]
  | [], _ :: _, h => by simp at h
  | x :: xs, ys, h => by
    simp only [zipList, unzipList]
    have h' : ys.length = xs.length ∨ ys.length = xs.length + 1 := by
      simp at h; omega
    rw [unzip_zip ys xs h']
termination_by xs ys _ => xs.length + ys.length

lemma unzip_sum (l : List ℕ) : (unzipList l).1.sum + (unzipList l).2.sum = l.sum := by
  induction l with
  | nil => simp [unzipList]
  | cons x xs ih => simp [unzipList]; omega

lemma unzip_len (l : List ℕ) :
    (unzipList l).1.length = (unzipList l).2.length ∨
    (unzipList l).1.length = (unzipList l).2.length + 1 := by
  induction l with
  | nil => left; rfl
  | cons x xs ih =>
    simp only [unzipList, List.length_cons]
    omega

lemma unzip_mem (l : List ℕ) (x : ℕ) :
    x ∈ (unzipList l).1 ∨ x ∈ (unzipList l).2 ↔ x ∈ l := by
  induction l with
  | nil => simp [unzipList]
  | cons a as ih =>
    simp only [unzipList, List.mem_cons]
    tauto

lemma isAltDec_tail {x : ℕ} {xs : List ℕ} (h : IsAltDec (x :: xs)) : IsAltDec xs := by
  intro i hi
  have := h ⟨i.1 + 1, by simp⟩ (by simp; omega)
  simpa using this

lemma unzip_pairwise (l : List ℕ) (h : IsAltDec l) :
    (unzipList l).1.Pairwise (· ≥ ·) ∧ (unzipList l).2.Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [unzipList]
  | cons x xs ih =>
    have hxs := ih (isAltDec_tail h)
    refine ⟨?_, hxs.1⟩
    simp only [unzipList, List.pairwise_cons]
    refine ⟨?_, hxs.2⟩
    intro y hy
    have hgen : ∀ (u : List ℕ) (a : ℕ), IsAltDec (a :: u) → ∀ z ∈ (unzipList u).2, a ≥ z := by
      intro u
      induction u using List.twoStepInduction with
      | nil => intro a _ z hz; simp [unzipList] at hz
      | singleton b => intro a _ z hz; simp [unzipList] at hz
      | cons_cons b c rest ihr =>
        intro a ha z hz
        simp only [unzipList, List.mem_cons] at hz
        have hac : c ≤ a := ha ⟨0, by simp⟩ (by simp)
        rcases hz with rfl | hz
        · exact hac
        · have hcr : c ≥ z := ihr c (isAltDec_tail (isAltDec_tail ha)) z hz
          omega
    exact hgen xs x h y hy

lemma zip_isAltDec : ∀ (xs ys : List ℕ),
    xs.Pairwise (· ≥ ·) → ys.Pairwise (· ≥ ·) →
    (xs.length = ys.length ∨ xs.length = ys.length + 1) →
    IsAltDec (zipList xs ys)
  | [], [], _, _, _ => by intro i hi; simp [zipList] at hi
  | [], _ :: _, _, _, h => by simp at h
  | [x], [], _, _, _ => by intro i hi; simp [zipList] at hi
  | [x], [y], _, _, _ => by intro i hi; simp [zipList] at hi; omega
  | x :: x' :: xs, y :: ys, hx, hy, hlen => by
    have hx' := List.pairwise_cons.mp hx
    have htail := zip_isAltDec (y :: ys) (x' :: xs) hy hx'.2 (by simp at hlen ⊢; omega)
    have hlen_z : (zipList (x :: x' :: xs) (y :: ys)).length =
        (zipList (y :: ys) (x' :: xs)).length + 1 := by
      conv_lhs => rw [zipList]
      simp
    intro i hi
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      simp only [zipList, Fin.getElem_fin, Nat.zero_add, List.getElem_cons_zero, List.getElem_cons_succ]
      exact hx'.1 x' (by simp)
    | succ k =>
      have hk1 : k < (zipList (y :: ys) (x' :: xs)).length := by omega
      have hk2 : k + 2 < (zipList (y :: ys) (x' :: xs)).length := by dsimp only at hi; omega
      have hsub := htail ⟨k, hk1⟩ hk2
      simpa [zipList] using hsub
  | x :: _ :: _, [], _, _, hlen => by simp at hlen
  | [_], _ :: _ :: _, _, _, hlen => by simp at hlen
termination_by xs ys _ _ _ => xs.length + ys.length

def equivAltZipper (m : ℕ) (_hm : 1 ≤ m) :
    { l // l ∈ altDecFinset m } ≃ { p // p ∈ s0Finset m } ⊕ { p // p ∈ s1Finset m } where
  toFun x :=
    have hx := mem_altDecFinset.mp x.2
    have hpw := unzip_pairwise x.1 hx.2
    have hpos1 : ∀ z ∈ (unzipList x.1).1, 1 ≤ z := fun z hz => hx.1.1 z ((unzip_mem x.1 z).mp (Or.inl hz))
    have hpos2 : ∀ z ∈ (unzipList x.1).2, 1 ≤ z := fun z hz => hx.1.1 z ((unzip_mem x.1 z).mp (Or.inr hz))
    have hsum : (unzipList x.1).1.sum + (unzipList x.1).2.sum = m := by rw [unzip_sum]; exact hx.1.2
    if h0 : (unzipList x.1).1.length = (unzipList x.1).2.length then
      Sum.inl ⟨unzipList x.1, mem_s0Finset.mpr ⟨⟨hpos1, hpw.1⟩, ⟨hpos2, hpw.2⟩, hsum, h0⟩⟩
    else
      Sum.inr ⟨unzipList x.1, mem_s1Finset.mpr ⟨⟨hpos1, hpw.1⟩, ⟨hpos2, hpw.2⟩, hsum, by
        have := unzip_len x.1; omega⟩⟩
  invFun y :=
    match y with
    | Sum.inl p =>
      ⟨zipList p.1.1 p.1.2, by
        have hp := mem_s0Finset.mp p.2
        have huz := unzip_zip p.1.1 p.1.2 (Or.inl hp.2.2.2)
        rw [mem_altDecFinset]
        refine ⟨⟨?_, ?_⟩, zip_isAltDec p.1.1 p.1.2 hp.1.2 hp.2.1.2 (Or.inl hp.2.2.2)⟩
        · intro z hz
          have hmem := (unzip_mem (zipList p.1.1 p.1.2) z).mpr hz
          rw [huz] at hmem
          rcases hmem with h1 | h2
          · exact hp.1.1 z h1
          · exact hp.2.1.1 z h2
        · have hsu := unzip_sum (zipList p.1.1 p.1.2)
          rw [huz] at hsu
          dsimp only at hsu
          omega⟩
    | Sum.inr p =>
      ⟨zipList p.1.1 p.1.2, by
        have hp := mem_s1Finset.mp p.2
        have huz := unzip_zip p.1.1 p.1.2 (Or.inr hp.2.2.2)
        rw [mem_altDecFinset]
        refine ⟨⟨?_, ?_⟩, zip_isAltDec p.1.1 p.1.2 hp.1.2 hp.2.1.2 (Or.inr hp.2.2.2)⟩
        · intro z hz
          have hmem := (unzip_mem (zipList p.1.1 p.1.2) z).mpr hz
          rw [huz] at hmem
          rcases hmem with h1 | h2
          · exact hp.1.1 z h1
          · exact hp.2.1.1 z h2
        · have hsu := unzip_sum (zipList p.1.1 p.1.2)
          rw [huz] at hsu
          dsimp only at hsu
          omega⟩
  left_inv x := by
    dsimp only
    split_ifs <;> exact Subtype.ext (zip_unzip x.1)
  right_inv y := by
    rcases y with p | p
    · have hp := mem_s0Finset.mp p.2
      have huz := unzip_zip p.1.1 p.1.2 (Or.inl hp.2.2.2)
      dsimp only
      simp only [huz, hp.2.2.2, ↓reduceDIte]
    · have hp := mem_s1Finset.mp p.2
      have huz := unzip_zip p.1.1 p.1.2 (Or.inr hp.2.2.2)
      have hne : ¬(p.1.1.length = p.1.2.length) := by omega
      dsimp only
      simp only [huz, hne, ↓reduceDIte]

/-! ### Bijection 1 (`1 ∈ λ`) and Bijection 2 (`1 ∉ λ`) -/

lemma isPart_dropLast_append_one {l : List ℕ} (hl : IsPart l) (h1 : 1 ∈ l) :
    l.dropLast ++ [1] = l := by
  have hne : l ≠ [] := List.ne_nil_of_mem h1
  have hlast : l.getLast hne = 1 := by
    have hge : 1 ≤ l.getLast hne := hl.1 _ (List.getLast_mem hne)
    rw [List.mem_iff_getElem] at h1
    rcases h1 with ⟨i, hi, hval⟩
    have hle : l.getLast hne ≤ l[i] := by
      rw [List.getLast_eq_getElem]
      exact isPart_getElem_antitone hl (by omega) (by omega)
    omega
  conv_rhs => rw [← List.dropLast_append_getLast hne]
  rw [hlast]

lemma isPart_append_one {l : List ℕ} (hl : IsPart l) : IsPart (l ++ [1]) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hl.1 x hx
    · simp at hx; omega
  · rw [List.pairwise_append]
    exact ⟨hl.2, by simp, fun a ha b hb => by simp at hb; subst hb; exact hl.1 a ha⟩

lemma isPart_dropLast {l : List ℕ} (hl : IsPart l) : IsPart l.dropLast :=
  ⟨fun x hx => hl.1 x (List.mem_of_mem_dropLast hx), hl.2.sublist (List.dropLast_sublist l)⟩

def equivCase1 (n : ℕ) (hn : 2 ≤ n) :
    { p : { q // q ∈ tallPairFinset n } // 1 ∈ p.1.1 } ≃
    { q // q ∈ s0Finset (n - 1) } ⊕ { q // q ∈ tallPairFinset (n - 1) } where
  toFun x :=
    have hx := mem_tallPairFinset.mp x.1.2
    have hrec : x.1.1.1.dropLast ++ [1] = x.1.1.1 := isPart_dropLast_append_one hx.1 x.2
    have hlen : x.1.1.1.dropLast.length + 1 = x.1.1.1.length := by
      have := congrArg List.length hrec; simpa using this
    have hsum : x.1.1.1.dropLast.sum + x.1.1.2.sum = n - 1 := by
      have := congrArg List.sum hrec; simp at this; omega
    have hp' : IsPart x.1.1.1.dropLast := isPart_dropLast hx.1
    if h0 : x.1.1.1.dropLast.length = x.1.1.2.length then
      Sum.inl ⟨(x.1.1.1.dropLast, x.1.1.2), mem_s0Finset.mpr ⟨hp', hx.2.1, hsum, h0⟩⟩
    else
      Sum.inr ⟨(x.1.1.1.dropLast, x.1.1.2), mem_tallPairFinset.mpr ⟨hp', hx.2.1, hsum, by dsimp only; omega⟩⟩
  invFun y :=
    match y with
    | Sum.inl q =>
      ⟨⟨(q.1.1 ++ [1], q.1.2), by
        have hq := mem_s0Finset.mp q.2
        rw [mem_tallPairFinset]
        exact ⟨isPart_append_one hq.1, hq.2.1, by simp; omega, by simp; omega⟩⟩, by simp⟩
    | Sum.inr q =>
      ⟨⟨(q.1.1 ++ [1], q.1.2), by
        have hq := mem_tallPairFinset.mp q.2
        rw [mem_tallPairFinset]
        exact ⟨isPart_append_one hq.1, hq.2.1, by simp; omega, by simp; omega⟩⟩, by simp⟩
  left_inv x := by
    have hx := mem_tallPairFinset.mp x.1.2
    have hrec := isPart_dropLast_append_one hx.1 x.2
    dsimp only
    split_ifs <;> (apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> [exact hrec; rfl])
  right_inv y := by
    rcases y with q | q
    · have hq := mem_s0Finset.mp q.2
      dsimp only
      simp only [List.dropLast_concat, hq.2.2.2, ↓reduceDIte]
    · have hq := mem_tallPairFinset.mp q.2
      have hne : ¬(q.1.1.length = q.1.2.length) := by omega
      dsimp only
      simp only [List.dropLast_concat, hne, ↓reduceDIte]

lemma sum_map_sub_one {l : List ℕ} (h : ∀ x ∈ l, 1 ≤ x) :
    (l.map (· - 1)).sum + l.length = l.sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha := h a (by simp)
    have has := ih (fun x hx => h x (by simp [hx]))
    simp; omega

lemma sum_map_add_one (l : List ℕ) :
    (l.map (· + 1)).sum = l.sum + l.length := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]; omega

lemma isPart_map_sub_one {l : List ℕ} (hl : IsPart l) (h2 : ∀ x ∈ l, 2 ≤ x) :
    IsPart (l.map (· - 1)) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    have := h2 x hx; omega
  · rw [List.pairwise_map]
    exact hl.2.imp fun {a b} hab => by omega

lemma isPart_map_add_one_append_ones {l : List ℕ} (hl : IsPart l) (k : ℕ) :
    IsPart (l.map (· + 1) ++ List.replicate k 1) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · rcases List.mem_map.mp hy with ⟨x, _, rfl⟩; omega
    · rw [List.mem_replicate] at hy; omega
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]; exact hl.2.imp fun {a b} hab => by omega
    · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · intro a ha b hb
      rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
      rw [List.mem_replicate] at hb
      omega

lemma filter_ge2_map_add_one_append_ones (l : List ℕ) (hl : ∀ x ∈ l, 1 ≤ x) (k : ℕ) :
    ((l.map (· + 1) ++ List.replicate k 1).filter (fun x => decide (2 ≤ x))).map (· - 1) = l := by
  rw [List.filter_append]
  have h1 : (l.map (· + 1)).filter (fun x => decide (2 ≤ x)) = l.map (· + 1) := by
    rw [List.filter_eq_self]
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact decide_eq_true (by have := hl x hx; omega)
  have h2 : (List.replicate k 1).filter (fun x => decide (2 ≤ x)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro y hy
    rw [List.mem_replicate] at hy
    simp [hy.2]
  rw [h1, h2, List.append_nil, List.map_map]
  have hcomp : ((· - 1) ∘ (· + 1)) = id := by funext x; simp
  rw [hcomp, List.map_id]

lemma isPart_split_ge2_ones {l : List ℕ} (hl : IsPart l) :
    l.filter (fun x => decide (2 ≤ x)) ++
    List.replicate (l.length - (l.filter (fun x => decide (2 ≤ x))).length) 1 = l := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have has : IsPart as := ⟨fun x hx => hl.1 x (by simp [hx]), (List.pairwise_cons.mp hl.2).2⟩
    have ha1 : 1 ≤ a := hl.1 a (by simp)
    by_cases ha2 : 2 ≤ a
    · simp only [List.filter_cons, decide_eq_true ha2, ↓reduceIte, List.length_cons,
        Nat.add_sub_add_right, List.cons_append]
      congr 1
      exact ih has
    · have haeq : a = 1 := by omega
      subst haeq
      have hall1 : ∀ x ∈ as, x = 1 := fun x hx => by
        have hle := (List.pairwise_cons.mp hl.2).1 x hx
        have hge := has.1 x hx
        omega
      have hfil : as.filter (fun x => decide (2 ≤ x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; simp [hall1 x hx]
      have has_rep : as = List.replicate as.length 1 :=
        List.eq_replicate_iff.mpr ⟨rfl, hall1⟩
      simp [hfil, List.replicate_succ]
      exact has_rep.symm

def equivCase2 (n : ℕ) (hn : 2 ≤ n) :
    { p : { q // q ∈ tallPairFinset n } // 1 ∉ p.1.1 } ≃
    { q // q ∈ s1Finset (n - 1) } where
  toFun x :=
    ⟨(x.1.1.1.map (· - 1),
      x.1.1.2.map (· + 1) ++ List.replicate (x.1.1.1.length - x.1.1.2.length - 1) 1), by
      have hx := mem_tallPairFinset.mp x.1.2
      have h2 : ∀ z ∈ x.1.1.1, 2 ≤ z := fun z hz => by
        have h1 := hx.1.1 z hz
        have hne : z ≠ 1 := fun h => x.2 (h ▸ hz)
        omega
      rw [mem_s1Finset]
      refine ⟨isPart_map_sub_one hx.1 h2,
              isPart_map_add_one_append_ones hx.2.1 (x.1.1.1.length - x.1.1.2.length - 1), ?_, ?_⟩
      · have hs1 := sum_map_sub_one hx.1.1
        have hs2 := sum_map_add_one x.1.1.2
        simp only [List.sum_append, sum_replicate_one]
        omega
      · simp only [List.length_map, List.length_append, List.length_replicate]
        omega⟩
  invFun y :=
    ⟨⟨(y.1.1.map (· + 1), (y.1.2.filter (fun z => decide (2 ≤ z))).map (· - 1)), by
      have hy := mem_s1Finset.mp y.2
      set big := y.1.2.filter (fun z => decide (2 ≤ z))
      have hbig_part : IsPart big :=
        ⟨fun z hz => hy.2.1.1 z (List.mem_of_mem_filter hz),
         hy.2.1.2.sublist List.filter_sublist⟩
      have hbig_ge2 : ∀ z ∈ big, 2 ≤ z := fun z hz =>
        of_decide_eq_true (List.mem_filter.mp hz).2
      have hsplit := isPart_split_ge2_ones hy.2.1
      have hbig_le : big.length ≤ y.1.2.length := List.length_filter_le _ _
      have hsum_big : big.sum + (y.1.2.length - big.length) = y.1.2.sum := by
        have := congrArg List.sum hsplit
        simp only [List.sum_append, sum_replicate_one] at this
        exact this
      have hsum_mu : (big.map (· - 1)).sum + big.length = big.sum := sum_map_sub_one hbig_part.1
      have hsum_lam : (y.1.1.map (· + 1)).sum = y.1.1.sum + y.1.1.length := sum_map_add_one y.1.1
      rw [mem_tallPairFinset]
      refine ⟨?_, isPart_map_sub_one hbig_part hbig_ge2, ?_, ?_⟩
      · refine ⟨fun z hz => by rcases List.mem_map.mp hz with ⟨w, _, rfl⟩; omega, ?_⟩
        rw [List.pairwise_map]; exact hy.1.2.imp fun {a b} hab => by omega
      · dsimp only; omega
      · simp only [List.length_map]; omega⟩, by
      intro h1
      rcases List.mem_map.mp h1 with ⟨w, hw, hw1⟩
      have hy := mem_s1Finset.mp y.2
      have := hy.1.1 w hw
      omega⟩
  left_inv x := by
    have hx := mem_tallPairFinset.mp x.1.2
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · exact map_sub_add_one x.1.1.1 hx.1.1
    · exact filter_ge2_map_add_one_append_ones x.1.1.2 hx.2.1.1 _
  right_inv y := by
    have hy := mem_s1Finset.mp y.2
    apply Subtype.ext; apply Prod.ext
    · dsimp only
      rw [List.map_map]
      have : ((· - 1) ∘ (· + 1)) = id := by funext z; simp
      rw [this, List.map_id]
    · dsimp only
      set big := y.1.2.filter (fun z => decide (2 ≤ z))
      have hbig_le : big.length ≤ y.1.2.length := List.length_filter_le _ _
      have hbig_ge2 : ∀ z ∈ big, 2 ≤ z := fun z hz =>
        of_decide_eq_true (List.mem_filter.mp hz).2
      have hmap : (big.map (· - 1)).map (· + 1) = big :=
        map_sub_add_one big (fun z hz => by have := hbig_ge2 z hz; omega)
      have hlen : (y.1.1.map (· + 1)).length - (big.map (· - 1)).length - 1 =
          y.1.2.length - big.length := by
        simp only [List.length_map]
        omega
      rw [hmap, hlen]
      exact isPart_split_ge2_ones hy.2.1

/-! ### Main Theorem -/

theorem a_eq_a_pred_add_b_pred (n : ℕ) (hn : 2 ≤ n) :
    a n = a (n - 1) + b (n - 1) := by
  have ha_n : a n = (tallPairFinset n).card := by
    unfold a
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr (equivUnimodalTall n (by omega))
  have ha_prev : a (n - 1) = (tallPairFinset (n - 1)).card := by
    unfold a
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr (equivUnimodalTall (n - 1) (by omega))
  have hb_prev : b (n - 1) = (s0Finset (n - 1)).card + (s1Finset (n - 1)).card := by
    unfold b
    rw [← Fintype.card_coe, Fintype.card_congr (equivAltZipper (n - 1) (by omega)),
        Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  have hsplit : (tallPairFinset n).card =
      Fintype.card { p : { q // q ∈ tallPairFinset n } // 1 ∈ p.1.1 } +
      Fintype.card { p : { q // q ∈ tallPairFinset n } // 1 ∉ p.1.1 } := by
    rw [← Fintype.card_coe, ← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun p : { q // q ∈ tallPairFinset n } => 1 ∈ p.1.1)).symm
  have hc1 : Fintype.card { p : { q // q ∈ tallPairFinset n } // 1 ∈ p.1.1 } =
      (s0Finset (n - 1)).card + (tallPairFinset (n - 1)).card := by
    rw [Fintype.card_congr (equivCase1 n hn), Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  have hc2 : Fintype.card { p : { q // q ∈ tallPairFinset n } // 1 ∉ p.1.1 } =
      (s1Finset (n - 1)).card := by
    rw [Fintype.card_congr (equivCase2 n hn), Fintype.card_coe]
  omega

/-- Main theorem (Chaz Reid's conjecture, OEIS A001523 / A342528):
For every integer `n ≥ 2`, `a(n) - a(n - 1) = b(n - 1)`. -/
theorem stacks_and_zippers (n : ℕ) (hn : 2 ≤ n) :
    a n - a (n - 1) = b (n - 1) := by
  have h := a_eq_a_pred_add_b_pred n hn
  omega



end StacksZippers


namespace OMA

private lemma allCompositions_eq (n : ℕ) :
    OMA.S_oeis_a001523.allCompositions n = StacksZippers.allCompositions n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [OMA.S_oeis_a001523.allCompositions, StacksZippers.allCompositions]
    | succ m =>
      rw [OMA.S_oeis_a001523.allCompositions, StacksZippers.allCompositions]
      congr 1; funext ⟨k, hk⟩; dsimp only
      have hlt : m - k < m + 1 := by have := List.mem_range.mp hk; omega
      rw [ih (m - k) hlt]

private lemma a_eq (n : ℕ) : OMA.S_oeis_a001523.a n = StacksZippers.a n := by
  unfold OMA.S_oeis_a001523.a StacksZippers.a StacksZippers.unimodalFinset
  rw [allCompositions_eq]
  congr 1

private lemma b_eq (n : ℕ) : OMA.S_oeis_a001523.b n = StacksZippers.b n := by
  unfold OMA.S_oeis_a001523.b StacksZippers.b StacksZippers.altDecFinset
  rw [allCompositions_eq]
  congr 1

theorem solution : ∀ n : ℕ, 2 ≤ n →
    OMA.S_oeis_a001523.a n - OMA.S_oeis_a001523.a (n - 1) = OMA.S_oeis_a001523.b (n - 1) := by
  intro n hn
  rw [a_eq, a_eq, b_eq]
  exact StacksZippers.stacks_and_zippers n hn

#print axioms solution

end OMA
