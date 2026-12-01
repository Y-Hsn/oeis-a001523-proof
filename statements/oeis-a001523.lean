import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Pairwise

/-!
# OEIS A001523 / A342528: Stacks & Zippers

Source: https://oeis.org/A001523 and https://oeis.org/A342528
Credit: Chaz Reid (26 Nov 2026)

Let `a(n)` be the number of weakly unimodal compositions of `n` (OEIS A001523), and
let `b(n)` be the number of alternating weakly decreasing compositions of `n` (OEIS A342528).
Conjecture: for all `n ≥ 2`, `a(n) - a(n - 1) = b(n - 1)`.
-/

namespace OMA.S_oeis_a001523

def IsComposition (n : ℕ) (l : List ℕ) : Prop :=
  (∀ x ∈ l, 1 ≤ x) ∧ l.sum = n

def IsUnimodal (l : List ℕ) : Prop :=
  ∃ p : Fin l.length,
    (∀ i j : Fin l.length, i ≤ j → j ≤ p → l[i] ≤ l[j]) ∧
    (∀ i j : Fin l.length, p ≤ i → i ≤ j → l[j] ≤ l[i])

def IsAltDec (l : List ℕ) : Prop :=
  ∀ i : Fin l.length, ∀ h : i.1 + 2 < l.length, l[i.1 + 2] ≤ l[i]

instance (l : List ℕ) : Decidable (IsUnimodal l) := by unfold IsUnimodal; infer_instance
instance (l : List ℕ) : Decidable (IsAltDec l) := by unfold IsAltDec; infer_instance

def allCompositions : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 =>
    ((List.range (n + 1)).attach).flatMap fun ⟨k, hk⟩ =>
      have hlt : n - k < n + 1 := by
        have := List.mem_range.mp hk
        omega
      (allCompositions (n - k)).map ((k + 1) :: ·)
termination_by n => n

def a (n : ℕ) : ℕ := ((allCompositions n).toFinset.filter (fun l => IsUnimodal l)).card
def b (n : ℕ) : ℕ := ((allCompositions n).toFinset.filter (fun l => IsAltDec l)).card

theorem main : ∀ n : ℕ, 2 ≤ n → a n - a (n - 1) = b (n - 1) := by
  sorry

end OMA.S_oeis_a001523
