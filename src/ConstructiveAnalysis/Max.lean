import ConstructiveAnalysis.RegularSequence
import ConstructiveAnalysis.Reals
import ConstructiveAnalysis.Add
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

set_option maxHeartbeats 1000000

/-!
# Maximum of constructive reals

Pointwise maximum preserves regularity and descends to the quotient of regular
sequences. All proofs are constructive.
-/

namespace ConstructiveAnalysis

/-- The usual formula for the maximum of two rationals. -/
lemma max_eq (a b : ℚ) : max a b = (a + b + |a - b|) / 2 := by
  have h := two_nsmul_sup_eq_add_add_abs_sub a b
  change 2 * max a b = a + b + |b - a| at h
  rw [abs_sub_comm b a] at h
  linarith

namespace regular_sequence

/-- Pointwise maximum of two regular sequences. -/
def max (a b : regular_sequence) : regular_sequence :=
  { val := fun n => Max.max (a n) (b n)
    property := by
      intro m n hm hn
      exact
        (abs_max_sub_max_le_max (a m) (b m) (a n) (b n)).trans
          (max_le (a.property hm hn) (b.property hm hn)) }

@[simp] lemma max_val (a b : regular_sequence) (n : ℕ) :
    (regular_sequence.max a b) n = Max.max (a n) (b n) := rfl

end regular_sequence

namespace real

/-- Maximum of constructive reals, induced by pointwise maximum of representatives. -/
def max : real → real → real :=
  Quotient.lift₂ (fun a b => (⟦regular_sequence.max a b⟧ : real)) (by
    intro a₁ b₁ a₂ b₂ ha₁a₂ hb₁b₂
    rw [Quotient.eq]
    change regular_sequence.equivalent
      (regular_sequence.max a₁ b₁) (regular_sequence.max a₂ b₂)
    rw [regular_sequence.equivalent_iff']
    intro j hj
    have h2j : 0 < 2 * j := by positivity
    rcases (regular_sequence.equivalent_iff'.1 ha₁a₂) (2 * j) h2j with ⟨N, hN⟩
    rcases (regular_sequence.equivalent_iff'.1 hb₁b₂) (2 * j) h2j with ⟨M, hM⟩
    refine ⟨Nat.max N M, ?_⟩
    intro n hn
    have hN' := hN n (le_of_max_le_left hn)
    have hM' := hM n (le_of_max_le_right hn)
    have hjq : 0 < (j : ℚ) := by exact_mod_cast hj
    have h2jq : 0 < (↑(2 * j) : ℚ) := by exact_mod_cast h2j
    calc
      |regular_sequence.max a₁ b₁ n - regular_sequence.max a₂ b₂ n|
          ≤ Max.max |a₁ n - a₂ n| |b₁ n - b₂ n| :=
            abs_max_sub_max_le_max (a₁ n) (b₁ n) (a₂ n) (b₂ n)
      _ ≤ Max.max (↑(2 * j) : ℚ)⁻¹ (↑(2 * j) : ℚ)⁻¹ := max_le_max hN' hM'
      _ = (↑(2 * j) : ℚ)⁻¹ := max_self _
      _ ≤ (j : ℚ)⁻¹ := by
        apply (inv_le_inv₀ h2jq hjq).2
        exact_mod_cast (show j ≤ 2 * j by omega))

end real

end ConstructiveAnalysis
