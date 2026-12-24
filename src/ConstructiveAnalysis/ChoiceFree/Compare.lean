import ConstructiveAnalysis.RegularSequence
import ConstructiveAnalysis.ChoiceFree.Apart
/-! The choice-free definitions agree with the project's own. -/
namespace ConstructiveAnalysis.ChoiceFree.Compare
theorem add_eq (a b : ℚ) : ChoiceFree.add a b = a + b := (Rat.add_def a b).symm
theorem mul_eq (a b : ℚ) : ChoiceFree.mul a b = a * b := (Rat.mul_def a b).symm
theorem sub_eq (a b : ℚ) : ChoiceFree.sub a b = a - b := by
  rw [Rat.sub_eq_add_neg]; exact add_eq a _
theorem abs_eq (q : ℚ) : ChoiceFree.abs q = |q| := by
  unfold ChoiceFree.abs
  split
  · rename_i h; exact (abs_of_nonneg h).symm
  · rename_i h; exact (abs_of_neg (not_le.1 h)).symm
theorem reg_iff (s : ℕ → ℚ) :
    ChoiceFree.is_regular_sequence s ↔ ConstructiveAnalysis.is_regular_sequence s := by
  have key : ∀ m n : ℕ, (ChoiceFree.abs (ChoiceFree.sub (s m) (s n)) ≤ ChoiceFree.add (Rat.inv m) (Rat.inv n)) ↔
      |s m - s n| ≤ (m : ℚ)⁻¹ + (n : ℚ)⁻¹ := fun m n => by
    rw [abs_eq, sub_eq, add_eq]; exact Iff.rfl
  exact ⟨fun h m n hm hn => (key m n).1 (h hm hn), fun h m n hm hn => (key m n).2 (h hm hn)⟩
def conv (a : ConstructiveAnalysis.regular_sequence) : ChoiceFree.regular_sequence := ⟨a.val, (reg_iff _).2 a.property⟩
theorem eqv_iff (a b : ConstructiveAnalysis.regular_sequence) :
    ChoiceFree.equivalent (conv a) (conv b) ↔ ConstructiveAnalysis.regular_sequence.equivalent a b := by
  have key : ∀ n : ℕ, (ChoiceFree.abs (ChoiceFree.sub (a.val n) (b.val n)) ≤ ChoiceFree.mul 2 (Rat.inv n)) ↔
      |a.val n - b.val n| ≤ 2 * (n : ℚ)⁻¹ := fun n => by
    rw [abs_eq, sub_eq, mul_eq]; exact Iff.rfl
  exact ⟨fun h n hn => (key n).1 (h hn), fun h n hn => (key n).2 (h hn)⟩
/-- the project's own statement, from the choice-free theorem -/
theorem original {a b c : ConstructiveAnalysis.regular_sequence}
    (hab : ConstructiveAnalysis.regular_sequence.equivalent a b)
    (hbc : ConstructiveAnalysis.regular_sequence.equivalent b c) :
    ConstructiveAnalysis.regular_sequence.equivalent a c :=
  (eqv_iff a c).1 (ChoiceFree.equivalent_trans ((eqv_iff a b).2 hab) ((eqv_iff b c).2 hbc))
example : type_of% @original = type_of% @ConstructiveAnalysis.regular_sequence.equivalent_trans := rfl
/-- What `inv_of_witness` asks for, for every sequence not equivalent to zero. -/
def TheirApart : Prop := ∀ a : ConstructiveAnalysis.regular_sequence,
  ¬ ConstructiveAnalysis.regular_sequence.equivalent a 0 → ∃ n : ℕ, 0 < n ∧ (n : ℚ)⁻¹ < |a n|
theorem apart_iff : ChoiceFree.NonzeroApart ↔ TheirApart := by
  have key : ∀ (a : ConstructiveAnalysis.regular_sequence) (n : ℕ),
      Rat.inv n < ChoiceFree.abs (a.val n) ↔ (n : ℚ)⁻¹ < |a.val n| := fun a n => by rw [abs_eq]; exact Iff.rfl
  have z : ∀ a, ChoiceFree.equivalent (conv a) ChoiceFree.zero ↔ ConstructiveAnalysis.regular_sequence.equivalent a 0 :=
    fun a => eqv_iff a 0
  constructor
  · intro H a h
    obtain ⟨n, hn, k⟩ := H (conv a) fun e => h ((z a).1 e)
    exact ⟨n, hn, (key a n).1 k⟩
  · intro H a h
    obtain ⟨n, hn, k⟩ := H ⟨a.val, (reg_iff _).1 a.property⟩ fun e => h ((z _).2 e)
    exact ⟨n, hn, (key ⟨a.val, (reg_iff _).1 a.property⟩ n).2 k⟩
theorem theirApart_iff_mp : TheirApart ↔ ChoiceFree.MP := apart_iff.symm.trans ChoiceFree.nonzeroApart_iff_mp
#print axioms theirApart_iff_mp
#print axioms ConstructiveAnalysis.regular_sequence.equivalent_trans
#print axioms ChoiceFree.equivalent_trans
#print axioms original
end ConstructiveAnalysis.ChoiceFree.Compare
