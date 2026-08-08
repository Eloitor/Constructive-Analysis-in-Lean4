import ConstructiveAnalysis.RegularSequence
import ConstructiveAnalysis.Reals
import ConstructiveAnalysis.Add
import ConstructiveAnalysis.Mul
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

set_option maxHeartbeats 2000000

/-!
# The field structure on the constructive reals

The ring structure on `real` is fully constructive: every law is proved on the
quotient by quotient induction, using the *eventual* characterisation of
equivalence (`equivalent_iff'`) for the laws that fail pointwise (the `2n`
sampling of addition and the `2*k*n` sampling of multiplication).

The full `Field` instance (`a ≠ 0 → a⁻¹ * a = 1`) is **not** provable
constructively: `a ≠ 0` is a negation and does not provide an apartness
witness `∃ n, n⁻¹ < |a n|` without choice. We therefore provide:
- a constructive `CommRing` structure;
- a constructive inverse `inv_of_witness`, given an apartness witness;
- a TODO bead for the classical `Field` instance.
-/

namespace ConstructiveAnalysis
namespace regular_sequence

/-! ## Equivalence is a congruence for the operations -/

/-- Addition respects equivalence. -/
lemma add_equiv_add {a b a' b' : regular_sequence} (ha : equivalent a a') (hb : equivalent b b') :
    equivalent (add a b) (add a' b') := by
  rw [equivalent_iff']
  intro j hj
  have h2j : 0 < 2 * j := by positivity
  rcases (equivalent_iff'.1 ha) (2 * j) h2j with ⟨N, hN⟩
  rcases (equivalent_iff'.1 hb) (2 * j) h2j with ⟨M, hM⟩
  refine ⟨max N M, ?_⟩
  intro n hn
  have hn2 : n ≤ 2 * n := by omega
  have hN' := hN (2 * n) (le_trans (le_of_max_le_left hn) hn2)
  have hM' := hM (2 * n) (le_trans (le_of_max_le_right hn) hn2)
  have hjq0 : (j : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hj)
  calc
    |add a b n - add a' b' n| = |(a (2 * n) + b (2 * n)) - (a' (2 * n) + b' (2 * n))| := by rfl
    _ = |(a (2 * n) - a' (2 * n)) + (b (2 * n) - b' (2 * n))| := by
      rw [show (a (2 * n) + b (2 * n)) - (a' (2 * n) + b' (2 * n)) =
          (a (2 * n) - a' (2 * n)) + (b (2 * n) - b' (2 * n)) by ring]
    _ ≤ |a (2 * n) - a' (2 * n)| + |b (2 * n) - b' (2 * n)| := abs_add_le _ _
    _ ≤ (↑(2 * j) : ℚ)⁻¹ + (↑(2 * j) : ℚ)⁻¹ := by exact add_le_add hN' hM'
    _ = (j : ℚ)⁻¹ := by
      push_cast
      field_simp [hjq0]
      try ring

/-- Multiplication respects equivalence. -/
lemma mul_equiv_mul {a b a' b' : regular_sequence} (ha : equivalent a a') (hb : equivalent b b') :
    equivalent (mul a b) (mul a' b') := by
  rw [equivalent_iff']
  intro j hj
  let K : ℕ := canonical_bound a + canonical_bound b'
  have hK1 : 1 ≤ K := by
    have h₁ := canonical_bound_two_le a
    have h₂ := canonical_bound_two_le b'
    dsimp [K]
    omega
  have h2Kj : 0 < 2 * K * j := by positivity
  rcases (equivalent_iff'.1 ha) (2 * K * j) h2Kj with ⟨N, hN⟩
  rcases (equivalent_iff'.1 hb) (2 * K * j) h2Kj with ⟨M, hM⟩
  refine ⟨max (max N M) (2 * K * j), ?_⟩
  intro n hn
  have hnN : N ≤ n := le_of_max_le_left (le_of_max_le_left hn)
  have hnM : M ≤ n := le_of_max_le_right (le_of_max_le_left hn)
  have hnKj : 2 * K * j ≤ n := le_of_max_le_right hn
  have hnpos : 0 < n := lt_of_lt_of_le h2Kj hnKj
  let k₁ : ℕ := max (canonical_bound a) (canonical_bound b)
  let k₂ : ℕ := max (canonical_bound a') (canonical_bound b')
  have hk₁1 : 1 ≤ k₁ := by
    have h2 : 2 ≤ k₁ := by
      dsimp [k₁]
      exact le_trans (canonical_bound_two_le a) (le_max_left _ _)
    omega
  have hk₂1 : 1 ≤ k₂ := by
    have h2 : 2 ≤ k₂ := by
      dsimp [k₂]
      exact le_trans (canonical_bound_two_le a') (le_max_left _ _)
    omega
  have hk₁n : 0 < 2 * k₁ * n := by
    have hk₁0 : 0 < k₁ := lt_of_lt_of_le zero_lt_one hk₁1
    positivity
  have hk₂n : 0 < 2 * k₂ * n := by
    have hk₂0 : 0 < k₂ := lt_of_lt_of_le zero_lt_one hk₂1
    positivity
  have hn_le_k₁n : n ≤ 2 * k₁ * n := by
    exact Nat.le_mul_of_pos_left n (by
      have hk₁0 : 0 < k₁ := lt_of_lt_of_le zero_lt_one hk₁1
      positivity)
  have hn_le_k₂n : n ≤ 2 * k₂ * n := by
    exact Nat.le_mul_of_pos_left n (by
      have hk₂0 : 0 < k₂ := lt_of_lt_of_le zero_lt_one hk₂1
      positivity)
  have hN₂ : |a (2 * k₂ * n) - a' (2 * k₂ * n)| ≤ (2 * K * j : ℚ)⁻¹ := by
    simpa [Nat.cast_mul] using hN (2 * k₂ * n) (le_trans hnN hn_le_k₂n)
  have hM₂ : |b (2 * k₂ * n) - b' (2 * k₂ * n)| ≤ (2 * K * j : ℚ)⁻¹ := by
    simpa [Nat.cast_mul] using hM (2 * k₂ * n) (le_trans hnM hn_le_k₂n)
  have h2n0 : 0 < (2 * n : ℚ) := by positivity
  have h2k₁n0 : 0 < (2 * k₁ * n : ℚ) := by positivity
  have h2k₂n0 : 0 < (2 * k₂ * n : ℚ) := by positivity
  have h2Kjq : 0 < (2 * K * j : ℚ) := by exact_mod_cast h2Kj
  have hKq0 : (K : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hK1))
  have hjq0 : (j : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hj)
  have hnq0 : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnpos)
  have h2i : 2 * (2 * n : ℚ)⁻¹ = (n : ℚ)⁻¹ := by
    field_simp [hnq0]
    try ring
  have hinv₁ : (2 * k₁ * n : ℚ)⁻¹ ≤ (2 * n : ℚ)⁻¹ := by
    exact (inv_le_inv₀ h2k₁n0 h2n0).2
      (by
        have hk₁q : (1 : ℚ) ≤ (k₁ : ℚ) := by exact_mod_cast hk₁1
        have hn0 : 0 ≤ (n : ℚ) := by exact_mod_cast (Nat.zero_le n)
        nlinarith : (2 * n : ℚ) ≤ (2 * k₁ * n : ℚ))
  have hinv₂ : (2 * k₂ * n : ℚ)⁻¹ ≤ (2 * n : ℚ)⁻¹ := by
    exact (inv_le_inv₀ h2k₂n0 h2n0).2
      (by
        have hk₂q : (1 : ℚ) ≤ (k₂ : ℚ) := by exact_mod_cast hk₂1
        have hn0 : 0 ≤ (n : ℚ) := by exact_mod_cast (Nat.zero_le n)
        nlinarith : (2 * n : ℚ) ≤ (2 * k₂ * n : ℚ))
  have hself_a : |a (2 * k₁ * n) - a (2 * k₂ * n)| ≤ (n : ℚ)⁻¹ := by
    have h : |a (2 * k₁ * n) - a (2 * k₂ * n)| ≤ (2 * k₁ * n : ℚ)⁻¹ + (2 * k₂ * n : ℚ)⁻¹ := by
      simpa [Nat.cast_mul] using a.property hk₁n hk₂n
    nlinarith [h, hinv₁, hinv₂, h2i]
  have hself_b : |b (2 * k₁ * n) - b (2 * k₂ * n)| ≤ (n : ℚ)⁻¹ := by
    have h : |b (2 * k₁ * n) - b (2 * k₂ * n)| ≤ (2 * k₁ * n : ℚ)⁻¹ + (2 * k₂ * n : ℚ)⁻¹ := by
      simpa [Nat.cast_mul] using b.property hk₁n hk₂n
    nlinarith [h, hinv₁, hinv₂, h2i]
  have hbb' : |b (2 * k₁ * n) - b' (2 * k₂ * n)| ≤ (n : ℚ)⁻¹ + (2 * K * j : ℚ)⁻¹ := by
    have htri : |b (2 * k₁ * n) - b' (2 * k₂ * n)| ≤
        |b (2 * k₁ * n) - b (2 * k₂ * n)| + |b (2 * k₂ * n) - b' (2 * k₂ * n)| := by
      rw [show b (2 * k₁ * n) - b' (2 * k₂ * n) =
          (b (2 * k₁ * n) - b (2 * k₂ * n)) + (b (2 * k₂ * n) - b' (2 * k₂ * n)) by ring]
      exact abs_add_le _ _
    nlinarith [htri, hself_b, hM₂]
  have haa' : |a (2 * k₁ * n) - a' (2 * k₂ * n)| ≤ (n : ℚ)⁻¹ + (2 * K * j : ℚ)⁻¹ := by
    have htri : |a (2 * k₁ * n) - a' (2 * k₂ * n)| ≤
        |a (2 * k₁ * n) - a (2 * k₂ * n)| + |a (2 * k₂ * n) - a' (2 * k₂ * n)| := by
      rw [show a (2 * k₁ * n) - a' (2 * k₂ * n) =
          (a (2 * k₁ * n) - a (2 * k₂ * n)) + (a (2 * k₂ * n) - a' (2 * k₂ * n)) by ring]
      exact abs_add_le _ _
    nlinarith [htri, hself_a, hN₂]
  have hba : |a (2 * k₁ * n)| ≤ (canonical_bound a : ℚ) :=
    abs_le_canonical_bound a (2 * k₁ * n) hk₁n
  have hb'b' : |b' (2 * k₂ * n)| ≤ (canonical_bound b' : ℚ) :=
    abs_le_canonical_bound b' (2 * k₂ * n) hk₂n
  have hkx0 : 0 ≤ (canonical_bound a : ℚ) := by exact_mod_cast (Nat.zero_le _)
  have hky0 : 0 ≤ (canonical_bound b' : ℚ) := by exact_mod_cast (Nat.zero_le _)
  have hK : (K : ℚ) = (canonical_bound a : ℚ) + (canonical_bound b' : ℚ) := by
    dsimp [K]
    rw [Nat.cast_add]
  have hninv : (n : ℚ)⁻¹ ≤ (2 * K * j : ℚ)⁻¹ := by
    have hnq : 0 < (n : ℚ) := by exact_mod_cast hnpos
    exact (inv_le_inv₀ hnq h2Kjq).2 (by exact_mod_cast hnKj : (2 * K * j : ℚ) ≤ (n : ℚ))
  have htri : (n : ℚ)⁻¹ + (2 * K * j : ℚ)⁻¹ ≤ 2 * (2 * K * j : ℚ)⁻¹ := by
    nlinarith [hninv]
  have hKj2 : (K : ℚ) * (2 * (2 * K * j : ℚ)⁻¹) = (j : ℚ)⁻¹ := by
    field_simp [hKq0, hjq0]
    try ring
  have hK0 : 0 ≤ (K : ℚ) := by nlinarith [hK, hkx0, hky0]
  have hKself : (K : ℚ) * ((n : ℚ)⁻¹ + (2 * K * j : ℚ)⁻¹) ≤ (j : ℚ)⁻¹ := by
    calc
      (K : ℚ) * ((n : ℚ)⁻¹ + (2 * K * j : ℚ)⁻¹)
          ≤ (K : ℚ) * (2 * (2 * K * j : ℚ)⁻¹) := by
            exact mul_le_mul_of_nonneg_left htri hK0
      _ = (j : ℚ)⁻¹ := hKj2
  calc
    |mul a b n - mul a' b' n|
        = |a (2 * k₁ * n) * b (2 * k₁ * n) - a' (2 * k₂ * n) * b' (2 * k₂ * n)| := by
          rw [show mul a b n = a (2 * k₁ * n) * b (2 * k₁ * n) by rfl]
          rw [show mul a' b' n = a' (2 * k₂ * n) * b' (2 * k₂ * n) by rfl]
    _ = |a (2 * k₁ * n) * (b (2 * k₁ * n) - b' (2 * k₂ * n)) +
          b' (2 * k₂ * n) * (a (2 * k₁ * n) - a' (2 * k₂ * n))| := by
          rw [show a (2 * k₁ * n) * b (2 * k₁ * n) - a' (2 * k₂ * n) * b' (2 * k₂ * n) =
              a (2 * k₁ * n) * (b (2 * k₁ * n) - b' (2 * k₂ * n)) +
              b' (2 * k₂ * n) * (a (2 * k₁ * n) - a' (2 * k₂ * n)) by ring]
    _ ≤ |a (2 * k₁ * n) * (b (2 * k₁ * n) - b' (2 * k₂ * n))| +
        |b' (2 * k₂ * n) * (a (2 * k₁ * n) - a' (2 * k₂ * n))| := abs_add_le _ _
    _ ≤ |a (2 * k₁ * n)| * |b (2 * k₁ * n) - b' (2 * k₂ * n)| +
        |b' (2 * k₂ * n)| * |a (2 * k₁ * n) - a' (2 * k₂ * n)| := by
          rw [abs_mul, abs_mul]
    _ ≤ (canonical_bound a : ℚ) * |b (2 * k₁ * n) - b' (2 * k₂ * n)| +
        (canonical_bound b' : ℚ) * |a (2 * k₁ * n) - a' (2 * k₂ * n)| := by
          nlinarith [hba, hb'b', abs_nonneg (b (2 * k₁ * n) - b' (2 * k₂ * n)),
            abs_nonneg (a (2 * k₁ * n) - a' (2 * k₂ * n))]
    _ ≤ (K : ℚ) * ((n : ℚ)⁻¹ + (2 * K * j : ℚ)⁻¹) := by
          nlinarith [hbb', haa', hK, hkx0, hky0,
            abs_nonneg (b (2 * k₁ * n) - b' (2 * k₂ * n)),
            abs_nonneg (a (2 * k₁ * n) - a' (2 * k₂ * n))]
    _ ≤ (j : ℚ)⁻¹ := by
          nlinarith [hKself]

end regular_sequence

namespace regular_sequence

/-! ## Ring laws at the level of equivalence -/

lemma add_comm_equiv (a b : regular_sequence) : equivalent (add a b) (add b a) := by
  intro n hn
  change |(a (2 * n) + b (2 * n)) - (b (2 * n) + a (2 * n))| ≤ 2 * (n : ℚ)⁻¹
  rw [show (a (2 * n) + b (2 * n)) - (b (2 * n) + a (2 * n)) = 0 by ring]
  simp

lemma zero_add_equiv (a : regular_sequence) : equivalent (add 0 a) a := by
  intro n hn
  change |(0 : ℚ) + a (2 * n) - a n| ≤ 2 * (n : ℚ)⁻¹
  rw [show (0 : ℚ) + a (2 * n) - a n = a (2 * n) - a n by ring]
  have h := a.property (by omega : 0 < 2 * n) hn
  have h' : |a (2 * n) - a n| ≤ (2 * n : ℚ)⁻¹ + (n : ℚ)⁻¹ := by
    simpa [Nat.cast_mul] using h
  have hb : (2 * n : ℚ)⁻¹ + (n : ℚ)⁻¹ ≤ 2 * (n : ℚ)⁻¹ := by
    have hnq : 0 < (n : ℚ) := by exact_mod_cast hn
    field_simp [hnq.ne']
    nlinarith
  exact le_trans h' hb

lemma add_zero_equiv (a : regular_sequence) : equivalent (add a 0) a := by
  intro n hn
  change |a (2 * n) + (0 : ℚ) - a n| ≤ 2 * (n : ℚ)⁻¹
  rw [show a (2 * n) + (0 : ℚ) - a n = a (2 * n) - a n by ring]
  have h := a.property (by omega : 0 < 2 * n) hn
  have h' : |a (2 * n) - a n| ≤ (2 * n : ℚ)⁻¹ + (n : ℚ)⁻¹ := by
    simpa [Nat.cast_mul] using h
  have hb : (2 * n : ℚ)⁻¹ + (n : ℚ)⁻¹ ≤ 2 * (n : ℚ)⁻¹ := by
    have hnq : 0 < (n : ℚ) := by exact_mod_cast hn
    field_simp [hnq.ne']
    nlinarith
  exact le_trans h' hb

lemma neg_add_cancel_equiv (a : regular_sequence) : equivalent (add (neg a) a) 0 := by
  intro n hn
  change |(-(a (2 * n))) + a (2 * n) - (0 : ℚ)| ≤ 2 * (n : ℚ)⁻¹
  rw [show (-(a (2 * n))) + a (2 * n) - 0 = 0 by ring]
  simp

lemma add_assoc_equiv (a b c : regular_sequence) :
    equivalent (add (add a b) c) (add a (add b c)) := by
  rw [equivalent_iff']
  intro j hj
  refine ⟨2 * j, ?_⟩
  intro n hn
  have hnpos : 0 < n := lt_of_lt_of_le (by omega : 0 < 2 * j) hn
  have h1 := a.property (by omega : 0 < 2 * (2 * n)) (by omega : 0 < 2 * n)
  have h2 := c.property (by omega : 0 < 2 * n) (by omega : 0 < 2 * (2 * n))
  have hnq0 : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnpos)
  have hb : 3 * (2 * n : ℚ)⁻¹ ≤ (j : ℚ)⁻¹ := by
    have hnq : 0 < (n : ℚ) := by exact_mod_cast hnpos
    have hjq : 0 < (j : ℚ) := by exact_mod_cast hj
    field_simp [hnq.ne', hjq.ne']
    norm_cast
    omega
  calc
    |add (add a b) c n - add a (add b c) n|
        = |(a (2 * (2 * n)) + b (2 * (2 * n)) + c (2 * n)) -
            (a (2 * n) + b (2 * (2 * n)) + c (2 * (2 * n)))| := by
          simp [add]
          apply congrArg abs
          ring
    _ = |(a (2 * (2 * n)) - a (2 * n)) + (c (2 * n) - c (2 * (2 * n)))| := by
          rw [show (a (2 * (2 * n)) + b (2 * (2 * n)) + c (2 * n)) -
                (a (2 * n) + b (2 * (2 * n)) + c (2 * (2 * n))) =
              (a (2 * (2 * n)) - a (2 * n)) + (c (2 * n) - c (2 * (2 * n))) by ring]
    _ ≤ |a (2 * (2 * n)) - a (2 * n)| + |c (2 * n) - c (2 * (2 * n))| := abs_add_le _ _
    _ ≤ ((↑(2 * (2 * n)) : ℚ)⁻¹ + (↑(2 * n) : ℚ)⁻¹) + ((↑(2 * n) : ℚ)⁻¹ + (↑(2 * (2 * n)) : ℚ)⁻¹) := by
          exact add_le_add h1 h2
    _ = 3 * (2 * n : ℚ)⁻¹ := by
          push_cast
          field_simp [hnq0]
          try ring
    _ ≤ (j : ℚ)⁻¹ := hb

lemma mul_comm_equiv (a b : regular_sequence) : equivalent (mul a b) (mul b a) := by
  intro n hn
  have hmax : max (canonical_bound a) (canonical_bound b) =
      max (canonical_bound b) (canonical_bound a) := max_comm _ _
  set t := 2 * (max (canonical_bound b) (canonical_bound a)) * n
  rw [show (mul a b) n = a t * b t by
    dsimp [mul]
    rw [hmax]]
  rw [show (mul b a) n = b t * a t by rfl]
  change |a t * b t - b t * a t| ≤ 2 * (n : ℚ)⁻¹
  rw [show a t * b t - b t * a t = 0 by ring]
  simp

lemma one_mul_equiv (a : regular_sequence) : equivalent (mul 1 a) a := by
  intro n hn
  set k := max (canonical_bound (1 : regular_sequence)) (canonical_bound a)
  have hk : 1 ≤ k := by
    dsimp [k]
    exact le_trans (by norm_num : (1 : ℕ) ≤ 2)
      (le_trans (canonical_bound_two_le (1 : regular_sequence)) (le_max_left _ _))
  change |((1 : ℚ) * a (2 * k * n)) - a n| ≤ 2 * (n : ℚ)⁻¹
  rw [show (1 : ℚ) * a (2 * k * n) - a n = a (2 * k * n) - a n by ring]
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have h := a.property (by positivity : 0 < 2 * k * n) hn
  have h' : |a (2 * k * n) - a n| ≤ (2 * k * n : ℚ)⁻¹ + (n : ℚ)⁻¹ := by
    simpa [Nat.cast_mul] using h
  have hb : (2 * k * n : ℚ)⁻¹ + (n : ℚ)⁻¹ ≤ 2 * (n : ℚ)⁻¹ := by
    have hnq : 0 < (n : ℚ) := by exact_mod_cast hn
    have hkq1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    field_simp [hnq.ne']
    nlinarith [hkq1]
  exact le_trans h' hb

lemma mul_one_equiv (a : regular_sequence) : equivalent (mul a 1) a := by
  intro n hn
  set k := max (canonical_bound a) (canonical_bound (1 : regular_sequence))
  have hk : 1 ≤ k := by
    dsimp [k]
    exact le_trans (by norm_num : (1 : ℕ) ≤ 2)
      (le_trans (canonical_bound_two_le (1 : regular_sequence)) (le_max_right _ _))
  change |(a (2 * k * n) * (1 : ℚ)) - a n| ≤ 2 * (n : ℚ)⁻¹
  rw [show a (2 * k * n) * (1 : ℚ) - a n = a (2 * k * n) - a n by ring]
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have h := a.property (by positivity : 0 < 2 * k * n) hn
  have h' : |a (2 * k * n) - a n| ≤ (2 * k * n : ℚ)⁻¹ + (n : ℚ)⁻¹ := by
    simpa [Nat.cast_mul] using h
  have hb : (2 * k * n : ℚ)⁻¹ + (n : ℚ)⁻¹ ≤ 2 * (n : ℚ)⁻¹ := by
    have hnq : 0 < (n : ℚ) := by exact_mod_cast hn
    have hkq1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    field_simp [hnq.ne']
    nlinarith [hkq1]
  exact le_trans h' hb

lemma zero_mul_equiv (a : regular_sequence) : equivalent (mul 0 a) 0 := by
  intro n hn
  set k := max (canonical_bound (0 : regular_sequence)) (canonical_bound a)
  change |((0 : ℚ) * a (2 * k * n)) - (0 : ℚ)| ≤ 2 * (n : ℚ)⁻¹
  rw [show (0 : ℚ) * a (2 * k * n) - 0 = 0 by ring]
  simp

lemma mul_zero_equiv (a : regular_sequence) : equivalent (mul a 0) 0 := by
  intro n hn
  set k := max (canonical_bound a) (canonical_bound (0 : regular_sequence))
  change |(a (2 * k * n) * (0 : ℚ)) - (0 : ℚ)| ≤ 2 * (n : ℚ)⁻¹
  rw [show a (2 * k * n) * (0 : ℚ) - 0 = 0 by ring]
  simp

end regular_sequence

namespace regular_sequence

/-! ### Distributivity and associativity of multiplication -/

lemma mul_add_equiv (a b c : regular_sequence) :
    equivalent (mul a (add b c)) (add (mul a b) (mul a c)) := by
  rw [equivalent_iff']
  intro j hj
  let C : ℕ := canonical_bound a + canonical_bound b + canonical_bound c
  have hC1 : 1 ≤ C := by
    have h₁ := canonical_bound_two_le a
    dsimp [C]
    omega
  have hCj : 0 < 2 * C * j := by positivity
  refine ⟨2 * C * j, ?_⟩
  intro n hn
  have hnpos : 0 < n := lt_of_lt_of_le hCj hn
  let k₁ : ℕ := max (canonical_bound a) (canonical_bound (add b c))
  let k₂ : ℕ := max (canonical_bound a) (canonical_bound b)
  let k₃ : ℕ := max (canonical_bound a) (canonical_bound c)
  have hk₁1 : 1 ≤ k₁ := by
    have h2 : 2 ≤ k₁ := by
      dsimp [k₁]
      exact le_trans (canonical_bound_two_le a) (le_max_left _ _)
    omega
  have hk₂1 : 1 ≤ k₂ := by
    have h2 : 2 ≤ k₂ := by
      dsimp [k₂]
      exact le_trans (canonical_bound_two_le a) (le_max_left _ _)
    omega
  have hk₃1 : 1 ≤ k₃ := by
    have h2 : 2 ≤ k₃ := by
      dsimp [k₃]
      exact le_trans (canonical_bound_two_le a) (le_max_left _ _)
    omega
  set P : ℕ := 2 * k₁ * n
  set Q : ℕ := 2 * (2 * k₁ * n)
  set R : ℕ := 2 * k₂ * (2 * n)
  set S : ℕ := 2 * k₃ * (2 * n)
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hP2n : (P : ℚ)⁻¹ ≤ (2 * n : ℚ)⁻¹ := by
    have hPq : 0 < (P : ℚ) := by exact_mod_cast hP
    have h2n : 0 < (2 * n : ℚ) := by positivity
    exact (inv_le_inv₀ hPq h2n).2 (by
      have hk₁q : (1 : ℚ) ≤ (k₁ : ℚ) := by exact_mod_cast hk₁1
      have hn0 : 0 ≤ (n : ℚ) := by exact_mod_cast (Nat.zero_le n)
      dsimp [P]
      push_cast
      nlinarith : (2 * n : ℚ) ≤ (P : ℚ))
  have hQ2n : (Q : ℚ)⁻¹ ≤ (2 * n : ℚ)⁻¹ := by
    have hQq : 0 < (Q : ℚ) := by exact_mod_cast hQ
    have h2n : 0 < (2 * n : ℚ) := by positivity
    exact (inv_le_inv₀ hQq h2n).2 (by
      have hk₁q : (1 : ℚ) ≤ (k₁ : ℚ) := by exact_mod_cast hk₁1
      have hn0 : 0 ≤ (n : ℚ) := by exact_mod_cast (Nat.zero_le n)
      dsimp [Q]
      push_cast
      nlinarith : (2 * n : ℚ) ≤ (Q : ℚ))
  have hR2n : (R : ℚ)⁻¹ ≤ (2 * n : ℚ)⁻¹ := by
    have hRq : 0 < (R : ℚ) := by exact_mod_cast hR
    have h2n : 0 < (2 * n : ℚ) := by positivity
    exact (inv_le_inv₀ hRq h2n).2 (by
      have hk₂q : (1 : ℚ) ≤ (k₂ : ℚ) := by exact_mod_cast hk₂1
      have hn0 : 0 ≤ (n : ℚ) := by exact_mod_cast (Nat.zero_le n)
      dsimp [R]
      push_cast
      nlinarith : (2 * n : ℚ) ≤ (R : ℚ))
  have hS2n : (S : ℚ)⁻¹ ≤ (2 * n : ℚ)⁻¹ := by
    have hSq : 0 < (S : ℚ) := by exact_mod_cast hS
    have h2n : 0 < (2 * n : ℚ) := by positivity
    exact (inv_le_inv₀ hSq h2n).2 (by
      have hk₃q : (1 : ℚ) ≤ (k₃ : ℚ) := by exact_mod_cast hk₃1
      have hn0 : 0 ≤ (n : ℚ) := by exact_mod_cast (Nat.zero_le n)
      dsimp [S]
      push_cast
      nlinarith : (2 * n : ℚ) ≤ (S : ℚ))
  have h2 := b.property hQ hR
  have h3 := a.property hP hR
  have h4 := c.property hQ hS
  have h5 := a.property hP hS
  have hbQ : |a P| ≤ (canonical_bound a : ℚ) := abs_le_canonical_bound a P hP
  have hbR : |b R| ≤ (canonical_bound b : ℚ) := abs_le_canonical_bound b R hR
  have hbS : |c S| ≤ (canonical_bound c : ℚ) := abs_le_canonical_bound c S hS
  have hbP : |a P| ≤ (canonical_bound a : ℚ) := hbQ
  have hkx0 : 0 ≤ (canonical_bound a : ℚ) := by exact_mod_cast (Nat.zero_le _)
  have hky0 : 0 ≤ (canonical_bound b : ℚ) := by exact_mod_cast (Nat.zero_le _)
  have hkz0 : 0 ≤ (canonical_bound c : ℚ) := by exact_mod_cast (Nat.zero_le _)
  have h2i : 2 * (2 * n : ℚ)⁻¹ = (n : ℚ)⁻¹ := by
    have hnq0 : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnpos)
    field_simp [hnq0]
    try ring
  have hnq0 : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnpos)
  have hjq0 : (j : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hj)
  have hC0 : (C : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hC1))
  have hC : (C : ℚ) = (canonical_bound a : ℚ) + (canonical_bound b : ℚ) + (canonical_bound c : ℚ) := by
    dsimp [C]
    norm_num [Nat.cast_add]
  have hfinal : 4 * (C : ℚ) * (2 * n : ℚ)⁻¹ ≤ (j : ℚ)⁻¹ := by
    have hnq : 0 < (n : ℚ) := by exact_mod_cast hnpos
    have hjq : 0 < (j : ℚ) := by exact_mod_cast hj
    have hnq' : (2 * C * j : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    field_simp [hnq.ne', hjq.ne', hC0]
    nlinarith [hnq']
  have hle1 : |a P * b Q - a R * b R| ≤
      (canonical_bound a : ℚ) * ((Q : ℚ)⁻¹ + (R : ℚ)⁻¹) + (canonical_bound b : ℚ) * ((P : ℚ)⁻¹ + (R : ℚ)⁻¹) := by
    have htri : |a P * b Q - a R * b R| ≤
        |a P| * |b Q - b R| + |b R| * |a P - a R| := by
      rw [show a P * b Q - a R * b R =
          a P * (b Q - b R) + b R * (a P - a R) by ring]
      rw [← abs_mul, ← abs_mul]
      exact abs_add_le _ _
    nlinarith [htri, hbQ, hbR, h2, h3, abs_nonneg (b Q - b R), abs_nonneg (a P - a R)]
  have hle2 : |a P * c Q - a S * c S| ≤
      (canonical_bound a : ℚ) * ((Q : ℚ)⁻¹ + (S : ℚ)⁻¹) + (canonical_bound c : ℚ) * ((P : ℚ)⁻¹ + (S : ℚ)⁻¹) := by
    have htri : |a P * c Q - a S * c S| ≤
        |a P| * |c Q - c S| + |c S| * |a P - a S| := by
      rw [show a P * c Q - a S * c S =
          a P * (c Q - c S) + c S * (a P - a S) by ring]
      rw [← abs_mul, ← abs_mul]
      exact abs_add_le _ _
    nlinarith [htri, hbP, hbS, h4, h5, abs_nonneg (c Q - c S), abs_nonneg (a P - a S)]
  have h2ninv : 0 ≤ (2 * n : ℚ)⁻¹ := by positivity
  have hsum : (canonical_bound a : ℚ) * ((Q : ℚ)⁻¹ + (R : ℚ)⁻¹) + (canonical_bound b : ℚ) * ((P : ℚ)⁻¹ + (R : ℚ)⁻¹) +
      (canonical_bound a : ℚ) * ((Q : ℚ)⁻¹ + (S : ℚ)⁻¹) + (canonical_bound c : ℚ) * ((P : ℚ)⁻¹ + (S : ℚ)⁻¹) ≤
      4 * (C : ℚ) * (2 * n : ℚ)⁻¹ := by
    nlinarith [hP2n, hQ2n, hR2n, hS2n, hkx0, hky0, hkz0, hC, h2ninv]
  calc
    |mul a (add b c) n - add (mul a b) (mul a c) n|
        = |a P * (b Q + c Q) - (a R * b R + a S * c S)| := by
          simp [mul, add, P, Q, R, S, k₁, k₂, k₃]
    _ = |(a P * b Q - a R * b R) + (a P * c Q - a S * c S)| := by
          rw [show a P * (b Q + c Q) - (a R * b R + a S * c S) =
              (a P * b Q - a R * b R) + (a P * c Q - a S * c S) by ring]
    _ ≤ |a P * b Q - a R * b R| + |a P * c Q - a S * c S| := abs_add_le _ _
    _ ≤ (canonical_bound a : ℚ) * ((Q : ℚ)⁻¹ + (R : ℚ)⁻¹) + (canonical_bound b : ℚ) * ((P : ℚ)⁻¹ + (R : ℚ)⁻¹) +
        (canonical_bound a : ℚ) * ((Q : ℚ)⁻¹ + (S : ℚ)⁻¹) + (canonical_bound c : ℚ) * ((P : ℚ)⁻¹ + (S : ℚ)⁻¹) := by
          nlinarith [hle1, hle2]
    _ ≤ 4 * (C : ℚ) * (2 * n : ℚ)⁻¹ := hsum
    _ ≤ (j : ℚ)⁻¹ := hfinal

end regular_sequence

namespace regular_sequence

lemma mul_assoc_equiv (a b c : regular_sequence) :
    equivalent (mul (mul a b) c) (mul a (mul b c)) := by
  rw [equivalent_iff']
  intro j hj
  let C : ℕ := canonical_bound a * canonical_bound b + canonical_bound a * canonical_bound c +
    canonical_bound b * canonical_bound c
  have hC1 : 1 ≤ C := by
    have hab : 4 ≤ canonical_bound a * canonical_bound b := by
      exact Nat.mul_le_mul (canonical_bound_two_le a) (canonical_bound_two_le b)
    dsimp [C]
    omega
  have hCj : 0 < C * j := by positivity
  refine ⟨C * j, ?_⟩
  intro n hn
  have hnpos : 0 < n := lt_of_lt_of_le hCj hn
  have hK₁n : 1 ≤ max (canonical_bound (mul a b)) (canonical_bound c) := by
    exact le_trans (by norm_num : (1 : ℕ) ≤ 2)
      (le_trans (canonical_bound_two_le (mul a b)) (le_max_left _ _))
  have hK₂n : 1 ≤ max (canonical_bound a) (canonical_bound b) := by
    exact le_trans (by norm_num : (1 : ℕ) ≤ 2)
      (le_trans (canonical_bound_two_le a) (le_max_left _ _))
  have hK₃n : 1 ≤ max (canonical_bound a) (canonical_bound (mul b c)) := by
    exact le_trans (by norm_num : (1 : ℕ) ≤ 2)
      (le_trans (canonical_bound_two_le a) (le_max_left _ _))
  have hK₄n : 1 ≤ max (canonical_bound b) (canonical_bound c) := by
    exact le_trans (by norm_num : (1 : ℕ) ≤ 2)
      (le_trans (canonical_bound_two_le b) (le_max_left _ _))
  have h1 : 0 < 2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n := by
    have hK : 0 < max (canonical_bound (mul a b)) (canonical_bound c) := lt_of_lt_of_le zero_lt_one hK₁n
    positivity
  have h2 : 0 < 2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n) := by
    have hK : 0 < max (canonical_bound a) (canonical_bound b) := lt_of_lt_of_le zero_lt_one hK₂n
    positivity
  have h3 : 0 < 2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n := by
    have hK : 0 < max (canonical_bound a) (canonical_bound (mul b c)) := lt_of_lt_of_le zero_lt_one hK₃n
    positivity
  have h4 : 0 < 2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) := by
    have hK : 0 < max (canonical_bound b) (canonical_bound c) := lt_of_lt_of_le zero_lt_one hK₄n
    positivity
  have h2n0 : 0 < (2 * n : ℚ) := by positivity
  have h2n1 : (2 * n : ℚ) ≤ (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n : ℚ) := by
    exact_mod_cast (Nat.mul_le_mul_right n (by omega : 2 ≤ 2 * (max (canonical_bound (mul a b)) (canonical_bound c))))
  have h2n2 : (2 * n : ℚ) ≤ (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n) : ℚ) := by
    exact_mod_cast (by
      have hb1 : 2 * n ≤ 2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n := by
        exact Nat.mul_le_mul_right n (by omega : 2 ≤ 2 * (max (canonical_bound (mul a b)) (canonical_bound c)))
      have hb2 : 2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n ≤ 2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n) := by
        exact Nat.le_mul_of_pos_left (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n) (by
          have hK : 0 < max (canonical_bound a) (canonical_bound b) := lt_of_lt_of_le zero_lt_one hK₂n
          omega)
      exact le_trans hb1 hb2)
  have h2n3 : (2 * n : ℚ) ≤ (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n : ℚ) := by
    exact_mod_cast (Nat.mul_le_mul_right n (by omega : 2 ≤ 2 * (max (canonical_bound a) (canonical_bound (mul b c)))))
  have h2n4 : (2 * n : ℚ) ≤ (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) : ℚ) := by
    exact_mod_cast (by
      have hb1 : 2 * n ≤ 2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n := by
        exact Nat.mul_le_mul_right n (by omega : 2 ≤ 2 * (max (canonical_bound a) (canonical_bound (mul b c))))
      have hb2 : 2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n ≤ 2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) := by
        exact Nat.le_mul_of_pos_left (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) (by
          have hK : 0 < max (canonical_bound b) (canonical_bound c) := lt_of_lt_of_le zero_lt_one hK₄n
          omega)
      exact le_trans hb1 hb2)
  have hi1 : (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n : ℚ)⁻¹ ≤ (2 * n : ℚ)⁻¹ := by
    exact (inv_le_inv₀ (by exact_mod_cast h1) h2n0).2 h2n1
  have hi2 : (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n) : ℚ)⁻¹ ≤ (2 * n : ℚ)⁻¹ := by
    exact (inv_le_inv₀ (by exact_mod_cast h2) h2n0).2 h2n2
  have hi3 : (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n : ℚ)⁻¹ ≤ (2 * n : ℚ)⁻¹ := by
    exact (inv_le_inv₀ (by exact_mod_cast h3) h2n0).2 h2n3
  have hi4 : (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) : ℚ)⁻¹ ≤ (2 * n : ℚ)⁻¹ := by
    exact (inv_le_inv₀ (by exact_mod_cast h4) h2n0).2 h2n4
  have hreg1 := c.property h1 h4
  have hreg2 := b.property h2 h4
  have hreg3 := a.property h2 h3
  have hba2 : |a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n))| ≤ (canonical_bound a : ℚ) := abs_le_canonical_bound a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) h2
  have hbb2 : |b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n))| ≤ (canonical_bound b : ℚ) := abs_le_canonical_bound b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) h2
  have hbb4 : |b (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))| ≤ (canonical_bound b : ℚ) := abs_le_canonical_bound b (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n)) h4
  have hbc4 : |c (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))| ≤ (canonical_bound c : ℚ) := abs_le_canonical_bound c (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n)) h4
  have hkx0 : 0 ≤ (canonical_bound a : ℚ) := by exact_mod_cast (Nat.zero_le _)
  have hky0 : 0 ≤ (canonical_bound b : ℚ) := by exact_mod_cast (Nat.zero_le _)
  have hkz0 : 0 ≤ (canonical_bound c : ℚ) := by exact_mod_cast (Nat.zero_le _)
  have h2ninv : 0 ≤ (2 * n : ℚ)⁻¹ := by positivity
  have h1inv0 : 0 ≤ (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n : ℚ)⁻¹ := by positivity
  have h2inv0 : 0 ≤ (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n) : ℚ)⁻¹ := by positivity
  have h3inv0 : 0 ≤ (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n : ℚ)⁻¹ := by positivity
  have h4inv0 : 0 ≤ (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) : ℚ)⁻¹ := by positivity
  have habX : |a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n))| ≤ (canonical_bound a : ℚ) * (canonical_bound b : ℚ) := by
    rw [abs_mul]
    exact mul_le_mul hba2 hbb2
      (abs_nonneg (b (2 * (max (canonical_bound a) (canonical_bound b)) *
        (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)))) hkx0
  have hd1 : |a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n))| * |b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) - b (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))| ≤
      (canonical_bound a : ℚ) * ((2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n) : ℚ)⁻¹ + (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) : ℚ)⁻¹) := by
    exact mul_le_mul hba2 (by simpa [Nat.cast_mul] using hreg2)
      (abs_nonneg (b (2 * (max (canonical_bound a) (canonical_bound b)) *
        (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) -
        b (2 * (max (canonical_bound b) (canonical_bound c)) *
          (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n)))) hkx0
  have hd2 : |b (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))| * |a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) - a (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n)| ≤
      (canonical_bound b : ℚ) * ((2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n) : ℚ)⁻¹ + (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n : ℚ)⁻¹) := by
    exact mul_le_mul hbb4 (by simpa [Nat.cast_mul] using hreg3)
      (abs_nonneg (a (2 * (max (canonical_bound a) (canonical_bound b)) *
        (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) -
        a (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))) hky0
  have hdiff : |a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) - a (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) * b (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))| ≤
      (canonical_bound a : ℚ) * ((2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n) : ℚ)⁻¹ + (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) : ℚ)⁻¹) +
        (canonical_bound b : ℚ) * ((2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n) : ℚ)⁻¹ + (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n : ℚ)⁻¹) := by
    have htri : |a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) - a (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) * b (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))| ≤
        |a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n))| * |b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) - b (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))| + |b (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))| * |a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) - a (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n)| := by
      rw [show a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) - a (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) * b (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n)) =
          a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * (b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) - b (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))) + b (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n)) * (a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) - a (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n)) by ring]
      rw [← abs_mul, ← abs_mul]
      exact abs_add_le _ _
    nlinarith [htri, hd1, hd2]
  have hC0 : (C : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hC1))
  have hnq0 : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnpos)
  have hjq0 : (j : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hj)
  have hC : (C : ℚ) = (canonical_bound a : ℚ) * (canonical_bound b : ℚ) +
      (canonical_bound a : ℚ) * (canonical_bound c : ℚ) +
      (canonical_bound b : ℚ) * (canonical_bound c : ℚ) := by
    dsimp [C]
    norm_num [Nat.cast_add, Nat.cast_mul]
  have hfinal : 2 * (C : ℚ) * (2 * n : ℚ)⁻¹ ≤ (j : ℚ)⁻¹ := by
    have hnq : 0 < (n : ℚ) := by exact_mod_cast hnpos
    have hjq : 0 < (j : ℚ) := by exact_mod_cast hj
    have hnq' : (C * j : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    field_simp [hnq.ne', hjq.ne', hC0]
    nlinarith [hnq']
  have hb1a : |a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n))| * |c (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n) - c (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))| ≤
      (canonical_bound a : ℚ) * (canonical_bound b : ℚ) * ((2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n : ℚ)⁻¹ + (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) : ℚ)⁻¹) := by
    exact mul_le_mul habX (by simpa [Nat.cast_mul] using hreg1)
      (abs_nonneg (c (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n) -
        c (2 * (max (canonical_bound b) (canonical_bound c)) *
          (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))))
      (mul_nonneg hkx0 hky0)
  have hb1b : (canonical_bound a : ℚ) * (canonical_bound b : ℚ) * ((2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n : ℚ)⁻¹ + (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) : ℚ)⁻¹) ≤
      (canonical_bound a : ℚ) * (canonical_bound b : ℚ) * (2 * (2 * n : ℚ)⁻¹) := by
    have hsum : (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n : ℚ)⁻¹ +
        (2 * (max (canonical_bound b) (canonical_bound c)) *
          (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) : ℚ)⁻¹ ≤
        2 * (2 * n : ℚ)⁻¹ := by linarith [hi1, hi4]
    exact mul_le_mul_of_nonneg_left hsum (mul_nonneg hkx0 hky0)
  have hb1 : |a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n))| * |c (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n) - c (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))| ≤
      (canonical_bound a : ℚ) * (canonical_bound b : ℚ) * (2 * (2 * n : ℚ)⁻¹) := by
    exact le_trans hb1a hb1b
  have hb2 : |a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) - a (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) * b (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))| * |c (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))| ≤
      ((canonical_bound a : ℚ) * 2 * (2 * n : ℚ)⁻¹ +
        (canonical_bound b : ℚ) * 2 * (2 * n : ℚ)⁻¹) * (canonical_bound c : ℚ) := by
    have hs24 : (2 * (max (canonical_bound a) (canonical_bound b)) *
          (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n) : ℚ)⁻¹ +
        (2 * (max (canonical_bound b) (canonical_bound c)) *
          (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) : ℚ)⁻¹ ≤
        2 * (2 * n : ℚ)⁻¹ := by linarith [hi2, hi4]
    have hs23 : (2 * (max (canonical_bound a) (canonical_bound b)) *
          (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n) : ℚ)⁻¹ +
        (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n : ℚ)⁻¹ ≤
        2 * (2 * n : ℚ)⁻¹ := by linarith [hi2, hi3]
    have hdiff' : |a (2 * (max (canonical_bound a) (canonical_bound b)) *
          (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) *
        b (2 * (max (canonical_bound a) (canonical_bound b)) *
          (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) -
        a (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) *
        b (2 * (max (canonical_bound b) (canonical_bound c)) *
          (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))| ≤
        (canonical_bound a : ℚ) * 2 * (2 * n : ℚ)⁻¹ +
          (canonical_bound b : ℚ) * 2 * (2 * n : ℚ)⁻¹ := by
      simpa [mul_assoc] using le_trans hdiff (add_le_add
        (mul_le_mul_of_nonneg_left hs24 hkx0)
        (mul_le_mul_of_nonneg_left hs23 hky0))
    exact mul_le_mul hdiff' hbc4
      (abs_nonneg (c (2 * (max (canonical_bound b) (canonical_bound c)) *
        (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))))
      (by positivity)
  have hb : |a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n))| * |c (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n) - c (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))| + |a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) - a (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) * b (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))| * |c (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))| ≤
      2 * (C : ℚ) * (2 * n : ℚ)⁻¹ := by
    calc
      _ ≤ (canonical_bound a : ℚ) * (canonical_bound b : ℚ) *
            (2 * (2 * n : ℚ)⁻¹) +
          ((canonical_bound a : ℚ) * 2 * (2 * n : ℚ)⁻¹ +
            (canonical_bound b : ℚ) * 2 * (2 * n : ℚ)⁻¹) *
              (canonical_bound c : ℚ) := add_le_add hb1 hb2
      _ = 2 * (C : ℚ) * (2 * n : ℚ)⁻¹ := by rw [hC]; ring
  calc
    |mul (mul a b) c n - mul a (mul b c) n|
        = |a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * c (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n) - a (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) * b (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n)) * c (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))| := by
          simp only [mul]
          apply congrArg abs
          ring
    _ = |a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * (c (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n) - c (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))) + (a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) - a (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) * b (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))) * c (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))| := by
          rw [show a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * c (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n) - a (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) * b (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n)) * c (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n)) =
              a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * (c (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n) - c (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))) + (a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) - a (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) * b (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))) * c (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n)) by ring]
    _ ≤ |a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * (c (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n) - c (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n)))| + |(a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) - a (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) * b (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))) * c (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))| := abs_add_le _ _
    _ ≤ |a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n))| * |c (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n) - c (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))| + |a (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) * b (2 * (max (canonical_bound a) (canonical_bound b)) * (2 * (max (canonical_bound (mul a b)) (canonical_bound c)) * n)) - a (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n) * b (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))| * |c (2 * (max (canonical_bound b) (canonical_bound c)) * (2 * (max (canonical_bound a) (canonical_bound (mul b c))) * n))| := by
          rw [← abs_mul, ← abs_mul]
    _ ≤ 2 * (C : ℚ) * (2 * n : ℚ)⁻¹ := hb
    _ ≤ (j : ℚ)⁻¹ := hfinal

end regular_sequence

namespace real

/-! ## Ring laws on the quotient -/

theorem add_assoc : ∀ x y z : real, (x + y) + z = x + (y + z) := by
  intro x y z
  refine Quotient.inductionOn₃ x y z ?_
  intro a b c
  exact Quotient.sound (regular_sequence.add_assoc_equiv a b c)

theorem add_comm : ∀ x y : real, x + y = y + x := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  exact Quotient.sound (regular_sequence.add_comm_equiv a b)

theorem zero_add : ∀ x : real, 0 + x = x := by
  intro x
  refine Quotient.inductionOn x ?_
  intro a
  exact Quotient.sound (regular_sequence.zero_add_equiv a)

theorem add_zero : ∀ x : real, x + 0 = x := by
  intro x
  refine Quotient.inductionOn x ?_
  intro a
  exact Quotient.sound (regular_sequence.add_zero_equiv a)

theorem neg_add_cancel : ∀ x : real, -x + x = 0 := by
  intro x
  refine Quotient.inductionOn x ?_
  intro a
  exact Quotient.sound (regular_sequence.neg_add_cancel_equiv a)

instance : Sub real := ⟨fun x y => x + -y⟩

theorem sub_eq_add_neg (x y : real) : x - y = x + -y := rfl

theorem mul_assoc : ∀ x y z : real, (x * y) * z = x * (y * z) := by
  intro x y z
  refine Quotient.inductionOn₃ x y z ?_
  intro a b c
  exact Quotient.sound (regular_sequence.mul_assoc_equiv a b c)

theorem mul_comm : ∀ x y : real, x * y = y * x := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  exact Quotient.sound (regular_sequence.mul_comm_equiv a b)

theorem one_mul : ∀ x : real, 1 * x = x := by
  intro x
  refine Quotient.inductionOn x ?_
  intro a
  exact Quotient.sound (regular_sequence.one_mul_equiv a)

theorem mul_one : ∀ x : real, x * 1 = x := by
  intro x
  refine Quotient.inductionOn x ?_
  intro a
  exact Quotient.sound (regular_sequence.mul_one_equiv a)

theorem zero_mul : ∀ x : real, 0 * x = 0 := by
  intro x
  refine Quotient.inductionOn x ?_
  intro a
  exact Quotient.sound (regular_sequence.zero_mul_equiv a)

theorem mul_zero : ∀ x : real, x * 0 = 0 := by
  intro x
  refine Quotient.inductionOn x ?_
  intro a
  exact Quotient.sound (regular_sequence.mul_zero_equiv a)

theorem mul_add : ∀ x y z : real, x * (y + z) = x * y + x * z := by
  intro x y z
  refine Quotient.inductionOn₃ x y z ?_
  intro a b c
  exact Quotient.sound (regular_sequence.mul_add_equiv a b c)

theorem add_mul (x y z : real) : (x + y) * z = x * z + y * z := by
  rw [mul_comm (x + y) z, mul_add z x y, mul_comm z x, mul_comm z y]

instance : AddCommGroup real :=
  { zero := 0
    add := (· + ·)
    neg := Neg.neg
    sub := (· - ·)
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := add_assoc
    add_comm := add_comm
    zero_add := zero_add
    add_zero := add_zero
    neg_add_cancel := neg_add_cancel
    sub_eq_add_neg := sub_eq_add_neg }

instance : CommSemiring real :=
  { zero := 0
    add := (· + ·)
    one := 1
    mul := (· * ·)
    nsmul := nsmulRec
    add_assoc := add_assoc
    add_comm := add_comm
    zero_add := zero_add
    add_zero := add_zero
    mul_assoc := mul_assoc
    mul_comm := mul_comm
    one_mul := one_mul
    mul_one := mul_one
    zero_mul := zero_mul
    mul_zero := mul_zero
    left_distrib := mul_add
    right_distrib := add_mul }

instance : CommRing real :=
  { zero := 0
    add := (· + ·)
    one := 1
    mul := (· * ·)
    neg := Neg.neg
    sub := (· - ·)
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := add_assoc
    add_comm := add_comm
    zero_add := zero_add
    add_zero := add_zero
    neg_add_cancel := neg_add_cancel
    sub_eq_add_neg := sub_eq_add_neg
    mul_assoc := mul_assoc
    mul_comm := mul_comm
    one_mul := one_mul
    mul_one := mul_one
    zero_mul := zero_mul
    mul_zero := mul_zero
    left_distrib := mul_add
    right_distrib := add_mul }

end real

namespace regular_sequence

/-! ## Constructive reciprocals from apartness witnesses -/

/-- The least index carried by an apartness witness.  `Nat.find` is
constructive here because the predicate on naturals is decidable. -/
private def witnessIndex (a : regular_sequence)
    (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ)⁻¹ < |a n|) : ℕ :=
  Nat.find h

private lemma witnessIndex_spec (a : regular_sequence)
    (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ)⁻¹ < |a n|) :
    0 < witnessIndex a h ∧
      ((witnessIndex a h : ℕ) : ℚ)⁻¹ < |a (witnessIndex a h)| :=
  Nat.find_spec h

/-- The positive gap between a witnessed value and its regularity error. -/
private def witnessGap (a : regular_sequence)
    (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ)⁻¹ < |a n|) : ℚ :=
  |a (witnessIndex a h)| - ((witnessIndex a h : ℕ) : ℚ)⁻¹

private lemma witnessGap_pos (a : regular_sequence)
    (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ)⁻¹ < |a n|) :
    0 < witnessGap a h := by
  exact sub_pos.mpr (witnessIndex_spec a h).2

/-- Starting index after which `a` is bounded away from zero. -/
private def inverseStart (a : regular_sequence)
    (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ)⁻¹ < |a n|) : ℕ :=
  max (witnessIndex a h) (Nat.ceil ((2 : ℚ) / witnessGap a h))

/-- Dilation large enough to turn the reciprocal into a regular sequence. -/
private def inverseScale (a : regular_sequence)
    (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ)⁻¹ < |a n|) : ℕ :=
  Nat.ceil (((2 : ℚ) / witnessGap a h) ^ 2)

private lemma inverseStart_pos (a : regular_sequence)
    (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ)⁻¹ < |a n|) :
    0 < inverseStart a h := by
  exact lt_of_lt_of_le (witnessIndex_spec a h).1 (le_max_left _ _)

private lemma inverseScale_pos (a : regular_sequence)
    (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ)⁻¹ < |a n|) :
    0 < inverseScale a h := by
  apply (Nat.ceil_pos).2
  have hc := witnessGap_pos a h
  positivity

/-- Every sample at or after `inverseStart` has absolute value at least half
of the witnessed gap. -/
private lemma abs_sample_lower_bound (a : regular_sequence)
    (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ)⁻¹ < |a n|)
    (t : ℕ) (ht : inverseStart a h ≤ t) :
    witnessGap a h / 2 ≤ |a t| := by
  let n₀ := witnessIndex a h
  let c := witnessGap a h
  have hn₀ := witnessIndex_spec a h
  have hn₀pos : 0 < n₀ := by simpa [n₀] using hn₀.1
  have hc : 0 < c := by simpa [c] using witnessGap_pos a h
  have hn₀M : n₀ ≤ inverseStart a h := by
    dsimp [inverseStart, n₀]
    exact le_max_left _ _
  have htpos : 0 < t := lt_of_lt_of_le hn₀pos (le_trans hn₀M ht)
  have hreg := a.property hn₀pos htpos
  have htri : |a n₀| - |a t| ≤ |a n₀ - a t| :=
    abs_sub_abs_le_abs_sub (a n₀) (a t)
  have hdiff : |a n₀| - |a t| ≤ (n₀ : ℚ)⁻¹ + (t : ℚ)⁻¹ :=
    le_trans htri hreg
  have hceilNat : Nat.ceil ((2 : ℚ) / c) ≤ inverseStart a h := by
    dsimp [inverseStart]
    simp [c]
  have hceilCast : (Nat.ceil ((2 : ℚ) / c) : ℚ) ≤ (t : ℚ) := by
    exact_mod_cast (le_trans hceilNat ht)
  have htwo_over_c : (2 : ℚ) / c ≤ (t : ℚ) :=
    le_trans (Nat.le_ceil ((2 : ℚ) / c)) hceilCast
  have htq : 0 < (t : ℚ) := by exact_mod_cast htpos
  have htwo : (2 : ℚ) ≤ (t : ℚ) * c :=
    (div_le_iff₀ hc).1 htwo_over_c
  have hmul := mul_le_mul_of_nonneg_left htwo (le_of_lt (inv_pos.mpr htq))
  have hcancel : (t : ℚ)⁻¹ * ((t : ℚ) * c) = c := by
    field_simp [htq.ne']
  have htinv : (t : ℚ)⁻¹ ≤ c / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 2)).2
    calc
      (t : ℚ)⁻¹ * 2 ≤ (t : ℚ)⁻¹ * ((t : ℚ) * c) := hmul
      _ = c := hcancel
  have hcdef : c = |a n₀| - (n₀ : ℚ)⁻¹ := by
    rfl
  change c / 2 ≤ |a t|
  nlinarith [hdiff, htinv, hcdef]

/-- Reciproc of a regular sequence given an apartness witness. -/
def inv_of_witness (a : regular_sequence)
    (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ)⁻¹ < |a n|) : regular_sequence :=
  { val := fun n => (a (inverseStart a h + inverseScale a h * n))⁻¹
    property := by
      intro m n hm hn
      let M := inverseStart a h
      let K := inverseScale a h
      let c := witnessGap a h
      let t₁ := M + K * m
      let t₂ := M + K * n
      have hc : 0 < c := by simpa [c] using witnessGap_pos a h
      have hMpos : 0 < M := by simpa [M] using inverseStart_pos a h
      have hKpos : 0 < K := by simpa [K] using inverseScale_pos a h
      have ht₁pos : 0 < t₁ := by dsimp [t₁]; omega
      have ht₂pos : 0 < t₂ := by dsimp [t₂]; omega
      have hMt₁ : inverseStart a h ≤ t₁ := by dsimp [t₁, M]; omega
      have hMt₂ : inverseStart a h ≤ t₂ := by dsimp [t₂, M]; omega
      have hlow₁ : c / 2 ≤ |a t₁| := by
        simpa [c] using abs_sample_lower_bound a h t₁ hMt₁
      have hlow₂ : c / 2 ≤ |a t₂| := by
        simpa [c] using abs_sample_lower_bound a h t₂ hMt₂
      have hhalfpos : 0 < c / 2 := by positivity
      have habs₁pos : 0 < |a t₁| := lt_of_lt_of_le hhalfpos hlow₁
      have habs₂pos : 0 < |a t₂| := lt_of_lt_of_le hhalfpos hlow₂
      have ha₁ne : a t₁ ≠ 0 := (abs_pos.mp habs₁pos)
      have ha₂ne : a t₂ ≠ 0 := (abs_pos.mp habs₂pos)
      have hreg : |a t₁ - a t₂| ≤ (t₁ : ℚ)⁻¹ + (t₂ : ℚ)⁻¹ :=
        a.property ht₁pos ht₂pos
      have hS0 : 0 ≤ ((2 : ℚ) / c) ^ 2 := sq_nonneg _
      have hSK : ((2 : ℚ) / c) ^ 2 ≤ (K : ℚ) := by
        dsimp [K, inverseScale]
        simpa [c] using Nat.le_ceil (((2 : ℚ) / witnessGap a h) ^ 2)
      have hKmpos : 0 < K * m := Nat.mul_pos hKpos hm
      have hKnpos : 0 < K * n := Nat.mul_pos hKpos hn
      have hKmle : (K * m : ℚ) ≤ (t₁ : ℚ) := by
        exact_mod_cast (by dsimp [t₁]; omega : K * m ≤ t₁)
      have hKnle : (K * n : ℚ) ≤ (t₂ : ℚ) := by
        exact_mod_cast (by dsimp [t₂]; omega : K * n ≤ t₂)
      have ht₁inv : (t₁ : ℚ)⁻¹ ≤ (K * m : ℚ)⁻¹ := by
        exact (inv_le_inv₀ (by exact_mod_cast ht₁pos) (by exact_mod_cast hKmpos)).2 hKmle
      have ht₂inv : (t₂ : ℚ)⁻¹ ≤ (K * n : ℚ)⁻¹ := by
        exact (inv_le_inv₀ (by exact_mod_cast ht₂pos) (by exact_mod_cast hKnpos)).2 hKnle
      have hKq0 : (K : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hKpos)
      have hmq0 : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
      have hnq0 : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      have hscale_m : (K * m : ℚ)⁻¹ * (((2 : ℚ) / c) ^ 2) ≤ (m : ℚ)⁻¹ := by
        calc
          (K * m : ℚ)⁻¹ * (((2 : ℚ) / c) ^ 2)
              ≤ (K * m : ℚ)⁻¹ * (K : ℚ) :=
                mul_le_mul_of_nonneg_left hSK (by positivity)
          _ = (m : ℚ)⁻¹ := by
            field_simp [hKq0, hmq0]
      have hscale_n : (K * n : ℚ)⁻¹ * (((2 : ℚ) / c) ^ 2) ≤ (n : ℚ)⁻¹ := by
        calc
          (K * n : ℚ)⁻¹ * (((2 : ℚ) / c) ^ 2)
              ≤ (K * n : ℚ)⁻¹ * (K : ℚ) :=
                mul_le_mul_of_nonneg_left hSK (by positivity)
          _ = (n : ℚ)⁻¹ := by
            field_simp [hKq0, hnq0]
      have ht₁scale : (t₁ : ℚ)⁻¹ * (((2 : ℚ) / c) ^ 2) ≤ (m : ℚ)⁻¹ :=
        le_trans (mul_le_mul_of_nonneg_right ht₁inv hS0) hscale_m
      have ht₂scale : (t₂ : ℚ)⁻¹ * (((2 : ℚ) / c) ^ 2) ≤ (n : ℚ)⁻¹ :=
        le_trans (mul_le_mul_of_nonneg_right ht₂inv hS0) hscale_n
      have hindices : ((t₁ : ℚ)⁻¹ + (t₂ : ℚ)⁻¹) * (((2 : ℚ) / c) ^ 2) ≤
          (m : ℚ)⁻¹ + (n : ℚ)⁻¹ := by
        calc
          ((t₁ : ℚ)⁻¹ + (t₂ : ℚ)⁻¹) * (((2 : ℚ) / c) ^ 2) =
              (t₁ : ℚ)⁻¹ * (((2 : ℚ) / c) ^ 2) +
                (t₂ : ℚ)⁻¹ * (((2 : ℚ) / c) ^ 2) := by ring
          _ ≤ (m : ℚ)⁻¹ + (n : ℚ)⁻¹ := add_le_add ht₁scale ht₂scale
      have hdensq : (c / 2) ^ 2 ≤ |a t₁| * |a t₂| := by
        have := mul_le_mul hlow₁ hlow₂ (le_of_lt hhalfpos) (abs_nonneg (a t₁))
        nlinarith [this]
      have hdpos : 0 < |a t₁| * |a t₂| := mul_pos habs₁pos habs₂pos
      have hsquarepos : 0 < (c / 2) ^ 2 := sq_pos_of_pos hhalfpos
      have hdeninv : (|a t₁| * |a t₂|)⁻¹ ≤ ((c / 2) ^ 2)⁻¹ :=
        (inv_le_inv₀ hdpos hsquarepos).2 hdensq
      have hsquare_inv : ((c / 2) ^ 2)⁻¹ = ((2 : ℚ) / c) ^ 2 := by
        field_simp [hc.ne']
      have hdeninv' : (|a t₁| * |a t₂|)⁻¹ ≤ ((2 : ℚ) / c) ^ 2 := by
        rw [← hsquare_inv]
        exact hdeninv
      have hinv_sub : (a t₁)⁻¹ - (a t₂)⁻¹ = (a t₂ - a t₁) / (a t₁ * a t₂) := by
        field_simp [ha₁ne, ha₂ne]
      calc
        |(a t₁)⁻¹ - (a t₂)⁻¹|
            = |a t₁ - a t₂| * (|a t₁| * |a t₂|)⁻¹ := by
              rw [hinv_sub, abs_div, abs_mul, abs_sub_comm, div_eq_mul_inv]
        _ ≤ |a t₁ - a t₂| * (((2 : ℚ) / c) ^ 2) :=
              mul_le_mul_of_nonneg_left hdeninv' (abs_nonneg _)
        _ ≤ ((t₁ : ℚ)⁻¹ + (t₂ : ℚ)⁻¹) * (((2 : ℚ) / c) ^ 2) :=
              mul_le_mul_of_nonneg_right hreg hS0
        _ ≤ (m : ℚ)⁻¹ + (n : ℚ)⁻¹ := hindices }

/-- The reciprocal built from an apartness witness is a multiplicative
inverse, up to regular-sequence equivalence. -/
theorem mul_inv_cancel_of_witness (a : regular_sequence)
    (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ)⁻¹ < |a n|) :
    equivalent (mul (inv_of_witness a h) a) 1 := by
  rw [equivalent_iff']
  intro j hj
  let b := inv_of_witness a h
  let M := inverseStart a h
  let K := inverseScale a h
  let c := witnessGap a h
  let k := max (canonical_bound b) (canonical_bound a)
  let D := Nat.ceil ((2 : ℚ) / c) + 1
  have hc : 0 < c := by simpa [c] using witnessGap_pos a h
  have hKpos : 0 < K := by simpa [K] using inverseScale_pos a h
  have hk1 : 1 ≤ k := by
    have h2 : 2 ≤ k := by
      dsimp [k]
      exact le_trans (canonical_bound_two_le b) (le_max_left _ _)
    omega
  have hDpos : 0 < D := by dsimp [D]; omega
  refine ⟨D * j, ?_⟩
  intro n hn
  have hDjpos : 0 < D * j := Nat.mul_pos hDpos hj
  have hnpos : 0 < n := lt_of_lt_of_le hDjpos hn
  let s := 2 * k * n
  let t := M + K * s
  have hspos : 0 < s := by dsimp [s]; positivity
  have htpos : 0 < t := by dsimp [t, M]; have := inverseStart_pos a h; omega
  have hMt : inverseStart a h ≤ t := by dsimp [t, M]; omega
  have hlow : c / 2 ≤ |a t| := by
    simpa [c] using abs_sample_lower_bound a h t hMt
  have hhalfpos : 0 < c / 2 := by positivity
  have habspos : 0 < |a t| := lt_of_lt_of_le hhalfpos hlow
  have hatne : a t ≠ 0 := abs_pos.mp habspos
  have hreg : |a s - a t| ≤ (s : ℚ)⁻¹ + (t : ℚ)⁻¹ :=
    a.property hspos htpos
  have hst : s ≤ t := by
    change s ≤ M + K * s
    exact le_trans (Nat.le_mul_of_pos_left s hKpos) (Nat.le_add_left (K * s) M)
  have htinv : (t : ℚ)⁻¹ ≤ (s : ℚ)⁻¹ := by
    exact (inv_le_inv₀ (by exact_mod_cast htpos) (by exact_mod_cast hspos)).2
      (by exact_mod_cast hst : (s : ℚ) ≤ (t : ℚ))
  have hsum : (s : ℚ)⁻¹ + (t : ℚ)⁻¹ ≤ 2 * (s : ℚ)⁻¹ := by
    linarith
  have habsinv : |a t|⁻¹ ≤ (2 : ℚ) / c := by
    have hi : |a t|⁻¹ ≤ (c / 2)⁻¹ :=
      (inv_le_inv₀ habspos hhalfpos).2 hlow
    have heq : (c / 2)⁻¹ = (2 : ℚ) / c := by
      field_simp [hc.ne']
    simpa [heq] using hi
  have hsn : (2 * n : ℕ) ≤ s := by
    dsimp [s]
    exact Nat.mul_le_mul_right n (by omega : 2 ≤ 2 * k)
  have hsinv : (s : ℚ)⁻¹ ≤ (2 * n : ℚ)⁻¹ := by
    exact (inv_le_inv₀ (by exact_mod_cast hspos) (by positivity : (0 : ℚ) < 2 * n)).2
      (by exact_mod_cast hsn : (2 * n : ℚ) ≤ (s : ℚ))
  have hnq0 : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnpos)
  have herr_index : (2 * (s : ℚ)⁻¹) * ((2 : ℚ) / c) ≤
      ((2 : ℚ) / c) * (n : ℚ)⁻¹ := by
    calc
      (2 * (s : ℚ)⁻¹) * ((2 : ℚ) / c)
          ≤ (2 * (2 * n : ℚ)⁻¹) * ((2 : ℚ) / c) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsinv (by norm_num)) (le_of_lt (div_pos (by norm_num) hc))
      _ = ((2 : ℚ) / c) * (n : ℚ)⁻¹ := by
            field_simp [hc.ne', hnq0]
  have hceilD : (2 : ℚ) / c ≤ (D : ℚ) := by
    have hceil : (2 : ℚ) / c ≤ (Nat.ceil ((2 : ℚ) / c) : ℚ) :=
      Nat.le_ceil ((2 : ℚ) / c)
    have hcast : (Nat.ceil ((2 : ℚ) / c) : ℚ) ≤ (D : ℚ) := by
      exact_mod_cast (by dsimp [D]; omega : Nat.ceil ((2 : ℚ) / c) ≤ D)
    exact le_trans hceil hcast
  have hbase : ((2 : ℚ) / c) * (j : ℚ) ≤ (n : ℚ) := by
    have hjq0' : 0 ≤ (j : ℚ) := by positivity
    have hmulD := mul_le_mul_of_nonneg_right hceilD hjq0'
    have hcastn : (D : ℚ) * (j : ℚ) ≤ (n : ℚ) := by
      have hcastraw : ((D * j : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      simpa [Nat.cast_mul] using hcastraw
    exact le_trans hmulD hcastn
  have hjq : 0 < (j : ℚ) := by exact_mod_cast hj
  have hnq : 0 < (n : ℚ) := by exact_mod_cast hnpos
  have hlast : ((2 : ℚ) / c) * (n : ℚ)⁻¹ ≤ (j : ℚ)⁻¹ := by
    rw [inv_eq_one_div (j : ℚ)]
    apply (le_div_iff₀ hjq).2
    have hquot : (((2 : ℚ) / c) * (j : ℚ)) / (n : ℚ) ≤ 1 :=
      (div_le_iff₀ hnq).2 (by simpa using hbase)
    calc
      ((2 : ℚ) / c) * (n : ℚ)⁻¹ * (j : ℚ) =
          (((2 : ℚ) / c) * (j : ℚ)) / (n : ℚ) := by
            field_simp [hnq.ne']
      _ ≤ 1 := hquot
  have hid : (a t)⁻¹ * a s - 1 = (a s - a t) / a t := by
    field_simp [hatne]
  change |(a t)⁻¹ * a s - (1 : ℚ)| ≤ (j : ℚ)⁻¹
  calc
    |(a t)⁻¹ * a s - (1 : ℚ)| = |a s - a t| * |a t|⁻¹ := by
      rw [hid, abs_div, div_eq_mul_inv]
    _ ≤ |a s - a t| * ((2 : ℚ) / c) :=
      mul_le_mul_of_nonneg_left habsinv (abs_nonneg _)
    _ ≤ ((s : ℚ)⁻¹ + (t : ℚ)⁻¹) * ((2 : ℚ) / c) :=
      mul_le_mul_of_nonneg_right hreg (le_of_lt (div_pos (by norm_num) hc))
    _ ≤ (2 * (s : ℚ)⁻¹) * ((2 : ℚ) / c) :=
      mul_le_mul_of_nonneg_right hsum (le_of_lt (div_pos (by norm_num) hc))
    _ ≤ ((2 : ℚ) / c) * (n : ℚ)⁻¹ := herr_index
    _ ≤ (j : ℚ)⁻¹ := hlast

end regular_sequence

namespace real

/-- The constructive reals are nontrivial. -/
theorem zero_ne_one : (0 : real) ≠ 1 := by
  intro h
  have heq : regular_sequence.equivalent (regular_sequence.const 0)
      (regular_sequence.const 1) := Quotient.exact h
  have h3 := heq (by norm_num : 0 < (3 : ℕ))
  change |(0 : ℚ) - 1| ≤ 2 * (3 : ℚ)⁻¹ at h3
  norm_num at h3

end real
end ConstructiveAnalysis
