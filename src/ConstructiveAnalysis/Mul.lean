import ConstructiveAnalysis.RegularSequence
import ConstructiveAnalysis.Reals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

set_option maxHeartbeats 1000000

/-!
# Multiplication of regular sequences and reals

Every term of a regular sequence is bounded by `canonical_bound`; the product
of two regular sequences samples at `2 * k * n` where `k` is the maximum of
the canonical bounds, which keeps the difference controlled.
-/

namespace ConstructiveAnalysis
namespace regular_sequence

/-- A natural bound for the terms of a regular sequence: `|x n| ≤ canonical_bound x`. -/
def canonical_bound (x : regular_sequence) : ℕ :=
  Nat.ceil |x 1| + 2

lemma canonical_bound_two_le (x : regular_sequence) : 2 ≤ canonical_bound x := by
  dsimp [canonical_bound]
  omega

lemma canonical_bound_pos (x : regular_sequence) : 0 < canonical_bound x :=
  lt_of_lt_of_le zero_lt_two (canonical_bound_two_le x)

/-- The terms of a regular sequence are bounded by `canonical_bound`. -/
lemma abs_le_canonical_bound (x : regular_sequence) (n : ℕ) (hn : 0 < n) :
    |x n| ≤ (canonical_bound x : ℚ) := by
  have h1 : |x n| = |x n - x 1 + x 1| := by
    rw [show x n - x 1 + x 1 = x n by ring]
  rw [h1]
  have hreg := x.property hn (by norm_num : 0 < (1 : ℕ))
  have hnin : (n : ℚ)⁻¹ ≤ 1 := by
    have hnq : 0 < (n : ℚ) := by exact_mod_cast hn
    have hle := (inv_le_inv₀ hnq (by norm_num : 0 < (1 : ℚ))).2
      (by exact_mod_cast (Nat.succ_le_of_lt hn) : (1 : ℚ) ≤ (n : ℚ))
    simpa using hle
  calc
    |x n - x 1 + x 1| ≤ |x n - x 1| + |x 1| := abs_add_le _ _
    _ ≤ ((n : ℚ)⁻¹ + (1 : ℚ)⁻¹) + |x 1| := by nlinarith [hreg]
    _ ≤ 1 + 1 + |x 1| := by nlinarith [hnin]
    _ ≤ (canonical_bound x : ℚ) := by
      have hceil := Nat.le_ceil (|x 1|)
      change 1 + 1 + |x 1| ≤ ↑(Nat.ceil |x 1| + 2)
      push_cast
      nlinarith [hceil]

/-- Product of two regular sequences, sampled at `2 * k * n` where `k` is the
maximum of the canonical bounds. -/
def mul (x y : regular_sequence) : regular_sequence :=
  { val := let k := max (canonical_bound x) (canonical_bound y)
           fun n => x (2 * k * n) * y (2 * k * n),
    property := by
      intro m n hm hn
      let kx := canonical_bound x
      let ky := canonical_bound y
      let k := max kx ky
      have k_pos : 0 < k := by
        dsimp [k]
        exact lt_max_iff.2 (Or.inl (canonical_bound_pos x))
      have kx_le_k : kx ≤ k := by dsimp [k]; exact le_max_left kx ky
      have ky_le_k : ky ≤ k := by dsimp [k]; exact le_max_right kx ky
      have two_k_m_pos : 0 < 2 * k * m := by positivity
      have two_k_n_pos : 0 < 2 * k * n := by positivity
      have hx := abs_le_canonical_bound x (2 * k * m) two_k_m_pos
      have hy := abs_le_canonical_bound y (2 * k * n) two_k_n_pos
      have x_prop := x.property two_k_m_pos two_k_n_pos
      have y_prop := y.property two_k_m_pos two_k_n_pos
      have hkx0 : 0 ≤ (canonical_bound x : ℚ) := by exact_mod_cast (Nat.zero_le _)
      have hky0 : 0 ≤ (canonical_bound y : ℚ) := by exact_mod_cast (Nat.zero_le _)
      have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt k_pos)
      have hmq0 : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
      have hnq0 : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      calc
        |x (2 * k * m) * y (2 * k * m) - x (2 * k * n) * y (2 * k * n)|
            = |x (2 * k * m) * (y (2 * k * m) - y (2 * k * n)) +
                y (2 * k * n) * (x (2 * k * m) - x (2 * k * n))| := by
              rw [show x (2 * k * m) * y (2 * k * m) - x (2 * k * n) * y (2 * k * n) =
                  x (2 * k * m) * (y (2 * k * m) - y (2 * k * n)) +
                  y (2 * k * n) * (x (2 * k * m) - x (2 * k * n)) by ring]
        _ ≤ |x (2 * k * m) * (y (2 * k * m) - y (2 * k * n))| +
            |y (2 * k * n) * (x (2 * k * m) - x (2 * k * n))| := abs_add_le _ _
        _ ≤ |x (2 * k * m)| * |y (2 * k * m) - y (2 * k * n)| +
            |y (2 * k * n)| * |x (2 * k * m) - x (2 * k * n)| := by
              rw [abs_mul, abs_mul]
        _ ≤ (canonical_bound x : ℚ) * |y (2 * k * m) - y (2 * k * n)| +
            (canonical_bound y : ℚ) * |x (2 * k * m) - x (2 * k * n)| := by
              nlinarith [hx, hy, abs_nonneg (y (2 * k * m) - y (2 * k * n)),
                abs_nonneg (x (2 * k * m) - x (2 * k * n))]
        _ ≤ (k : ℚ) * ((↑(2 * k * m) : ℚ)⁻¹ + (↑(2 * k * n) : ℚ)⁻¹) +
            (k : ℚ) * ((↑(2 * k * m) : ℚ)⁻¹ + (↑(2 * k * n) : ℚ)⁻¹) := by
              have hkxk : (canonical_bound x : ℚ) ≤ (k : ℚ) := by exact_mod_cast kx_le_k
              have hkyk : (canonical_bound y : ℚ) ≤ (k : ℚ) := by exact_mod_cast ky_le_k
              nlinarith [x_prop, y_prop, hkxk, hkyk, hkx0, hky0,
                abs_nonneg (y (2 * k * m) - y (2 * k * n)),
                abs_nonneg (x (2 * k * m) - x (2 * k * n))]
        _ = (m : ℚ)⁻¹ + (n : ℚ)⁻¹ := by
              push_cast
              field_simp [hk0, hmq0, hnq0]
              ring }

instance : Mul regular_sequence := ⟨mul⟩

end regular_sequence

namespace real

/-- Multiplication of reals, well-defined on regular sequences. -/
def mul : real → real → real :=
  Quotient.lift₂ (fun x y => (⟦regular_sequence.mul x y⟧ : real)) (by
    intro a₁ b₁ a₂ b₂ ha₁a₂ hb₁b₂
    rw [Quotient.eq]
    change regular_sequence.equivalent (regular_sequence.mul a₁ b₁)
      (regular_sequence.mul a₂ b₂)
    rw [regular_sequence.equivalent_iff']
    intro j hj
    let K : ℕ := regular_sequence.canonical_bound a₁ + regular_sequence.canonical_bound b₂
    have hK1 : 1 ≤ K := by
      have h₁ := regular_sequence.canonical_bound_two_le a₁
      have h₂ := regular_sequence.canonical_bound_two_le b₂
      dsimp [K]
      omega
    have h2Kj : 0 < 2 * K * j := by positivity
    rcases (regular_sequence.equivalent_iff'.1 ha₁a₂) (2 * K * j) h2Kj with ⟨N, hN⟩
    rcases (regular_sequence.equivalent_iff'.1 hb₁b₂) (2 * K * j) h2Kj with ⟨M, hM⟩
    refine ⟨max (max N M) (2 * K * j), ?_⟩
    intro n hn
    have hnN : N ≤ n := le_of_max_le_left (le_of_max_le_left hn)
    have hnM : M ≤ n := le_of_max_le_right (le_of_max_le_left hn)
    have hnKj : 2 * K * j ≤ n := le_of_max_le_right hn
    have hnpos : 0 < n := lt_of_lt_of_le h2Kj hnKj
    let k₁ : ℕ := max (regular_sequence.canonical_bound a₁) (regular_sequence.canonical_bound b₁)
    let k₂ : ℕ := max (regular_sequence.canonical_bound a₂) (regular_sequence.canonical_bound b₂)
    have hk₁1 : 1 ≤ k₁ := by
      have h2 : 2 ≤ k₁ := by
        dsimp [k₁]
        exact le_trans (regular_sequence.canonical_bound_two_le a₁) (le_max_left _ _)
      omega
    have hk₂1 : 1 ≤ k₂ := by
      have h2 : 2 ≤ k₂ := by
        dsimp [k₂]
        exact le_trans (regular_sequence.canonical_bound_two_le a₂) (le_max_left _ _)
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
    have hN₂ : |a₁ (2 * k₂ * n) - a₂ (2 * k₂ * n)| ≤ (2 * K * j : ℚ)⁻¹ := by
      simpa [Nat.cast_mul] using hN (2 * k₂ * n) (le_trans hnN hn_le_k₂n)
    have hM₂ : |b₁ (2 * k₂ * n) - b₂ (2 * k₂ * n)| ≤ (2 * K * j : ℚ)⁻¹ := by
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
    have hself_a : |a₁ (2 * k₁ * n) - a₁ (2 * k₂ * n)| ≤ (n : ℚ)⁻¹ := by
      have h : |a₁ (2 * k₁ * n) - a₁ (2 * k₂ * n)| ≤ (2 * k₁ * n : ℚ)⁻¹ + (2 * k₂ * n : ℚ)⁻¹ := by
        simpa [Nat.cast_mul] using a₁.property hk₁n hk₂n
      nlinarith [h, hinv₁, hinv₂, h2i]
    have hself_b : |b₁ (2 * k₁ * n) - b₁ (2 * k₂ * n)| ≤ (n : ℚ)⁻¹ := by
      have h : |b₁ (2 * k₁ * n) - b₁ (2 * k₂ * n)| ≤ (2 * k₁ * n : ℚ)⁻¹ + (2 * k₂ * n : ℚ)⁻¹ := by
        simpa [Nat.cast_mul] using b₁.property hk₁n hk₂n
      nlinarith [h, hinv₁, hinv₂, h2i]
    have hb₁b₂ : |b₁ (2 * k₁ * n) - b₂ (2 * k₂ * n)| ≤ (n : ℚ)⁻¹ + (2 * K * j : ℚ)⁻¹ := by
      have htri : |b₁ (2 * k₁ * n) - b₂ (2 * k₂ * n)| ≤
          |b₁ (2 * k₁ * n) - b₁ (2 * k₂ * n)| + |b₁ (2 * k₂ * n) - b₂ (2 * k₂ * n)| := by
        rw [show b₁ (2 * k₁ * n) - b₂ (2 * k₂ * n) =
            (b₁ (2 * k₁ * n) - b₁ (2 * k₂ * n)) + (b₁ (2 * k₂ * n) - b₂ (2 * k₂ * n)) by ring]
        exact abs_add_le _ _
      nlinarith [htri, hself_b, hM₂]
    have ha₁a₂ : |a₁ (2 * k₁ * n) - a₂ (2 * k₂ * n)| ≤ (n : ℚ)⁻¹ + (2 * K * j : ℚ)⁻¹ := by
      have htri : |a₁ (2 * k₁ * n) - a₂ (2 * k₂ * n)| ≤
          |a₁ (2 * k₁ * n) - a₁ (2 * k₂ * n)| + |a₁ (2 * k₂ * n) - a₂ (2 * k₂ * n)| := by
        rw [show a₁ (2 * k₁ * n) - a₂ (2 * k₂ * n) =
            (a₁ (2 * k₁ * n) - a₁ (2 * k₂ * n)) + (a₁ (2 * k₂ * n) - a₂ (2 * k₂ * n)) by ring]
        exact abs_add_le _ _
      nlinarith [htri, hself_a, hN₂]
    have hb₁a₁ : |a₁ (2 * k₁ * n)| ≤ (regular_sequence.canonical_bound a₁ : ℚ) :=
      regular_sequence.abs_le_canonical_bound a₁ (2 * k₁ * n) hk₁n
    have hb₂b₂ : |b₂ (2 * k₂ * n)| ≤ (regular_sequence.canonical_bound b₂ : ℚ) :=
      regular_sequence.abs_le_canonical_bound b₂ (2 * k₂ * n) hk₂n
    have hkx0 : 0 ≤ (regular_sequence.canonical_bound a₁ : ℚ) :=
      by exact_mod_cast (Nat.zero_le _)
    have hky0 : 0 ≤ (regular_sequence.canonical_bound b₂ : ℚ) :=
      by exact_mod_cast (Nat.zero_le _)
    have hK : (K : ℚ) = (regular_sequence.canonical_bound a₁ : ℚ) +
        (regular_sequence.canonical_bound b₂ : ℚ) := by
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
      |regular_sequence.mul a₁ b₁ n - regular_sequence.mul a₂ b₂ n|
          = |a₁ (2 * k₁ * n) * b₁ (2 * k₁ * n) - a₂ (2 * k₂ * n) * b₂ (2 * k₂ * n)| := by
            rw [show regular_sequence.mul a₁ b₁ n =
                a₁ (2 * k₁ * n) * b₁ (2 * k₁ * n) by rfl]
            rw [show regular_sequence.mul a₂ b₂ n =
                a₂ (2 * k₂ * n) * b₂ (2 * k₂ * n) by rfl]
      _ = |a₁ (2 * k₁ * n) * (b₁ (2 * k₁ * n) - b₂ (2 * k₂ * n)) +
            b₂ (2 * k₂ * n) * (a₁ (2 * k₁ * n) - a₂ (2 * k₂ * n))| := by
            rw [show a₁ (2 * k₁ * n) * b₁ (2 * k₁ * n) - a₂ (2 * k₂ * n) * b₂ (2 * k₂ * n) =
                a₁ (2 * k₁ * n) * (b₁ (2 * k₁ * n) - b₂ (2 * k₂ * n)) +
                b₂ (2 * k₂ * n) * (a₁ (2 * k₁ * n) - a₂ (2 * k₂ * n)) by ring]
      _ ≤ |a₁ (2 * k₁ * n) * (b₁ (2 * k₁ * n) - b₂ (2 * k₂ * n))| +
          |b₂ (2 * k₂ * n) * (a₁ (2 * k₁ * n) - a₂ (2 * k₂ * n))| := abs_add_le _ _
      _ ≤ |a₁ (2 * k₁ * n)| * |b₁ (2 * k₁ * n) - b₂ (2 * k₂ * n)| +
          |b₂ (2 * k₂ * n)| * |a₁ (2 * k₁ * n) - a₂ (2 * k₂ * n)| := by
            rw [abs_mul, abs_mul]
      _ ≤ (regular_sequence.canonical_bound a₁ : ℚ) * |b₁ (2 * k₁ * n) - b₂ (2 * k₂ * n)| +
          (regular_sequence.canonical_bound b₂ : ℚ) * |a₁ (2 * k₁ * n) - a₂ (2 * k₂ * n)| := by
            nlinarith [hb₁a₁, hb₂b₂, abs_nonneg (b₁ (2 * k₁ * n) - b₂ (2 * k₂ * n)),
              abs_nonneg (a₁ (2 * k₁ * n) - a₂ (2 * k₂ * n))]
      _ ≤ (K : ℚ) * ((n : ℚ)⁻¹ + (2 * K * j : ℚ)⁻¹) := by
            nlinarith [hb₁b₂, ha₁a₂, hK, hkx0, hky0,
              abs_nonneg (b₁ (2 * k₁ * n) - b₂ (2 * k₂ * n)),
              abs_nonneg (a₁ (2 * k₁ * n) - a₂ (2 * k₂ * n))]
      _ ≤ (j : ℚ)⁻¹ := by
            nlinarith [hKself])

instance : Mul real := ⟨mul⟩

end real

end ConstructiveAnalysis
