import ConstructiveAnalysis.ChoiceFree.Basic
/-! "Not equivalent to zero implies apart from zero" is exactly Markov's principle. -/
namespace ConstructiveAnalysis.ChoiceFree
open Fr

def MP : Prop := ∀ α : Nat → Bool, ¬¬(∃ n, α n = true) → ∃ n, α n = true

theorem F_zero_add (t : Fr) : F 0 + t = t :=
  Fr.ext' (show (0 : Int) * t.d + t.n * 1 = t.n by rw [Int.zero_mul, Int.zero_add, Int.mul_one])
    (show (1 : Int) * t.d = t.d from Int.one_mul _)

theorem le_add_nonneg (x t : Fr) (h : 0 ≤ t.n) : x ≤ x + t := by
  show x.n * (x.d * t.d) ≤ (x.n * t.d + t.n * x.d) * x.d
  rw [Int.add_mul, show x.n * (x.d * t.d) = x.n * t.d * x.d by ac_rfl]
  exact Int.le_add_of_nonneg_right
    (Int.mul_nonneg (Int.mul_nonneg h (Int.le_of_lt x.pos)) (Int.le_of_lt x.pos))

theorem inv_nonneg_le {n : Nat} (h : 0 < n) : (0 : Rat) ≤ Rat.inv n := by
  rw [le_iff, F_inv h]
  show (0 : Int) * n ≤ 1 * 1
  rw [Int.zero_mul]; decide

def zero : regular_sequence := ⟨fun _ => 0, fun {m n} hm hn => by
  refine (le_iff _ _).2 (abs_sub_le_iff.2 ?_)
  have h : F (0 : Rat) ≤ F 0 + F (add (Rat.inv m) (Rat.inv n)) := by
    refine Fr.le_trans ?_ (Fr.add_le_add (Fr.le_refl _) (le_F_add _ _))
    rw [F_inv hm, F_inv hn]
    exact le_add_nonneg _ _ (Int.add_nonneg (Int.mul_nonneg (show (0 : Int) ≤ 1 by decide) (Int.natCast_nonneg _))
      (Int.mul_nonneg (show (0 : Int) ≤ 1 by decide) (Int.natCast_nonneg _)))
  exact ⟨h, h⟩⟩

/-- Every sequence that is not equivalent to zero has an apartness witness, in the form
`inv_of_witness` asks for. -/
def NonzeroApart : Prop :=
  ∀ a : regular_sequence, ¬ equivalent a zero → ∃ n : Nat, 0 < n ∧ Rat.inv n < abs (a.val n)

theorem apart_of_mp (H : MP) : NonzeroApart := by
  intro a hne
  have ⟨n, hn⟩ := H (fun n => decide (0 < n) && decide (Rat.inv n < abs (a.val n))) fun hall => hne fun {n} hn => by
    have h1 := Bool.eq_false_iff.2 fun h => hall ⟨n, h⟩
    have h2 : ¬ (Rat.inv n < abs (a.val n)) := fun h => by
      rw [decide_eq_true hn, decide_eq_true h] at h1; exact Bool.noConfusion h1
    have h3 : abs (a.val n) ≤ Rat.inv n := Decidable.byContradiction fun h => h2 (Rat.not_le.1 h)
    rw [le_iff, F_inv hn] at h3
    have h4 : F (abs (a.val n)) ≤ frac 2 n hn :=
      Fr.le_trans h3 (Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ 2 by decide) (Int.natCast_nonneg _))
    refine (le_iff _ _).2 (Fr.le_trans (abs_sub_le_iff.2 ⟨?_, ?_⟩) (two_inv hn).2)
    · show F (a.val n) ≤ F 0 + _
      rw [F_zero_add]; exact Fr.le_trans (le_abs _) h4
    · refine of_add_neg (x := F 0) (F (Rat.neg (a.val n))) rfl rfl ?_
      rw [F_zero_add]; exact Fr.le_trans (neg_le_abs _) h4
  have hn := (Bool.and_eq_true _ _).mp hn
  exact ⟨n, of_decide_eq_true hn.1, of_decide_eq_true hn.2⟩

/-- the first `k < n` with `α k = true` -/
def hit (α : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | n + 1 => match hit α n with
    | some k => some k
    | none => if α n = true then some n else none

theorem hit_true {α : Nat → Bool} {k : Nat} : ∀ {n}, hit α n = some k → α k = true
  | 0, h => nomatch h
  | n + 1, h => by
    unfold hit at h
    split at h
    · rename_i j e; cases h; exact hit_true e
    · split at h
      · rename_i e; cases h; exact e
      · exact nomatch h
theorem hit_mono {α : Nat → Bool} {k n : Nat} (h : hit α n = some k) : ∀ d, hit α (n + d) = some k
  | 0 => h
  | d + 1 => by show hit α (n + d + 1) = _; unfold hit; rw [hit_mono h d]
theorem hit_none {α : Nat → Bool} : ∀ {n}, hit α n = none → ∀ k, k < n → α k = false
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    unfold hit at h
    split at h
    · exact nomatch h
    · rename_i e
      split at h
      · exact nomatch h
      · rename_i e'
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
        | inl hl => exact hit_none e k hl
        | inr he => rw [he]; exact Bool.eq_false_iff.2 e'

def val : Option Nat → Rat
  | some k => Rat.inv ((k + 1 : Nat) : Rat)
  | none => 0

theorem step {α : Nat → Bool} (m : Nat) {n : Nat} (hn : 0 < n) :
    F (val (hit α m)) ≤ F (val (hit α n)) + frac 1 n hn := by
  cases e : hit α m with
  | none =>
    show F 0 ≤ _
    cases hit α n with
    | none => exact le_add_nonneg _ _ (show (0 : Int) ≤ 1 by decide)
    | some j =>
      exact Fr.le_trans ((le_iff _ _).1 (inv_nonneg_le (Nat.succ_pos j))) (le_add_nonneg _ _ (show (0 : Int) ≤ 1 by decide))
  | some k =>
    cases e' : hit α n with
    | some j =>
      have : k = j := by
        have h1 := hit_mono e n
        have h2 := hit_mono e' m
        rw [Nat.add_comm n m, h1] at h2
        cases h2; rfl
      rw [this]
      exact le_add_nonneg _ _ (show (0 : Int) ≤ 1 by decide)
    | none =>
      have hk : ¬ k < n := fun h => by
        have := hit_none e' k h; rw [hit_true e] at this; exact Bool.noConfusion this
      show F (Rat.inv ((k + 1 : Nat) : Rat)) ≤ F 0 + _
      rw [F_zero_add, F_inv (Nat.succ_pos k)]
      show (1 : Int) * (n : Int) ≤ 1 * ((k + 1 : Nat) : Int)
      omega

def seq (α : Nat → Bool) : regular_sequence := ⟨fun n => val (hit α n), fun {m n} hm hn => by
  refine (le_iff _ _).2 (Fr.le_trans (abs_sub_le_iff.2 ⟨?_, ?_⟩) (le_F_add _ _))
  · rw [F_inv hm, F_inv hn]
    refine Fr.le_trans (step m hn) (Fr.add_le_add (Fr.le_refl _) ?_)
    rw [show frac 1 m hm + frac 1 n hn = frac 1 n hn + frac 1 m hm by ac_rfl]
    exact le_add_nonneg _ _ (show (0 : Int) ≤ 1 by decide)
  · rw [F_inv hm, F_inv hn]
    exact Fr.le_trans (step n hm) (Fr.add_le_add (Fr.le_refl _) (le_add_nonneg _ _ (show (0 : Int) ≤ 1 by decide)))⟩

theorem mp_of_apart (H : NonzeroApart) : MP := by
  intro α hne
  have none_of (heq : equivalent (seq α) zero) (k : Nat) : α k = false := by
    cases hk : α k with
    | false => rfl
    | true =>
      cases e : hit α (k + 1) with
      | none => have := hit_none e k (Nat.lt_succ_self k); rw [hk] at this; exact Bool.noConfusion this
      | some j =>
        have hN : 0 < k + 1 + 2 * (j + 1) := by omega
        have h := (eqv heq hN).1
        have e2 : (seq α).val (k + 1 + 2 * (j + 1)) = Rat.inv ((j + 1 : Nat) : Rat) := by
          show val (hit α _) = _; rw [hit_mono e]; rfl
        rw [e2, show zero.val (k + 1 + 2 * (j + 1)) = 0 from rfl, F_zero_add, F_inv (Nat.succ_pos j)] at h
        have h : (1 : Int) * ((k + 1 + 2 * (j + 1) : Nat) : Int) ≤ 2 * ((j + 1 : Nat) : Int) := h
        omega
  have ⟨n, hn, hlt⟩ := H (seq α) fun heq => hne fun ⟨k, hk⟩ =>
    Bool.noConfusion (hk.symm.trans (none_of heq k))
  cases e : hit α n with
  | some k => exact ⟨k, hit_true e⟩
  | none =>
    refine absurd ?_ (Rat.not_le.2 hlt)
    rw [show (seq α).val n = 0 from by show val (hit α n) = 0; rw [e]; rfl]
    exact inv_nonneg_le hn

theorem nonzeroApart_iff_mp : NonzeroApart ↔ MP := ⟨mp_of_apart, apart_of_mp⟩
#print axioms nonzeroApart_iff_mp
end ConstructiveAnalysis.ChoiceFree
