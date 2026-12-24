/-! A choice-free proof of transitivity of equivalence of regular sequences (core Lean only). -/
namespace ConstructiveAnalysis.ChoiceFree

/-! ### Arithmetic on `Rat`, with choice-free proof fields -/
theorem natAbs_div {a b : Int} (h : b ∣ a) : (a / b).natAbs = a.natAbs / b.natAbs := by
  obtain ⟨c, rfl⟩ := h
  cases Int.decEq b 0 with
  | isTrue hb => subst hb; rw [Int.zero_mul, Int.zero_ediv]; exact (Nat.zero_div _).symm
  | isFalse hb =>
    rw [Int.mul_ediv_cancel_left _ hb, Int.natAbs_mul, Nat.mul_div_cancel_left _ (Int.natAbs_pos.2 hb)]

theorem reduced {num : Int} {den g : Nat} (den_nz : den ≠ 0) (e : g = num.natAbs.gcd den) :
    (num / g).natAbs.Coprime (den / g) :=
  have : Int.natAbs (num / ↑g) = num.natAbs / g := by
    rw [natAbs_div (Rat.normalize.dvd_num e), Int.natAbs_natCast]
  this ▸ e ▸ Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero den_nz))

def normalize (num : Int) (den : Nat) (h : den ≠ 0) : Rat :=
  Rat.maybeNormalize num den (num.natAbs.gcd den) (Rat.normalize.dvd_num rfl) (Rat.normalize.dvd_den rfl)
    (Rat.normalize.den_nz h rfl) (reduced h rfl)

def add (a b : Rat) : Rat :=
  normalize (a.num * b.den + b.num * a.den) (a.den * b.den) (Nat.mul_ne_zero a.den_nz b.den_nz)
def sub (a b : Rat) : Rat := add a (Rat.neg b)
def mul (a b : Rat) : Rat := normalize (a.num * b.num) (a.den * b.den) (Nat.mul_ne_zero a.den_nz b.den_nz)
def abs (q : Rat) : Rat := if 0 ≤ q then q else Rat.neg q

theorem maybe_cross {N : Int} {D g : Nat} (h1 : (g : Int) ∣ N) (h2 : g ∣ D) (h3) (h4) :
    (Rat.maybeNormalize N D g h1 h2 h3 h4).num * D = N * (Rat.maybeNormalize N D g h1 h2 h3 h4).den := by
  unfold Rat.maybeNormalize
  split
  · rfl
  · show N / (g : Int) * (D : Int) = N * ((D / g : Nat) : Int)
    obtain ⟨c, rfl⟩ := h1
    obtain ⟨e, rfl⟩ := h2
    have hg : 0 < g := Nat.pos_of_ne_zero fun h => h3 (by rw [h, Nat.div_zero])
    rw [Int.mul_ediv_cancel_left _ (Int.ne_of_gt (Int.natCast_pos.2 hg)), Nat.mul_div_cancel_left _ hg,
      Int.natCast_mul]
    ac_rfl

/-! ### Unreduced fractions -/
structure Fr where
  n : Int
  d : Int
  pos : 0 < d

namespace Fr
theorem ext' : ∀ {_x _y : Fr}, _x.n = _y.n → _x.d = _y.d → _x = _y
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl => rfl
def add (x y : Fr) : Fr := ⟨x.n * y.d + y.n * x.d, x.d * y.d, Int.mul_pos x.pos y.pos⟩
instance : Add Fr := ⟨add⟩
theorem add_n (x y : Fr) : (x + y).n = x.n * y.d + y.n * x.d := rfl
theorem add_d (x y : Fr) : (x + y).d = x.d * y.d := rfl
instance : Std.Commutative (α := Fr) (· + ·) :=
  ⟨fun _ _ => ext' (Int.add_comm _ _) (Int.mul_comm _ _)⟩
instance : Std.Associative (α := Fr) (· + ·) :=
  ⟨fun _ _ _ => ext' (by simp only [add_n, add_d, Int.add_mul]; ac_rfl) (Int.mul_assoc _ _ _)⟩
protected def le (x y : Fr) : Prop := x.n * y.d ≤ y.n * x.d
instance : LE Fr := ⟨Fr.le⟩
theorem le_def {x y : Fr} : x ≤ y ↔ x.n * y.d ≤ y.n * x.d := Iff.rfl
theorem le_refl (x : Fr) : x ≤ x := Int.le_refl _

theorem le_trans {x y z : Fr} (h : x ≤ y) (k : y ≤ z) : x ≤ z := by
  rw [le_def] at *
  refine Int.le_of_mul_le_mul_right ?_ y.pos
  have h' := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt z.pos)
  have k' := Int.mul_le_mul_of_nonneg_right k (Int.le_of_lt x.pos)
  rw [show x.n * z.d * y.d = x.n * y.d * z.d by ac_rfl, show z.n * x.d * y.d = z.n * y.d * x.d by ac_rfl]
  refine Int.le_trans h' ?_
  rw [show y.n * x.d * z.d = y.n * z.d * x.d by ac_rfl]
  exact k'

theorem add_le_add {x y z w : Fr} (h : x ≤ y) (k : z ≤ w) : x + z ≤ y + w := by
  rw [le_def] at *
  rw [add_n, add_d, add_n, add_d, Int.add_mul, Int.add_mul]
  have h' := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos z.pos w.pos))
  have k' := Int.mul_le_mul_of_nonneg_right k (Int.le_of_lt (Int.mul_pos x.pos y.pos))
  rw [show x.n * z.d * (y.d * w.d) = x.n * y.d * (z.d * w.d) by ac_rfl,
    show z.n * x.d * (y.d * w.d) = z.n * w.d * (x.d * y.d) by ac_rfl,
    show y.n * w.d * (x.d * z.d) = y.n * x.d * (z.d * w.d) by ac_rfl,
    show w.n * y.d * (x.d * z.d) = w.n * z.d * (x.d * y.d) by ac_rfl]
  exact Int.add_le_add h' k'

/-- `p / m` -/
def frac (p : Int) (m : Nat) (h : 0 < m) : Fr := ⟨p, m, Int.natCast_pos.2 h⟩

theorem frac_add (p q : Int) {m : Nat} (h : 0 < m) : frac p m h + frac q m h ≤ frac (p + q) m h := by
  show (p * m + q * m) * (m : Int) ≤ (p + q) * ((m : Int) * m)
  rw [← Int.add_mul, Int.mul_assoc]; exact Int.le_refl _

/-- The Archimedean step. -/
theorem le_of_forall {x y : Fr} (H : ∀ m (h : 0 < m), x ≤ y + frac 6 m h) : x ≤ y := by
  rw [le_def]
  refine Int.not_lt.1 fun hlt => ?_
  have hD : 0 < y.d * x.d := Int.mul_pos y.pos x.pos
  let m : Nat := (6 * (y.d * x.d) + 1).toNat
  have hmz : (m : Int) = 6 * (y.d * x.d) + 1 := Int.toNat_of_nonneg (by omega)
  have hm : 0 < m := Int.natCast_pos.1 (by rw [hmz]; omega)
  have h : x.n * (y.d * m) ≤ (y.n * m + 6 * y.d) * x.d := H m hm
  rw [Int.add_mul, show x.n * (y.d * m) = x.n * y.d * m by ac_rfl,
    show y.n * (m : Int) * x.d = y.n * x.d * m by ac_rfl,
    show 6 * y.d * x.d = 6 * (y.d * x.d) from Int.mul_assoc _ _ _] at h
  have k : (y.n * x.d + 1) * (m : Int) ≤ x.n * y.d * m :=
    Int.mul_le_mul_of_nonneg_right hlt (Int.le_of_lt (Int.natCast_pos.2 hm))
  rw [Int.add_mul, Int.one_mul] at k
  have := Int.le_of_add_le_add_left (Int.le_trans k h)
  rw [hmz] at this
  omega
end Fr
open Fr

/-! ### From `Rat` to fractions -/
def F (q : Rat) : Fr := ⟨q.num, q.den, Int.natCast_pos.2 q.den_pos⟩

theorem le_iff (a b : Rat) : a ≤ b ↔ F a ≤ F b := by
  have ha : (0 : Int) < a.den := Int.natCast_pos.2 a.den_pos
  have hb : (0 : Int) < b.den := Int.natCast_pos.2 b.den_pos
  show b.blt a = false ↔ a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  unfold Rat.blt
  split
  · rename_i h
    have h := (Bool.and_eq_true _ _).mp h
    have h1 : b.num < 0 := of_decide_eq_true h.1
    have h2 : 0 ≤ a.num := of_decide_eq_true h.2
    refine ⟨fun h => Bool.noConfusion h, fun h => ?_⟩
    have p := Int.mul_nonneg h2 (Int.le_of_lt hb)
    have q := Int.mul_neg_of_neg_of_pos h1 ha
    exact absurd (Int.lt_of_le_of_lt (Int.le_trans p h) q) (Int.lt_irrefl _)
  · rename_i h1
    split
    · rename_i h0
      rw [h0, Int.zero_mul]
      constructor
      · intro h
        have : a.num ≤ 0 := Int.not_lt.1 (of_decide_eq_false h)
        have := Int.mul_le_mul_of_nonneg_right this (Int.le_of_lt hb)
        rwa [Int.zero_mul] at this
      · intro h
        refine decide_eq_false fun k => ?_
        exact absurd (Int.lt_of_lt_of_le (Int.mul_pos k hb) h) (Int.lt_irrefl _)
    · split
      · rename_i h
        have h := (Bool.and_eq_true _ _).mp h
        have h1 : 0 < b.num := of_decide_eq_true h.1
        have h2 : a.num ≤ 0 := of_decide_eq_true h.2
        refine ⟨fun _ => ?_, fun _ => rfl⟩
        have := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hb)
        rw [Int.zero_mul] at this
        exact Int.le_trans this (Int.le_of_lt (Int.mul_pos h1 ha))
      · exact ⟨fun h => Int.not_lt.1 (of_decide_eq_false h), fun h => decide_eq_false (Int.not_lt.2 h)⟩

theorem num_add (a b : Rat) : (add a b).num * ((a.den : Int) * b.den)
    = (a.num * b.den + b.num * a.den) * (add a b).den := by
  have e := maybe_cross (N := a.num * b.den + b.num * a.den) (D := a.den * b.den)
    (Rat.normalize.dvd_num rfl) (Rat.normalize.dvd_den rfl)
    (Rat.normalize.den_nz (Nat.mul_ne_zero a.den_nz b.den_nz) rfl) (reduced (Nat.mul_ne_zero a.den_nz b.den_nz) rfl)
  rw [Int.natCast_mul] at e
  exact e
theorem num_mul (a b : Rat) : (mul a b).num * ((a.den : Int) * b.den) = a.num * b.num * (mul a b).den := by
  have e := maybe_cross (N := a.num * b.num) (D := a.den * b.den)
    (Rat.normalize.dvd_num rfl) (Rat.normalize.dvd_den rfl)
    (Rat.normalize.den_nz (Nat.mul_ne_zero a.den_nz b.den_nz) rfl) (reduced (Nat.mul_ne_zero a.den_nz b.den_nz) rfl)
  rw [Int.natCast_mul] at e
  exact e
theorem num_sub (x y : Rat) : (sub x y).num * ((x.den : Int) * y.den)
    = (x.num * y.den + -y.num * x.den) * (sub x y).den := num_add x (Rat.neg y)
theorem F_add_le (a b : Rat) : F (add a b) ≤ F a + F b := Int.le_of_eq (num_add a b)
theorem le_F_add (a b : Rat) : F a + F b ≤ F (add a b) := Int.le_of_eq (num_add a b).symm

theorem F_inv {n : Nat} (h : 0 < n) : F (Rat.inv (n : Rat)) = frac 1 n h := by
  have h1 : ¬ ((n : Rat).num < 0) := Int.not_lt.2 (Int.natCast_nonneg n)
  have h2 : (n : Rat).num > 0 := Int.natCast_pos.2 h
  unfold Rat.inv
  rw [dif_neg h1, dif_pos h2]
  rfl

theorem le_abs (q : Rat) : F q ≤ F (abs q) := by
  unfold abs
  split
  · exact Fr.le_refl _
  · rename_i h
    rw [le_iff] at h
    have h : ¬ (0 * (q.den : Int) ≤ q.num * 1) := h
    show q.num * (q.den : Int) ≤ -q.num * q.den
    rw [Int.zero_mul, Int.mul_one] at h
    exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
theorem neg_le_abs (q : Rat) : F (Rat.neg q) ≤ F (abs q) := by
  unfold abs
  split
  · rename_i h
    rw [le_iff] at h
    have h : 0 * (q.den : Int) ≤ q.num * 1 := h
    show -q.num * (q.den : Int) ≤ q.num * q.den
    rw [Int.zero_mul, Int.mul_one] at h
    exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
  · exact Fr.le_refl _

theorem of_add_neg {x y t : Fr} (y' : Fr) (hn : y'.n = -y.n) (hd : y'.d = y.d) (h : x + y' ≤ t) : x ≤ y + t := by
  have h1 := Fr.add_le_add h (Fr.le_refl y)
  rw [show t + y = y + t by ac_rfl, show x + y' + y = x + (y' + y) by ac_rfl] at h1
  refine Fr.le_trans ?_ h1
  show x.n * (x.d * (y'.d * y.d)) ≤ (x.n * (y'.d * y.d) + (y'.n * y.d + y.n * y'.d) * x.d) * x.d
  rw [hn, hd, Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.add_zero]
  exact Int.le_of_eq (by ac_rfl)

theorem abs_sub_le_iff {x y : Rat} {t : Fr} : F (abs (sub x y)) ≤ t ↔ F x ≤ F y + t ∧ F y ≤ F x + t := by
  constructor
  · intro h
    refine ⟨of_add_neg (F (Rat.neg y)) rfl rfl (Fr.le_trans (le_F_add x (Rat.neg y)) (Fr.le_trans (le_abs _) h)), ?_⟩
    -- the negated difference
    have h2 := Fr.le_trans (neg_le_abs (sub x y)) h
    refine of_add_neg (F (Rat.neg x)) rfl rfl (Fr.le_trans ?_ h2)
    have e := num_sub x y
    show (y.num * (x.den : Int) + -x.num * y.den) * (sub x y).den ≤ -(sub x y).num * ((y.den : Int) * x.den)
    rw [Int.neg_mul (sub x y).num, Int.mul_comm (y.den : Int), e, ← Int.neg_mul, Int.neg_add,
      Int.neg_mul y.num, Int.neg_neg, ← Int.neg_mul, Int.add_comm]
    exact Int.le_refl _
  · intro ⟨h, k⟩
    have e := num_sub x y
    have P : (0 : Int) < (x.den : Int) * y.den := Int.mul_pos (F x).pos (F y).pos
    have Q : (0 : Int) ≤ (sub x y).den := Int.natCast_nonneg _
    have h : x.num * ((y.den : Int) * t.d) ≤ (y.num * t.d + t.n * y.den) * x.den := h
    have k : y.num * ((x.den : Int) * t.d) ≤ (x.num * t.d + t.n * x.den) * y.den := k
    rw [Int.add_mul] at h k
    unfold abs
    split
    · show (sub x y).num * t.d ≤ t.n * (sub x y).den
      refine Int.le_of_mul_le_mul_right ?_ P
      rw [show (sub x y).num * t.d * ((x.den : Int) * y.den) = (sub x y).num * ((x.den : Int) * y.den) * t.d by ac_rfl, e,
        show (x.num * y.den + -y.num * x.den) * ((sub x y).den : Int) * t.d
          = (x.num * y.den + -y.num * x.den) * t.d * (sub x y).den by ac_rfl,
        show t.n * ((sub x y).den : Int) * ((x.den : Int) * y.den) = t.n * y.den * x.den * (sub x y).den by ac_rfl]
      refine Int.mul_le_mul_of_nonneg_right ?_ Q
      rw [Int.add_mul, Int.neg_mul, Int.neg_mul,
        show x.num * (y.den : Int) * t.d = x.num * ((y.den : Int) * t.d) by ac_rfl,
        show y.num * (x.den : Int) * t.d = y.num * t.d * x.den by ac_rfl]
      omega
    · show -(sub x y).num * t.d ≤ t.n * (sub x y).den
      refine Int.le_of_mul_le_mul_right ?_ P
      rw [Int.neg_mul, Int.neg_mul,
        show (sub x y).num * t.d * ((x.den : Int) * y.den) = (sub x y).num * ((x.den : Int) * y.den) * t.d by ac_rfl, e,
        show (x.num * y.den + -y.num * x.den) * ((sub x y).den : Int) * t.d
          = (x.num * y.den + -y.num * x.den) * t.d * (sub x y).den by ac_rfl, ← Int.neg_mul,
        show t.n * ((sub x y).den : Int) * ((x.den : Int) * y.den) = t.n * x.den * y.den * (sub x y).den by ac_rfl]
      refine Int.mul_le_mul_of_nonneg_right ?_ Q
      rw [Int.add_mul, Int.neg_mul, Int.neg_mul,
        show x.num * (y.den : Int) * t.d = x.num * t.d * y.den by ac_rfl,
        show y.num * (x.den : Int) * t.d = y.num * ((x.den : Int) * t.d) by ac_rfl]
      omega

/-! ### Regular sequences -/
def is_regular_sequence (s : Nat → Rat) : Prop :=
  ∀ {m n : Nat}, 0 < m → 0 < n → abs (sub (s m) (s n)) ≤ add (Rat.inv m) (Rat.inv n)
def regular_sequence : Type := { f : Nat → Rat // is_regular_sequence f }
def equivalent (a b : regular_sequence) : Prop :=
  ∀ {n : Nat}, 0 < n → abs (sub (a.val n) (b.val n)) ≤ mul 2 (Rat.inv n)

theorem two_inv {n : Nat} (h : 0 < n) : F (mul 2 (Rat.inv n)) ≤ frac 2 n h ∧ frac 2 n h ≤ F (mul 2 (Rat.inv n)) := by
  have e := num_mul 2 (Rat.inv n)
  have i := F_inv h
  have i1 : (Rat.inv (n : Rat)).num = 1 := congrArg Fr.n i
  have i2 : ((Rat.inv (n : Rat)).den : Int) = n := congrArg Fr.d i
  rw [i1, i2] at e
  have e : (F (mul 2 (Rat.inv n))).n * (1 * (n : Int)) = 2 * 1 * (F (mul 2 (Rat.inv n))).d := e
  rw [Int.one_mul, Int.mul_one] at e
  exact ⟨Int.le_of_eq e, Int.le_of_eq e.symm⟩

theorem reg {a : regular_sequence} {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    F (a.val m) ≤ F (a.val n) + (frac 1 m hm + frac 1 n hn) := by
  have h := (le_iff _ _).1 (a.property hm hn)
  have h := Fr.le_trans h (F_add_le _ _)
  rw [F_inv hm, F_inv hn] at h
  exact (abs_sub_le_iff.1 h).1

theorem eqv {a b : regular_sequence} (h : equivalent a b) {n : Nat} (hn : 0 < n) :
    F (a.val n) ≤ F (b.val n) + frac 2 n hn ∧ F (b.val n) ≤ F (a.val n) + frac 2 n hn :=
  abs_sub_le_iff.1 (Fr.le_trans ((le_iff _ _).1 (h hn)) (two_inv hn).1)

theorem chain {a b c : regular_sequence} {n : Nat} (hn : 0 < n)
    (H : ∀ m (hm : 0 < m), F (a.val m) ≤ F (b.val m) + frac 2 m hm)
    (K : ∀ m (hm : 0 < m), F (b.val m) ≤ F (c.val m) + frac 2 m hm) :
    F (a.val n) ≤ F (c.val n) + frac 2 n hn := by
  refine Fr.le_of_forall fun m hm => ?_
  have r := Fr.le_refl
  have s1 := reg (a := a) hn hm
  have s2 := Fr.le_trans s1 (Fr.add_le_add (H m hm) (r _))
  have s3 := Fr.le_trans s2 (Fr.add_le_add (Fr.add_le_add (K m hm) (r _)) (r _))
  have s4 := Fr.le_trans s3 (Fr.add_le_add (Fr.add_le_add (Fr.add_le_add (reg (a := c) hm hn) (r _)) (r _)) (r _))
  refine Fr.le_trans s4 ?_
  rw [show F (c.val n) + (frac 1 m hm + frac 1 n hn) + frac 2 m hm + frac 2 m hm + (frac 1 n hn + frac 1 m hm)
      = F (c.val n) + (frac 1 n hn + frac 1 n hn) + ((frac 1 m hm + frac 2 m hm) + (frac 2 m hm + frac 1 m hm)) by ac_rfl]
  exact Fr.add_le_add (Fr.add_le_add (r _) (frac_add 1 1 hn))
    (Fr.le_trans (Fr.add_le_add (frac_add 1 2 hm) (frac_add 2 1 hm)) (frac_add 3 3 hm))

theorem equivalent_trans {a b c : regular_sequence} (hab : equivalent a b) (hbc : equivalent b c) :
    equivalent a c := by
  intro n hn
  refine (le_iff _ _).2 (Fr.le_trans (abs_sub_le_iff.2 ⟨?_, ?_⟩) (two_inv hn).2)
  · exact chain hn (fun m hm => (eqv hab hm).1) (fun m hm => (eqv hbc hm).1)
  · exact chain hn (fun m hm => (eqv hbc hm).2) (fun m hm => (eqv hab hm).2)

#print axioms is_regular_sequence
#print axioms equivalent
#print axioms equivalent_trans
end ConstructiveAnalysis.ChoiceFree
