/-
  RenyiCMC/SpectralAlgebra.lean
  Algebraic foundations over any ordered field `R` for Paper 7:
  1. Exact Bernoulli tuple variance identity (Lemma 2.1)
  2. Complex reciprocal right-half-plane preservation: Re(w) > 0 → Re(1/w) > 0 (Theorem 1.3)
  3. Almost-periodic L^2 positivity lemma: S > 0 ∧ B > 0 ∧ S ≤ 2*B*M → M > 0 (Theorem 1.2(b))
-/

namespace RenyiCMC

class RingOps (R : Type) extends Add R, Sub R, Mul R, Neg R where
  zero : R
  one : R

instance {R : Type} [RingOps R] : OfNat R 0 := ⟨RingOps.zero⟩
instance {R : Type} [RingOps R] : OfNat R 1 := ⟨RingOps.one⟩

class CRing (R : Type) extends RingOps R where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_neg : ∀ a : R, a + (-a) = 0
  sub_eq : ∀ a b : R, a - b = a + (-b)
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c

class OrdField (R : Type) extends CRing R, Div R, LE R, LT R where
  zero_ne_one : (0 : R) ≠ 1
  inv : R → R
  div_eq : ∀ a b : R, a / b = a * inv b
  mul_inv_cancel : ∀ {a : R}, a ≠ 0 → a * inv a = 1
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : R}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : R, a ≤ b ∨ b ≤ a
  lt_iff : ∀ a b : R, a < b ↔ (a ≤ b ∧ a ≠ b)
  add_le_add_left : ∀ {a b : R} (c : R), a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ {a b : R}, 0 ≤ a → 0 ≤ b → 0 ≤ a * b

namespace OrdField
variable {R : Type} [OrdField R]

theorem add_zero (a : R) : a + 0 = a := by rw [CRing.add_comm, CRing.zero_add]
theorem neg_add (a : R) : (-a) + a = 0 := by rw [CRing.add_comm, CRing.add_neg]
theorem mul_one (a : R) : a * 1 = a := by rw [CRing.mul_comm, CRing.one_mul]
theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [CRing.mul_comm, CRing.left_distrib, CRing.mul_comm c a, CRing.mul_comm c b]
theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg (fun x => (-a) + x) h
  rw [← CRing.add_assoc, ← CRing.add_assoc, neg_add, CRing.zero_add, CRing.zero_add] at h1
  exact h1
theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by rw [← CRing.left_distrib, CRing.zero_add, add_zero]
  exact add_left_cancel h
theorem neg_unique {a b : R} (h : a + b = 0) : b = -a := by
  have h1 : a + b = a + (-a) := by rw [h, CRing.add_neg]
  exact add_left_cancel h1
theorem neg_neg (a : R) : -(-a) = a := by symm; exact neg_unique (neg_add a)
theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  apply neg_unique; rw [← CRing.left_distrib, CRing.add_neg, mul_zero]
theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [CRing.mul_comm, mul_neg, CRing.mul_comm]
theorem neg_mul_neg (a b : R) : (-a) * (-b) = a * b := by rw [neg_mul, mul_neg, neg_neg]
theorem lt_of_le_of_ne {a b : R} (h1 : a ≤ b) (h2 : a ≠ b) : a < b := (OrdField.lt_iff a b).2 ⟨h1, h2⟩
theorem le_of_lt {a b : R} (h : a < b) : a ≤ b := ((OrdField.lt_iff a b).1 h).1
theorem ne_of_lt {a b : R} (h : a < b) : a ≠ b := ((OrdField.lt_iff a b).1 h).2
theorem ne_of_gt {a b : R} (h : b < a) : a ≠ b := Ne.symm (ne_of_lt h)
theorem not_le_of_gt {a b : R} (h : b < a) : ¬ (a ≤ b) := fun hle =>
  ne_of_lt h (OrdField.le_antisymm (le_of_lt h) hle)
theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [CRing.add_comm a c, CRing.add_comm b c]; exact OrdField.add_le_add_left c h
theorem add_lt_add_left {a b : R} (c : R) (h : a < b) : c + a < c + b := by
  refine lt_of_le_of_ne (OrdField.add_le_add_left c (le_of_lt h)) ?_
  intro heq; exact ne_of_lt h (add_left_cancel heq)
theorem add_pos_of_pos_of_nonneg {a b : R} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 : 0 + 0 < 0 + a := add_lt_add_left 0 ha
  have h2 : a + 0 ≤ a + b := OrdField.add_le_add_left a hb
  rw [CRing.zero_add, CRing.zero_add] at h1; rw [add_zero] at h2
  refine lt_of_le_of_ne (OrdField.le_trans (le_of_lt h1) h2) ?_
  intro heq; rw [← heq] at h2; exact not_le_of_gt h1 h2
theorem neg_nonneg_of_nonpos {a : R} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := OrdField.add_le_add_left (-a) h; rw [neg_add, add_zero] at h1; exact h1
theorem sq_nonneg (a : R) : 0 ≤ a * a := by
  cases OrdField.le_total 0 a with
  | inl h => exact OrdField.mul_nonneg h h
  | inr h =>
    have h2 := OrdField.mul_nonneg (neg_nonneg_of_nonpos h) (neg_nonneg_of_nonpos h)
    rw [neg_mul_neg] at h2; exact h2
theorem zero_lt_one : (0 : R) < 1 := by
  have h1 : (0 : R) ≤ 1 * 1 := sq_nonneg 1
  rw [CRing.one_mul] at h1
  exact lt_of_le_of_ne h1 OrdField.zero_ne_one
theorem mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine lt_of_le_of_ne (OrdField.mul_nonneg (le_of_lt ha) (le_of_lt hb)) ?_
  intro h0
  have hinv := congrArg (fun t => OrdField.inv a * t) h0.symm
  dsimp only at hinv
  rw [← CRing.mul_assoc, CRing.mul_comm (OrdField.inv a) a,
      OrdField.mul_inv_cancel (ne_of_gt ha), CRing.one_mul, mul_zero] at hinv
  exact ne_of_gt hb hinv
theorem inv_pos {a : R} (ha : 0 < a) : 0 < OrdField.inv a := by
  cases OrdField.le_total (OrdField.inv a) 0 with
  | inl hle =>
    have h1 : 0 ≤ -(OrdField.inv a * a) := by
      rw [← neg_mul]; exact OrdField.mul_nonneg (neg_nonneg_of_nonpos hle) (le_of_lt ha)
    rw [CRing.mul_comm, OrdField.mul_inv_cancel (ne_of_gt ha)] at h1
    have h2 : (1 : R) ≤ 0 := by
      have h3 := add_le_add_right h1 1; rw [CRing.zero_add, neg_add] at h3; exact h3
    exact False.elim (not_le_of_gt zero_lt_one h2)
  | inr hge =>
    refine lt_of_le_of_ne hge ?_
    intro h0
    have h1 := OrdField.mul_inv_cancel (ne_of_gt ha)
    rw [← h0, mul_zero] at h1
    exact OrdField.zero_ne_one h1

/-- **Theorem 1.3 (Right-Half-Plane Reciprocal Preservation)**:
    For any complex number `w = u + i v` over any ordered field `R` with `u > 0`,
    `Re(1 / w) = u / (u² + v²) > 0`. -/
theorem rhp_reciprocal_pos (u v : R) (hu : 0 < u) :
    0 < u / (u * u + v * v) := by
  rw [OrdField.div_eq]
  have hden : 0 < u * u + v * v := add_pos_of_pos_of_nonneg (mul_pos hu hu) (sq_nonneg v)
  exact mul_pos hu (inv_pos hden)

/-- **Theorem 1.2(b) (Almost-Periodic Lower Bound Lemma)**:
    If `0 < S`, `0 < B`, and `S ≤ (1 + 1) * B * M`, then `0 < M`. -/
theorem almost_periodic_limsup_pos (S B M : R)
    (hS : 0 < S) (hB : 0 < B) (hle : S ≤ (1 + 1) * B * M) :
    0 < M := by
  have h2B : 0 < (1 + 1) * B := mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (le_of_lt zero_lt_one)) hB
  cases OrdField.le_total M 0 with
  | inl hM0 =>
    have hprod_le : (1 + 1) * B * M ≤ 0 := by
      have h1 : 0 ≤ ((1 + 1) * B) * (-M) :=
        OrdField.mul_nonneg (le_of_lt h2B) (neg_nonneg_of_nonpos hM0)
      rw [mul_neg] at h1
      have h2 := add_le_add_right h1 ((1 + 1) * B * M)
      rw [CRing.zero_add, neg_add] at h2; exact h2
    exact False.elim (not_le_of_gt hS (OrdField.le_trans hle hprod_le))
  | inr hMnn =>
    refine lt_of_le_of_ne hMnn ?_
    intro h0
    rw [← h0, mul_zero] at hle
    exact not_le_of_gt hS hle

end OrdField

/-- **Lemma 2.1 (Exact Bernoulli Tuple Variance Identity)** over `Nat`:
    For a tuple of `j` ones and `m - j` zeros (`j ≤ m`),
    `j * (m - j)^2 + (m - j) * j^2 = j * (m - j) * m`. -/
theorem bernoulli_tuple_variance_nat (m j : Nat) (hj : j ≤ m) :
    j * (m - j) * (m - j) + (m - j) * j * j = j * (m - j) * m := by
  have hsum : (m - j) + j = m := Nat.sub_add_cancel hj
  calc j * (m - j) * (m - j) + (m - j) * j * j
      = j * (m - j) * (m - j) + j * (m - j) * j := by rw [Nat.mul_comm (m - j) j]
    _ = j * (m - j) * ((m - j) + j) := (Nat.mul_add _ _ _).symm
    _ = j * (m - j) * m := by rw [hsum]

end RenyiCMC
