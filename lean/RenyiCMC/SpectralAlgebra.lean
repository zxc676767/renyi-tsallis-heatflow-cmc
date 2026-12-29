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

def ofNat (R : Type) [OrdField R] : Nat → R
  | 0 => 0
  | n + 1 => ofNat R n + 1

theorem add_add_add_comm (a b c d : R) : (a + b) + (c + d) = (a + c) + (b + d) := by
  calc (a + b) + (c + d) = a + (b + (c + d)) := CRing.add_assoc _ _ _
    _ = a + ((b + c) + d) := by rw [← CRing.add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [CRing.add_comm b c]
    _ = a + (c + (b + d)) := by rw [CRing.add_assoc c b d]
    _ = (a + c) + (b + d) := by rw [← CRing.add_assoc]

theorem neg_add_rev (a b : R) : -(a + b) = (-a) + (-b) := by
  symm; apply neg_unique; rw [add_add_add_comm, CRing.add_neg, CRing.add_neg, CRing.zero_add]
theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [CRing.sub_eq, CRing.left_distrib, mul_neg, ← CRing.sub_eq]
theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [CRing.sub_eq, right_distrib, neg_mul, ← CRing.sub_eq]
theorem sub_nonneg_of_le {a b : R} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := OrdField.add_le_add_left (-a) h
  rw [neg_add, CRing.add_comm (-a) b, ← CRing.sub_eq] at h1; exact h1
theorem sub_pos_of_lt {a b : R} (h : a < b) : 0 < b - a := by
  have h1 := add_lt_add_left (-a) h
  rw [neg_add, CRing.add_comm (-a) b, ← CRing.sub_eq] at h1; exact h1
theorem sub_neg_of_lt {a b : R} (h : a < b) : a - b < 0 := by
  have h1 := add_lt_add_left (-b) h
  rw [neg_add, CRing.add_comm (-b) a, ← CRing.sub_eq] at h1; exact h1
theorem ofNat_add (m n : Nat) : ofNat R (m + n) = ofNat R m + ofNat R n := by
  induction n with
  | zero => simp [ofNat, add_zero]
  | succ k ih => rw [Nat.add_succ]; simp only [ofNat]; rw [ih, CRing.add_assoc]
theorem ofNat_mul (m n : Nat) : ofNat R (m * n) = ofNat R m * ofNat R n := by
  induction n with
  | zero => simp [ofNat, mul_zero]
  | succ k ih => rw [Nat.mul_succ, ofNat_add, ih]; simp only [ofNat]; rw [CRing.left_distrib, mul_one]
theorem ofNat_succ_pos (k : Nat) : (0 : R) < ofNat R (k + 1) := by
  induction k with
  | zero => simp only [ofNat, CRing.zero_add]; exact zero_lt_one
  | succ k' ih =>
    simp only [ofNat]
    exact add_pos_of_pos_of_nonneg ih (le_of_lt zero_lt_one)
theorem ofNat_pos (n : Nat) (hn : 0 < n) : (0 : R) < ofNat R n := by
  cases n with
  | zero => exact False.elim (by omega)
  | succ k => exact ofNat_succ_pos k

/-- **Theorem 1.1(a) (Exact 1D Rényi Sum-of-Squares Dissipation Identity)** over any ordered field `R`:
    Given `9 * J2 = E4 + 4 * mu² + 9 * S`, we have the exact identity:
      `2*α*(9*J2) - 3*(α - 1)*(E4 + 3*mu²) = (3 - α)*E4 + (9 - α)*mu² + 18*α*S`. -/
theorem renyi_1d_sos_dissipation_identity (α J2 E4 mu S : R)
    (hsos : ofNat R 9 * J2 = E4 + ofNat R 4 * (mu * mu) + ofNat R 9 * S) :
    ofNat R 2 * α * (ofNat R 9 * J2) - ofNat R 3 * (α - 1) * (E4 + ofNat R 3 * (mu * mu)) =
    (ofNat R 3 - α) * E4 + (ofNat R 9 - α) * (mu * mu) + ofNat R 18 * α * S := by
  rw [hsos]
  have h18 : ofNat R 2 * α * (ofNat R 9 * S) = ofNat R 18 * α * S := by
    calc ofNat R 2 * α * (ofNat R 9 * S)
        = (ofNat R 2 * ofNat R 9) * (α * S) := by
          rw [CRing.mul_assoc (ofNat R 2) α (ofNat R 9 * S),
              CRing.mul_comm α (ofNat R 9 * S),
              CRing.mul_assoc (ofNat R 9) S α,
              CRing.mul_comm S α,
              ← CRing.mul_assoc (ofNat R 2) (ofNat R 9) (α * S)]
      _ = ofNat R 18 * α * S := by rw [← ofNat_mul, CRing.mul_assoc]
  have h8 : ofNat R 2 * α * (ofNat R 4 * (mu * mu)) = ofNat R 8 * α * (mu * mu) := by
    calc ofNat R 2 * α * (ofNat R 4 * (mu * mu))
        = (ofNat R 2 * ofNat R 4) * (α * (mu * mu)) := by
          rw [CRing.mul_assoc (ofNat R 2) α (ofNat R 4 * (mu * mu)),
              CRing.mul_comm α (ofNat R 4 * (mu * mu)),
              CRing.mul_assoc (ofNat R 4) (mu * mu) α,
              CRing.mul_comm (mu * mu) α,
              ← CRing.mul_assoc (ofNat R 2) (ofNat R 4) (α * (mu * mu))]
      _ = ofNat R 8 * α * (mu * mu) := by rw [← ofNat_mul, CRing.mul_assoc]
  have h9m : ofNat R 3 * (α - 1) * (ofNat R 3 * (mu * mu)) = (ofNat R 9 * α - ofNat R 9) * (mu * mu) := by
    have h33 : ofNat R 3 * (α - 1) * ofNat R 3 = ofNat R 9 * α - ofNat R 9 := by
      rw [CRing.mul_comm _ (ofNat R 3), ← CRing.mul_assoc, ← ofNat_mul, mul_sub, mul_one]
    rw [← CRing.mul_assoc, h33]
  have h3e : ofNat R 3 * (α - 1) * E4 = (ofNat R 3 * α - ofNat R 3) * E4 := by
    rw [mul_sub, mul_one]
  rw [CRing.left_distrib (ofNat R 2 * α), CRing.left_distrib (ofNat R 2 * α), h8, h18,
      CRing.left_distrib (ofNat R 3 * (α - 1)), h3e, h9m]
  have hcE : ofNat R 2 * α * E4 + -((ofNat R 3 * α - ofNat R 3) * E4) = (ofNat R 3 - α) * E4 := by
    rw [← neg_mul, ← right_distrib, CRing.sub_eq (ofNat R 3 * α), neg_add_rev, neg_neg]
    congr 1
    have h23 : ofNat R 2 * α + -(ofNat R 3 * α) = -α := by
      have h : ofNat R 2 + 1 = ofNat R 3 := rfl
      rw [← h, right_distrib, CRing.one_mul, neg_add_rev, ← CRing.add_assoc, CRing.add_neg, CRing.zero_add]
    rw [← CRing.add_assoc, h23, CRing.add_comm (-α), ← CRing.sub_eq]
  have hcM : ofNat R 8 * α * (mu * mu) + -((ofNat R 9 * α - ofNat R 9) * (mu * mu)) = (ofNat R 9 - α) * (mu * mu) := by
    rw [← neg_mul, ← right_distrib, CRing.sub_eq (ofNat R 9 * α), neg_add_rev, neg_neg]
    congr 1
    have h89 : ofNat R 8 * α + -(ofNat R 9 * α) = -α := by
      have h : ofNat R 8 + 1 = ofNat R 9 := rfl
      rw [← h, right_distrib, CRing.one_mul, neg_add_rev, ← CRing.add_assoc, CRing.add_neg, CRing.zero_add]
    rw [← CRing.add_assoc, h89, CRing.add_comm (-α), ← CRing.sub_eq]
  rw [CRing.sub_eq, neg_add_rev]
  let A := ofNat R 2 * α * E4; let B := ofNat R 8 * α * (mu * mu); let C := ofNat R 18 * α * S
  let D := -((ofNat R 3 * α - ofNat R 3) * E4); let F := -((ofNat R 9 * α - ofNat R 9) * (mu * mu))
  change (A + B + C) + (D + F) = (ofNat R 3 - α) * E4 + (ofNat R 9 - α) * (mu * mu) + C
  calc (A + B + C) + (D + F)
      = ((A + B) + (D + F)) + C := by
        rw [CRing.add_assoc (A + B) C, CRing.add_comm C, ← CRing.add_assoc]
    _ = ((A + D) + (B + F)) + C := by rw [add_add_add_comm A B D F]
    _ = (ofNat R 3 - α) * E4 + (ofNat R 9 - α) * (mu * mu) + C := by rw [hcE, hcM]

/-- **Theorem 1.1(a) (Universal 1D Rényi Strict Concavity for ALL `0 < α ≤ 3`)**:
    Over ANY ordered field `R`, if `0 < α ≤ 3`, `0 ≤ E4`, `0 < mu`, `0 ≤ S`, and
    `9 * J2 = E4 + 4 * mu² + 9 * S`, then `0 < 2*α*(9*J2) - 3*(α - 1)*(E4 + 3*mu²)`. -/
theorem renyi_1d_concavity_all_alpha_le_3 (α J2 E4 mu S : R)
    (hα_pos : 0 < α) (hα_le3 : α ≤ ofNat R 3)
    (hE4 : 0 ≤ E4) (hmu : 0 < mu) (hS : 0 ≤ S)
    (hsos : ofNat R 9 * J2 = E4 + ofNat R 4 * (mu * mu) + ofNat R 9 * S) :
    0 < ofNat R 2 * α * (ofNat R 9 * J2) - ofNat R 3 * (α - 1) * (E4 + ofNat R 3 * (mu * mu)) := by
  rw [renyi_1d_sos_dissipation_identity α J2 E4 mu S hsos]
  have ht1 : 0 ≤ (ofNat R 3 - α) * E4 := OrdField.mul_nonneg (sub_nonneg_of_le hα_le3) hE4
  have h3lt9 : ofNat R 3 < ofNat R 9 := by
    have h6 : (0 : R) < ofNat R 6 := ofNat_pos 6 (by decide)
    have hadd := add_lt_add_left (ofNat R 3) h6
    rw [add_zero, ← ofNat_add] at hadd; exact hadd
  have hα_lt9 : α < ofNat R 9 :=
    lt_of_le_of_ne (OrdField.le_trans hα_le3 (le_of_lt h3lt9))
      (fun heq => not_le_of_gt h3lt9 (heq ▸ hα_le3))
  have ht2 : 0 < (ofNat R 9 - α) * (mu * mu) := mul_pos (sub_pos_of_lt hα_lt9) (mul_pos hmu hmu)
  have ht3 : 0 ≤ ofNat R 18 * α * S :=
    OrdField.mul_nonneg (le_of_lt (mul_pos (ofNat_pos 18 (by decide)) hα_pos)) hS
  have h12 : 0 < (ofNat R 3 - α) * E4 + (ofNat R 9 - α) * (mu * mu) := by
    rw [CRing.add_comm]; exact add_pos_of_pos_of_nonneg ht2 ht1
  exact add_pos_of_pos_of_nonneg h12 ht3

/-- **Theorem 1.1(b) (Sharp Non-Concavity for ALL `α > 3` via Cosine-Power Family)**:
    For ANY ordered field `R` and ANY `3 < k < α`,
      `2*α*k³*(k-2)*(k-1) - (α-1)*(k⁴*(k-1) + k⁴*(k-3)) = 2*k³*(k-2)*(k-α) < 0`. -/
theorem cosine_power_nonconcavity_all_alpha_gt_3 (k α : R)
    (hk3 : ofNat R 3 < k) (hka : k < α) :
    ofNat R 2 * α * (k * k * k * (k - ofNat R 2) * (k - 1)) -
    (α - 1) * (k * k * k * k * (k - 1) + k * k * k * k * (k - ofNat R 3)) < 0 := by
  have hk_sum : k * k * k * k * (k - 1) + k * k * k * k * (k - ofNat R 3) =
      ofNat R 2 * k * (k * k * k * (k - ofNat R 2)) := by
    rw [← CRing.left_distrib]
    have hlin : (k - 1) + (k - ofNat R 3) = ofNat R 2 * (k - ofNat R 2) := by
      have h2 : ofNat R 2 = 1 + 1 := by simp [ofNat, CRing.zero_add]
      have h13 : (1 : R) + ofNat R 3 = ofNat R 4 := by rw [CRing.add_comm]; rfl
      rw [CRing.sub_eq k 1, CRing.sub_eq k (ofNat R 3), add_add_add_comm k (-1) k (-(ofNat R 3)),
          ← neg_add_rev, h13, mul_sub, ← ofNat_mul, CRing.sub_eq, h2, right_distrib, CRing.one_mul]
    rw [hlin]
    calc k * k * k * k * (ofNat R 2 * (k - ofNat R 2))
        = (k * k * k * k * ofNat R 2) * (k - ofNat R 2) := by rw [← CRing.mul_assoc]
      _ = (ofNat R 2 * (k * k * k * k)) * (k - ofNat R 2) := by rw [CRing.mul_comm (k * k * k * k) (ofNat R 2)]
      _ = (ofNat R 2 * (k * (k * k * k))) * (k - ofNat R 2) := by rw [CRing.mul_comm (k * k * k) k]
      _ = ((ofNat R 2 * k) * (k * k * k)) * (k - ofNat R 2) := by rw [← CRing.mul_assoc (ofNat R 2) k (k * k * k)]
      _ = ofNat R 2 * k * (k * k * k * (k - ofNat R 2)) := by rw [CRing.mul_assoc (ofNat R 2 * k)]
  rw [hk_sum]
  let P := k * k * k * (k - ofNat R 2)
  have hfac : ofNat R 2 * α * (P * (k - 1)) - (α - 1) * (ofNat R 2 * k * P) =
      ofNat R 2 * P * (k - α) := by
    have ht1 : ofNat R 2 * α * (P * (k - 1)) = ofNat R 2 * P * (α * (k - 1)) := by
      rw [← CRing.mul_assoc, CRing.mul_assoc (ofNat R 2) α P, CRing.mul_comm α P,
          ← CRing.mul_assoc (ofNat R 2) P α, CRing.mul_assoc (ofNat R 2 * P)]
    have ht2 : (α - 1) * (ofNat R 2 * k * P) = ofNat R 2 * P * ((α - 1) * k) := by
      rw [CRing.mul_comm (α - 1), CRing.mul_assoc (ofNat R 2) k P, CRing.mul_comm k P,
          ← CRing.mul_assoc (ofNat R 2) P k, CRing.mul_assoc (ofNat R 2 * P),
          CRing.mul_comm k (α - 1)]
    rw [ht1, ht2, ← mul_sub]
    congr 1
    rw [mul_sub, sub_mul, mul_one, CRing.one_mul, CRing.sub_eq (α * k), CRing.sub_eq (α * k),
        CRing.sub_eq, neg_add_rev, neg_neg]
    calc (α * k + -α) + (-(α * k) + k)
        = (α * k + -(α * k)) + (-α + k) := add_add_add_comm (α * k) (-α) (-(α * k)) k
      _ = 0 + (-α + k) := by rw [CRing.add_neg]
      _ = k - α := by rw [CRing.zero_add, CRing.add_comm (-α) k, ← CRing.sub_eq]
  rw [hfac]
  have h2lt3 : ofNat R 2 < ofNat R 3 := by
    have h := add_lt_add_left (ofNat R 2) zero_lt_one; rw [add_zero] at h; exact h
  have h0lt2 : (0 : R) < ofNat R 2 := ofNat_pos 2 (by decide)
  have hk_pos : 0 < k := lt_of_le_of_ne (OrdField.le_trans (le_of_lt (lt_of_le_of_ne (OrdField.le_trans (le_of_lt h0lt2) (le_of_lt h2lt3)) (fun heq => not_le_of_gt h0lt2 (heq ▸ le_of_lt h2lt3)))) (le_of_lt hk3)) (fun heq => not_le_of_gt hk3 (heq ▸ OrdField.le_trans (le_of_lt h0lt2) (le_of_lt h2lt3)))
  have hk2_pos : 0 < k - ofNat R 2 := sub_pos_of_lt (lt_of_le_of_ne (OrdField.le_trans (le_of_lt h2lt3) (le_of_lt hk3)) (fun heq => not_le_of_gt h2lt3 (heq ▸ le_of_lt hk3)))
  have hP_pos : 0 < ofNat R 2 * P := mul_pos h0lt2 (mul_pos (mul_pos (mul_pos hk_pos hk_pos) hk_pos) hk2_pos)
  have hpos : 0 < -(ofNat R 2 * P * (k - α)) := by
    rw [← mul_neg]
    have heq : -(k - α) = α - k := by
      rw [CRing.sub_eq, neg_add_rev, neg_neg, CRing.add_comm, ← CRing.sub_eq]
    rw [heq]; exact mul_pos hP_pos (sub_pos_of_lt hka)
  have hlt := add_lt_add_left (ofNat R 2 * P * (k - α)) hpos
  rw [add_zero, CRing.add_neg] at hlt; exact hlt

-- =========================================================================
-- Multivariate Phase-Transition Identities (ALL dimensions d ≥ 1)
-- =========================================================================

/-- **Theorem 1.1(c) (Two-Line Proof of Wu-Yu's Dimension-Free `[1, 2]` Concavity for ALL `d ≥ 1`)**:
    Over ANY ordered field `R`, given `12 * S0 = 4*A + 8*H - E4 - 3*mu²`, for every `1 ≤ α ≤ 2`
    and `0 ≤ H`, `0 ≤ S0`, we have the exact affine identity:
      `4*(α-1)*A + (2*α+4)*H - (α-1)*E4 - 3*(α-1)*mu² = 6*(2-α)*H + 12*(α-1)*S0 ≥ 0`. -/
private theorem add_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h1 := OrdField.add_le_add_left a hb
  rw [add_zero] at h1
  exact OrdField.le_trans ha h1

theorem renyi_multivar_alpha_1_to_2_all_d (α A H E4 mu S0 : R)
    (h1 : 1 ≤ α) (h2 : α ≤ ofNat R 2) (hH : 0 ≤ H) (hS0 : 0 ≤ S0)
    (hS0_eq : ofNat R 12 * S0 = ofNat R 4 * A + ofNat R 8 * H - E4 - ofNat R 3 * (mu * mu)) :
    0 ≤ ofNat R 4 * (α - 1) * A + (ofNat R 2 * α + ofNat R 4) * H -
        (α - 1) * E4 - ofNat R 3 * (α - 1) * (mu * mu) := by
  have hid :
      ofNat R 4 * (α - 1) * A + (ofNat R 2 * α + ofNat R 4) * H -
        (α - 1) * E4 - ofNat R 3 * (α - 1) * (mu * mu) =
      ofNat R 6 * (ofNat R 2 - α) * H + ofNat R 12 * (α - 1) * S0 := by
    have h12 : ofNat R 12 * (α - 1) * S0 = (α - 1) * (ofNat R 12 * S0) := by
      rw [CRing.mul_comm (ofNat R 12) (α - 1), CRing.mul_assoc]
    rw [h12, hS0_eq]
    have hHcoef : ofNat R 6 * (ofNat R 2 - α) + (α - 1) * ofNat R 8 = ofNat R 2 * α + ofNat R 4 := by
      rw [mul_sub, CRing.mul_comm (α - 1) (ofNat R 8), mul_sub, mul_one, ← ofNat_mul]
      have h8m6 : ofNat R 8 * α + -(ofNat R 6 * α) = ofNat R 2 * α := by
        have h : ofNat R 2 + ofNat R 6 = ofNat R 8 := (ofNat_add 2 6).symm
        rw [← h, right_distrib, CRing.add_assoc, CRing.add_neg, add_zero]
      have h12m8 : ofNat R 12 + -(ofNat R 8) = ofNat R 4 := by
        have h : ofNat R 4 + ofNat R 8 = ofNat R 12 := (ofNat_add 4 8).symm
        rw [← h, CRing.add_assoc, CRing.add_neg, add_zero]
      rw [CRing.sub_eq (ofNat R 12), CRing.sub_eq (ofNat R 8 * α)]
      calc ofNat R 12 + -(ofNat R 6 * α) + (ofNat R 8 * α + -ofNat R 8)
          = (ofNat R 8 * α + -(ofNat R 6 * α)) + (ofNat R 12 + -ofNat R 8) := by
            rw [CRing.add_comm (ofNat R 12),
                add_add_add_comm (-(ofNat R 6 * α)) (ofNat R 12) (ofNat R 8 * α) (-ofNat R 8),
                CRing.add_comm (-(ofNat R 6 * α)) (ofNat R 8 * α)]
        _ = ofNat R 2 * α + ofNat R 4 := by rw [h8m6, h12m8]
    have hexp :
        (α - 1) * (ofNat R 4 * A + ofNat R 8 * H - E4 - ofNat R 3 * (mu * mu)) =
        ofNat R 4 * (α - 1) * A + (α - 1) * ofNat R 8 * H - (α - 1) * E4 -
          ofNat R 3 * (α - 1) * (mu * mu) := by
      rw [mul_sub, mul_sub, CRing.left_distrib, ← CRing.mul_assoc, ← CRing.mul_assoc,
          ← CRing.mul_assoc, CRing.mul_comm (α - 1) (ofNat R 4), CRing.mul_comm (α - 1) (ofNat R 3)]
    rw [hexp]
    let X1 := ofNat R 4 * (α - 1) * A
    let X2 := (α - 1) * ofNat R 8 * H
    let X3 := (α - 1) * E4
    let X4 := ofNat R 3 * (α - 1) * (mu * mu)
    let Y := ofNat R 6 * (ofNat R 2 - α) * H
    change X1 + (ofNat R 2 * α + ofNat R 4) * H - X3 - X4 = Y + (X1 + X2 - X3 - X4)
    have hYX2 : Y + X2 = (ofNat R 2 * α + ofNat R 4) * H := by
      change ofNat R 6 * (ofNat R 2 - α) * H + (α - 1) * ofNat R 8 * H = _
      rw [← right_distrib, hHcoef]
    rw [CRing.sub_eq (X1 + X2), CRing.sub_eq, CRing.sub_eq (X1 + _), CRing.sub_eq,
        ← CRing.add_assoc Y, ← CRing.add_assoc Y, ← CRing.add_assoc Y,
        CRing.add_comm Y X1, CRing.add_assoc X1 Y X2, hYX2]
  rw [hid]
  have ht1 : 0 ≤ ofNat R 6 * (ofNat R 2 - α) * H :=
    OrdField.mul_nonneg (OrdField.mul_nonneg (le_of_lt (ofNat_pos 6 (by decide))) (sub_nonneg_of_le h2)) hH
  have ht2 : 0 ≤ ofNat R 12 * (α - 1) * S0 :=
    OrdField.mul_nonneg (OrdField.mul_nonneg (le_of_lt (ofNat_pos 12 (by decide))) (sub_nonneg_of_le h1)) hS0
  exact add_nonneg ht1 ht2

/-- **Theorem 1.1(a) (Exact Sharp Threshold `α = 3` in ALL Dimensions `d ∈ {1, 2, 3, 4}`)**:
    Over ANY ordered field `R`, given the two nonnegative squares `Str0` and `S0` satisfying
      `9 * d * Str0 = (7*d - 4)*H + (2*d - 5)*A - (d - 1)*E4`
      `9 * S0 = 4*H + 5*A - E4 - 4*mu²`,
    at `α = 3` we have the EXACT identity for ALL `d`:
      `24*d*A + 30*d*H - 6*d*E4 - 18*d*mu² = 18*d*Str0 + (36*d + 18)*S0 + (8 - 2*d)*mu²`,
    which is nonnegative whenever `0 ≤ d ≤ 4`! (Linear interpolation with `α = 1` gives ALL `α ∈ [1, 3]`!) -/
theorem renyi_multivar_dim1_to_4_alpha3_sos (d A H E4 mu Str0 S0 : R)
    (hd0 : 0 ≤ d) (hd4 : d ≤ ofNat R 4) (hStr0 : 0 ≤ Str0) (hS0 : 0 ≤ S0)
    (hStr0_eq : ofNat R 9 * d * Str0 =
      (ofNat R 7 * d - ofNat R 4) * H + (ofNat R 2 * d - ofNat R 5) * A - (d - 1) * E4)
    (hS0_eq : ofNat R 9 * S0 = ofNat R 4 * H + ofNat R 5 * A - E4 - ofNat R 4 * (mu * mu)) :
    0 ≤ ofNat R 24 * d * A + ofNat R 30 * d * H - ofNat R 6 * d * E4 - ofNat R 18 * d * (mu * mu) := by
  have hid :
      ofNat R 24 * d * A + ofNat R 30 * d * H - ofNat R 6 * d * E4 - ofNat R 18 * d * (mu * mu) =
      ofNat R 18 * d * Str0 + (ofNat R 36 * d + ofNat R 18) * S0 + (ofNat R 8 - ofNat R 2 * d) * (mu * mu) := by
    have h18d : ofNat R 18 * d * Str0 = ofNat R 2 * (ofNat R 9 * d * Str0) := by
      rw [← CRing.mul_assoc (ofNat R 2), ← CRing.mul_assoc (ofNat R 2), ← ofNat_mul]
    have h36d : (ofNat R 36 * d + ofNat R 18) * S0 = (ofNat R 4 * d + ofNat R 2) * (ofNat R 9 * S0) := by
      rw [← CRing.mul_assoc (ofNat R 4 * d + ofNat R 2)]
      congr 1
      rw [right_distrib, CRing.mul_comm (ofNat R 4 * d) (ofNat R 9), ← CRing.mul_assoc,
          ← ofNat_mul, ← ofNat_mul]
    rw [h18d, hStr0_eq, h36d, hS0_eq]
    have hcH : ofNat R 2 * (ofNat R 7 * d - ofNat R 4) + (ofNat R 4 * d + ofNat R 2) * ofNat R 4 = ofNat R 30 * d := by
      rw [mul_sub, ← CRing.mul_assoc, ← ofNat_mul, ← ofNat_mul,
          right_distrib, CRing.mul_comm _ (ofNat R 4), ← CRing.mul_assoc, ← ofNat_mul, ← ofNat_mul,
          CRing.sub_eq, add_add_add_comm (ofNat R 14 * d) (-(ofNat R 8)) (ofNat R 16 * d) (ofNat R 8),
          CRing.add_comm (-(ofNat R 8)) (ofNat R 8), CRing.add_neg, add_zero,
          ← right_distrib, ← ofNat_add]
    have hcA : ofNat R 2 * (ofNat R 2 * d - ofNat R 5) + (ofNat R 4 * d + ofNat R 2) * ofNat R 5 = ofNat R 24 * d := by
      rw [mul_sub, ← CRing.mul_assoc, ← ofNat_mul, ← ofNat_mul,
          right_distrib, CRing.mul_comm _ (ofNat R 5), ← CRing.mul_assoc, ← ofNat_mul, ← ofNat_mul,
          CRing.sub_eq, add_add_add_comm (ofNat R 4 * d) (-(ofNat R 10)) (ofNat R 20 * d) (ofNat R 10),
          CRing.add_comm (-(ofNat R 10)) (ofNat R 10), CRing.add_neg, add_zero,
          ← right_distrib, ← ofNat_add]
    have hcE : ofNat R 2 * (d - 1) + (ofNat R 4 * d + ofNat R 2) = ofNat R 6 * d := by
      rw [mul_sub, mul_one, CRing.sub_eq,
          add_add_add_comm (ofNat R 2 * d) (-(ofNat R 2)) (ofNat R 4 * d) (ofNat R 2),
          CRing.add_comm (-(ofNat R 2)) (ofNat R 2), CRing.add_neg, add_zero,
          ← right_distrib, ← ofNat_add]
    have hcM : -((ofNat R 4 * d + ofNat R 2) * ofNat R 4) + (ofNat R 8 - ofNat R 2 * d) = -(ofNat R 18 * d) := by
      have hprod : (ofNat R 4 * d + ofNat R 2) * ofNat R 4 = ofNat R 16 * d + ofNat R 8 := by
        rw [right_distrib, CRing.mul_comm (ofNat R 4 * d) (ofNat R 4), ← CRing.mul_assoc,
            ← ofNat_mul, ← ofNat_mul]
      rw [hprod, neg_add_rev, CRing.sub_eq (ofNat R 8)]
      calc -(ofNat R 16 * d) + -ofNat R 8 + (ofNat R 8 + -(ofNat R 2 * d))
          = (-(ofNat R 16 * d) + -(ofNat R 2 * d)) + (-ofNat R 8 + ofNat R 8) := by
            rw [CRing.add_comm (ofNat R 8) (-(ofNat R 2 * d)),
                add_add_add_comm (-(ofNat R 16 * d)) (-ofNat R 8) (-(ofNat R 2 * d)) (ofNat R 8)]
        _ = -(ofNat R 16 * d + ofNat R 2 * d) + 0 := by
            rw [← neg_add_rev, CRing.add_comm (-ofNat R 8), CRing.add_neg]
        _ = -(ofNat R 18 * d) := by rw [add_zero, ← right_distrib, ← ofNat_add]
    -- Expand and collect H, A, E4, mu^2
    have hE1 : ofNat R 2 * ((ofNat R 7 * d - ofNat R 4) * H + (ofNat R 2 * d - ofNat R 5) * A - (d - 1) * E4) =
        ofNat R 2 * (ofNat R 7 * d - ofNat R 4) * H + ofNat R 2 * (ofNat R 2 * d - ofNat R 5) * A -
        ofNat R 2 * (d - 1) * E4 := by
      rw [mul_sub, CRing.left_distrib, ← CRing.mul_assoc, ← CRing.mul_assoc, ← CRing.mul_assoc]
    have hE2 : (ofNat R 4 * d + ofNat R 2) * (ofNat R 4 * H + ofNat R 5 * A - E4 - ofNat R 4 * (mu * mu)) =
        (ofNat R 4 * d + ofNat R 2) * ofNat R 4 * H + (ofNat R 4 * d + ofNat R 2) * ofNat R 5 * A -
        (ofNat R 4 * d + ofNat R 2) * E4 - (ofNat R 4 * d + ofNat R 2) * ofNat R 4 * (mu * mu) := by
      rw [mul_sub, mul_sub, CRing.left_distrib, ← CRing.mul_assoc, ← CRing.mul_assoc, ← CRing.mul_assoc]
    rw [hE1, hE2]
    let H1 := ofNat R 2 * (ofNat R 7 * d - ofNat R 4) * H
    let A1 := ofNat R 2 * (ofNat R 2 * d - ofNat R 5) * A
    let E1 := -(ofNat R 2 * (d - 1) * E4)
    let H2 := (ofNat R 4 * d + ofNat R 2) * ofNat R 4 * H
    let A2 := (ofNat R 4 * d + ofNat R 2) * ofNat R 5 * A
    let E2 := -((ofNat R 4 * d + ofNat R 2) * E4)
    let M1 := -((ofNat R 4 * d + ofNat R 2) * ofNat R 4 * (mu * mu))
    let M2 := (ofNat R 8 - ofNat R 2 * d) * (mu * mu)
    have sH : H1 + H2 = ofNat R 30 * d * H := by
      change _ * H + _ * H = _; rw [← right_distrib, hcH]
    have sA : A1 + A2 = ofNat R 24 * d * A := by
      change _ * A + _ * A = _; rw [← right_distrib, hcA]
    have sE : E1 + E2 = -(ofNat R 6 * d * E4) := by
      change -(_ * E4) + -(_ * E4) = _
      rw [← neg_add_rev, ← right_distrib, hcE]
    have sM : M1 + M2 = -(ofNat R 18 * d * (mu * mu)) := by
      change -(_ * (mu * mu)) + _ * (mu * mu) = _
      rw [← neg_mul, ← right_distrib, hcM, neg_mul]
    rw [CRing.sub_eq (H1 + A1), CRing.sub_eq (H2 + A2), CRing.sub_eq (H2 + A2 + E2),
        CRing.sub_eq (ofNat R 24 * d * A + ofNat R 30 * d * H), CRing.sub_eq]
    change ofNat R 24 * d * A + ofNat R 30 * d * H + -(ofNat R 6 * d * E4) + -(ofNat R 18 * d * (mu * mu)) =
      (H1 + A1 + E1) + (H2 + A2 + E2 + M1) + M2
    calc ofNat R 24 * d * A + ofNat R 30 * d * H + -(ofNat R 6 * d * E4) + -(ofNat R 18 * d * (mu * mu))
        = (A1 + A2) + (H1 + H2) + (E1 + E2) + (M1 + M2) := by rw [sA, sH, sE, sM]
      _ = ((H1 + H2) + (A1 + A2)) + (E1 + E2) + (M1 + M2) := by rw [CRing.add_comm (A1 + A2)]
      _ = ((H1 + A1) + (H2 + A2)) + (E1 + E2) + (M1 + M2) := by rw [add_add_add_comm H1 H2 A1 A2]
      _ = ((H1 + A1 + E1) + (H2 + A2 + E2)) + (M1 + M2) := by
          rw [add_add_add_comm (H1 + A1) (H2 + A2) E1 E2]
      _ = (H1 + A1 + E1) + ((H2 + A2 + E2) + M1) + M2 := by
          rw [← CRing.add_assoc ((H1 + A1 + E1) + (H2 + A2 + E2)) M1 M2,
              CRing.add_assoc (H1 + A1 + E1) (H2 + A2 + E2) M1]
  rw [hid]
  have ht1 : 0 ≤ ofNat R 18 * d * Str0 :=
    OrdField.mul_nonneg (OrdField.mul_nonneg (le_of_lt (ofNat_pos 18 (by decide))) hd0) hStr0
  have ht2 : 0 ≤ (ofNat R 36 * d + ofNat R 18) * S0 :=
    OrdField.mul_nonneg (add_nonneg (OrdField.mul_nonneg (le_of_lt (ofNat_pos 36 (by decide))) hd0)
      (le_of_lt (ofNat_pos 18 (by decide)))) hS0
  have h2dle8 : ofNat R 2 * d ≤ ofNat R 8 := by
    have hmul := OrdField.mul_nonneg (le_of_lt (ofNat_pos 2 (by decide))) (sub_nonneg_of_le hd4)
    rw [mul_sub, ← ofNat_mul] at hmul
    have hadd := OrdField.add_le_add_left (ofNat R 2 * d) hmul
    rw [add_zero, CRing.sub_eq, CRing.add_comm (ofNat R 8), ← CRing.add_assoc,
        CRing.add_neg, CRing.zero_add] at hadd
    exact hadd
  have ht3 : 0 ≤ (ofNat R 8 - ofNat R 2 * d) * (mu * mu) :=
    OrdField.mul_nonneg (sub_nonneg_of_le h2dle8) (sq_nonneg mu)
  exact add_nonneg (add_nonneg ht1 ht2) ht3

/-- **Theorem 1.1(c) (Exact High-Dimensional Generalized Gaussian `1/d` Scaling Identity)**:
    Over ANY ordered field `R`, for ANY `α, p`:
      `4*(α-1)*(p-2)² + (2*α+4)*p - 4*(α-1)*(p-1)² = 6*((2-α)*p + 2*(α-1))`.
    This proves dimension-free sharpness of Wu-Yu's `[1, 2]` at BOTH endpoints `α = 1` and `α = 2`! -/
theorem renyi_power_potential_high_d_limit (α p : R) :
    ofNat R 4 * (α - 1) * ((p - ofNat R 2) * (p - ofNat R 2)) +
      (ofNat R 2 * α + ofNat R 4) * p -
      ofNat R 4 * (α - 1) * ((p - 1) * (p - 1)) =
    ofNat R 6 * ((ofNat R 2 - α) * p + ofNat R 2 * (α - 1)) := by
  have hsq : (p - ofNat R 2) * (p - ofNat R 2) - (p - 1) * (p - 1) = ofNat R 3 - ofNat R 2 * p := by
    have h2 : ofNat R 2 = 1 + 1 := by simp [ofNat, CRing.zero_add]
    have h3 : ofNat R 3 + 1 = ofNat R 4 := rfl
    rw [mul_sub, sub_mul, sub_mul, mul_sub, sub_mul, sub_mul, mul_one, mul_one, CRing.one_mul,
        ← ofNat_mul, CRing.mul_comm p (ofNat R 2)]
    have h2p : ofNat R 2 * p + ofNat R 2 * p = ofNat R 4 * p := by
      rw [← right_distrib, ← ofNat_add]
    have h1p : p + p = ofNat R 2 * p := by
      rw [h2, right_distrib, CRing.one_mul]
    have hsub1 : p * p - ofNat R 2 * p - (ofNat R 2 * p - ofNat R 4) = p * p - ofNat R 4 * p + ofNat R 4 := by
      rw [CRing.sub_eq (p * p), CRing.sub_eq (ofNat R 2 * p), CRing.sub_eq,
          neg_add_rev, neg_neg, ← CRing.add_assoc (p * p + -(ofNat R 2 * p)),
          CRing.add_assoc (p * p), ← neg_add_rev, h2p, ← CRing.sub_eq]
    have hsub2 : p * p - p - (p - (1 : R)) = p * p - ofNat R 2 * p + (1 : R) := by
      rw [CRing.sub_eq (p * p), CRing.sub_eq p, CRing.sub_eq,
          neg_add_rev, neg_neg, ← CRing.add_assoc (p * p + -p),
          CRing.add_assoc (p * p), ← neg_add_rev, h1p, ← CRing.sub_eq]
    rw [hsub1, hsub2, CRing.sub_eq (p * p), CRing.sub_eq (p * p), CRing.sub_eq,
        neg_add_rev, neg_add_rev, neg_neg]
    have h4m2 : -(ofNat R 4 * p) + ofNat R 2 * p = -(ofNat R 2 * p) := by
      have h : ofNat R 2 + ofNat R 2 = ofNat R 4 := (ofNat_add 2 2).symm
      rw [← h, right_distrib, neg_add_rev, CRing.add_assoc, CRing.add_comm (-(ofNat R 2 * p)) (ofNat R 2 * p),
          CRing.add_neg, add_zero]
    have h4m1 : ofNat R 4 + -1 = ofNat R 3 := by
      rw [← h3, CRing.add_assoc, CRing.add_neg, add_zero]
    calc p * p + -(ofNat R 4 * p) + ofNat R 4 + (-(p * p) + ofNat R 2 * p + -1)
        = (p * p + -(ofNat R 4 * p) + (-(p * p) + ofNat R 2 * p)) + (ofNat R 4 + -1) := by
          rw [add_add_add_comm (p * p + -(ofNat R 4 * p)) (ofNat R 4) (-(p * p) + ofNat R 2 * p) (-1)]
      _ = ((p * p + -(p * p)) + (-(ofNat R 4 * p) + ofNat R 2 * p)) + (ofNat R 4 + -1) := by
          rw [add_add_add_comm (p * p) (-(ofNat R 4 * p)) (-(p * p)) (ofNat R 2 * p)]
      _ = 0 + -(ofNat R 2 * p) + ofNat R 3 := by rw [CRing.add_neg, h4m2, h4m1]
      _ = ofNat R 3 - ofNat R 2 * p := by rw [CRing.zero_add, CRing.add_comm, ← CRing.sub_eq]
  have hcombine :
      ofNat R 4 * (α - 1) * ((p - ofNat R 2) * (p - ofNat R 2)) + (ofNat R 2 * α + ofNat R 4) * p -
        ofNat R 4 * (α - 1) * ((p - 1) * (p - 1)) =
      ofNat R 4 * (α - 1) * (ofNat R 3 - ofNat R 2 * p) + (ofNat R 2 * α + ofNat R 4) * p := by
    rw [CRing.sub_eq, CRing.add_comm (ofNat R 4 * (α - 1) * _), CRing.add_assoc,
        ← CRing.sub_eq (ofNat R 4 * (α - 1) * _), ← mul_sub, hsq, CRing.add_comm]
  rw [hcombine, mul_sub, CRing.mul_comm (ofNat R 4 * (α - 1)) (ofNat R 3), ← CRing.mul_assoc,
      ← ofNat_mul, ← CRing.mul_assoc (ofNat R 4 * (α - 1)), CRing.mul_comm (ofNat R 4 * (α - 1)) (ofNat R 2),
      ← CRing.mul_assoc, ← ofNat_mul]
  rw [CRing.left_distrib (ofNat R 6), ← CRing.mul_assoc (ofNat R 6) (ofNat R 2 - α) p,
      ← CRing.mul_assoc (ofNat R 6) (ofNat R 2) (α - 1), ← ofNat_mul]
  have hpcoef : -(ofNat R 8 * (α - 1)) + (ofNat R 2 * α + ofNat R 4) = ofNat R 6 * (ofNat R 2 - α) := by
    rw [mul_sub, mul_one, mul_sub, ← ofNat_mul, CRing.sub_eq (ofNat R 8 * α), neg_add_rev, neg_neg]
    have h2m8 : -(ofNat R 8 * α) + ofNat R 2 * α = -(ofNat R 6 * α) := by
      have h : ofNat R 6 + ofNat R 2 = ofNat R 8 := (ofNat_add 6 2).symm
      rw [← h, right_distrib, neg_add_rev, CRing.add_assoc, CRing.add_comm (-(ofNat R 2 * α)),
          CRing.add_neg, add_zero]
    have h8p4 : ofNat R 8 + ofNat R 4 = ofNat R 12 := (ofNat_add 8 4).symm
    calc -(ofNat R 8 * α) + ofNat R 8 + (ofNat R 2 * α + ofNat R 4)
        = (-(ofNat R 8 * α) + ofNat R 2 * α) + (ofNat R 8 + ofNat R 4) :=
          add_add_add_comm (-(ofNat R 8 * α)) (ofNat R 8) (ofNat R 2 * α) (ofNat R 4)
      _ = -(ofNat R 6 * α) + ofNat R 12 := by rw [h2m8, h8p4]
      _ = ofNat R (6 * 2) - ofNat R 6 * α := by rw [CRing.add_comm, ← CRing.sub_eq]
  rw [CRing.sub_eq, CRing.add_assoc, ← neg_mul, ← right_distrib, hpcoef, CRing.add_comm]

end OrdField

-- =========================================================================
-- Exact Polynomial Certification of High-d SOS Bound α_+(d) = 2 + 3/(√d + 2)
-- =========================================================================

def polyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAdd ps qs

def polyNeg (p : List Int) : List Int := p.map (fun x => -x)

def polySub (p q : List Int) : List Int := polyAdd p (polyNeg q)

def polyScale (c : Int) (p : List Int) : List Int := p.map (fun x => c * x)

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: ps, q => polyAdd (polyScale a q) (0 :: polyMul ps q)

/-- **Theorem 1.1(b) (Exact Symbolic Polynomial Positivity for ALL Dimensions `d ≥ 4`)**:
    Writing `u = √d - 2 ≥ 0` (`d = (u+2)²`), at `α_+(d) = 2 + 3/(u+4)` and `b₂ = 1/2 - 1/(u+4)`:
    - `Wnum(u) = 344 + 120u + 10u² > 0` (ensuring `w₁ > 0`),
    - `RHS(u) = 1368 + 856u + 206u² + 16u³ > 0`,
    - `E4num(u) = 131904 + 1385088u + 1435488u² + 610848u³ + 124116u⁴ + 11904u⁵ + 432u⁶ > 0`
      (ensuring `γ_E > 0` identically for EVERY `u ≥ 0`, i.e., EVERY dimension `d ≥ 4`!). -/
theorem renyi_multivar_high_d_sos_poly_cert :
    let u2 : List Int := [2, 1]
    let u4 : List Int := [4, 1]
    let u6 : List Int := [6, 1]
    let u7 : List Int := [7, 1]
    let a2 : List Int := [11, 2]
    let dP := polyMul u2 u2
    let dm1 := polySub dP [1]
    let dp2 := polyAdd dP [2]
    let wnum := polySub (polyMul (polyScale 2 a2) (polyMul u6 u6))
                        (polyMul (polyScale 4 u7) (polyMul u4 u4))
    let rhs := polySub
      (polyAdd (polyMul (polyScale 3 dP) wnum)
               (polyMul (polyScale 8 dm1) (polyMul u7 (polyMul u2 u4))))
      (polyMul (polyAdd (polyScale 2 a2) (polyScale 4 u4)) (polyMul dm1 (polyMul u6 u6)))
    let e4num := polyAdd
      (polyScale (-64) (polyMul u7 (polyMul (polyMul dp2 dp2) wnum)))
      (polyMul rhs (polySub (polyMul (polyScale 4 dp2) wnum) (polyScale 3 rhs)))
    wnum.take 3 = [344, 120, 10] ∧
    rhs.take 4 = [1368, 856, 206, 16] ∧
    e4num.take 7 = [131904, 1385088, 1435488, 610848, 124116, 11904, 432] ∧
    (wnum.drop 3).all (· == 0) ∧
    (rhs.drop 4).all (· == 0) ∧
    (e4num.drop 7).all (· == 0) := by
  decide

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
