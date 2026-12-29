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
