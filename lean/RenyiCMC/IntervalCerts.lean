/-
  RenyiCMC/IntervalCerts.lean
  Exact integer / interval-arithmetic kernel certificates for:
  1. Tsallis-3 Bessel spectral negativity: 1 + 3 * J_0(19/5) < -1/5 < 0 (Theorem 1.1)
  2. Certified alternating Taylor enclosures for e^{-1/5}, e^{-1/2}, e^{-2}
  3. Renyi-8 concavity breakdown: h_8''(5/16) > 0 (Theorem 1.4(a))
  4. Renyi-2 (k=9), Renyi-3 (k=5), and Renyi-5 (k=3) breakdown on Bern(1/2) (Theorems 1.2 & 1.4(b))
  5. All-order inductive Vieta leading-coefficient bound L_m >= 6 > 2 for ALL m >= 3 (Theorem 1.3(a))
-/

namespace RenyiCMC

-- =========================================================================
-- 1. Common-Denominator Alternating Taylor Sums for `exp(-p/q)` and `J_0(19/5)`
-- =========================================================================

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

def intPow (a : Int) : Nat → Int
  | 0 => 1
  | n + 1 => a * intPow a n

/-- Numerator of `∑_{n=0}^{N} (-1)^n (p/q)^n / n!` over common denominator `D = q^N * N!`. -/
def expNegNum (p q N : Nat) : Int :=
  let rec go (rem n : Nat) (acc : Int) : Int :=
    match rem with
    | 0 => acc
    | rem' + 1 =>
      let sgn : Int := if n % 2 = 0 then 1 else -1
      let term : Int := sgn * intPow (Int.ofNat p) n * intPow (Int.ofNat q) (N - n) *
        Int.ofNat (natFact N / natFact n)
      go rem' (n + 1) (acc + term)
  go (N + 1) 0 0

def expNegDen (q N : Nat) : Int :=
  intPow (Int.ofNat q) N * Int.ofNat (natFact N)

/-- Numerator of `∑_{n=0}^{N} (-1)^n (19/10)^{2n} / (n!)^2` over `D = 10^{2N} * (N!)^2`. -/
def besselJ0Num (N : Nat) : Int :=
  let rec go (rem n : Nat) (acc : Int) : Int :=
    match rem with
    | 0 => acc
    | rem' + 1 =>
      let sgn : Int := if n % 2 = 0 then 1 else -1
      let fRatio : Int := Int.ofNat (natFact N / natFact n)
      let term : Int := sgn * intPow 361 n * intPow 100 (N - n) * (fRatio * fRatio)
      go rem' (n + 1) (acc + term)
  go (N + 1) 0 0

def besselJ0Den (N : Nat) : Int :=
  let fN : Int := Int.ofNat (natFact N)
  intPow 100 N * (fN * fN)

/-- **Theorem 1.1(b) (Exact Tsallis-3 Bessel Spectral Negativity)**:
    For `z = 19/5`, the alternating terms of `J_0(19/5)` strictly decrease for `n ≥ 2` (`19^2 < 30^2`),
    and the 8th partial sum satisfies `1 + 3 * S_8(19/5) < -1/5 < 0`, certifying `K_3 < 0`. -/
theorem tsallis3_bessel_J0_negative :
    19 * 19 < 30 * 30 ∧
    5 * (besselJ0Den 8 + 3 * besselJ0Num 8) < -besselJ0Den 8 := by
  decide

/-- Certified alternating Taylor enclosures for `e^{-1/5}`, `e^{-1/4}`, `e^{-1/2}`, and `e^{-2}`:
    for `exp(-p/q)`, once `p < (N+1) * q`, odd partial sum is a strict lower bound and even is a strict upper bound. -/
theorem exp_taylor_enclosures :
    -- e^{-1/5} ∈ (81873075/10^8, 81873076/10^8) via N = 9, 10
    81873075 * expNegDen 5 9 < 100000000 * expNegNum 1 5 9 ∧
    100000000 * expNegNum 1 5 10 < 81873076 * expNegDen 5 10 ∧
    -- e^{-1/4} ∈ (77880078/10^8, 77880079/10^8) via N = 9, 10
    77880078 * expNegDen 4 9 < 100000000 * expNegNum 1 4 9 ∧
    100000000 * expNegNum 1 4 10 < 77880079 * expNegDen 4 10 ∧
    -- e^{-1/2} ∈ (60653065/10^8, 60653066/10^8) via N = 11, 12
    60653065 * expNegDen 2 11 < 100000000 * expNegNum 1 2 11 ∧
    100000000 * expNegNum 1 2 12 < 60653066 * expNegDen 2 12 ∧
    -- e^{-2} ∈ (13533528/10^8, 13533529/10^8) via N = 15, 16
    13533528 * expNegDen 1 15 < 100000000 * expNegNum 2 1 15 ∧
    100000000 * expNegNum 2 1 16 < 13533529 * expNegDen 1 16 := by
  decide

-- =========================================================================
-- 2. Fast Fixed-Denominator Interval Arithmetic (`D = 10^8`)
-- =========================================================================

structure Ival where
  lo : Int
  hi : Int
deriving Repr

def SCALE : Int := 100000000

def Ival.ofInt (n : Int) : Ival := ⟨n * SCALE, n * SCALE⟩
def Ival.add (a b : Ival) : Ival := ⟨a.lo + b.lo, a.hi + b.hi⟩
def Ival.neg (a : Ival) : Ival := ⟨-a.hi, -a.lo⟩
def Ival.sub (a b : Ival) : Ival := ⟨a.lo - b.hi, a.hi - b.lo⟩

def floorDiv (a b : Int) : Int :=
  if a ≥ 0 then a / b else -((-a + b - 1) / b)

def ceilDiv (a b : Int) : Int :=
  if a ≥ 0 then (a + b - 1) / b else -((-a) / b)

def iMin (a b : Int) : Int := if a ≤ b then a else b
def iMax (a b : Int) : Int := if a ≤ b then b else a

def Ival.mul (a b : Ival) : Ival :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨floorDiv (iMin (iMin p1 p2) (iMin p3 p4)) SCALE,
   ceilDiv (iMax (iMax p1 p2) (iMax p3 p4)) SCALE⟩

def Ival.scaleRat (num den : Int) (a : Ival) : Ival :=
  let p1 := a.lo * num
  let p2 := a.hi * num
  ⟨floorDiv (iMin p1 p2) den, ceilDiv (iMax p1 p2) den⟩

/-- Sound interval division `a / b` when `b.lo > 0`. -/
def Ival.divPos (a b : Ival) : Ival :=
  let q1 := a.lo * SCALE
  let q2 := a.hi * SCALE
  ⟨iMin (floorDiv q1 b.lo) (floorDiv q1 b.hi),
   iMax (ceilDiv q2 b.lo) (ceilDiv q2 b.hi)⟩

def Ival.pow (a : Ival) : Nat → Ival
  | 0 => Ival.ofInt 1
  | n + 1 => Ival.mul a (Ival.pow a n)

-- =========================================================================
-- 3. Theorem 1.4(a): Sharp Concavity Breakdown for Renyi-8 at s = 5 (t = 5/16)
-- =========================================================================

/-- Exact polynomial interval certificate for `h_8''(5/16) > 0`:
    for `y = e^{-1/5} ∈ [81873075/10^8, 81873076/10^8]`,
    `4375 * A(y)^2 + 50 * (C(y)*A(y) - B(y)^2) < 0` strictly! -/
theorem renyi8_concavity_breakdown_s5 :
    let y : Ival := ⟨81873075, 81873076⟩
    let y2 := Ival.mul y y
    let y4 := Ival.mul y2 y2
    let y7 := Ival.mul y4 (Ival.mul y2 y)
    let y12 := Ival.mul y4 (Ival.mul y4 y4)
    let y15 := Ival.mul y12 (Ival.mul y2 y)
    let y16 := Ival.mul y15 y
    let A := Ival.add (Ival.ofInt 2)
              (Ival.add (Ival.scaleRat 16 1 y7)
                (Ival.add (Ival.scaleRat 56 1 y12)
                  (Ival.add (Ival.scaleRat 112 1 y15) (Ival.scaleRat 70 1 y16))))
    let B := Ival.add (Ival.scaleRat 112 1 y7)
              (Ival.add (Ival.scaleRat 672 1 y12)
                (Ival.add (Ival.scaleRat 1680 1 y15) (Ival.scaleRat 1120 1 y16)))
    let C := Ival.add (Ival.scaleRat (-336) 1 y7)
              (Ival.add (Ival.scaleRat 1344 1 y12)
                (Ival.add (Ival.scaleRat 8400 1 y15) (Ival.scaleRat 6720 1 y16)))
    let expr := Ival.add (Ival.scaleRat 4375 1 (Ival.mul A A))
                  (Ival.scaleRat 50 1 (Ival.sub (Ival.mul C A) (Ival.mul B B)))
    expr.hi < 0 := by
  decide

-- =========================================================================
-- 4. Interval Taylor Engine for Renyi-2 (k=9), Renyi-3 (k=5), Renyi-5 (k=3)
-- =========================================================================

/-- Structurally recursive interval Taylor expansion of `exp(-d / (sNum/sDen + h))`. -/
def expInvTaylor (d sNum sDen deg : Nat) (e0 : Ival) : List Ival :=
  let uAt (m : Nat) : Ival :=
    let sign : Int := if m % 2 = 0 then -1 else 1
    let num := sign * Int.ofNat d * intPow (Int.ofNat sDen) (m + 1)
    let den := intPow (Int.ofNat sNum) (m + 1)
    Ival.scaleRat num den (Ival.ofInt 1)
  let rec innerSum (m : Nat) (acc : List Ival) (j : Nat) (s : Ival) : Ival :=
    match j with
    | 0 => s
    | j' + 1 =>
      let jj := j' + 1
      let term := Ival.scaleRat (Int.ofNat jj) 1 (Ival.mul (uAt jj) (acc.getD (m - jj) (Ival.ofInt 0)))
      innerSum m acc j' (Ival.add s term)
  let rec step (rem m : Nat) (acc : List Ival) : List Ival :=
    match rem with
    | 0 => acc
    | rem' + 1 =>
      let em := Ival.scaleRat 1 (Int.ofNat m) (innerSum m acc m (Ival.ofInt 0))
      step rem' (m + 1) (acc ++ [em])
  step deg 1 [e0]

def addIvalLists (a b : List Ival) : List Ival :=
  match a, b with
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => Ival.add x y :: addIvalLists xs ys

def scaleIvalList (c : Int) (a : List Ival) : List Ival :=
  a.map (fun x => Ival.scaleRat c 1 x)

/-- Interval Taylor coefficients `L[0..deg-1]` of `(ln Q)'(s0 + h)` from `Q` Taylor list `q`. -/
def logDerivIval (q : List Ival) (deg : Nat) : List Ival :=
  let q0 := q.getD 0 (Ival.ofInt 1)
  let r := q.map (fun qi => Ival.divPos qi q0)
  let rec innerSub (m : Nat) (acc : List Ival) (j : Nat) (rhs : Ival) : Ival :=
    match j with
    | 0 => rhs
    | j' + 1 =>
      let term := Ival.mul (acc.getD j' (Ival.ofInt 0)) (r.getD (m - j') (Ival.ofInt 0))
      innerSub m acc j' (Ival.sub rhs term)
  let rec step (rem m : Nat) (acc : List Ival) : List Ival :=
    match rem with
    | 0 => acc
    | rem' + 1 =>
      let rhs0 := Ival.scaleRat (Int.ofNat (m + 1)) 1 (r.getD (m + 1) (Ival.ofInt 0))
      let lm := innerSub m acc m rhs0
      step rem' (m + 1) (acc ++ [lm])
  step deg 0 []

/-- Interval enclosure for `(-1)^{k-1} g_m^{(k)}(s0) / (k-1)! = 1/(2 s0^k) - (-1)^{k-1} L[k-1] / (m - 1)`. -/
def renyiDerivVal (m k sNum sDen : Nat) (q : List Ival) : Ival :=
  let L := logDerivIval q k
  let lk := L.getD (k - 1) (Ival.ofInt 0)
  let sgn : Int := if k % 2 = 0 then -1 else 1
  let term1 := Ival.scaleRat (intPow (Int.ofNat sDen) k) (2 * intPow (Int.ofNat sNum) k) (Ival.ofInt 1)
  let term2 := Ival.scaleRat sgn (Int.ofNat (m - 1)) lk
  Ival.sub term1 term2

set_option maxRecDepth 2000 in
/-- **Theorem 1.2(a) (Exact Renyi-2 9th-Derivative Breakdown at s = 1/2, t = 1/8)**:
    With `e^{-2} ∈ [13533528/10^8, 13533529/10^8]` and `Q_2(s) = 2 + 2 e^{-1/s}`,
    `(-1)^8 g_2^{(9)}(1/2) / 8! < -20 < 0`! -/
theorem renyi2_deriv9_breakdown_s_half :
    let e2 : Ival := ⟨13533528, 13533529⟩
    let q := addIvalLists (Ival.ofInt 2 :: List.replicate 9 (Ival.ofInt 0))
                          (scaleIvalList 2 (expInvTaylor 1 1 2 9 e2))
    (renyiDerivVal 2 9 1 2 q).hi < -20 * SCALE := by
  decide

set_option maxRecDepth 2000 in
/-- **Theorem 1.4(b) (Exact Renyi-3 5th-Derivative Breakdown at s = 4, t = 2/3)**:
    With `e^{-1/2} ∈ [60653065/10^8, 60653066/10^8]` and `Q_3(s) = 2 + 6 e^{-2/s}`,
    `(-1)^4 g_3^{(5)}(4) / 4! < 0`! -/
theorem renyi3_deriv5_breakdown_s4 :
    let eh : Ival := ⟨60653065, 60653066⟩
    let q := addIvalLists (Ival.ofInt 2 :: List.replicate 5 (Ival.ofInt 0))
                          (scaleIvalList 6 (expInvTaylor 2 4 1 5 eh))
    (renyiDerivVal 3 5 4 1 q).hi < 0 := by
  decide

set_option maxRecDepth 2000 in
/-- **Theorem 1.4(b) (Exact Renyi-4 4th-Derivative Breakdown at s = 4, t = 1/2)**:
    With `e^{-1/4} ∈ [77880078/10^8, 77880079/10^8]` and `Q_4(s) = 2 + 8 e^{-3/s} + 6 e^{-4/s}`,
    `(-1)^3 g_4^{(4)}(4) / 3! < 0`! -/
theorem renyi4_deriv4_breakdown_s4 :
    let eq : Ival := ⟨77880078, 77880079⟩
    let eq2 := Ival.mul eq eq
    let e34 := Ival.mul eq2 eq
    let e1 := Ival.mul eq2 eq2
    let q := addIvalLists (Ival.ofInt 2 :: List.replicate 4 (Ival.ofInt 0))
              (addIvalLists (scaleIvalList 8 (expInvTaylor 3 4 1 4 e34))
                            (scaleIvalList 6 (expInvTaylor 4 4 1 4 e1)))
    (renyiDerivVal 4 4 4 1 q).hi < 0 := by
  decide

set_option maxRecDepth 2000 in
/-- **Theorem 1.4(b) (Exact Renyi-5 3rd-Derivative Breakdown at s = 4, t = 2/5)**:
    With `e^{-1/2} ∈ [60653065/10^8, 60653066/10^8]` and `Q_5(s) = 2 + 10 e^{-4/s} + 20 e^{-6/s}`,
    `(-1)^2 g_5^{(3)}(4) / 2! < 0`! -/
theorem renyi5_deriv3_breakdown_s4 :
    let eh : Ival := ⟨60653065, 60653066⟩
    let e1 := Ival.mul eh eh
    let e32 := Ival.mul e1 eh
    let q := addIvalLists (Ival.ofInt 2 :: List.replicate 3 (Ival.ofInt 0))
              (addIvalLists (scaleIvalList 10 (expInvTaylor 4 4 1 3 e1))
                            (scaleIvalList 20 (expInvTaylor 6 4 1 3 e32)))
    (renyiDerivVal 5 3 4 1 q).hi < 0 := by
  decide

set_option maxRecDepth 2000 in
/-- **Theorem 1.1(b) (Exact Tsallis-5 5th-Derivative Breakdown at s = 5, t = 1/2)**:
    For `M_5(s/10) ∝ s^{-2} Q_5(s)` with `Q_5(s) = 2 + 10 e^{-4/s} + 20 e^{-6/s}`,
    the `h^5` Taylor coefficient `c_5 = (1/5!) d^5/ds^5 [s^{-2} Q_5(s)]|_{s=5}` satisfies `c_5 > 0`,
    certifying `M_5^{(5)}(1/2) > 0` and hence `T_5^{(5)}(1/2) < 0`! -/
theorem tsallis5_deriv5_breakdown_s5 :
    let e5 : Ival := ⟨81873075, 81873076⟩
    let e5_2 := Ival.mul e5 e5
    let e45 := Ival.mul e5_2 e5_2
    let e65 := Ival.mul e45 e5_2
    let q := addIvalLists (Ival.ofInt 2 :: List.replicate 5 (Ival.ofInt 0))
              (addIvalLists (scaleIvalList 10 (expInvTaylor 4 5 1 5 e45))
                            (scaleIvalList 20 (expInvTaylor 6 5 1 5 e65)))
    -- Coefficient of h^5 in (5+h)^{-2} Q_5(5+h) = ∑_{j=0}^5 (-1)^j (j+1) 5^{-(j+2)} q_{5-j}
    -- Multiply by 5^7 = 78125 to keep denominators small:
    -- 5^5 * 1 * q_5 - 5^4 * 2 * q_4 + 5^3 * 3 * q_3 - 5^2 * 4 * q_2 + 5 * 5 * q_1 - 6 * q_0
    let q0 := q.getD 0 (Ival.ofInt 0)
    let q1 := q.getD 1 (Ival.ofInt 0)
    let q2 := q.getD 2 (Ival.ofInt 0)
    let q3 := q.getD 3 (Ival.ofInt 0)
    let q4 := q.getD 4 (Ival.ofInt 0)
    let q5 := q.getD 5 (Ival.ofInt 0)
    let scaled := Ival.add (Ival.scaleRat 3125 1 q5)
                  (Ival.add (Ival.scaleRat (-1250) 1 q4)
                    (Ival.add (Ival.scaleRat 375 1 q3)
                      (Ival.add (Ival.scaleRat (-100) 1 q2)
                        (Ival.add (Ival.scaleRat 25 1 q1) (Ival.scaleRat (-6) 1 q0)))))
    0 < scaled.lo := by
  decide

-- =========================================================================
-- 5. All-Order Inductive Proof of Vieta Leading Coefficient L_m >= 6 (m >= 3)
-- =========================================================================

def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

/-- Leading coefficient `L_m` of the collision polynomial `F_m(u) = ∑_{j=0}^m C(m,j) u^{j(m-j)}`. -/
def collisionLeadCoeff (m : Nat) : Nat :=
  if m % 2 = 0 then natChoose m (m / 2) else 2 * natChoose m (m / 2)

theorem natChoose_central_ge_6 (k : Nat) (hk : 2 ≤ k) :
    6 ≤ natChoose (2 * k) k := by
  induction k with
  | zero => exact False.elim (by omega)
  | succ k' ih =>
    cases k' with
    | zero => exact False.elim (by omega)
    | succ k'' =>
      cases k'' with
      | zero => decide
      | succ r =>
        have hprev : 6 ≤ natChoose (2 * (r + 2)) (r + 2) := ih (by omega)
        have h1 : natChoose (2 * (r + 2)) (r + 2) ≤ natChoose (2 * (r + 2) + 1) (r + 2) := by
          simp only [natChoose]; exact Nat.le_add_left _ _
        have h2 : natChoose (2 * (r + 2) + 1) (r + 2) ≤ natChoose (2 * (r + 2) + 2) (r + 3) := by
          simp only [natChoose]; exact Nat.le_add_right _ _
        exact Nat.le_trans hprev (Nat.le_trans h1 h2)

theorem natChoose_odd_central_ge_3 (k : Nat) (hk : 1 ≤ k) :
    3 ≤ natChoose (2 * k + 1) k := by
  induction k with
  | zero => exact False.elim (by omega)
  | succ k' ih =>
    cases k' with
    | zero => decide
    | succ r =>
      have hprev : 3 ≤ natChoose (2 * (r + 1) + 1) (r + 1) := ih (by omega)
      have h1 : natChoose (2 * (r + 1) + 1) (r + 1) ≤ natChoose (2 * (r + 1) + 2) (r + 2) := by
        simp only [natChoose]; exact Nat.le_add_right _ _
      have h2 : natChoose (2 * (r + 1) + 2) (r + 2) ≤ natChoose (2 * (r + 1) + 3) (r + 2) := by
        simp only [natChoose]; exact Nat.le_add_left _ _
      exact Nat.le_trans hprev (Nat.le_trans h1 h2)

/-- **Theorem 1.3(a) (All-Order Vieta Bound)**:
    For EVERY integer `m ≥ 3`, the leading coefficient `L_m` of `F_m(u)` satisfies `L_m ≥ 6 > 2`. -/
theorem vieta_leading_coeff_all_m_ge_3 (m : Nat) (hm : 3 ≤ m) :
    6 ≤ collisionLeadCoeff m := by
  unfold collisionLeadCoeff
  split
  · rename_i hev
    have hm_eq : m = 2 * (m / 2) := by omega
    have hk : 2 ≤ m / 2 := by omega
    have h6 : 6 ≤ natChoose (2 * (m / 2)) (m / 2) := natChoose_central_ge_6 (m / 2) hk
    rw [← hm_eq] at h6
    exact h6
  · rename_i hodd
    have hm_eq : m = 2 * (m / 2) + 1 := by omega
    have hk : 1 ≤ m / 2 := by omega
    have h3 : 3 ≤ natChoose (2 * (m / 2) + 1) (m / 2) := natChoose_odd_central_ge_3 (m / 2) hk
    rw [← hm_eq] at h3
    omega

end RenyiCMC
