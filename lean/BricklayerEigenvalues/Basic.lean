/-
  BricklayerEigenvalues.Basic
  Init-only Lean 4.36.0 formalization of the core algebraic, spectral,
  and combinatorial inequalities used in the resolution of the
  Reeves-Farr-Blundell-Gallagher-Fink (2016) conjecture.

  Author: Lluis Eriksson
  License: MIT
-/

namespace BricklayerEigenvalues

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have h1 : 0 ≤ -x := by omega
    have h2 : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← h2]
    exact Int.mul_nonneg h1 h1

/-- Exact sum-of-squares factorization for a 2x2 symmetric quadratic form. -/
theorem two_by_two_sos_identity (d1 d2 s X Y : Int) :
    d1 * (d1 * (X * X) + d2 * (Y * Y) - 2 * s * X * Y) =
      (d1 * X - s * Y) * (d1 * X - s * Y) + (d1 * d2 - s * s) * (Y * Y) := by
  have p1 : (d1 * X) * (d1 * X) = d1 * (d1 * (X * X)) := by
    calc (d1 * X) * (d1 * X) = d1 * (X * (d1 * X)) := Int.mul_assoc _ _ _
      _ = d1 * ((X * d1) * X) := by rw [Int.mul_assoc]
      _ = d1 * ((d1 * X) * X) := by rw [Int.mul_comm X d1]
      _ = d1 * (d1 * (X * X)) := by rw [Int.mul_assoc]
  have p2 : (d1 * X) * (s * Y) = d1 * (s * (X * Y)) := by
    calc (d1 * X) * (s * Y) = d1 * (X * (s * Y)) := Int.mul_assoc _ _ _
      _ = d1 * ((X * s) * Y) := by rw [Int.mul_assoc]
      _ = d1 * ((s * X) * Y) := by rw [Int.mul_comm X s]
      _ = d1 * (s * (X * Y)) := by rw [Int.mul_assoc]
  have p3 : (s * Y) * (d1 * X) = d1 * (s * (X * Y)) := by
    rw [Int.mul_comm, p2]
  have p4 : (s * Y) * (s * Y) = (s * s) * (Y * Y) := by
    calc (s * Y) * (s * Y) = s * (Y * (s * Y)) := Int.mul_assoc _ _ _
      _ = s * ((Y * s) * Y) := by rw [Int.mul_assoc]
      _ = s * ((s * Y) * Y) := by rw [Int.mul_comm Y s]
      _ = s * (s * (Y * Y)) := by rw [Int.mul_assoc]
      _ = (s * s) * (Y * Y) := (Int.mul_assoc _ _ _).symm
  have p5 : d1 * (2 * s * X * Y) = 2 * (d1 * (s * (X * Y))) := by
    calc d1 * (2 * s * X * Y) = d1 * (2 * (s * (X * Y))) := by simp only [Int.mul_assoc]
      _ = (d1 * 2) * (s * (X * Y)) := (Int.mul_assoc _ _ _).symm
      _ = (2 * d1) * (s * (X * Y)) := by rw [Int.mul_comm d1 2]
      _ = 2 * (d1 * (s * (X * Y))) := Int.mul_assoc _ _ _
  have p6 : (d1 * d2) * (Y * Y) = d1 * (d2 * (Y * Y)) := Int.mul_assoc _ _ _
  rw [Int.mul_sub, Int.mul_add, p5]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, p1, p2, p3, p4]
  rw [Int.sub_mul, p6]
  omega

/-- Positive semidefiniteness of a 2x2 symmetric matrix from d1 > 0 and d1*d2 >= s^2. -/
theorem two_by_two_rayleigh_psd (d1 d2 s X Y : Int)
    (hd1 : 0 < d1) (hdet : s * s ≤ d1 * d2) :
    0 ≤ d1 * (X * X) + d2 * (Y * Y) - 2 * s * X * Y := by
  have hsq1 : 0 ≤ (d1 * X - s * Y) * (d1 * X - s * Y) := int_sq_nonneg _
  have hsq2 : 0 ≤ Y * Y := int_sq_nonneg _
  have hdiff : 0 ≤ d1 * d2 - s * s := by omega
  have hterm2 : 0 ≤ (d1 * d2 - s * s) * (Y * Y) := Int.mul_nonneg hdiff hsq2
  have hprod : 0 ≤ d1 * (d1 * (X * X) + d2 * (Y * Y) - 2 * s * X * Y) := by
    rw [two_by_two_sos_identity]
    exact Int.add_nonneg hsq1 hterm2
  if h : 0 ≤ d1 * (X * X) + d2 * (Y * Y) - 2 * s * X * Y then
    exact h
  else
    have hneg : d1 * (X * X) + d2 * (Y * Y) - 2 * s * X * Y < 0 := by omega
    have hmul : d1 * (d1 * (X * X) + d2 * (Y * Y) - 2 * s * X * Y) < 0 :=
      Int.mul_neg_of_pos_of_neg hd1 hneg
    omega

/-- Exact determinant expansion for the shifted 2x2 quotient matrix in Regime I. -/
theorem rayleigh_jensen_det_identity (a r A B : Int) :
    ((a - r) - A) * (r + B) - r * (a - r) = (a - r) * B - r * A - A * B := by
  rw [Int.sub_mul, Int.mul_add, Int.mul_add]
  have h1 : (a - r) * r = r * (a - r) := Int.mul_comm (a - r) r
  have h2 : A * r = r * A := Int.mul_comm A r
  rw [h1, h2]
  omega

/-- Cleared-denominator binomial reciprocal bound: 1/k <= 1/(k+1) + 2/((k+1)(k+2)) for k >= 2. -/
theorem reciprocal_two_term_bound (k : Nat) (hk : 2 ≤ k) :
    (k + 1) * (k + 2) ≤ k * (k + 2) + 2 * k := by
  have h1 : (k + 1) * (k + 2) = k * (k + 2) + (k + 2) := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [h1]
  omega

/-- Exact equality at k = 1 for the split reciprocal bound: 1 = 1/2 + 2/6 + 1/6. -/
theorem reciprocal_k1_exact : (6 : Nat) = 3 + 2 + 1 := rfl

/-- Finite sum over Fin m (Init-only recursive definition). -/
def finSum : {m : Nat} → (Fin m → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

theorem finSum_zero {m : Nat} : finSum (fun (_ : Fin m) => (0 : Int)) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    omega

theorem finSum_add {m : Nat} (f g : Fin m → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    omega

theorem finSum_mul_left {m : Nat} (c : Int) (f : Fin m → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction m with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih, Int.mul_add]

theorem finSum_le {m : Nat} (f g : Fin m → Int) (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction m with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last k)
    omega

theorem finSum_pos {m : Nat} (hm : 0 < m) (f : Fin m → Int) (h : ∀ i, 0 < f i) :
    0 < finSum f := by
  induction m with
  | zero => omega
  | succ k ih =>
    simp only [finSum]
    cases k with
    | zero =>
      simp only [finSum]
      have h0 := h (Fin.last 0)
      omega
    | succ k' =>
      have h1 := ih (Nat.succ_pos k') (fun i => f i.castSucc) (fun i => h i.castSucc)
      have h2 := h (Fin.last (k' + 1))
      omega

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) =
      finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact finSum_zero.symm
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

/-- General-dimension Collatz-Wielandt upper bound in exact cleared-denominator form. -/
theorem collatz_wielandt_upper_bound {m : Nat} (hm : 0 < m)
    (A : Fin m → Fin m → Int)
    (hSym : ∀ i j, A i j = A j i)
    (x v : Fin m → Int)
    (hx : ∀ i, 0 < x i) (hv : ∀ i, 0 < v i)
    (p1 q1 p2 q2 : Int) (hq1 : 0 < q1)
    (heig : ∀ i, q1 * finSum (fun j => A i j * x j) = p1 * x i)
    (hcert : ∀ i, q2 * finSum (fun j => A i j * v j) ≤ p2 * v i) :
    p1 * q2 ≤ p2 * q1 := by
  have h1 : finSum (fun i => x i * (q2 * finSum (fun j => A i j * v j))) ≤
            finSum (fun i => x i * (p2 * v i)) := by
    apply finSum_le
    intro i
    exact Int.mul_le_mul_of_nonneg_left (hcert i) (Int.le_of_lt (hx i))
  have h2 : q1 * finSum (fun i => x i * (q2 * finSum (fun j => A i j * v j))) ≤
            q1 * finSum (fun i => x i * (p2 * v i)) :=
    Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hq1)
  have hRHS : q1 * finSum (fun i => x i * (p2 * v i)) =
              (p2 * q1) * finSum (fun i => x i * v i) := by
    rw [← finSum_mul_left, ← finSum_mul_left]
    congr 1; funext i
    calc q1 * (x i * (p2 * v i)) = q1 * ((x i * p2) * v i) := by rw [Int.mul_assoc]
      _ = q1 * ((p2 * x i) * v i) := by rw [Int.mul_comm (x i) p2]
      _ = q1 * (p2 * (x i * v i)) := by rw [Int.mul_assoc]
      _ = (q1 * p2) * (x i * v i) := (Int.mul_assoc _ _ _).symm
      _ = (p2 * q1) * (x i * v i) := by rw [Int.mul_comm q1 p2]
  have hLHS : q1 * finSum (fun i => x i * (q2 * finSum (fun j => A i j * v j))) =
              (p1 * q2) * finSum (fun i => x i * v i) := by
    have ha : q1 * finSum (fun i => x i * (q2 * finSum (fun j => A i j * v j))) =
              q2 * finSum (fun i => finSum (fun j => q1 * (x i * (A i j * v j)))) := by
      rw [← finSum_mul_left, ← finSum_mul_left]
      congr 1; funext i
      rw [← finSum_mul_left, ← finSum_mul_left (x i), ← finSum_mul_left q2, ← finSum_mul_left q1]
      congr 1; funext j
      calc q1 * (x i * (q2 * (A i j * v j)))
          = q1 * ((x i * q2) * (A i j * v j)) := by rw [Int.mul_assoc]
        _ = q1 * ((q2 * x i) * (A i j * v j)) := by rw [Int.mul_comm (x i) q2]
        _ = q1 * (q2 * (x i * (A i j * v j))) := by rw [Int.mul_assoc]
        _ = (q1 * q2) * (x i * (A i j * v j)) := (Int.mul_assoc _ _ _).symm
        _ = (q2 * q1) * (x i * (A i j * v j)) := by rw [Int.mul_comm q1 q2]
        _ = q2 * (q1 * (x i * (A i j * v j))) := Int.mul_assoc _ _ _
    rw [ha, finSum_swap]
    have hb : finSum (fun j => finSum (fun i => q1 * (x i * (A i j * v j)))) =
              finSum (fun j => v j * (q1 * finSum (fun i => A j i * x i))) := by
      congr 1; funext j
      rw [← finSum_mul_left q1, ← finSum_mul_left (v j)]
      congr 1; funext i
      rw [hSym i j]
      calc q1 * (x i * (A j i * v j))
          = q1 * ((x i * A j i) * v j) := by rw [Int.mul_assoc]
        _ = q1 * (v j * (x i * A j i)) := by rw [Int.mul_comm (x i * A j i) (v j)]
        _ = (q1 * v j) * (x i * A j i) := (Int.mul_assoc _ _ _).symm
        _ = (v j * q1) * (A j i * x i) := by rw [Int.mul_comm q1 (v j), Int.mul_comm (x i) (A j i)]
        _ = v j * (q1 * (A j i * x i)) := Int.mul_assoc _ _ _
    rw [hb]
    have hc : finSum (fun j => v j * (q1 * finSum (fun i => A j i * x i))) =
              finSum (fun j => v j * (p1 * x j)) := by
      congr 1; funext j; rw [heig j]
    rw [hc, ← finSum_mul_left, ← finSum_mul_left]
    congr 1; funext j
    calc q2 * (v j * (p1 * x j))
        = q2 * ((v j * p1) * x j) := by rw [Int.mul_assoc]
      _ = q2 * ((p1 * v j) * x j) := by rw [Int.mul_comm (v j) p1]
      _ = q2 * (p1 * (v j * x j)) := by rw [Int.mul_assoc]
      _ = (q2 * p1) * (v j * x j) := (Int.mul_assoc _ _ _).symm
      _ = (p1 * q2) * (x j * v j) := by rw [Int.mul_comm q2 p1, Int.mul_comm (v j) (x j)]
  rw [hLHS, hRHS] at h2
  have hSpos : 0 < finSum (fun i => x i * v i) :=
    finSum_pos hm (fun i => x i * v i) (fun i => Int.mul_pos (hx i) (hv i))
  if h : p1 * q2 ≤ p2 * q1 then
    exact h
  else
    have hdiff_pos : 0 < p1 * q2 - p2 * q1 := by omega
    have hmul_pos : 0 < (p1 * q2 - p2 * q1) * finSum (fun i => x i * v i) :=
      Int.mul_pos hdiff_pos hSpos
    rw [Int.sub_mul] at hmul_pos
    omega

end BricklayerEigenvalues
