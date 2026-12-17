/-
  BricklayerEigenvalues.Certificates
  Init-only Lean 4.36.0 exact integer/rational verification of the a = 6
  isolated base case (n = 7) and representative Collatz-Wielandt integer
  certificates, using only kernel-checked `decide` / `omega` (zero native_decide).

  Author: Lluis Eriksson
  License: MIT
-/

import BricklayerEigenvalues.Basic

namespace BricklayerEigenvalues

/-- Pure integer log check for a = 6, n = 7: 27/5 < 5 * log_6(7) <=> 6^27 < 7^25. -/
theorem cert_a6_n7_exp : (6 : Nat) ^ 27 < 7 ^ 25 := by decide

/-- Cleared-denominator verification of R_{1,6}(27/5) = 35/64 < 27/5.
    Indeed, (1/6) * (1/(2/5) + 5/(32/5)) = (1/6) * (5/2 + 25/32) = 105/192 = 35/64. -/
theorem cert_a6_n7_resolvent_eq :
    (1 : Nat) * (5 * 32 + 25 * 2) * 64 = 6 * (2 * 32) * 35 := by decide

theorem cert_a6_n7_resolvent_lt : (35 : Nat) * 5 < 27 * 64 := by decide

/-- Exact integer check for a = 2, n = 3 (P_3, lambda = sqrt(2) <= 29/20 < log_2(3)):
    2^29 < 3^20 and Collatz-Wielandt vector v = [5, 7, 5] satisfies 20 * (A v)_i <= 29 * v_i. -/
theorem cert_a2_n3_exp : (2 : Nat) ^ 29 < 3 ^ 20 := by decide

def adj_a2_n3 : Fin 3 → Fin 3 → Int
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 => 1
  | _, _ => 0

def vec_a2_n3 : Fin 3 → Int
  | 0 => 5
  | 1 => 7
  | 2 => 5

theorem cert_a2_n3_cw :
    ∀ i : Fin 3, 20 * finSum (fun j => adj_a2_n3 i j * vec_a2_n3 j) ≤ 29 * vec_a2_n3 i := by
  decide

/-- Exact integer check for a = 5, n = 6 (K_5 plus one pendant vertex):
    5^87 < 6^80 (87/20 < 4 * log_5(6)). -/
theorem cert_a5_n6_exp : (5 : Nat) ^ 87 < 6 ^ 80 := by decide

end BricklayerEigenvalues
