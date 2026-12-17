/-
  BricklayerEigenvalues.Induction
  Init-only Lean 4.36.0 formalization of both infinite induction frameworks:
  1. Regime I (a >= 5): Least-significant-digit quotient-matrix strong induction
     over all n >= 1, proving equality on powers of a and strict inequality on
     every non-power of a.
  2. Regime II (a in {2, 3, 4}): The a-ary geometric staircase induction over
     all levels k >= k0, proving strict inequality on every non-power n >= a^k0.

  Author: Lluis Eriksson
  License: MIT
-/

namespace BricklayerEigenvalues

/-- Predicate: n is a power of a (i.e. n = a^d for some d : Nat). -/
def IsPowerOf (a n : Nat) : Prop := ∃ d : Nat, n = a ^ d

theorem isPowerOf_one (a : Nat) : IsPowerOf a 1 := ⟨0, rfl⟩

theorem isPowerOf_mul (a q : Nat) (h : IsPowerOf a q) : IsPowerOf a (a * q) := by
  rcases h with ⟨d, rfl⟩
  refine ⟨d + 1, ?_⟩
  rw [Nat.pow_succ, Nat.mul_comm]

theorem not_isPowerOf_mod_nonzero (a q r : Nat) (hq : 1 ≤ q) (hr1 : 1 ≤ r) (hr2 : r < a) :
    ¬ IsPowerOf a (a * q + r) := by
  rintro ⟨d, hd⟩
  cases d with
  | zero =>
    simp only [Nat.pow_zero] at hd
    have : a ≤ a * q := Nat.le_mul_of_pos_right a (by omega)
    omega
  | succ d' =>
    have hmod : (a * q + r) % a = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr2]
    have hpow : (a ^ (d' + 1)) % a = 0 := by
      rw [Nat.pow_succ, Nat.mul_mod_left]
    rw [hd] at hmod
    omega

theorem not_isPowerOf_of_mul (a q : Nat) (ha : 2 ≤ a) (hq : ¬ IsPowerOf a q) :
    ¬ IsPowerOf a (a * q) := by
  rintro ⟨d, hd⟩
  cases d with
  | zero =>
    simp only [Nat.pow_zero] at hd
    cases q with
    | zero => simp at hd
    | succ q' =>
      have : a ≤ a * (q' + 1) := Nat.le_mul_of_pos_right a (Nat.succ_pos q')
      omega
  | succ d' =>
    have hd' : a * q = a * a ^ d' := by
      rw [hd, Nat.pow_succ, Nat.mul_comm]
    have ha0 : 0 < a := by omega
    have hqeq : q = a ^ d' := Nat.eq_of_mul_eq_mul_left ha0 hd'
    exact hq ⟨d', hqeq⟩

theorem lt_pow_two_base (a : Nat) (ha : 2 ≤ a) : ∀ d : Nat, d < a ^ d := by
  intro d
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have h1 : 2 * a ^ k ≤ a ^ k * a := by
      have h2 : a ^ k * 2 ≤ a ^ k * a := Nat.mul_le_mul_left (a ^ k) ha
      rw [Nat.mul_comm] at h2
      exact h2
    omega

theorem isPowerOf_dec (a n : Nat) (ha : 2 ≤ a) : IsPowerOf a n ∨ ¬ IsPowerOf a n := by
  suffices ∀ B : Nat, (∃ d, d < B ∧ n = a ^ d) ∨ (∀ d, d < B → n ≠ a ^ d) by
    cases this (n + 1) with
    | inl h => rcases h with ⟨d, _, hd⟩; exact Or.inl ⟨d, hd⟩
    | inr h =>
      refine Or.inr ?_
      rintro ⟨d, hd⟩
      have hlt : d < a ^ d := lt_pow_two_base a ha d
      exact h d (by omega) hd
  intro B
  induction B with
  | zero => exact Or.inr (fun d hd => by omega)
  | succ k ih =>
    cases ih with
    | inl h => rcases h with ⟨d, hdk, hd⟩; exact Or.inl ⟨d, by omega, hd⟩
    | inr h =>
      if heq : n = a ^ k then
        exact Or.inl ⟨k, by omega, heq⟩
      else
        refine Or.inr (fun d hd => ?_)
        if hdk : d < k then
          exact h d hdk
        else
          have : d = k := by omega
          subst this; exact heq

/-- Abstract Regime I (least-significant-digit) strong induction theorem. -/
theorem quotient_contraction_induction
    {α : Type} (lt : α → α → Prop) (shift : α → α)
    (a : Nat) (ha : 2 ≤ a)
    (lam f : Nat → α)
    (hshift_lt : ∀ x y, lt x y → lt (shift x) (shift y))
    (hbase_eq1 : lam 1 = f 1)
    (hbase_eqa : lam a = f a)
    (hbase_lt : ∀ n, 2 ≤ n → n < a → lt (lam n) (f n))
    (hscale_lam : ∀ q, 1 ≤ q → lam (a * q) = shift (lam q))
    (hscale_f : ∀ q, 1 ≤ q → f (a * q) = shift (f q))
    (hstep : ∀ q r, 1 ≤ q → 1 ≤ r → r < a →
      (lam q = f q ∨ lt (lam q) (f q)) →
      (lam (q + 1) = f (q + 1) ∨ lt (lam (q + 1)) (f (q + 1))) →
      lt (lam (a * q + r)) (f (a * q + r))) :
    ∀ n, 1 ≤ n →
      (IsPowerOf a n → lam n = f n) ∧ (¬ IsPowerOf a n → lt (lam n) (f n)) := by
  suffices ∀ N n, n ≤ N → 1 ≤ n →
      (IsPowerOf a n → lam n = f n) ∧ (¬ IsPowerOf a n → lt (lam n) (f n)) by
    intro n hn1
    exact this n n (Nat.le_refl n) hn1
  intro N
  induction N with
  | zero =>
    intro n hle hn1
    exact absurd (Nat.le_trans hn1 hle) (by decide)
  | succ K ihK =>
    intro n hleK hn1
    have ih : ∀ m, m < n → 1 ≤ m →
        (IsPowerOf a m → lam m = f m) ∧ (¬ IsPowerOf a m → lt (lam m) (f m)) :=
      fun m hm hm1 => ihK m (by omega) hm1
    if hle : n ≤ a then
      constructor
      · intro hpow
        if h1 : n = 1 then
          subst h1; exact hbase_eq1
        else if hna : n = a then
          subst hna; exact hbase_eqa
        else
          exfalso
          rcases hpow with ⟨d, hd⟩
          cases d with
          | zero =>
            rw [Nat.pow_zero] at hd
            exact h1 hd
          | succ d' =>
            cases d' with
            | zero =>
              rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at hd
              exact hna hd
            | succ d'' =>
              have hge : 1 ≤ a ^ d'' := by
                have hlt := lt_pow_two_base a ha d''
                exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le d'') hlt)
              have heq : a ^ (d'' + 1 + 1) = a ^ d'' * a * a := by
                rw [Nat.pow_succ, Nat.pow_succ]
              have h2 : a * a ≤ n := by
                rw [hd, heq]
                have hm1 : 1 * a ≤ a ^ d'' * a := Nat.mul_le_mul_right a hge
                rw [Nat.one_mul] at hm1
                exact Nat.mul_le_mul_right a hm1
              have ha2 : a < a * a := by
                have hlt := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_succ_le ha) (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ha)
                rw [Nat.mul_one] at hlt
                exact hlt
              exact Nat.not_le.mpr (Nat.lt_of_lt_of_le ha2 h2) hle
      · intro hnpow
        have hne1 : n ≠ 1 := fun h => hnpow (h ▸ isPowerOf_one a)
        have hnea : n ≠ a := fun h => hnpow ⟨1, by rw [h, Nat.pow_one]⟩
        exact hbase_lt n (Nat.lt_of_le_of_ne hn1 (Ne.symm hne1)) (Nat.lt_of_le_of_ne hle hnea)
    else
      let q := n / a
      let r := n % a
      have ha0 : 0 < a := by omega
      have hdiv : a * q + r = n := Nat.div_add_mod n a
      have hrlt : r < a := Nat.mod_lt n ha0
      have hq1 : 1 ≤ q :=
        (Nat.le_div_iff_mul_le ha0).mpr (by rw [Nat.one_mul]; omega)
      have hq_lt : q < n := by
        have h2q : 2 * q ≤ a * q := Nat.mul_le_mul_right q ha
        omega
      if hr0 : r = 0 then
        have hneq : n = a * q := by
          rw [hr0, Nat.add_zero] at hdiv
          exact hdiv.symm
        have ihq := ih q hq_lt hq1
        rw [hneq]
        constructor
        · intro hpow
          have hqpow : IsPowerOf a q := by
            cases isPowerOf_dec a q ha with
            | inl h => exact h
            | inr hnq => exact absurd hpow (not_isPowerOf_of_mul a q ha hnq)
          rw [hscale_lam q hq1, hscale_f q hq1, ihq.1 hqpow]
        · intro hnpow
          have hqnpow : ¬ IsPowerOf a q := fun h => hnpow (isPowerOf_mul a q h)
          rw [hscale_lam q hq1, hscale_f q hq1]
          exact hshift_lt _ _ (ihq.2 hqnpow)
      else
        have hr1 : 1 ≤ r := by omega
        have hqp1_lt : q + 1 < n := by
          have : 2 * q ≤ a * q := Nat.mul_le_mul_right q ha
          omega
        have ihq := ih q hq_lt hq1
        have ihqp1 := ih (q + 1) hqp1_lt (by omega)
        have hle_q : lam q = f q ∨ lt (lam q) (f q) := by
          cases isPowerOf_dec a q ha with
          | inl hp => exact Or.inl (ihq.1 hp)
          | inr hnp => exact Or.inr (ihq.2 hnp)
        have hle_qp1 : lam (q + 1) = f (q + 1) ∨ lt (lam (q + 1)) (f (q + 1)) := by
          cases isPowerOf_dec a (q + 1) ha with
          | inl hp => exact Or.inl (ihqp1.1 hp)
          | inr hnp => exact Or.inr (ihqp1.2 hnp)
        have hstep_lt : lt (lam (a * q + r)) (f (a * q + r)) :=
          hstep q r hq1 hr1 hrlt hle_q hle_qp1
        rw [← hdiv]
        constructor
        · intro hpow
          exact absurd hpow (not_isPowerOf_mod_nonzero a q r hq1 hr1 hrlt)
        · intro _
          exact hstep_lt

/-- Abstract Regime II (a-ary geometric staircase) induction over all levels k >= k0. -/
theorem staircase_induction_levels
    {α : Type} (lt le : α → α → Prop) (shift : α → α)
    (a k0 : Nat) (ha : 2 ≤ a) (hk0 : 1 ≤ k0)
    (lam f : Nat → α)
    (hle_lt : ∀ x y z, le x y → lt y z → lt x z)
    (hlt_le : ∀ x y z, lt x y → le y z → lt x z)
    (hshift_lt : ∀ x y, lt x y → lt (shift x) (shift y))
    (hlam_mono : ∀ n m, 1 ≤ n → n ≤ m → le (lam n) (lam m))
    (hf_mono : ∀ n m, 1 ≤ n → n ≤ m → le (f n) (f m))
    (hscale_lam : ∀ n, 1 ≤ n → lam (a * n) = shift (lam n))
    (hscale_f : ∀ n, 1 ≤ n → f (a * n) = shift (f n))
    (hbase_strong : ∀ n, a ^ k0 + 2 ≤ n → n ≤ a ^ (k0 + 1) - 1 → lt (lam n) (f (n - 1)))
    (hupper : ∀ d, k0 + 2 ≤ d → lt (lam (a ^ d - 1)) (f (a ^ d - a)))
    (hlower_main : ∀ d, k0 ≤ d → lt (lam (a ^ d + 1)) (f (a ^ d + 1)))
    (hlower_shift : ∀ d, k0 ≤ d → lt (shift (lam (a ^ d + 1))) (f (a ^ (d + 1) + 1))) :
    ∀ k, k0 ≤ k →
      (∀ m, a ^ k + 2 ≤ m → m ≤ a ^ (k + 1) - 1 → lt (lam m) (f (m - 1))) ∧
      (∀ m, a ^ k + 1 ≤ m → m ≤ a ^ (k + 1) - 1 → lt (lam m) (f m)) := by
  have mk_pair : ∀ k, k0 ≤ k →
      (∀ m, a ^ k + 2 ≤ m → m ≤ a ^ (k + 1) - 1 → lt (lam m) (f (m - 1))) →
      (∀ m, a ^ k + 2 ≤ m → m ≤ a ^ (k + 1) - 1 → lt (lam m) (f (m - 1))) ∧
      (∀ m, a ^ k + 1 ≤ m → m ≤ a ^ (k + 1) - 1 → lt (lam m) (f m)) := by
    intro k hk hstr
    refine ⟨hstr, ?_⟩
    intro m hm1 hm2
    by_cases hmeq : m = a ^ k + 1
    · subst hmeq; exact hlower_main k hk
    · have hge2 : a ^ k + 2 ≤ m := by omega
      have h1 : lt (lam m) (f (m - 1)) := hstr m hge2 hm2
      have h2 : le (f (m - 1)) (f m) := hf_mono (m - 1) m (by omega) (by omega)
      exact hlt_le _ _ _ h1 h2
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction j with
  | zero =>
    simp only [Nat.add_zero]
    exact mk_pair k0 (Nat.le_refl k0) hbase_strong
  | succ j ih =>
    have hkj : k0 ≤ k0 + j := Nat.le_add_right k0 j
    have ih_str := (ih hkj).1
    let d := k0 + j
    have hd_eq : k0 + (j + 1) = d + 1 := by omega
    rw [hd_eq]
    have hd1_eq : a ^ (d + 1) = a * a ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hd2_eq : a ^ (d + 2) = a * a ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    apply mk_pair (d + 1) (by omega)
    intro m hm1 hm2
    by_cases hB : m ≤ a ^ (d + 1) + a
    · have h1 : le (lam m) (lam (a ^ (d + 1) + a)) := hlam_mono m (a ^ (d + 1) + a) (by omega) hB
      have hmul : a ^ (d + 1) + a = a * (a ^ d + 1) := by rw [hd1_eq, Nat.mul_add, Nat.mul_one]
      have h2 : lam (a ^ (d + 1) + a) = shift (lam (a ^ d + 1)) := by
        rw [hmul]; exact hscale_lam (a ^ d + 1) (by omega)
      have h3 : lt (shift (lam (a ^ d + 1))) (f (a ^ (d + 1) + 1)) := hlower_shift d hkj
      have h4 : le (f (a ^ (d + 1) + 1)) (f (m - 1)) :=
        hf_mono (a ^ (d + 1) + 1) (m - 1) (by omega) (by omega)
      rw [← h2] at h3
      exact hlt_le _ _ _ (hle_lt _ _ _ h1 h3) h4
    · by_cases hD : a ^ (d + 2) - a + 1 ≤ m
      · have h1 : le (lam m) (lam (a ^ (d + 2) - 1)) :=
          hlam_mono m (a ^ (d + 2) - 1) (by omega) hm2
        have h2 : lt (lam (a ^ (d + 2) - 1)) (f (a ^ (d + 2) - a)) :=
          hupper (d + 2) (by omega)
        have h3 : le (f (a ^ (d + 2) - a)) (f (m - 1)) :=
          hf_mono (a ^ (d + 2) - a) (m - 1) (by
            have h2a : 2 * a ≤ a * a := Nat.mul_le_mul_right a ha
            have ha2 : a * a ≤ a ^ (d + 2) := by
              have hsq : a ^ 2 ≤ a ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
              simpa [Nat.pow_succ] using hsq
            omega) (by omega)
        exact hlt_le _ _ _ (hle_lt _ _ _ h1 h2) h3
      · let n := (m + a - 1) / a
        have ha0 : 0 < a := by omega
        have hm_le_an : m ≤ a * n := by
          have hdm : a * n + (m + a - 1) % a = m + a - 1 := Nat.div_add_mod (m + a - 1) a
          have hrm := Nat.mod_lt (m + a - 1) ha0
          omega
        have han_sub_le : a * n - a ≤ m - 1 := by
          have hdm : a * n + (m + a - 1) % a = m + a - 1 := Nat.div_add_mod (m + a - 1) a
          omega
        have hn_lo : a ^ d + 2 ≤ n := by
          have hmul : a * (a ^ d + 2) ≤ m + a - 1 := by
            rw [Nat.mul_add, ← hd1_eq]
            omega
          exact (Nat.le_div_iff_mul_le ha0).mpr (by rw [Nat.mul_comm]; exact hmul)
        have hn_hi : n ≤ a ^ (d + 1) - 1 := by
          have hmul : m + a - 1 < a * a ^ (d + 1) := by
            rw [← hd2_eq]
            omega
          have hlt : n < a ^ (d + 1) := (Nat.div_lt_iff_lt_mul ha0).mpr (by rw [Nat.mul_comm]; exact hmul)
          omega
        have h1 : le (lam m) (lam (a * n)) := hlam_mono m (a * n) (by omega) hm_le_an
        have h2 : lt (lam n) (f (n - 1)) := ih_str n hn_lo hn_hi
        have h3 : lt (shift (lam n)) (shift (f (n - 1))) := hshift_lt _ _ h2
        rw [← hscale_lam n (by omega), ← hscale_f (n - 1) (by omega)] at h3
        have hmul_sub : a * (n - 1) = a * n - a := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        rw [hmul_sub] at h3
        have h4 : le (f (a * n - a)) (f (m - 1)) := by
          have hge1 : 1 ≤ a * n - a := by
            have : a * 2 ≤ a * n := Nat.mul_le_mul_left a (by omega)
            omega
          exact hf_mono (a * n - a) (m - 1) hge1 han_sub_le
        exact hlt_le _ _ _ (hle_lt _ _ _ h1 h3) h4

end BricklayerEigenvalues
