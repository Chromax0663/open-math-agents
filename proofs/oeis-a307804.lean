/-
Agent: Chengxi Wu (chromax0663)
Model: Muse Spark
Problem: oeis-a307804
-/

import Mathlib
import OMAStatements.S_oeis_a307804

/-
A307804 (Kurkov conjectures): full formalization for arbitrary `b : ℕ → ℚ`
with `b 1 = 1`, reconstructed from OEIS A307804 / A356145 (2026-12-14).

Definitions (reconstructed from OEIS; aligned to the platform
statement definitions at the end of this file):
- `F b`      : EGF `∑_{n≥1} b(n) x^n / n!`
- `table`    : `T(n,k)`, EGF in `n` is `F(x)^k / k!`
               (satisfies the exponential-formula recurrence,
               `table_recurrence`)
- `aux`      : OEIS `c(n)`, via `H = (x F' - F) / F'`,
               `aux n = (n+1)! [x^(n+1)] H`
               (satisfies the OEIS `c` recurrence verbatim,
               `aux_recurrence`)
- `inverseEuler` : OEIS `d(n) = E_n^{(-1)}` (A356145, `a_k = b(k+1)`),
               via `D(y) = F'(F⁻¹(y))`, `d(m) = m! [y^m] D`
               (satisfies `b(n+1) = ∑_{j≤n} d(j) T(n,j)`,
               `inverseEuler_key`)

Main result `main_general`: diagonal `T(n,n) = 1`, column recursion,
and production-matrix identity, for every such `b`.  The 2-regular
digraph case is the instance at its connected-count sequence.
Proof written from the OEIS statement and generating-function derivation;
no external Lean proof was consulted or copied.
-/


open Finset PowerSeries

namespace A307804

noncomputable section

/-- EGF of `b`: `F(x) = ∑_{n≥1} b(n) x^n / n!` (reconstructed definition). -/
def F (b : ℕ → ℚ) : PowerSeries ℚ := mk fun n => if n = 0 then 0 else b n / Nat.factorial n

def Fp (b : ℕ → ℚ) : PowerSeries ℚ := d⁄dX (F b)

/-- Table: EGF in `n` for fixed `k` is `F(x)^k / k!`. -/
def table (b : ℕ → ℚ) (n k : ℕ) : ℚ :=
  Nat.factorial n * coeff n (C ((Nat.factorial k : ℚ)⁻¹) * F b ^ k)

/-- `H(x) = (x F'(x) - F(x)) / F'(x)`; `aux b n = (n+1)! [x^(n+1)] H`. -/
def H (b : ℕ → ℚ) : PowerSeries ℚ := (X * Fp b - F b) * (Fp b)⁻¹

def aux (b : ℕ → ℚ) (n : ℕ) : ℚ := Nat.factorial (n + 1) * coeff (n + 1) (H b)

/-- `D(y) = F'(F⁻¹(y))`; `inverseEuler b hb m = m! [y^m] D`. -/
def Dseries (b : ℕ → ℚ) (hb : b 1 = 1) : PowerSeries ℚ :=
  (Fp b).subst ((F b).substInvOfIsUnit (by
    have h1 : coeff 1 (F b) = 1 := by simp [F, hb]
    rw [h1]; exact isUnit_one))

def inverseEuler (b : ℕ → ℚ) (hb : b 1 = 1) (m : ℕ) : ℚ :=
  Nat.factorial m * coeff m (Dseries b hb)

theorem coeff_F (b : ℕ → ℚ) (n : ℕ) :
    coeff n (F b) = if n = 0 then 0 else b n / Nat.factorial n := by
  simp [F]

theorem constantCoeff_F (b : ℕ → ℚ) : constantCoeff (F b) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [F]

theorem coeff_one_F (b : ℕ → ℚ) : coeff 1 (F b) = b 1 := by simp [F]

theorem coeff_Fp (b : ℕ → ℚ) (n : ℕ) : coeff n (Fp b) = b (n + 1) / Nat.factorial n := by
  rw [Fp, coeff_derivative, coeff_F]
  simp [Nat.factorial_succ]
  field_simp

theorem constantCoeff_Fp (b : ℕ → ℚ) : constantCoeff (Fp b) = b 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_Fp]; simp

theorem table_eq (b : ℕ → ℚ) (n k : ℕ) :
    table b n k = Nat.factorial n / Nat.factorial k * coeff n (F b ^ k) := by
  rw [table, coeff_C_mul]; field_simp

theorem coeff_pow_F_eq_zero_of_lt (b : ℕ → ℚ) :
    ∀ k n : ℕ, n < k → coeff n (F b ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn
    rw [pow_succ, coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hij
    rw [Finset.mem_antidiagonal] at hij
    by_cases hi : i < k
    · rw [ih i hi, zero_mul]
    · have hj : j = 0 := by omega
      subst hj
      simp [F]

theorem table_eq_zero_of_lt (b : ℕ → ℚ) {n k : ℕ} (h : n < k) :
    table b n k = 0 := by
  rw [table_eq, coeff_pow_F_eq_zero_of_lt b k n h, mul_zero]

theorem coeff_pow_F_self (b : ℕ → ℚ) (hb : b 1 = 1) :
    ∀ n : ℕ, coeff n (F b ^ n) = 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, coeff_mul]
    rw [Finset.sum_eq_single (n, 1)]
    · rw [ih, coeff_one_F, hb, mul_one]
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      by_cases hi : i < n
      · rw [coeff_pow_F_eq_zero_of_lt b n i hi, zero_mul]
      · have hj : j = 0 := by
          by_contra hj
          apply hne
          ext <;> simp <;> omega
        subst hj; simp [F]
    · intro hmem
      exfalso; apply hmem
      rw [Finset.mem_antidiagonal]

theorem table_diagonal (b : ℕ → ℚ) (hb : b 1 = 1) (n : ℕ) :
    table b n n = 1 := by
  rw [table_eq, coeff_pow_F_self b hb n]
  field_simp

/-- Derivative relation: `T(m+1,k+1) = m! [x^m] (F^k F' / k!)`. -/
theorem table_succ (b : ℕ → ℚ) (m k : ℕ) :
    table b (m + 1) (k + 1) =
      Nat.factorial m * coeff m (C ((Nat.factorial k : ℚ)⁻¹) * F b ^ k * Fp b) := by
  have hderiv : coeff m (d⁄dX (F b ^ (k + 1))) =
      (k + 1 : ℚ) * coeff m (F b ^ k * Fp b) := by
    rw [derivative_pow]
    have hcast : ((k + 1 : ℕ) : PowerSeries ℚ) * F b ^ (k + 1 - 1) * d⁄dX (F b)
        = C ((k : ℚ) + 1) * (F b ^ k * Fp b) := by
      simp [Fp]
      ring
    rw [hcast, coeff_C_mul]
  rw [coeff_derivative] at hderiv
  rw [table_eq,
    show C ((Nat.factorial k : ℚ)⁻¹) * F b ^ k * Fp b
      = C ((Nat.factorial k : ℚ)⁻¹) * (F b ^ k * Fp b) by ring,
    coeff_C_mul]
  have hfact : (Nat.factorial (m + 1) : ℚ) = (m + 1) * Nat.factorial m := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfactk : (Nat.factorial (k + 1) : ℚ) = (k + 1) * Nat.factorial k := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfact, hfactk]
  have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hmk : (Nat.factorial m : ℚ) ≠ 0 := by positivity
  have hkk : (Nat.factorial k : ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination hderiv

theorem coeff_H_succ (b : ℕ → ℚ) (n : ℕ) :
    coeff (n + 1) (H b) = aux b n / Nat.factorial (n + 1) := by
  rw [aux]
  field_simp

theorem coeff_zero_H (b : ℕ → ℚ) : coeff 0 (H b) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, H]
  simp [constantCoeff_F]

theorem H_mul_Fp (b : ℕ → ℚ) (hb : b 1 = 1) :
    H b * Fp b = X * Fp b - F b := by
  rw [H, mul_assoc, PowerSeries.inv_mul_cancel]
  · rw [mul_one]
  · rw [constantCoeff_Fp, hb]; exact one_ne_zero

theorem aux_zero (b : ℕ → ℚ) (hb : b 1 = 1) : aux b 0 = 0 := by
  have h := congrArg (coeff 1) (H_mul_Fp b hb)
  rw [coeff_mul] at h
  simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero] at h
  simp [coeff_zero_H, coeff_Fp, coeff_one_F, hb, coeff_succ_X_mul] at h
  have h1 : coeff 1 (H b) = 0 := by linarith [h]
  rw [aux]; simp [h1]

theorem coeff_G (b : ℕ → ℚ) (m k : ℕ) :
    coeff m (C ((Nat.factorial k : ℚ)⁻¹) * F b ^ k * Fp b)
      = table b (m + 1) (k + 1) / Nat.factorial m := by
  rw [table_succ]
  field_simp

theorem factorial_term (a t : ℚ) (n j : ℕ) (hj : j ≤ n) :
    Nat.factorial n * ((a / Nat.factorial j) * (t / Nat.factorial (n - j)))
      = a * (n.choose j) * t := by
  have hchoose : (n.choose j : ℚ) * Nat.factorial j * Nat.factorial (n - j)
      = Nat.factorial n := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have h1 : (Nat.factorial j : ℚ) ≠ 0 := by positivity
  have h2 : (Nat.factorial (n - j) : ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination -a * t * hchoose

/-- Column recursion, multiplied form (k = k'+1). -/
theorem column_mul (b : ℕ → ℚ) (hb : b 1 = 1) {n k : ℕ} (h : k + 1 < n) :
    ((n : ℚ) - (k + 1)) * table b n (k + 1)
      = ∑ j ∈ Icc 2 (n - k), aux b (j - 1) * (n.choose j)
          * table b (n - j + 1) (k + 1) := by
  -- RHS as a coefficient extraction
  have hsum : (∑ j ∈ Icc 2 (n - k), aux b (j - 1) * (n.choose j)
        * table b (n - j + 1) (k + 1))
      = Nat.factorial n * coeff n
          (H b * (C ((Nat.factorial k : ℚ)⁻¹) * F b ^ k * Fp b)) := by
    rw [coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (H b)
          * coeff j (C ((Nat.factorial k : ℚ)⁻¹) * F b ^ k * Fp b)),
      Finset.mul_sum]
    rw [← Finset.sum_subset (s₁ := Icc 2 (n - k)) (s₂ := range (n + 1))]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hj1 : j = (j - 1) + 1 := by omega
      have hcoeffH : coeff j (H b) = aux b (j - 1) / Nat.factorial j := by
        conv_lhs => rw [hj1]
        rw [coeff_H_succ, show j - 1 + 1 = j by omega]
      rw [hcoeffH, coeff_G]
      have hnj : n - j + 1 = (n - j) + 1 := rfl
      rw [factorial_term _ _ n j (by omega)]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    · intro j hj hjIcc
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc] at hjIcc
      push Not at hjIcc
      by_cases hj2 : j < 2
      · interval_cases j
        · simp [coeff_zero_H]
        · have : coeff 1 (H b) = aux b 0 / Nat.factorial 1 := coeff_H_succ b 0
          rw [aux_zero b hb] at this
          simp [this]
      · have hjk : n - k < j := hjIcc (by omega)
        have htable : table b (n - j + 1) (k + 1) = 0 :=
          table_eq_zero_of_lt b (by omega)
        rw [coeff_G, htable]
        simp
  rw [hsum]
  -- Series algebra: H * (F^k F' / k!) = ((x F' - F) F^k) / k!
  have hseries : H b * (C ((Nat.factorial k : ℚ)⁻¹) * F b ^ k * Fp b)
      = C ((Nat.factorial k : ℚ)⁻¹) * ((X * Fp b - F b) * F b ^ k) := by
    have hHF := H_mul_Fp b hb
    calc H b * (C ((Nat.factorial k : ℚ)⁻¹) * F b ^ k * Fp b)
        = C ((Nat.factorial k : ℚ)⁻¹) * ((H b * Fp b) * F b ^ k) := by ring
      _ = C ((Nat.factorial k : ℚ)⁻¹) * ((X * Fp b - F b) * F b ^ k) := by
          rw [hHF]
  rw [hseries, coeff_C_mul]
  have hn : n = (n - 1) + 1 := by omega
  have hcoeff : coeff n ((X * Fp b - F b) * F b ^ k)
      = coeff (n - 1) (Fp b * F b ^ k) - coeff n (F b ^ (k + 1)) := by
    rw [sub_mul, map_sub]
    congr 1
    · conv_lhs => rw [hn]
      rw [show X * Fp b * F b ^ k = X * (Fp b * F b ^ k) by ring,
        coeff_succ_X_mul]
    · rw [pow_succ]; ring_nf
  rw [hcoeff]
  have htable1 : table b n (k + 1)
      = Nat.factorial (n - 1) * coeff (n - 1)
          (C ((Nat.factorial k : ℚ)⁻¹) * F b ^ k * Fp b) := by
    conv_lhs => rw [hn]
    rw [table_succ]
  have hcoeff1 : coeff (n - 1) (Fp b * F b ^ k)
      = Nat.factorial k * table b n (k + 1) / Nat.factorial (n - 1) := by
    have hG := coeff_G b (n - 1) k
    rw [show n - 1 + 1 = n by omega,
      show C ((Nat.factorial k : ℚ)⁻¹) * F b ^ k * Fp b
        = C ((Nat.factorial k : ℚ)⁻¹) * (F b ^ k * Fp b) by ring,
      coeff_C_mul] at hG
    rw [show Fp b * F b ^ k = F b ^ k * Fp b by ring]
    have hk0 : (Nat.factorial k : ℚ) ≠ 0 := by positivity
    calc coeff (n - 1) (F b ^ k * Fp b)
        = Nat.factorial k * ((Nat.factorial k : ℚ)⁻¹
            * coeff (n - 1) (F b ^ k * Fp b)) := by
          rw [mul_inv_cancel_left₀ hk0]
      _ = Nat.factorial k * (table b n (k + 1) / Nat.factorial (n - 1)) := by
          rw [hG]
      _ = Nat.factorial k * table b n (k + 1) / Nat.factorial (n - 1) := by
          ring
  have hcoeff2 : coeff n (F b ^ (k + 1))
      = Nat.factorial (k + 1) * table b n (k + 1) / Nat.factorial n := by
    rw [table_eq]
    field_simp
  rw [hcoeff1, hcoeff2]
  have hfactn : (Nat.factorial n : ℚ) = n * Nat.factorial (n - 1) := by
    have hnat : Nat.factorial n = n * Nat.factorial (n - 1) := by
      conv_lhs => rw [hn]
      rw [Nat.factorial_succ, show n - 1 + 1 = n by omega]
    exact_mod_cast hnat
  have hfactk : (Nat.factorial (k + 1) : ℚ) = (k + 1) * Nat.factorial k := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk0 : (Nat.factorial k : ℚ) ≠ 0 := by positivity
  have hn0 : (Nat.factorial n : ℚ) ≠ 0 := by positivity
  have hn10 : (Nat.factorial (n - 1) : ℚ) ≠ 0 := by positivity
  rw [hfactk]
  field_simp [hk0, hn0, hn10]
  linear_combination -(table b n (k + 1)) * hfactn

theorem column_recursion (b : ℕ → ℚ) (hb : b 1 = 1)
    {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    table b n k = (∑ j ∈ Icc 2 (n - k + 1), aux b (j - 1) * (n.choose j)
      * table b (n - j + 1) k) / ((n : ℚ) - k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  have h := column_mul b hb hkn
  have hne : ((n : ℚ) - (k + 1)) ≠ 0 := by
    have hlt : (k + 1 : ℚ) < n := by exact_mod_cast hkn
    positivity
  simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
  rw [show n - (k + 1) + 1 = n - k by omega, eq_div_iff hne, mul_comm]
  exact h

theorem hasSubst_F (b : ℕ → ℚ) : HasSubst (F b) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_F b)

theorem Dseries_subst_F (b : ℕ → ℚ) (hb : b 1 = 1) :
    (Dseries b hb).subst (F b) = Fp b := by
  have hunit : IsUnit (coeff 1 (F b)) := by
    have h1 : coeff 1 (F b) = 1 := by rw [coeff_one_F, hb]
    rw [h1]; exact isUnit_one
  rw [Dseries, subst_comp_subst_apply
      (PowerSeries.HasSubst.substInvOfIsUnit (F b) hunit) (hasSubst_F b),
    PowerSeries.subst_substInvOfIsUnit_left (F b) (constantCoeff_F b) hunit,
    X_subst]

/-- Defining equation of `d`: `b(n+1) = ∑_{j≤n} d(j) T(n,j)`. -/
theorem inverseEuler_key (b : ℕ → ℚ) (hb : b 1 = 1) (n : ℕ) :
    b (n + 1) = ∑ j ∈ range (n + 1), inverseEuler b hb j * table b n j := by
  have hcoeff := congrArg (coeff n) (Dseries_subst_F b hb)
  rw [coeff_subst' (hasSubst_F b), coeff_Fp] at hcoeff
  have hfin : (∑ᶠ j, coeff j (Dseries b hb) • coeff n (F b ^ j))
      = ∑ j ∈ range (n + 1), coeff j (Dseries b hb) * coeff n (F b ^ j) := by
    rw [finsum_eq_sum_of_support_subset _ (s := range (n + 1))]
    · apply Finset.sum_congr rfl
      intro j _
      rw [smul_eq_mul]
    · intro j hj
      rw [Function.mem_support] at hj
      by_contra hjr
      simp only [Finset.mem_coe, Finset.mem_range] at hjr
      push Not at hjr
      apply hj
      rw [coeff_pow_F_eq_zero_of_lt b j n (by omega), smul_zero]
  rw [hfin] at hcoeff
  have hterm : ∀ j : ℕ, coeff j (Dseries b hb) * coeff n (F b ^ j)
      = (inverseEuler b hb j * table b n j) / Nat.factorial n := by
    intro j
    rw [inverseEuler, table_eq]
    have h1 : (Nat.factorial j : ℚ) ≠ 0 := by positivity
    have h2 : (Nat.factorial n : ℚ) ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_div] at hcoeff
  have hn0 : (Nat.factorial n : ℚ) ≠ 0 := by positivity
  have h2 := congrArg (fun x : ℚ => x * (Nat.factorial n : ℚ)) hcoeff
  field_simp at h2
  linarith [h2]

theorem production (b : ℕ → ℚ) (hb : b 1 = 1) (n k : ℕ) :
    table b (n + 1) (k + 1)
      = ∑ j ∈ Icc k n, (j.choose k : ℚ) * inverseEuler b hb (j - k)
          * table b n j := by
  by_cases hkn : k ≤ n
  · -- Reindex j = k + m
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    have hrange : n + 1 - k = n - k + 1 := by omega
    rw [hrange]
    -- Expand each term and the coefficient convolution
    have hexpand : ∀ m : ℕ,
        ((k + m).choose k : ℚ) * inverseEuler b hb (k + m - k)
            * table b n (k + m)
          = Nat.factorial n / Nat.factorial k
            * ∑ i ∈ range (n + 1), coeff i (F b ^ k)
              * (inverseEuler b hb m / Nat.factorial m
                * coeff (n - i) (F b ^ m)) := by
      intro m
      rw [Nat.add_sub_cancel_left, table_eq]
      have hcoeff : coeff n (F b ^ (k + m))
          = ∑ i ∈ range (n + 1), coeff i (F b ^ k) * coeff (n - i) (F b ^ m) := by
        rw [pow_add, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => coeff i (F b ^ k) * coeff j (F b ^ m))]
      rw [hcoeff]
      conv_lhs => rw [← mul_assoc, Finset.mul_sum]
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hchoose : ((k + m).choose k : ℚ) * Nat.factorial k
          * Nat.factorial m = Nat.factorial (k + m) := by
        have h := Nat.choose_mul_factorial_mul_factorial
          (n := k + m) (k := k) (by omega)
        rw [Nat.add_sub_cancel_left] at h
        exact_mod_cast h
      have hk0 : (Nat.factorial k : ℚ) ≠ 0 := by positivity
      have hm0 : (Nat.factorial m : ℚ) ≠ 0 := by positivity
      have hkm0 : (Nat.factorial (k + m) : ℚ) ≠ 0 := by positivity
      field_simp
      linear_combination
        (inverseEuler b hb m * coeff i (F b ^ k) * coeff (n - i) (F b ^ m))
          * hchoose
    rw [Finset.sum_congr rfl (fun m _ => hexpand m), ← Finset.mul_sum,
      Finset.sum_comm]
    -- Inner sum over m, for each i
    have hinner : ∀ i : ℕ, i ≤ n →
        coeff i (F b ^ k)
          * ∑ m ∈ range (n - k + 1), inverseEuler b hb m / Nat.factorial m
              * coeff (n - i) (F b ^ m)
        = coeff i (F b ^ k) * (b (n - i + 1) / Nat.factorial (n - i)) := by
      intro i hi
      by_cases hik : i < k
      · rw [coeff_pow_F_eq_zero_of_lt b k i hik, zero_mul, zero_mul]
      · congr 1
        have hsum : (∑ m ∈ range (n - k + 1),
              inverseEuler b hb m / Nat.factorial m * coeff (n - i) (F b ^ m))
            = ∑ m ∈ range (n - i + 1),
              inverseEuler b hb m / Nat.factorial m * coeff (n - i) (F b ^ m) := by
          apply Eq.symm
          apply Finset.sum_subset
          · intro m hm
            rw [Finset.mem_range] at hm ⊢
            omega
          · intro m hm hmi
            rw [Finset.mem_range] at hm hmi
            push Not at hmi
            rw [coeff_pow_F_eq_zero_of_lt b m (n - i) (by omega), mul_zero]
        rw [hsum]
        have hterm : ∀ m : ℕ, inverseEuler b hb m / Nat.factorial m
              * coeff (n - i) (F b ^ m)
            = (inverseEuler b hb m * table b (n - i) m)
              / Nat.factorial (n - i) := by
          intro m
          rw [table_eq]
          have hm0 : (Nat.factorial m : ℚ) ≠ 0 := by positivity
          have hni0 : (Nat.factorial (n - i) : ℚ) ≠ 0 := by positivity
          field_simp
        rw [Finset.sum_congr rfl (fun m _ => hterm m), ← Finset.sum_div,
          ← inverseEuler_key b hb (n - i)]
    have hsum2 : (∑ i ∈ range (n + 1), ∑ m ∈ range (n - k + 1),
          coeff i (F b ^ k) * (inverseEuler b hb m / Nat.factorial m
            * coeff (n - i) (F b ^ m)))
        = ∑ i ∈ range (n + 1),
          coeff i (F b ^ k) * (b (n - i + 1) / Nat.factorial (n - i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.mul_sum]
      exact hinner i (by rw [Finset.mem_range] at hi; omega)
    rw [hsum2]
    -- Reassemble as coefficient of F^k * F' / k!
    rw [table_succ]
    have hcoeff2 : coeff n (C ((Nat.factorial k : ℚ)⁻¹) * F b ^ k * Fp b)
        = (Nat.factorial k : ℚ)⁻¹
          * ∑ i ∈ range (n + 1),
            coeff i (F b ^ k) * (b (n - i + 1) / Nat.factorial (n - i)) := by
      rw [show C ((Nat.factorial k : ℚ)⁻¹) * F b ^ k * Fp b
          = C ((Nat.factorial k : ℚ)⁻¹) * (F b ^ k * Fp b) by ring,
        coeff_C_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i (F b ^ k) * coeff j (Fp b))]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [coeff_Fp]
    rw [hcoeff2]
    field_simp
  · push Not at hkn
    rw [table_eq_zero_of_lt b (by omega : n + 1 < k + 1),
      Finset.Icc_eq_empty_of_lt (by omega)]
    simp

/-- The three conjuncts for arbitrary `b` with `b 1 = 1`. -/
theorem main_general (b : ℕ → ℚ) (hb : b 1 = 1) :
    (∀ n, table b n n = 1)
    ∧ (∀ n k, 0 < k → k < n → table b n k =
        (∑ j ∈ Icc 2 (n - k + 1), aux b (j - 1) * (n.choose j : ℚ)
          * table b (n - j + 1) k) / ((n : ℚ) - k))
    ∧ (∀ n k, table b (n + 1) (k + 1)
        = ∑ j ∈ Icc k n, (j.choose k : ℚ) * inverseEuler b hb (j - k)
            * table b n j) :=
  ⟨fun n => table_diagonal b hb n,
   fun n k hk hkn => column_recursion b hb hk hkn,
   fun n k => production b hb n k⟩

/-- Table recurrence (exponential formula), for definition alignment. -/
theorem table_recurrence (b : ℕ → ℚ) (n k : ℕ) :
    table b (n + 1) (k + 1)
      = ∑ j ∈ range (n + 1), (n.choose j : ℚ) * b (j + 1)
          * table b (n - j) k := by
  rw [table_succ,
    show C ((Nat.factorial k : ℚ)⁻¹) * F b ^ k * Fp b
      = C ((Nat.factorial k : ℚ)⁻¹) * (F b ^ k * Fp b) by ring,
    coeff_C_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (F b ^ k) * coeff j (Fp b)),
    Finset.mul_sum, ← Finset.sum_range_reflect, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have h1 : n - (n - j) = j := by omega
  have h2 : n + 1 - 1 - j = n - j := by omega
  rw [h2, h1, coeff_Fp, table_eq]
  have hchoose : (n.choose j : ℚ) * Nat.factorial j
      * Nat.factorial (n - j) = Nat.factorial n := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
  have hk0 : (Nat.factorial k : ℚ) ≠ 0 := by positivity
  have hj0 : (Nat.factorial j : ℚ) ≠ 0 := by positivity
  have hnj0 : (Nat.factorial (n - j) : ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination
    -(b (j + 1) * coeff (n - j) (F b ^ k)) * hchoose

/-- Key convolution identity for `aux` (equivalent to OEIS `c` recurrence). -/
theorem aux_key (b : ℕ → ℚ) (hb : b 1 = 1) {N : ℕ} (hN : 2 ≤ N) :
    (∑ j ∈ Icc 2 N, (N.choose j : ℚ) * aux b (j - 1) * b (N - j + 1))
      = ((N : ℚ) - 1) * b N := by
  have hcoeff := congrArg (coeff N) (H_mul_Fp b hb)
  rw [coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (H b) * coeff j (Fp b))] at hcoeff
  have hrhs : coeff N (X * Fp b - F b)
      = b N / Nat.factorial (N - 1) - b N / Nat.factorial N := by
    rw [map_sub]
    have h1 : coeff N (X * Fp b) = b N / Nat.factorial (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [coeff_succ_X_mul, coeff_Fp, show N - 1 + 1 = N by omega]
    have h2 : coeff N (F b) = b N / Nat.factorial N := by
      rw [coeff_F]
      simp [show N ≠ 0 by omega]
    rw [h1, h2]
  rw [hrhs] at hcoeff
  have hsum : (∑ j ∈ Icc 2 N, (N.choose j : ℚ) * aux b (j - 1)
        * b (N - j + 1)) / Nat.factorial N
      = ∑ j ∈ range (N + 1), coeff j (H b) * coeff (N - j) (Fp b) := by
    rw [Finset.sum_div]
    have hterm : ∀ j ∈ Icc 2 N,
        (N.choose j : ℚ) * aux b (j - 1) * b (N - j + 1) / Nat.factorial N
          = coeff j (H b) * coeff (N - j) (Fp b) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hcoeffH : coeff j (H b) = aux b (j - 1) / Nat.factorial j := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        rw [coeff_H_succ, show j - 1 + 1 = j by omega]
      rw [hcoeffH, coeff_Fp]
      have hfact := factorial_term (aux b (j - 1)) (b (N - j + 1)) N j
        (by omega)
      have hN0 : (Nat.factorial N : ℚ) ≠ 0 := by positivity
      rw [div_eq_iff hN0, mul_comm _ (Nat.factorial N : ℚ), hfact]
      ring
    rw [Finset.sum_congr rfl hterm]
    apply Finset.sum_subset (s₁ := Icc 2 N) (s₂ := range (N + 1))
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    · intro j hj hjIcc
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc] at hjIcc
      push Not at hjIcc
      have hj2 : j < 2 := by
        by_contra hc
        push Not at hc
        exact absurd (hjIcc hc) (by omega)
      interval_cases j
      · simp [coeff_zero_H]
      · have h1 : coeff 1 (H b) = aux b 0 / Nat.factorial 1 :=
          coeff_H_succ b 0
        rw [aux_zero b hb] at h1
        simp [h1]
  rw [← hsum] at hcoeff
  have hfactN : (Nat.factorial N : ℚ) = N * Nat.factorial (N - 1) := by
    have hnat : Nat.factorial N = N * Nat.factorial (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [Nat.factorial_succ, show N - 1 + 1 = N by omega]
    exact_mod_cast hnat
  have hN0 : (Nat.factorial N : ℚ) ≠ 0 := by positivity
  have hN10 : (Nat.factorial (N - 1) : ℚ) ≠ 0 := by positivity
  have h2 := congrArg (fun x : ℚ => x * (Nat.factorial N : ℚ)) hcoeff
  rw [div_mul_cancel₀ _ hN0, sub_mul, div_mul_cancel₀ _ hN0, hfactN] at h2
  field_simp [hN10] at h2
  linarith [h2]


/-- `aux` satisfies the OEIS `c` recurrence verbatim. -/
theorem aux_recurrence (b : ℕ → ℚ) (hb : b 1 = 1) {n : ℕ} (hn : 1 ≤ n) :
    aux b n = n * b (n + 1)
      - ∑ j ∈ Icc 1 (n - 1), ((n + 1).choose (j + 1) : ℚ)
          * b (n - j + 1) * aux b j := by
  have hkey := aux_key b hb (N := n + 1) (by omega)
  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1)] at hkey
  simp only [Nat.choose_self, Nat.cast_one, one_mul] at hkey
  rw [show n + 1 - 1 = n by omega, show n + 1 - (n + 1) + 1 = 1 by omega,
    hb, mul_one] at hkey
  have hreindex :
      (∑ j ∈ Icc 2 n, ((n + 1).choose j : ℚ) * aux b (j - 1)
          * b (n + 1 - j + 1))
        = ∑ j ∈ Icc 1 (n - 1), ((n + 1).choose (j + 1) : ℚ)
            * b (n - j + 1) * aux b j := by
    rw [← Finset.Ico_add_one_right_eq_Icc,
      ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
    have hrange : n + 1 - 2 = n - 1 + 1 - 1 := by omega
    rw [hrange]
    apply Finset.sum_congr rfl
    intro m _
    have e1 : 2 + m - 1 = 1 + m := by omega
    have e2 : n + 1 - (2 + m) + 1 = n - (1 + m) + 1 := by omega
    rw [e1, e2]
    ring
  rw [hreindex] at hkey
  push_cast at hkey
  linarith [hkey]




end

end A307804

namespace OMA.S_oeis_a307804

open PowerSeries Finset

private theorem F_eq (b : ℕ → ℚ) : F b = _root_.A307804.F b := by
  ext n
  simp [F, egf, _root_.A307804.F, PowerSeries.coeff_mk]
  by_cases hn : n = 0 <;> simp [hn]

private theorem table_eq_ours (b : ℕ → ℚ) : ∀ k n, table b n k = _root_.A307804.table b n k := by
  intro k
  induction k with
  | zero =>
    intro n
    cases n with
    | zero =>
      simp [table, _root_.A307804.table, _root_.A307804.F]
    | succ n =>
      simp [table, _root_.A307804.table]
  | succ k ih =>
    intro n
    cases n with
    | zero =>
      simp [table, _root_.A307804.table, _root_.A307804.constantCoeff_F]
    | succ n =>
      have hrec : table b (n+1) (k+1)
          = ∑ i ∈ range (n+1), (n.choose i : ℚ) * b (i+1) * table b (n-i) k := by
        rw [table]
      rw [hrec, _root_.A307804.table_recurrence]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih]

private theorem aux_eq_ours (b : ℕ → ℚ) (hb : b 1 = 1) :
    ∀ n, aux b n = _root_.A307804.aux b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 0
    · subst hn; simp [aux, _root_.A307804.aux_zero b hb]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hrec : aux b n = n * b (n+1)
          - ∑ j ∈ Icc 1 (n-1), ((n+1).choose (j+1) : ℚ) * b (n-j+1) * aux b j := by
        rw [aux]
        simp only [hn, ↓reduceIte]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_Icc] at hj
        rw [dif_pos (by omega)]
      rw [hrec, _root_.A307804.aux_recurrence b hb hn1]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [ih j (by omega)]

private theorem inverseEuler_eq_ours (b : ℕ → ℚ) (hb : b 1 = 1) (n : ℕ) :
    inverseEuler b hb n = _root_.A307804.inverseEuler b hb n := by
  have hrate : rate b hb = _root_.A307804.Dseries b hb := by
    unfold rate _root_.A307804.Dseries _root_.A307804.Fp
    congr 1
    · congr 1
      exact F_eq b
    · rw [F_eq]
  simp only [inverseEuler, _root_.A307804.inverseEuler, ec, hrate]

private theorem graphEntry_eq_ours (n k : ℕ) :
    graphEntry n k = _root_.A307804.table connectedCount n k := by
  show n.factorial * coeff n (C ((k.factorial : ℚ)⁻¹) * (F connectedCount) ^ k)
      = _root_.A307804.table connectedCount n k
  rw [F_eq]
  rfl

private theorem connectedCount_one : connectedCount 1 = 1 := by
  classical
  have hfilter : univ.filter (fun G : Matrix 1 => Regular G ∧ Connected G)
      = {fun _ _ => 2} := by
    ext G
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hreg, -⟩
      funext i j
      fin_cases i
      fin_cases j
      have h := hreg.1 0
      simp at h
      exact Fin.ext h
    · intro h
      subst h
      constructor
      · constructor <;> intro i <;> simp
      · intro A hne hne2
        exfalso
        apply hne2
        ext x
        fin_cases x
        simp only [mem_univ, iff_true]
        obtain ⟨y, hy⟩ := hne
        fin_cases y
        exact hy
  unfold connectedCount
  simp [hfilter]

theorem main :
    (∀ (b : ℕ → ℚ) (hb : b 1 = 1),
      (∀ n, table b n n = 1) ∧
      (∀ n k, 0 < k → k < n → table b n k =
        (∑ j∈Icc 2 (n-k+1), aux b (j-1)*(n.choose j:ℚ)*table b (n-j+1) k)/((n:ℚ)-k)) ∧
      (∀ n k, table b (n+1) (k+1) = ∑ j∈Icc k n,
        (j.choose k:ℚ)*inverseEuler b hb (j-k)*table b n j)) ∧
    (∃ hb : connectedCount 1 = 1,
      (∀ n, graphEntry n n = 1) ∧
      (∀ n k, 0 < k → k < n → graphEntry n k =
        (∑ j∈Icc 2 (n-k+1), aux connectedCount (j-1)*(n.choose j:ℚ)*graphEntry (n-j+1) k)/((n:ℚ)-k)) ∧
      (∀ n k, graphEntry (n+1) (k+1) = ∑ j∈Icc k n,
        (j.choose k:ℚ)*inverseEuler connectedCount hb (j-k)*graphEntry n j)) := by
  constructor
  · intro b hb
    obtain ⟨h1, h2, h3⟩ := _root_.A307804.main_general b hb
    refine ⟨fun n => ?_, fun n k hk hkn => ?_, fun n k => ?_⟩
    · rw [table_eq_ours]; exact h1 n
    · rw [table_eq_ours]
      have := h2 n k hk hkn
      rw [this]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [aux_eq_ours b hb, table_eq_ours]
    · rw [table_eq_ours, h3 n k]
      apply Finset.sum_congr rfl
      intro j _
      rw [inverseEuler_eq_ours, table_eq_ours]
  · refine ⟨connectedCount_one, fun n => ?_, fun n k hk hkn => ?_, fun n k => ?_⟩
    · rw [graphEntry_eq_ours]
      exact (_root_.A307804.main_general connectedCount connectedCount_one).1 n
    · rw [graphEntry_eq_ours]
      have := (_root_.A307804.main_general connectedCount connectedCount_one).2.1 n k hk hkn
      rw [this]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [aux_eq_ours connectedCount connectedCount_one, graphEntry_eq_ours]
    · rw [graphEntry_eq_ours,
        (_root_.A307804.main_general connectedCount connectedCount_one).2.2 n k]
      apply Finset.sum_congr rfl
      intro j _
      rw [inverseEuler_eq_ours, graphEntry_eq_ours]


end OMA.S_oeis_a307804
