/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FollowerLoadColumn.IntervalCert
public import FollowerLoadColumn.Part2
public import FollowerLoadColumn.Part3
public import FollowerLoadColumn.Part4
public import FollowerLoadColumn.Roots
public import FollowerLoadColumn.Spectral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

/-!
# Part 5: First-Mass Horizon and Exact Supremal Stability Load for `n ≤ 3`

Proves Theorem T5 (`part5_first_mass_horizon_and_exact_supremum_le_three`):
- For `n ∈ {1, 2, 3}` and any interior configuration `(α, β) ∈ 𝒫_n°`, if `e_k(ν) > 0`
  for all `1 ≤ k ≤ n` and `ν ∈ (0, κ]`, then `α₁ κ < κ₀`.
- Consequently `α₁ κ_crit(α, β) ≤ κ₀` on `𝒫_n°`, and
  `κ*(1) = κ₀`, `κ*(2) = κ₀ + π`, `κ*(3) = κ₀ + 2π` across all three supremum definitions.
-/

namespace FollowerLoadColumn

open MeasureTheory

/-! ### Explicit `n = 1, 2, 3` minor formulas and `D₂`, `Φ` helpers -/

private noncomputable def D2xy (a b : ℝ) : ℝ :=
  (2 - 2 * Real.cos a - a * Real.sin a) * ((b - a) * Real.sin (b - a)) +
    Delta1 a * Delta1 (b - a)

private noncomputable def PhiFun (y : ℝ) : ℝ :=
  (-Delta1 (kappa0 + y)) / (y * Real.sin y)

private lemma det_deltaMat_two_eq_D2xy (a b : ℝ) :
    (deltaMat ![a, b]).det = D2xy a b := by
  have h2 := det_deltaMat_fin2 a (b - a)
  dsimp only [D2xy]
  rwa [add_sub_cancel] at h2

private lemma det_deltaMat_three_eq_kappa0 (h2 h3 : ℝ) :
    (deltaMat ![kappa0, kappa0 + h2, kappa0 + h2 + h3]).det =
      (2 - 2 * Real.cos kappa0 - kappa0 * Real.sin kappa0) *
        (Delta1 h2 * (h3 * Real.sin h3) + (h2 * Real.sin h2) * Delta1 h3) := by
  have h3d := det_deltaMat_fin3 kappa0 h2 h3
  rw [h3d, Delta1_kappa0]
  ring

private lemma D2xy_kappa0 (x : ℝ) :
    D2xy kappa0 x =
      (2 - 2 * Real.cos kappa0 - kappa0 * Real.sin kappa0) * ((x - kappa0) * Real.sin (x - kappa0)) := by
  unfold D2xy
  rw [Delta1_kappa0, zero_mul, add_zero]

private lemma c0_pos : 0 < 2 - 2 * Real.cos kappa0 - kappa0 * Real.sin kappa0 :=
  auxB_pos_of_Ioo_zero_two_pi kappa0_pos (by linarith [kappa0_lt_three_halves_pi, Real.pi_pos])

private lemma submatrix_det_pair {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) (hij : i < j) :
    ((deltaMat x).submatrix (Subtype.val : ({i, j} : Finset (Fin n)) → Fin n) Subtype.val).det =
      D2xy (x i) (x j) := by
  have hne : i ≠ j := ne_of_lt hij
  let S : Finset (Fin n) := {i, j}
  let e : Fin 2 ≃ S :=
    { toFun := fun k => if k = 0 then ⟨i, by simp [S]⟩ else ⟨j, by simp [S]⟩
      invFun := fun a => if a.val = i then 0 else 1
      left_inv := fun k => by fin_cases k <;> simp [hne.symm]
      right_inv := fun a => by
        rcases a with ⟨a, ha⟩
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> simp [hne.symm] }
  rw [← Matrix.det_reindex_self e.symm]
  have hmat : Matrix.reindex e.symm e.symm
        ((deltaMat x).submatrix (Subtype.val : S → Fin n) Subtype.val) = deltaMat ![x i, x j] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, deltaMat, e, le_of_lt hij, not_le_of_gt hij]
  rw [hmat, det_deltaMat_two_eq_D2xy]

private lemma elemSymm1_fin2 (α β : Fin 2 → ℝ) (hint : IsInterior α β) (ν : ℝ) :
    elemSymm (influenceMat α β ν) 1 = Real.tan (β 0) * Delta1 (ν * α 0) + Delta1 ν := by
  unfold influenceMat
  rw [elemSymm_mul_diagonal _ _ (by omega : 1 ≤ 2)]
  have hpc : Finset.powersetCard 1 (Finset.univ : Finset (Fin 2)) = {{(0 : Fin 2)}, {(1 : Fin 2)}} := by
    decide
  rw [hpc, Finset.sum_pair (by decide)]
  have hα1 : α 1 = 1 := (hint.2.2.1 1 rfl).1
  have hβ1 : Real.tan (β 1) = 1 := by rw [(hint.2.2.1 1 rfl).2, Real.tan_pi_div_four]
  have hdet_sing : ∀ k : Fin 2,
      ((deltaMat (fun i => ν * α i)).submatrix (Subtype.val : ({k} : Finset (Fin 2)) → Fin 2) Subtype.val).det =
        Delta1 (ν * α k) := fun k => by
    let e : Fin 1 ≃ ({k} : Finset (Fin 2)) :=
      { toFun := fun _ => ⟨k, Finset.mem_singleton_self k⟩
        invFun := fun _ => 0
        left_inv := fun a => Subsingleton.elim _ _
        right_inv := fun a => Subtype.ext (Finset.mem_singleton.mp a.2).symm }
    rw [← Matrix.det_reindex_self e.symm, Matrix.det_fin_one]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, deltaMat, Delta1, e]
  rw [Finset.prod_singleton, Finset.prod_singleton, hdet_sing 0, hdet_sing 1, hα1, hβ1, mul_one, one_mul]

private lemma elemSymm2_fin2 (α β : Fin 2 → ℝ) (hint : IsInterior α β) (ν : ℝ) :
    elemSymm (influenceMat α β ν) 2 = Real.tan (β 0) * (deltaMat (fun i => ν * α i)).det := by
  rw [elemSymm_n_eq_det]
  unfold influenceMat
  rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two, (hint.2.2.1 1 rfl).2, Real.tan_pi_div_four, mul_one]
  ring

private lemma elemSymm1_fin3 (α β : Fin 3 → ℝ) (hint : IsInterior α β) (ν : ℝ) :
    elemSymm (influenceMat α β ν) 1 =
      Real.tan (β 0) * Delta1 (ν * α 0) + Real.tan (β 1) * Delta1 (ν * α 1) + Delta1 ν := by
  unfold influenceMat
  rw [elemSymm_mul_diagonal _ _ (by omega : 1 ≤ 3)]
  have hpc : Finset.powersetCard 1 (Finset.univ : Finset (Fin 3)) =
      {{(0 : Fin 3)}, {(1 : Fin 3)}, {(2 : Fin 3)}} := by decide
  rw [hpc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have hα2 : α 2 = 1 := (hint.2.2.1 2 rfl).1
  have hβ2 : Real.tan (β 2) = 1 := by rw [(hint.2.2.1 2 rfl).2, Real.tan_pi_div_four]
  have hdet_sing : ∀ k : Fin 3,
      ((deltaMat (fun i => ν * α i)).submatrix (Subtype.val : ({k} : Finset (Fin 3)) → Fin 3) Subtype.val).det =
        Delta1 (ν * α k) := fun k => by
    let e : Fin 1 ≃ ({k} : Finset (Fin 3)) :=
      { toFun := fun _ => ⟨k, Finset.mem_singleton_self k⟩
        invFun := fun _ => 0
        left_inv := fun a => Subsingleton.elim _ _
        right_inv := fun a => Subtype.ext (Finset.mem_singleton.mp a.2).symm }
    rw [← Matrix.det_reindex_self e.symm, Matrix.det_fin_one]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, deltaMat, Delta1, e]
  rw [Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton,
    hdet_sing 0, hdet_sing 1, hdet_sing 2, hα2, hβ2, mul_one, one_mul]
  ring

private lemma elemSymm2_fin3 (α β : Fin 3 → ℝ) (hint : IsInterior α β) (ν : ℝ) :
    elemSymm (influenceMat α β ν) 2 =
      Real.tan (β 0) * Real.tan (β 1) * D2xy (ν * α 0) (ν * α 1) +
      Real.tan (β 0) * D2xy (ν * α 0) ν +
      Real.tan (β 1) * D2xy (ν * α 1) ν := by
  unfold influenceMat
  rw [elemSymm_mul_diagonal _ _ (by omega : 2 ≤ 3)]
  have hpc : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) =
      {{(0 : Fin 3), 1}, {(0 : Fin 3), 2}, {(1 : Fin 3), 2}} := by decide
  rw [hpc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have hα2 : α 2 = 1 := (hint.2.2.1 2 rfl).1
  have hβ2 : Real.tan (β 2) = 1 := by rw [(hint.2.2.1 2 rfl).2, Real.tan_pi_div_four]
  rw [Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    submatrix_det_pair _ 0 1 (by decide), submatrix_det_pair _ 0 2 (by decide),
    submatrix_det_pair _ 1 2 (by decide), hα2, hβ2, mul_one, mul_one, mul_one]
  ring

private lemma elemSymm3_fin3 (α β : Fin 3 → ℝ) (hint : IsInterior α β) (ν : ℝ) :
    elemSymm (influenceMat α β ν) 3 =
      Real.tan (β 0) * Real.tan (β 1) * (deltaMat (fun i => ν * α i)).det := by
  rw [elemSymm_n_eq_det]
  unfold influenceMat
  rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three, (hint.2.2.1 2 rfl).2, Real.tan_pi_div_four, mul_one]
  ring

/-! ### Auxiliary calculus lemmas for Subcases 3.2 and 3.3 -/

private lemma sin_div_strictAntiOn_Ioc_zero_kappa0 :
    StrictAntiOn (fun h : ℝ => Real.sin h / h) (Set.Ioc 0 kappa0) := by
  intro a ha b hb hab
  have hftc : ∫ t in a..b, (-Delta1 t / t ^ 2) = Real.sin b / b - Real.sin a / a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (f := fun t => Real.sin t / t) (fun t ht => ?_) ?_
    · rw [Set.uIcc_of_le (le_of_lt hab)] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le ha.1 ht.1
      have hd := (Real.hasDerivAt_sin t).div (hasDerivAt_id' t) (ne_of_gt ht_pos)
      refine hd.congr_deriv ?_; unfold Delta1; field_simp [ne_of_gt ht_pos]; ring
    · refine ((continuous_Delta1.neg.continuousOn).div (continuous_pow 2).continuousOn ?_).intervalIntegrable_of_Icc
        (μ := volume) (le_of_lt hab)
      intro t ht; exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha.1 ht.1))
  have hneg : ∫ t in a..b, (-Delta1 t / t ^ 2) < 0 := by
    have hpos : 0 < ∫ t in a..b, (Delta1 t / t ^ 2) := by
      refine intervalIntegral.integral_pos hab
        ((continuous_Delta1.continuousOn).div (continuous_pow 2).continuousOn fun t ht =>
          pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha.1 ht.1)))
        (fun t ht => ?_) ?_
      · have ht0 : 0 < t := lt_trans ha.1 ht.1
        by_cases hte : t = kappa0
        · rw [hte, Delta1_kappa0, zero_div]
        · exact le_of_lt (div_pos (Delta1_pos_of_Ioo_zero_kappa0 ht0 (lt_of_le_of_ne (le_trans ht.2 hb.2) hte))
            (sq_pos_of_pos ht0))
      · refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        have hm0 : 0 < (a + b) / 2 := by linarith [ha.1]
        have hm1 : (a + b) / 2 < kappa0 := by linarith [hb.2]
        exact div_pos (Delta1_pos_of_Ioo_zero_kappa0 hm0 hm1) (sq_pos_of_pos hm0)
    have hneg_eq : (∫ t in a..b, (-Delta1 t / t ^ 2)) = -(∫ t in a..b, (Delta1 t / t ^ 2)) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ => neg_div _ _
    linarith
  linarith

private lemma abs_sin_lt_of_pos {h : ℝ} (hh : 0 < h) : |Real.sin h| < h := by
  have h1 : 0 < h - Real.sin h := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := h)
      (f := fun t => t - Real.sin t) (fun t _ => (hasDerivAt_id' t).fun_sub (Real.hasDerivAt_sin t))
      ((continuous_const.sub Real.continuous_cos).intervalIntegrable 0 h)
    have hpos : 0 < ∫ t in (0 : ℝ)..h, (1 - Real.cos t) := by
      refine intervalIntegral.integral_pos hh (continuous_const.sub Real.continuous_cos).continuousOn
        (fun t _ => by linarith [Real.cos_le_one t]) ?_
      set m := min (h / 2) 1
      have hm0 : 0 < m := lt_min (by positivity) zero_lt_one
      have hmh : m ≤ h := le_trans (min_le_left _ _) (by linarith)
      have hm_lt_pi : m < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.two_le_pi])
      refine ⟨m, ⟨le_of_lt hm0, hmh⟩, ?_⟩
      have hs : 0 < Real.sin m := Real.sin_pos_of_pos_of_lt_pi hm0 hm_lt_pi
      have hsc := Real.sin_sq_add_cos_sq m
      have hne1 : Real.cos m ≠ 1 := fun e => by rw [e] at hsc; nlinarith
      linarith [lt_of_le_of_ne (Real.cos_le_one m) hne1]
    simp only [Real.sin_zero, sub_zero] at hftc
    linarith
  have h2 : 0 < h + Real.sin h := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := h)
      (f := fun t => t + Real.sin t) (fun t _ => (hasDerivAt_id' t).fun_add (Real.hasDerivAt_sin t))
      ((continuous_const.add Real.continuous_cos).intervalIntegrable 0 h)
    have hpos : 0 < ∫ t in (0 : ℝ)..h, (1 + Real.cos t) := by
      refine intervalIntegral.integral_pos hh (continuous_const.add Real.continuous_cos).continuousOn
        (fun t _ => by linarith [Real.neg_one_le_cos t]) ?_
      set m := min (h / 2) 1
      have hm0 : 0 < m := lt_min (by positivity) zero_lt_one
      have hmh : m ≤ h := le_trans (min_le_left _ _) (by linarith)
      have hm_lt_pi : m < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.two_le_pi])
      refine ⟨m, ⟨le_of_lt hm0, hmh⟩, ?_⟩
      have hs : 0 < Real.sin m := Real.sin_pos_of_pos_of_lt_pi hm0 hm_lt_pi
      have hsc := Real.sin_sq_add_cos_sq m
      have hne : Real.cos m ≠ -1 := fun e => by rw [e] at hsc; nlinarith
      linarith [lt_of_le_of_ne (Real.neg_one_le_cos m) hne.symm]
    simp only [Real.sin_zero, add_zero] at hftc
    linarith
  rw [abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma pFun_strictMonoOn_of_sin_ne_zero {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hsin : ∀ h ∈ Set.Icc a b, Real.sin h ≠ 0) :
    pFun a < pFun b := by
  have hd : ∀ h ∈ Set.Icc a b, HasDerivAt pFun (1 / Real.sin h ^ 2 - 1 / h ^ 2) h := by
    intro h hh
    have hh_pos : 0 < h := lt_of_lt_of_le ha hh.1
    have h1 : HasDerivAt (fun s : ℝ => 1 / s) (-(1 / h ^ 2)) h := by
      have := (hasDerivAt_const h (1 : ℝ)).fun_div (hasDerivAt_id' h) (ne_of_gt hh_pos)
      refine this.congr_deriv ?_; field_simp [ne_of_gt hh_pos]; ring
    have h2 : HasDerivAt (fun s : ℝ => Real.cos s / Real.sin s) (-(1 / Real.sin h ^ 2)) h := by
      have := (Real.hasDerivAt_cos h).div (Real.hasDerivAt_sin h) (hsin h hh)
      refine this.congr_deriv ?_
      have hsc := Real.sin_sq_add_cos_sq h
      field_simp [hsin h hh]; nlinarith
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hcont : ContinuousOn (fun h : ℝ => 1 / Real.sin h ^ 2 - 1 / h ^ 2) (Set.Icc a b) :=
    (continuousOn_const.div (Real.continuous_sin.pow 2).continuousOn fun h hh => pow_ne_zero 2 (hsin h hh)).sub
      (continuousOn_const.div (continuous_pow 2).continuousOn fun h hh => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha hh.1)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun h hh => hd h (by rwa [Set.uIcc_of_le (le_of_lt hab)] at hh))
    (hcont.intervalIntegrable_of_Icc (μ := volume) (le_of_lt hab))
  have hpos_val : ∀ h ∈ Set.Icc a b, 0 < 1 / Real.sin h ^ 2 - 1 / h ^ 2 := fun h hh => by
    have hh_pos : 0 < h := lt_of_lt_of_le ha hh.1
    have hs_lt : |Real.sin h| < h := abs_sin_lt_of_pos hh_pos
    have hsq_lt : Real.sin h ^ 2 < h ^ 2 := by
      rw [← sq_abs (Real.sin h)]
      exact pow_lt_pow_left₀ hs_lt (abs_nonneg _) two_ne_zero
    have hsq_pos : 0 < Real.sin h ^ 2 := sq_pos_of_ne_zero (hsin h hh)
    have hdiv := one_div_lt_one_div_of_lt hsq_pos hsq_lt
    linarith
  have hpos_int : 0 < ∫ h in a..b, (1 / Real.sin h ^ 2 - 1 / h ^ 2) :=
    intervalIntegral.integral_pos hab hcont (fun h hh => le_of_lt (hpos_val h ⟨le_of_lt hh.1, hh.2⟩))
      ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, hpos_val ((a + b) / 2) ⟨by linarith, by linarith⟩⟩
  linarith

/-! ### Step 3.3.1: `D2xy x2 ν₀ < 0` on `(κ₀, κ₀ + π) × (κ₁, κ₀ + 2π)` -/

private lemma D2xy_at_kappa1_nonpos (x2 : ℝ) : D2xy x2 (kappaRoot 1) ≤ 0 := by
  set b : ℝ := kappaRoot 1
  set c : ℝ := Real.cos b
  set h : ℝ := b - x2
  have hc_pos : 0 < c := cos_kappa1_pos
  have hsin_b : Real.sin b = b * c := sin_kappaRoot 1
  have hsc_b : Real.sin b ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq b
  have hsc_h : Real.sin h ^ 2 + Real.cos h ^ 2 = 1 := Real.sin_sq_add_cos_sq h
  have hx2_eq : x2 = b - h := by dsimp [h]; ring
  have hsin_x2 : Real.sin x2 = b * c * Real.cos h - c * Real.sin h := by
    rw [hx2_eq, Real.sin_sub, hsin_b]
  have hcos_x2 : Real.cos x2 = c * Real.cos h + b * c * Real.sin h := by
    rw [hx2_eq, Real.cos_sub, hsin_b]
  have hmul : c * D2xy x2 b = -(c * h - Real.sin h) ^ 2 := by
    have hbc2 : (1 + b ^ 2) * c ^ 2 = 1 := by rw [hsin_b] at hsc_b; linarith
    have hdet2' : D2xy x2 b = (deltaMat ![x2, b]).det := (det_deltaMat_two_eq_D2xy x2 b).symm
    rw [hdet2', Matrix.det_fin_two]
    unfold deltaMat
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      le_refl, ↓reduceIte, show (0 : Fin 2) ≤ 1 by decide, show ¬((1 : Fin 2) ≤ 0) by decide]
    have hd22 : Real.sin b - b * Real.cos b + Real.sin (b - b) = 0 := by
      rw [sub_self, Real.sin_zero, add_zero, hsin_b]; ring
    have hd12 : Real.sin b - x2 * Real.cos b + Real.sin (x2 - b) = c * h - Real.sin h := by
      rw [show x2 - b = -h by dsimp [h]; ring, Real.sin_neg, hsin_b, hx2_eq]; ring
    have hd21 : c * (Real.sin x2 - x2 + b * (1 - Real.cos x2)) = c * h - Real.sin h := by
      rw [hsin_x2, hcos_x2, hx2_eq]
      have h0 : c * (b * c * Real.cos h - c * Real.sin h - (b - h) + b * (1 - (c * Real.cos h + b * c * Real.sin h))) =
          c * h - (1 + b ^ 2) * c ^ 2 * Real.sin h := by ring
      rw [h0, hbc2, one_mul]
    rw [hd22, mul_zero, zero_sub, hd12]
    have := congrArg (fun u => -(c * h - Real.sin h) * u) hd21
    nlinarith
  nlinarith [sq_nonneg (c * h - Real.sin h)]

private lemma D2xy_at_kappa0_add_two_pi_nonpos {x2 : ℝ}
    (hx_lo : kappa0 ≤ x2) (hx_hi : x2 ≤ kappa0 + Real.pi) :
    D2xy x2 (kappa0 + 2 * Real.pi) ≤ 0 := by
  set d : ℝ := x2 - 2 * Real.pi
  have hx2_eq : x2 = 2 * Real.pi + d := by dsimp [d]; ring
  let G : ℝ → ℝ := fun u =>
    Real.pi * (2 * kappa0 * Real.sin u ^ 2 + Real.sin (2 * u) - 2 * u) -
      (kappa0 * (1 - Real.cos u) - (u - Real.sin u)) ^ 2
  let Gp : ℝ → ℝ := fun u =>
    Real.pi * (2 * kappa0 * Real.sin (2 * u) + 2 * Real.cos (2 * u) - 2) -
      2 * ((kappa0 * (1 - Real.cos u) - (u - Real.sin u)) * (kappa0 * Real.sin u - (1 - Real.cos u)))
  let Gpp : ℝ → ℝ := fun u =>
    Real.pi * (4 * kappa0 * Real.cos (2 * u) - 4 * Real.sin (2 * u)) -
      2 * ((kappa0 * Real.sin u - (1 - Real.cos u)) ^ 2 +
        (kappa0 * (1 - Real.cos u) - (u - Real.sin u)) * (kappa0 * Real.cos u - Real.sin u))
  -- Exact algebraic identity: D2xy (2π + d) (κ₀ + 2π) = cos κ₀ * G d
  have hid : D2xy x2 (kappa0 + 2 * Real.pi) = Real.cos kappa0 * G d := by
    rw [hx2_eq]
    have hdet := det_deltaMat_two_eq_D2xy (2 * Real.pi + d) (kappa0 + 2 * Real.pi)
    rw [← hdet, Matrix.det_fin_two]
    unfold deltaMat
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      le_refl, ↓reduceIte, show (0 : Fin 2) ≤ 1 by decide, show ¬((1 : Fin 2) ≤ 0) by decide]
    have h2pi_s : ∀ u : ℝ, Real.sin (2 * Real.pi + u) = Real.sin u := fun u => by
      rw [add_comm]; exact Real.sin_add_two_pi u
    have h2pi_c : ∀ u : ℝ, Real.cos (2 * Real.pi + u) = Real.cos u := fun u => by
      rw [add_comm]; exact Real.cos_add_two_pi u
    have h2pi_s' : ∀ u : ℝ, Real.sin (u + 2 * Real.pi) = Real.sin u := Real.sin_add_two_pi
    have h2pi_c' : ∀ u : ℝ, Real.cos (u + 2 * Real.pi) = Real.cos u := Real.cos_add_two_pi
    have hsub1 : (2 * Real.pi + d) - (kappa0 + 2 * Real.pi) = d - kappa0 := by ring
    have hsin_k0 : Real.sin kappa0 = kappa0 * Real.cos kappa0 := sin_kappaRoot 0
    rw [hsub1, h2pi_s, h2pi_c, h2pi_s', h2pi_c', Real.sin_sub d kappa0, hsin_k0]
    have hsc_d := Real.sin_sq_add_cos_sq d
    dsimp only [G]
    rw [Real.sin_two_mul d]
    set sd := Real.sin d
    set cd := Real.cos d
    set ck := Real.cos kappa0
    have hstep :
        (sd - (2 * Real.pi + d) * cd + 0) * (kappa0 * ck - (kappa0 + 2 * Real.pi) * ck + 0) -
        (kappa0 * ck - (2 * Real.pi + d) * ck + (sd * ck - cd * (kappa0 * ck))) *
          (sd - (2 * Real.pi + d) + (kappa0 + 2 * Real.pi) * (1 - cd)) -
        ck * (Real.pi * (2 * kappa0 * sd ^ 2 + 2 * sd * cd - 2 * d) -
          (kappa0 * (1 - cd) - (d - sd)) ^ 2) =
        -(2 * Real.pi * kappa0 * ck * (sd ^ 2 + cd ^ 2 - 1)) := by ring
    simp only [sub_self, Real.sin_zero]
    linear_combination hstep - 2 * Real.pi * kappa0 * ck * hsc_d
  -- Now prove 0 ≤ G d on [κ₀ - 2π, κ₀ - π] using IntervalCert + FTC
  have hd_lo : kappa0 - 2 * Real.pi ≤ d := by dsimp [d]; linarith
  have hd_hi : d ≤ kappa0 - Real.pi := by dsimp [d]; linarith
  have hG_deriv : ∀ u : ℝ, HasDerivAt G (Gp u) u := fun u => by
    have h2u : HasDerivAt (fun s : ℝ => 2 * s) 2 u := by
      simpa using (hasDerivAt_id' u).const_mul 2
    have ht1 : HasDerivAt (fun s : ℝ => Real.pi * (2 * kappa0 * Real.sin s ^ 2 + Real.sin (2 * s) - 2 * s))
        (Real.pi * (2 * kappa0 * (2 * Real.sin u * Real.cos u) + Real.cos (2 * u) * 2 - 2)) u := by
      have hs2 : HasDerivAt (fun s : ℝ => 2 * kappa0 * Real.sin s ^ 2) (2 * kappa0 * (2 * Real.sin u * Real.cos u)) u := by
        have h := ((Real.hasDerivAt_sin u).fun_mul (Real.hasDerivAt_sin u)).const_mul (2 * kappa0)
        simpa only [← sq] using h.congr_deriv (by ring)
      have hsin2 : HasDerivAt (fun s : ℝ => Real.sin (2 * s)) (Real.cos (2 * u) * 2) u := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sin (2 * u)).comp u h2u
      exact (((hs2.fun_add hsin2).fun_sub h2u).const_mul Real.pi).congr_deriv (by ring)
    have hinner : HasDerivAt (fun s : ℝ => kappa0 * (1 - Real.cos s) - (s - Real.sin s))
        (kappa0 * Real.sin u - (1 - Real.cos u)) u := by
      have h1 := ((hasDerivAt_const u (1 : ℝ)).fun_sub (Real.hasDerivAt_cos u)).const_mul kappa0
      have h2 := (hasDerivAt_id' u).fun_sub (Real.hasDerivAt_sin u)
      exact (h1.fun_sub h2).congr_deriv (by ring)
    have ht2 : HasDerivAt (fun s : ℝ => (kappa0 * (1 - Real.cos s) - (s - Real.sin s)) ^ 2)
        (2 * ((kappa0 * (1 - Real.cos u) - (u - Real.sin u)) * (kappa0 * Real.sin u - (1 - Real.cos u)))) u := by
      simpa only [← sq] using (hinner.fun_mul hinner).congr_deriv (by ring)
    refine (ht1.fun_sub ht2).congr_deriv ?_
    dsimp [Gp]; rw [Real.sin_two_mul]; ring
  have hGp_deriv : ∀ u : ℝ, HasDerivAt Gp (Gpp u) u := fun u => by
    have h2u : HasDerivAt (fun s : ℝ => 2 * s) 2 u := by
      simpa using (hasDerivAt_id' u).const_mul 2
    have ht1 : HasDerivAt (fun s : ℝ => Real.pi * (2 * kappa0 * Real.sin (2 * s) + 2 * Real.cos (2 * s) - 2))
        (Real.pi * (4 * kappa0 * Real.cos (2 * u) - 4 * Real.sin (2 * u))) u := by
      have h1 : HasDerivAt (fun s : ℝ => 2 * kappa0 * Real.sin (2 * s)) (2 * kappa0 * (Real.cos (2 * u) * 2)) u := by
        simpa [Function.comp_def] using ((Real.hasDerivAt_sin (2 * u)).comp u h2u).const_mul (2 * kappa0)
      have h2 : HasDerivAt (fun s : ℝ => 2 * Real.cos (2 * s)) (2 * (-Real.sin (2 * u) * 2)) u := by
        simpa [Function.comp_def] using ((Real.hasDerivAt_cos (2 * u)).comp u h2u).const_mul 2
      exact (((h1.fun_add h2).sub_const 2).const_mul Real.pi).congr_deriv (by ring)
    have ha : HasDerivAt (fun s : ℝ => kappa0 * (1 - Real.cos s) - (s - Real.sin s))
        (kappa0 * Real.sin u - (1 - Real.cos u)) u := by
      have h1 := ((hasDerivAt_const u (1 : ℝ)).fun_sub (Real.hasDerivAt_cos u)).const_mul kappa0
      have h2 := (hasDerivAt_id' u).fun_sub (Real.hasDerivAt_sin u)
      exact (h1.fun_sub h2).congr_deriv (by ring)
    have hb : HasDerivAt (fun s : ℝ => kappa0 * Real.sin s - (1 - Real.cos s))
        (kappa0 * Real.cos u - Real.sin u) u := by
      have h1 := (Real.hasDerivAt_sin u).const_mul kappa0
      have h2 := (hasDerivAt_const u (1 : ℝ)).fun_sub (Real.hasDerivAt_cos u)
      exact (h1.fun_sub h2).congr_deriv (by ring)
    exact (ht1.fun_sub ((ha.fun_mul hb).const_mul 2)).congr_deriv (by dsimp [Gpp]; ring)
  have hGp_cont : Continuous Gp := continuous_iff_continuousAt.mpr fun u => (hGp_deriv u).continuousAt
  have hGpp_cont : Continuous Gpp := by
    dsimp only [Gpp]
    have hc2 : Continuous (fun u : ℝ => 2 * u) := continuous_const.mul continuous_id
    exact (continuous_const.mul ((continuous_const.mul (Real.continuous_cos.comp hc2)).sub
      (continuous_const.mul (Real.continuous_sin.comp hc2)))).sub
      (continuous_const.mul ((((continuous_const.mul Real.continuous_sin).sub
        (continuous_const.sub Real.continuous_cos)).pow 2).add
        (((continuous_const.mul (continuous_const.sub Real.continuous_cos)).sub
          (continuous_id.sub Real.continuous_sin)).mul
          ((continuous_const.mul Real.continuous_cos).sub Real.continuous_sin))))
  have hG_left0 : G (kappa0 - 2 * Real.pi) = 0 := by
    have hsin_k0 : Real.sin kappa0 = kappa0 * Real.cos kappa0 := sin_kappaRoot 0
    dsimp only [G]
    rw [Real.sin_sub_two_pi, Real.cos_sub_two_pi,
      show 2 * (kappa0 - 2 * Real.pi) = (2 * kappa0 - 2 * Real.pi) - 2 * Real.pi by ring,
      Real.sin_sub_two_pi, Real.sin_sub_two_pi, Real.sin_two_mul, hsin_k0]
    have hsc : (kappa0 * Real.cos kappa0) ^ 2 + Real.cos kappa0 ^ 2 = 1 := by
      rw [← hsin_k0]; exact Real.sin_sq_add_cos_sq kappa0
    linear_combination 2 * Real.pi * kappa0 * hsc
  have hG0 : G 0 = 0 := by dsimp [G]; simp
  have hGp0 : Gp 0 = 0 := by dsimp [Gp]; simp
  have hG_nn : 0 ≤ G d := by
    by_cases h1 : d ≤ -(3 / 2)
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := kappa0 - 2 * Real.pi) (b := d)
        (fun u _ => hG_deriv u) (hGp_cont.intervalIntegrable _ _)
      have hnn := intervalIntegral.integral_nonneg (μ := volume) hd_lo fun u hu =>
        le_of_lt (part5_G_deriv_pos hu.1 (le_trans hu.2 h1))
      linarith
    · push Not at h1
      by_cases h2 : d ≤ -(3 / 10)
      · exact le_of_lt (part5_G_pos_left (le_of_lt h1) h2)
      · push Not at h2
        by_cases h3 : d ≤ 3 / 10
        · rcases le_total 0 d with hd0 | hd0
          · have hGp_nn : ∀ u ∈ Set.Icc 0 d, 0 ≤ Gp u := fun u hu => by
              have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := u)
                (fun s _ => hGp_deriv s) (hGpp_cont.intervalIntegrable 0 u)
              have hnn := intervalIntegral.integral_nonneg (μ := volume) hu.1 fun s hs =>
                le_of_lt (part5_G_deriv2_pos (by linarith [hs.1]) (le_trans (le_trans hs.2 hu.2) h3))
              linarith
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := d)
              (fun u _ => hG_deriv u) (hGp_cont.intervalIntegrable 0 d)
            have hnn := intervalIntegral.integral_nonneg (μ := volume) hd0 fun u hu => hGp_nn u hu
            linarith
          · have hGp_np : ∀ u ∈ Set.Icc d 0, Gp u ≤ 0 := fun u hu => by
              have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := (0 : ℝ))
                (fun s _ => hGp_deriv s) (hGpp_cont.intervalIntegrable u 0)
              have hnn := intervalIntegral.integral_nonneg (μ := volume) hu.2 fun s hs =>
                le_of_lt (part5_G_deriv2_pos (le_trans (le_of_lt h2) (le_trans hu.1 hs.1)) (by linarith [hs.2]))
              linarith
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := d) (b := (0 : ℝ))
              (fun u _ => hG_deriv u) (hGp_cont.intervalIntegrable d 0)
            have hnp : ∫ u in d..(0 : ℝ), Gp u ≤ 0 := by
              have h := intervalIntegral.integral_nonneg (μ := volume) hd0 (f := fun u => -Gp u)
                fun u hu => by linarith [hGp_np u hu]
              rw [intervalIntegral.integral_neg] at h; linarith
            linarith
        · push Not at h3
          exact le_of_lt (part5_G_pos_right (le_of_lt h3) hd_hi)
  rw [hid]
  nlinarith [cos_kappa0_neg]

private lemma D2xy_neg_step331 {x2 ν₀ : ℝ}
    (hx_lo : kappa0 < x2) (hx_hi : x2 < kappa0 + Real.pi)
    (hν_lo : kappaRoot 1 < ν₀) (hν_hi : ν₀ < kappa0 + 2 * Real.pi) :
    D2xy x2 ν₀ < 0 := by
  have hpi := pi_bounds_cert; have hk0 := kappa0_bounds_cert; have hk1 := kappa1_bounds_cert
  have hx_lt_k1 : x2 < kappaRoot 1 := by linarith
  have hD1x2_neg : Delta1 x2 < 0 := Delta1_neg_of_Ioo_kappa0_kappa1 hx_lo hx_lt_k1
  set h : ℝ := ν₀ - x2
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have hh_lt_2pi : h < 2 * Real.pi := by dsimp [h]; linarith
  -- Rewrite D2xy x2 (x2 + t) = t * sin t * (auxB x2 + pFun t * Delta1 x2) when sin t ≠ 0
  have hpsi_eq : ∀ t : ℝ, t ≠ 0 → Real.sin t ≠ 0 →
      D2xy x2 (x2 + t) = (t * Real.sin t) * ((2 - 2 * Real.cos x2 - x2 * Real.sin x2) + pFun t * Delta1 x2) := by
    intro t ht hs
    unfold D2xy
    rw [show x2 + t - x2 = t by ring, ← h_mul_sin_mul_pFun ht hs]
    ring
  rcases lt_trichotomy h Real.pi with hlt | heq | hgt
  · -- Case h ∈ (0, π): 0 < κ₁ - x2 < h < π
    set h0 : ℝ := kappaRoot 1 - x2
    have hh0_pos : 0 < h0 := by dsimp [h0]; linarith
    have hh0_lt_h : h0 < h := by dsimp [h0, h]; linarith
    have hsin_ne : ∀ t ∈ Set.Icc h0 h, Real.sin t ≠ 0 := fun t ht =>
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hh0_pos ht.1) (lt_of_le_of_lt ht.2 hlt))
    have hp_lt : pFun h0 < pFun h := pFun_strictMonoOn_of_sin_ne_zero hh0_pos hh0_lt_h hsin_ne
    have hsin_h0 : 0 < Real.sin h0 := Real.sin_pos_of_pos_of_lt_pi hh0_pos (lt_trans hh0_lt_h hlt)
    have hsin_h : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hh_pos hlt
    have hψ0_le : (2 - 2 * Real.cos x2 - x2 * Real.sin x2) + pFun h0 * Delta1 x2 ≤ 0 := by
      have h1 := D2xy_at_kappa1_nonpos x2
      have h2 := hpsi_eq h0 (ne_of_gt hh0_pos) (ne_of_gt hsin_h0)
      rw [show x2 + h0 = kappaRoot 1 by dsimp [h0]; ring] at h2
      rw [h2] at h1
      have hts : 0 < h0 * Real.sin h0 := mul_pos hh0_pos hsin_h0
      nlinarith
    have hψh_neg : (2 - 2 * Real.cos x2 - x2 * Real.sin x2) + pFun h * Delta1 x2 < 0 := by nlinarith
    have h3 := hpsi_eq h (ne_of_gt hh_pos) (ne_of_gt hsin_h)
    rw [show x2 + h = ν₀ by dsimp [h]; ring] at h3
    rw [h3]
    exact mul_neg_of_pos_of_neg (mul_pos hh_pos hsin_h) hψh_neg
  · -- Case h = π: D2xy x2 (x2 + π) = π * Delta1 x2 < 0
    have hν_eq : ν₀ = x2 + Real.pi := by dsimp [h] at heq; linarith
    rw [hν_eq]; unfold D2xy Delta1
    rw [show x2 + Real.pi - x2 = Real.pi by ring, Real.sin_pi, Real.cos_pi]
    have : (Real.sin x2 - x2 * Real.cos x2) < 0 := hD1x2_neg
    nlinarith [Real.pi_pos]
  · -- Case h ∈ (π, κ₀ + 2π - x2) ⊂ (π, 2π)
    set h1 : ℝ := kappa0 + 2 * Real.pi - x2
    have hh_lt_h1 : h < h1 := by dsimp [h, h1]; linarith
    have hh1_lt_2pi : h1 < 2 * Real.pi := by dsimp [h1]; linarith
    have hsin_neg : ∀ t ∈ Set.Icc h h1, Real.sin t < 0 := fun t ht => by
      have hs := neg_one_pow_mul_sin_pos (k := 1) (x := t) (by push_cast; linarith [ht.1])
        (by push_cast; linarith [ht.2])
      simpa using hs
    have hp_lt : pFun h < pFun h1 :=
      pFun_strictMonoOn_of_sin_ne_zero hh_pos hh_lt_h1 (fun t ht => ne_of_lt (hsin_neg t ht))
    have hsin_h : Real.sin h < 0 := hsin_neg h ⟨le_rfl, le_of_lt hh_lt_h1⟩
    have hsin_h1 : Real.sin h1 < 0 := hsin_neg h1 ⟨le_of_lt hh_lt_h1, le_rfl⟩
    have hψ1_ge : 0 ≤ (2 - 2 * Real.cos x2 - x2 * Real.sin x2) + pFun h1 * Delta1 x2 := by
      have h1_le := D2xy_at_kappa0_add_two_pi_nonpos (le_of_lt hx_lo) (le_of_lt hx_hi)
      have h2 := hpsi_eq h1 (by linarith) (ne_of_lt hsin_h1)
      rw [show x2 + h1 = kappa0 + 2 * Real.pi by dsimp [h1]; ring] at h2
      rw [h2] at h1_le
      have hts_neg : h1 * Real.sin h1 < 0 := mul_neg_of_pos_of_neg (by linarith) hsin_h1
      nlinarith
    have hψh_pos : 0 < (2 - 2 * Real.cos x2 - x2 * Real.sin x2) + pFun h * Delta1 x2 := by nlinarith
    have h3 := hpsi_eq h (ne_of_gt hh_pos) (ne_of_lt hsin_h)
    rw [show x2 + h = ν₀ by dsimp [h]; ring] at h3
    rw [h3]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hh_pos hsin_h) hψh_pos

/-! ### Step 3.3.2: Derivative and monotonicity of `Φ(y)` on `(0, π)` and `(π, 2π)` -/

private lemma PhiFun_eq_cot {y : ℝ} (hy : y ≠ 0) (hs : Real.sin y ≠ 0) :
    PhiFun y = Real.cos kappa0 * (Real.cos y / Real.sin y) - Real.sin kappa0 -
      1 / (Real.cos kappa0 * y) := by
  unfold PhiFun Delta1
  have hck : Real.cos kappa0 ≠ 0 := cos_kappaRoot_ne_zero 0
  have hsk : Real.sin kappa0 = kappa0 * Real.cos kappa0 := sin_kappaRoot 0
  have hsc : (kappa0 * Real.cos kappa0) ^ 2 + Real.cos kappa0 ^ 2 = 1 := by
    rw [← hsk]; exact Real.sin_sq_add_cos_sq kappa0
  rw [Real.sin_add, Real.cos_add, hsk]
  field_simp [hy, hs, hck]
  linear_combination -Real.sin y * hsc

private lemma hasDerivAt_PhiFun {y : ℝ} (hy : y ≠ 0) (hs : Real.sin y ≠ 0) :
    HasDerivAt PhiFun ((y ^ 2 * Real.cos kappa0 ^ 2 - Real.sin y ^ 2) /
      ((-Real.cos kappa0) * y ^ 2 * Real.sin y ^ 2)) y := by
  have hck := cos_kappaRoot_ne_zero 0
  let f : ℝ → ℝ := fun s =>
    Real.cos kappa0 * (Real.cos s / Real.sin s) - Real.sin kappa0 - 1 / (Real.cos kappa0 * s)
  have hf_d : HasDerivAt f
      (Real.cos kappa0 * (-1 / Real.sin y ^ 2) - (-(1 / (Real.cos kappa0 * y ^ 2)))) y := by
    have hcot : HasDerivAt (fun s => Real.cos s / Real.sin s) (-1 / Real.sin y ^ 2) y := by
      have := (Real.hasDerivAt_cos y).div (Real.hasDerivAt_sin y) hs
      refine this.congr_deriv ?_
      have hsc := Real.sin_sq_add_cos_sq y
      field_simp [hs]; nlinarith
    have hinv : HasDerivAt (fun s => 1 / (Real.cos kappa0 * s)) (-(1 / (Real.cos kappa0 * y ^ 2))) y := by
      have := (hasDerivAt_const y (1 : ℝ)).div ((hasDerivAt_id' y).const_mul (Real.cos kappa0))
        (mul_ne_zero hck hy)
      refine this.congr_deriv ?_
      field_simp [hck, hy]; ring
    exact (((hcot.const_mul (Real.cos kappa0)).sub_const (Real.sin kappa0)).fun_sub hinv)
  have hcongr : PhiFun =ᶠ[nhds y] f := by
    have hne0 : ∀ᶠ s in nhds y, s ≠ 0 := continuous_id.continuousAt.eventually_ne hy
    have hnes : ∀ᶠ s in nhds y, Real.sin s ≠ 0 := Real.continuous_sin.continuousAt.eventually_ne hs
    filter_upwards [hne0, hnes] with s hs0 hss
    exact PhiFun_eq_cot hs0 hss
  refine (hf_d.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have hneg : -Real.cos kappa0 ≠ 0 := neg_ne_zero.mpr hck
  field_simp [hy, hs, hck, hneg]
  ring

private lemma PhiFun_monotoneOn_pi_two_pi :
    MonotoneOn PhiFun (Set.Ioo Real.pi (2 * Real.pi)) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  -- On (π, 2π), -sin y / y attains its maximum -cos κ₀ at y = κ₀
  have hbound : ∀ y ∈ Set.Icc a b, Real.sin y ^ 2 ≤ y ^ 2 * Real.cos kappa0 ^ 2 := by
    intro y hy
    have hy_pi : Real.pi < y := lt_of_lt_of_le ha.1 hy.1
    have hy_2pi : y < 2 * Real.pi := lt_of_le_of_lt hy.2 hb.2
    have hy_pos : 0 < y := lt_trans Real.pi_pos hy_pi
    have hsin_neg : Real.sin y < 0 := by
      have h := neg_one_pow_mul_sin_pos (k := 1) (x := y) (by push_cast; linarith) (by push_cast; linarith)
      simpa using h
    have hratio : -Real.sin y / y ≤ -Real.cos kappa0 := by
      have hderiv_r : ∀ t : ℝ, 0 < t → HasDerivAt (fun s => -Real.sin s / s) (Delta1 t / t ^ 2) t := fun t ht => by
        have hneg : HasDerivAt (fun s => -Real.sin s) (-Real.cos t) t := (Real.hasDerivAt_sin t).neg
        have h := hneg.fun_div (hasDerivAt_id' t) (ne_of_gt ht)
        refine h.congr_deriv ?_; unfold Delta1; field_simp [ne_of_gt ht]; ring
      have hat_k0 : -Real.sin kappa0 / kappa0 = -Real.cos kappa0 := by
        rw [sin_kappaRoot 0]; field_simp [ne_of_gt kappa0_pos]
      rw [← hat_k0]
      rcases le_total y kappa0 with hyk | hyk
      · rcases eq_or_lt_of_le hyk with rfl | hylt
        · exact le_rfl
        · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := kappa0)
            (f := fun s => -Real.sin s / s)
            (fun t ht => hderiv_r t (by rw [Set.uIcc_of_le (le_of_lt hylt)] at ht; linarith [ht.1]))
            (((continuous_Delta1.continuousOn).div (continuous_pow 2).continuousOn fun t ht =>
              pow_ne_zero 2 (ne_of_gt (by linarith [ht.1]))).intervalIntegrable_of_Icc (μ := volume) (le_of_lt hylt))
          have hnn : 0 ≤ ∫ t in y..kappa0, Delta1 t / t ^ 2 :=
            intervalIntegral.integral_nonneg (μ := volume) (le_of_lt hylt) fun t ht => by
              by_cases hte : t = kappa0
              · rw [hte, Delta1_kappa0, zero_div]
              · exact le_of_lt (div_pos (Delta1_pos_of_Ioo_zero_kappa0 (by linarith [ht.1])
                  (lt_of_le_of_ne ht.2 hte)) (sq_pos_of_pos (by linarith [ht.1])))
          linarith
      · rcases eq_or_lt_of_le hyk with rfl | hygt
        · exact le_rfl
        · have hpi_b := pi_bounds_cert; have hk1_b := kappa1_bounds_cert
          have hy_lt_k1 : y < kappaRoot 1 := by linarith
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := kappa0) (b := y)
            (f := fun s => -Real.sin s / s)
            (fun t ht => hderiv_r t (by rw [Set.uIcc_of_le (le_of_lt hygt)] at ht; linarith [ht.1, kappa0_pos]))
            (((continuous_Delta1.continuousOn).div (continuous_pow 2).continuousOn fun t ht =>
              pow_ne_zero 2 (ne_of_gt (by linarith [ht.1, kappa0_pos]))).intervalIntegrable_of_Icc (μ := volume) (le_of_lt hygt))
          have hnp : ∫ t in kappa0..y, Delta1 t / t ^ 2 ≤ 0 := by
            have h : 0 ≤ ∫ t in kappa0..y, -(Delta1 t / t ^ 2) :=
              intervalIntegral.integral_nonneg (μ := volume) (le_of_lt hygt) fun t ht => by
                by_cases hte : t = kappa0
                · rw [hte, Delta1_kappa0, zero_div, neg_zero]
                · have hneg := Delta1_neg_of_Ioo_kappa0_kappa1 (lt_of_le_of_ne ht.1 (Ne.symm hte))
                    (lt_of_le_of_lt ht.2 hy_lt_k1)
                  have hpos := div_neg_of_neg_of_pos hneg (sq_pos_of_pos (a := t) (by linarith [ht.1, kappa0_pos]))
                  linarith
            rw [intervalIntegral.integral_neg] at h; linarith
          linarith
    have hmul : -Real.sin y ≤ y * (-Real.cos kappa0) := by
      have := (div_le_iff₀ hy_pos).mp hratio; linarith
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ -Real.sin y) hmul 2
    nlinarith
  have hsin_ne : ∀ y ∈ Set.Icc a b, Real.sin y ≠ 0 := fun y hy => by
    have h := neg_one_pow_mul_sin_pos (k := 1) (x := y) (by push_cast; linarith [ha.1, hy.1])
      (by push_cast; linarith [hb.2, hy.2])
    exact ne_of_lt (by simpa using h)
  have hcont : ContinuousOn (fun y => (y ^ 2 * Real.cos kappa0 ^ 2 - Real.sin y ^ 2) /
      ((-Real.cos kappa0) * y ^ 2 * Real.sin y ^ 2)) (Set.Icc a b) := by
    refine (((continuous_pow 2).mul continuous_const).sub (Real.continuous_sin.pow 2)).continuousOn.div
      ((continuous_const.mul (continuous_pow 2)).mul (Real.continuous_sin.pow 2)).continuousOn ?_
    intro y hy
    have hy0 : y ≠ 0 := ne_of_gt (lt_trans Real.pi_pos (lt_of_lt_of_le ha.1 hy.1))
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (cos_kappaRoot_ne_zero 0)) (pow_ne_zero 2 hy0))
      (pow_ne_zero 2 (hsin_ne y hy))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun y hy => by
      rw [Set.uIcc_of_le (le_of_lt hlt)] at hy
      exact hasDerivAt_PhiFun (ne_of_gt (lt_trans Real.pi_pos (lt_of_lt_of_le ha.1 hy.1))) (hsin_ne y hy))
    (hcont.intervalIntegrable_of_Icc (μ := volume) (le_of_lt hlt))
  have hnn : 0 ≤ ∫ y in a..b, (y ^ 2 * Real.cos kappa0 ^ 2 - Real.sin y ^ 2) /
      ((-Real.cos kappa0) * y ^ 2 * Real.sin y ^ 2) := by
    refine intervalIntegral.integral_nonneg (le_of_lt hlt) fun y hy => ?_
    have hnum : 0 ≤ y ^ 2 * Real.cos kappa0 ^ 2 - Real.sin y ^ 2 := by linarith [hbound y hy]
    have hden : 0 < (-Real.cos kappa0) * y ^ 2 * Real.sin y ^ 2 :=
      mul_pos (mul_pos (by linarith [cos_kappa0_neg]) (sq_pos_of_pos (lt_trans Real.pi_pos (lt_of_lt_of_le ha.1 hy.1))))
        (sq_pos_of_ne_zero (hsin_ne y hy))
    exact div_nonneg hnum (le_of_lt hden)
  linarith

private lemma PhiFun_ge_at_ystar_and_mono :
    (∀ y : ℝ, 0 < y → y < Real.pi →
      PhiFun (1061 / 100 - kappa0) < PhiFun y) ∧
    MonotoneOn PhiFun (Set.Ico ((255357 : ℝ) / 100000) Real.pi) := by
  obtain ⟨hlo_cert, hhi_cert, hPhi_cert⟩ := part5_ystar_and_Phi_cert
  -- Find y* ∈ (2.55356, 2.55357) with sin y* / y* = -cos κ₀
  have hcont_r : ContinuousOn (fun y : ℝ => Real.sin y / y) (Set.Icc ((255356 : ℝ) / 100000) (255357 / 100000)) :=
    Real.continuous_sin.continuousOn.div continuousOn_id fun y hy => by linarith [hy.1]
  obtain ⟨ystar, hystar_mem, hystar_eq⟩ := intermediate_value_Icc' (by norm_num) hcont_r
    ⟨le_of_lt hhi_cert, le_of_lt hlo_cert⟩
  have hystar_pos : 0 < ystar := by linarith [hystar_mem.1]
  have hystar_lt_pi : ystar < Real.pi := by linarith [hystar_mem.2, pi_bounds_cert.1]
  have hPhi_deriv_sign : ∀ {a b : ℝ}, 0 < a → a < b → b < Real.pi →
      ((∀ y ∈ Set.Icc a b, y ≤ ystar) → PhiFun b ≤ PhiFun a) ∧
      ((∀ y ∈ Set.Icc a b, ystar ≤ y) → PhiFun a ≤ PhiFun b) := by
    intro a b ha hab hb
    have hsin_pos : ∀ y ∈ Set.Icc a b, 0 < Real.sin y := fun y hy =>
      Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le ha hy.1) (lt_of_le_of_lt hy.2 hb)
    have hcont : ContinuousOn (fun y => (y ^ 2 * Real.cos kappa0 ^ 2 - Real.sin y ^ 2) /
        ((-Real.cos kappa0) * y ^ 2 * Real.sin y ^ 2)) (Set.Icc a b) := by
      refine (((continuous_pow 2).mul continuous_const).sub (Real.continuous_sin.pow 2)).continuousOn.div
        ((continuous_const.mul (continuous_pow 2)).mul (Real.continuous_sin.pow 2)).continuousOn ?_
      intro y hy
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (cos_kappaRoot_ne_zero 0))
        (pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha hy.1)))) (pow_ne_zero 2 (ne_of_gt (hsin_pos y hy)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (fun y hy => by
        rw [Set.uIcc_of_le (le_of_lt hab)] at hy
        exact hasDerivAt_PhiFun (ne_of_gt (lt_of_lt_of_le ha hy.1)) (ne_of_gt (hsin_pos y hy)))
      (hcont.intervalIntegrable_of_Icc (μ := volume) (le_of_lt hab))
    constructor
    · intro hle_ys
      have hnp : ∫ y in a..b, (y ^ 2 * Real.cos kappa0 ^ 2 - Real.sin y ^ 2) /
          ((-Real.cos kappa0) * y ^ 2 * Real.sin y ^ 2) ≤ 0 := by
        have h := intervalIntegral.integral_nonneg (μ := volume) (le_of_lt hab)
          (f := fun y => -((y ^ 2 * Real.cos kappa0 ^ 2 - Real.sin y ^ 2) /
            ((-Real.cos kappa0) * y ^ 2 * Real.sin y ^ 2))) fun y hy => by
          have hy_pos : 0 < y := lt_of_lt_of_le ha hy.1
          have hrat : -Real.cos kappa0 ≤ Real.sin y / y := by
            rw [← hystar_eq]
            rcases eq_or_lt_of_le (hle_ys y hy) with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (sin_div_strictAntiOn_Ioc_zero_kappa0
                ⟨hy_pos, le_of_lt (lt_trans (lt_of_le_of_lt hy.2 hb) kappa0_gt_pi)⟩
                ⟨hystar_pos, le_of_lt (lt_trans hystar_lt_pi kappa0_gt_pi)⟩ hlt)
          have hmul : y * (-Real.cos kappa0) ≤ Real.sin y := by
            have := (le_div_iff₀ hy_pos).mp hrat; linarith
          have hsq := pow_le_pow_left₀ (by nlinarith [cos_kappa0_neg]) hmul 2
          have hden : 0 < (-Real.cos kappa0) * y ^ 2 * Real.sin y ^ 2 :=
            mul_pos (mul_pos (by linarith [cos_kappa0_neg]) (sq_pos_of_pos hy_pos))
              (sq_pos_of_pos (hsin_pos y hy))
          have hnum : y ^ 2 * Real.cos kappa0 ^ 2 - Real.sin y ^ 2 ≤ 0 := by nlinarith
          have hd := div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hden)
          linarith
        rw [intervalIntegral.integral_neg] at h; linarith
      linarith
    · intro hge_ys
      have hnn : 0 ≤ ∫ y in a..b, (y ^ 2 * Real.cos kappa0 ^ 2 - Real.sin y ^ 2) /
          ((-Real.cos kappa0) * y ^ 2 * Real.sin y ^ 2) := by
        refine intervalIntegral.integral_nonneg (le_of_lt hab) fun y hy => ?_
        have hy_pos : 0 < y := lt_of_lt_of_le ha hy.1
        have hrat : Real.sin y / y ≤ -Real.cos kappa0 := by
          rw [← hystar_eq]
          rcases eq_or_lt_of_le (hge_ys y hy) with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (sin_div_strictAntiOn_Ioc_zero_kappa0
              ⟨hystar_pos, le_of_lt (lt_trans hystar_lt_pi kappa0_gt_pi)⟩
              ⟨hy_pos, le_of_lt (lt_trans (lt_of_le_of_lt hy.2 hb) kappa0_gt_pi)⟩ hlt)
        have hmul : Real.sin y ≤ y * (-Real.cos kappa0) := by
          have := (div_le_iff₀ hy_pos).mp hrat; linarith
        have hsq := pow_le_pow_left₀ (le_of_lt (hsin_pos y hy)) hmul 2
        have hden : 0 < (-Real.cos kappa0) * y ^ 2 * Real.sin y ^ 2 :=
          mul_pos (mul_pos (by linarith [cos_kappa0_neg]) (sq_pos_of_pos hy_pos))
            (sq_pos_of_pos (hsin_pos y hy))
        have hnum : 0 ≤ y ^ 2 * Real.cos kappa0 ^ 2 - Real.sin y ^ 2 := by nlinarith
        exact div_nonneg hnum (le_of_lt hden)
      linarith
  constructor
  · intro y hy0 hy_pi
    have hcert := hPhi_cert ystar hystar_mem.1 hystar_mem.2
    have hphi_eq : PhiFun (1061 / 100 - kappa0) < PhiFun ystar := by
      unfold PhiFun
      rwa [show kappa0 + (1061 / 100 - kappa0) = 1061 / 100 by ring]
    rcases lt_trichotomy y ystar with hlt | rfl | hgt
    · have hle := (hPhi_deriv_sign hy0 hlt hystar_lt_pi).1 (fun _ ht => ht.2)
      linarith
    · exact hphi_eq
    · have hle := (hPhi_deriv_sign hystar_pos hgt hy_pi).2 (fun _ ht => ht.1)
      linarith
  · intro a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (hPhi_deriv_sign (by linarith [ha.1]) hlt hb.2).2 (fun _ ht => le_trans hystar_mem.2 (le_trans ha.1 ht.1))

/-- Algebraic identity for Subcase 3.2: `-cos κ₀ * (h₂ sin h₂ * (B(κ₀+h₂) - p(h₂) Δ₁(κ₀+h₂))) = (sin h₂ - h₂ cos κ₀)²`. -/
private lemma subcase32_F_identity {h2 : ℝ} (hh2_pos : 0 < h2) (hsin_h2 : Real.sin h2 < 0) :
    (-Real.cos kappa0) * ((h2 * Real.sin h2) *
      ((2 - 2 * Real.cos (kappa0 + h2) - (kappa0 + h2) * Real.sin (kappa0 + h2)) -
        pFun h2 * Delta1 (kappa0 + h2))) =
    (Real.sin h2 - h2 * Real.cos kappa0) ^ 2 := by
  have hmul_p : (h2 * Real.sin h2) *
      ((2 - 2 * Real.cos (kappa0 + h2) - (kappa0 + h2) * Real.sin (kappa0 + h2)) -
        pFun h2 * Delta1 (kappa0 + h2)) =
      (h2 * Real.sin h2) * (2 - 2 * Real.cos (kappa0 + h2) - (kappa0 + h2) * Real.sin (kappa0 + h2)) -
        Delta1 h2 * Delta1 (kappa0 + h2) := by
    rw [mul_sub, ← mul_assoc, h_mul_sin_mul_pFun (ne_of_gt hh2_pos) (ne_of_lt hsin_h2)]
  rw [hmul_p]
  unfold Delta1
  have hsin_k0 : Real.sin kappa0 = kappa0 * Real.cos kappa0 := sin_kappaRoot 0
  rw [Real.sin_add, Real.cos_add, hsin_k0]
  have hsc_k : (kappa0 * Real.cos kappa0) ^ 2 + Real.cos kappa0 ^ 2 = 1 := by
    rw [← hsin_k0]; exact Real.sin_sq_add_cos_sq kappa0
  have hsc_h2 := Real.sin_sq_add_cos_sq h2
  set ck := Real.cos kappa0
  set sh := Real.sin h2
  set ch := Real.cos h2
  have hA : (sh - h2 * ch) * (kappa0 * ck * ch + ck * sh - (kappa0 + h2) * (ck * ch - kappa0 * ck * sh)) =
      (sh - h2 * ch) * (ck * (1 + kappa0 ^ 2) * sh - h2 * ck * ch + h2 * kappa0 * ck * sh) := by ring
  have hB : 2 - 2 * (ck * ch - kappa0 * ck * sh) - (kappa0 + h2) * (kappa0 * ck * ch + ck * sh) =
      2 - ck * (2 + kappa0 ^ 2) * ch + kappa0 * ck * sh - h2 * kappa0 * ck * ch - h2 * ck * sh := by ring
  rw [hA, hB]
  have hD : (-ck) * (h2 * sh * (2 - ck * (2 + kappa0 ^ 2) * ch + kappa0 * ck * sh - h2 * kappa0 * ck * ch - h2 * ck * sh) -
      (sh - h2 * ch) * (ck * (1 + kappa0 ^ 2) * sh - h2 * ck * ch + h2 * kappa0 * ck * sh)) -
      (sh - h2 * ck) ^ 2 =
      sh ^ 2 * ((kappa0 * ck) ^ 2 + ck ^ 2 - 1) +
      h2 ^ 2 * ck ^ 2 * (sh ^ 2 + ch ^ 2 - 1) := by ring
  linear_combination hD + sh ^ 2 * hsc_k + h2 ^ 2 * ck ^ 2 * hsc_h2

/-- Subcase 3.2: `ν₀ ∈ (κ₁, κ₀ + 2π)` and `x2 ≥ κ₀ + π` contradicts `e₂(ν₀) > 0` and `Δ₃ > 0`. -/
private lemma subcase32_impossible {x2 ν₀ μ1 μ2 : ℝ}
    (hμ1_pos : 0 < μ1) (hμ2_pos : 0 < μ2)
    (hx2_gt_k0 : kappa0 < x2) (hx2_lt_ν₀ : x2 < ν₀)
    (hν₀_lt_kbar : ν₀ < kappa0 + 2 * Real.pi)
    (hsub2 : kappa0 + Real.pi ≤ x2)
    (he2_ν₀ : 0 < μ1 * μ2 * D2xy kappa0 x2 + μ1 * D2xy kappa0 ν₀ + μ2 * D2xy x2 ν₀)
    (hbrack_pos : 0 < Delta1 (x2 - kappa0) * ((ν₀ - x2) * Real.sin (ν₀ - x2)) +
      ((x2 - kappa0) * Real.sin (x2 - kappa0)) * Delta1 (ν₀ - x2)) : False := by
  have hpi_b := pi_bounds_cert; have hk0_b := kappa0_bounds_cert
  have hk1_b := kappa1_bounds_cert; have hk2_b := kappa2_bounds_cert
  set h2 : ℝ := x2 - kappa0
  set h3 : ℝ := ν₀ - x2
  set y3 : ℝ := ν₀ - kappa0
  have hh2_pos : 0 < h2 := by dsimp [h2]; linarith
  have hh3_pos : 0 < h3 := by dsimp [h3]; linarith
  have hy3_eq : y3 = h2 + h3 := by dsimp [y3, h2, h3]; ring
  have hy3_lt_2pi : y3 < 2 * Real.pi := by dsimp [y3]; linarith
  have hh2_ge_pi : Real.pi ≤ h2 := by dsimp [h2]; linarith
  have hh3_lt_pi : h3 < Real.pi := by linarith
  have hsin_h3 : 0 < Real.sin h3 := Real.sin_pos_of_pos_of_lt_pi hh3_pos hh3_lt_pi
  have hD1_h3 : 0 < Delta1 h3 := Delta1_pos_of_Ioo_zero_kappa0 hh3_pos (lt_trans hh3_lt_pi kappa0_gt_pi)
  have hh2_lt_k0 : h2 < kappa0 := by
    by_contra hbig
    push Not at hbig
    have hh2_lt_2pi : h2 < 2 * Real.pi := by linarith
    have hsin_h2 : Real.sin h2 < 0 := by
      have h := neg_one_pow_mul_sin_pos (k := 1) (x := h2) (by push_cast; linarith [kappa0_gt_pi])
        (by push_cast; linarith)
      simpa using h
    have hD1_h2 : Delta1 h2 ≤ 0 := by
      rcases eq_or_lt_of_le hbig with heq | hlt
      · rw [← heq]; exact le_of_eq Delta1_kappa0
      · exact le_of_lt (Delta1_neg_of_Ioo_kappa0_kappa1 hlt (by linarith))
    have ht1 : Delta1 h2 * (h3 * Real.sin h3) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hD1_h2 (le_of_lt (mul_pos hh3_pos hsin_h3))
    have ht2 : (h2 * Real.sin h2) * Delta1 h3 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hh2_pos hsin_h2) hD1_h3
    linarith
  have hx2_lt_2k0 : x2 < 2 * kappa0 := by dsimp [h2] at hh2_lt_k0; linarith
  have hx2_gt_2pi : 2 * Real.pi < x2 := by linarith [kappa0_gt_pi]
  have hD2_12 : D2xy kappa0 x2 ≤ 0 := by
    rw [D2xy_kappa0]
    have hsin_h2_np : Real.sin h2 ≤ 0 := by
      rcases eq_or_lt_of_le hh2_ge_pi with heq | hlt
      · rw [← heq, Real.sin_pi]
      · have h := neg_one_pow_mul_sin_pos (k := 1) (x := h2) (by push_cast; linarith)
          (by push_cast; linarith [kappa0_lt_three_halves_pi, Real.pi_pos])
        exact le_of_lt (by simpa using h)
    have h2_np : h2 * Real.sin h2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hh2_pos) hsin_h2_np
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt c0_pos) h2_np
  have hD2_13 : D2xy kappa0 ν₀ < 0 := by
    rw [D2xy_kappa0]
    have hy3_gt_pi : Real.pi < y3 := by linarith
    have hsin_y3 : Real.sin y3 < 0 := by
      have h := neg_one_pow_mul_sin_pos (k := 1) (x := y3) (by push_cast; linarith) (by push_cast; linarith)
      simpa using h
    have hy_neg : y3 * Real.sin y3 < 0 := mul_neg_of_pos_of_neg (by linarith) hsin_y3
    exact mul_neg_of_pos_of_neg c0_pos hy_neg
  have hD2_23 : D2xy x2 ν₀ < 0 := by
    have hB_neg : 2 - 2 * Real.cos x2 - x2 * Real.sin x2 < 0 :=
      auxB_neg_of_Ioo_two_pi_two_kappa0 hx2_gt_2pi hx2_lt_2k0
    have hD2_eq : D2xy x2 ν₀ =
        (h3 * Real.sin h3) * ((2 - 2 * Real.cos x2 - x2 * Real.sin x2) + pFun h3 * Delta1 x2) := by
      unfold D2xy; rw [show ν₀ - x2 = h3 from rfl, ← h_mul_sin_mul_pFun (ne_of_gt hh3_pos) (ne_of_gt hsin_h3)]; ring
    rw [hD2_eq]
    apply mul_neg_of_pos_of_neg (mul_pos hh3_pos hsin_h3)
    by_cases hx2_k1 : x2 ≤ kappaRoot 1
    · have hD1_np : Delta1 x2 ≤ 0 := by
        rcases eq_or_lt_of_le hx2_k1 with heq | hlt
        · rw [heq]; exact le_of_eq (Delta1_kappaRoot 1)
        · exact le_of_lt (Delta1_neg_of_Ioo_kappa0_kappa1 hx2_gt_k0 hlt)
      have hp3_pos : 0 < pFun h3 := pFun_pos_of_Ioo_zero_pi hh3_pos hh3_lt_pi
      have : pFun h3 * Delta1 x2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp3_pos) hD1_np
      linarith
    · push Not at hx2_k1
      have hD1_pos : 0 < Delta1 x2 := Delta1_pos_of_Ioo_kappa1_kappa2 hx2_k1 (by linarith)
      have hh2_gt_pi : Real.pi < h2 := by dsimp [h2]; linarith
      have hsin_h2 : Real.sin h2 < 0 := by
        have h := neg_one_pow_mul_sin_pos (k := 1) (x := h2) (by push_cast; linarith)
          (by push_cast; linarith [kappa0_lt_three_halves_pi, Real.pi_pos])
        simpa using h
      have hh2s_neg : h2 * Real.sin h2 < 0 := mul_neg_of_pos_of_neg hh2_pos hsin_h2
      have hp_sum_neg : pFun h2 + pFun h3 < 0 := by
        have h1 : (h2 * Real.sin h2) * (h3 * Real.sin h3) * (pFun h2 + pFun h3) =
            Delta1 h2 * (h3 * Real.sin h3) + (h2 * Real.sin h2) * Delta1 h3 := by
          have ha := h_mul_sin_mul_pFun (ne_of_gt hh2_pos) (ne_of_lt hsin_h2)
          have hb := h_mul_sin_mul_pFun (ne_of_gt hh3_pos) (ne_of_gt hsin_h3)
          calc (h2 * Real.sin h2) * (h3 * Real.sin h3) * (pFun h2 + pFun h3)
              = (h2 * Real.sin h2 * pFun h2) * (h3 * Real.sin h3) +
                (h2 * Real.sin h2) * (h3 * Real.sin h3 * pFun h3) := by ring
            _ = Delta1 h2 * (h3 * Real.sin h3) + (h2 * Real.sin h2) * Delta1 h3 := by rw [ha, hb]
        have hprod_neg : (h2 * Real.sin h2) * (h3 * Real.sin h3) < 0 :=
          mul_neg_of_neg_of_pos hh2s_neg (mul_pos hh3_pos hsin_h3)
        by_contra hnn
        push Not at hnn
        have hle : (h2 * Real.sin h2) * (h3 * Real.sin h3) * (pFun h2 + pFun h3) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_lt hprod_neg) hnn
        linarith
      have hF_neg : (2 - 2 * Real.cos x2 - x2 * Real.sin x2) - pFun h2 * Delta1 x2 < 0 := by
        have hx2_sum : x2 = kappa0 + h2 := by dsimp [h2]; ring
        have hF_id : (-Real.cos kappa0) * ((h2 * Real.sin h2) *
            ((2 - 2 * Real.cos x2 - x2 * Real.sin x2) - pFun h2 * Delta1 x2)) =
            (Real.sin h2 - h2 * Real.cos kappa0) ^ 2 := by
          rw [hx2_sum]; exact subcase32_F_identity hh2_pos hsin_h2
        have hrat : Real.cos kappa0 < Real.sin h2 / h2 := by
          have h1 := sin_div_strictAntiOn_Ioc_zero_kappa0 ⟨hh2_pos, le_of_lt hh2_lt_k0⟩
            ⟨kappa0_pos, le_rfl⟩ hh2_lt_k0
          dsimp only at h1
          rwa [sin_kappaRoot 0, mul_div_cancel_left₀ _ (ne_of_gt kappa0_pos)] at h1
        have hne_sq : Real.sin h2 - h2 * Real.cos kappa0 ≠ 0 := by
          have := (lt_div_iff₀ hh2_pos).mp hrat; linarith
        have hsq_pos : 0 < (Real.sin h2 - h2 * Real.cos kappa0) ^ 2 := sq_pos_of_ne_zero hne_sq
        have hneg_ck : 0 < -Real.cos kappa0 := by linarith [cos_kappa0_neg]
        have hprod_pos : 0 < (h2 * Real.sin h2) *
            ((2 - 2 * Real.cos x2 - x2 * Real.sin x2) - pFun h2 * Delta1 x2) := by
          rw [← hF_id] at hsq_pos
          exact (mul_pos_iff_of_pos_left hneg_ck).mp hsq_pos
        by_contra hnn
        push Not at hnn
        have hle : (h2 * Real.sin h2) *
            ((2 - 2 * Real.cos x2 - x2 * Real.sin x2) - pFun h2 * Delta1 x2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_lt hh2s_neg) hnn
        linarith
      have hp_lt : pFun h3 * Delta1 x2 < (-pFun h2) * Delta1 x2 :=
        mul_lt_mul_of_pos_right (by linarith) hD1_pos
      linarith
  have ht1 : μ1 * μ2 * D2xy kappa0 x2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (mul_pos hμ1_pos hμ2_pos)) hD2_12
  have ht2 : μ1 * D2xy kappa0 ν₀ < 0 := mul_neg_of_pos_of_neg hμ1_pos hD2_13
  have ht3 : μ2 * D2xy x2 ν₀ < 0 := mul_neg_of_pos_of_neg hμ2_pos hD2_23
  linarith

/-- Step 3.3.3(3): Five-step monotone staircase eliminating `ν₀ ∈ (10.61, κ₀ + 2π)`. -/
private lemma subcase33_staircase {x2 ν₀ μ2 : ℝ}
    (_hx2_gt_k0 : kappa0 < x2) (hsub2 : x2 < kappa0 + Real.pi)
    (hle_1061 : 1061 / 100 < ν₀) (hν₀_lt_kbar : ν₀ < kappa0 + 2 * Real.pi)
    (hh2_gt_245 : (245 : ℝ) / 100 < x2 - kappa0)
    (hD1_x2_neg : Delta1 x2 < 0) (hD1_ν₀_pos : 0 < Delta1 ν₀)
    (hμ2_ub : μ2 < Delta1 ν₀ / (-Delta1 x2)) (hμ2_gt_22 : (22 : ℝ) / 10 < μ2)
    (hPhi_sep : PhiFun (x2 - kappa0) < PhiFun (ν₀ - kappa0))
    (hPhi_mono_left : MonotoneOn PhiFun (Set.Ico (255357 / 100000) Real.pi)) : False := by
  have hpi_b := pi_bounds_cert; have hk0_b := kappa0_bounds_cert
  have hk1_b := kappa1_bounds_cert; have hk2_b := kappa2_bounds_cert
  have hh2_lt_pi : x2 - kappa0 < Real.pi := by linarith
  have hy3_gt_pi : Real.pi < ν₀ - kappa0 := by linarith
  have hy3_lt_2pi : ν₀ - kappa0 < 2 * Real.pi := by linarith
  have hD1_inc_x2 : ∀ a b : ℝ, 2 * Real.pi ≤ a → a ≤ b → b ≤ 3 * Real.pi → Delta1 a ≤ Delta1 b := by
    intro a b ha hab hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hm := signed_Delta1_strictMonoOn 2
      have h := hm (by push_cast; exact ⟨ha, le_trans (le_of_lt hlt) hb⟩)
        (by push_cast; exact ⟨le_trans ha (le_of_lt hlt), hb⟩) hlt
      norm_num at h; linarith
  have hD1_dec_ν : ∀ a b : ℝ, 3 * Real.pi ≤ a → a ≤ b → b ≤ 4 * Real.pi → Delta1 b ≤ Delta1 a := by
    intro a b ha hab hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hm := signed_Delta1_strictMonoOn 3
      have h := hm (by push_cast; exact ⟨ha, le_trans (le_of_lt hlt) hb⟩)
        (by push_cast; exact ⟨le_trans ha (le_of_lt hlt), hb⟩) hlt
      norm_num at h; linarith
  have hx2_in_2pi_3pi : 2 * Real.pi ≤ x2 ∧ x2 ≤ 3 * Real.pi := ⟨by linarith, by linarith⟩
  have hν₀_in_3pi_4pi : 3 * Real.pi ≤ ν₀ ∧ ν₀ ≤ 4 * Real.pi := ⟨by linarith, by linarith⟩
  have hstair : ∀ (va vb xc : ℝ),
      va ≤ ν₀ → ν₀ ≤ vb →
      3 * Real.pi ≤ va → vb < kappa0 + 2 * Real.pi →
      kappa0 + 255357 / 100000 ≤ xc → xc < kappa0 + Real.pi →
      Delta1 va / (-Delta1 xc) < 22 / 10 →
      (-Delta1 vb) / ((vb - kappa0) * Real.sin (vb - kappa0)) <
        (-Delta1 xc) / ((xc - kappa0) * Real.sin (xc - kappa0)) → False := by
    intro va vb xc hva hvb hva3pi hvb_hi hxc_lo hxc_hi hrat hphi
    have hD1_xc_neg : Delta1 xc < 0 := Delta1_neg_of_Ioo_kappa0_kappa1 (by linarith) (by linarith)
    by_cases hxle : x2 ≤ xc
    · have hnum : Delta1 ν₀ ≤ Delta1 va := hD1_dec_ν va ν₀ hva3pi hva hν₀_in_3pi_4pi.2
      have hden : -Delta1 xc ≤ -Delta1 x2 := by
        have := hD1_inc_x2 x2 xc hx2_in_2pi_3pi.1 hxle (by linarith); linarith
      have hdiv : Delta1 ν₀ / (-Delta1 x2) ≤ Delta1 va / (-Delta1 xc) := by
        calc Delta1 ν₀ / (-Delta1 x2) ≤ Delta1 va / (-Delta1 x2) :=
              div_le_div_of_nonneg_right hnum (by linarith)
          _ ≤ Delta1 va / (-Delta1 xc) :=
              div_le_div_of_nonneg_left (le_trans (le_of_lt hD1_ν₀_pos) hnum) (by linarith) hden
      linarith
    · push Not at hxle
      have hleft : PhiFun (xc - kappa0) ≤ PhiFun (x2 - kappa0) :=
        hPhi_mono_left ⟨by linarith, by linarith⟩ ⟨by linarith, hh2_lt_pi⟩ (by linarith)
      have hright : PhiFun (ν₀ - kappa0) ≤ PhiFun (vb - kappa0) := by
        rcases eq_or_lt_of_le hvb with rfl | hlt_vb
        · exact le_rfl
        · exact PhiFun_monotoneOn_pi_two_pi ⟨hy3_gt_pi, hy3_lt_2pi⟩
            ⟨by linarith, by linarith⟩ (by linarith)
      have hphi' : PhiFun (vb - kappa0) < PhiFun (xc - kappa0) := by
        unfold PhiFun
        rwa [show kappa0 + (vb - kappa0) = vb by ring, show kappa0 + (xc - kappa0) = xc by ring]
      linarith
  obtain ⟨⟨hs1a, hs1b⟩, ⟨hs2a, hs2b⟩, ⟨hs3a, hs3b⟩, ⟨hs4a, hs4b⟩, hs5⟩ := part5_staircase_certs
  by_cases hc1 : ν₀ ≤ 10700 / 1000
  · exact hstair (1061 / 100) (10700 / 1000) (7535 / 1000) (le_of_lt hle_1061) hc1
      (by linarith) (by linarith) (by linarith) (by linarith) hs1a hs1b
  push Not at hc1
  by_cases hc2 : ν₀ ≤ 10739 / 1000
  · exact hstair (10700 / 1000) (10739 / 1000) (7594 / 1000) (le_of_lt hc1) hc2
      (by linarith) (by linarith) (by linarith) (by linarith) hs2a hs2b
  push Not at hc2
  by_cases hc3 : ν₀ ≤ 10760 / 1000
  · exact hstair (10739 / 1000) (10760 / 1000) (7619 / 1000) (le_of_lt hc2) hc3
      (by linarith) (by linarith) (by linarith) (by linarith) hs3a hs3b
  push Not at hc3
  by_cases hc4 : ν₀ ≤ 10770 / 1000
  · exact hstair (10760 / 1000) (10770 / 1000) (7630 / 1000) (le_of_lt hc3) hc4
      (by linarith) (by linarith) (by linarith) (by linarith) hs4a hs4b
  push Not at hc4
  -- Final step: ν₀ ∈ (10.770, κ₀ + 2π)
  have hD1_kpi_neg : Delta1 (kappa0 + Real.pi) < 0 := by
    unfold Delta1; rw [Real.sin_add_pi, Real.cos_add_pi]
    have hd : Real.sin kappa0 = kappa0 * Real.cos kappa0 := sin_kappaRoot 0
    have heq : -Real.sin kappa0 - (kappa0 + Real.pi) * -Real.cos kappa0 = Real.pi * Real.cos kappa0 := by
      rw [hd]; ring
    rw [heq]; exact mul_neg_of_pos_of_neg Real.pi_pos cos_kappa0_neg
  have hnum : Delta1 ν₀ ≤ Delta1 (10770 / 1000) := hD1_dec_ν (10770 / 1000) ν₀ (by linarith) (le_of_lt hc4) hν₀_in_3pi_4pi.2
  have hden : -Delta1 (kappa0 + Real.pi) ≤ -Delta1 x2 := by
    have := hD1_inc_x2 x2 (kappa0 + Real.pi) hx2_in_2pi_3pi.1 (le_of_lt hsub2) (by linarith); linarith
  have hdiv : Delta1 ν₀ / (-Delta1 x2) ≤ Delta1 (10770 / 1000) / (-Delta1 (kappa0 + Real.pi)) := by
    calc Delta1 ν₀ / (-Delta1 x2) ≤ Delta1 (10770 / 1000) / (-Delta1 x2) :=
          div_le_div_of_nonneg_right hnum (by linarith)
      _ ≤ Delta1 (10770 / 1000) / (-Delta1 (kappa0 + Real.pi)) :=
          div_le_div_of_nonneg_left (le_trans (le_of_lt hD1_ν₀_pos) hnum) (by linarith) hden
  linarith

/-- Subcase 3.3: `ν₀ ∈ (κ₁, κ₀ + 2π)` and `x2 ∈ (κ₀, κ₀ + π)` contradicts positivity of `e₁, e₂, e₃`. -/
private lemma subcase33_impossible {α β : Fin 3 → ℝ} {κ ν₀ x2 : ℝ}
    (hint : IsInterior α β)
    (he_pos : ∀ ν ∈ Set.Ioc 0 κ, ∀ k : ℕ, 1 ≤ k → k ≤ 3 → 0 < elemSymm (influenceMat α β ν) k)
    (hα0_pos : 0 < α 0) (hμ1_pos : 0 < Real.tan (β 0)) (hμ2_pos : 0 < Real.tan (β 1))
    (hν₀_def : ν₀ = kappa0 / α 0) (hx2_def : x2 = ν₀ * α 1)
    (hν₀_pos : 0 < ν₀) (hν₀_le_κ : ν₀ ≤ κ) (hν₀_lt_kbar : ν₀ < kappa0 + 2 * Real.pi)
    (hsub1 : kappaRoot 1 < ν₀) (hx2_gt_k0 : kappa0 < x2) (hsub2 : x2 < kappa0 + Real.pi)
    (he1_ν₀ : 0 < Real.tan (β 1) * Delta1 x2 + Delta1 ν₀)
    (he2_ν₀ : 0 < Real.tan (β 0) * Real.tan (β 1) * D2xy kappa0 x2 +
      Real.tan (β 0) * D2xy kappa0 ν₀ + Real.tan (β 1) * D2xy x2 ν₀)
    (hbrack_pos : 0 < Delta1 (x2 - kappa0) * ((ν₀ - x2) * Real.sin (ν₀ - x2)) +
      ((x2 - kappa0) * Real.sin (x2 - kappa0)) * Delta1 (ν₀ - x2)) : False := by
  have hpi_b := pi_bounds_cert; have hk0_b := kappa0_bounds_cert
  have hk1_b := kappa1_bounds_cert; have hk2_b := kappa2_bounds_cert
  set h2 : ℝ := x2 - kappa0
  set h3 : ℝ := ν₀ - x2
  set y3 : ℝ := ν₀ - kappa0
  have hh2_pos : 0 < h2 := by dsimp [h2]; linarith
  have hh3_pos : 0 < h3 := by dsimp [h3]; linarith
  have hy3_eq : y3 = h2 + h3 := by dsimp [y3, h2, h3]; ring
  have hy3_lt_2pi : y3 < 2 * Real.pi := by dsimp [y3]; linarith
  have hD2_23_neg : D2xy x2 ν₀ < 0 := D2xy_neg_step331 hx2_gt_k0 hsub2 hsub1 hν₀_lt_kbar
  have hD1_x2_neg : Delta1 x2 < 0 := Delta1_neg_of_Ioo_kappa0_kappa1 hx2_gt_k0 (by linarith)
  have hD1_ν₀_pos : 0 < Delta1 ν₀ := Delta1_pos_of_Ioo_kappa1_kappa2 hsub1 (by linarith)
  have hμ2_ub : Real.tan (β 1) < Delta1 ν₀ / (-Delta1 x2) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hh2_lt_pi : h2 < Real.pi := by dsimp [h2]; linarith
  have hy3_gt_pi : Real.pi < y3 := by dsimp [y3]; linarith
  have hsin_h2_pos : 0 < Real.sin h2 := Real.sin_pos_of_pos_of_lt_pi hh2_pos hh2_lt_pi
  have hsin_y3_neg : Real.sin y3 < 0 := by
    have h := neg_one_pow_mul_sin_pos (k := 1) (x := y3) (by push_cast; linarith) (by push_cast; linarith)
    simpa using h
  have hh2s_pos : 0 < h2 * Real.sin h2 := mul_pos hh2_pos hsin_h2_pos
  have hy3s_neg : y3 * Real.sin y3 < 0 := mul_neg_of_pos_of_neg (by linarith) hsin_y3_neg
  have hD2_12_eq : D2xy kappa0 x2 = (2 - 2 * Real.cos kappa0 - kappa0 * Real.sin kappa0) * (h2 * Real.sin h2) :=
    D2xy_kappa0 x2
  have hD2_13_eq : D2xy kappa0 ν₀ = (2 - 2 * Real.cos kappa0 - kappa0 * Real.sin kappa0) * (y3 * Real.sin y3) :=
    D2xy_kappa0 ν₀
  have hμ2_lb : (-y3 * Real.sin y3) / (h2 * Real.sin h2) < Real.tan (β 1) := by
    rw [hD2_12_eq, hD2_13_eq] at he2_ν₀
    have hterm3 : Real.tan (β 1) * D2xy x2 ν₀ < 0 := mul_neg_of_pos_of_neg hμ2_pos hD2_23_neg
    have hsum_pos : 0 < Real.tan (β 0) * (2 - 2 * Real.cos kappa0 - kappa0 * Real.sin kappa0) *
        (Real.tan (β 1) * (h2 * Real.sin h2) + y3 * Real.sin y3) := by
      have hrew : Real.tan (β 0) * (2 - 2 * Real.cos kappa0 - kappa0 * Real.sin kappa0) *
          (Real.tan (β 1) * (h2 * Real.sin h2) + y3 * Real.sin y3) =
          Real.tan (β 0) * Real.tan (β 1) * ((2 - 2 * Real.cos kappa0 - kappa0 * Real.sin kappa0) * (h2 * Real.sin h2)) +
          Real.tan (β 0) * ((2 - 2 * Real.cos kappa0 - kappa0 * Real.sin kappa0) * (y3 * Real.sin y3)) := by ring
      linarith
    have hfac : 0 < Real.tan (β 0) * (2 - 2 * Real.cos kappa0 - kappa0 * Real.sin kappa0) :=
      mul_pos hμ1_pos c0_pos
    have h2' : 0 < Real.tan (β 1) * (h2 * Real.sin h2) + y3 * Real.sin y3 :=
      (mul_pos_iff_of_pos_left hfac).mp hsum_pos
    rw [div_lt_iff₀ hh2s_pos]; linarith
  -- Separation (5.6): PhiFun h2 < PhiFun y3
  have hPhi_sep : PhiFun h2 < PhiFun y3 := by
    have hcomb : (-y3 * Real.sin y3) / (h2 * Real.sin h2) < Delta1 ν₀ / (-Delta1 x2) :=
      lt_trans hμ2_lb hμ2_ub
    unfold PhiFun
    rw [show kappa0 + h2 = x2 by dsimp [h2]; ring, show kappa0 + y3 = ν₀ by dsimp [y3]; ring]
    have hmul : (-y3 * Real.sin y3) * (-Delta1 x2) < Delta1 ν₀ * (h2 * Real.sin h2) := by
      rwa [div_lt_div_iff₀ hh2s_pos (by linarith)] at hcomb
    rw [div_lt_iff₀ hh2s_pos]
    have h1 : (-Delta1 ν₀) / (y3 * Real.sin y3) * (h2 * Real.sin h2) =
        (Delta1 ν₀ * (h2 * Real.sin h2)) / (-(y3 * Real.sin y3)) := by
      field_simp [ne_of_lt hy3s_neg]
    rw [h1, lt_div_iff₀ (by linarith : 0 < -(y3 * Real.sin y3))]
    linarith
  -- Step 3.3.2: Eliminate ν₀ ≤ 10.61
  obtain ⟨hPhi_min, hPhi_mono_left⟩ := PhiFun_ge_at_ystar_and_mono
  by_cases hle_1061 : ν₀ ≤ 1061 / 100
  · have hy3_le : y3 ≤ 1061 / 100 - kappa0 := by dsimp [y3]; linarith
    have h1 : PhiFun y3 ≤ PhiFun (1061 / 100 - kappa0) :=
      PhiFun_monotoneOn_pi_two_pi ⟨hy3_gt_pi, hy3_lt_2pi⟩ ⟨by linarith, by linarith⟩ hy3_le
    have h2 := hPhi_min h2 hh2_pos hh2_lt_pi
    linarith
  push Not at hle_1061
  -- Step 3.3.3(1): Lower bound h2 > 2.45 from Δ₃ > 0
  have hh2_gt_245 : (245 : ℝ) / 100 < h2 := by
    by_contra hle245
    push Not at hle245
    by_cases hle162 : h2 ≤ 162 / 100
    · have hh3_gt_k0 : kappa0 < h3 := by dsimp [h3]; linarith
      have hh3_lt_2pi : h3 < 2 * Real.pi := by linarith
      have hD1_h2 : 0 < Delta1 h2 := Delta1_pos_of_Ioo_zero_kappa0 hh2_pos (lt_trans hh2_lt_pi kappa0_gt_pi)
      have hD1_h3 : Delta1 h3 < 0 := Delta1_neg_of_Ioo_kappa0_kappa1 hh3_gt_k0 (by linarith)
      have hsin_h3 : Real.sin h3 < 0 := by
        have h := neg_one_pow_mul_sin_pos (k := 1) (x := h3) (by push_cast; linarith [kappa0_gt_pi])
          (by push_cast; linarith)
        simpa using h
      have hh3s_neg : h3 * Real.sin h3 < 0 := mul_neg_of_pos_of_neg hh3_pos hsin_h3
      have ht1 : Delta1 h2 * (h3 * Real.sin h3) < 0 := mul_neg_of_pos_of_neg hD1_h2 hh3s_neg
      have ht2 : (h2 * Real.sin h2) * Delta1 h3 < 0 := mul_neg_of_pos_of_neg hh2s_pos hD1_h3
      linarith
    · push Not at hle162
      have hneg := part5_delta3_bracket_neg (le_of_lt hle162) hle245 (by dsimp [y3]; linarith) (le_of_lt hy3_lt_2pi)
      rw [show y3 - h2 = h3 by dsimp [y3, h2, h3]; ring] at hneg
      linarith
  -- Step 3.3.3(2): Uniform lower bound μ₂ > 2.20 from e₂(9.0) > 0
  have hμ2_gt_22 : (22 : ℝ) / 10 < Real.tan (β 1) := by
    have h9_mem : (9 : ℝ) ∈ Set.Ioc 0 κ := ⟨by norm_num, by linarith⟩
    have he2_9 := he_pos 9 h9_mem 2 (by omega) (by omega)
    rw [elemSymm2_fin3 α β hint 9] at he2_9
    have ha1_eq : 9 * α 0 = 9 * kappa0 / ν₀ := by
      have : α 0 = kappa0 / ν₀ := by rw [hν₀_def]; field_simp [ne_of_gt hα0_pos, ne_of_gt kappa0_pos]
      rw [this]; ring
    have ha2_eq : 9 * α 1 = 9 * x2 / ν₀ := by
      rw [hx2_def]; field_simp [ne_of_gt hν₀_pos]
    obtain ⟨hv12, _hv13, hv23, hcomb⟩ :=
      part5_load9_certs (by dsimp [h2] at hh2_gt_245; linarith) (le_of_lt hsub2) (le_of_lt hle_1061) (le_of_lt hν₀_lt_kbar)
    have hD12 : D2xy (9 * α 0) (9 * α 1) =
        (2 - 2 * Real.cos (9 * kappa0 / ν₀) - (9 * kappa0 / ν₀) * Real.sin (9 * kappa0 / ν₀)) *
          ((9 * x2 / ν₀ - 9 * kappa0 / ν₀) * Real.sin (9 * x2 / ν₀ - 9 * kappa0 / ν₀)) +
        Delta1 (9 * kappa0 / ν₀) * Delta1 (9 * x2 / ν₀ - 9 * kappa0 / ν₀) := by
      unfold D2xy; rw [ha1_eq, ha2_eq]
    have hD13 : D2xy (9 * α 0) 9 =
        (2 - 2 * Real.cos (9 * kappa0 / ν₀) - (9 * kappa0 / ν₀) * Real.sin (9 * kappa0 / ν₀)) *
          ((9 - 9 * kappa0 / ν₀) * Real.sin (9 - 9 * kappa0 / ν₀)) +
        Delta1 (9 * kappa0 / ν₀) * Delta1 (9 - 9 * kappa0 / ν₀) := by
      unfold D2xy; rw [ha1_eq]
    have hD23 : D2xy (9 * α 1) 9 =
        (2 - 2 * Real.cos (9 * x2 / ν₀) - (9 * x2 / ν₀) * Real.sin (9 * x2 / ν₀)) *
          ((9 - 9 * x2 / ν₀) * Real.sin (9 - 9 * x2 / ν₀)) +
        Delta1 (9 * x2 / ν₀) * Delta1 (9 - 9 * x2 / ν₀) := by
      unfold D2xy; rw [ha2_eq]
    rw [hD12, hD13, hD23] at he2_9
    set d12 := (2 - 2 * Real.cos (9 * kappa0 / ν₀) - (9 * kappa0 / ν₀) * Real.sin (9 * kappa0 / ν₀)) *
        ((9 * x2 / ν₀ - 9 * kappa0 / ν₀) * Real.sin (9 * x2 / ν₀ - 9 * kappa0 / ν₀)) +
        Delta1 (9 * kappa0 / ν₀) * Delta1 (9 * x2 / ν₀ - 9 * kappa0 / ν₀)
    set d13 := (2 - 2 * Real.cos (9 * kappa0 / ν₀) - (9 * kappa0 / ν₀) * Real.sin (9 * kappa0 / ν₀)) *
        ((9 - 9 * kappa0 / ν₀) * Real.sin (9 - 9 * kappa0 / ν₀)) +
        Delta1 (9 * kappa0 / ν₀) * Delta1 (9 - 9 * kappa0 / ν₀)
    set d23 := (2 - 2 * Real.cos (9 * x2 / ν₀) - (9 * x2 / ν₀) * Real.sin (9 * x2 / ν₀)) *
        ((9 - 9 * x2 / ν₀) * Real.sin (9 - 9 * x2 / ν₀)) +
        Delta1 (9 * x2 / ν₀) * Delta1 (9 - 9 * x2 / ν₀)
    have hterm3 : Real.tan (β 1) * d23 < 0 := mul_neg_of_pos_of_neg hμ2_pos hv23
    have h1 : 0 < Real.tan (β 0) * (Real.tan (β 1) * d12 + d13) := by linarith
    have h2' : 0 < Real.tan (β 1) * d12 + d13 := (mul_pos_iff_of_pos_left hμ1_pos).mp h1
    have hlt_mul : (22 : ℝ) / 10 * d12 < Real.tan (β 1) * d12 := by linarith
    exact lt_of_mul_lt_mul_right hlt_mul (le_of_lt hv12)
  exact subcase33_staircase hx2_gt_k0 hsub2 hle_1061 hν₀_lt_kbar hh2_gt_245
    hD1_x2_neg hD1_ν₀_pos hμ2_ub hμ2_gt_22 hPhi_sep hPhi_mono_left

/-! ### Core First-Mass Horizon for `n = 1, 2, 3` -/

private lemma first_mass_horizon_fin3 {α β : Fin 3 → ℝ} {κ : ℝ}
    (hint : IsInterior α β) (_hκ : 0 < κ)
    (he_pos : ∀ ν ∈ Set.Ioc 0 κ, ∀ k : ℕ, 1 ≤ k → k ≤ 3 → 0 < elemSymm (influenceMat α β ν) k) :
    α 0 * κ < kappa0 := by
  by_contra hge
  push Not at hge
  have hα0_pos : 0 < α 0 := (hint.2.1 0).1
  have hα0_lt1 : α 0 < 1 := by
    have h1 := hint.1 (show (0 : Fin 3) < 2 by decide)
    rwa [(hint.2.2.1 2 rfl).1] at h1
  have hμ1_pos : 0 < Real.tan (β 0) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (hint.2.2.2 0 (by decide)).1 (hint.2.2.2 0 (by decide)).2
  have hμ2_pos : 0 < Real.tan (β 1) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (hint.2.2.2 1 (by decide)).1 (hint.2.2.2 1 (by decide)).2
  set ν₀ : ℝ := kappa0 / α 0
  have hν₀_gt_k0 : kappa0 < ν₀ := by
    dsimp [ν₀]; rw [lt_div_iff₀ hα0_pos]
    have hmul : kappa0 * α 0 < kappa0 * 1 := mul_lt_mul_of_pos_left hα0_lt1 kappa0_pos
    linarith
  have hν₀_pos : 0 < ν₀ := lt_trans kappa0_pos hν₀_gt_k0
  have hν₀_le_κ : ν₀ ≤ κ := by dsimp [ν₀]; rw [div_le_iff₀ hα0_pos]; linarith
  have hν₀_mem : ν₀ ∈ Set.Ioc 0 κ := ⟨hν₀_pos, hν₀_le_κ⟩
  -- Eliminate ν₀ ≥ κ₀ + 2π via Part 4
  have hν₀_lt_kbar : ν₀ < kappa0 + 2 * Real.pi := by
    by_contra hbig
    push Not at hbig
    have hα0_le : α 0 ≤ alphaStar 3 0 := by
      unfold alphaStar; simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, Nat.cast_ofNat]
      have hden : 0 < kappa0 + (3 - 1 : ℝ) * Real.pi := by linarith [kappa0_pos, Real.pi_pos]
      rw [le_div_iff₀ hden]
      have hmul : α 0 * ν₀ = kappa0 := mul_div_cancel₀ _ (ne_of_gt hα0_pos)
      have hle : α 0 * (kappa0 + (3 - 1 : ℝ) * Real.pi) ≤ α 0 * ν₀ :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hα0_pos)
      linarith
    obtain ⟨ν, hν0, hν_le, hdet0, _⟩ := (part4_first_mass_horizon (n := 3) (by omega)).1
      α hint.1 hα0_pos (hint.2.2.1 2 rfl).1 hα0_le
    have hν_le_κ : ν ≤ κ := by
      norm_num at hν_le
      linarith
    have he3 := he_pos ν ⟨hν0, hν_le_κ⟩ 3 (by omega) le_rfl
    rw [elemSymm3_fin3 α β hint ν, hdet0, mul_zero] at he3
    exact lt_irrefl 0 he3
  -- Coordinates at ν₀: x1 = κ₀, x2 = ν₀ α₁, x3 = ν₀
  set x2 : ℝ := ν₀ * α 1
  have hx1_eq : ν₀ * α 0 = kappa0 := div_mul_cancel₀ _ (ne_of_gt hα0_pos)
  have hx2_gt_k0 : kappa0 < x2 := by
    rw [← hx1_eq]; exact mul_lt_mul_of_pos_left (hint.1 (show (0 : Fin 3) < 1 by decide)) hν₀_pos
  have hx2_lt_ν₀ : x2 < ν₀ := by
    have h := mul_lt_mul_of_pos_left (hint.1 (show (1 : Fin 3) < 2 by decide)) hν₀_pos
    rwa [(hint.2.2.1 2 rfl).1, mul_one] at h
  set h2 : ℝ := x2 - kappa0
  set h3 : ℝ := ν₀ - x2
  have he1_ν₀ := he_pos ν₀ hν₀_mem 1 le_rfl (by omega)
  have he2_ν₀ := he_pos ν₀ hν₀_mem 2 (by omega) (by omega)
  have he3_ν₀ := he_pos ν₀ hν₀_mem 3 (by omega) le_rfl
  rw [elemSymm1_fin3 α β hint ν₀, hx1_eq, Delta1_kappa0, mul_zero, zero_add] at he1_ν₀
  rw [elemSymm2_fin3 α β hint ν₀, hx1_eq] at he2_ν₀
  have hdet3_eq : (deltaMat (fun i => ν₀ * α i)).det =
      (2 - 2 * Real.cos kappa0 - kappa0 * Real.sin kappa0) *
        (Delta1 h2 * (h3 * Real.sin h3) + (h2 * Real.sin h2) * Delta1 h3) := by
    have hvec : (fun i : Fin 3 => ν₀ * α i) = ![kappa0, kappa0 + h2, kappa0 + h2 + h3] := by
      ext i; fin_cases i
      · exact hx1_eq
      · change x2 = kappa0 + h2; dsimp [h2]; ring
      · change ν₀ * α 2 = kappa0 + h2 + h3; rw [(hint.2.2.1 2 rfl).1, mul_one]; dsimp [h2, h3]; ring
    rw [hvec, det_deltaMat_three_eq_kappa0]
  rw [elemSymm3_fin3 α β hint ν₀, hdet3_eq] at he3_ν₀
  have hbrack_pos : 0 < Delta1 h2 * (h3 * Real.sin h3) + (h2 * Real.sin h2) * Delta1 h3 := by
    have hfac : 0 < Real.tan (β 0) * Real.tan (β 1) * (2 - 2 * Real.cos kappa0 - kappa0 * Real.sin kappa0) :=
      mul_pos (mul_pos hμ1_pos hμ2_pos) c0_pos
    have hmul : 0 < (Real.tan (β 0) * Real.tan (β 1) * (2 - 2 * Real.cos kappa0 - kappa0 * Real.sin kappa0)) *
        (Delta1 h2 * (h3 * Real.sin h3) + (h2 * Real.sin h2) * Delta1 h3) := by
      rw [mul_assoc]; exact he3_ν₀
    exact (mul_pos_iff_of_pos_left hfac).mp hmul
  -- Subcase 3.1: ν₀ ≤ κ₁
  by_cases hsub1 : ν₀ ≤ kappaRoot 1
  · have hD1_x2 : Delta1 x2 < 0 := Delta1_neg_of_Ioo_kappa0_kappa1 hx2_gt_k0 (lt_of_lt_of_le hx2_lt_ν₀ hsub1)
    have hD1_ν₀ : Delta1 ν₀ ≤ 0 := by
      rcases eq_or_lt_of_le hsub1 with heq | hlt
      · rw [heq]; exact le_of_eq (Delta1_kappaRoot 1)
      · exact le_of_lt (Delta1_neg_of_Ioo_kappa0_kappa1 hν₀_gt_k0 hlt)
    have ht1 : Real.tan (β 1) * Delta1 x2 < 0 := mul_neg_of_pos_of_neg hμ2_pos hD1_x2
    linarith
  push Not at hsub1
  -- Subcase 3.2: x2 ≥ κ₀ + π
  by_cases hsub2 : kappa0 + Real.pi ≤ x2
  · exact subcase32_impossible hμ1_pos hμ2_pos hx2_gt_k0 hx2_lt_ν₀ hν₀_lt_kbar hsub2 he2_ν₀ hbrack_pos
  push Not at hsub2
  -- Subcase 3.3: ν₀ ∈ (κ₁, κ₀ + 2π) and x2 ∈ (κ₀, κ₀ + π)
  exact subcase33_impossible hint he_pos hα0_pos hμ1_pos hμ2_pos rfl rfl
    hν₀_pos hν₀_le_κ hν₀_lt_kbar hsub1 hx2_gt_k0 hsub2 he1_ν₀ he2_ν₀ hbrack_pos

private lemma first_mass_horizon_le3 (n : ℕ) (hn : 1 ≤ n) (hn3 : n ≤ 3)
    (α β : Fin n → ℝ) (κ : ℝ) (hint : IsInterior α β) (hκ : 0 < κ)
    (he_pos : ∀ ν ∈ Set.Ioc 0 κ, ∀ k : ℕ, 1 ≤ k → k ≤ n → 0 < elemSymm (influenceMat α β ν) k) :
    α ⟨0, hn⟩ * κ < kappa0 := by
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · -- n = 1
    have hα0 : α 0 = 1 := (hint.2.2.1 0 rfl).1
    change α 0 * κ < kappa0
    rw [hα0, one_mul]
    by_contra hge; push Not at hge
    have he1 := he_pos kappa0 ⟨kappa0_pos, hge⟩ 1 le_rfl le_rfl
    rw [elemSymm_n_eq_det] at he1
    unfold influenceMat at he1
    rw [Matrix.det_mul, Matrix.det_fin_one, Matrix.det_fin_one] at he1
    have hD : deltaMat (fun i : Fin 1 => kappa0 * α i) 0 0 = Delta1 kappa0 := by
      unfold deltaMat Delta1; simp [hα0]
    rw [hD, Delta1_kappa0, zero_mul] at he1
    exact lt_irrefl 0 he1
  · -- n = 2
    change α 0 * κ < kappa0
    by_contra hge; push Not at hge
    have hα0_pos : 0 < α 0 := (hint.2.1 0).1
    have hα0_lt1 : α 0 < 1 := by
      have h := hint.1 (show (0 : Fin 2) < 1 by decide)
      rwa [(hint.2.2.1 1 rfl).1] at h
    set ν₀ : ℝ := kappa0 / α 0
    have hν₀_gt_k0 : kappa0 < ν₀ := by dsimp [ν₀]; rw [lt_div_iff₀ hα0_pos]; nlinarith [kappa0_pos]
    have hν₀_pos : 0 < ν₀ := lt_trans kappa0_pos hν₀_gt_k0
    have hν₀_le_κ : ν₀ ≤ κ := by dsimp [ν₀]; rw [div_le_iff₀ hα0_pos]; linarith
    by_cases hbig : kappa0 + Real.pi ≤ ν₀
    · have hα0_le : α 0 ≤ alphaStar 2 0 := by
        unfold alphaStar; simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, Nat.cast_ofNat]
        have hden : 0 < kappa0 + (2 - 1 : ℝ) * Real.pi := by linarith [kappa0_pos, Real.pi_pos]
        rw [le_div_iff₀ hden]
        have hmul : α 0 * ν₀ = kappa0 := mul_div_cancel₀ _ (ne_of_gt hα0_pos)
        nlinarith
      obtain ⟨ν, hν0, hν_le, hdet0, _⟩ := (part4_first_mass_horizon (n := 2) (by omega)).1
        α hint.1 hα0_pos (hint.2.2.1 1 rfl).1 hα0_le
      have hν_le_κ : ν ≤ κ := by
        norm_num at hν_le
        linarith
      have he2 := he_pos ν ⟨hν0, hν_le_κ⟩ 2 (by omega) le_rfl
      rw [elemSymm2_fin2 α β hint ν, hdet0, mul_zero] at he2
      exact lt_irrefl 0 he2
    · push Not at hbig
      have hpi_b := pi_bounds_cert; have hk0_b := kappa0_bounds_cert; have hk1_b := kappa1_bounds_cert
      have hD1_neg : Delta1 ν₀ < 0 := Delta1_neg_of_Ioo_kappa0_kappa1 hν₀_gt_k0 (by linarith)
      have he1 := he_pos ν₀ ⟨hν₀_pos, hν₀_le_κ⟩ 1 le_rfl (by omega)
      rw [elemSymm1_fin2 α β hint ν₀, div_mul_cancel₀ _ (ne_of_gt hα0_pos), Delta1_kappa0, mul_zero, zero_add] at he1
      linarith
  · -- n = 3
    exact first_mass_horizon_fin3 hint hκ he_pos

private lemma exact_supremum_le3 {n : ℕ} (hn : 1 ≤ n) (_hn3 : n ≤ 3)
    (hcrit_bd : ∀ α β : Fin n → ℝ, IsInterior α β → α ⟨0, hn⟩ * kappaCritStrict α β ≤ kappa0) :
    kappaStarActive n = kappa0 + ((n : ℝ) - 1) * Real.pi ∧
    kappaStarStrict n = kappa0 + ((n : ℝ) - 1) * Real.pi ∧
    kappaStarInterior n = kappa0 + ((n : ℝ) - 1) * Real.pi := by
  have h3 := part3_universal_upper_bound_and_sandwich hn
  have h2 := (part2_det_pos_and_lower_bound).2.2.2 n hn
  have hne : ({c : ℝ | ∃ α β : Fin n → ℝ, IsInterior α β ∧ c = kappaCritStrict α β}).Nonempty := by
    refine ⟨kappaCritStrict (alphaStar n) (fun _ => Real.pi / 4), alphaStar n, fun _ => Real.pi / 4, ?_, rfl⟩
    refine ⟨alphaStar_strictMono hn, fun i => ⟨alphaStar_pos hn i, alphaStar_le_one hn i⟩,
      fun i hi => ⟨alphaStar_last hi, rfl⟩,
      fun _ _ => ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  have hle : kappaStarInterior n ≤ kappa0 + ((n : ℝ) - 1) * Real.pi := by
    unfold kappaStarInterior
    apply csSup_le hne
    rintro c ⟨α, β, hint, rfl⟩
    by_cases hα_le : α ⟨0, hn⟩ ≤ alphaStar n ⟨0, hn⟩
    · have hadm : IsAdmissible α β :=
        ⟨hint.1.monotone, fun i => ⟨le_of_lt (hint.2.1 i).1, (hint.2.1 i).2⟩,
          hint.2.2.1, fun i hi => ⟨le_of_lt (hint.2.2.2 i hi).1, (hint.2.2.2 i hi).2⟩⟩
      exact ((part4_first_mass_horizon hn).2 α β hadm hα_le).2.1
    · push Not at hα_le
      have hα0_pos : 0 < α ⟨0, hn⟩ := (hint.2.1 ⟨0, hn⟩).1
      have hκbar_pos : 0 < kappa0 + ((n : ℝ) - 1) * Real.pi := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [kappa0_pos, Real.pi_pos]
      have ha0 : alphaStar n ⟨0, hn⟩ = kappa0 / (kappa0 + ((n : ℝ) - 1) * Real.pi) := by
        unfold alphaStar; simp
      rw [ha0] at hα_le
      have hmul : kappa0 < α ⟨0, hn⟩ * (kappa0 + ((n : ℝ) - 1) * Real.pi) := by
        have := (div_lt_iff₀ hκbar_pos).mp hα_le; linarith
      have hbd := hcrit_bd α β hint
      nlinarith
  have hint_eq : kappaStarInterior n = kappa0 + ((n : ℝ) - 1) * Real.pi := le_antisymm hle h2
  exact ⟨h3.2.2.1.1.trans hint_eq, h3.2.2.1.2.trans hint_eq, hint_eq⟩

/-! ### Public Main Theorem T5 -/

@[expose] public section

/-- **Theorem T5 (`part5_first_mass_horizon_and_exact_supremum_le_three`).** -/
theorem part5_first_mass_horizon_and_exact_supremum_le_three :
    (∀ (n : ℕ) (hn : 1 ≤ n), n ≤ 3 → ∀ (α β : Fin n → ℝ) (κ : ℝ),
      IsInterior α β → 0 < κ →
      (∀ ν ∈ Set.Ioc 0 κ, ∀ k : ℕ, 1 ≤ k → k ≤ n → 0 < elemSymm (influenceMat α β ν) k) →
      α ⟨0, hn⟩ * κ < kappa0) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n), n ≤ 3 → ∀ (α β : Fin n → ℝ),
      IsInterior α β → α ⟨0, hn⟩ * kappaCritStrict α β ≤ kappa0) ∧
    (kappaStarActive 1 = kappa0 ∧ kappaStarActive 2 = kappa0 + Real.pi ∧
      kappaStarActive 3 = kappa0 + 2 * Real.pi) ∧
    (kappaStarStrict 1 = kappa0 ∧ kappaStarStrict 2 = kappa0 + Real.pi ∧
      kappaStarStrict 3 = kappa0 + 2 * Real.pi) ∧
    (kappaStarInterior 1 = kappa0 ∧ kappaStarInterior 2 = kappa0 + Real.pi ∧
      kappaStarInterior 3 = kappa0 + 2 * Real.pi) := by
  have h1 : ∀ (n : ℕ) (hn : 1 ≤ n), n ≤ 3 → ∀ (α β : Fin n → ℝ) (κ : ℝ),
      IsInterior α β → 0 < κ →
      (∀ ν ∈ Set.Ioc 0 κ, ∀ k : ℕ, 1 ≤ k → k ≤ n → 0 < elemSymm (influenceMat α β ν) k) →
      α ⟨0, hn⟩ * κ < kappa0 :=
    first_mass_horizon_le3
  have h2 : ∀ (n : ℕ) (hn : 1 ≤ n), n ≤ 3 → ∀ (α β : Fin n → ℝ),
      IsInterior α β → α ⟨0, hn⟩ * kappaCritStrict α β ≤ kappa0 := by
    intro n hn hn3 α β hint
    by_cases hpos : 0 < kappaCritStrict α β
    · by_contra hgt; push Not at hgt
      have hα0_pos : 0 < α ⟨0, hn⟩ := (hint.2.1 ⟨0, hn⟩).1
      set κ : ℝ := (kappa0 / α ⟨0, hn⟩ + kappaCritStrict α β) / 2
      have hκ_gt : kappa0 / α ⟨0, hn⟩ < κ := by
        have hlt : kappa0 / α ⟨0, hn⟩ < kappaCritStrict α β := (div_lt_iff₀ hα0_pos).mpr (by linarith)
        dsimp [κ]; linarith
      have hκ_lt : κ < kappaCritStrict α β := by
        have hlt : kappa0 / α ⟨0, hn⟩ < kappaCritStrict α β := (div_lt_iff₀ hα0_pos).mpr (by linarith)
        dsimp [κ]; linarith
      have hκ_pos : 0 < κ := lt_trans (div_pos kappa0_pos hα0_pos) hκ_gt
      have hlt_k0 := h1 n hn hn3 α β κ hint hκ_pos fun ν hν k hk1 hkn =>
        elemSymm_pos_of_isStableMatrix
          (isStableMatrix_of_lt_kappaCritStrict hν.1 (lt_of_le_of_lt hν.2 hκ_lt)) hk1 hkn
      have : kappa0 < α ⟨0, hn⟩ * κ := by
        have := (div_lt_iff₀ hα0_pos).mp hκ_gt; linarith
      linarith
    · push Not at hpos
      have hα0_pos : 0 < α ⟨0, hn⟩ := (hint.2.1 ⟨0, hn⟩).1
      nlinarith [kappa0_pos]
  obtain ⟨ha1, hs1, hi1⟩ := exact_supremum_le3 (n := 1) le_rfl (by omega) (h2 1 le_rfl (by omega))
  obtain ⟨ha2, hs2, hi2⟩ := exact_supremum_le3 (n := 2) (by omega) (by omega) (h2 2 (by omega) (by omega))
  obtain ⟨ha3, hs3, hi3⟩ := exact_supremum_le3 (n := 3) (by omega) le_rfl (h2 3 (by omega) le_rfl)
  norm_num at ha1 hs1 hi1 ha2 hs2 hi2 ha3 hs3 hi3
  exact ⟨h1, h2, ⟨ha1, ha2, ha3⟩, ⟨hs1, hs2, hs3⟩, ⟨hi1, hi2, hi3⟩⟩

end

end FollowerLoadColumn
