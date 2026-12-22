/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FollowerLoadColumn.BoundaryReduction
public import FollowerLoadColumn.IntervalCert
public import FollowerLoadColumn.Part1Variational
public import FollowerLoadColumn.Part2
public import FollowerLoadColumn.Roots
public import FollowerLoadColumn.Spectral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

/-!
# Part 3 (Universal Upper Bound & `O(1)` Sandwich) and Assembly of Part 2 Theorems

Proves:
- `part3_universal_upper_bound_and_sandwich` (Theorem T3): universal upper bound
  `κ_crit ≤ κ_{n-1}` via the `n`-dimensional Neumann-cosine variational test subspace,
  strict boundary gap `κ_crit^{active} < (n - 1/2)π < κ₀ + (n - 1)π`, supremum
  equality `κ*_{active}(n) = κ*_{strict}(n) = κ*_{int}(n)`, and the `O(1)` sandwich.
- `part2_det_pos_and_lower_bound` (Theorem T2a) and `part2_non_attainment_at_alphaStar`
  (Theorem T2b), assembling `Part2.lean`, `BoundaryReduction.lean`, and Part 3.
-/

namespace FollowerLoadColumn

open MeasureTheory

/-! ### Helper: `n = 1` admissible implies interior -/

private lemma isInterior_of_isAdmissible_fin1 {α β : Fin 1 → ℝ} (hadm : IsAdmissible α β) :
    IsInterior α β := by
  refine ⟨fun i j hij => absurd (Subsingleton.elim i j ▸ hij) (lt_irrefl _), ?_, hadm.2.2.1, ?_⟩
  · intro i
    have h0 : i.val + 1 = 1 := by omega
    have h1 := (hadm.2.2.1 i h0).1
    rw [h1]; exact ⟨zero_lt_one, le_rfl⟩
  · intro i hi; omega

/-! ### Helper: continuous determinant of `t ↦ det Δ(t x)` and IVT zero extraction -/

public lemma continuous_det_deltaMat_scale {n : ℕ} (x : Fin n → ℝ) :
    Continuous (fun t : ℝ => (deltaMat (fun i => t * x i)).det) := by
  refine continuous_matrix_det.comp ?_
  change Continuous (fun t : ℝ => fun i j : Fin n => deltaMat (fun k => t * x k) i j)
  rw [continuous_pi_iff]; intro i
  rw [continuous_pi_iff]; intro j
  unfold deltaMat; simp only [Matrix.of_apply]
  split_ifs
  · exact ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).sub
      ((continuous_id.mul continuous_const).mul
        (Real.continuous_cos.comp (continuous_id.mul continuous_const)))).add
      (Real.continuous_sin.comp ((continuous_id.mul continuous_const).sub
        (continuous_id.mul continuous_const)))
  · exact ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).sub
      (continuous_id.mul continuous_const)).add
      ((continuous_id.mul continuous_const).mul
        (continuous_const.sub (Real.continuous_cos.comp (continuous_id.mul continuous_const))))

/-- If a bounded measurable variational mode `(W, W') ∈ V(x)` satisfies `Q(W, W') < 0`,
then `det Δ(t x) = 0` for some strictly smaller `t ∈ (0, 1)`. -/
public lemma exists_det_eq_zero_strict_of_neg_quadForm {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hpos : 0 < x ⟨0, hn⟩) (hmono : StrictMono x)
    {W W' : ℝ → ℝ} (hW'_meas : Measurable W')
    (hW'_bd : ∃ B : ℝ, ∀ ξ ∈ Set.Icc 0 (lastNode x), |W' ξ| ≤ B)
    (hW_int_eq : ∀ ξ ∈ Set.Icc 0 (lastNode x), W ξ = ∫ t in (0 : ℝ)..ξ, W' t)
    (hW_means : ∀ j : Fin n, ∫ ξ in prevNode x j..x j, W ξ = 0)
    (hQ_neg : quadForm (lastNode x) W W' < 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (deltaMat (fun i => t * x i)).det = 0 := by
  set L : ℝ := lastNode x
  have hx_pos : ∀ i : Fin n, 0 < x i := fun i =>
    lt_of_lt_of_le hpos (hmono.monotone (show (⟨0, hn⟩ : Fin n) ≤ i from Nat.zero_le i.val))
  have hL_pos : 0 < L := by
    dsimp [L]; unfold lastNode; simp only [show 0 < n by omega, ↓reduceDIte]; exact hx_pos _
  obtain ⟨B, hB⟩ := hW'_bd
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg (W' 0)) (hB 0 ⟨le_rfl, le_of_lt hL_pos⟩)
  have hW'_memLp : MemLp W' 2 (volume.restrict (Set.Ioc 0 L)) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 L)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    exact MemLp.of_bound hW'_meas.aestronglyMeasurable B
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
          rw [Real.norm_eq_abs]; exact hB ξ ⟨le_of_lt hξ.1, hξ.2⟩)
  have hW'_int : IntervalIntegrable (fun ξ => W' ξ ^ 2) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hL_pos)]
    have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 L)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound (hW'_meas.pow_const 2).aestronglyMeasurable (B ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle := hB ξ ⟨le_of_lt hξ.1, hξ.2⟩
    nlinarith [abs_nonneg (W' ξ), sq_abs (W' ξ)]
  have hW_cont : ContinuousOn W (Set.Icc 0 L) := by
    have h1 : IntervalIntegrable W' volume 0 L := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hL_pos)]
      have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 L)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      exact hW'_memLp.integrable one_le_two
    have hprim := intervalIntegral.continuousOn_primitive_interval' (a := (0 : ℝ)) h1
    rw [Set.uIcc_of_le (le_of_lt hL_pos)] at hprim
    exact (hprim ⟨le_rfl, le_of_lt hL_pos⟩).congr fun ξ hξ => hW_int_eq ξ hξ
  have hW_int : IntervalIntegrable (fun ξ => W ξ ^ 2) volume 0 L :=
    (hW_cont.pow 2).intervalIntegrable_of_Icc (le_of_lt hL_pos)
  set I1 : ℝ := ∫ ξ in (0 : ℝ)..L, W' ξ ^ 2
  set I2 : ℝ := ∫ ξ in (0 : ℝ)..L, W ξ ^ 2
  have hQ_eq : quadForm L W W' = I1 - I2 := intervalIntegral.integral_sub hW'_int hW_int
  have hI1_nn : 0 ≤ I1 := intervalIntegral.integral_nonneg (le_of_lt hL_pos) (fun _ _ => sq_nonneg _)
  have hI2_pos : 0 < I2 := by linarith
  -- Rescale domain by s = √((I1 + I2) / (2 * I2)) ∈ (0, 1); Q_{[0, s L]}(W_s) = s⁻¹ I1 - s I2 < 0
  set s : ℝ := Real.sqrt ((I1 + I2) / (2 * I2))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  have hs_sq : s ^ 2 = (I1 + I2) / (2 * I2) := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hs_lt1 : s < 1 := by
    have hlt : (I1 + I2) / (2 * I2) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have := Real.sqrt_lt_sqrt (by positivity) hlt
    simpa using this
  let xs : Fin n → ℝ := fun i => s * x i
  have hxs_pos : 0 < xs ⟨0, hn⟩ := mul_pos hs_pos hpos
  have hxs_mono : StrictMono xs := fun i j hij => mul_lt_mul_of_pos_left (hmono hij) hs_pos
  have hLs : lastNode xs = s * L := by
    dsimp [L]; unfold lastNode; simp [show 0 < n by omega, xs]
  let Ws : ℝ → ℝ := fun ξ => W (ξ / s)
  let Ws' : ℝ → ℝ := fun ξ => s⁻¹ * W' (ξ / s)
  have hVs : InVariationalSpace xs Ws Ws' := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hLs]
      have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 (s * L))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have hmeas_s : Measurable Ws' :=
        measurable_const.mul (hW'_meas.comp (measurable_id.div_const s))
      refine MemLp.of_bound hmeas_s.aestronglyMeasurable (s⁻¹ * B) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
      dsimp only [Ws']
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
      have hdiv_mem : ξ / s ∈ Set.Icc 0 L :=
        ⟨div_nonneg (le_of_lt hξ.1) (le_of_lt hs_pos), (div_le_iff₀ hs_pos).mpr (by linarith [hξ.2])⟩
      exact mul_le_mul_of_nonneg_left (hB (ξ / s) hdiv_mem) (le_of_lt (inv_pos.mpr hs_pos))
    · intro ξ hξ
      rw [hLs] at hξ
      have hdiv_mem : ξ / s ∈ Set.Icc 0 L :=
        ⟨div_nonneg hξ.1 (le_of_lt hs_pos), (div_le_iff₀ hs_pos).mpr (by linarith [hξ.2])⟩
      dsimp [Ws, Ws']
      rw [hW_int_eq (ξ / s) hdiv_mem, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div (f := W') (a := (0 : ℝ)) (b := ξ) (ne_of_gt hs_pos)]
      rw [zero_div, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs_pos), one_mul]
    · intro j
      have hprev : prevNode xs j = s * prevNode x j := by
        unfold prevNode; split_ifs with h0 <;> simp [xs]
      rw [hprev]
      dsimp [Ws, xs]
      rw [intervalIntegral.integral_comp_div (f := W) (a := s * prevNode x j) (b := s * x j) (ne_of_gt hs_pos),
        mul_div_cancel_left₀ _ (ne_of_gt hs_pos), mul_div_cancel_left₀ _ (ne_of_gt hs_pos),
        smul_eq_mul, hW_means j, mul_zero]
  have hQs_neg : quadForm (lastNode xs) Ws Ws' < 0 := by
    rw [hLs]; unfold quadForm
    have h1 : (∫ ξ in (0 : ℝ)..s * L, Ws' ξ ^ 2) = s⁻¹ * I1 := by
      have hfun : (fun ξ => Ws' ξ ^ 2) = fun ξ => (s⁻¹) ^ 2 * W' (ξ / s) ^ 2 := by ext ξ; dsimp [Ws']; ring
      rw [hfun, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div (f := fun u => W' u ^ 2) (a := (0 : ℝ)) (b := s * L) (ne_of_gt hs_pos)]
      rw [zero_div, mul_div_cancel_left₀ _ (ne_of_gt hs_pos), smul_eq_mul]
      dsimp [I1]; field_simp [ne_of_gt hs_pos]
    have h2 : (∫ ξ in (0 : ℝ)..s * L, Ws ξ ^ 2) = s * I2 := by
      dsimp [Ws, I2]
      rw [intervalIntegral.integral_comp_div (f := fun u => W u ^ 2) (a := (0 : ℝ)) (b := s * L) (ne_of_gt hs_pos),
        zero_div, mul_div_cancel_left₀ _ (ne_of_gt hs_pos), smul_eq_mul]
    have hi1 : IntervalIntegrable (fun ξ => Ws' ξ ^ 2) volume 0 (s * L) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt (mul_pos hs_pos hL_pos))]
      have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 (s * L))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have hmeas_s : Measurable Ws' :=
        measurable_const.mul (hW'_meas.comp (measurable_id.div_const s))
      refine Integrable.of_bound (hmeas_s.pow_const 2).aestronglyMeasurable ((s⁻¹ * B) ^ 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hdiv_mem : ξ / s ∈ Set.Icc 0 L :=
        ⟨div_nonneg (le_of_lt hξ.1) (le_of_lt hs_pos), (div_le_iff₀ hs_pos).mpr (by linarith [hξ.2])⟩
      have hbd : |Ws' ξ| ≤ s⁻¹ * B := by
        dsimp only [Ws']; rw [abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
        exact mul_le_mul_of_nonneg_left (hB (ξ / s) hdiv_mem) (le_of_lt (inv_pos.mpr hs_pos))
      nlinarith [abs_nonneg (Ws' ξ), sq_abs (Ws' ξ)]
    have hi2 : IntervalIntegrable (fun ξ => Ws ξ ^ 2) volume 0 (s * L) := by
      have hmaps : Set.MapsTo (fun ξ => ξ / s) (Set.Icc 0 (s * L)) (Set.Icc 0 L) := fun ξ hξ =>
        ⟨div_nonneg hξ.1 (le_of_lt hs_pos), (div_le_iff₀ hs_pos).mpr (by linarith [hξ.2])⟩
      exact ((hW_cont.comp (continuousOn_id.div_const s) hmaps).pow 2).intervalIntegrable_of_Icc
        (le_of_lt (mul_pos hs_pos hL_pos))
    rw [intervalIntegral.integral_sub hi1 hi2, h1, h2]
    have hmul : s * (s⁻¹ * I1 - s * I2) = I1 - s ^ 2 * I2 := by field_simp [ne_of_gt hs_pos]
    have hneg_mul : I1 - s ^ 2 * I2 < 0 := by
      rw [hs_sq]; field_simp [ne_of_gt hI2_pos]; linarith
    nlinarith
  have hWs_nz : ∃ ξ ∈ Set.Icc 0 (lastNode xs), Ws ξ ≠ 0 := by
    by_contra hall; push Not at hall
    have h2 : (∫ ξ in (0 : ℝ)..lastNode xs, Ws ξ ^ 2) = 0 := by
      have hposL : 0 < lastNode xs := by rw [hLs]; exact mul_pos hs_pos hL_pos
      have hc : (∫ ξ in (0 : ℝ)..lastNode xs, Ws ξ ^ 2) = ∫ _ξ in (0 : ℝ)..lastNode xs, (0 : ℝ) :=
        intervalIntegral.integral_congr fun ξ hξ => by
          rw [Set.uIcc_of_le (le_of_lt hposL)] at hξ; rw [hall ξ hξ, zero_pow two_ne_zero]
      exact hc.trans intervalIntegral.integral_zero
    have hI2_zero : s * I2 = 0 := by
      rw [hLs] at h2; dsimp [Ws, I2] at h2 ⊢
      rw [intervalIntegral.integral_comp_div (f := fun u => W u ^ 2) (a := (0 : ℝ)) (b := s * L) (ne_of_gt hs_pos),
        zero_div, mul_div_cancel_left₀ _ (ne_of_gt hs_pos), smul_eq_mul] at h2
      exact h2
    linarith [mul_pos hs_pos hI2_pos]
  -- Apply Part 1b to xs to get u₁ ∈ (0, 1] with det Δ(u₁ * xs) ≤ 0
  have hnot_all : ¬ (∀ u : ℝ, 0 < u → u ≤ 1 → 0 < (deltaMat (fun i => u * xs i)).det) := by
    intro hall
    linarith [(part1_variational_equivalence hn xs hxs_pos hxs_mono).mp hall Ws Ws' hVs hWs_nz]
  push Not at hnot_all
  obtain ⟨u₁, hu₁0, hu₁1, hdet_le⟩ := hnot_all
  have hdet_le' : (deltaMat (fun i => (u₁ * s) * x i)).det ≤ 0 := by
    simpa [xs, mul_assoc] using hdet_le
  obtain ⟨δ, hδ0, _hδ1, hδ_pos⟩ := exists_small_t_det_deltaMat_pos hx_pos hmono
  set t₀ : ℝ := min (δ / 2) ((u₁ * s) / 2)
  have ht₀_pos : 0 < t₀ := lt_min (by positivity) (by positivity)
  have ht₀_lt_δ : t₀ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht₀_lt_us : t₀ < u₁ * s := lt_of_le_of_lt (min_le_right _ _) (by linarith [mul_pos hu₁0 hs_pos])
  have hdet_t₀ : 0 < (deltaMat (fun i => t₀ * x i)).det := hδ_pos t₀ ht₀_pos (le_of_lt ht₀_lt_δ)
  obtain ⟨t, ht_mem, hdet_t⟩ := intermediate_value_Icc' (le_of_lt ht₀_lt_us)
    (continuous_det_deltaMat_scale x).continuousOn ⟨hdet_le', le_of_lt hdet_t₀⟩
  exact ⟨t, lt_of_lt_of_le ht₀_pos ht_mem.1, lt_of_le_of_lt ht_mem.2 (by nlinarith), hdet_t⟩

/-! ### Part 3: Neumann-cosine `n`-dimensional test subspace -/

/-- If `x_n > κ_{n-1}`, then `det Δ(t x) = 0` for some `t ∈ (0, 1]`. -/
public lemma exists_det_eq_zero_of_lastNode_gt_kappaRoot {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hpos : 0 < x ⟨0, hn⟩) (hmono : StrictMono x) (hgt : kappaRoot (n - 1) < lastNode x) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (deltaMat (fun i => t * x i)).det = 0 := by
  set L : ℝ := lastNode x
  have hx_pos : ∀ i : Fin n, 0 < x i := fun i =>
    lt_of_lt_of_le hpos (hmono.monotone (show (⟨0, hn⟩ : Fin n) ≤ i from Nat.zero_le i.val))
  have hL_pos : 0 < L := lt_trans (kappaRoot_pos (n - 1)) hgt
  let ω : Fin n → ℝ := fun m => kappaRoot m.val / L
  let lam : Fin n → ℝ := fun m => (ω m) ^ 2
  have hω_pos : ∀ m : Fin n, 0 < ω m := fun m => div_pos (kappaRoot_pos m.val) hL_pos
  have hω_lt1 : ∀ m : Fin n, ω m < 1 := fun m => by
    dsimp [ω]; rw [div_lt_one hL_pos]
    exact lt_of_le_of_lt (kappaRoot_strictMono.monotone (show m.val ≤ n - 1 by omega)) hgt
  have hlam_lt1 : ∀ m : Fin n, lam m < 1 := fun m => by
    dsimp [lam]; nlinarith [hω_pos m, hω_lt1 m]
  have hlam_inj : Function.Injective lam := by
    intro j k hjk
    have hω_eq : ω j = ω k := by
      have hsq : (ω j - ω k) * (ω j + ω k) = 0 := by dsimp [lam] at hjk; nlinarith
      rcases mul_eq_zero.mp hsq with h1 | h2
      · linarith
      · linarith [hω_pos j, hω_pos k]
    have hkr : kappaRoot j.val = kappaRoot k.val := by
      dsimp [ω] at hω_eq
      exact (div_left_inj' (ne_of_gt hL_pos)).mp hω_eq
    exact Fin.ext (kappaRoot_strictMono.injective hkr)
  -- Basis functions w_m(ξ) = cos(ω_m (L - ξ)) - cos(κ_m) and w'_m(ξ) = ω_m sin(ω_m (L - ξ))
  let w : Fin n → ℝ → ℝ := fun m ξ => Real.cos (ω m * (L - ξ)) - Real.cos (kappaRoot m.val)
  let w' : Fin n → ℝ → ℝ := fun m ξ => ω m * Real.sin (ω m * (L - ξ))
  have hw_cont : ∀ m : Fin n, Continuous (w m) := fun m =>
    (Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id))).sub continuous_const
  have hw'_cont : ∀ m : Fin n, Continuous (w' m) := fun m =>
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  have hw_deriv : ∀ (m : Fin n) (ξ : ℝ), HasDerivAt (w m) (w' m ξ) ξ := by
    intro m ξ
    have harg : HasDerivAt (fun s : ℝ => ω m * (L - s)) (ω m * (0 - 1)) ξ :=
      ((hasDerivAt_const ξ L).fun_sub (hasDerivAt_id ξ)).const_mul (ω m)
    have h1 := ((Real.hasDerivAt_cos (ω m * (L - ξ))).comp ξ harg).sub_const (Real.cos (kappaRoot m.val))
    convert h1 using 1; dsimp [w']; ring
  have hw'_deriv : ∀ (m : Fin n) (ξ : ℝ),
      HasDerivAt (w' m) (-(lam m) * (w m ξ + Real.cos (kappaRoot m.val))) ξ := by
    intro m ξ
    have harg : HasDerivAt (fun s : ℝ => ω m * (L - s)) (ω m * (0 - 1)) ξ :=
      ((hasDerivAt_const ξ L).fun_sub (hasDerivAt_id ξ)).const_mul (ω m)
    have h1 := ((Real.hasDerivAt_sin (ω m * (L - ξ))).comp ξ harg).const_mul (ω m)
    convert h1 using 1; dsimp [lam, w]; ring
  have hw_zero : ∀ m : Fin n, w m 0 = 0 := fun m => by
    dsimp [w, ω]; rw [sub_zero, div_mul_cancel₀ _ (ne_of_gt hL_pos), sub_self]
  have hw'_L : ∀ m : Fin n, w' m L = 0 := fun m => by
    dsimp [w']; rw [sub_self, mul_zero, Real.sin_zero, mul_zero]
  have hw_int0 : ∀ m : Fin n, ∫ ξ in (0 : ℝ)..L, w m ξ = 0 := by
    intro m
    let F : ℝ → ℝ := fun ξ => -(ω m)⁻¹ * Real.sin (ω m * (L - ξ)) - ξ * Real.cos (kappaRoot m.val)
    have hF_deriv : ∀ ξ : ℝ, HasDerivAt F (w m ξ) ξ := fun ξ => by
      have harg : HasDerivAt (fun s : ℝ => ω m * (L - s)) (ω m * (0 - 1)) ξ :=
        ((hasDerivAt_const ξ L).fun_sub (hasDerivAt_id ξ)).const_mul (ω m)
      have h1 := ((Real.hasDerivAt_sin (ω m * (L - ξ))).comp ξ harg).const_mul (-(ω m)⁻¹)
      have h2 := (hasDerivAt_id ξ).mul_const (Real.cos (kappaRoot m.val))
      convert h1.fun_sub h2 using 1
      dsimp [w]; field_simp [ne_of_gt (hω_pos m)]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := L)
      (fun ξ _ => hF_deriv ξ) ((hw_cont m).intervalIntegrable 0 L)
    rw [hftc]
    dsimp [F]
    rw [sub_self, mul_zero, Real.sin_zero, mul_zero, sub_zero, zero_mul, sub_zero,
      show ω m * L = kappaRoot m.val from div_mul_cancel₀ _ (ne_of_gt hL_pos)]
    have hD := Delta1_kappaRoot m.val
    unfold Delta1 at hD
    dsimp [ω]
    have hLne : L ≠ 0 := ne_of_gt hL_pos
    have hkne : kappaRoot m.val ≠ 0 := ne_of_gt (kappaRoot_pos m.val)
    field_simp [hLne, hkne]
    nlinarith [hD]
  -- Integration by parts: ∫_0^L w'_j w'_k = lam_j ∫_0^L w_j w_k
  have hibp : ∀ j k : Fin n,
      (∫ ξ in (0 : ℝ)..L, w' j ξ * w' k ξ) = lam j * (∫ ξ in (0 : ℝ)..L, w j ξ * w k ξ) := by
    intro j k
    have hprod_deriv : ∀ ξ : ℝ, HasDerivAt (fun s => w' j s * w k s)
        (-(lam j) * (w j ξ * w k ξ) - lam j * Real.cos (kappaRoot j.val) * w k ξ + w' j ξ * w' k ξ) ξ := fun ξ => by
      have h1 := (hw'_deriv j ξ).fun_mul (hw_deriv k ξ)
      convert h1 using 1; ring
    have hint1 : IntervalIntegrable (fun ξ => -(lam j) * (w j ξ * w k ξ)) volume 0 L :=
      (continuous_const.mul ((hw_cont j).mul (hw_cont k))).intervalIntegrable 0 L
    have hint2 : IntervalIntegrable (fun ξ => lam j * Real.cos (kappaRoot j.val) * w k ξ) volume 0 L :=
      (continuous_const.mul (hw_cont k)).intervalIntegrable 0 L
    have hint3 : IntervalIntegrable (fun ξ => w' j ξ * w' k ξ) volume 0 L :=
      ((hw'_cont j).mul (hw'_cont k)).intervalIntegrable 0 L
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := L)
      (fun ξ _ => hprod_deriv ξ) ((hint1.sub hint2).add hint3)
    rw [hw'_L j, zero_mul, hw_zero k, mul_zero, sub_self,
      intervalIntegral.integral_add (hint1.sub hint2) hint3,
      intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hw_int0 k, mul_zero, sub_zero] at hftc
    linarith
  -- Orthogonality for j ≠ k
  have horth_w : ∀ j k : Fin n, j ≠ k → ∫ ξ in (0 : ℝ)..L, w j ξ * w k ξ = 0 := by
    intro j k hjk
    have h1 := hibp j k
    have h2 := hibp k j
    have hsym1 : (∫ ξ in (0 : ℝ)..L, w' j ξ * w' k ξ) = ∫ ξ in (0 : ℝ)..L, w' k ξ * w' j ξ :=
      intervalIntegral.integral_congr fun ξ _ => mul_comm _ _
    have hsym2 : (∫ ξ in (0 : ℝ)..L, w j ξ * w k ξ) = ∫ ξ in (0 : ℝ)..L, w k ξ * w j ξ :=
      intervalIntegral.integral_congr fun ξ _ => mul_comm _ _
    have hmul : (lam j - lam k) * (∫ ξ in (0 : ℝ)..L, w j ξ * w k ξ) = 0 := by
      rw [hsym1, h2, ← hsym2] at h1
      linarith
    have hne : lam j - lam k ≠ 0 := sub_ne_zero.mpr (fun e => hjk (hlam_inj e))
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have horth_w' : ∀ j k : Fin n, j ≠ k → ∫ ξ in (0 : ℝ)..L, w' j ξ * w' k ξ = 0 := by
    intro j k hjk
    rw [hibp j k, horth_w j k hjk, mul_zero]
  -- Positivity of ∫_0^L (w m ξ)^2
  have hw_sq_pos : ∀ m : Fin n, 0 < ∫ ξ in (0 : ℝ)..L, w m ξ ^ 2 := by
    intro m
    have hcos_ne1 : Real.cos (kappaRoot m.val) ≠ 1 := by
      intro h1
      have hsc := Real.sin_sq_add_cos_sq (kappaRoot m.val)
      have hsin0 : Real.sin (kappaRoot m.val) = 0 := by nlinarith
      have hD := Delta1_kappaRoot m.val
      unfold Delta1 at hD
      rw [hsin0, h1, mul_one] at hD
      linarith [kappaRoot_pos m.val]
    have hwL_ne : w m L ≠ 0 := by
      dsimp [w]; rw [sub_self, mul_zero, Real.cos_zero]
      exact sub_ne_zero.mpr hcos_ne1.symm
    exact intervalIntegral.integral_pos hL_pos ((hw_cont m).pow 2).continuousOn
      (fun ξ _ => sq_nonneg _) ⟨L, ⟨le_of_lt hL_pos, le_rfl⟩, sq_pos_of_ne_zero hwL_ne⟩
  -- Find nontrivial c : Fin n → ℝ satisfying the n - 1 linear constraints ∫_0^{x_r} (∑ c_m w_m) = 0
  let Φ : (Fin n → ℝ) →ₗ[ℝ] (Fin (n - 1) → ℝ) :=
    { toFun := fun c r => ∑ m : Fin n, c m * ∫ ξ in (0 : ℝ)..x ⟨r.val, by omega⟩, w m ξ
      map_add' := fun c₁ c₂ => by ext r; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by ext r; simp [Finset.mul_sum, mul_assoc] }
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
    intro hbot
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hbot, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
    have hle : Module.finrank ℝ (LinearMap.range Φ) ≤ n - 1 := by
      calc Module.finrank ℝ (LinearMap.range Φ)
          ≤ Module.finrank ℝ (Fin (n - 1) → ℝ) := Submodule.finrank_le _
        _ = n - 1 := Module.finrank_fin_fun ℝ
    omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  rw [LinearMap.mem_ker] at hc_ker
  let W : ℝ → ℝ := fun ξ => ∑ m : Fin n, c m * w m ξ
  let W' : ℝ → ℝ := fun ξ => ∑ m : Fin n, c m * w' m ξ
  have hW_cont : Continuous W := continuous_finsetSum _ fun m _ => continuous_const.mul (hw_cont m)
  have hW'_cont : Continuous W' := continuous_finsetSum _ fun m _ => continuous_const.mul (hw'_cont m)
  have hW_int_node : ∀ j : Fin n, ∫ ξ in (0 : ℝ)..x j, W ξ = 0 := by
    intro j
    dsimp only [W]
    have hi : ∀ m ∈ (Finset.univ : Finset (Fin n)), IntervalIntegrable (fun ξ => c m * w m ξ) volume 0 (x j) :=
      fun m _ => (continuous_const.mul (hw_cont m)).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum hi]
    simp_rw [intervalIntegral.integral_const_mul]
    by_cases hj : j.val < n - 1
    · exact congrFun hc_ker ⟨j.val, hj⟩
    · have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hxL : x j = L := by rw [hjeq]; dsimp [L]; unfold lastNode; simp [show 0 < n by omega]
      rw [hxL]
      exact Finset.sum_eq_zero fun m _ => by rw [hw_int0 m, mul_zero]
  have hV : InVariationalSpace x W W' := by
    refine ⟨?_, ?_, ?_⟩
    · have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 L)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hW'_cont.continuousOn
      exact MemLp.of_bound hW'_cont.aestronglyMeasurable B
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
            exact hB ξ ⟨le_of_lt hξ.1, hξ.2⟩)
    · intro ξ _
      have hderiv : ∀ s : ℝ, HasDerivAt W (W' s) s := fun s =>
        HasDerivAt.fun_sum (u := Finset.univ) fun m _ => (hw_deriv m s).const_mul (c m)
      have hW0 : W 0 = 0 := Finset.sum_eq_zero fun m _ => by rw [hw_zero m, mul_zero]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := ξ)
        (fun s _ => hderiv s) (hW'_cont.intervalIntegrable 0 ξ)
      linarith
    · intro j
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hW_cont.intervalIntegrable (μ := volume) 0 (prevNode x j))
        (hW_cont.intervalIntegrable (μ := volume) (prevNode x j) (x j))
      have hprev0 : ∫ ξ in (0 : ℝ)..prevNode x j, W ξ = 0 := by
        unfold prevNode; split_ifs with h0
        · exact hW_int_node _
        · exact intervalIntegral.integral_same
      rw [hW_int_node j, hprev0, zero_add] at h1
      exact h1
  -- Expand ∫_0^L W'^2 and ∫_0^L W^2 using orthogonality
  have hW_sq_eq : (∫ ξ in (0 : ℝ)..L, W ξ ^ 2) = ∑ m : Fin n, c m ^ 2 * ∫ ξ in (0 : ℝ)..L, w m ξ ^ 2 := by
    have hfun : (fun ξ => W ξ ^ 2) = fun ξ => ∑ j : Fin n, ∑ k : Fin n, (c j * c k) * (w j ξ * w k ξ) := by
      ext ξ; dsimp [W]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have hi_outer : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        IntervalIntegrable (fun ξ => ∑ k : Fin n, (c j * c k) * (w j ξ * w k ξ)) volume 0 L :=
      fun j _ => (continuous_finsetSum _ fun k _ => continuous_const.mul ((hw_cont j).mul (hw_cont k))).intervalIntegrable 0 L
    rw [hfun, intervalIntegral.integral_finsetSum hi_outer]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi_inner : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        IntervalIntegrable (fun ξ => (c j * c k) * (w j ξ * w k ξ)) volume 0 L :=
      fun k _ => (continuous_const.mul ((hw_cont j).mul (hw_cont k))).intervalIntegrable 0 L
    rw [intervalIntegral.integral_finsetSum hi_inner]
    rw [Finset.sum_eq_single j]
    · rw [intervalIntegral.integral_const_mul, sq]
      congr 1; exact intervalIntegral.integral_congr fun ξ _ => (sq (w j ξ)).symm
    · intro k _ hkj
      rw [intervalIntegral.integral_const_mul, horth_w j k hkj.symm, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hW'_sq_eq : (∫ ξ in (0 : ℝ)..L, W' ξ ^ 2) =
      ∑ m : Fin n, c m ^ 2 * lam m * ∫ ξ in (0 : ℝ)..L, w m ξ ^ 2 := by
    have hfun : (fun ξ => W' ξ ^ 2) = fun ξ => ∑ j : Fin n, ∑ k : Fin n, (c j * c k) * (w' j ξ * w' k ξ) := by
      ext ξ; dsimp [W']; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have hi_outer : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        IntervalIntegrable (fun ξ => ∑ k : Fin n, (c j * c k) * (w' j ξ * w' k ξ)) volume 0 L :=
      fun j _ => (continuous_finsetSum _ fun k _ => continuous_const.mul ((hw'_cont j).mul (hw'_cont k))).intervalIntegrable 0 L
    rw [hfun, intervalIntegral.integral_finsetSum hi_outer]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi_inner : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        IntervalIntegrable (fun ξ => (c j * c k) * (w' j ξ * w' k ξ)) volume 0 L :=
      fun k _ => (continuous_const.mul ((hw'_cont j).mul (hw'_cont k))).intervalIntegrable 0 L
    rw [intervalIntegral.integral_finsetSum hi_inner]
    rw [Finset.sum_eq_single j]
    · rw [intervalIntegral.integral_const_mul, hibp j j, sq]
      have hsq_eq : (∫ ξ in (0 : ℝ)..L, w j ξ * w j ξ) = ∫ ξ in (0 : ℝ)..L, w j ξ ^ 2 :=
        intervalIntegral.integral_congr fun ξ _ => (sq (w j ξ)).symm
      rw [hsq_eq]; ring
    · intro k _ hkj
      rw [intervalIntegral.integral_const_mul, horth_w' j k hkj.symm, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  obtain ⟨m₀, hm₀⟩ : ∃ m : Fin n, c m ≠ 0 := by
    by_contra hall; push Not at hall; exact hc_ne (funext hall)
  have hW_sq_pos : 0 < ∫ ξ in (0 : ℝ)..L, W ξ ^ 2 := by
    rw [hW_sq_eq]
    have hm₀_pos : 0 < c m₀ ^ 2 * ∫ ξ in (0 : ℝ)..L, w m₀ ξ ^ 2 :=
      mul_pos (sq_pos_of_ne_zero hm₀) (hw_sq_pos m₀)
    have hrest : 0 ≤ ∑ m ∈ Finset.univ.erase m₀, c m ^ 2 * ∫ ξ in (0 : ℝ)..L, w m ξ ^ 2 :=
      Finset.sum_nonneg fun m _ => mul_nonneg (sq_nonneg _) (le_of_lt (hw_sq_pos m))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₀)]
    linarith
  have hW_nz : ∃ ξ ∈ Set.Icc 0 L, W ξ ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : (∫ ξ in (0 : ℝ)..L, W ξ ^ 2) = 0 := by
      have hc : (∫ ξ in (0 : ℝ)..L, W ξ ^ 2) = ∫ _ξ in (0 : ℝ)..L, (0 : ℝ) :=
        intervalIntegral.integral_congr fun ξ hξ => by
          rw [Set.uIcc_of_le (le_of_lt hL_pos)] at hξ; rw [hall ξ hξ, zero_pow two_ne_zero]
      exact hc.trans intervalIntegral.integral_zero
    linarith
  have hQ_neg : quadForm L W W' < 0 := by
    unfold quadForm
    have hiW' : IntervalIntegrable (fun ξ => W' ξ ^ 2) volume 0 L :=
      (hW'_cont.pow 2).intervalIntegrable 0 L
    have hiW : IntervalIntegrable (fun ξ => W ξ ^ 2) volume 0 L :=
      (hW_cont.pow 2).intervalIntegrable 0 L
    rw [intervalIntegral.integral_sub hiW' hiW, hW'_sq_eq, hW_sq_eq, ← Finset.sum_sub_distrib]
    have hrewrite : ∀ m : Fin n,
        c m ^ 2 * lam m * (∫ ξ in (0 : ℝ)..L, w m ξ ^ 2) - c m ^ 2 * (∫ ξ in (0 : ℝ)..L, w m ξ ^ 2) =
        c m ^ 2 * (lam m - 1) * (∫ ξ in (0 : ℝ)..L, w m ξ ^ 2) := fun m => by ring
    simp_rw [hrewrite]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₀)]
    have hm₀_neg : c m₀ ^ 2 * (lam m₀ - 1) * (∫ ξ in (0 : ℝ)..L, w m₀ ξ ^ 2) < 0 := by
      have h1 : 0 < c m₀ ^ 2 := sq_pos_of_ne_zero hm₀
      have h2 : lam m₀ - 1 < 0 := by linarith [hlam_lt1 m₀]
      have h3 : 0 < ∫ ξ in (0 : ℝ)..L, w m₀ ξ ^ 2 := hw_sq_pos m₀
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) h3
    have hrest_np : ∑ m ∈ Finset.univ.erase m₀, c m ^ 2 * (lam m - 1) * (∫ ξ in (0 : ℝ)..L, w m ξ ^ 2) ≤ 0 :=
      Finset.sum_nonpos fun m _ => by
        have h1 : 0 ≤ c m ^ 2 := sq_nonneg _
        have h2 : lam m - 1 ≤ 0 := by linarith [hlam_lt1 m]
        have h3 : 0 ≤ ∫ ξ in (0 : ℝ)..L, w m ξ ^ 2 := le_of_lt (hw_sq_pos m)
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1 h2) h3
    linarith
  -- Apply Part 1b to get t₁ ∈ (0, 1] with det Δ(t₁ x) ≤ 0, then G0 + IVT gives t ∈ (0, 1] with det = 0
  have hnot_all : ¬ (∀ t : ℝ, 0 < t → t ≤ 1 → 0 < (deltaMat (fun i => t * x i)).det) := by
    intro hall
    have hposQ := (part1_variational_equivalence hn x hpos hmono).mp hall W W' hV hW_nz
    linarith
  push Not at hnot_all
  obtain ⟨t₁, ht₁0, ht₁1, hdet_le⟩ := hnot_all
  obtain ⟨δ, hδ0, _hδ1, hδ_pos⟩ := exists_small_t_det_deltaMat_pos hx_pos hmono
  set t₀ : ℝ := min (δ / 2) (t₁ / 2)
  have ht₀_pos : 0 < t₀ := lt_min (by positivity) (by positivity)
  have ht₀_lt_δ : t₀ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht₀_lt_t₁ : t₀ < t₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hdet_t₀ : 0 < (deltaMat (fun i => t₀ * x i)).det := hδ_pos t₀ ht₀_pos (le_of_lt ht₀_lt_δ)
  obtain ⟨t, ht_mem, hdet_t⟩ := intermediate_value_Icc' (le_of_lt ht₀_lt_t₁)
    (continuous_det_deltaMat_scale x).continuousOn ⟨hdet_le, le_of_lt hdet_t₀⟩
  exact ⟨t, lt_of_lt_of_le ht₀_pos ht_mem.1, le_trans ht_mem.2 ht₁1, hdet_t⟩

private lemma kappaCritStrict_le_kappaRoot_of_isInterior {n : ℕ} (hn : 1 ≤ n)
    {α β : Fin n → ℝ} (hint : IsInterior α β) :
    kappaCritStrict α β ≤ kappaRoot (n - 1) := by
  by_contra hgt
  push Not at hgt
  set κ : ℝ := (kappaRoot (n - 1) + kappaCritStrict α β) / 2
  have hκ_gt : kappaRoot (n - 1) < κ := by dsimp [κ]; linarith
  have hκ_lt : κ < kappaCritStrict α β := by dsimp [κ]; linarith
  have hκ_pos : 0 < κ := lt_trans (kappaRoot_pos (n - 1)) hκ_gt
  let x : Fin n → ℝ := fun i => κ * α i
  have hx_pos : 0 < x ⟨0, hn⟩ := mul_pos hκ_pos (hint.2.1 ⟨0, hn⟩).1
  have hx_mono : StrictMono x := fun i j hij => mul_lt_mul_of_pos_left (hint.1 hij) hκ_pos
  have hx_L : lastNode x = κ := by
    unfold lastNode; simp only [show 0 < n by omega, ↓reduceDIte, x]
    have h1 := (hint.2.2.1 ⟨n - 1, by omega⟩ (by simp; omega)).1
    rw [h1, mul_one]
  obtain ⟨t, ht0, ht1, hdet0⟩ := exists_det_eq_zero_of_lastNode_gt_kappaRoot hn hx_pos hx_mono (hx_L.symm ▸ hκ_gt)
  have hdetM : (influenceMat α β (t * κ)).det = 0 := by
    unfold influenceMat
    rw [Matrix.det_mul, show (fun i => (t * κ) * α i) = (fun i => t * x i) by ext i; dsimp [x]; ring,
      hdet0, zero_mul]
  have hnot := not_isStableMatrix_of_det_eq_zero hn hdetM
  have hle := kappaCritStrict_le_of_not_stable (mul_pos ht0 hκ_pos) hnot
  have htk_le : t * κ ≤ κ := by nlinarith
  linarith

private lemma boundary_gap_bound {n : ℕ} (hn : 2 ≤ n) {α β : Fin n → ℝ}
    (hadm : IsAdmissible α β) (hbdy : ¬ IsInterior α β) :
    kappaCritActive α β < ((n : ℝ) - 1 / 2) * Real.pi ∧
    ((n : ℝ) - 1 / 2) * Real.pi < kappa0 + ((n : ℝ) - 1) * Real.pi ∧
    kappaCritStrict α β = 0 ∧
    kappaCritActive α β < kappaRoot (n - 1) := by
  obtain ⟨m, αr, βr, s, hm1, hmn, hred, _, _, hact, hstr⟩ :=
    degenerate_boundary_reduction hn α β hadm hbdy
  have hle_m : kappaCritStrict αr βr ≤ kappaRoot (m - 1) :=
    kappaCritStrict_le_kappaRoot_of_isInterior hm1 hred.1
  have hkm_lt : kappaRoot (m - 1) < ((n : ℝ) - 1 / 2) * Real.pi := by
    have h1 := (kappaRoot_mem_Ioo (m - 1)).2
    have hm_le : (m : ℝ) ≤ (n : ℝ) - 1 := by
      have : m + 1 ≤ n := hmn
      have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm1, Nat.cast_one]
    rw [hm1_eq] at h1
    nlinarith [Real.pi_pos]
  have hmid_lt : ((n : ℝ) - 1 / 2) * Real.pi < kappa0 + ((n : ℝ) - 1) * Real.pi := by
    nlinarith [kappa0_gt_pi, Real.pi_pos]
  have hkm_lt_kn : kappaRoot (m - 1) < kappaRoot (n - 1) :=
    kappaRoot_strictMono (by omega)
  exact ⟨lt_of_le_of_lt (hact.symm ▸ hle_m) hkm_lt, hmid_lt, hstr,
    lt_of_le_of_lt (hact.symm ▸ hle_m) hkm_lt_kn⟩

private lemma bddAbove_interior_set (n : ℕ) (hn : 1 ≤ n) :
    BddAbove {c : ℝ | ∃ α β : Fin n → ℝ, IsInterior α β ∧ c = kappaCritStrict α β} := by
  refine ⟨kappaRoot (n - 1), ?_⟩
  rintro c ⟨α, β, hint, rfl⟩
  exact kappaCritStrict_le_kappaRoot_of_isInterior hn hint

private lemma bddAbove_strict_set (n : ℕ) (hn : 1 ≤ n) :
    BddAbove {c : ℝ | ∃ α β : Fin n → ℝ, IsAdmissible α β ∧ c = kappaCritStrict α β} := by
  refine ⟨kappaRoot (n - 1), ?_⟩
  rintro c ⟨α, β, hadm, rfl⟩
  by_cases hint : IsInterior α β
  · exact kappaCritStrict_le_kappaRoot_of_isInterior hn hint
  · have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      subst hn1; exact hint (isInterior_of_isAdmissible_fin1 hadm)
    obtain ⟨_, _, hstr, _⟩ := boundary_gap_bound hn2 hadm hint
    rw [hstr]; exact le_of_lt (kappaRoot_pos (n - 1))

private lemma bddAbove_active_set (n : ℕ) (hn : 1 ≤ n) :
    BddAbove {c : ℝ | ∃ α β : Fin n → ℝ, IsAdmissible α β ∧ c = kappaCritActive α β} := by
  refine ⟨kappaRoot (n - 1), ?_⟩
  rintro c ⟨α, β, hadm, rfl⟩
  by_cases hint : IsInterior α β
  · rw [kappaCritActive_eq_kappaCritStrict_of_isInterior hn hint]
    exact kappaCritStrict_le_kappaRoot_of_isInterior hn hint
  · have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      subst hn1; exact hint (isInterior_of_isAdmissible_fin1 hadm)
    obtain ⟨_, _, _, hlt⟩ := boundary_gap_bound hn2 hadm hint
    exact le_of_lt hlt

private lemma kappaStarInterior_ge_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    kappa0 + ((n : ℝ) - 1) * Real.pi ≤ kappaStarInterior n := by
  by_cases hn1 : n = 1
  · subst hn1
    have hint : IsInterior (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => Real.pi / 4) := by
      refine ⟨fun i j hij => absurd (Subsingleton.elim i j ▸ hij) (lt_irrefl _),
        fun _ => ⟨zero_lt_one, le_rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun i hi => by omega⟩
    have hcrit := kappaCritStrict_fin1 _ _ hint
    have hle : kappaCritStrict (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => Real.pi / 4) ≤ kappaStarInterior 1 :=
      le_csSup (bddAbove_interior_set 1 le_rfl) ⟨_, _, hint, rfl⟩
    simp only [Nat.cast_one, sub_self, zero_mul, add_zero]
    linarith
  · have hn2 : 2 ≤ n := by omega
    set κbar : ℝ := kappa0 + ((n : ℝ) - 1) * Real.pi
    have hκbar_pos : 0 < κbar := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [kappa0_pos, Real.pi_pos]
    -- For every η ∈ (0, κbar), κbar - η ≤ kappaStarInterior n
    by_contra hlt
    push Not at hlt
    set η : ℝ := min ((κbar - kappaStarInterior n) / 2) (κbar / 2)
    have hη0 : 0 < η := lt_min (by linarith) (by positivity)
    have hη_lt : η < κbar := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    obtain ⟨ε₀, hε₀, hseq⟩ := fixed_site_hierarchical_sequence hn2 η hη0 hη_lt
    obtain ⟨hint, hstab⟩ := hseq (ε₀ / 2) (by positivity) (by linarith)
    set β : Fin n → ℝ := fun i => Real.arctan (((ε₀ / 2) ^ (n - 1 - i.val))⁻¹)
    have hbdd_t : BddAbove {t : ℝ | 0 ≤ t ∧ ∀ κ : ℝ, 0 < κ → κ < t → IsStableMatrix (influenceMat (alphaStar n) β κ)} := by
      -- Bounded above by kappaRoot (n - 1) + 1 via determinant zero at some positive load ≤ κ
      refine ⟨kappaRoot (n - 1) + 1, ?_⟩
      intro t ht
      by_contra hgt
      push Not at hgt
      -- For κ = kappaRoot (n - 1) + 1/2 < t, exists_det_eq_zero_of_lastNode_gt_kappaRoot gives
      -- determinant failure at some positive load s * κ ≤ κ < t (with 0 < s ≤ 1).
      set κ : ℝ := kappaRoot (n - 1) + 1 / 2
      have hκ_pos : 0 < κ := by dsimp [κ]; linarith [kappaRoot_pos (n - 1)]
      have hκ_gt : kappaRoot (n - 1) < κ := by dsimp [κ]; linarith
      let x : Fin n → ℝ := fun i => κ * alphaStar n i
      have hx_L : lastNode x = κ := by
        unfold lastNode; simp only [show 0 < n by omega, ↓reduceDIte, x]
        rw [alphaStar_last (by simp; omega), mul_one]
      obtain ⟨s, hs0, hs1, hdet0⟩ := exists_det_eq_zero_of_lastNode_gt_kappaRoot hn
        (mul_pos hκ_pos (hint.2.1 ⟨0, hn⟩).1) (fun i j hij => mul_lt_mul_of_pos_left (hint.1 hij) hκ_pos)
        (hx_L.symm ▸ hκ_gt)
      have hsk_pos : 0 < s * κ := mul_pos hs0 hκ_pos
      have hsk_lt : s * κ < t := by
        have hle1 : s * κ ≤ 1 * κ := mul_le_mul_of_nonneg_right hs1 (le_of_lt hκ_pos)
        dsimp [κ] at *
        linarith
      have hst := ht.2 (s * κ) hsk_pos hsk_lt
      have hdetM : (influenceMat (alphaStar n) β (s * κ)).det = 0 := by
        unfold influenceMat
        rw [Matrix.det_mul, show (fun i => (s * κ) * alphaStar n i) = (fun i => s * x i) by ext i; dsimp [x]; ring,
          hdet0, zero_mul]
      exact not_isStableMatrix_of_det_eq_zero hn hdetM hst
    have hge_crit : κbar - η ≤ kappaCritStrict (alphaStar n) β :=
      kappaCritStrict_ge_of_stable (by linarith) (fun κ hκ0 hκlt => (hstab κ hκ0 (le_of_lt hκlt)).1) hbdd_t
    have hle_sup : kappaCritStrict (alphaStar n) β ≤ kappaStarInterior n :=
      le_csSup (bddAbove_interior_set n hn) ⟨alphaStar n, β, hint, rfl⟩
    have hη_le : η ≤ (κbar - kappaStarInterior n) / 2 := min_le_left _ _
    linarith

/-! ### Public Main Theorems: T3, T2a, T2b -/

@[expose] public section

/-- **Theorem T3 (`part3_universal_upper_bound_and_sandwich`).** -/
theorem part3_universal_upper_bound_and_sandwich {n : ℕ} (hn : 1 ≤ n) :
    (∀ α β : Fin n → ℝ, IsAdmissible α β →
      kappaCritStrict α β ≤ kappaRoot (n - 1) ∧ kappaCritActive α β ≤ kappaRoot (n - 1)) ∧
    (2 ≤ n → ∀ α β : Fin n → ℝ, IsAdmissible α β → ¬ IsInterior α β →
      kappaCritActive α β < ((n : ℝ) - 1 / 2) * Real.pi ∧
      ((n : ℝ) - 1 / 2) * Real.pi < kappa0 + ((n : ℝ) - 1) * Real.pi) ∧
    (kappaStarActive n = kappaStarInterior n ∧ kappaStarStrict n = kappaStarInterior n) ∧
    (kappa0 + ((n : ℝ) - 1) * Real.pi ≤ kappaStarActive n ∧
      kappaStarActive n ≤ kappaRoot (n - 1) ∧
      kappaRoot (n - 1) < ((n : ℝ) + 1 / 2) * Real.pi ∧
      3 * Real.pi / 2 - kappa0 < 219 / 1000) := by
  have h1 : ∀ α β : Fin n → ℝ, IsAdmissible α β →
      kappaCritStrict α β ≤ kappaRoot (n - 1) ∧ kappaCritActive α β ≤ kappaRoot (n - 1) := by
    intro α β hadm
    by_cases hint : IsInterior α β
    · have hle := kappaCritStrict_le_kappaRoot_of_isInterior hn hint
      rw [kappaCritActive_eq_kappaCritStrict_of_isInterior hn hint]
      exact ⟨hle, hle⟩
    · have hn2 : 2 ≤ n := by
        by_contra hlt
        have hn1 : n = 1 := by omega
        subst hn1
        exact hint (isInterior_of_isAdmissible_fin1 hadm)
      obtain ⟨_, _, hstr, hact_lt⟩ := boundary_gap_bound hn2 hadm hint
      exact ⟨by rw [hstr]; exact le_of_lt (kappaRoot_pos (n - 1)), le_of_lt hact_lt⟩
  have h2 : 2 ≤ n → ∀ α β : Fin n → ℝ, IsAdmissible α β → ¬ IsInterior α β →
      kappaCritActive α β < ((n : ℝ) - 1 / 2) * Real.pi ∧
      ((n : ℝ) - 1 / 2) * Real.pi < kappa0 + ((n : ℝ) - 1) * Real.pi := by
    intro hn2 α β hadm hbdy
    obtain ⟨ha, hb, _, _⟩ := boundary_gap_bound hn2 hadm hbdy
    exact ⟨ha, hb⟩
  have hlb : kappa0 + ((n : ℝ) - 1) * Real.pi ≤ kappaStarInterior n :=
    kappaStarInterior_ge_lower_bound hn
  have hne_int : ({c : ℝ | ∃ α β : Fin n → ℝ, IsInterior α β ∧ c = kappaCritStrict α β}).Nonempty := by
    refine ⟨kappaCritStrict (alphaStar n) (fun _ => Real.pi / 4), alphaStar n, fun _ => Real.pi / 4, ?_, rfl⟩
    refine ⟨alphaStar_strictMono hn, fun i => ⟨alphaStar_pos hn i, alphaStar_le_one hn i⟩,
      fun i hi => ⟨alphaStar_last hi, rfl⟩,
      fun _ _ => ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  have h3_act : kappaStarActive n = kappaStarInterior n := by
    apply le_antisymm
    · unfold kappaStarActive
      apply csSup_le
      · obtain ⟨c, α, β, hint, rfl⟩ := hne_int
        exact ⟨kappaCritActive α β, α, β, ⟨hint.1.monotone, fun i => ⟨le_of_lt (hint.2.1 i).1, (hint.2.1 i).2⟩,
          hint.2.2.1, fun i hi => ⟨le_of_lt (hint.2.2.2 i hi).1, (hint.2.2.2 i hi).2⟩⟩, rfl⟩
      · rintro c ⟨α, β, hadm, rfl⟩
        by_cases hint : IsInterior α β
        · rw [kappaCritActive_eq_kappaCritStrict_of_isInterior hn hint]
          exact le_csSup (bddAbove_interior_set n hn) ⟨α, β, hint, rfl⟩
        · have hn2 : 2 ≤ n := by
            by_contra hlt
            have hn1 : n = 1 := by omega
            subst hn1
            exact hint (isInterior_of_isAdmissible_fin1 hadm)
          obtain ⟨ha, hb, _, _⟩ := boundary_gap_bound hn2 hadm hint
          linarith
    · unfold kappaStarInterior
      apply csSup_le hne_int
      rintro c ⟨α, β, hint, rfl⟩
      have hadm : IsAdmissible α β :=
        ⟨hint.1.monotone, fun i => ⟨le_of_lt (hint.2.1 i).1, (hint.2.1 i).2⟩,
          hint.2.2.1, fun i hi => ⟨le_of_lt (hint.2.2.2 i hi).1, (hint.2.2.2 i hi).2⟩⟩
      rw [← kappaCritActive_eq_kappaCritStrict_of_isInterior hn hint]
      exact le_csSup (bddAbove_active_set n hn) ⟨α, β, hadm, rfl⟩
  have h3_str : kappaStarStrict n = kappaStarInterior n := by
    apply le_antisymm
    · unfold kappaStarStrict
      apply csSup_le
      · obtain ⟨_, α, β, hint, rfl⟩ := hne_int
        exact ⟨kappaCritStrict α β, α, β, ⟨hint.1.monotone, fun i => ⟨le_of_lt (hint.2.1 i).1, (hint.2.1 i).2⟩,
          hint.2.2.1, fun i hi => ⟨le_of_lt (hint.2.2.2 i hi).1, (hint.2.2.2 i hi).2⟩⟩, rfl⟩
      · rintro c ⟨α, β, hadm, rfl⟩
        by_cases hint : IsInterior α β
        · exact le_csSup (bddAbove_interior_set n hn) ⟨α, β, hint, rfl⟩
        · have hn2 : 2 ≤ n := by
            by_contra hlt
            have hn1 : n = 1 := by omega
            subst hn1
            exact hint (isInterior_of_isAdmissible_fin1 hadm)
          obtain ⟨_, _, hstr, _⟩ := boundary_gap_bound hn2 hadm hint
          have hκbar_nn : 0 ≤ kappa0 + ((n : ℝ) - 1) * Real.pi := by
            have h1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            nlinarith [kappa0_pos, Real.pi_pos]
          rw [hstr]; linarith
    · unfold kappaStarInterior
      apply csSup_le hne_int
      rintro c ⟨α, β, hint, rfl⟩
      have hadm : IsAdmissible α β :=
        ⟨hint.1.monotone, fun i => ⟨le_of_lt (hint.2.1 i).1, (hint.2.1 i).2⟩,
          hint.2.2.1, fun i hi => ⟨le_of_lt (hint.2.2.2 i hi).1, (hint.2.2.2 i hi).2⟩⟩
      exact le_csSup (bddAbove_strict_set n hn) ⟨α, β, hadm, rfl⟩
  have h4_ub : kappaStarActive n ≤ kappaRoot (n - 1) := by
    rw [h3_act]; unfold kappaStarInterior
    apply csSup_le hne_int
    rintro c ⟨α, β, hint, rfl⟩
    exact kappaCritStrict_le_kappaRoot_of_isInterior hn hint
  have h4_klt : kappaRoot (n - 1) < ((n : ℝ) + 1 / 2) * Real.pi := by
    have h := (kappaRoot_mem_Ioo (n - 1)).2
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hcast] at h
    nlinarith [Real.pi_pos]
  exact ⟨h1, h2, ⟨h3_act, h3_str⟩, ⟨h3_act.symm ▸ hlb, h4_ub, h4_klt, three_pi_div_two_sub_kappa0_lt⟩⟩

/-- **Theorem T2a (`part2_det_pos_and_lower_bound`).** -/
theorem part2_det_pos_and_lower_bound :
    (∀ (n : ℕ) (hn : 1 ≤ n) (h : Fin n → ℝ),
      0 < h ⟨0, hn⟩ → h ⟨0, hn⟩ < kappa0 →
      (∀ i : Fin n, 0 < i.val → 0 < h i ∧ h i < Real.pi) →
      0 < (deltaMat (prefixSum h)).det) ∧
    (∀ α β : Fin 1 → ℝ, IsInterior α β → kappaCritStrict α β = kappa0) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ η : ℝ, 0 < η → η < kappa0 + ((n : ℝ) - 1) * Real.pi →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        let β : Fin n → ℝ := fun i => Real.arctan ((ε ^ (n - 1 - i.val))⁻¹)
        IsInterior (alphaStar n) β ∧
          ∀ κ : ℝ, 0 < κ → κ ≤ kappa0 + ((n : ℝ) - 1) * Real.pi - η →
            IsStableMatrix (influenceMat (alphaStar n) β κ) ∧
              ∃ r : Fin n → ℝ, StrictMono r ∧ (∀ i, 0 < r i) ∧
                (influenceMat (alphaStar n) β κ).charpoly =
                  ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))) ∧
    (∀ n : ℕ, 1 ≤ n → kappa0 + ((n : ℝ) - 1) * Real.pi ≤ kappaStarInterior n) :=
  ⟨fun _ hn h h0 h1 hi => det_deltaMat_prefixSum_pos hn h h0 h1 hi,
   fun α β hint => kappaCritStrict_fin1 α β hint,
   fun _ hn2 η hη0 hη1 => fixed_site_hierarchical_sequence hn2 η hη0 hη1,
   fun _ hn => kappaStarInterior_ge_lower_bound hn⟩

/-- **Theorem T2b (`part2_non_attainment_at_alphaStar`).** -/
theorem part2_non_attainment_at_alphaStar {n : ℕ} (hn : 2 ≤ n) (β : Fin n → ℝ)
    (hadm : IsAdmissible (alphaStar n) β) :
    (IsInterior (alphaStar n) β →
      elemSymm (influenceMat (alphaStar n) β (kappa0 + ((n : ℝ) - 1) * Real.pi)) n = 0 ∧
      elemSymm (influenceMat (alphaStar n) β (kappa0 + ((n : ℝ) - 1) * Real.pi)) (n - 1) =
        (∏ j ∈ Finset.univ.filter (fun j : Fin n => 0 < j.val ∧ j.val + 1 < n), Real.tan (β j)) *
          Real.pi ^ (n - 1) * Real.cos kappa0 ∧
      elemSymm (influenceMat (alphaStar n) β (kappa0 + ((n : ℝ) - 1) * Real.pi)) (n - 1) < 0) ∧
    kappaCritStrict (alphaStar n) β < kappa0 + ((n : ℝ) - 1) * Real.pi ∧
    kappaCritActive (alphaStar n) β < kappa0 + ((n : ℝ) - 1) * Real.pi := by
  have hn1 : 1 ≤ n := by omega
  by_cases hint : IsInterior (alphaStar n) β
  · obtain ⟨he_n, he_nm1, he_neg, hcrit_lt⟩ := interior_non_attainment_at_alphaStar hn β hint
    have hact_eq := kappaCritActive_eq_kappaCritStrict_of_isInterior hn1 hint
    exact ⟨fun _ => ⟨he_n, he_nm1, he_neg⟩, hcrit_lt, hact_eq.symm ▸ hcrit_lt⟩
  · obtain ⟨ha, hb, hstr, _⟩ := boundary_gap_bound hn hadm hint
    have hκbar_pos : 0 < kappa0 + ((n : ℝ) - 1) * Real.pi := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith [kappa0_pos, Real.pi_pos]
    exact ⟨fun h => absurd h hint, hstr.symm ▸ hκbar_pos, lt_trans ha hb⟩

end

end FollowerLoadColumn
