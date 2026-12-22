/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FollowerLoadColumn.BoundaryReduction
public import FollowerLoadColumn.Part1Variational
public import FollowerLoadColumn.Part2
public import FollowerLoadColumn.Part3
public import FollowerLoadColumn.Roots
public import FollowerLoadColumn.Spectral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

/-!
# Part 4: Sufficient First-Mass Horizon for the Exact Divergence Bound

Proves Theorem T4 (`part4_first_mass_horizon`):
For every `n ≥ 1` and every strictly increasing `0 < α₁ < ⋯ < α_n = 1` with
`α₁ ≤ α*_1 = κ₀ / (κ₀ + (n - 1)π)`, there exists `ν ∈ (0, κ₀ + (n - 1)π]` with
`det Δ(ν α) = 0`, strictly `< κ₀ + (n - 1)π` whenever `α ≠ α*`, via the harmonic
extension on `[0, x₁]`, monotonicity of `x + arctan E₁(x)`, and the `n`-dimensional
Robin–Neumann test subspace on `[x₁, x_n]`.
-/

namespace FollowerLoadColumn

open MeasureTheory

/-! ### Step 4.1: Harmonic extension on `[0, x₁]` and `x₁ + arctan E₁(x₁) < κ₀` -/

private noncomputable def auxD (x : ℝ) : ℝ :=
  2 - 2 * Real.cos x - x * Real.sin x

private noncomputable def auxE1 (x : ℝ) : ℝ :=
  Delta1 x / auxD x

private lemma auxD_pos_on_Ioo {x : ℝ} (h0 : 0 < x) (h1 : x < 2 * Real.pi) : 0 < auxD x :=
  auxB_pos_of_Ioo_zero_two_pi h0 h1

private lemma hasDerivAt_auxD (x : ℝ) : HasDerivAt auxD (Delta1 x) x := by
  unfold auxD Delta1
  have h1 : HasDerivAt (fun s : ℝ => 2 - 2 * Real.cos s) (0 - 2 * (-Real.sin x)) x :=
    (hasDerivAt_const x (2 : ℝ)).fun_sub ((Real.hasDerivAt_cos x).const_mul 2)
  have h2 : HasDerivAt (fun s : ℝ => s * Real.sin s) (1 * Real.sin x + x * Real.cos x) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_sin x)
  convert h1.fun_sub h2 using 1; ring

private lemma x1_add_arctan_E1_lt_kappa0 {x₁ : ℝ} (hx0 : 0 < x₁) (hx1 : x₁ < kappa0) :
    x₁ + Real.arctan (auxE1 x₁) < kappa0 := by
  have hk0_lt2pi : kappa0 < 2 * Real.pi := by linarith [kappa0_lt_three_halves_pi, Real.pi_pos]
  let g : ℝ → ℝ := fun x => x + Real.arctan (auxE1 x)
  let g' : ℝ → ℝ := fun x => auxD x * (2 - 2 * Real.cos x) / (auxD x ^ 2 + Delta1 x ^ 2)
  have hD_pos : ∀ x ∈ Set.Icc x₁ kappa0, 0 < auxD x := fun x hx =>
    auxD_pos_on_Ioo (lt_of_lt_of_le hx0 hx.1) (lt_of_le_of_lt hx.2 hk0_lt2pi)
  have hg_deriv : ∀ x ∈ Set.Icc x₁ kappa0, HasDerivAt g (g' x) x := by
    intro x hx
    have hD_ne : auxD x ≠ 0 := ne_of_gt (hD_pos x hx)
    have hE1_d : HasDerivAt auxE1 ((x * Real.sin x * auxD x - Delta1 x * Delta1 x) / auxD x ^ 2) x :=
      (hasDerivAt_Delta1 x).div (hasDerivAt_auxD x) hD_ne
    have harc : HasDerivAt (fun s => Real.arctan (auxE1 s))
        ((1 + auxE1 x ^ 2)⁻¹ * ((x * Real.sin x * auxD x - Delta1 x * Delta1 x) / auxD x ^ 2)) x := by
      have h := (Real.hasDerivAt_arctan (auxE1 x)).comp x hE1_d
      simpa [Function.comp_def] using h
    have hsum := (hasDerivAt_id' x).fun_add harc
    refine hsum.congr_deriv ?_
    dsimp [g', auxE1]
    have hden_pos : 0 < auxD x ^ 2 + Delta1 x ^ 2 := by positivity
    have h1 : 1 + (Delta1 x / auxD x) ^ 2 = (auxD x ^ 2 + Delta1 x ^ 2) / auxD x ^ 2 := by
      field_simp [hD_ne]
    rw [h1]
    have hadd : auxD x + x * Real.sin x = 2 - 2 * Real.cos x := by unfold auxD; ring
    field_simp [hD_ne, ne_of_gt hden_pos]
    linear_combination auxD x * hadd
  have hg'_cont : ContinuousOn g' (Set.Icc x₁ kappa0) := by
    have hD_cont : Continuous auxD :=
      (continuous_const.sub (continuous_const.mul Real.continuous_cos)).sub
        (continuous_id.mul Real.continuous_sin)
    refine ((hD_cont.mul (continuous_const.sub (continuous_const.mul Real.continuous_cos))).continuousOn).div
      (((hD_cont.pow 2).add (continuous_Delta1.pow 2)).continuousOn) ?_
    intro x hx
    have hD := hD_pos x hx
    positivity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x₁) (b := kappa0)
    (fun x hx => hg_deriv x (by rwa [Set.uIcc_of_le (le_of_lt hx1)] at hx))
    (hg'_cont.intervalIntegrable_of_Icc (le_of_lt hx1))
  have hpos_int : 0 < ∫ x in x₁..kappa0, g' x := by
    refine intervalIntegral.integral_pos hx1 hg'_cont (fun x hx => ?_) ?_
    · have hD := hD_pos x ⟨le_of_lt hx.1, hx.2⟩
      have h2c : 0 ≤ 2 - 2 * Real.cos x := by linarith [Real.cos_le_one x]
      dsimp [g']; positivity
    · set mid := (x₁ + kappa0) / 2
      have hmid_Ioc : mid ∈ Set.Ioc x₁ kappa0 := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
      have hmid_Icc : mid ∈ Set.Icc x₁ kappa0 := ⟨le_of_lt hmid_Ioc.1, hmid_Ioc.2⟩
      refine ⟨mid, hmid_Icc, ?_⟩
      have hD := hD_pos mid hmid_Icc
      have hmid0 : 0 < mid := lt_of_lt_of_le hx0 hmid_Icc.1
      have hmid2pi : mid < 2 * Real.pi := lt_of_le_of_lt hmid_Icc.2 hk0_lt2pi
      have hsin_pos : 0 < Real.sin (mid / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have h2c_pos : 0 < 2 - 2 * Real.cos mid := by
        have hc := Real.cos_two_mul' (mid / 2)
        have hsc := Real.sin_sq_add_cos_sq (mid / 2)
        rw [show 2 * (mid / 2) = mid by ring] at hc
        nlinarith [sq_pos_of_pos hsin_pos]
      dsimp [g']; positivity
  have hg_k0 : g kappa0 = kappa0 := by
    dsimp [g, auxE1]; rw [Delta1_kappa0, zero_div, Real.arctan_zero, add_zero]
  dsimp [g] at hftc
  rw [show kappa0 + Real.arctan (auxE1 kappa0) = kappa0 from hg_k0] at hftc
  linarith

private lemma harmonic_ext_props {x₁ : ℝ} (hx0 : 0 < x₁) (hx1 : x₁ ≤ kappa0) :
    let D := auxD x₁
    let ψ : ℝ → ℝ := fun ξ => ((x₁ - Real.sin x₁) * Real.sin ξ + (1 - Real.cos x₁) * (Real.cos ξ - 1)) / (-D)
    let ψ' : ℝ → ℝ := fun ξ => ((x₁ - Real.sin x₁) * Real.cos ξ - (1 - Real.cos x₁) * Real.sin ξ) / (-D)
    0 < D ∧
    (∀ ξ : ℝ, HasDerivAt ψ (ψ' ξ) ξ) ∧
    Continuous ψ ∧ Continuous ψ' ∧
    ψ 0 = 0 ∧ ψ x₁ = 1 ∧ ψ' x₁ = auxE1 x₁ ∧
    (∫ ξ in (0 : ℝ)..x₁, ψ ξ = 0) ∧
    (∫ ξ in (0 : ℝ)..x₁, (ψ' ξ ^ 2 - ψ ξ ^ 2) = auxE1 x₁) := by
  have hk0_lt2pi : kappa0 < 2 * Real.pi := by linarith [kappa0_lt_three_halves_pi, Real.pi_pos]
  have hD_pos : 0 < auxD x₁ := auxD_pos_on_Ioo hx0 (lt_of_le_of_lt hx1 hk0_lt2pi)
  have hD_ne : auxD x₁ ≠ 0 := ne_of_gt hD_pos
  dsimp only
  set D : ℝ := auxD x₁
  let ψ : ℝ → ℝ := fun ξ => ((x₁ - Real.sin x₁) * Real.sin ξ + (1 - Real.cos x₁) * (Real.cos ξ - 1)) / (-D)
  let ψ' : ℝ → ℝ := fun ξ => ((x₁ - Real.sin x₁) * Real.cos ξ - (1 - Real.cos x₁) * Real.sin ξ) / (-D)
  let ψ'' : ℝ → ℝ := fun ξ => (-(x₁ - Real.sin x₁) * Real.sin ξ - (1 - Real.cos x₁) * Real.cos ξ) / (-D)
  have hψ_cont : Continuous ψ :=
    ((continuous_const.mul Real.continuous_sin).add
      (continuous_const.mul (Real.continuous_cos.sub continuous_const))).div_const (-D)
  have hψ'_cont : Continuous ψ' :=
    ((continuous_const.mul Real.continuous_cos).sub
      (continuous_const.mul Real.continuous_sin)).div_const (-D)
  have hψ_deriv : ∀ ξ : ℝ, HasDerivAt ψ (ψ' ξ) ξ := fun ξ => by
    have h1 := ((Real.hasDerivAt_sin ξ).const_mul (x₁ - Real.sin x₁)).fun_add
      (((Real.hasDerivAt_cos ξ).sub_const 1).const_mul (1 - Real.cos x₁))
    convert h1.div_const (-D) using 1; dsimp [ψ']; ring
  have hψ'_deriv : ∀ ξ : ℝ, HasDerivAt ψ' (ψ'' ξ) ξ := fun ξ => by
    have h1 := ((Real.hasDerivAt_cos ξ).const_mul (x₁ - Real.sin x₁)).fun_sub
      ((Real.hasDerivAt_sin ξ).const_mul (1 - Real.cos x₁))
    convert h1.div_const (-D) using 1; dsimp [ψ'']; ring
  have hψ0 : ψ 0 = 0 := by dsimp [ψ]; simp
  have hψ1 : ψ x₁ = 1 := by
    dsimp only [ψ]
    have hsc := Real.sin_sq_add_cos_sq x₁
    have hD_eq : D = 2 - 2 * Real.cos x₁ - x₁ * Real.sin x₁ := rfl
    have hnum : (x₁ - Real.sin x₁) * Real.sin x₁ + (1 - Real.cos x₁) * (Real.cos x₁ - 1) = -D := by
      rw [hD_eq]; nlinarith
    rw [hnum, div_self (neg_ne_zero.mpr hD_ne)]
  have hψ'1 : ψ' x₁ = auxE1 x₁ := by
    dsimp [ψ', auxE1, Delta1, D]
    have hnum : (x₁ - Real.sin x₁) * Real.cos x₁ - (1 - Real.cos x₁) * Real.sin x₁ =
        -(Real.sin x₁ - x₁ * Real.cos x₁) := by ring
    rw [hnum, neg_div_neg_eq]
  have hψ_int0 : ∫ ξ in (0 : ℝ)..x₁, ψ ξ = 0 := by
    let F : ℝ → ℝ := fun ξ => (-(x₁ - Real.sin x₁) * Real.cos ξ + (1 - Real.cos x₁) * (Real.sin ξ - ξ)) / (-D)
    have hF_d : ∀ ξ : ℝ, HasDerivAt F (ψ ξ) ξ := fun ξ => by
      have h1 := ((Real.hasDerivAt_cos ξ).const_mul (-(x₁ - Real.sin x₁))).fun_add
        (((Real.hasDerivAt_sin ξ).fun_sub (hasDerivAt_id' ξ)).const_mul (1 - Real.cos x₁))
      convert h1.div_const (-D) using 1; dsimp [ψ]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x₁)
      (fun ξ _ => hF_d ξ) (hψ_cont.intervalIntegrable 0 x₁)
    rw [hftc]; dsimp [F]; simp only [Real.cos_zero, Real.sin_zero, sub_self, mul_one, mul_zero, add_zero]
    field_simp [neg_ne_zero.mpr hD_ne]; ring
  have hQ_eq : ∫ ξ in (0 : ℝ)..x₁, (ψ' ξ ^ 2 - ψ ξ ^ 2) = auxE1 x₁ := by
    have hode : ∀ ξ : ℝ, ψ'' ξ + ψ ξ = (1 - Real.cos x₁) / D := fun ξ => by
      dsimp [ψ'', ψ]; field_simp [hD_ne]; ring
    have hprod_d : ∀ ξ : ℝ, HasDerivAt (fun s => ψ' s * ψ s)
        ((ψ' ξ ^ 2 - ψ ξ ^ 2) + ((1 - Real.cos x₁) / D) * ψ ξ) ξ := fun ξ => by
      have h1 := (hψ'_deriv ξ).fun_mul (hψ_deriv ξ)
      refine h1.congr_deriv ?_
      have h := hode ξ
      linear_combination ψ ξ * h
    have hint1 : IntervalIntegrable (fun ξ => ψ' ξ ^ 2 - ψ ξ ^ 2) volume 0 x₁ :=
      ((hψ'_cont.pow 2).sub (hψ_cont.pow 2)).intervalIntegrable 0 x₁
    have hint2 : IntervalIntegrable (fun ξ => ((1 - Real.cos x₁) / D) * ψ ξ) volume 0 x₁ :=
      (continuous_const.mul hψ_cont).intervalIntegrable 0 x₁
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x₁)
      (fun ξ _ => hprod_d ξ) (hint1.add hint2)
    rw [hψ1, hψ'1, hψ0, mul_one, mul_zero, sub_zero,
      intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      hψ_int0, mul_zero, add_zero] at hftc
    exact hftc
  exact ⟨hD_pos, hψ_deriv, hψ_cont, hψ'_cont, hψ0, hψ1, hψ'1, hψ_int0, hQ_eq⟩

/-! ### Step 4.2: Robin–Neumann roots and test subspace on `[x₁, κ̄]` -/

private lemma exists_robin_roots_lt_one {n : ℕ} (hn : 2 ≤ n) {x₁ : ℝ}
    (hx0 : 0 < x₁) (hx1 : x₁ < kappa0) :
    let L := kappa0 + ((n : ℝ) - 1) * Real.pi - x₁
    let E := auxE1 x₁
    ∃ μ : Fin n → ℝ, StrictMono μ ∧ (∀ k : Fin n, 0 < μ k ∧ μ k < 1) ∧
      ∀ k : Fin n, μ k * Real.sin (μ k * L) = E * Real.cos (μ k * L) := by
  dsimp only
  set L : ℝ := kappa0 + ((n : ℝ) - 1) * Real.pi - x₁
  set E : ℝ := auxE1 x₁
  have hk0_lt2pi : kappa0 < 2 * Real.pi := by linarith [kappa0_lt_three_halves_pi, Real.pi_pos]
  have hE_pos : 0 < E := div_pos (Delta1_pos_of_Ioo_zero_kappa0 hx0 hx1)
    (auxD_pos_on_Ioo hx0 (lt_trans hx1 hk0_lt2pi))
  have hL_gt_nm1 : ((n : ℝ) - 1) * Real.pi < L := by dsimp [L]; linarith
  have hL_pos : 0 < L := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have : 0 < ((n : ℝ) - 1) * Real.pi := mul_pos (by linarith) Real.pi_pos
    linarith
  have harc_lt : x₁ + Real.arctan E < kappa0 := x1_add_arctan_E1_lt_kappa0 hx0 hx1
  have hL_gt_arc : ((n : ℝ) - 1) * Real.pi + Real.arctan E < L := by dsimp [L]; linarith
  -- Continuous Robin function f(μ) = μ sin(μ L) - E cos(μ L)
  let f : ℝ → ℝ := fun μ => μ * Real.sin (μ * L) - E * Real.cos (μ * L)
  have hf_cont : Continuous f :=
    (continuous_id.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const))).sub
      (continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const)))
  have hex_k : ∀ k : Fin n, ∃ μ : ℝ,
      (k.val : ℝ) * Real.pi / L < μ ∧
      μ < min (((k.val : ℝ) + 1 / 2) * Real.pi / L) 1 ∧
      f μ = 0 := by
    intro k
    set a : ℝ := (k.val : ℝ) * Real.pi / L
    set b : ℝ := min (((k.val : ℝ) + 1 / 2) * Real.pi / L) 1
    have ha_lt_b : a < b := by
      dsimp [a, b]; rw [lt_min_iff]
      constructor
      · apply div_lt_div_of_pos_right _ hL_pos; linarith [Real.pi_pos]
      · rw [div_lt_one hL_pos]
        have hk_le : (k.val : ℝ) ≤ (n : ℝ) - 1 := by
          have : k.val + 1 ≤ n := k.isLt
          have : (k.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        nlinarith [Real.pi_pos]
    let g : ℝ → ℝ := fun μ => (-1 : ℝ) ^ k.val * f μ
    have hg_a : g a < 0 := by
      dsimp [g, f, a]
      rw [div_mul_cancel₀ _ (ne_of_gt hL_pos), sin_nat_mul_pi, cos_nat_mul_pi, mul_zero, zero_sub,
        mul_neg, ← mul_assoc, mul_comm ((-1 : ℝ) ^ k.val) E, mul_assoc, neg_one_pow_mul_self, mul_one]
      linarith
    have hg_b : 0 < g b := by
      by_cases hle : ((k.val : ℝ) + 1 / 2) * Real.pi / L ≤ 1
      · have hbeq : b = ((k.val : ℝ) + 1 / 2) * Real.pi / L := min_eq_left hle
        rw [hbeq]; dsimp [g, f]
        have harg : (((k.val : ℝ) + 1 / 2) * Real.pi / L) * L = Real.pi / 2 + (k.val : ℝ) * Real.pi := by
          rw [div_mul_cancel₀ _ (ne_of_gt hL_pos)]; ring
        rw [harg, sin_add_nat_mul_pi, cos_add_nat_mul_pi, Real.sin_pi_div_two, Real.cos_pi_div_two,
          mul_zero, mul_zero, sub_zero, mul_one, ← mul_assoc, mul_comm ((-1 : ℝ) ^ k.val), mul_assoc,
          neg_one_pow_mul_self, mul_one]
        positivity [Real.pi_pos]
      · push Not at hle
        have hbeq : b = 1 := min_eq_right (le_of_lt hle)
        -- Then L < (k + 1/2) * π, so k must be n - 1 (since for k ≤ n - 2, (k + 1/2)π < (n - 1)π < L)!
        have hkeq : k.val = n - 1 := by
          by_contra hne
          have hk_le : k.val + 2 ≤ n := by omega
          have hk_r : (k.val : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hk_le
          have hlt1 : ((k.val : ℝ) + 1 / 2) * Real.pi < L := by nlinarith [Real.pi_pos]
          have hdiv : ((k.val : ℝ) + 1 / 2) * Real.pi / L < 1 := (div_lt_one hL_pos).mpr hlt1
          linarith
        rw [hbeq]; dsimp [g, f]
        rw [one_mul, one_mul]
        set θ : ℝ := L - (k.val : ℝ) * Real.pi
        have hL_eq : L = θ + (k.val : ℝ) * Real.pi := by dsimp [θ]; ring
        have hkn : (k.val : ℝ) = (n : ℝ) - 1 := by rw [hkeq, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hθ_gt : Real.arctan E < θ := by dsimp [θ]; rw [hkn]; linarith
        have hθ_lt : θ < Real.pi / 2 := by
          have hltL : L < ((k.val : ℝ) + 1 / 2) * Real.pi := (one_lt_div hL_pos).mp hle
          dsimp [θ]; linarith
        have hθ_pos : 0 < θ := lt_trans (Real.arctan_pos.mpr hE_pos) hθ_gt
        have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
        have htan_gt : E < Real.tan θ := by
          rw [← Real.tan_arctan E]
          exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two
            (by linarith [Real.arctan_pos.mpr hE_pos, Real.pi_pos]) hθ_lt hθ_gt
        have hsin_gt : E * Real.cos θ < Real.sin θ := by
          rw [Real.tan_eq_sin_div_cos] at htan_gt
          exact (lt_div_iff₀ hcos_pos).mp htan_gt
        rw [hL_eq, sin_add_nat_mul_pi, cos_add_nat_mul_pi]
        have hfac : (-1 : ℝ) ^ k.val * ((-1 : ℝ) ^ k.val * Real.sin θ - E * ((-1 : ℝ) ^ k.val * Real.cos θ)) =
            ((-1 : ℝ) ^ k.val * (-1 : ℝ) ^ k.val) * (Real.sin θ - E * Real.cos θ) := by ring
        rw [hfac, neg_one_pow_mul_self, one_mul]
        linarith
    have hg_cont : ContinuousOn g (Set.Icc a b) := (continuous_const.mul hf_cont).continuousOn
    obtain ⟨μ, hμ_mem, hμ_eq⟩ := intermediate_value_Ioo (le_of_lt ha_lt_b) hg_cont ⟨hg_a, hg_b⟩
    have hf0 : f μ = 0 := (mul_eq_zero.mp hμ_eq).resolve_left (pow_ne_zero _ (by norm_num))
    exact ⟨μ, hμ_mem.1, hμ_mem.2, hf0⟩
  choose μ hμ_gt hμ_lt hμ_zero using hex_k
  refine ⟨μ, ?_, ?_, ?_⟩
  · intro j k hjk
    have h1 : μ j < ((j.val : ℝ) + 1 / 2) * Real.pi / L := lt_of_lt_of_le (hμ_lt j) (min_le_left _ _)
    have h2 : ((j.val : ℝ) + 1 / 2) * Real.pi / L < (k.val : ℝ) * Real.pi / L := by
      apply div_lt_div_of_pos_right _ hL_pos
      have hjk_r : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hjk
      nlinarith [Real.pi_pos]
    exact lt_trans (lt_trans h1 h2) (hμ_gt k)
  · intro k
    have h0 : 0 ≤ (k.val : ℝ) * Real.pi / L := by positivity
    exact ⟨lt_of_le_of_lt h0 (hμ_gt k), lt_of_lt_of_le (hμ_lt k) (min_le_right _ _)⟩
  · intro k
    have h := hμ_zero k
    dsimp [f] at h; linarith

/-- Piecewise Robin-Neumann orthogonal basis for Part 4 (`n ≥ 2`, `0 < x₁ ≤ κ₀`). -/
private lemma part4_robin_basis {n : ℕ} (hn : 2 ≤ n) {x₁ : ℝ}
    (hx_pos0 : 0 < x₁) (hx₁_le : x₁ ≤ kappa0) :
    let κbar : ℝ := kappa0 + ((n : ℝ) - 1) * Real.pi
    ∃ (μ : Fin n → ℝ) (w w' : Fin n → ℝ → ℝ),
      StrictMono μ ∧ (∀ k : Fin n, 0 ≤ μ k ∧ μ k ≤ 1) ∧
      (∀ k : Fin n, k.val + 1 < n → μ k < 1) ∧
      (x₁ < kappa0 → μ ⟨n - 1, by omega⟩ < 1) ∧
      (x₁ = kappa0 → μ ⟨n - 1, by omega⟩ = 1) ∧
      (∀ k : Fin n, Continuous (w k)) ∧
      (∀ k : Fin n, Measurable (w' k)) ∧
      (∀ k : Fin n, ∃ B : ℝ, ∀ ξ ∈ Set.Icc 0 κbar, |w' k ξ| ≤ B) ∧
      (∀ (k : Fin n) (ξ : ℝ), ξ ∈ Set.Icc 0 κbar → w k ξ = ∫ t in (0 : ℝ)..ξ, w' k t) ∧
      (∀ k : Fin n, ∫ ξ in (0 : ℝ)..x₁, w k ξ = 0) ∧
      (∀ k : Fin n, ∀ ξ : ℝ, x₁ < ξ → w k ξ = Real.cos (μ k * (κbar - ξ))) ∧
      (∀ j k : Fin n,
        (∫ ξ in (0 : ℝ)..κbar, (w' j ξ * w' k ξ - w j ξ * w k ξ)) =
          (μ j ^ 2 - 1) * ∫ ξ in x₁..κbar, Real.cos (μ j * (κbar - ξ)) * Real.cos (μ k * (κbar - ξ))) ∧
      (∀ j k : Fin n, j ≠ k → (∫ ξ in (0 : ℝ)..κbar, (w' j ξ * w' k ξ - w j ξ * w k ξ)) = 0) ∧
      (∀ k : Fin n, 0 < ∫ ξ in x₁..κbar, Real.cos (μ k * (κbar - ξ)) ^ 2) := by
  have hn1 : 1 ≤ n := by omega
  dsimp only
  set κbar : ℝ := kappa0 + ((n : ℝ) - 1) * Real.pi
  set L : ℝ := κbar - x₁
  have hL_ge : ((n : ℝ) - 1) * Real.pi ≤ L := by dsimp [L, κbar]; linarith
  have hL_pos : 0 < L := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : 0 < ((n : ℝ) - 1) * Real.pi := mul_pos (by linarith) Real.pi_pos
    linarith
  set E : ℝ := auxE1 x₁
  obtain ⟨hD_pos, hψ_deriv, hψ_cont, hψ'_cont, hψ0, hψ1, hψ'1, hψ_int0, hQψ⟩ :=
    harmonic_ext_props hx_pos0 hx₁_le
  set ψ : ℝ → ℝ := fun ξ => ((x₁ - Real.sin x₁) * Real.sin ξ + (1 - Real.cos x₁) * (Real.cos ξ - 1)) / (-auxD x₁)
  set ψ' : ℝ → ℝ := fun ξ => ((x₁ - Real.sin x₁) * Real.cos ξ - (1 - Real.cos x₁) * Real.sin ξ) / (-auxD x₁)
  -- Obtain n Robin-Neumann frequencies μ : Fin n → ℝ
  have hμ_exists : ∃ μ : Fin n → ℝ, StrictMono μ ∧ (∀ k : Fin n, 0 ≤ μ k ∧ μ k ≤ 1) ∧
      (∀ k : Fin n, k.val + 1 < n → μ k < 1) ∧
      (x₁ < kappa0 → μ ⟨n - 1, by omega⟩ < 1) ∧
      (x₁ = kappa0 → μ ⟨n - 1, by omega⟩ = 1) ∧
      (∀ k : Fin n, μ k * Real.sin (μ k * L) = E * Real.cos (μ k * L)) := by
    rcases lt_or_eq_of_le hx₁_le with hlt | heq
    · obtain ⟨μ, hμ_m, hμ_bd, hμ_eq⟩ := exists_robin_roots_lt_one hn hx_pos0 hlt
      exact ⟨μ, hμ_m, fun k => ⟨le_of_lt (hμ_bd k).1, le_of_lt (hμ_bd k).2⟩,
        fun k _ => (hμ_bd k).2, fun _ => (hμ_bd _).2, fun h => absurd h (ne_of_lt hlt), hμ_eq⟩
    · let μ : Fin n → ℝ := fun k => (k.val : ℝ) / ((n : ℝ) - 1)
      have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hL_eq : L = ((n : ℝ) - 1) * Real.pi := by dsimp [L, κbar]; linarith
      have hE0 : E = 0 := by dsimp [E, auxE1]; rw [heq, Delta1_kappa0, zero_div]
      refine ⟨μ, fun i j hij => div_lt_div_of_pos_right (by exact_mod_cast hij) hnm1_pos,
        fun k => ⟨by dsimp [μ]; positivity, by
          dsimp [μ]; rw [div_le_one hnm1_pos]
          have h1 : k.val + 1 ≤ n := k.isLt
          have h2 : (k.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
          linarith⟩,
        fun k hk => by
          dsimp [μ]; rw [div_lt_one hnm1_pos]
          have h2 : (k.val : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hk
          linarith,
        fun h => absurd heq (ne_of_lt h),
        fun _ => by
          dsimp [μ]; rw [Nat.cast_sub hn1, Nat.cast_one, div_self (ne_of_gt hnm1_pos)],
        fun k => by
          rw [hE0, zero_mul, hL_eq]
          dsimp [μ]
          have harg : (k.val : ℝ) / ((n : ℝ) - 1) * (((n : ℝ) - 1) * Real.pi) = (k.val : ℝ) * Real.pi := by
            field_simp [ne_of_gt hnm1_pos]
          rw [harg, sin_nat_mul_pi, mul_zero]⟩
  obtain ⟨μ, hμ_mono, hμ_bd, hμ_lt_init, hμ_last_lt, hμ_last_eq, hμ_eq⟩ := hμ_exists
  -- Piecewise test functions w_k, w'_k
  let w : Fin n → ℝ → ℝ := fun k ξ =>
    if ξ ≤ x₁ then Real.cos (μ k * L) * ψ ξ else Real.cos (μ k * (κbar - ξ))
  let w' : Fin n → ℝ → ℝ := fun k ξ =>
    if ξ ≤ x₁ then Real.cos (μ k * L) * ψ' ξ else μ k * Real.sin (μ k * (κbar - ξ))
  have hw_cont : ∀ k : Fin n, Continuous (w k) := fun k =>
    Continuous.if_le (continuous_const.mul hψ_cont)
      (Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      continuous_id continuous_const fun ξ hξ => by
        rw [hξ, hψ1, mul_one, show κbar - x₁ = L from rfl]
  have hw'_meas : ∀ k : Fin n, Measurable (w' k) := fun k =>
    Measurable.ite measurableSet_Iic (measurable_const.mul hψ'_cont.measurable)
      (measurable_const.mul (Real.continuous_sin.measurable.comp
        (measurable_const.mul (measurable_const.sub measurable_id))))
  have hw'_bd : ∀ k : Fin n, ∃ B : ℝ, ∀ ξ ∈ Set.Icc 0 κbar, |w' k ξ| ≤ B := by
    intro k
    obtain ⟨Bψ, hBψ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 κbar) hψ'_cont.continuousOn
    refine ⟨max Bψ (|μ k|) + 1, fun ξ hξ => ?_⟩
    dsimp [w']; split_ifs
    · have h1 : |Real.cos (μ k * L) * ψ' ξ| ≤ 1 * Bψ := by
        rw [abs_mul]; exact mul_le_mul (Real.abs_cos_le_one _) (by simpa [Real.norm_eq_abs] using hBψ ξ hξ)
          (abs_nonneg _) zero_le_one
      linarith [le_max_left Bψ |μ k|]
    · have h1 : |μ k * Real.sin (μ k * (κbar - ξ))| ≤ |μ k| * 1 := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      linarith [le_max_right Bψ |μ k|]
  have hw_int_eq : ∀ (k : Fin n) (ξ : ℝ), ξ ∈ Set.Icc 0 κbar → w k ξ = ∫ t in (0 : ℝ)..ξ, w' k t := by
    intro k ξ hξ
    have hleft_int : ∀ a : ℝ, 0 ≤ a → a ≤ x₁ →
        ∫ t in (0 : ℝ)..a, w' k t = Real.cos (μ k * L) * ψ a := by
      intro a ha0 ha1
      have hcongr : ∫ t in (0 : ℝ)..a, w' k t = ∫ t in (0 : ℝ)..a, Real.cos (μ k * L) * ψ' t :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le ha0] at ht; dsimp [w']; simp [le_trans ht.2 ha1]
      rw [hcongr]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := a)
        (f := fun t => Real.cos (μ k * L) * ψ t)
        (fun t _ => (hψ_deriv t).const_mul _) ((continuous_const.mul hψ'_cont).intervalIntegrable 0 a)
      rw [hψ0, mul_zero, sub_zero] at hftc
      exact hftc
    by_cases hle : ξ ≤ x₁
    · dsimp [w]; simp only [hle, ↓reduceIte]; exact (hleft_int ξ hξ.1 hle).symm
    · push Not at hle
      have hright_int : ∫ t in x₁..ξ, w' k t = Real.cos (μ k * (κbar - ξ)) - Real.cos (μ k * L) := by
        have hcongr : ∫ t in x₁..ξ, w' k t = ∫ t in x₁..ξ, μ k * Real.sin (μ k * (κbar - t)) := by
          rw [intervalIntegral.integral_of_le (le_of_lt hle), intervalIntegral.integral_of_le (le_of_lt hle)]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
          dsimp [w']; simp [not_le.mpr ht.1]
        rw [hcongr]
        have hd : ∀ t : ℝ, HasDerivAt (fun s => Real.cos (μ k * (κbar - s)))
            (μ k * Real.sin (μ k * (κbar - t))) t := fun t => by
          have harg : HasDerivAt (fun s : ℝ => μ k * (κbar - s)) (μ k * (0 - 1)) t :=
            ((hasDerivAt_const t κbar).fun_sub (hasDerivAt_id' t)).const_mul (μ k)
          have h1 := (Real.hasDerivAt_cos (μ k * (κbar - t))).comp t harg
          simpa [Function.comp_def] using h1.congr_deriv (by ring)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x₁) (b := ξ)
          (fun t _ => hd t)
          ((continuous_const.mul (Real.continuous_sin.comp
            (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable x₁ ξ)
        rw [show κbar - x₁ = L from rfl] at hftc
        exact hftc
      have hi1 : IntervalIntegrable (w' k) volume 0 x₁ := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hx_pos0)]
        have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 x₁)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        obtain ⟨B, hB⟩ := hw'_bd k
        exact (integrable_const B).mono' (hw'_meas k).aestronglyMeasurable
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              rw [Real.norm_eq_abs]; exact hB t ⟨le_of_lt ht.1, le_trans ht.2 (by linarith)⟩)
      have hi2 : IntervalIntegrable (w' k) volume x₁ ξ := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hle)]
        have : IsFiniteMeasure (volume.restrict (Set.Ioc x₁ ξ)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        obtain ⟨B, hB⟩ := hw'_bd k
        exact (integrable_const B).mono' (hw'_meas k).aestronglyMeasurable
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              rw [Real.norm_eq_abs]; exact hB t ⟨le_trans (le_of_lt hx_pos0) (le_of_lt ht.1), le_trans ht.2 hξ.2⟩)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      rw [← hsplit, hleft_int x₁ (le_of_lt hx_pos0) le_rfl, hψ1, mul_one, hright_int]
      dsimp [w]; simp only [not_le.mpr hle, ↓reduceIte]; ring
  have hw_int_x1 : ∀ k : Fin n, ∫ ξ in (0 : ℝ)..x₁, w k ξ = 0 := by
    intro k
    have hcongr : ∫ ξ in (0 : ℝ)..x₁, w k ξ = ∫ ξ in (0 : ℝ)..x₁, Real.cos (μ k * L) * ψ ξ :=
      intervalIntegral.integral_congr fun ξ hξ => by
        rw [Set.uIcc_of_le (le_of_lt hx_pos0)] at hξ; dsimp [w]; simp [hξ.2]
    rw [hcongr, intervalIntegral.integral_const_mul, hψ_int0, mul_zero]
  -- Bilinear form Q(w_j, w_k) = ((μ j)^2 - 1) * ∫_{x₁}^κbar cos(μ j (κbar - ξ)) cos(μ k (κbar - ξ))
  have hQ_bilin : ∀ j k : Fin n,
      (∫ ξ in (0 : ℝ)..κbar, (w' j ξ * w' k ξ - w j ξ * w k ξ)) =
        (μ j ^ 2 - 1) * ∫ ξ in x₁..κbar, Real.cos (μ j * (κbar - ξ)) * Real.cos (μ k * (κbar - ξ)) := by
    intro j k
    have hI1 : (∫ ξ in (0 : ℝ)..x₁, (w' j ξ * w' k ξ - w j ξ * w k ξ)) =
        E * Real.cos (μ j * L) * Real.cos (μ k * L) := by
      have hcongr : (∫ ξ in (0 : ℝ)..x₁, (w' j ξ * w' k ξ - w j ξ * w k ξ)) =
          ∫ ξ in (0 : ℝ)..x₁, (Real.cos (μ j * L) * Real.cos (μ k * L)) * (ψ' ξ ^ 2 - ψ ξ ^ 2) :=
        intervalIntegral.integral_congr fun ξ hξ => by
          rw [Set.uIcc_of_le (le_of_lt hx_pos0)] at hξ
          dsimp [w, w']; simp only [hξ.2, ↓reduceIte]; ring
      rw [hcongr, intervalIntegral.integral_const_mul, hQψ]; ring
    have hI2 : (∫ ξ in x₁..κbar, (w' j ξ * w' k ξ - w j ξ * w k ξ)) =
        -E * Real.cos (μ j * L) * Real.cos (μ k * L) +
        (μ j ^ 2 - 1) * ∫ ξ in x₁..κbar, Real.cos (μ j * (κbar - ξ)) * Real.cos (μ k * (κbar - ξ)) := by
      have hcongr : (∫ ξ in x₁..κbar, (w' j ξ * w' k ξ - w j ξ * w k ξ)) =
          ∫ ξ in x₁..κbar, ((μ j * Real.sin (μ j * (κbar - ξ))) * (μ k * Real.sin (μ k * (κbar - ξ))) -
            Real.cos (μ j * (κbar - ξ)) * Real.cos (μ k * (κbar - ξ))) := by
        rw [intervalIntegral.integral_of_le (by linarith : x₁ ≤ κbar),
            intervalIntegral.integral_of_le (by linarith : x₁ ≤ κbar)]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun ξ hξ => ?_
        dsimp [w, w']; simp [not_le.mpr hξ.1]
      rw [hcongr]
      have hd_prod : ∀ ξ : ℝ, HasDerivAt
          (fun s => (μ j * Real.sin (μ j * (κbar - s))) * Real.cos (μ k * (κbar - s)))
          ((μ j * Real.sin (μ j * (κbar - ξ))) * (μ k * Real.sin (μ k * (κbar - ξ))) -
            μ j ^ 2 * (Real.cos (μ j * (κbar - ξ)) * Real.cos (μ k * (κbar - ξ)))) ξ := fun ξ => by
        have ha1 : HasDerivAt (fun s : ℝ => μ j * (κbar - s)) (μ j * (0 - 1)) ξ :=
          ((hasDerivAt_const ξ κbar).fun_sub (hasDerivAt_id' ξ)).const_mul (μ j)
        have ha2 : HasDerivAt (fun s : ℝ => μ k * (κbar - s)) (μ k * (0 - 1)) ξ :=
          ((hasDerivAt_const ξ κbar).fun_sub (hasDerivAt_id' ξ)).const_mul (μ k)
        have hd1 : HasDerivAt (fun s => μ j * Real.sin (μ j * (κbar - s)))
            (μ j * (Real.cos (μ j * (κbar - ξ)) * (μ j * (0 - 1)))) ξ := by
          simpa [Function.comp_def] using ((Real.hasDerivAt_sin (μ j * (κbar - ξ))).comp ξ ha1).const_mul (μ j)
        have hd2 : HasDerivAt (fun s => Real.cos (μ k * (κbar - s)))
            (-Real.sin (μ k * (κbar - ξ)) * (μ k * (0 - 1))) ξ := by
          simpa [Function.comp_def] using (Real.hasDerivAt_cos (μ k * (κbar - ξ))).comp ξ ha2
        exact (hd1.fun_mul hd2).congr_deriv (by ring)
      have hc_sin : Continuous (fun ξ => (μ j * Real.sin (μ j * (κbar - ξ))) * (μ k * Real.sin (μ k * (κbar - ξ)))) :=
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul (continuous_const.sub continuous_id)))).mul
          (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul (continuous_const.sub continuous_id))))
      have hc_cos : Continuous (fun ξ => Real.cos (μ j * (κbar - ξ)) * Real.cos (μ k * (κbar - ξ))) :=
        (Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
          (Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      have hi_cos_mul : IntervalIntegrable (fun ξ => μ j ^ 2 * (Real.cos (μ j * (κbar - ξ)) * Real.cos (μ k * (κbar - ξ))))
          volume x₁ κbar := (continuous_const.mul hc_cos).intervalIntegrable x₁ κbar
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x₁) (b := κbar)
        (fun ξ _ => hd_prod ξ)
        ((hc_sin.intervalIntegrable x₁ κbar).sub hi_cos_mul)
      rw [sub_self, mul_zero, Real.sin_zero, mul_zero, zero_mul, zero_sub,
        show κbar - x₁ = L from rfl, hμ_eq j,
        intervalIntegral.integral_sub (hc_sin.intervalIntegrable x₁ κbar) hi_cos_mul,
        intervalIntegral.integral_const_mul] at hftc
      rw [intervalIntegral.integral_sub (hc_sin.intervalIntegrable x₁ κbar) (hc_cos.intervalIntegrable x₁ κbar)]
      linarith
    have hi_left : IntervalIntegrable (fun ξ => w' j ξ * w' k ξ - w j ξ * w k ξ) volume 0 x₁ := by
      have hcongr : ∀ ξ ∈ Set.uIcc 0 x₁, w' j ξ * w' k ξ - w j ξ * w k ξ =
          (Real.cos (μ j * L) * Real.cos (μ k * L)) * (ψ' ξ ^ 2 - ψ ξ ^ 2) := fun ξ hξ => by
        rw [Set.uIcc_of_le (le_of_lt hx_pos0)] at hξ; dsimp [w, w']; simp only [hξ.2, ↓reduceIte]; ring
      exact ((continuous_const.mul ((hψ'_cont.pow 2).sub (hψ_cont.pow 2))).intervalIntegrable 0 x₁).congr
        fun ξ hξ => (hcongr ξ (Set.uIoc_subset_uIcc hξ)).symm
    have hi_right : IntervalIntegrable (fun ξ => w' j ξ * w' k ξ - w j ξ * w k ξ) volume x₁ κbar := by
      have hc : Continuous (fun ξ => (μ j * Real.sin (μ j * (κbar - ξ))) * (μ k * Real.sin (μ k * (κbar - ξ))) -
          Real.cos (μ j * (κbar - ξ)) * Real.cos (μ k * (κbar - ξ))) :=
        ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul (continuous_const.sub continuous_id)))).mul
          (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul (continuous_const.sub continuous_id))))).sub
        ((Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
          (Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id))))
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : x₁ ≤ κbar)]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : x₁ ≤ κbar)).mp
        (hc.intervalIntegrable x₁ κbar)).congr_fun (fun ξ hξ => by dsimp [w, w']; simp [not_le.mpr hξ.1]) measurableSet_Ioc
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right, hI1, hI2]
    ring
  -- Orthogonality for j ≠ k and positivity of L² norm on [x₁, κbar]
  have horth_Q : ∀ j k : Fin n, j ≠ k →
      (∫ ξ in (0 : ℝ)..κbar, (w' j ξ * w' k ξ - w j ξ * w k ξ)) = 0 := by
    intro j k hjk
    have h1 := hQ_bilin j k
    have h2 := hQ_bilin k j
    have hsym1 : (∫ ξ in (0 : ℝ)..κbar, (w' j ξ * w' k ξ - w j ξ * w k ξ)) =
        ∫ ξ in (0 : ℝ)..κbar, (w' k ξ * w' j ξ - w k ξ * w j ξ) :=
      intervalIntegral.integral_congr fun ξ _ => by ring
    have hsym2 : (∫ ξ in x₁..κbar, Real.cos (μ j * (κbar - ξ)) * Real.cos (μ k * (κbar - ξ))) =
        ∫ ξ in x₁..κbar, Real.cos (μ k * (κbar - ξ)) * Real.cos (μ j * (κbar - ξ)) :=
      intervalIntegral.integral_congr fun ξ _ => mul_comm _ _
    have hdiff : (μ j ^ 2 - μ k ^ 2) * ∫ ξ in x₁..κbar, Real.cos (μ j * (κbar - ξ)) * Real.cos (μ k * (κbar - ξ)) = 0 := by
      rw [hsym1, h2, ← hsym2] at h1
      linarith
    have hne_sq : μ j ^ 2 - μ k ^ 2 ≠ 0 := by
      intro heq
      have hfac : (μ j - μ k) * (μ j + μ k) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with hsub | hadd
      · exact hjk (hμ_mono.injective (by linarith))
      · have h0j : 0 ≤ μ j := (hμ_bd j).1
        have h0k : 0 ≤ μ k := (hμ_bd k).1
        have hj0 : μ j = 0 := by linarith
        have hk0 : μ k = 0 := by linarith
        exact hjk (hμ_mono.injective (hj0.trans hk0.symm))
    have h0 := (mul_eq_zero.mp hdiff).resolve_left hne_sq
    rw [h1, h0, mul_zero]
  have hcos_sq_pos : ∀ k : Fin n, 0 < ∫ ξ in x₁..κbar, Real.cos (μ k * (κbar - ξ)) ^ 2 := by
    intro k
    exact intervalIntegral.integral_pos (by linarith : x₁ < κbar)
      ((Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id))).pow 2).continuousOn
      (fun ξ _ => sq_nonneg _)
      ⟨κbar, ⟨by linarith, le_rfl⟩, by rw [sub_self, mul_zero, Real.cos_zero]; norm_num⟩
  exact ⟨μ, w, w', hμ_mono, hμ_bd, hμ_lt_init, hμ_last_lt, hμ_last_eq,
    hw_cont, hw'_meas, hw'_bd, hw_int_eq, hw_int_x1,
    fun k ξ hξ => by dsimp [w]; simp [not_le.mpr hξ], hQ_bilin, horth_Q, hcos_sq_pos⟩

/-- Part 4 core determinant-zero theorem for `n ≥ 2` and `0 < x₁ ≤ κ₀`, `x_n = κ₀ + (n - 1)π`. -/
private lemma part4_det_zero_ge_two {n : ℕ} (hn : 2 ≤ n) {α : Fin n → ℝ}
    (hmono : StrictMono α) (hpos0 : 0 < α ⟨0, by omega⟩)
    (hlast : α ⟨n - 1, by omega⟩ = 1)
    (hle0 : α ⟨0, by omega⟩ ≤ alphaStar n ⟨0, by omega⟩) :
    ∃ ν : ℝ, 0 < ν ∧ ν ≤ kappa0 + ((n : ℝ) - 1) * Real.pi ∧
      (deltaMat (fun i => ν * α i)).det = 0 ∧
      (α ≠ alphaStar n → ν < kappa0 + ((n : ℝ) - 1) * Real.pi) := by
  have hn1 : 1 ≤ n := by omega
  set κbar : ℝ := kappa0 + ((n : ℝ) - 1) * Real.pi
  have hκbar_pos : 0 < κbar := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    nlinarith [kappa0_pos, Real.pi_pos]
  let x : Fin n → ℝ := fun i => κbar * α i
  have hx_mono : StrictMono x := fun i j hij => mul_lt_mul_of_pos_left (hmono hij) hκbar_pos
  have hx_pos0 : 0 < x ⟨0, hn1⟩ := mul_pos hκbar_pos hpos0
  have hx_last : x ⟨n - 1, by omega⟩ = κbar := by dsimp [x]; rw [hlast, mul_one]
  have hLx : lastNode x = κbar := by unfold lastNode; simp [show 0 < n by omega, hx_last]
  set x₁ : ℝ := x ⟨0, hn1⟩
  have hx₁_le : x₁ ≤ kappa0 := by
    dsimp [x₁, x]
    have ha0 : alphaStar n ⟨0, hn1⟩ = kappa0 / κbar := by
      unfold alphaStar; simp [κbar]
    rw [ha0] at hle0
    have := mul_le_mul_of_nonneg_left hle0 (le_of_lt hκbar_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hκbar_pos)] at this
  by_cases hα_star : α = alphaStar n
  · refine ⟨κbar, hκbar_pos, le_rfl, ?_, fun hne => absurd hα_star hne⟩
    subst hα_star
    have hrow0 : ∀ j : Fin n, deltaMat (fun i => κbar * alphaStar n i) ⟨0, hn1⟩ j = 0 := by
      intro j
      unfold deltaMat
      have h0le : (⟨0, hn1⟩ : Fin n) ≤ j := Nat.zero_le j.val
      have hxstar : ∀ i : Fin n, κbar * alphaStar n i = kappa0 + (i.val : ℝ) * Real.pi := fun i => by
        unfold alphaStar; exact mul_div_cancel₀ _ (ne_of_gt hκbar_pos)
      simp only [Matrix.of_apply, h0le, ↓reduceIte, hxstar, Nat.cast_zero, zero_mul, add_zero]
      have hsub : kappa0 - (kappa0 + (j.val : ℝ) * Real.pi) = -((j.val : ℝ) * Real.pi) := by ring
      rw [hsub, Real.sin_neg, sin_nat_mul_pi, neg_zero, add_zero, sin_add_nat_mul_pi, cos_add_nat_mul_pi]
      have hd0 := Delta1_kappa0; unfold Delta1 at hd0
      calc (-1 : ℝ) ^ j.val * Real.sin kappa0 - kappa0 * ((-1 : ℝ) ^ j.val * Real.cos kappa0)
          = (-1 : ℝ) ^ j.val * (Real.sin kappa0 - kappa0 * Real.cos kappa0) := by ring
        _ = 0 := by rw [hd0, mul_zero]
    exact Matrix.det_eq_zero_of_row_eq_zero ⟨0, hn1⟩ hrow0
  obtain ⟨μ, w, w', hμ_mono, hμ_bd, hμ_lt_init, hμ_last_lt, hμ_last_eq,
    hw_cont, hw'_meas, hw'_bd, hw_int_eq, hw_int_x1, hw_right, hQ_bilin, horth_Q, hcos_sq_pos⟩ :=
    part4_robin_basis hn hx_pos0 hx₁_le
  -- Find nontrivial c : Fin n → ℝ satisfying the n - 1 subinterval-mean constraints on [x_r, x_{r+1}]
  let Φ : (Fin n → ℝ) →ₗ[ℝ] (Fin (n - 1) → ℝ) :=
    { toFun := fun c r => ∑ m : Fin n, c m * ∫ ξ in x ⟨r.val, by omega⟩..x ⟨r.val + 1, by omega⟩, w m ξ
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
  have hW'_meas : Measurable W' := Finset.measurable_sum _ fun m _ => measurable_const.mul (hw'_meas m)
  have hW'_bd : ∃ B : ℝ, ∀ ξ ∈ Set.Icc 0 (lastNode x), |W' ξ| ≤ B := by
    choose Bm hBm using hw'_bd
    refine ⟨∑ m : Fin n, |c m| * max (Bm m) 0, fun ξ hξ => ?_⟩
    rw [hLx] at hξ
    dsimp [W']
    calc |∑ m : Fin n, c m * w' m ξ| ≤ ∑ m : Fin n, |c m * w' m ξ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m : Fin n, |c m| * max (Bm m) 0 := Finset.sum_le_sum fun m _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_trans (hBm m ξ hξ) (le_max_left _ _)) (abs_nonneg _)
  have hW_int_eq : ∀ ξ ∈ Set.Icc 0 (lastNode x), W ξ = ∫ t in (0 : ℝ)..ξ, W' t := by
    intro ξ hξ
    rw [hLx] at hξ
    have hint_m : ∀ m : Fin n, IntervalIntegrable (fun t => c m * w' m t) volume 0 ξ := fun m => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hξ.1]
      have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 ξ)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      obtain ⟨B, hB⟩ := hw'_bd m
      exact (integrable_const (|c m| * max B 0)).mono' (measurable_const.mul (hw'_meas m)).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (le_trans (hB t ⟨le_of_lt ht.1, le_trans ht.2 hξ.2⟩) (le_max_left _ _)) (abs_nonneg _))
    dsimp only [W, W']
    rw [intervalIntegral.integral_finsetSum fun m _ => hint_m m]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_const_mul, ← hw_int_eq m ξ hξ]
  have hW_means : ∀ j : Fin n, ∫ ξ in prevNode x j..x j, W ξ = 0 := by
    intro j
    dsimp only [W]
    have hi_w : ∀ m ∈ (Finset.univ : Finset (Fin n)), IntervalIntegrable (fun ξ => c m * w m ξ) volume (prevNode x j) (x j) :=
      fun m _ => (continuous_const.mul (hw_cont m)).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum hi_w]
    simp_rw [intervalIntegral.integral_const_mul]
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, hn1⟩ := Fin.ext hj0
      rw [hj_eq]
      have hp0 : prevNode x ⟨0, hn1⟩ = 0 := by unfold prevNode; simp
      rw [hp0]
      exact Finset.sum_eq_zero fun m _ => by rw [hw_int_x1 m, mul_zero]
    · have hprev : prevNode x j = x ⟨j.val - 1, by omega⟩ := by
        unfold prevNode; simp [show 0 < j.val by omega]
      rw [hprev]
      have hsucc : (⟨(j.val - 1) + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      have hker := congrFun hc_ker ⟨j.val - 1, by omega⟩
      simpa [Φ, hsucc] using hker
  -- Expand quadForm κbar W W' = ∑ m, c m^2 * (μ m^2 - 1) * ∫_{x₁}^κbar cos^2
  have hQ_exp : quadForm (lastNode x) W W' =
      ∑ m : Fin n, c m ^ 2 * (μ m ^ 2 - 1) * ∫ ξ in x₁..κbar, Real.cos (μ m * (κbar - ξ)) ^ 2 := by
    rw [hLx]; unfold quadForm
    have hfun : (fun ξ => W' ξ ^ 2 - W ξ ^ 2) =
        fun ξ => ∑ j : Fin n, ∑ k : Fin n, (c j * c k) * (w' j ξ * w' k ξ - w j ξ * w k ξ) := by
      ext ξ; dsimp [W, W']; rw [sq, sq, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hint_jk : ∀ j k : Fin n,
        IntervalIntegrable (fun ξ => (c j * c k) * (w' j ξ * w' k ξ - w j ξ * w k ξ)) volume 0 κbar := by
      intro j k
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hκbar_pos)]
      have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 κbar)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      obtain ⟨Bj, hBj⟩ := hw'_bd j
      obtain ⟨Bk, hBk⟩ := hw'_bd k
      obtain ⟨Cj, hCj⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 κbar) (hw_cont j).continuousOn
      obtain ⟨Ck, hCk⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 κbar) (hw_cont k).continuousOn
      have hmeas : Measurable (fun ξ => (c j * c k) * (w' j ξ * w' k ξ - w j ξ * w k ξ)) :=
        measurable_const.mul (((hw'_meas j).mul (hw'_meas k)).sub ((hw_cont j).measurable.mul (hw_cont k).measurable))
      refine (integrable_const (|c j * c k| * (max Bj 0 * max Bk 0 + max Cj 0 * max Ck 0))).mono'
        hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
      have hξIcc : ξ ∈ Set.Icc 0 κbar := ⟨le_of_lt hξ.1, hξ.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |w' j ξ * w' k ξ - w j ξ * w k ξ|
          ≤ |w' j ξ * w' k ξ| + |w j ξ * w k ξ| := abs_sub _ _
        _ = |w' j ξ| * |w' k ξ| + |w j ξ| * |w k ξ| := by rw [abs_mul, abs_mul]
        _ ≤ max Bj 0 * max Bk 0 + max Cj 0 * max Ck 0 :=
            add_le_add
              (mul_le_mul (le_trans (hBj ξ hξIcc) (le_max_left _ _)) (le_trans (hBk ξ hξIcc) (le_max_left _ _))
                (abs_nonneg _) (le_max_right _ _))
              (mul_le_mul (le_trans (by simpa [Real.norm_eq_abs] using hCj ξ hξIcc) (le_max_left _ _))
                (le_trans (by simpa [Real.norm_eq_abs] using hCk ξ hξIcc) (le_max_left _ _))
                (abs_nonneg _) (le_max_right _ _))
    have hi_outer : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        IntervalIntegrable (fun ξ => ∑ k : Fin n, (c j * c k) * (w' j ξ * w' k ξ - w j ξ * w k ξ)) volume 0 κbar :=
      fun j _ => by
        have heq_f : (fun ξ => ∑ k : Fin n, (c j * c k) * (w' j ξ * w' k ξ - w j ξ * w k ξ)) =
            ∑ k : Fin n, fun ξ => (c j * c k) * (w' j ξ * w' k ξ - w j ξ * w k ξ) := by
          ext ξ; simp [Finset.sum_apply]
        rw [heq_f]
        exact IntervalIntegrable.sum (Finset.univ : Finset (Fin n)) fun k _ => hint_jk j k
    rw [hfun, intervalIntegral.integral_finsetSum hi_outer]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_finsetSum fun k _ => hint_jk j k]
    rw [Finset.sum_eq_single j]
    · rw [intervalIntegral.integral_const_mul, hQ_bilin j j, sq]
      have hsq : (∫ ξ in x₁..κbar, Real.cos (μ j * (κbar - ξ)) * Real.cos (μ j * (κbar - ξ))) =
          ∫ ξ in x₁..κbar, Real.cos (μ j * (κbar - ξ)) ^ 2 :=
        intervalIntegral.integral_congr fun ξ _ => (sq _).symm
      rw [hsq]; ring
    · intro k _ hkj
      rw [intervalIntegral.integral_const_mul, horth_Q j k hkj.symm, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  -- Show there is some m₀ with c m₀ ≠ 0 and μ m₀ < 1!
  have hex_neg_mode : ∃ m₀ : Fin n, c m₀ ≠ 0 ∧ μ m₀ < 1 := by
    rcases lt_or_eq_of_le hx₁_le with hlt | heq
    · obtain ⟨m₀, hm₀⟩ : ∃ m : Fin n, c m ≠ 0 := by
        by_contra hall; push Not at hall; exact hc_ne (funext hall)
      by_cases hlast_m : m₀.val + 1 < n
      · exact ⟨m₀, hm₀, hμ_lt_init m₀ hlast_m⟩
      · have hmeq : m₀ = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        exact ⟨m₀, hm₀, hmeq ▸ hμ_last_lt hlt⟩
    · -- x₁ = kappa0 and α ≠ alphaStar n: if all c m = 0 for m < n - 1, then w_{n-1} ∈ V(x) forces α = alphaStar n!
      by_contra hnone
      push Not at hnone
      have hc_init0 : ∀ m : Fin n, m.val + 1 < n → c m = 0 := fun m hm => by
        by_contra hne; exact absurd (hμ_lt_init m hm) (not_lt.mpr (hnone m hne))
      let last : Fin n := ⟨n - 1, by omega⟩
      have hc_last_ne : c last ≠ 0 := by
        intro h0; apply hc_ne; ext m
        by_cases hm : m.val + 1 < n
        · exact hc_init0 m hm
        · have : m = last := Fin.ext (by dsimp [last]; omega)
          rw [this]; exact h0
      have hW_eq_last : ∀ ξ : ℝ, W ξ = c last * w last ξ := fun ξ => by
        dsimp [W]; rw [Finset.sum_eq_single last]
        · intro m _ hml
          have hm : m.val + 1 < n := by
            have : m.val ≠ n - 1 := fun e => hml (Fin.ext (by dsimp [last]; exact e))
            omega
          rw [hc_init0 m hm, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ last) hm
      -- Therefore ∫_{kappa0}^{x_j} w last = 0 for every j : Fin n!
      have hint_last : ∀ j : Fin n, ∫ ξ in x₁..x j, w last ξ = 0 := by
        intro j
        rcases j with ⟨jv, hjv⟩
        induction jv with
        | zero => exact intervalIntegral.integral_same
        | succ r ih =>
          have hstep : ∫ ξ in x ⟨r, by omega⟩..x ⟨r + 1, hjv⟩, w last ξ = 0 := by
            have hm := hW_means ⟨r + 1, hjv⟩
            have hp : prevNode x ⟨r + 1, hjv⟩ = x ⟨r, by omega⟩ := by unfold prevNode; simp
            rw [hp] at hm
            have hc1 : (∫ ξ in x ⟨r, by omega⟩..x ⟨r + 1, hjv⟩, W ξ) =
                c last * ∫ ξ in x ⟨r, by omega⟩..x ⟨r + 1, hjv⟩, w last ξ := by
              rw [← intervalIntegral.integral_const_mul]
              exact intervalIntegral.integral_congr fun ξ _ => hW_eq_last ξ
            rw [hc1] at hm
            exact (mul_eq_zero.mp hm).resolve_left hc_last_ne
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            ((hw_cont last).intervalIntegrable (μ := volume) x₁ (x ⟨r, by omega⟩))
            ((hw_cont last).intervalIntegrable (μ := volume) (x ⟨r, by omega⟩) (x ⟨r + 1, hjv⟩))
          rw [← hadd, ih (by omega), hstep, zero_add]
      -- Compute ∫_{kappa0}^{x_j} w last = (-1)^(n-1) * sin(x_j - kappa0)
      have hsin0 : ∀ j : Fin n, Real.sin (x j - kappa0) = 0 := by
        intro j
        have hμ1 : μ last = 1 := hμ_last_eq heq
        have hcongr : ∫ ξ in x₁..x j, w last ξ = ∫ ξ in kappa0..x j, Real.cos (κbar - ξ) := by
          rw [heq]
          have hle_j : kappa0 ≤ x j := by
            rw [← heq]; exact hx_mono.monotone (show (⟨0, hn1⟩ : Fin n) ≤ j from Nat.zero_le j.val)
          rw [intervalIntegral.integral_of_le hle_j, intervalIntegral.integral_of_le hle_j]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun ξ hξ => ?_
          rw [hw_right last ξ (heq.symm ▸ hξ.1), hμ1, one_mul]
        have hval : ∫ ξ in kappa0..x j, Real.cos (κbar - ξ) = (-1 : ℝ) ^ (n - 1) * Real.sin (x j - kappa0) := by
          have hcos_eq : ∀ ξ : ℝ, Real.cos (κbar - ξ) = (-1 : ℝ) ^ (n - 1) * Real.cos (ξ - kappa0) := fun ξ => by
            have h1 : κbar - ξ = (-(ξ - kappa0)) + ((n - 1 : ℕ) : ℝ) * Real.pi := by
              dsimp [κbar]; rw [Nat.cast_sub hn1, Nat.cast_one]; ring
            rw [h1, cos_add_nat_mul_pi, Real.cos_neg]
          have hcongr2 : ∫ ξ in kappa0..x j, Real.cos (κbar - ξ) =
              (-1 : ℝ) ^ (n - 1) * ∫ ξ in kappa0..x j, Real.cos (ξ - kappa0) := by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun ξ _ => hcos_eq ξ
          rw [hcongr2]
          have hd : ∀ ξ : ℝ, HasDerivAt (fun s => Real.sin (s - kappa0)) (Real.cos (ξ - kappa0)) ξ := fun ξ => by
            have h1 := (Real.hasDerivAt_sin (ξ - kappa0)).comp ξ ((hasDerivAt_id' ξ).sub_const kappa0)
            simpa [Function.comp_def] using h1
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := kappa0) (b := x j)
            (fun ξ _ => hd ξ) ((Real.continuous_cos.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
          rw [sub_self, Real.sin_zero, sub_zero] at hftc
          rw [hftc]
        have h0 := hint_last j
        rw [hcongr, hval] at h0
        exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (by norm_num))
      -- Extract strictly increasing integers m j with x j - kappa0 = m j * π, m 0 = 0, m (n-1) = n - 1
      have hex_int : ∀ j : Fin n, ∃ m : ℤ, x j - kappa0 = (m : ℝ) * Real.pi := fun j => by
        obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp (hsin0 j)
        exact ⟨m, hm.symm⟩
      choose mj hmj using hex_int
      have hmj_mono : StrictMono mj := by
        intro i j hij
        have hlt : (mj i : ℝ) * Real.pi < (mj j : ℝ) * Real.pi := by
          rw [← hmj i, ← hmj j]; linarith [hx_mono hij]
        have hlt_r : (mj i : ℝ) < (mj j : ℝ) := lt_of_mul_lt_mul_right hlt (le_of_lt Real.pi_pos)
        exact_mod_cast hlt_r
      have hmj0 : mj ⟨0, hn1⟩ = 0 := by
        have h := hmj ⟨0, hn1⟩
        have h0 : x ⟨0, hn1⟩ - kappa0 = 0 := by change x₁ - kappa0 = 0; linarith
        rw [h0] at h
        have hmr : (mj ⟨0, hn1⟩ : ℝ) = 0 := (mul_eq_zero.mp h.symm).resolve_right (ne_of_gt Real.pi_pos)
        exact_mod_cast hmr
      have hmj_last : mj last = (n - 1 : ℕ) := by
        have h := hmj last
        have h1 : x last - kappa0 = ((n - 1 : ℕ) : ℝ) * Real.pi := by
          dsimp [last]; rw [hx_last]; dsimp [κbar]; rw [Nat.cast_sub hn1, Nat.cast_one]; ring
        rw [h1] at h
        have hmr : (mj last : ℝ) = ((n - 1 : ℕ) : ℝ) :=
          mul_right_cancel₀ (ne_of_gt Real.pi_pos) h.symm
        exact_mod_cast hmr
      have hmj_ge : ∀ j : Fin n, (j.val : ℤ) ≤ mj j := by
        intro j; rcases j with ⟨jv, hjv⟩
        induction jv with
        | zero => simp [hmj0]
        | succ r ih =>
          have hlt := hmj_mono (show (⟨r, by omega⟩ : Fin n) < ⟨r + 1, hjv⟩ by show r < r + 1; omega)
          have ihr := ih (by omega)
          dsimp only at ihr ⊢
          omega
      have hmj_le : ∀ j : Fin n, mj j ≤ (j.val : ℤ) := by
        have hdown : ∀ d : ℕ, (hd : d < n) → mj ⟨n - 1 - d, by omega⟩ ≤ ((n - 1 - d : ℕ) : ℤ) := by
          intro d
          induction d with
          | zero =>
            intro _; have h := hmj_last; dsimp [last] at h; simpa using le_of_eq h
          | succ d ih =>
            intro hd
            have hlt := hmj_mono (show (⟨n - 1 - (d + 1), by omega⟩ : Fin n) < ⟨n - 1 - d, by omega⟩ by
              show n - 1 - (d + 1) < n - 1 - d; omega)
            have ihd := ih (by omega)
            omega
        intro j
        have hj : j = ⟨n - 1 - (n - 1 - j.val), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hj]
        exact hdown (n - 1 - j.val) (by omega)
      -- Therefore α = alphaStar n, contradiction!
      apply hα_star; ext j
      have hmeq : mj j = (j.val : ℤ) := le_antisymm (hmj_le j) (hmj_ge j)
      have hxj : x j = kappa0 + (j.val : ℝ) * Real.pi := by
        have h := hmj j; rw [hmeq, Int.cast_natCast] at h; linarith
      unfold alphaStar
      have hmul : κbar * α j = kappa0 + (j.val : ℝ) * Real.pi := hxj
      rw [eq_div_iff (ne_of_gt hκbar_pos), mul_comm]
      exact hmul
  -- From hex_neg_mode, quadForm < 0 strictly!
  obtain ⟨m₀, hm₀_ne, hm₀_lt⟩ := hex_neg_mode
  have hQ_neg : quadForm (lastNode x) W W' < 0 := by
    rw [hQ_exp, ← Finset.add_sum_erase _ _ (Finset.mem_univ m₀)]
    have hm₀_neg : c m₀ ^ 2 * (μ m₀ ^ 2 - 1) * ∫ ξ in x₁..κbar, Real.cos (μ m₀ * (κbar - ξ)) ^ 2 < 0 := by
      have h1 : 0 < c m₀ ^ 2 := sq_pos_of_ne_zero hm₀_ne
      have h2 : μ m₀ ^ 2 - 1 < 0 := by nlinarith [(hμ_bd m₀).1]
      have h3 : 0 < ∫ ξ in x₁..κbar, Real.cos (μ m₀ * (κbar - ξ)) ^ 2 := hcos_sq_pos m₀
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) h3
    have hrest : ∑ m ∈ Finset.univ.erase m₀,
        c m ^ 2 * (μ m ^ 2 - 1) * ∫ ξ in x₁..κbar, Real.cos (μ m * (κbar - ξ)) ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun m _ => by
        have h1 : 0 ≤ c m ^ 2 := sq_nonneg _
        have h2 : μ m ^ 2 - 1 ≤ 0 := by nlinarith [(hμ_bd m).1, (hμ_bd m).2]
        have h3 : 0 ≤ ∫ ξ in x₁..κbar, Real.cos (μ m * (κbar - ξ)) ^ 2 := le_of_lt (hcos_sq_pos m)
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1 h2) h3
    linarith
  obtain ⟨t, ht0, ht1, hdet0⟩ :=
    exists_det_eq_zero_strict_of_neg_quadForm hn1 hx_pos0 hx_mono hW'_meas hW'_bd hW_int_eq hW_means hQ_neg
  refine ⟨t * κbar, mul_pos ht0 hκbar_pos, by nlinarith, ?_, fun _ => by nlinarith⟩
  simpa [x, mul_assoc] using hdet0

/-! ### Public Main Theorem T4 -/

@[expose] public section

/-- **Theorem T4 (`part4_first_mass_horizon`).** -/
theorem part4_first_mass_horizon {n : ℕ} (hn : 1 ≤ n) :
    (∀ α : Fin n → ℝ, StrictMono α → 0 < α ⟨0, hn⟩ → α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 1 →
      α ⟨0, hn⟩ ≤ alphaStar n ⟨0, hn⟩ →
      ∃ ν : ℝ, 0 < ν ∧ ν ≤ kappa0 + ((n : ℝ) - 1) * Real.pi ∧
        (deltaMat (fun i => ν * α i)).det = 0 ∧
        (α ≠ alphaStar n → ν < kappa0 + ((n : ℝ) - 1) * Real.pi)) ∧
    (∀ α β : Fin n → ℝ, IsAdmissible α β → α ⟨0, hn⟩ ≤ alphaStar n ⟨0, hn⟩ →
      kappaCritActive α β ≤ kappa0 + ((n : ℝ) - 1) * Real.pi ∧
      kappaCritStrict α β ≤ kappa0 + ((n : ℝ) - 1) * Real.pi ∧
      ((α ≠ alphaStar n ∨ 2 ≤ n) →
        kappaCritActive α β < kappa0 + ((n : ℝ) - 1) * Real.pi ∧
        kappaCritStrict α β < kappa0 + ((n : ℝ) - 1) * Real.pi)) := by
  by_cases hn1 : n = 1
  · subst hn1
    constructor
    · intro α _ _ hlast _
      have h0 : α (0 : Fin 1) = 1 := hlast
      have hα_eq : α = alphaStar 1 := by
        ext i; have hi : i = (0 : Fin 1) := Subsingleton.elim i _; rw [hi, h0]
        unfold alphaStar; simp [ne_of_gt kappa0_pos]
      refine ⟨kappa0, kappa0_pos, by simp, ?_, fun hne => absurd hα_eq hne⟩
      rw [Matrix.det_fin_one]; unfold deltaMat
      simp only [Matrix.of_apply, le_refl, ↓reduceIte, h0, mul_one, sub_self, Real.sin_zero, add_zero]
      exact Delta1_kappa0
    · intro α β hadm _
      have hint : IsInterior α β := by
        refine ⟨fun i j hij => absurd (Subsingleton.elim i j ▸ hij) (lt_irrefl _), ?_, hadm.2.2.1, fun i hi => by omega⟩
        intro i; rw [(hadm.2.2.1 i (by omega)).1]; exact ⟨zero_lt_one, le_rfl⟩
      have hcrit := kappaCritStrict_fin1 α β hint
      have hact := kappaCritActive_eq_kappaCritStrict_of_isInterior le_rfl hint
      have hα_eq : α = alphaStar 1 := by
        ext i; have hi : i = (0 : Fin 1) := Subsingleton.elim i _
        rw [hi, (hadm.2.2.1 (0 : Fin 1) rfl).1]; unfold alphaStar; simp [ne_of_gt kappa0_pos]
      refine ⟨by simp [hact, hcrit], by simp [hcrit], fun hor => ?_⟩
      rcases hor with hne | h2
      · exact absurd hα_eq hne
      · omega
  · have hn2 : 2 ≤ n := by omega
    set κbar : ℝ := kappa0 + ((n : ℝ) - 1) * Real.pi
    have hκbar_pos : 0 < κbar := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [kappa0_pos, Real.pi_pos]
    constructor
    · intro α hmono hpos0 hlast hle0
      exact part4_det_zero_ge_two hn2 hmono hpos0 hlast hle0
    · intro α β hadm hle0
      have hstrict_both : kappaCritActive α β < κbar ∧ kappaCritStrict α β < κbar := by
        by_cases hint : IsInterior α β
        · have hact_eq := kappaCritActive_eq_kappaCritStrict_of_isInterior hn hint
          by_cases hα_star : α = alphaStar n
          · subst hα_star
            have hna := part2_non_attainment_at_alphaStar hn2 β hadm
            exact ⟨hna.2.2, hna.2.1⟩
          · obtain ⟨ν, hν0, _, hdet0, hν_lt⟩ := part4_det_zero_ge_two hn2 hint.1
              (hint.2.1 ⟨0, hn⟩).1 (hint.2.2.1 ⟨n - 1, by omega⟩ (by simp; omega)).1 hle0
            have hν_strict : ν < κbar := hν_lt hα_star
            have hdetM : (influenceMat α β ν).det = 0 := by
              unfold influenceMat; rw [Matrix.det_mul, hdet0, zero_mul]
            have hle_crit := kappaCritStrict_le_of_not_stable hν0 (not_isStableMatrix_of_det_eq_zero hn hdetM)
            exact ⟨by rw [hact_eq]; exact lt_of_le_of_lt hle_crit hν_strict, lt_of_le_of_lt hle_crit hν_strict⟩
        · have h3 := (part3_universal_upper_bound_and_sandwich hn).2.1 hn2 α β hadm hint
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hstr⟩ := degenerate_boundary_reduction hn2 α β hadm hint
          exact ⟨lt_trans h3.1 h3.2, hstr.symm ▸ hκbar_pos⟩
      exact ⟨le_of_lt hstrict_both.1, le_of_lt hstrict_both.2, fun _ => hstrict_both⟩

end

end FollowerLoadColumn
