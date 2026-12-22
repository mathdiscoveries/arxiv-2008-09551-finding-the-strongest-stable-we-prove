/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FollowerLoadColumn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Statement-Fidelity Sanity Witnesses and Definition Calibration Checks

Verifies:
1. Canonical non-vacuity / outer-binder inhabitation witnesses for all quantified
   compared theorems (`degenerate_boundary_reduction`,
   `part1_banded_factorization_and_minors`, `part1_variational_equivalence`,
   `part2_non_attainment_at_alphaStar`, `part3_universal_upper_bound_and_sandwich`,
   and `part4_first_mass_horizon`);
2. Affirmative and negative behavioral calibration tests covering all 28
   project-local definitions exposed on the `Challenge.lean` surface.
-/

@[expose] public section

namespace FollowerLoadColumn.Sanity

open MeasureTheory

private lemma isInterior_fin1_unit :
    IsInterior ![(1 : ℝ)] ![Real.pi / 4] :=
  ⟨fun i j hij => absurd (Subsingleton.elim i j ▸ hij) (lt_irrefl _),
   fun i => by fin_cases i; simp,
   fun i _ => by fin_cases i; simp,
   fun i hi => by omega⟩

/-! ### 1. Definition calibration: `Delta1`, `kappaRoot`, `kappa0`, `alphaStar` -/

/-- Affirmative `Delta1` calibration: `Δ₁(0) = 0`. -/
lemma sanity_Delta1_zero : Delta1 0 = 0 := by
  unfold Delta1; simp

/-- Negative `Delta1` calibration: `Δ₁(π/2) = 1 ≠ 0`. -/
lemma sanity_Delta1_pi_div_two_ne_zero : Delta1 (Real.pi / 2) ≠ 0 := by
  unfold Delta1; simp

/-- Affirmative `kappaRoot` calibration: `π < κ₀ = kappaRoot 0`. -/
lemma sanity_kappaRoot_zero_gt_pi : Real.pi < kappaRoot 0 :=
  kappa0_gt_pi

/-- Negative `kappaRoot` calibration: `kappaRoot 0 ≠ 0`. -/
lemma sanity_kappaRoot_zero_ne_zero : kappaRoot 0 ≠ 0 :=
  ne_of_gt kappa0_pos

/-- Affirmative `kappa0` calibration: `0 < κ₀`. -/
lemma sanity_kappa0_pos : 0 < kappa0 :=
  kappa0_pos

/-- Negative `kappa0` calibration: `κ₀ ≠ 0`. -/
lemma sanity_kappa0_ne_zero : kappa0 ≠ 0 :=
  ne_of_gt kappa0_pos

/-- Affirmative `alphaStar` calibration: the tip coordinate `α*_2(1) = 1`. -/
lemma sanity_alphaStar_fin2_last : alphaStar 2 1 = 1 := by
  unfold alphaStar
  have hden : kappa0 + ((2 : ℕ) - 1 : ℝ) * Real.pi = kappa0 + Real.pi := by norm_num
  have hpos : 0 < kappa0 + Real.pi := by linarith [kappa0_pos, Real.pi_pos]
  simp only [Fin.val_one, Nat.cast_one, one_mul, hden]
  exact div_self (ne_of_gt hpos)

/-- Negative `alphaStar` calibration: the first mass site `α*_2(0) ≠ 1`. -/
lemma sanity_alphaStar_fin2_zero_ne_one : alphaStar 2 0 ≠ 1 := by
  unfold alphaStar
  have hden : kappa0 + ((2 : ℕ) - 1 : ℝ) * Real.pi = kappa0 + Real.pi := by norm_num
  have hpos : 0 < kappa0 + Real.pi := by linarith [kappa0_pos, Real.pi_pos]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, hden]
  intro h
  have h1 := (div_eq_one_iff_eq (ne_of_gt hpos)).mp h
  linarith [Real.pi_pos]

/-! ### 2. Definition calibration: `IsAdmissible`, `IsInterior`, `IsReducedConfig` -/

/-- Affirmative `IsInterior` witness for `n = 2`: `α = (1/2, 1)`, `β = (π/4, π/4)`. -/
lemma sanity_isInterior_fin2 :
    IsInterior ![(1 : ℝ) / 2, 1] ![Real.pi / 4, Real.pi / 4] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
    norm_num
  · intro i; fin_cases i <;> simp
    norm_num
  · intro i hi; fin_cases i
    · simp at hi
    · simp
  · intro i hi; fin_cases i
    · simp; exact ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · simp at hi

/-- Affirmative `IsAdmissible` and boundary witness for `n = 2` (merged tip mass):
`α = (1, 1)`, `β = (π/4, π/4)`. -/
lemma sanity_boundary_tip_merge_fin2 :
    IsAdmissible ![(1 : ℝ), 1] ![Real.pi / 4, Real.pi / 4] ∧
    ¬ IsInterior ![(1 : ℝ), 1] ![Real.pi / 4, Real.pi / 4] := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j _; fin_cases i <;> fin_cases j <;> simp
  · intro i; fin_cases i <;> simp
  · intro i hi; fin_cases i
    · simp at hi
    · simp
  · intro i hi; fin_cases i
    · simp; exact ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · simp at hi
  · intro hint
    have hlt := hint.1 (show (0 : Fin 2) < 1 by decide)
    simp at hlt

/-- Negative `IsInterior` calibration: merged tip configuration `α = (1, 1)` is not interior. -/
lemma sanity_not_isInterior_tip_merge_fin2 :
    ¬ IsInterior ![(1 : ℝ), 1] ![Real.pi / 4, Real.pi / 4] :=
  sanity_boundary_tip_merge_fin2.2

/-- Negative `IsAdmissible` calibration: `α = (2, 1)` violates monotonicity and `α ≤ 1`. -/
lemma sanity_not_isAdmissible_out_of_range :
    ¬ IsAdmissible ![(2 : ℝ), 1] ![Real.pi / 4, Real.pi / 4] := by
  intro hadm
  have h := (hadm.2.1 0).2
  simp at h

/-- Affirmative `IsReducedConfig` calibration with merged tip-mass scale `s = 2`:
`α = (1, 1)`, `β = (π/4, π/4)` reduces to `m = 1`, `αr = (1)`, `βr = (π/4)`, `s = 2`. -/
lemma sanity_isReducedConfig_tip_merge :
    IsReducedConfig ![(1 : ℝ), 1] ![Real.pi / 4, Real.pi / 4] ![(1 : ℝ)] ![Real.pi / 4] 2 := by
  refine ⟨isInterior_fin1_unit, by norm_num, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
      Fin.exists_fin_one, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.tan_pi_div_four]
    constructor
    · rintro rfl; exact Or.inl ⟨⟨zero_lt_one, zero_lt_one⟩, rfl⟩
    · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> rfl
  · intro r; fin_cases r
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp [Real.tan_pi_div_four]
    norm_num

/-- Negative `IsReducedConfig` calibration: `s = 1` fails mass conservation for merged tip masses. -/
lemma sanity_not_isReducedConfig_wrong_scale :
    ¬ IsReducedConfig ![(1 : ℝ), 1] ![Real.pi / 4, Real.pi / 4] ![(1 : ℝ)] ![Real.pi / 4] 1 := by
  intro hred
  have h := hred.2.2.2 0
  rw [Finset.sum_filter, Fin.sum_univ_two] at h
  simp [Real.tan_pi_div_four] at h

/-! ### 3. Definition calibration: `deltaMat`, `influenceMat`, `elemSymm`, `IsStableMatrix`, `IsActiveStable` -/

/-- Affirmative `deltaMat` calibration: `Δ(![0])_{0,0} = 0`. -/
lemma sanity_deltaMat_zero : deltaMat ![(0 : ℝ)] 0 0 = 0 := by
  unfold deltaMat; simp

/-- Negative `deltaMat` calibration: `Δ(![π/2])_{0,0} = 1 ≠ 0`. -/
lemma sanity_deltaMat_pi_div_two_ne_zero : deltaMat ![Real.pi / 2] 0 0 ≠ 0 := by
  unfold deltaMat; simp

/-- Affirmative `influenceMat` calibration: `M(![1], ![π/4], 0)_{0,0} = 0`. -/
lemma sanity_influenceMat_zero :
    influenceMat ![(1 : ℝ)] ![Real.pi / 4] 0 0 0 = 0 := by
  unfold influenceMat deltaMat; simp

/-- Negative `influenceMat` calibration: `M(![1], ![π/4], π/2)_{0,0} = 1 ≠ 0`. -/
lemma sanity_influenceMat_pi_div_two_ne_zero :
    influenceMat ![(1 : ℝ)] ![Real.pi / 4] (Real.pi / 2) 0 0 ≠ 0 := by
  unfold influenceMat deltaMat
  simp [Matrix.mul_diagonal, Real.tan_pi_div_four]

/-- Affirmative `elemSymm` calibration: `e₁(I₁) = 1`. -/
lemma sanity_elemSymm_one :
    elemSymm (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 = 1 := by
  unfold elemSymm
  have hcp : (1 : Matrix (Fin 1) (Fin 1) ℝ).charpoly = Polynomial.X - 1 := by
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_one]; simp
  rw [hcp]; simp

/-- Negative `elemSymm` calibration: `e₁(0₁) = 0 ≠ 1`. -/
lemma sanity_elemSymm_zero_ne_one :
    elemSymm (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 ≠ 1 := by
  unfold elemSymm
  have hcp : (0 : Matrix (Fin 1) (Fin 1) ℝ).charpoly = Polynomial.X := by
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_one]; simp
  rw [hcp]; simp

/-- Affirmative `IsStableMatrix` calibration: the `1 × 1` identity matrix `[[1]]` is stable. -/
lemma sanity_isStableMatrix_one :
    IsStableMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hcp : (1 : Matrix (Fin 1) (Fin 1) ℝ).charpoly = Polynomial.X - 1 := by
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_one]; simp
  constructor
  · intro z hz
    rw [hcp, map_sub, Polynomial.aeval_X, map_one, sub_eq_zero] at hz
    rw [hz]; simp
  · intro z v hv
    rw [LinearMap.mem_ker] at hv ⊢
    ext i; fin_cases i
    let T : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) :=
      Matrix.toLin' ((1 : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofReal) - z • LinearMap.id
    have hact : ∀ u : Fin 1 → ℂ, T u 0 = (1 - z) * u 0 := fun u => by
      dsimp [T]
      simp [Matrix.mulVec, dotProduct]
      ring
    have hv0 : ((T ^ 2) v) 0 = 0 := congrFun hv 0
    rw [sq, Module.End.mul_apply, hact, hact] at hv0
    have hsq : (1 - z) ^ 2 * v 0 = 0 := by linear_combination hv0
    change T v 0 = 0
    rcases mul_eq_zero.mp hsq with h1 | h2
    · rw [hact, sq_eq_zero_iff.mp h1, zero_mul]
    · rw [hact, h2, mul_zero]

/-- Negative `IsStableMatrix` calibration 1: the `1 × 1` zero matrix is NOT stable (zero eigenvalue). -/
lemma sanity_not_isStableMatrix_zero :
    ¬ IsStableMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro hstab
  have hcp : (0 : Matrix (Fin 1) (Fin 1) ℝ).charpoly = Polynomial.X := by
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_one]; simp
  have h0 := (hstab.1 0 (by rw [hcp, Polynomial.aeval_X])).2
  simp at h0

/-- Negative `IsStableMatrix` calibration 2: the defective `2 × 2` Jordan block `[[1, 1], [0, 1]]`
has all eigenvalues real and positive (`1`), yet is NOT semisimple and fails `IsStableMatrix`. -/
lemma sanity_not_isStableMatrix_jordan_block :
    ¬ IsStableMatrix (!![(1 : ℝ), 1; 0, 1]) := by
  intro hstab
  set J : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1; 0, 1]
  let T : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    Matrix.toLin' (J.map Complex.ofReal) - (1 : ℂ) • LinearMap.id
  have hT : ∀ u : Fin 2 → ℂ, T u = ![u 1, 0] := fun u => by
    ext i; fin_cases i <;>
      simp [T, J, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hsemi : LinearMap.ker (T ^ 2) ≤ LinearMap.ker T := hstab.2 (1 : ℂ)
  let v : Fin 2 → ℂ := ![0, 1]
  have hv_ker2 : v ∈ LinearMap.ker (T ^ 2) := by
    rw [LinearMap.mem_ker, sq, Module.End.mul_apply, hT, hT]
    ext i; fin_cases i <;> simp [v]
  have hv_ker1 : v ∈ LinearMap.ker T := hsemi hv_ker2
  rw [LinearMap.mem_ker, hT] at hv_ker1
  have h0 := congrFun hv_ker1 0
  simp [v] at h0

/-- Affirmative `IsActiveStable` calibration: merged tip mass `α = (1, 1)` is active-stable at `κ = π/2`. -/
lemma sanity_isActiveStable_tip_merge :
    IsActiveStable ![(1 : ℝ), 1] ![Real.pi / 4, Real.pi / 4] (Real.pi / 2) := by
  refine ⟨1, ![(1 : ℝ)], ![Real.pi / 4], 2, sanity_isReducedConfig_tip_merge, ?_⟩
  have hM1 : influenceMat ![(1 : ℝ)] ![Real.pi / 4] (Real.pi / 2) = 1 := by
    ext i j; fin_cases i; fin_cases j
    unfold influenceMat deltaMat
    simp [Matrix.mul_diagonal, Real.tan_pi_div_four]
  rw [hM1]
  exact sanity_isStableMatrix_one

/-- Negative `IsActiveStable` calibration: single tip mass is NOT active-stable at `κ = κ₀` (`Δ₁(κ₀) = 0`). -/
lemma sanity_not_isActiveStable_kappa0 :
    ¬ IsActiveStable ![(1 : ℝ)] ![Real.pi / 4] kappa0 := by
  rintro ⟨m, αr, βr, s, hred, hstab⟩
  have himg : Finset.image αr Finset.univ = {(1 : ℝ)} := by
    rw [hred.2.2.1]
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.exists_fin_one, Matrix.cons_val_zero, Real.tan_pi_div_four, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · rintro rfl; exact ⟨⟨zero_lt_one, zero_lt_one⟩, rfl⟩
  have hm_ge : 1 ≤ m := by
    have h1 : (1 : ℝ) ∈ Finset.image αr Finset.univ := by rw [himg]; simp
    rcases Finset.mem_image.mp h1 with ⟨r, _, _⟩
    have := r.isLt; omega
  have hm_le : m ≤ 1 := by
    by_contra hgt
    have h0_mem : αr ⟨0, by omega⟩ ∈ Finset.image αr Finset.univ :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have h1_mem : αr ⟨1, by omega⟩ ∈ Finset.image αr Finset.univ :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [himg, Finset.mem_singleton] at h0_mem h1_mem
    have hlt := hred.1.1 (show (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩ by simp [Fin.lt_def])
    linarith
  have hm : m = 1 := le_antisymm hm_le hm_ge
  subst hm
  have hM0 : influenceMat αr βr kappa0 = 0 := by
    ext i j; fin_cases i; fin_cases j
    have hα : αr ⟨0, Nat.one_pos⟩ = 1 := (hred.1.2.2.1 ⟨0, Nat.one_pos⟩ rfl).1
    have hβ : βr ⟨0, Nat.one_pos⟩ = Real.pi / 4 := (hred.1.2.2.1 ⟨0, Nat.one_pos⟩ rfl).2
    unfold influenceMat deltaMat
    simp only [Matrix.mul_diagonal, Matrix.of_apply, le_refl, ↓reduceIte, sub_self, Real.sin_zero,
      add_zero, Matrix.zero_apply]
    rw [hα, hβ, mul_one, Real.tan_pi_div_four, mul_one]
    exact Delta1_kappa0
  rw [hM0] at hstab
  exact sanity_not_isStableMatrix_zero hstab

/-! ### 4. Definition calibration: `kappaCritStrict`, `kappaCritActive`, `kappaStar*` -/

/-- Affirmative `kappaCritStrict` calibration: `n = 1` attains `κ_crit = κ₀`. -/
lemma sanity_kappaCritStrict_fin1 :
    kappaCritStrict ![(1 : ℝ)] ![Real.pi / 4] = kappa0 :=
  part2_det_pos_and_lower_bound.2.1 _ _ isInterior_fin1_unit

/-- Negative `kappaCritStrict` calibration: merged tip mass has strict critical load `0 ≠ κ₀`. -/
lemma sanity_kappaCritStrict_tip_merge_ne_kappa0 :
    kappaCritStrict ![(1 : ℝ), 1] ![Real.pi / 4, Real.pi / 4] ≠ kappa0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hzero⟩ :=
    degenerate_boundary_reduction (n := 2) le_rfl _ _
      sanity_boundary_tip_merge_fin2.1 sanity_boundary_tip_merge_fin2.2
  rw [hzero]
  exact ne_of_lt kappa0_pos

/-- Affirmative `kappaCritActive` calibration: merged tip mass has active critical load `κ₀`. -/
lemma sanity_kappaCritActive_tip_merge :
    kappaCritActive ![(1 : ℝ), 1] ![Real.pi / 4, Real.pi / 4] = kappa0 := by
  obtain ⟨m, αr, βr, _s, hm1, hmlt, hred, _, _, hact, _⟩ :=
    degenerate_boundary_reduction (n := 2) le_rfl _ _
      sanity_boundary_tip_merge_fin2.1 sanity_boundary_tip_merge_fin2.2
  have hm : m = 1 := by omega
  subst hm
  rw [hact]
  exact part2_det_pos_and_lower_bound.2.1 αr βr hred.1

/-- Negative `kappaCritActive` calibration: merged tip mass has active critical load `κ₀ ≠ 0`. -/
lemma sanity_kappaCritActive_tip_merge_ne_zero :
    kappaCritActive ![(1 : ℝ), 1] ![Real.pi / 4, Real.pi / 4] ≠ 0 := by
  rw [sanity_kappaCritActive_tip_merge]
  exact ne_of_gt kappa0_pos

/-- Affirmative `kappaStarInterior` calibration: `κ*_interior(1) = κ₀`. -/
lemma sanity_kappaStarInterior_one : kappaStarInterior 1 = kappa0 :=
  part5_first_mass_horizon_and_exact_supremum_le_three.2.2.2.2.1

/-- Negative `kappaStarInterior` calibration: `κ*_interior(1) ≠ 0`. -/
lemma sanity_kappaStarInterior_one_ne_zero : kappaStarInterior 1 ≠ 0 := by
  rw [sanity_kappaStarInterior_one]; exact ne_of_gt kappa0_pos

/-- Affirmative `kappaStarStrict` calibration: `κ*_strict(1) = κ₀`. -/
lemma sanity_kappaStarStrict_one : kappaStarStrict 1 = kappa0 :=
  part5_first_mass_horizon_and_exact_supremum_le_three.2.2.2.1.1

/-- Negative `kappaStarStrict` calibration: `κ*_strict(1) ≠ 0`. -/
lemma sanity_kappaStarStrict_one_ne_zero : kappaStarStrict 1 ≠ 0 := by
  rw [sanity_kappaStarStrict_one]; exact ne_of_gt kappa0_pos

/-- Affirmative `kappaStarActive` calibration: `κ*_active(1) = κ₀`. -/
lemma sanity_kappaStarActive_one : kappaStarActive 1 = kappa0 :=
  part5_first_mass_horizon_and_exact_supremum_le_three.2.2.1.1

/-- Negative `kappaStarActive` calibration: `κ*_active(1) ≠ 0`. -/
lemma sanity_kappaStarActive_one_ne_zero : kappaStarActive 1 ≠ 0 := by
  rw [sanity_kappaStarActive_one]; exact ne_of_gt kappa0_pos

/-! ### 5. Definition calibration: `pFun`, `qFun`, `prevNode`, `lastNode`, `gapVec`, `prefixSum`, banded matrices, variational space -/

/-- Affirmative `pFun` calibration: `p(π/2) = 2/π`. -/
lemma sanity_pFun_pi_div_two : pFun (Real.pi / 2) = 2 / Real.pi := by
  unfold pFun
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
  field_simp [ne_of_gt Real.pi_pos]; ring

/-- Negative `pFun` calibration: `p(π/2) ≠ 0`. -/
lemma sanity_pFun_pi_div_two_ne_zero : pFun (Real.pi / 2) ≠ 0 := by
  rw [sanity_pFun_pi_div_two]
  positivity [Real.pi_pos]

/-- Affirmative `qFun` calibration: `q(π/2) = 1 - 2/π`. -/
lemma sanity_qFun_pi_div_two : qFun (Real.pi / 2) = 1 - 2 / Real.pi := by
  unfold qFun
  rw [Real.sin_pi_div_two]
  field_simp [ne_of_gt Real.pi_pos]

/-- Negative `qFun` calibration: `q(π/2) = 1 - 2/π ≠ 0`. -/
lemma sanity_qFun_pi_div_two_ne_zero : qFun (Real.pi / 2) ≠ 0 := by
  rw [sanity_qFun_pi_div_two]
  intro h
  have h1 : 2 / Real.pi = 1 := by linarith
  have h2 := (div_eq_one_iff_eq (ne_of_gt Real.pi_pos)).mp h1
  linarith [pi_bounds_cert.1]

/-- Affirmative `prevNode` calibration: `prevNode ![1, 3] 1 = 1`. -/
lemma sanity_prevNode_fin2 : prevNode ![(1 : ℝ), 3] 1 = 1 := by
  unfold prevNode; simp

/-- Negative `prevNode` calibration: `prevNode ![1, 3] 1 ≠ 0`. -/
lemma sanity_prevNode_fin2_ne_zero : prevNode ![(1 : ℝ), 3] 1 ≠ 0 := by
  rw [sanity_prevNode_fin2]; norm_num

/-- Affirmative `lastNode` calibration: `lastNode ![1] = 1`. -/
lemma sanity_lastNode_fin1 : lastNode ![(1 : ℝ)] = 1 := by
  unfold lastNode; simp

/-- Negative `lastNode` calibration: `lastNode ![1] ≠ 0`. -/
lemma sanity_lastNode_fin1_ne_zero : lastNode ![(1 : ℝ)] ≠ 0 := by
  rw [sanity_lastNode_fin1]; norm_num

/-- Affirmative calibration check for `gapVec` and `prefixSum` on `![1, 3]`. -/
lemma sanity_gapVec_prefixSum_fin2 :
    gapVec ![(1 : ℝ), 3] = ![(1 : ℝ), 2] ∧ prefixSum ![(1 : ℝ), 2] = ![(1 : ℝ), 3] := by
  constructor
  · ext i; fin_cases i
    · unfold gapVec prevNode; simp
    · unfold gapVec prevNode; simp; norm_num
  · ext i; fin_cases i
    · unfold prefixSum; rw [Finset.sum_filter, Fin.sum_univ_two]; simp
    · unfold prefixSum; rw [Finset.sum_filter, Fin.sum_univ_two]; simp; norm_num

/-- Negative `gapVec` calibration: second gap of `![1, 3]` is `2 ≠ 1`. -/
lemma sanity_gapVec_fin2_ne_one : gapVec ![(1 : ℝ), 3] 1 ≠ 1 := by
  unfold gapVec prevNode; simp; norm_num

/-- Negative `prefixSum` calibration: second prefix sum of `![1, 2]` is `3 ≠ 2`. -/
lemma sanity_prefixSum_fin2_ne_two : prefixSum ![(1 : ℝ), 2] 1 ≠ 2 := by
  unfold prefixSum; rw [Finset.sum_filter, Fin.sum_univ_two]; simp

/-- Affirmative `tridiagT` calibration: `T₁(![π/2])_{0,0} = 2/π`. -/
lemma sanity_tridiagT_fin1 : tridiagT ![Real.pi / 2] 0 0 = 2 / Real.pi := by
  unfold tridiagT; simp [sanity_pFun_pi_div_two]

/-- Negative `tridiagT` calibration: `T₁(![π/2])_{0,0} ≠ 0`. -/
lemma sanity_tridiagT_fin1_ne_zero : tridiagT ![Real.pi / 2] 0 0 ≠ 0 := by
  rw [sanity_tridiagT_fin1]; positivity [Real.pi_pos]

/-- Affirmative `lowerBanded` calibration: `L₁(![1])_{0,0} = 1`. -/
lemma sanity_lowerBanded_fin1 : lowerBanded ![(1 : ℝ)] 0 0 = 1 := by
  unfold lowerBanded; simp

/-- Negative `lowerBanded` calibration: `L₁(![1])_{0,0} ≠ 0`. -/
lemma sanity_lowerBanded_fin1_ne_zero : lowerBanded ![(1 : ℝ)] 0 0 ≠ 0 := by
  rw [sanity_lowerBanded_fin1]; norm_num

/-- Affirmative `upperBanded` calibration: `U₁(![π/2])_{0,0} = 1`. -/
lemma sanity_upperBanded_fin1 : upperBanded ![Real.pi / 2] 0 0 = 1 := by
  unfold upperBanded; simp [Real.sin_pi_div_two]

/-- Negative `upperBanded` calibration: `U₁(![π/2])_{0,0} ≠ 0`. -/
lemma sanity_upperBanded_fin1_ne_zero : upperBanded ![Real.pi / 2] 0 0 ≠ 0 := by
  rw [sanity_upperBanded_fin1]; norm_num

/-- Affirmative `InVariationalSpace` witness: `w(ξ) = sin(2π ξ)` on `[0, 1]` (`n = 1, x = ![1]`)
lies in `V(![1])` and is nonvanishing at `ξ = 1/4`. -/
lemma sanity_inVariationalSpace_nontrivial :
    InVariationalSpace ![(1 : ℝ)] (fun ξ => Real.sin (2 * Real.pi * ξ))
      (fun ξ => 2 * Real.pi * Real.cos (2 * Real.pi * ξ)) ∧
    ∃ ξ ∈ Set.Icc 0 (lastNode ![(1 : ℝ)]), Real.sin (2 * Real.pi * ξ) ≠ 0 := by
  have hL : lastNode ![(1 : ℝ)] = 1 := sanity_lastNode_fin1
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hL]
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hc : Continuous (fun ξ : ℝ => 2 * Real.pi * Real.cos (2 * Real.pi * ξ)) :=
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    refine MemLp.of_bound hc.aestronglyMeasurable (2 * Real.pi) ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity [Real.pi_pos])]
    exact mul_le_of_le_one_right (by positivity [Real.pi_pos]) (Real.abs_cos_le_one _)
  · intro ξ _
    have hd : ∀ t : ℝ, HasDerivAt (fun s => Real.sin (2 * Real.pi * s))
        (2 * Real.pi * Real.cos (2 * Real.pi * t)) t := fun t => by
      have h1 := (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t ((hasDerivAt_id' t).const_mul (2 * Real.pi))
      simpa [Function.comp_def, mul_comm] using h1
    have hc : Continuous (fun t : ℝ => 2 * Real.pi * Real.cos (2 * Real.pi * t)) :=
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := ξ)
      (fun t _ => hd t) (hc.intervalIntegrable 0 ξ)
    simp only [mul_zero, Real.sin_zero, sub_zero] at hftc
    exact hftc.symm
  · intro j; fin_cases j
    dsimp only
    have hp : prevNode ![(1 : ℝ)] ⟨0, Nat.one_pos⟩ = 0 := by unfold prevNode; simp
    have h1 : ![(1 : ℝ)] ⟨0, Nat.one_pos⟩ = 1 := rfl
    rw [hp, h1]
    have hd : ∀ t : ℝ, HasDerivAt (fun s => -(2 * Real.pi)⁻¹ * Real.cos (2 * Real.pi * s))
        (Real.sin (2 * Real.pi * t)) t := fun t => by
      have h1 := ((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t
        ((hasDerivAt_id' t).const_mul (2 * Real.pi))).const_mul (-(2 * Real.pi)⁻¹)
      refine h1.congr_deriv ?_
      have hne : 2 * Real.pi ≠ 0 := by positivity [Real.pi_pos]
      field_simp [hne]
    have hc : Continuous (fun t : ℝ => Real.sin (2 * Real.pi * t)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun t _ => hd t) (hc.intervalIntegrable 0 1)
    simp only [mul_one, mul_zero, Real.cos_two_pi, Real.cos_zero, sub_self] at hftc
    exact hftc
  · refine ⟨1 / 4, ⟨by norm_num, by rw [hL]; norm_num⟩, ?_⟩
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num

/-- Negative `InVariationalSpace` calibration: constant `w = 1, w' = 0` fails `w(0) = 0`. -/
lemma sanity_not_inVariationalSpace_const_one :
    ¬ InVariationalSpace ![(1 : ℝ)] (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) := by
  intro hV
  have hL : lastNode ![(1 : ℝ)] = 1 := sanity_lastNode_fin1
  have h0 := hV.2.1 0 ⟨le_rfl, by rw [hL]; norm_num⟩
  simp at h0

/-- Affirmative `quadForm` calibration: `Q(0) = 0` on `[0, 1]`. -/
lemma sanity_quadForm_zero : quadForm 1 (fun _ => 0) (fun _ => 0) = 0 := by
  unfold quadForm; simp

/-- Negative `quadForm` calibration: `Q` on `w = 0, w' = 1` over `[0, 1]` equals `1 ≠ 0`. -/
lemma sanity_quadForm_unit_ne_zero : quadForm 1 (fun _ => 0) (fun _ => 1) ≠ 0 := by
  unfold quadForm; simp

/-! ### 6. Canonical non-vacuity and outer-binder witnesses for quantified main theorems -/

/-- Full premise-set witness for `degenerate_boundary_reduction` (`n = 2`, merged tip mass). -/
theorem witness_degenerate_boundary_reduction :
    ∃ (n : ℕ) (_ : 2 ≤ n) (α : Fin n → ℝ) (β : Fin n → ℝ)
      (_ : IsAdmissible α β) (_ : ¬ IsInterior α β), True :=
  ⟨2, le_rfl, ![(1 : ℝ), 1], ![Real.pi / 4, Real.pi / 4],
    sanity_boundary_tip_merge_fin2.1, sanity_boundary_tip_merge_fin2.2, trivial⟩

/-- Full premise-set witness for `part1_banded_factorization_and_minors`
(`n = 2`, `x = ![1, 2]`, gap lengths `1 ∉ π ℕ₊`). -/
theorem witness_part1_banded_factorization_and_minors :
    ∃ (n : ℕ) (hn : 1 ≤ n) (x : Fin n → ℝ) (_ : 0 < x ⟨0, hn⟩) (_ : StrictMono x)
      (_ : ∀ (j : Fin n) (k : ℕ), 1 ≤ k → gapVec x j ≠ (k : ℝ) * Real.pi), True := by
  refine ⟨2, by omega, ![(1 : ℝ), 2], by simp, ?_, ?_, trivial⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro j k hk
    have hgap : gapVec ![(1 : ℝ), 2] j = 1 := by
      fin_cases j <;> (unfold gapVec prevNode; simp; try norm_num)
    rw [hgap]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hge : 2 ≤ (k : ℝ) * Real.pi := by nlinarith [Real.two_le_pi]
    linarith

/-- Full outer-premise witness for `part1_variational_equivalence` (`n = 1`, `x = ![1]`);
the inner variational space `InVariationalSpace ![1]` is additionally witnessed by
`sanity_inVariationalSpace_nontrivial`. -/
theorem witness_part1_variational_equivalence :
    ∃ (n : ℕ) (hn : 1 ≤ n) (x : Fin n → ℝ) (_ : 0 < x ⟨0, hn⟩) (_ : StrictMono x), True :=
  ⟨1, le_rfl, ![(1 : ℝ)], by simp,
    fun i j hij => absurd (Subsingleton.elim i j ▸ hij) (lt_irrefl _), trivial⟩

/-- Full premise-set witness for `part2_non_attainment_at_alphaStar`
(`n = 2`, `β = ![π/4, π/4]`). -/
theorem witness_part2_non_attainment_at_alphaStar :
    ∃ (n : ℕ) (_ : 2 ≤ n) (β : Fin n → ℝ) (_ : IsAdmissible (alphaStar n) β), True := by
  refine ⟨2, le_rfl, ![Real.pi / 4, Real.pi / 4], ?_, trivial⟩
  have hk0_nn : 0 ≤ kappa0 := le_of_lt kappa0_pos
  have hden' : kappa0 + ((2 : ℕ) - 1 : ℝ) * Real.pi = kappa0 + Real.pi := by norm_num
  have hden : 0 < kappa0 + Real.pi := by linarith [kappa0_pos, Real.pi_pos]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j
    · exact le_rfl
    · unfold alphaStar; rw [hden']
      apply div_le_div_of_nonneg_right _ (le_of_lt hden); simp; linarith [Real.pi_pos]
    · exact absurd hij (by decide)
    · exact le_rfl
  · intro i; fin_cases i
    · unfold alphaStar; rw [hden']; simp; constructor
      · exact div_nonneg hk0_nn (le_of_lt hden)
      · rw [div_le_one hden]; linarith [Real.pi_pos]
    · unfold alphaStar; rw [hden']; simp; rw [div_self (ne_of_gt hden)]; exact ⟨zero_le_one, le_rfl⟩
  · intro i hi; fin_cases i
    · simp at hi
    · unfold alphaStar; rw [hden']; simp; exact ne_of_gt hden
  · intro i hi; fin_cases i
    · simp; exact ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · simp at hi

/-- Outer-binder inhabitation witness (`n = 1 ≥ 1`) for
`part3_universal_upper_bound_and_sandwich`; inner `IsAdmissible` premises are
calibrated by `sanity_isInterior_fin2` and `sanity_boundary_tip_merge_fin2`. -/
theorem witness_part3_universal_upper_bound_and_sandwich :
    ∃ (n : ℕ) (_ : 1 ≤ n), True :=
  ⟨1, le_rfl, trivial⟩

/-- Outer-binder inhabitation witness (`n = 1 ≥ 1`) for `part4_first_mass_horizon`;
inner `alphaStar` and `IsAdmissible` premises are calibrated by
`sanity_alphaStar_fin2_last` and `witness_part2_non_attainment_at_alphaStar`. -/
theorem witness_part4_first_mass_horizon :
    ∃ (n : ℕ) (_ : 1 ≤ n), True :=
  ⟨1, le_rfl, trivial⟩

end FollowerLoadColumn.Sanity
