/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FollowerLoadColumn.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Small-Load Limit Matrix `G₀(x)` and Positive Definiteness

Defines the rescaled flexibility limit `G₀(x)_{ij} = min(x_i, x_j)² (3 max(x_i, x_j) - min(x_i, x_j)) / 6`,
proves `t⁻³ Δ(t x) → G₀(x)` as `t → 0⁺`, and proves `G₀(x)` is symmetric positive definite
(via its exact Gram representation `∫_0^L max(x_i - s, 0) max(x_j - s, 0) ds`), yielding `det G₀(x) > 0`.
-/

@[expose] public section

namespace FollowerLoadColumn

open Matrix MeasureTheory

/-- Rescaled zero-load flexibility matrix `G₀(x)`. -/
noncomputable def G0Mat {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (1 / 6 : ℝ) * (min (x i) (x j)) ^ 2 * (3 * max (x i) (x j) - min (x i) (x j))

lemma G0Mat_isHermitian {n : ℕ} (x : Fin n → ℝ) : (G0Mat x).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, G0Mat, Matrix.of_apply, min_comm, max_comm]

lemma integral_max_sub_mul_max_sub {a b L : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (haL : a ≤ L) (_hbL : b ≤ L) :
    ∫ s in (0 : ℝ)..L, max (a - s) 0 * max (b - s) 0 =
      (1 / 6 : ℝ) * (min a b) ^ 2 * (3 * max a b - min a b) := by
  set m := min a b
  have hm0 : 0 ≤ m := le_min ha0 hb0
  have hmL : m ≤ L := le_trans (min_le_left a b) haL
  have hcont : Continuous (fun s : ℝ => max (a - s) 0 * max (b - s) 0) :=
    ((continuous_const.sub continuous_id).max continuous_const).mul
      ((continuous_const.sub continuous_id).max continuous_const)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 m) (hcont.intervalIntegrable m L)]
  have hzero : ∫ s in m..L, max (a - s) 0 * max (b - s) 0 = 0 := by
    rw [← intervalIntegral.integral_zero (a := m) (b := L) (μ := volume) (E := ℝ)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hmL] at hs
    rcases min_cases a b with ⟨hEq, _⟩ | ⟨hEq, _⟩
    · have ha_le : a - s ≤ 0 := by linarith [hs.1]
      simp [max_eq_right ha_le]
    · have hb_le : b - s ≤ 0 := by linarith [hs.1]
      simp [max_eq_right hb_le]
  rw [hzero, add_zero]
  have hpart : ∫ s in (0 : ℝ)..m, max (a - s) 0 * max (b - s) 0 =
      ∫ s in (0 : ℝ)..m, (a - s) * (b - s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hm0] at hs
    have h1 : 0 ≤ a - s := by linarith [hs.2, min_le_left a b]
    have h2 : 0 ≤ b - s := by linarith [hs.2, min_le_right a b]
    rw [max_eq_left h1, max_eq_left h2]
  rw [hpart]
  have hftc : ∫ s in (0 : ℝ)..m, (a - s) * (b - s) =
      (a * b * m - (a + b) * m ^ 2 / 2 + m ^ 3 / 3) -
      (a * b * 0 - (a + b) * 0 ^ 2 / 2 + 0 ^ 3 / 3) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => a * b * t - (a + b) * t ^ 2 / 2 + t ^ 3 / 3)
    · intro s _
      have hd1 : HasDerivAt (fun t : ℝ => a * b * t) (a * b * 1) s :=
        (hasDerivAt_id s).const_mul (a * b)
      have hd2 : HasDerivAt (fun t : ℝ => (a + b) * t ^ 2 / 2) ((a + b) * (2 * s ^ 1) / 2) s := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_pow 2 s).const_mul (a + b)).div_const 2
      have hd3 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) ((3 * s ^ 2) / 3) s :=
        (hasDerivAt_pow 3 s).div_const 3
      convert (hd1.sub hd2).add hd3 using 1
      ring
    · exact ((continuous_const.sub continuous_id).mul
        (continuous_const.sub continuous_id)).intervalIntegrable 0 m
  rw [hftc]
  rcases le_total a b with hab | hba
  · have hmin : m = a := min_eq_left hab
    have hmax : max a b = b := max_eq_right hab
    rw [hmin, hmax]; ring
  · have hmin : m = b := min_eq_right hba
    have hmax : max a b = a := max_eq_left hba
    rw [hmin, hmax]; ring

lemma G0Mat_posDef {n : ℕ} {x : Fin n → ℝ} (hpos : ∀ i, 0 < x i) (hmono : StrictMono x) :
    (G0Mat x).PosDef := by
  refine ⟨G0Mat_isHermitian x, fun c hc => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    exfalso; apply hc; ext i; exact Fin.elim0 i
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  set L : ℝ := x ⟨n - 1, by omega⟩
  have hxL : ∀ i : Fin n, x i ≤ L := by
    intro i
    exact hmono.monotone (show i ≤ ⟨n - 1, by omega⟩ by show i.val ≤ n - 1; omega)
  have hLpos : 0 < L := hpos ⟨n - 1, by omega⟩
  -- Express quadratic form cᵀ G0 c as ∫_0^L (∑ i, c i * max (x i - s) 0)^2 ds
  set g : ℝ → ℝ := fun s => ∑ i : Fin n, c i * max (x i - s) 0
  have hg_cont : Continuous g := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const)
  have hquad : (c.sum fun i xi => c.sum fun j xj => star xi * G0Mat x i j * xj) =
      ∫ s in (0 : ℝ)..L, g s ^ 2 := by
    have hsum_eq : (c.sum fun i xi => c.sum fun j xj => star xi * G0Mat x i j * xj) =
        ∑ i : Fin n, ∑ j : Fin n, (c i * c j) * G0Mat x i j := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      refine Finset.sum_congr rfl fun j _ => by simp [star_trivial]; ring
    rw [hsum_eq]
    have hexpand : ∀ s : ℝ, g s ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (c i * c j) * (max (x i - s) 0 * max (x j - s) 0) := by
      intro s
      dsimp [g]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul,
          integral_max_sub_mul_max_sub (le_of_lt (hpos i)) (le_of_lt (hpos j)) (hxL i) (hxL j)]
        unfold G0Mat; simp only [Matrix.of_apply]
      · intro j _
        exact (continuous_const.mul (((continuous_const.sub continuous_id).max continuous_const).mul
          ((continuous_const.sub continuous_id).max continuous_const))).intervalIntegrable 0 L
    · intro i _
      apply Continuous.intervalIntegrable
      apply continuous_finsetSum
      intro j _
      exact continuous_const.mul (((continuous_const.sub continuous_id).max continuous_const).mul
        ((continuous_const.sub continuous_id).max continuous_const))
  rw [hquad]
  -- Pick the largest index j₀ with c j₀ ≠ 0; on (prevNode x j₀, x j₀), g s = c j₀ * (x j₀ - s) ≠ 0!
  have hne_supp : (Finset.univ.filter fun i : Fin n => c i ≠ 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hc
    ext i
    by_contra hci
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hci
    have : i ∈ Finset.univ.filter (fun i : Fin n => c i ≠ 0) := by simp [hci]
    rw [hemp] at this
    exact Finset.notMem_empty i this
  set j₀ : Fin n := (Finset.univ.filter fun i : Fin n => c i ≠ 0).max' hne_supp
  have hj₀_ne : c j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hne_supp)).2
  have hj₀_max : ∀ i : Fin n, j₀ < i → c i = 0 := by
    intro i hi
    by_contra hci
    have hmem : i ∈ Finset.univ.filter (fun i : Fin n => c i ≠ 0) := by simp [hci]
    have hle : i ≤ j₀ := Finset.le_max' _ i hmem
    exact not_lt_of_ge hle hi
  set a : ℝ := prevNode x j₀
  have ha_lt : a < x j₀ := by
    dsimp [a]; unfold prevNode
    split_ifs with h0
    · exact hmono (show (⟨j₀.val - 1, _⟩ : Fin n) < j₀ by show j₀.val - 1 < j₀.val; omega)
    · exact hpos j₀
  have ha_nn : 0 ≤ a := by
    dsimp [a]; unfold prevNode
    split_ifs with h0
    · exact le_of_lt (hpos _)
    · exact le_rfl
  set mid : ℝ := (a + x j₀) / 2
  have hmid_Icc : mid ∈ Set.Icc 0 L := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith [hxL j₀]⟩
  have hg_mid : g mid = c j₀ * (x j₀ - mid) := by
    dsimp [g]
    rw [Finset.sum_eq_single j₀]
    · rw [max_eq_left (by dsimp [mid]; linarith)]
    · intro i _ hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hxi_le_a : x i ≤ a := by
          dsimp [a]; unfold prevNode
          have hj0_pos : 0 < j₀.val := by
            have : i.val < j₀.val := hlt; omega
          simp only [hj0_pos, ↓reduceDIte]
          exact hmono.monotone (show i ≤ ⟨j₀.val - 1, _⟩ by
            show i.val ≤ j₀.val - 1; have : i.val < j₀.val := hlt; omega)
        have hneg : x i - mid ≤ 0 := by dsimp [mid]; linarith
        rw [max_eq_right hneg, mul_zero]
      · rw [hj₀_max i hgt, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  have hg_mid_sq : 0 < g mid ^ 2 := by
    rw [hg_mid]
    have hne : c j₀ * (x j₀ - mid) ≠ 0 := mul_ne_zero hj₀_ne (by dsimp [mid]; linarith)
    exact sq_pos_of_ne_zero hne
  exact intervalIntegral.integral_pos hLpos (hg_cont.pow 2).continuousOn
    (fun s _ => sq_nonneg (g s)) ⟨mid, hmid_Icc, hg_mid_sq⟩

lemma G0Mat_det_pos {n : ℕ} {x : Fin n → ℝ} (hpos : ∀ i, 0 < x i) (hmono : StrictMono x) :
    0 < (G0Mat x).det :=
  (G0Mat_posDef hpos hmono).det_pos

/-- Elementary Taylor remainder bounds for `sin` and `cos` at orders 3 and 2. -/
lemma sin_taylor3_bound (u : ℝ) : |Real.sin u - (u - u ^ 3 / 6)| ≤ |u| ^ 5 / 120 := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.sin x - (x - x ^ 3 / 6) ∧
      Real.sin x - (x - x ^ 3 / 6) ≤ x ^ 5 / 120 := by
    intro x hx
    have hc0 : ∀ t : ℝ, 0 ≤ 1 - Real.cos t := fun t => by linarith [Real.cos_le_one t]
    have hs1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t := by
      intro t ht
      have hftc : ∫ s in (0 : ℝ)..t, (1 - Real.cos s) = (t - Real.sin t) - (0 - Real.sin 0) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => (hasDerivAt_id s).sub (Real.hasDerivAt_sin s))
          ((continuous_const.sub Real.continuous_cos).intervalIntegrable 0 t)
      have hint : 0 ≤ ∫ s in (0 : ℝ)..t, (1 - Real.cos s) :=
        intervalIntegral.integral_nonneg ht (fun s _ => hc0 s)
      simp only [Real.sin_zero, sub_zero] at hftc
      linarith
    have hc2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := by
      intro t ht
      have hftc : ∫ s in (0 : ℝ)..t, (s - Real.sin s) =
          (Real.cos t - (1 - t ^ 2 / 2)) - (Real.cos 0 - (1 - 0 ^ 2 / 2)) := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2))
        · intro s _
          have hd : HasDerivAt (fun r : ℝ => Real.cos r - (1 - r ^ 2 / 2))
              (-Real.sin s - (0 - (2 : ℕ) * s ^ (2 - 1) / 2)) s :=
            (Real.hasDerivAt_cos s).sub
              ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2))
          convert hd using 1; norm_num; ring
        · exact (continuous_id.sub Real.continuous_sin).intervalIntegrable 0 t
      have hint : 0 ≤ ∫ s in (0 : ℝ)..t, (s - Real.sin s) :=
        intervalIntegral.integral_nonneg ht (fun s hs => hs1 s hs.1)
      simp only [Real.cos_zero, sq, mul_zero, zero_div, sub_zero, sub_self] at hftc
      linarith
    have hs3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := by
      intro t ht
      have hftc : ∫ s in (0 : ℝ)..t, (Real.cos s - (1 - s ^ 2 / 2)) =
          (Real.sin t - (t - t ^ 3 / 6)) - (Real.sin 0 - (0 - 0 ^ 3 / 6)) := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ => Real.sin s - (s - s ^ 3 / 6))
        · intro s _
          have hd : HasDerivAt (fun r : ℝ => Real.sin r - (r - r ^ 3 / 6))
              (Real.cos s - (1 - (3 : ℕ) * s ^ (3 - 1) / 6)) s :=
            (Real.hasDerivAt_sin s).sub
              ((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6))
          convert hd using 1; norm_num; ring
        · exact (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).intervalIntegrable 0 t
      have hint : 0 ≤ ∫ s in (0 : ℝ)..t, (Real.cos s - (1 - s ^ 2 / 2)) :=
        intervalIntegral.integral_nonneg ht (fun s hs => hc2 s hs.1)
      simp only [Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero] at hftc
      linarith
    have hc4 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := by
      intro t ht
      have hftc : ∫ s in (0 : ℝ)..t, (Real.sin s - (s - s ^ 3 / 6)) =
          ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) -
          ((1 - 0 ^ 2 / 2 + 0 ^ 4 / 24) - Real.cos 0) := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
        · intro s _
          have hd : HasDerivAt (fun r : ℝ => (1 - r ^ 2 / 2 + r ^ 4 / 24) - Real.cos r)
              ((0 - (2 : ℕ) * s ^ (2 - 1) / 2 + (4 : ℕ) * s ^ (4 - 1) / 24) - (-Real.sin s)) s :=
            (((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
              ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s)
          convert hd using 1; norm_num; ring
        · exact (Real.continuous_sin.sub (continuous_id.sub ((continuous_pow 3).div_const 6))).intervalIntegrable 0 t
      have hint : 0 ≤ ∫ s in (0 : ℝ)..t, (Real.sin s - (s - s ^ 3 / 6)) :=
        intervalIntegral.integral_nonneg ht (fun s hs => hs3 s hs.1)
      simp only [Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
        zero_div, sub_zero, add_zero, sub_self] at hftc
      linarith
    have hs5 : 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x := by
      have hftc : ∫ s in (0 : ℝ)..x, ((1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s) =
          ((x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x) -
          ((0 - 0 ^ 3 / 6 + 0 ^ 5 / 120) - Real.sin 0) := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ => (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s)
        · intro s _
          have hd : HasDerivAt (fun r : ℝ => (r - r ^ 3 / 6 + r ^ 5 / 120) - Real.sin r)
              ((1 - (3 : ℕ) * s ^ (3 - 1) / 6 + (5 : ℕ) * s ^ (5 - 1) / 120) - Real.cos s) s :=
            (((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
              ((hasDerivAt_pow 5 s).div_const 120)).sub (Real.hasDerivAt_sin s)
          convert hd using 1; norm_num; ring
        · exact (((continuous_const.sub ((continuous_pow 2).div_const 2)).add
            ((continuous_pow 4).div_const 24)).sub Real.continuous_cos).intervalIntegrable 0 x
      have hint : 0 ≤ ∫ s in (0 : ℝ)..x, ((1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s) :=
        intervalIntegral.integral_nonneg hx (fun s hs => hc4 s hs.1)
      simp only [Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 5 ≠ 0),
        zero_div, sub_zero, add_zero] at hftc
      linarith
    exact ⟨hs3 x hx, by linarith⟩
  rcases le_total 0 u with hu | hu
  · obtain ⟨h1, h2⟩ := hnonneg u hu
    rw [abs_of_nonneg h1, abs_of_nonneg hu]
    exact h2
  · obtain ⟨h1, h2⟩ := hnonneg (-u) (by linarith)
    rw [Real.sin_neg] at h1 h2
    have heq : Real.sin u - (u - u ^ 3 / 6) = -(-Real.sin u - (-u - (-u) ^ 3 / 6)) := by ring
    rw [heq, abs_neg, abs_of_nonneg h1, abs_of_nonpos hu]
    exact h2

lemma cos_taylor2_bound (u : ℝ) : |Real.cos u - (1 - u ^ 2 / 2)| ≤ |u| ^ 4 / 24 := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.cos x - (1 - x ^ 2 / 2) ∧
      Real.cos x - (1 - x ^ 2 / 2) ≤ x ^ 4 / 24 := by
    intro x hx
    have hc0 : ∀ t : ℝ, 0 ≤ 1 - Real.cos t := fun t => by linarith [Real.cos_le_one t]
    have hs1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t := by
      intro t ht
      have hftc : ∫ s in (0 : ℝ)..t, (1 - Real.cos s) = (t - Real.sin t) - (0 - Real.sin 0) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => (hasDerivAt_id s).sub (Real.hasDerivAt_sin s))
          ((continuous_const.sub Real.continuous_cos).intervalIntegrable 0 t)
      have hint : 0 ≤ ∫ s in (0 : ℝ)..t, (1 - Real.cos s) :=
        intervalIntegral.integral_nonneg ht (fun s _ => hc0 s)
      simp only [Real.sin_zero, sub_zero] at hftc
      linarith
    have hc2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := by
      intro t ht
      have hftc : ∫ s in (0 : ℝ)..t, (s - Real.sin s) =
          (Real.cos t - (1 - t ^ 2 / 2)) - (Real.cos 0 - (1 - 0 ^ 2 / 2)) := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2))
        · intro s _
          have hd : HasDerivAt (fun r : ℝ => Real.cos r - (1 - r ^ 2 / 2))
              (-Real.sin s - (0 - (2 : ℕ) * s ^ (2 - 1) / 2)) s :=
            (Real.hasDerivAt_cos s).sub
              ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2))
          convert hd using 1; norm_num; ring
        · exact (continuous_id.sub Real.continuous_sin).intervalIntegrable 0 t
      have hint : 0 ≤ ∫ s in (0 : ℝ)..t, (s - Real.sin s) :=
        intervalIntegral.integral_nonneg ht (fun s hs => hs1 s hs.1)
      simp only [Real.cos_zero, sq, mul_zero, zero_div, sub_zero, sub_self] at hftc
      linarith
    have hs3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := by
      intro t ht
      have hftc : ∫ s in (0 : ℝ)..t, (Real.cos s - (1 - s ^ 2 / 2)) =
          (Real.sin t - (t - t ^ 3 / 6)) - (Real.sin 0 - (0 - 0 ^ 3 / 6)) := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ => Real.sin s - (s - s ^ 3 / 6))
        · intro s _
          have hd : HasDerivAt (fun r : ℝ => Real.sin r - (r - r ^ 3 / 6))
              (Real.cos s - (1 - (3 : ℕ) * s ^ (3 - 1) / 6)) s :=
            (Real.hasDerivAt_sin s).sub
              ((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6))
          convert hd using 1; norm_num; ring
        · exact (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).intervalIntegrable 0 t
      have hint : 0 ≤ ∫ s in (0 : ℝ)..t, (Real.cos s - (1 - s ^ 2 / 2)) :=
        intervalIntegral.integral_nonneg ht (fun s hs => hc2 s hs.1)
      simp only [Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero] at hftc
      linarith
    have hc4 : 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x := by
      have hftc : ∫ s in (0 : ℝ)..x, (Real.sin s - (s - s ^ 3 / 6)) =
          ((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) -
          ((1 - 0 ^ 2 / 2 + 0 ^ 4 / 24) - Real.cos 0) := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
        · intro s _
          have hd : HasDerivAt (fun r : ℝ => (1 - r ^ 2 / 2 + r ^ 4 / 24) - Real.cos r)
              ((0 - (2 : ℕ) * s ^ (2 - 1) / 2 + (4 : ℕ) * s ^ (4 - 1) / 24) - (-Real.sin s)) s :=
            (((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
              ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s)
          convert hd using 1; norm_num; ring
        · exact (Real.continuous_sin.sub (continuous_id.sub ((continuous_pow 3).div_const 6))).intervalIntegrable 0 x
      have hint : 0 ≤ ∫ s in (0 : ℝ)..x, (Real.sin s - (s - s ^ 3 / 6)) :=
        intervalIntegral.integral_nonneg hx (fun s hs => hs3 s hs.1)
      simp only [Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
        zero_div, sub_zero, add_zero, sub_self] at hftc
      linarith
    exact ⟨hc2 x hx, by linarith⟩
  rcases le_total 0 u with hu | hu
  · obtain ⟨h1, h2⟩ := hnonneg u hu
    rw [abs_of_nonneg h1, abs_of_nonneg hu]
    exact h2
  · obtain ⟨h1, h2⟩ := hnonneg (-u) (by linarith)
    rw [Real.cos_neg] at h1 h2
    have hsq : (-u) ^ 2 = u ^ 2 := by ring
    rw [hsq] at h1 h2
    rw [abs_of_nonneg h1, abs_of_nonpos hu]
    exact h2

/-- Entrywise `O(t²)` convergence of `t⁻³ Δ(t x)` to `G₀(x)` as `t → 0`. -/
lemma tendsto_rescaled_deltaMat {n : ℕ} {x : Fin n → ℝ} (hmono : Monotone x) :
    Filter.Tendsto (fun t : ℝ => (t ^ 3)⁻¹ • deltaMat (fun i => t * x i))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (G0Mat x)) := by
  change Filter.Tendsto (fun t : ℝ => fun i j : Fin n =>
      (t ^ 3)⁻¹ * deltaMat (fun k => t * x k) i j)
    (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (fun i j : Fin n => G0Mat x i j))
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  simp only [G0Mat, Matrix.of_apply]
  have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≠ 0 →
      |(t ^ 3)⁻¹ * deltaMat (fun k => t * x k) i j -
        (1 / 6 : ℝ) * (min (x i) (x j)) ^ 2 * (3 * max (x i) (x j) - min (x i) (x j))| ≤
        C * t ^ 2 := by
    set a := x i
    set b := x j
    by_cases hij : i ≤ j
    · have hab : a ≤ b := hmono hij
      refine ⟨|b| ^ 5 / 120 + |a| * |b| ^ 4 / 24 + |a - b| ^ 5 / 120, by positivity, fun t ht => ?_⟩
      have hΔ : deltaMat (fun k => t * x k) i j =
          Real.sin (t * b) - (t * a) * Real.cos (t * b) + Real.sin (t * (a - b)) := by
        unfold deltaMat; simp only [Matrix.of_apply, hij, ↓reduceIte]; dsimp only [a, b]
        rw [show t * x i - t * x j = t * (x i - x j) by ring]
      rw [hΔ, min_eq_left hab, max_eq_right hab]
      have h1 := sin_taylor3_bound (t * b)
      have h2 := cos_taylor2_bound (t * b)
      have h3 := sin_taylor3_bound (t * (a - b))
      have hident : (t ^ 3)⁻¹ * (Real.sin (t * b) - t * a * Real.cos (t * b) + Real.sin (t * (a - b))) -
          1 / 6 * a ^ 2 * (3 * b - a) =
          (t ^ 3)⁻¹ * ((Real.sin (t * b) - (t * b - (t * b) ^ 3 / 6)) -
            (t * a) * (Real.cos (t * b) - (1 - (t * b) ^ 2 / 2)) +
            (Real.sin (t * (a - b)) - (t * (a - b) - (t * (a - b)) ^ 3 / 6))) := by
        field_simp [ht]; ring
      rw [hident, abs_mul, abs_inv, abs_pow]
      have htri : |(Real.sin (t * b) - (t * b - (t * b) ^ 3 / 6)) -
            (t * a) * (Real.cos (t * b) - (1 - (t * b) ^ 2 / 2)) +
            (Real.sin (t * (a - b)) - (t * (a - b) - (t * (a - b)) ^ 3 / 6))| ≤
          (|t * b| ^ 5 / 120) + |t * a| * (|t * b| ^ 4 / 24) + (|t * (a - b)| ^ 5 / 120) := by
        calc _ ≤ |(Real.sin (t * b) - (t * b - (t * b) ^ 3 / 6)) -
                (t * a) * (Real.cos (t * b) - (1 - (t * b) ^ 2 / 2))| +
              |Real.sin (t * (a - b)) - (t * (a - b) - (t * (a - b)) ^ 3 / 6)| := abs_add_le _ _
          _ ≤ (|Real.sin (t * b) - (t * b - (t * b) ^ 3 / 6)| +
                |(t * a) * (Real.cos (t * b) - (1 - (t * b) ^ 2 / 2))|) +
              |Real.sin (t * (a - b)) - (t * (a - b) - (t * (a - b)) ^ 3 / 6)| := by
                gcongr; exact abs_sub _ _
          _ = |Real.sin (t * b) - (t * b - (t * b) ^ 3 / 6)| +
                |t * a| * |Real.cos (t * b) - (1 - (t * b) ^ 2 / 2)| +
              |Real.sin (t * (a - b)) - (t * (a - b) - (t * (a - b)) ^ 3 / 6)| := by
                rw [abs_mul]
          _ ≤ |t * b| ^ 5 / 120 + |t * a| * (|t * b| ^ 4 / 24) + |t * (a - b)| ^ 5 / 120 := by
                gcongr
      calc (|t| ^ 3)⁻¹ * |(Real.sin (t * b) - (t * b - (t * b) ^ 3 / 6)) -
              t * a * (Real.cos (t * b) - (1 - (t * b) ^ 2 / 2)) +
              (Real.sin (t * (a - b)) - (t * (a - b) - (t * (a - b)) ^ 3 / 6))|
          ≤ (|t| ^ 3)⁻¹ * (|t * b| ^ 5 / 120 + |t * a| * (|t * b| ^ 4 / 24) +
              |t * (a - b)| ^ 5 / 120) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ = (|b| ^ 5 / 120 + |a| * |b| ^ 4 / 24 + |a - b| ^ 5 / 120) * t ^ 2 := by
            simp only [abs_mul, mul_pow]
            have ht_abs : |t| ≠ 0 := abs_ne_zero.mpr ht
            have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
            field_simp [ht_abs]
            rw [← hsq]; ring
    · have hba : b ≤ a := hmono (le_of_not_ge hij)
      refine ⟨|b| ^ 5 / 120 + |a| * |b| ^ 4 / 24, by positivity, fun t ht => ?_⟩
      have hΔ : deltaMat (fun k => t * x k) i j =
          Real.sin (t * b) - t * b + t * a * (1 - Real.cos (t * b)) := by
        unfold deltaMat; simp only [Matrix.of_apply, hij, ↓reduceIte]; dsimp only [a, b]
      rw [hΔ, min_eq_right hba, max_eq_left hba]
      have h1 := sin_taylor3_bound (t * b)
      have h2 := cos_taylor2_bound (t * b)
      have hident : (t ^ 3)⁻¹ * (Real.sin (t * b) - t * b + t * a * (1 - Real.cos (t * b))) -
          1 / 6 * b ^ 2 * (3 * a - b) =
          (t ^ 3)⁻¹ * ((Real.sin (t * b) - (t * b - (t * b) ^ 3 / 6)) -
            (t * a) * (Real.cos (t * b) - (1 - (t * b) ^ 2 / 2))) := by
        field_simp [ht]; ring
      rw [hident, abs_mul, abs_inv, abs_pow]
      have htri : |(Real.sin (t * b) - (t * b - (t * b) ^ 3 / 6)) -
            (t * a) * (Real.cos (t * b) - (1 - (t * b) ^ 2 / 2))| ≤
          |t * b| ^ 5 / 120 + |t * a| * (|t * b| ^ 4 / 24) := by
        calc _ ≤ |Real.sin (t * b) - (t * b - (t * b) ^ 3 / 6)| +
              |(t * a) * (Real.cos (t * b) - (1 - (t * b) ^ 2 / 2))| := abs_sub _ _
          _ = |Real.sin (t * b) - (t * b - (t * b) ^ 3 / 6)| +
              |t * a| * |Real.cos (t * b) - (1 - (t * b) ^ 2 / 2)| := by rw [abs_mul]
          _ ≤ |t * b| ^ 5 / 120 + |t * a| * (|t * b| ^ 4 / 24) := by gcongr
      calc (|t| ^ 3)⁻¹ * |(Real.sin (t * b) - (t * b - (t * b) ^ 3 / 6)) -
              t * a * (Real.cos (t * b) - (1 - (t * b) ^ 2 / 2))|
          ≤ (|t| ^ 3)⁻¹ * (|t * b| ^ 5 / 120 + |t * a| * (|t * b| ^ 4 / 24)) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ = (|b| ^ 5 / 120 + |a| * |b| ^ 4 / 24) * t ^ 2 := by
            simp only [abs_mul, mul_pow]
            have ht_abs : |t| ≠ 0 := abs_ne_zero.mpr ht
            have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
            field_simp [ht_abs]
            rw [← hsq]; ring
  obtain ⟨C, hCnn, hC⟩ := hbound
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := Real.sqrt (ε / (C + 1))
  have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos hε (by linarith))
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)] with t ht_ne ht_ball
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht_ne
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht_ball
  rw [Real.dist_eq]
  have hsq : t ^ 2 < ε / (C + 1) := by
    have h1 : |t| ^ 2 < (Real.sqrt (ε / (C + 1))) ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg (ε / (C + 1)), abs_nonneg t]) ht_ball
    rw [sq_abs, Real.sq_sqrt (by positivity)] at h1
    exact h1
  have hle := hC t ht_ne
  have hlt : C * t ^ 2 < ε := by
    have hC1 : 0 < C + 1 := by linarith
    have hmul : (C + 1) * t ^ 2 < ε := by
      have := (lt_div_iff₀ hC1).mp hsq
      linarith
    nlinarith [sq_nonneg t]
  linarith

/-- Rescaled matrix `t ↦ if t = 0 then G₀(x) else t⁻³ Δ(t x)` is continuous on all of `ℝ`. -/
noncomputable def rescaledDeltaMat {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if t = 0 then G0Mat x else (t ^ 3)⁻¹ • deltaMat (fun i => t * x i)

lemma continuous_rescaledDeltaMat {n : ℕ} {x : Fin n → ℝ} (hmono : Monotone x) :
    Continuous (rescaledDeltaMat x) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases h0 : t₀ = 0
  · subst h0
    rw [ContinuousAt]
    simp only [rescaledDeltaMat, ↓reduceIte]
    have hnhds := tendsto_rescaled_deltaMat hmono
    rw [Filter.tendsto_def]
    intro s hs
    have h1 : ∀ᶠ t in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
        (t ^ 3)⁻¹ • deltaMat (fun i => t * x i) ∈ s := hnhds.eventually hs
    have h0_mem : G0Mat x ∈ s := mem_of_mem_nhds hs
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1] with t ht
    by_cases ht0 : t = 0
    · simp only [Set.mem_preimage, rescaledDeltaMat, ht0, ↓reduceIte]; exact h0_mem
    · simp only [Set.mem_preimage, rescaledDeltaMat, ht0, ↓reduceIte]; exact ht ht0
  · have hopen : IsOpen {(0 : ℝ)}ᶜ := isOpen_compl_singleton
    have hcont_nz : ContinuousAt (fun t : ℝ => (t ^ 3)⁻¹ • deltaMat (fun i => t * x i)) t₀ := by
      change ContinuousAt (fun t : ℝ => fun i j : Fin n =>
          (t ^ 3)⁻¹ * deltaMat (fun k => t * x k) i j) t₀
      rw [continuousAt_pi]
      intro i
      rw [continuousAt_pi]
      intro j
      apply ContinuousAt.mul
      · exact ((continuous_pow 3).continuousAt).inv₀ (pow_ne_zero 3 h0)
      · unfold deltaMat
        simp only [Matrix.of_apply]
        split_ifs
        · exact (((Real.continuous_sin.comp (continuous_id.mul continuous_const)).sub
            ((continuous_id.mul continuous_const).mul
              (Real.continuous_cos.comp (continuous_id.mul continuous_const)))).add
            (Real.continuous_sin.comp ((continuous_id.mul continuous_const).sub
              (continuous_id.mul continuous_const)))).continuousAt
        · exact (((Real.continuous_sin.comp (continuous_id.mul continuous_const)).sub
            (continuous_id.mul continuous_const)).add
            ((continuous_id.mul continuous_const).mul
              (continuous_const.sub (Real.continuous_cos.comp (continuous_id.mul continuous_const))))).continuousAt
    refine hcont_nz.congr ?_
    filter_upwards [hopen.mem_nhds h0] with t ht
    unfold rescaledDeltaMat
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    simp [ht]

lemma continuous_matrix_det {n : ℕ} :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M.det) := by
  have hfun : (fun M : Matrix (Fin n) (Fin n) ℝ => M.det) =
      fun M => ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, M (σ i) i := by
    ext M; rw [Matrix.det_apply']
  rw [hfun]
  refine continuous_finsetSum _ fun σ _ =>
    continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
  exact (continuous_apply i).comp (continuous_apply (σ i))

lemma exists_small_t_det_deltaMat_pos {n : ℕ} {x : Fin n → ℝ}
    (hpos : ∀ i, 0 < x i) (hmono : StrictMono x) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → 0 < (deltaMat (fun i => t * x i)).det := by
  have hcont : Continuous (fun t : ℝ => (rescaledDeltaMat x t).det) :=
    continuous_matrix_det.comp (continuous_rescaledDeltaMat hmono.monotone)
  have hdet0 : 0 < (rescaledDeltaMat x 0).det := by
    simp only [rescaledDeltaMat, ↓reduceIte]
    exact G0Mat_det_pos hpos hmono
  have hev : ∀ᶠ t in nhds (0 : ℝ), 0 < (rescaledDeltaMat x t).det :=
    (hcont.continuousAt.eventually (lt_mem_nhds hdet0))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun t ht0 htle => ?_⟩
  have hmem : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    linarith [min_le_left (δ / 2) 1]
  have hpos_res : 0 < (rescaledDeltaMat x t).det := hball hmem
  unfold rescaledDeltaMat at hpos_res
  simp only [ne_of_gt ht0, ↓reduceIte] at hpos_res
  rw [Matrix.det_smul, Fintype.card_fin] at hpos_res
  have hscale : 0 < ((t ^ 3)⁻¹) ^ n := by positivity
  exact (mul_pos_iff_of_pos_left hscale).mp hpos_res

end FollowerLoadColumn
