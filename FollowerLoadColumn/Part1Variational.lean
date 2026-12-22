/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FollowerLoadColumn.Defs
public import FollowerLoadColumn.G0
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

set_option autoImplicit false

/-!
# Part 1b: Variational Equivalence on `V(x) ⊆ H¹(0, x_n)`

Proves `part1_variational_equivalence`: for any `0 < x_0 < ⋯ < x_{n-1}`,
`(∀ t ∈ (0, 1], det Δ(t x) > 0) ↔ (∀ (w, w') ∈ V(x) \ {0}, Q(w) > 0)`.

- (`←`): From `G₀(x) ≻ 0` (`G0.lean`) and IVT, any `t₁ ∈ (0, 1]` with `det Δ(t₁ x) ≤ 0` yields
  `t ∈ (0, 1]` with `det Δ(t x) = 0`. A nonzero kernel vector `c` constructs an explicit
  piecewise-smooth `w₀ = f'` with `Q(w₀) = 0`, whose rescaling `w(ξ) = w₀(t ξ)` gives
  `w ∈ V(x) \ {0}` with `Q(w) ≤ 0`.
- (`→`): Maximizes `J(v) = ∫_0^L (∫_0^ξ v)² dξ` over the unit ball of the closed subspace
  `K = (span {φ_j})ᗮ ⊆ L²(0, L)` via Cantor diagonalization + Riesz representation +
  dominated convergence. Euler–Lagrange and `((span {φ_j})ᗮ)ᗮ = span {φ_j}` yield a `C¹`
  maximizer satisfying `w'' + M⁻¹ w = -M⁻¹ a_k` on each subinterval; rescaling by
  `t = M^(-1/2) ∈ (0, 1]` and matching against `∑ c_j G(ξ, t x_j)` via elementary energy
  conservation `(r'')² + (r''')² = const` produces a nonzero null vector of `Δ(t x)`.
-/

namespace FollowerLoadColumn

open MeasureTheory Filter Topology
open scoped InnerProductSpace

/-! ### Part A: Explicit Green's kernel `G`, `G₁`, `G₂` and the `(←)` direction -/

private noncomputable def kernelG (ξ η : ℝ) : ℝ :=
  if ξ ≤ η then Real.sin η - ξ * Real.cos η + Real.sin (ξ - η)
  else Real.sin η - η + ξ * (1 - Real.cos η)

private noncomputable def kernelG1 (ξ η : ℝ) : ℝ :=
  if ξ ≤ η then -Real.cos η + Real.cos (ξ - η)
  else 1 - Real.cos η

private noncomputable def kernelG2 (ξ η : ℝ) : ℝ :=
  if ξ ≤ η then Real.sin (η - ξ) else 0

private lemma kernelG_zero_of_nonneg {η : ℝ} (hη : 0 ≤ η) : kernelG 0 η = 0 := by
  unfold kernelG; simp [hη, Real.sin_neg]

private lemma kernelG1_zero_of_nonneg {η : ℝ} (hη : 0 ≤ η) : kernelG1 0 η = 0 := by
  unfold kernelG1; simp [hη, Real.cos_neg]

private lemma kernelG2_of_ge {ξ η : ℝ} (h : η ≤ ξ) : kernelG2 ξ η = 0 := by
  unfold kernelG2
  split_ifs with hle
  · have : η = ξ := le_antisymm h hle
    subst this; simp
  · rfl

private lemma kernelG_eq_deltaMat {n : ℕ} {y : Fin n → ℝ} (hmono : StrictMono y) (i j : Fin n) :
    kernelG (y i) (y j) = deltaMat y i j := by
  unfold kernelG deltaMat
  simp only [Matrix.of_apply, hmono.le_iff_le]

private lemma hasDerivAt_kernelG (η ξ : ℝ) :
    HasDerivAt (fun s => kernelG s η) (kernelG1 ξ η) ξ := by
  have hleft : HasDerivAt (fun s => Real.sin η - s * Real.cos η + Real.sin (s - η))
      (-Real.cos η + Real.cos (ξ - η)) ξ := by
    have h1 : HasDerivAt (fun s : ℝ => Real.sin η - s * Real.cos η) (0 - 1 * Real.cos η) ξ :=
      (hasDerivAt_const ξ (Real.sin η)).fun_sub ((hasDerivAt_id ξ).mul_const (Real.cos η))
    have h2 : HasDerivAt (fun s : ℝ => Real.sin (s - η)) (Real.cos (ξ - η) * 1) ξ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (ξ - η)).comp ξ ((hasDerivAt_id' ξ).sub_const η)
    convert h1.fun_add h2 using 1; ring
  have hright : HasDerivAt (fun s => Real.sin η - η + s * (1 - Real.cos η))
      (1 - Real.cos η) ξ := by
    have h1 : HasDerivAt (fun s : ℝ => Real.sin η - η + s * (1 - Real.cos η))
        (0 + 1 * (1 - Real.cos η)) ξ :=
      (hasDerivAt_const ξ (Real.sin η - η)).fun_add ((hasDerivAt_id ξ).mul_const (1 - Real.cos η))
    convert h1 using 1; ring
  rcases lt_trichotomy ξ η with hlt | rfl | hgt
  · simp only [kernelG1, le_of_lt hlt, ↓reduceIte]
    refine hleft.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs
    simp [kernelG, le_of_lt hs]
  · simp only [kernelG1, le_rfl, ↓reduceIte, sub_self, Real.cos_zero]
    rw [show -Real.cos ξ + 1 = 1 - Real.cos ξ by ring]
    have hIic : HasDerivWithinAt (fun s => kernelG s ξ) (1 - Real.cos ξ) (Set.Iic ξ) ξ := by
      have h' : HasDerivWithinAt (fun s => Real.sin ξ - s * Real.cos ξ + Real.sin (s - ξ))
          (1 - Real.cos ξ) (Set.Iic ξ) ξ := by
        have hleft' : HasDerivAt (fun s => Real.sin ξ - s * Real.cos ξ + Real.sin (s - ξ))
            (1 - Real.cos ξ) ξ := by
          convert hleft using 1; simp [Real.cos_zero]; ring
        exact hleft'.hasDerivWithinAt
      exact h'.congr (fun s hs => by simp [kernelG, Set.mem_Iic.mp hs]) (by simp [kernelG])
    have hIci : HasDerivWithinAt (fun s => kernelG s ξ) (1 - Real.cos ξ) (Set.Ici ξ) ξ := by
      refine hright.hasDerivWithinAt.congr (fun s hs => ?_) (by simp [kernelG]; ring)
      unfold kernelG
      split_ifs with hle
      · have : s = ξ := le_antisymm hle (Set.mem_Ici.mp hs)
        subst this; simp; ring
      · rfl
    have hunion := hIic.union hIci
    rw [Set.Iic_union_Ici] at hunion
    exact hunion.hasDerivAt Filter.univ_mem
  · simp only [kernelG1, not_le_of_gt hgt, ↓reduceIte]
    refine hright.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs
    simp [kernelG, not_le_of_gt hs]

private lemma hasDerivAt_kernelG1 (η ξ : ℝ) :
    HasDerivAt (fun s => kernelG1 s η) (kernelG2 ξ η) ξ := by
  have hleft : HasDerivAt (fun s => -Real.cos η + Real.cos (s - η))
      (Real.sin (η - ξ)) ξ := by
    have h1 : HasDerivAt (fun s : ℝ => Real.cos (s - η)) (-Real.sin (ξ - η) * 1) ξ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (ξ - η)).comp ξ ((hasDerivAt_id' ξ).sub_const η)
    have h2 := (hasDerivAt_const ξ (-Real.cos η)).fun_add h1
    convert h2 using 1
    rw [show η - ξ = -(ξ - η) by ring, Real.sin_neg]; ring
  have hright : HasDerivAt (fun _ : ℝ => 1 - Real.cos η) 0 ξ :=
    hasDerivAt_const ξ (1 - Real.cos η)
  rcases lt_trichotomy ξ η with hlt | rfl | hgt
  · simp only [kernelG2, le_of_lt hlt, ↓reduceIte]
    refine hleft.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs
    simp [kernelG1, le_of_lt hs]
  · simp only [kernelG2, le_rfl, ↓reduceIte, sub_self, Real.sin_zero]
    have hIic : HasDerivWithinAt (fun s => kernelG1 s ξ) 0 (Set.Iic ξ) ξ := by
      have h' : HasDerivWithinAt (fun s => -Real.cos ξ + Real.cos (s - ξ)) 0 (Set.Iic ξ) ξ := by
        simpa [sub_self, Real.sin_zero] using hleft.hasDerivWithinAt
      exact h'.congr (fun s hs => by simp [kernelG1, Set.mem_Iic.mp hs]) (by simp [kernelG1])
    have hIci : HasDerivWithinAt (fun s => kernelG1 s ξ) 0 (Set.Ici ξ) ξ := by
      refine hright.hasDerivWithinAt.congr (fun s hs => ?_) (by simp [kernelG1]; ring)
      unfold kernelG1
      split_ifs with hle
      · have : s = ξ := le_antisymm hle (Set.mem_Ici.mp hs)
        subst this; simp; ring
      · rfl
    have hunion := hIic.union hIci
    rw [Set.Iic_union_Ici] at hunion
    exact hunion.hasDerivAt Filter.univ_mem
  · simp only [kernelG2, not_le_of_gt hgt, ↓reduceIte]
    refine hright.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs
    simp [kernelG1, not_le_of_gt hs]

private lemma continuous_kernelG2 (η : ℝ) : Continuous (fun s => kernelG2 s η) := by
  unfold kernelG2
  refine Continuous.if_le (Real.continuous_sin.comp (continuous_const.sub continuous_id))
    continuous_const continuous_id continuous_const ?_
  intro s hs; rw [hs, sub_self, Real.sin_zero]

private lemma hasDerivAt_kernelG2_of_lt {η ξ : ℝ} (h : ξ < η) :
    HasDerivAt (fun s => kernelG2 s η) (-Real.cos (η - ξ)) ξ := by
  have hd : HasDerivAt (fun s => Real.sin (η - s)) (-Real.cos (η - ξ)) ξ := by
    have h1 : HasDerivAt (fun s : ℝ => Real.sin (η - s)) (Real.cos (η - ξ) * (0 - 1)) ξ :=
      HasDerivAt.comp ξ (Real.hasDerivAt_sin (η - ξ))
        ((hasDerivAt_const ξ η).fun_sub (hasDerivAt_id ξ))
    convert h1 using 1; ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds h] with s hs
  simp [kernelG2, le_of_lt hs]

private lemma hasDerivAt_kernelG2_of_gt {η ξ : ℝ} (h : η < ξ) :
    HasDerivAt (fun s => kernelG2 s η) 0 ξ := by
  refine (hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds h] with s hs
  simp [kernelG2, not_le_of_gt hs]

/-- Sum of `∫_{prevNode y j}^{y j} g` equals `∫_0^{lastNode y} g`. -/
private lemma sum_intervalIntegral_subintervals {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ)
    (g : ℝ → ℝ) (hg : ∀ a b : ℝ, IntervalIntegrable g volume a b) :
    (∑ j : Fin n, ∫ ξ in prevNode y j..y j, g ξ) = ∫ ξ in (0 : ℝ)..lastNode y, g ξ := by
  have hstep : ∀ k : ℕ, (hk : k < n) →
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ k), ∫ ξ in prevNode y j..y j, g ξ) =
        ∫ ξ in (0 : ℝ)..y ⟨k, hk⟩, g ξ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hset : Finset.univ.filter (fun j : Fin n => j.val ≤ 0) = {⟨0, hk⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hj; exact Fin.ext (by dsimp; omega)
        · rintro rfl; simp
      rw [hset, Finset.sum_singleton]
      unfold prevNode; simp
    | succ k ih =>
      intro hk
      have hset : Finset.univ.filter (fun j : Fin n => j.val ≤ k + 1) =
          insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun j : Fin n => j.val ≤ k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hj
          by_cases he : j.val = k + 1
          · left; exact Fin.ext he
          · right; omega
        · rintro (rfl | hj)
          · simp
          · omega
      have hnm : (⟨k + 1, hk⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => j.val ≤ k) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hset, Finset.sum_insert hnm, ih (by omega), add_comm]
      have hprev : prevNode y ⟨k + 1, hk⟩ = y ⟨k, by omega⟩ := by unfold prevNode; simp
      rw [hprev]
      exact intervalIntegral.integral_add_adjacent_intervals (hg 0 _) (hg _ _)
  have hlast : lastNode y = y ⟨n - 1, by omega⟩ := by unfold lastNode; simp [show 0 < n by omega]
  have huniv : Finset.univ.filter (fun j : Fin n => j.val ≤ n - 1) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  rw [hlast, ← hstep (n - 1) (by omega), huniv]

/-- `(←)` direction: if `det Δ(t x) = 0` for some `t ∈ (0, 1]`, there exists a nonzero `(w, w') ∈ V(x)`
with `quadForm (lastNode x) w w' ≤ 0`. -/
private lemma exists_nonpos_quadForm_of_det_eq_zero {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hpos : 0 < x ⟨0, hn⟩) (hmono : StrictMono x) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hdet : (deltaMat (fun i => t * x i)).det = 0) :
    ∃ w w' : ℝ → ℝ, InVariationalSpace x w w' ∧
      (∃ ξ ∈ Set.Icc 0 (lastNode x), w ξ ≠ 0) ∧ quadForm (lastNode x) w w' ≤ 0 := by
  let y : Fin n → ℝ := fun i => t * x i
  have hy_mono : StrictMono y := fun a b hab => mul_lt_mul_of_pos_left (hmono hab) ht0
  have hy_pos : ∀ i : Fin n, 0 < y i := fun i =>
    mul_pos ht0 (lt_of_lt_of_le hpos (hmono.monotone (show (⟨0, hn⟩ : Fin n) ≤ i from Nat.zero_le i.val)))
  have hL_x_pos : 0 < lastNode x := by
    unfold lastNode; simp only [show 0 < n by omega, ↓reduceDIte]
    exact lt_of_lt_of_le hpos (hmono.monotone (show (⟨0, hn⟩ : Fin n) ≤ _ from Nat.zero_le _))
  have hL_y : lastNode y = t * lastNode x := by
    unfold lastNode; simp [show 0 < n by omega, y]
  -- Extract nonzero kernel vector c with Δ(y) c = 0
  obtain ⟨c, hc_ne, hc_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let f : ℝ → ℝ := fun ξ => ∑ j : Fin n, c j * kernelG ξ (y j)
  let w0 : ℝ → ℝ := fun ξ => ∑ j : Fin n, c j * kernelG1 ξ (y j)
  let w0' : ℝ → ℝ := fun ξ => ∑ j : Fin n, c j * kernelG2 ξ (y j)
  have hf_deriv : ∀ ξ : ℝ, HasDerivAt f (w0 ξ) ξ := fun ξ => by
    have := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n)))
      (fun j _ => (hasDerivAt_kernelG (y j) ξ).const_mul (c j))
    simpa [f, w0] using this
  have hw0_deriv : ∀ ξ : ℝ, HasDerivAt w0 (w0' ξ) ξ := fun ξ => by
    have := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n)))
      (fun j _ => (hasDerivAt_kernelG1 (y j) ξ).const_mul (c j))
    simpa [w0, w0'] using this
  have hw0'_cont : Continuous w0' :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_kernelG2 (y j))
  have hw0_cont : Continuous w0 := continuous_iff_continuousAt.mpr fun ξ => (hw0_deriv ξ).continuousAt
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun ξ => (hf_deriv ξ).continuousAt
  have hf_zero : f 0 = 0 := by
    dsimp [f]; exact Finset.sum_eq_zero fun j _ => by rw [kernelG_zero_of_nonneg (le_of_lt (hy_pos j)), mul_zero]
  have hw0_zero : w0 0 = 0 := by
    dsimp [w0]; exact Finset.sum_eq_zero fun j _ => by rw [kernelG1_zero_of_nonneg (le_of_lt (hy_pos j)), mul_zero]
  have hf_nodes : ∀ i : Fin n, f (y i) = 0 := by
    intro i
    have hrow := congrFun hc_ker i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    dsimp [f]
    rw [← hrow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [kernelG_eq_deltaMat hy_mono i j, mul_comm]
  have hf_prev : ∀ j : Fin n, f (prevNode y j) = 0 := by
    intro j; unfold prevNode; split_ifs with h0
    · exact hf_nodes _
    · exact hf_zero
  have hw0'_last : w0' (lastNode y) = 0 := by
    dsimp [w0']
    refine Finset.sum_eq_zero fun j _ => ?_
    have hjle : y j ≤ lastNode y := by
      unfold lastNode; simp only [show 0 < n by omega, ↓reduceDIte]
      exact hy_mono.monotone (show j ≤ ⟨n - 1, by omega⟩ by show j.val ≤ n - 1; omega)
    rw [kernelG2_of_ge hjle, mul_zero]
  -- Nonvanishing of w0 on [0, lastNode y]: pick largest j₀ with c j₀ ≠ 0
  have hw0_nontriv : ∃ ξ ∈ Set.Icc (0 : ℝ) (lastNode y), w0 ξ ≠ 0 := by
    have hsupp_ne : (Finset.univ.filter fun j : Fin n => c j ≠ 0).Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      apply hc_ne; ext j; by_contra hcj
      simp only [Pi.zero_apply] at hcj
      have : j ∈ Finset.univ.filter (fun j : Fin n => c j ≠ 0) := by simp [hcj]
      rw [h0] at this; exact Finset.notMem_empty j this
    set j₀ : Fin n := (Finset.univ.filter fun j : Fin n => c j ≠ 0).max' hsupp_ne
    have hj₀_ne : c j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hsupp_ne)).2
    have hj₀_max : ∀ j : Fin n, j₀ < j → c j = 0 := by
      intro j hj; by_contra hcj
      have : j ≤ j₀ := Finset.le_max' _ j (by simp [hcj])
      exact not_lt_of_ge this hj
    have hprev_lt : prevNode y j₀ < y j₀ := by
      unfold prevNode; split_ifs with h0
      · exact hy_mono (show (⟨j₀.val - 1, _⟩ : Fin n) < j₀ by show j₀.val - 1 < j₀.val; omega)
      · exact hy_pos j₀
    have hprev_nn : 0 ≤ prevNode y j₀ := by
      unfold prevNode; split_ifs with h0
      · exact le_of_lt (hy_pos _)
      · exact le_rfl
    set δ : ℝ := min ((y j₀ - prevNode y j₀) / 2) 1
    have hδ_pos : 0 < δ := lt_min (by linarith) one_pos
    set ξm : ℝ := y j₀ - δ
    have hξm_gt : prevNode y j₀ < ξm := by dsimp [ξm, δ]; linarith [min_le_left ((y j₀ - prevNode y j₀) / 2) 1]
    have hξm_lt : ξm < y j₀ := by dsimp [ξm]; linarith
    have hξm_lt_L : ξm < lastNode y := by
      have hjle : y j₀ ≤ lastNode y := by
        unfold lastNode; simp only [show 0 < n by omega, ↓reduceDIte]
        exact hy_mono.monotone (show j₀ ≤ ⟨n - 1, by omega⟩ by show j₀.val ≤ n - 1; omega)
      linarith
    have hw0'_m : w0' ξm = c j₀ * Real.sin δ := by
      dsimp [w0']
      rw [Finset.sum_eq_single j₀]
      · simp only [kernelG2, le_of_lt hξm_lt, ↓reduceIte, ξm, sub_sub_cancel]
      · intro j _ hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hjle : y j ≤ prevNode y j₀ := by
            unfold prevNode
            have hj0p : 0 < j₀.val := by have : j.val < j₀.val := hlt; omega
            simp only [hj0p, ↓reduceDIte]
            exact hy_mono.monotone (show j ≤ ⟨j₀.val - 1, _⟩ by show j.val ≤ j₀.val - 1; have : j.val < j₀.val := hlt; omega)
          rw [kernelG2_of_ge (le_of_lt (lt_of_le_of_lt hjle hξm_gt)), mul_zero]
        · rw [hj₀_max j hgt, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ j₀) hm
    have hw0'_m_ne : w0' ξm ≠ 0 := by
      rw [hw0'_m]
      have hsin_pos : 0 < Real.sin δ :=
        Real.sin_pos_of_pos_of_lt_pi hδ_pos (lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.two_le_pi]))
      exact mul_ne_zero hj₀_ne (ne_of_gt hsin_pos)
    by_contra hall
    push Not at hall
    have hzero_nhds : w0 =ᶠ[nhds ξm] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds (lt_of_le_of_lt hprev_nn hξm_gt) hξm_lt_L] with s hs
      exact hall s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hd0 : HasDerivAt w0 0 ξm := (hasDerivAt_const ξm (0 : ℝ)).congr_of_eventuallyEq hzero_nhds
    exact hw0'_m_ne ((hw0_deriv ξm).unique hd0)
  -- Show quadForm (lastNode y) w0 w0' = 0 by exact FTC on each subinterval
  have hQ0 : quadForm (lastNode y) w0 w0' = 0 := by
    unfold quadForm
    rw [← sum_intervalIntegral_subintervals hn y (fun ξ => w0' ξ ^ 2 - w0 ξ ^ 2)
      (fun a b => ((hw0'_cont.pow 2).sub (hw0_cont.pow 2)).intervalIntegrable a b)]
    have hsub : ∀ j : Fin n,
        ∫ ξ in prevNode y j..y j, (w0' ξ ^ 2 - w0 ξ ^ 2) =
          w0' (y j) * w0 (y j) - w0' (prevNode y j) * w0 (prevNode y j) := by
      intro j
      set a_j : ℝ := ∑ k : Fin n, c k * (if j ≤ k then -Real.cos (y k) else 1 - Real.cos (y k))
      let H : ℝ → ℝ := fun ξ => w0' ξ * w0 ξ - a_j * f ξ
      have hH_cont : ContinuousOn H (Set.uIcc (prevNode y j) (y j)) :=
        ((hw0'_cont.mul hw0_cont).sub (continuous_const.mul hf_cont)).continuousOn
      have hprev_lt : prevNode y j < y j := by
        unfold prevNode; split_ifs with h0
        · exact hy_mono (show (⟨j.val - 1, _⟩ : Fin n) < j by show j.val - 1 < j.val; omega)
        · exact hy_pos j
      have hH_deriv : ∀ ξ ∈ Set.Ioo (prevNode y j) (y j), HasDerivAt H (w0' ξ ^ 2 - w0 ξ ^ 2) ξ := by
        intro ξ hξ
        have hw0'' : HasDerivAt w0' (a_j - w0 ξ) ξ := by
          have hterm : ∀ k : Fin n, HasDerivAt (fun s => c k * kernelG2 s (y k))
              (c k * (if j ≤ k then -Real.cos (y k) else 1 - Real.cos (y k)) -
                c k * kernelG1 ξ (y k)) ξ := by
            intro k
            by_cases hjk : j ≤ k
            · have hlt : ξ < y k := lt_of_lt_of_le hξ.2 (hy_mono.monotone hjk)
              have hd := (hasDerivAt_kernelG2_of_lt hlt).const_mul (c k)
              convert hd using 1
              simp only [hjk, ↓reduceIte, kernelG1, le_of_lt hlt]
              rw [show y k - ξ = -(ξ - y k) by ring, Real.cos_neg]; ring
            · have hkj : k < j := lt_of_not_ge hjk
              have hle : y k ≤ prevNode y j := by
                unfold prevNode
                have hjp : 0 < j.val := by have : k.val < j.val := hkj; omega
                simp only [hjp, ↓reduceDIte]
                exact hy_mono.monotone (show k ≤ ⟨j.val - 1, _⟩ by show k.val ≤ j.val - 1; have : k.val < j.val := hkj; omega)
              have hgt : y k < ξ := lt_of_le_of_lt hle hξ.1
              have hd := (hasDerivAt_kernelG2_of_gt hgt).const_mul (c k)
              convert hd using 1
              simp only [hjk, ↓reduceIte, kernelG1, not_le_of_gt hgt]
              ring
          have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) (fun k _ => hterm k)
          convert hsum using 1
          dsimp [a_j, w0]
          rw [Finset.sum_sub_distrib]
        have hdH := (hw0''.mul (hw0_deriv ξ)).sub ((hf_deriv ξ).const_mul a_j)
        convert hdH using 1; ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt hprev_lt)
        (by simpa [Set.uIcc_of_le (le_of_lt hprev_lt)] using hH_cont) hH_deriv
        (((hw0'_cont.pow 2).sub (hw0_cont.pow 2)).intervalIntegrable _ _)
      rw [hftc]
      dsimp [H]
      rw [hf_nodes j, hf_prev j]
      ring
    simp_rw [hsub]
    -- Telescope ∑ j, (φ (y j) - φ (prevNode y j)) = φ (lastNode y) - φ 0
    have htele : ∀ k : ℕ, (hk : k < n) →
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ k),
          (w0' (y j) * w0 (y j) - w0' (prevNode y j) * w0 (prevNode y j))) =
        w0' (y ⟨k, hk⟩) * w0 (y ⟨k, hk⟩) - w0' 0 * w0 0 := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hset : Finset.univ.filter (fun j : Fin n => j.val ≤ 0) = {⟨0, hk⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => Fin.ext (by dsimp; omega), fun h => h ▸ le_rfl⟩
        rw [hset, Finset.sum_singleton]; unfold prevNode; simp
      | succ k ih =>
        intro hk
        have hset : Finset.univ.filter (fun j : Fin n => j.val ≤ k + 1) =
            insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun j : Fin n => j.val ≤ k)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact ⟨fun hj => if he : j.val = k + 1 then Or.inl (Fin.ext he) else Or.inr (by omega),
            fun h => h.elim (fun e => by subst e; exact le_rfl) (fun hj => Nat.le_succ_of_le hj)⟩
        rw [hset, Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega), ih (by omega)]
        have hprev : prevNode y ⟨k + 1, hk⟩ = y ⟨k, by omega⟩ := by unfold prevNode; simp
        rw [hprev]; ring
    have huniv : Finset.univ.filter (fun j : Fin n => j.val ≤ n - 1) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    rw [← huniv, htele (n - 1) (by omega)]
    have hlast : y ⟨n - 1, by omega⟩ = lastNode y := by unfold lastNode; simp [show 0 < n by omega]
    rw [hlast, hw0'_last, hw0_zero]
    ring
  -- Rescale to [0, lastNode x]: w(ξ) = w0(t * ξ), w'(ξ) = t * w0'(t * ξ)
  let w : ℝ → ℝ := fun ξ => w0 (t * ξ)
  let w' : ℝ → ℝ := fun ξ => t * w0' (t * ξ)
  have hw'_cont : Continuous w' := continuous_const.mul (hw0'_cont.comp (continuous_const.mul continuous_id))
  have hw_cont : Continuous w := hw0_cont.comp (continuous_const.mul continuous_id)
  refine ⟨w, w', ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- MemLp w' 2 (volume.restrict (Ioc 0 (lastNode x)))
    have hIcc : ContinuousOn w' (Set.Icc 0 (lastNode x)) := hw'_cont.continuousOn
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hIcc
    refine MemLp.of_bound hw'_cont.aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
    exact hB ξ ⟨le_of_lt hξ.1, hξ.2⟩
  · -- w ξ = ∫_0^ξ w' s ds
    intro ξ _
    have hderiv : ∀ s : ℝ, HasDerivAt w (w' s) s := fun s => by
      have h1 : HasDerivAt (fun u : ℝ => w0 (t * u)) (w0' (t * s) * (t * 1)) s :=
        HasDerivAt.comp s (hw0_deriv (t * s)) ((hasDerivAt_id s).const_mul t)
      convert h1 using 1; dsimp [w']; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hderiv s) (hw'_cont.intervalIntegrable 0 ξ)
    rw [hftc]; dsimp [w]; rw [mul_zero, hw0_zero, sub_zero]
  · -- ∫_{prevNode x j}^{x j} w ξ dξ = 0
    intro j
    have hderiv : ∀ s : ℝ, HasDerivAt (fun u => t⁻¹ * f (t * u)) (w s) s := fun s => by
      have h1 : HasDerivAt (fun u : ℝ => t⁻¹ * f (t * u)) (t⁻¹ * (w0 (t * s) * (t * 1))) s :=
        (HasDerivAt.comp s (hf_deriv (t * s)) ((hasDerivAt_id s).const_mul t)).const_mul t⁻¹
      convert h1 using 1; dsimp [w]; field_simp [ne_of_gt ht0]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := prevNode x j) (b := x j) (fun s _ => hderiv s) (hw_cont.intervalIntegrable _ _)
    rw [hftc]
    have h1 : t * prevNode x j = prevNode y j := by
      unfold prevNode; split_ifs with h0 <;> simp [y]
    rw [h1, show t * x j = y j from rfl, hf_nodes j, hf_prev j]
    ring
  · -- Nonvanishing witness on [0, lastNode x]
    obtain ⟨ξ₀, hξ₀_mem, hξ₀_ne⟩ := hw0_nontriv
    refine ⟨ξ₀ / t, ⟨div_nonneg hξ₀_mem.1 (le_of_lt ht0), ?_⟩, ?_⟩
    · rw [div_le_iff₀ ht0]; linarith [hξ₀_mem.2, hL_y]
    · dsimp [w]; rwa [mul_div_cancel₀ _ (ne_of_gt ht0)]
  · -- quadForm (lastNode x) w w' = (t^2 - 1) * t⁻¹ * ∫_0^{lastNode y} w0^2 ≤ 0
    unfold quadForm
    have hscale1 : ∫ ξ in (0 : ℝ)..lastNode x, w' ξ ^ 2 =
        t * ∫ s in (0 : ℝ)..lastNode y, w0' s ^ 2 := by
      have h1 : (fun ξ => w' ξ ^ 2) = fun ξ => t ^ 2 * w0' (t * ξ) ^ 2 := by ext ξ; dsimp [w']; ring
      rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
        (fun s => w0' s ^ 2) (ne_of_gt ht0)]
      rw [mul_zero, ← hL_y, smul_eq_mul]
      field_simp [ne_of_gt ht0]
    have hscale2 : ∫ ξ in (0 : ℝ)..lastNode x, w ξ ^ 2 =
        t⁻¹ * ∫ s in (0 : ℝ)..lastNode y, w0 s ^ 2 := by
      have := intervalIntegral.integral_comp_mul_left (fun s => w0 s ^ 2) (ne_of_gt ht0)
        (a := (0 : ℝ)) (b := lastNode x)
      rw [mul_zero, ← hL_y, smul_eq_mul] at this
      exact this
    rw [intervalIntegral.integral_sub (f := fun ξ => w' ξ ^ 2) (g := fun ξ => w ξ ^ 2)
      ((hw'_cont.pow 2).intervalIntegrable _ _) ((hw_cont.pow 2).intervalIntegrable _ _), hscale1, hscale2]
    have hQ0_eq : ∫ s in (0 : ℝ)..lastNode y, w0' s ^ 2 = ∫ s in (0 : ℝ)..lastNode y, w0 s ^ 2 := by
      unfold quadForm at hQ0
      rw [intervalIntegral.integral_sub (f := fun s => w0' s ^ 2) (g := fun s => w0 s ^ 2)
        ((hw0'_cont.pow 2).intervalIntegrable _ _) ((hw0_cont.pow 2).intervalIntegrable _ _)] at hQ0
      linarith
    rw [hQ0_eq]
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..lastNode y, w0 s ^ 2 :=
      intervalIntegral.integral_nonneg (by rw [hL_y]; exact le_of_lt (mul_pos ht0 hL_x_pos))
        (fun s _ => sq_nonneg _)
    have hcoeff : t - t⁻¹ ≤ 0 := by
      have hinv : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).mpr ht1
      linarith
    nlinarith

/-! ### Part B: Hilbert-space weak sequential compactness, Fubini, and `(→)` direction -/

/-- Elementary weak sequential compactness of the unit ball in any complete real Hilbert space
(via Cantor diagonalization, orthogonal projection onto the closed span, and Riesz representation). -/
private lemma exists_weakly_convergent_subseq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (u : ℕ → H) (hu : ∀ k, ‖u k‖ ≤ 1) :
    ∃ (σ : ℕ → ℕ) (v : H), StrictMono σ ∧ ‖v‖ ≤ 1 ∧
      ∀ h : H, Tendsto (fun m => inner ℝ h (u (σ m))) atTop (nhds (inner ℝ h v)) := by
  -- Step 1: Build nested strictly increasing subsequences φ : ℕ → ℕ → ℕ so that
  -- m ↦ ⟪u r, u (φ (r + 1) m)⟫ converges for every r.
  have hstep : ∀ (r : ℕ) (f : ℕ → ℕ), StrictMono f →
      ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ L : ℝ, Tendsto (fun m => ⟪u r, u (f (g m))⟫_ℝ) atTop (nhds L) := by
    intro r f _
    have hmem : ∀ m : ℕ, ⟪u r, u (f m)⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
      intro m
      have habs : |⟪u r, u (f m)⟫_ℝ| ≤ 1 := by
        calc |⟪u r, u (f m)⟫_ℝ| ≤ ‖u r‖ * ‖u (f m)‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * 1 := mul_le_mul (hu r) (hu (f m)) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      exact abs_le.mp habs
    obtain ⟨L, _, g, hg_mono, hg_tend⟩ := isCompact_Icc.tendsto_subseq hmem
    exact ⟨g, hg_mono, L, hg_tend⟩
  -- Define nested sequence of pairs (φ r, StrictMono (φ r)) by recursion
  let build : ℕ → {f : ℕ → ℕ // StrictMono f} := fun r =>
    Nat.rec ⟨id, strictMono_id⟩
      (fun k prev =>
        let g := Classical.choose (hstep k prev.1 prev.2)
        have hg : StrictMono g := (Classical.choose_spec (hstep k prev.1 prev.2)).1
        ⟨prev.1 ∘ g, prev.2.comp hg⟩) r
  let φ : ℕ → ℕ → ℕ := fun r => (build r).1
  have hφ_mono : ∀ r, StrictMono (φ r) := fun r => (build r).2
  have hφ_step : ∀ r, ∃ g : ℕ → ℕ, StrictMono g ∧ φ (r + 1) = φ r ∘ g ∧
      ∃ L : ℝ, Tendsto (fun m => ⟪u r, u (φ (r + 1) m)⟫_ℝ) atTop (nhds L) := by
    intro r
    let g := Classical.choose (hstep r (build r).1 (build r).2)
    have hspec := Classical.choose_spec (hstep r (build r).1 (build r).2)
    exact ⟨g, hspec.1, rfl, hspec.2⟩
  -- Nested subsequence property: for any r ≤ s, φ s = φ r ∘ ψ for some StrictMono ψ
  have hφ_nest : ∀ r d : ℕ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ φ (r + d) = φ r ∘ ψ := by
    intro r d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨ψ1, hψ1, hEq1⟩ := ih
      obtain ⟨g, hg, hEq2, _⟩ := hφ_step (r + d)
      exact ⟨ψ1 ∘ g, hψ1.comp hg, by rw [← Nat.add_assoc, hEq2, hEq1]; rfl⟩
  -- Diagonal sequence σ m = φ m m
  let σ : ℕ → ℕ := fun m => φ m m
  have hσ_mono : StrictMono σ := by
    refine strictMono_nat_of_lt_succ fun m => ?_
    obtain ⟨g, hg, hEq, _⟩ := hφ_step m
    change φ m m < φ (m + 1) (m + 1)
    rw [hEq, Function.comp_apply]
    exact hφ_mono m (lt_of_lt_of_le (Nat.lt_succ_self m) (hg.id_le (m + 1)))
  -- For every r, m ↦ ⟪u r, u (σ m)⟫ converges
  have hconv_gen : ∀ r : ℕ, ∃ L : ℝ, Tendsto (fun m => ⟪u r, u (σ m)⟫_ℝ) atTop (nhds L) := by
    intro r
    obtain ⟨_, _, _, L, hL⟩ := hφ_step r
    refine ⟨L, ?_⟩
    rw [← tendsto_add_atTop_iff_nat (r + 1)]
    have hidx : ∀ d : ℕ, ∃ j : ℕ, d ≤ j ∧ σ (d + (r + 1)) = φ (r + 1) j := by
      intro d
      obtain ⟨ψ, hψ, hEq⟩ := hφ_nest (r + 1) d
      have hcomm : d + (r + 1) = (r + 1) + d := by omega
      refine ⟨ψ (d + (r + 1)), le_trans (Nat.le_add_right d (r + 1)) (hψ.id_le _), ?_⟩
      change φ (d + (r + 1)) (d + (r + 1)) = φ (r + 1) (ψ (d + (r + 1)))
      rw [hcomm, hEq]; rfl
    choose idx hidx_ge hidx_eq using hidx
    have hidx_tend : Tendsto idx atTop atTop :=
      tendsto_atTop_mono hidx_ge tendsto_id
    have hcomp := hL.comp hidx_tend
    simpa [Function.comp_def, hidx_eq] using hcomp
  -- Extend convergence to span(range u), then to its topologicalClosure S, then to all H
  let S : Submodule ℝ H := (Submodule.span ℝ (Set.range u)).topologicalClosure
  have hconv_span : ∀ z ∈ Submodule.span ℝ (Set.range u),
      ∃ L : ℝ, Tendsto (fun m => ⟪z, u (σ m)⟫_ℝ) atTop (nhds L) := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨r, rfl⟩; exact hconv_gen r
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨Lx, hLx⟩ ⟨Ly, hLy⟩
      exact ⟨Lx + Ly, by simpa [inner_add_left] using hLx.add hLy⟩
    · rintro a x _ ⟨Lx, hLx⟩
      exact ⟨a * Lx, by simpa [real_inner_smul_left] using hLx.const_mul a⟩
  have hconv_S : ∀ z ∈ S, ∃ L : ℝ, Tendsto (fun m => ⟪z, u (σ m)⟫_ℝ) atTop (nhds L) := by
    intro z hz
    suffices hcauchy : CauchySeq (fun m => ⟪z, u (σ m)⟫_ℝ) from
      cauchySeq_tendsto_of_complete hcauchy
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hz_cl : z ∈ closure (Submodule.span ℝ (Set.range u) : Set H) := hz
    obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.mp hz_cl (ε / 3) (by positivity)
    obtain ⟨Ly, hLy⟩ := hconv_span y hy_span
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hLy.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm k hk => ?_⟩
    have hzy : ‖z - y‖ < ε / 3 := by rwa [dist_eq_norm] at hy_dist
    have h1 : |⟪z - y, u (σ m)⟫_ℝ| < ε / 3 :=
      lt_of_le_of_lt (calc |⟪z - y, u (σ m)⟫_ℝ| ≤ ‖z - y‖ * ‖u (σ m)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖z - y‖ * 1 := mul_le_mul_of_nonneg_left (hu _) (norm_nonneg _)
        _ = ‖z - y‖ := mul_one _) hzy
    have h2 : |⟪z - y, u (σ k)⟫_ℝ| < ε / 3 :=
      lt_of_le_of_lt (calc |⟪z - y, u (σ k)⟫_ℝ| ≤ ‖z - y‖ * ‖u (σ k)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖z - y‖ * 1 := mul_le_mul_of_nonneg_left (hu _) (norm_nonneg _)
        _ = ‖z - y‖ := mul_one _) hzy
    have h3 : |⟪y, u (σ m)⟫_ℝ - ⟪y, u (σ k)⟫_ℝ| < ε / 3 := by
      simpa [Real.dist_eq] using hN m hm k hk
    rw [Real.dist_eq]
    have hdecomp : ⟪z, u (σ m)⟫_ℝ - ⟪z, u (σ k)⟫_ℝ =
        ⟪z - y, u (σ m)⟫_ℝ + (⟪y, u (σ m)⟫_ℝ - ⟪y, u (σ k)⟫_ℝ) - ⟪z - y, u (σ k)⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left]; ring
    rw [hdecomp]
    calc |⟪z - y, u (σ m)⟫_ℝ + (⟪y, u (σ m)⟫_ℝ - ⟪y, u (σ k)⟫_ℝ) - ⟪z - y, u (σ k)⟫_ℝ|
        ≤ |⟪z - y, u (σ m)⟫_ℝ + (⟪y, u (σ m)⟫_ℝ - ⟪y, u (σ k)⟫_ℝ)| + |⟪z - y, u (σ k)⟫_ℝ| :=
          abs_sub _ _
      _ ≤ |⟪z - y, u (σ m)⟫_ℝ| + |⟪y, u (σ m)⟫_ℝ - ⟪y, u (σ k)⟫_ℝ| + |⟪z - y, u (σ k)⟫_ℝ| := by
          gcongr; exact abs_add_le _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : S.HasOrthogonalProjection := inferInstance
  have hconv_all : ∀ h : H, ∃ L : ℝ, Tendsto (fun m => ⟪h, u (σ m)⟫_ℝ) atTop (nhds L) := by
    intro h
    let p : H := (S.orthogonalProjectionOnto h : H)
    have hp_mem : p ∈ S := (S.orthogonalProjectionOnto h).2
    have hperp : h - p ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal h
    have hinner_eq : ∀ m : ℕ, ⟪h, u (σ m)⟫_ℝ = ⟪p, u (σ m)⟫_ℝ := by
      intro m
      have hum_mem : u (σ m) ∈ S :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨σ m, rfl⟩)
      have hz : ⟪h - p, u (σ m)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal S (h - p)).mp hperp (u (σ m)) hum_mem
      rw [inner_sub_left] at hz
      linarith
    simp_rw [hinner_eq]
    exact hconv_S p hp_mem
  -- Assemble continuous linear functional ℓ and apply Riesz representation
  let ℓ_fun : H → ℝ := fun h => limUnder atTop (fun m => ⟪h, u (σ m)⟫_ℝ)
  have hℓ_tend : ∀ h : H, Tendsto (fun m => ⟪h, u (σ m)⟫_ℝ) atTop (nhds (ℓ_fun h)) := fun h => by
    obtain ⟨L, hL⟩ := hconv_all h
    rwa [show ℓ_fun h = L from hL.limUnder_eq]
  let ℓ_lin : H →ₗ[ℝ] ℝ :=
    { toFun := ℓ_fun
      map_add' := fun x y => by
        have h1 := (hℓ_tend x).add (hℓ_tend y)
        have h2 := hℓ_tend (x + y)
        simp_rw [inner_add_left] at h2
        exact tendsto_nhds_unique h2 h1
      map_smul' := fun a x => by
        have h1 := (hℓ_tend x).const_mul a
        have h2 := hℓ_tend (a • x)
        simp_rw [real_inner_smul_left] at h2
        simpa using tendsto_nhds_unique h2 h1 }
  have hℓ_bound : ∀ h : H, ‖ℓ_lin h‖ ≤ 1 * ‖h‖ := by
    intro h
    rw [Real.norm_eq_abs, one_mul]
    have h1 : ∀ m : ℕ, |⟪h, u (σ m)⟫_ℝ| ≤ ‖h‖ := fun m =>
      calc |⟪h, u (σ m)⟫_ℝ| ≤ ‖h‖ * ‖u (σ m)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖h‖ * 1 := mul_le_mul_of_nonneg_left (hu _) (norm_nonneg _)
        _ = ‖h‖ := mul_one _
    exact le_of_tendsto ((hℓ_tend h).abs) (Eventually.of_forall h1)
  let ℓ : StrongDual ℝ H := ℓ_lin.mkContinuous 1 hℓ_bound
  let v : H := (InnerProductSpace.toDual ℝ H).symm ℓ
  have hv_norm : ‖v‖ ≤ 1 := by
    have hnorm_eq : ‖v‖ = ‖ℓ‖ := LinearIsometryEquiv.norm_map _ ℓ
    rw [hnorm_eq]
    exact LinearMap.mkContinuous_norm_le ℓ_lin zero_le_one hℓ_bound
  refine ⟨σ, v, hσ_mono, hv_norm, fun h => ?_⟩
  have hinner : ⟪h, v⟫_ℝ = ℓ_fun h := by
    rw [real_inner_comm]
    have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H) (y := ℓ) (x := h)
    simp [v, ℓ, ℓ_lin]
  rw [hinner]
  exact hℓ_tend h

/-- Fubini identity on `[0, L]`: `∫_0^L g(ξ) (∫_0^ξ v(s) ds) dξ = ∫_0^L (∫_s^L g(ξ) dξ) v(s) ds`. -/
private lemma integral_mul_antideriv {L : ℝ} (hL : 0 < L) {g v : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 L)))
    (hg_bd : ∃ C : ℝ, ∀ ξ ∈ Set.Ioc 0 L, |g ξ| ≤ C)
    (hv_int : Integrable v (volume.restrict (Set.Ioc 0 L))) :
    (∫ ξ in (0 : ℝ)..L, g ξ * ∫ s in (0 : ℝ)..ξ, v s) =
      ∫ s in (0 : ℝ)..L, (∫ ξ in s..L, g ξ) * v s := by
  let μ := volume.restrict (Set.Ioc 0 L)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let K : ℝ → ℝ → ℝ := fun ξ s => Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p => g p.1 * v p.2) (ξ, s)
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    obtain ⟨C, hC⟩ := hg_bd
    have hCnn : 0 ≤ C := by
      have hmid : L / 2 ∈ Set.Ioc 0 L := ⟨by linarith, by linarith⟩
      exact le_trans (abs_nonneg _) (hC (L / 2) hmid)
    have hmeas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1 * v p.2) (μ.prod μ) :=
        (hg_meas.comp_fst).mul (hv_int.aestronglyMeasurable.comp_snd)
      have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
        measurableSet_le measurable_snd measurable_fst
      exact h1.indicator hset
    have hdom_int : Integrable (fun p : ℝ × ℝ => C * ‖v p.2‖) (μ.prod μ) :=
      (integrable_const C).mul_prod hv_int.norm
    refine hdom_int.mono' hmeas ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ Set.Ioc 0 L :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with p hp
    show ‖Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun q => g q.1 * v q.2) p‖ ≤ C * ‖v p.2‖
    by_cases hle : p ∈ {q : ℝ × ℝ | q.2 ≤ q.1}
    · rw [Set.indicator_of_mem hle, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC p.1 hp) (abs_nonneg _)
    · rw [Set.indicator_of_notMem hle, norm_zero]
      exact mul_nonneg hCnn (norm_nonneg _)
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have hlhs : (∫ ξ : ℝ, (∫ s : ℝ, K ξ s ∂μ) ∂μ) =
      ∫ ξ in (0 : ℝ)..L, g ξ * ∫ s in (0 : ℝ)..ξ, v s := by
    rw [intervalIntegral.integral_of_le (le_of_lt hL)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun ξ hξ => ?_
    have hinner : (∫ s : ℝ, K ξ s ∂μ) = g ξ * ∫ s in (0 : ℝ)..ξ, v s := by
      dsimp [K, μ]
      rw [intervalIntegral.integral_of_le (le_of_lt hξ.1), ← MeasureTheory.integral_const_mul]
      have hset : Set.Ioc 0 L ∩ Set.Iic ξ = Set.Ioc 0 ξ := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, le_trans h2 hξ.2⟩, h2⟩⟩
      rw [← hset, ← MeasureTheory.setIntegral_indicator measurableSet_Iic]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
      by_cases hle : s ≤ ξ <;> simp [hle]
    exact hinner
  have hrhs : (∫ s : ℝ, (∫ ξ : ℝ, K ξ s ∂μ) ∂μ) =
      ∫ s in (0 : ℝ)..L, (∫ ξ in s..L, g ξ) * v s := by
    rw [intervalIntegral.integral_of_le (le_of_lt hL)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hinner : (∫ ξ : ℝ, K ξ s ∂μ) = (∫ ξ in s..L, g ξ) * v s := by
      dsimp [K, μ]
      rw [intervalIntegral.integral_of_le hs.2, ← MeasureTheory.integral_mul_const]
      have hset : Set.Ioc 0 L ∩ Set.Ici s = Set.Icc s L := by
        ext ξ; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨lt_of_lt_of_le hs.1 h1, h2⟩, h1⟩⟩
      have hIoc_eq : ∫ ξ in Set.Ioc s L, g ξ * v s = ∫ ξ in Set.Icc s L, g ξ * v s :=
        (MeasureTheory.integral_Icc_eq_integral_Ioc).symm
      rw [hIoc_eq, ← hset, ← MeasureTheory.setIntegral_indicator measurableSet_Ici]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun ξ _ => ?_
      by_cases hle : s ≤ ξ <;> simp [hle]
    exact hinner
  rw [← hlhs, ← hrhs]
  exact hswap

/-- First half of `(→)`: if `quadForm ≤ 0` at a nonzero `(w₀, w₀') ∈ V(x)`, Hilbert-space
maximization produces a `C¹` eigenmode `(M, w, u_rhs, a)` with `1 ≤ M`. -/
private lemma exists_variational_eigenmode {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hpos : 0 < x ⟨0, hn⟩) (hmono : StrictMono x)
    {w₀ w₀' : ℝ → ℝ} (hV : InVariationalSpace x w₀ w₀')
    (hnz : ∃ ξ ∈ Set.Icc 0 (lastNode x), w₀ ξ ≠ 0)
    (hQ_le : quadForm (lastNode x) w₀ w₀' ≤ 0) :
    ∃ (M : ℝ) (w u_rhs : ℝ → ℝ) (a : Fin n → ℝ),
      1 ≤ M ∧
      ContinuousOn w (Set.Icc 0 (lastNode x)) ∧
      ContinuousOn u_rhs (Set.Icc 0 (lastNode x)) ∧
      w 0 = 0 ∧ u_rhs (lastNode x) = 0 ∧
      0 < (∫ ξ in (0 : ℝ)..lastNode x, w ξ ^ 2) ∧
      (∀ j : Fin n, ∫ ξ in prevNode x j..x j, w ξ = 0) ∧
      (∀ s ∈ Set.Ioo 0 (lastNode x), HasDerivAt w (u_rhs s) s) ∧
      (∀ (k : Fin n) (s : ℝ), s ∈ Set.Ioo (prevNode x k) (x k) →
        HasDerivAt u_rhs (M⁻¹ * (-w s - a k)) s) := by
  set L : ℝ := lastNode x
  have hx_pos : ∀ i : Fin n, 0 < x i := fun i =>
    lt_of_lt_of_le hpos (hmono.monotone (show (⟨0, hn⟩ : Fin n) ≤ i from Nat.zero_le i.val))
  have hx_le_L : ∀ i : Fin n, x i ≤ L := fun i => by
    dsimp [L]; unfold lastNode; simp only [show 0 < n by omega, ↓reduceDIte]
    exact hmono.monotone (show i ≤ ⟨n - 1, by omega⟩ by show i.val ≤ n - 1; omega)
  have hL_pos : 0 < L := lt_of_lt_of_le (hx_pos ⟨0, hn⟩) (hx_le_L ⟨0, hn⟩)
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  have : IsFiniteMeasure μ :=
    ⟨by dsimp [μ]; rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let H := Lp ℝ 2 μ
  have hv_int : ∀ v : H, Integrable (v : ℝ → ℝ) μ := fun v =>
    (Lp.memLp v).integrable one_le_two
  let W : H → ℝ → ℝ := fun v ξ => ∫ s in (0 : ℝ)..ξ, (v : ℝ → ℝ) s
  let indH : ℝ → H := fun ξ =>
    (MemLp.of_bound (μ := μ)
      (aestronglyMeasurable_const.indicator (s := Set.Ioc 0 ξ) measurableSet_Ioc) (1 : ℝ)
      (Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs]
        by_cases hs : s ∈ Set.Ioc 0 ξ <;> simp [hs])).toLp
      (Set.indicator (Set.Ioc 0 ξ) (fun _ => (1 : ℝ)))
  have hW_inner : ∀ (v : H) (ξ : ℝ), ξ ∈ Set.Icc 0 L → W v ξ = inner ℝ (indH ξ) v := by
    intro v ξ hξ
    rw [L2.inner_def]
    dsimp [W]
    rw [intervalIntegral.integral_of_le hξ.1]
    have hcoe : (indH ξ : ℝ → ℝ) =ᵐ[μ] Set.indicator (Set.Ioc 0 ξ) (fun _ => (1 : ℝ)) :=
      MemLp.coeFn_toLp _
    have hae2 : (fun s => (v : ℝ → ℝ) s * (starRingEnd ℝ) ((indH ξ : ℝ → ℝ) s)) =ᵐ[μ]
        Set.indicator (Set.Ioc 0 ξ) (v : ℝ → ℝ) := by
      filter_upwards [hcoe] with s hs
      rw [hs, conj_trivial]
      by_cases hmem : s ∈ Set.Ioc 0 ξ <;> simp [hmem]
    symm
    rw [MeasureTheory.integral_congr_ae hae2,
      MeasureTheory.integral_indicator measurableSet_Ioc]
    have hset : Set.Ioc 0 L ∩ Set.Ioc 0 ξ = Set.Ioc 0 ξ := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc]
      exact ⟨fun h => h.2, fun h => ⟨⟨h.1, le_trans h.2 hξ.2⟩, h⟩⟩
    dsimp [μ]
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_comm, hset]
  have hindH_norm : ∀ ξ ∈ Set.Icc 0 L, ‖indH ξ‖ ≤ Real.sqrt L := by
    intro ξ hξ
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg L), Real.sq_sqrt (le_of_lt hL_pos)]
    have hsq : ‖indH ξ‖ ^ 2 = ∫ s, ‖(indH ξ : ℝ → ℝ) s‖ ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only
      rw [real_inner_self_eq_norm_sq]
    rw [hsq]
    have hcoe : (indH ξ : ℝ → ℝ) =ᵐ[μ] Set.indicator (Set.Ioc 0 ξ) (fun _ => (1 : ℝ)) :=
      MemLp.coeFn_toLp _
    have hle : (fun s => ‖(indH ξ : ℝ → ℝ) s‖ ^ 2) ≤ᵐ[μ] (fun _ => (1 : ℝ)) := by
      filter_upwards [hcoe] with s hs
      rw [hs]
      by_cases hmem : s ∈ Set.Ioc 0 ξ <;> simp [hmem]
    have hint_norm_sq : Integrable (fun s => ‖(indH ξ : ℝ → ℝ) s‖ ^ 2) μ := by
      have heq : (fun s => ‖(indH ξ : ℝ → ℝ) s‖ ^ 2) = fun s => ((indH ξ : ℝ → ℝ) s) ^ 2 := by
        ext s; simp [Real.norm_eq_abs, sq_abs]
      rw [heq]; exact (Lp.memLp (indH ξ)).integrable_sq
    calc ∫ s, ‖(indH ξ : ℝ → ℝ) s‖ ^ 2 ∂μ
        ≤ ∫ _s, (1 : ℝ) ∂μ := MeasureTheory.integral_mono_ae hint_norm_sq (integrable_const 1) hle
      _ = L := by
          rw [MeasureTheory.integral_const, smul_eq_mul, mul_one, Measure.real_def]
          dsimp [μ]
          rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (le_of_lt hL_pos)]
  have hW_bound : ∀ (v : H) (ξ : ℝ), ξ ∈ Set.Icc 0 L → |W v ξ| ≤ Real.sqrt L * ‖v‖ := by
    intro v ξ hξ
    rw [hW_inner v ξ hξ]
    calc |⟪indH ξ, v⟫_ℝ| ≤ ‖indH ξ‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ Real.sqrt L * ‖v‖ := mul_le_mul_of_nonneg_right (hindH_norm ξ hξ) (norm_nonneg _)
  -- Hölder-1/2 continuity of W v on [0, L] directly from Cauchy-Schwarz
  have hW_holder : ∀ (v : H) (ξ η : ℝ), ξ ∈ Set.Icc 0 L → η ∈ Set.Icc 0 L →
      |W v ξ - W v η| ≤ Real.sqrt |ξ - η| * ‖v‖ := by
    intro v ξ η hξ hη
    have hind_diff : ∀ a b : ℝ, a ∈ Set.Icc 0 L → b ∈ Set.Icc 0 L → a ≤ b →
        |W v b - W v a| ≤ Real.sqrt (b - a) * ‖v‖ := by
      intro a b ha hb hab
      rw [hW_inner v b hb, hW_inner v a ha, ← inner_sub_left]
      have hnorm : ‖indH b - indH a‖ ≤ Real.sqrt (b - a) := by
        rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
        have hsq : ‖indH b - indH a‖ ^ 2 = ∫ s, ‖((indH b - indH a : H) : ℝ → ℝ) s‖ ^ 2 ∂μ := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s => ?_)
          dsimp only
          rw [real_inner_self_eq_norm_sq]
        rw [hsq]
        have hae : (fun s => ‖((indH b - indH a : H) : ℝ → ℝ) s‖ ^ 2) =ᵐ[μ]
            Set.indicator (Set.Ioc a b) (fun _ => (1 : ℝ)) := by
          filter_upwards [Lp.coeFn_sub (indH b) (indH a),
            MemLp.coeFn_toLp (f := Set.indicator (Set.Ioc 0 b) (fun _ => (1 : ℝ))) _,
            MemLp.coeFn_toLp (f := Set.indicator (Set.Ioc 0 a) (fun _ => (1 : ℝ))) _] with s hsub hb' ha'
          rw [hsub, Pi.sub_apply, hb', ha']
          rcases le_or_gt s 0 with hs0 | hs0
          · have hnb : s ∉ Set.Ioc 0 b := fun h => not_lt_of_ge hs0 h.1
            have hna : s ∉ Set.Ioc 0 a := fun h => not_lt_of_ge hs0 h.1
            have hnab : s ∉ Set.Ioc a b := fun h => not_lt_of_ge (le_trans hs0 ha.1) h.1
            simp [Set.indicator_of_notMem, hnb, hna, hnab]
          · rcases le_or_gt s a with hsa | hsa
            · have hb_mem : s ∈ Set.Ioc 0 b := ⟨hs0, le_trans hsa hab⟩
              have ha_mem : s ∈ Set.Ioc 0 a := ⟨hs0, hsa⟩
              have hnab : s ∉ Set.Ioc a b := fun h => not_lt_of_ge hsa h.1
              simp [Set.indicator_of_mem, Set.indicator_of_notMem, hb_mem, ha_mem, hnab]
            · rcases le_or_gt s b with hsb | hsb
              · have hb_mem : s ∈ Set.Ioc 0 b := ⟨hs0, hsb⟩
                have hna : s ∉ Set.Ioc 0 a := fun h => not_lt_of_ge h.2 hsa
                have hab_mem : s ∈ Set.Ioc a b := ⟨hsa, hsb⟩
                simp [Set.indicator_of_mem, Set.indicator_of_notMem, hb_mem, hna, hab_mem]
              · have hnb : s ∉ Set.Ioc 0 b := fun h => not_lt_of_ge h.2 hsb
                have hna : s ∉ Set.Ioc 0 a := fun h => not_lt_of_ge h.2 (lt_of_le_of_lt hab hsb)
                have hnab : s ∉ Set.Ioc a b := fun h => not_lt_of_ge h.2 hsb
                simp [Set.indicator_of_notMem, hnb, hna, hnab]
        rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Ioc,
          MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
          Measure.restrict_apply measurableSet_Ioc]
        have hset : Set.Ioc a b ∩ Set.Ioc 0 L = Set.Ioc a b := by
          ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc]
          exact ⟨fun h => h.1, fun h => ⟨h, lt_of_le_of_lt ha.1 h.1, le_trans h.2 hb.2⟩⟩
        rw [hset, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
      calc |⟪indH b - indH a, v⟫_ℝ| ≤ ‖indH b - indH a‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ Real.sqrt (b - a) * ‖v‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    rcases le_total ξ η with hle | hge
    · rw [abs_sub_comm (W v ξ) (W v η), abs_sub_comm ξ η, abs_of_nonneg (show 0 ≤ η - ξ by linarith)]
      exact hind_diff ξ η hξ hη hle
    · rw [abs_of_nonneg (show 0 ≤ ξ - η by linarith)]
      exact hind_diff η ξ hη hξ hge
  have hW_cont : ∀ v : H, ContinuousOn (W v) (Set.Icc 0 L) := by
    intro v
    rw [Metric.continuousOn_iff]
    intro ξ hξ ε hε
    refine ⟨(ε / (‖v‖ + 1)) ^ 2, by positivity, fun η hη hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hsqrt : Real.sqrt |η - ξ| < ε / (‖v‖ + 1) := by
      have h1 : Real.sqrt |η - ξ| < Real.sqrt ((ε / (‖v‖ + 1)) ^ 2) :=
        Real.sqrt_lt_sqrt (abs_nonneg _) hdist
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hle := hW_holder v η ξ hη hξ
    have hlt : Real.sqrt |η - ξ| * ‖v‖ < ε := by
      have hpos1 : 0 < ‖v‖ + 1 := by positivity
      have hmul : Real.sqrt |η - ξ| * (‖v‖ + 1) < ε := (lt_div_iff₀ hpos1).mp hsqrt
      nlinarith [Real.sqrt_nonneg |η - ξ|]
    linarith
  -- Constraint functions φ_j(s) = ∫_s^L 1_{(prevNode x j, x j]} dξ
  let φ_fn : Fin n → ℝ → ℝ := fun j s =>
    if s ≤ prevNode x j then x j - prevNode x j
    else if s ≤ x j then x j - s
    else 0
  have hφ_cont : ∀ j : Fin n, Continuous (φ_fn j) := by
    intro j
    unfold φ_fn
    refine Continuous.if_le continuous_const
      (Continuous.if_le (continuous_const.sub continuous_id) continuous_const
        continuous_id continuous_const (fun s hs => by simp [hs]))
      continuous_id continuous_const ?_
    intro s hs
    have hprev_le : prevNode x j ≤ x j := by
      unfold prevNode; split_ifs with h0
      · exact le_of_lt (hmono (show (⟨j.val - 1, _⟩ : Fin n) < j by show j.val - 1 < j.val; omega))
      · exact le_of_lt (hx_pos j)
    rw [hs]; simp [hprev_le]
  let φH : Fin n → H := fun j =>
    (MemLp.of_bound (μ := μ) (hφ_cont j).aestronglyMeasurable L (Eventually.of_forall fun s => by
      have hprev_nn : 0 ≤ prevNode x j := by
        unfold prevNode; split_ifs with h0
        · exact le_of_lt (hx_pos _)
        · exact le_rfl
      have hprev_le : prevNode x j ≤ x j := by
        unfold prevNode; split_ifs with h0
        · exact le_of_lt (hmono (show (⟨j.val - 1, _⟩ : Fin n) < j by show j.val - 1 < j.val; omega))
        · exact le_of_lt (hx_pos j)
      rw [Real.norm_eq_abs]
      dsimp [φ_fn]
      split_ifs with h1 h2
      · rw [abs_of_nonneg (by linarith)]; linarith [hx_le_L j]
      · rw [abs_of_nonneg (by linarith)]; linarith [hx_le_L j]
      · rw [abs_zero]; exact le_of_lt hL_pos)).toLp (φ_fn j)
  -- Prove ∫_{prevNode x j}^{x j} W v = ⟪φH j, v⟫_ℝ via our Fubini lemma!
  have hconstraint_eq : ∀ (v : H) (j : Fin n),
      (∫ ξ in prevNode x j..x j, W v ξ) = ⟪φH j, v⟫_ℝ := by
    intro v j
    have hprev_nn : 0 ≤ prevNode x j := by
      unfold prevNode; split_ifs with h0
      · exact le_of_lt (hx_pos _)
      · exact le_rfl
    have hprev_le : prevNode x j ≤ x j := by
      unfold prevNode; split_ifs with h0
      · exact le_of_lt (hmono (show (⟨j.val - 1, _⟩ : Fin n) < j by show j.val - 1 < j.val; omega))
      · exact le_of_lt (hx_pos j)
    let g : ℝ → ℝ := Set.indicator (Set.Ioc (prevNode x j) (x j)) (fun _ => (1 : ℝ))
    have hfub := integral_mul_antideriv (g := g) hL_pos
      (aestronglyMeasurable_const.indicator measurableSet_Ioc)
      ⟨1, fun ξ _ => by dsimp [g]; by_cases hm : ξ ∈ Set.Ioc (prevNode x j) (x j) <;> simp [hm]⟩
      (hv_int v)
    have hlhs : (∫ ξ in (0 : ℝ)..L, g ξ * W v ξ) = ∫ ξ in prevNode x j..x j, W v ξ := by
      rw [intervalIntegral.integral_of_le (le_of_lt hL_pos), intervalIntegral.integral_of_le hprev_le]
      have hfun : (fun ξ => g ξ * W v ξ) = Set.indicator (Set.Ioc (prevNode x j) (x j)) (W v) := by
        ext ξ; dsimp [g]; by_cases hm : ξ ∈ Set.Ioc (prevNode x j) (x j) <;> simp [hm]
      rw [hfun, MeasureTheory.integral_indicator measurableSet_Ioc]
      have hset : Set.Ioc 0 L ∩ Set.Ioc (prevNode x j) (x j) = Set.Ioc (prevNode x j) (x j) := by
        ext ξ; simp only [Set.mem_inter_iff, Set.mem_Ioc]
        exact ⟨fun h => h.2, fun h => ⟨⟨lt_of_le_of_lt hprev_nn h.1, le_trans h.2 (hx_le_L j)⟩, h⟩⟩
      rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_comm, hset]
    have hrhs : (∫ s in (0 : ℝ)..L, (∫ ξ in s..L, g ξ) * (v : ℝ → ℝ) s) = ⟪φH j, v⟫_ℝ := by
      rw [L2.inner_def, intervalIntegral.integral_of_le (le_of_lt hL_pos)]
      have hcoe : (φH j : ℝ → ℝ) =ᵐ[μ] φ_fn j := MemLp.coeFn_toLp _
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hcoe, ae_restrict_mem measurableSet_Ioc] with s hs_coe hs_mem
      rw [hs_coe, RCLike.inner_apply, conj_trivial, mul_comm ((v : ℝ → ℝ) s) (φ_fn j s)]
      congr 1
      -- Show ∫ ξ in s..L, g ξ = φ_fn j s
      rw [intervalIntegral.integral_of_le hs_mem.2]
      dsimp [g, φ_fn]
      rw [MeasureTheory.integral_indicator measurableSet_Ioc, MeasureTheory.setIntegral_const,
        smul_eq_mul, mul_one, Measure.real_def, Measure.restrict_apply measurableSet_Ioc]
      split_ifs with h1 h2
      · have hset : Set.Ioc (prevNode x j) (x j) ∩ Set.Ioc s L = Set.Ioc (prevNode x j) (x j) := by
          ext ξ; simp only [Set.mem_inter_iff, Set.mem_Ioc]
          exact ⟨fun h => h.1, fun h => ⟨h, lt_of_le_of_lt h1 h.1, le_trans h.2 (hx_le_L j)⟩⟩
        rw [hset, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
      · have hset : Set.Ioc (prevNode x j) (x j) ∩ Set.Ioc s L = Set.Ioc s (x j) := by
          ext ξ; simp only [Set.mem_inter_iff, Set.mem_Ioc]
          exact ⟨fun h => ⟨h.2.1, h.1.2⟩, fun h => ⟨⟨lt_trans (lt_of_not_ge h1) h.1, h.2⟩, h.1, le_trans h.2 (hx_le_L j)⟩⟩
        rw [hset, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
      · have hset : Set.Ioc (prevNode x j) (x j) ∩ Set.Ioc s L = ∅ := by
          ext ξ; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, hle⟩, hgt, _⟩; linarith
        rw [hset, measure_empty, ENNReal.toReal_zero]
    rw [← hlhs, ← hrhs]
    exact hfub
  -- Closed subspace K = (span {φH j})ᗮ ⊆ H
  let Sφ : Submodule ℝ H := Submodule.span ℝ (Set.range φH)
  let K : Submodule ℝ H := Sφᗮ
  have hmemK_iff : ∀ v : H, v ∈ K ↔ ∀ j : Fin n, ∫ ξ in prevNode x j..x j, W v ξ = 0 := by
    intro v
    constructor
    · intro hv j
      rw [hconstraint_eq v j]
      exact (Submodule.mem_orthogonal Sφ v).mp hv (φH j) (Submodule.subset_span ⟨j, rfl⟩)
    · intro hall
      rw [Submodule.mem_orthogonal]
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨j, rfl⟩; rw [← hconstraint_eq v j]; exact hall j
      · simp
      · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
      · intro a b _ hb; rw [real_inner_smul_left, hb, mul_zero]
  -- Objective J(v) = ∫_0^L (W v ξ)^2 dξ
  let J : H → ℝ := fun v => ∫ ξ in (0 : ℝ)..L, W v ξ ^ 2
  have hJ_nn : ∀ v : H, 0 ≤ J v := fun v =>
    intervalIntegral.integral_nonneg (le_of_lt hL_pos) (fun ξ _ => sq_nonneg _)
  have hJ_le : ∀ v : H, J v ≤ L ^ 2 * ‖v‖ ^ 2 := by
    intro v
    dsimp [J]
    have hcont_sq : ContinuousOn (fun ξ => W v ξ ^ 2) (Set.Icc 0 L) := (hW_cont v).pow 2
    have h1 : ∫ ξ in (0 : ℝ)..L, W v ξ ^ 2 ≤ ∫ _ξ in (0 : ℝ)..L, (Real.sqrt L * ‖v‖) ^ 2 := by
      refine intervalIntegral.integral_mono_on (le_of_lt hL_pos)
        (hcont_sq.intervalIntegrable_of_Icc (le_of_lt hL_pos))
        intervalIntegrable_const (fun ξ hξ => ?_)
      have hb := hW_bound v ξ hξ
      have hsq : |W v ξ| ^ 2 ≤ (Real.sqrt L * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hb 2
      rwa [sq_abs] at hsq
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_pow,
      Real.sq_sqrt (le_of_lt hL_pos)] at h1
    linarith
  -- Embed the counterexample (w₀, w₀') into K to show M ≥ 1
  let v₀ : H := hV.1.toLp w₀'
  have hWv₀ : ∀ ξ ∈ Set.Icc 0 L, W v₀ ξ = w₀ ξ := by
    intro ξ hξ
    rw [hV.2.1 ξ hξ]
    dsimp [W]
    rw [intervalIntegral.integral_of_le hξ.1, intervalIntegral.integral_of_le hξ.1]
    have hcoe : (v₀ : ℝ → ℝ) =ᵐ[μ] w₀' := MemLp.coeFn_toLp _
    refine MeasureTheory.integral_congr_ae ?_
    exact ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right hξ.2) hcoe
  have hv₀_memK : v₀ ∈ K := by
    rw [hmemK_iff]
    intro j
    have hprev_nn : 0 ≤ prevNode x j := by
      unfold prevNode; split_ifs with h0
      · exact le_of_lt (hx_pos _)
      · exact le_rfl
    have hprev_le : prevNode x j ≤ x j := by
      unfold prevNode; split_ifs with h0
      · exact le_of_lt (hmono (show (⟨j.val - 1, _⟩ : Fin n) < j by show j.val - 1 < j.val; omega))
      · exact le_of_lt (hx_pos j)
    have hcongr : ∫ ξ in prevNode x j..x j, W v₀ ξ = ∫ ξ in prevNode x j..x j, w₀ ξ :=
      intervalIntegral.integral_congr fun ξ hξ => by
        rw [Set.uIcc_of_le hprev_le] at hξ
        exact hWv₀ ξ ⟨le_trans hprev_nn hξ.1, le_trans hξ.2 (hx_le_L j)⟩
    rw [hcongr]
    exact hV.2.2 j
  have hJv₀_pos : 0 < J v₀ := by
    obtain ⟨ξ₁, hξ₁_mem, hξ₁_ne⟩ := hnz
    have hsq_pos : 0 < W v₀ ξ₁ ^ 2 := by rw [hWv₀ ξ₁ hξ₁_mem]; exact sq_pos_of_ne_zero hξ₁_ne
    exact intervalIntegral.integral_pos hL_pos ((hW_cont v₀).pow 2)
      (fun ξ _ => sq_nonneg _) ⟨ξ₁, hξ₁_mem, hsq_pos⟩
  have hnorm_v₀_sq : ‖v₀‖ ^ 2 = ∫ ξ in (0 : ℝ)..L, w₀' ξ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le (le_of_lt hL_pos)]
    have hcoe : (v₀ : ℝ → ℝ) =ᵐ[μ] w₀' := MemLp.coeFn_toLp _
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hcoe] with s hs
    rw [hs, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hnorm_v₀_le : ‖v₀‖ ^ 2 ≤ J v₀ := by
    have hJw : J v₀ = ∫ ξ in (0 : ℝ)..L, w₀ ξ ^ 2 :=
      intervalIntegral.integral_congr fun ξ hξ => by
        rw [Set.uIcc_of_le (le_of_lt hL_pos)] at hξ; rw [hWv₀ ξ hξ]
    rw [hnorm_v₀_sq, hJw]
    unfold quadForm at hQ_le
    have hint1 : IntervalIntegrable (fun ξ => w₀' ξ ^ 2) volume 0 L :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hL_pos)).mpr (hV.1.integrable_sq)
    have hint2 : IntervalIntegrable (fun ξ => w₀ ξ ^ 2) volume 0 L := by
      have hEq : Set.EqOn (fun ξ => w₀ ξ ^ 2) (fun ξ => W v₀ ξ ^ 2) (Set.Icc 0 L) :=
        fun ξ hξ => by dsimp only; rw [hWv₀ ξ hξ]
      exact (((hW_cont v₀).pow 2).congr hEq).intervalIntegrable_of_Icc (le_of_lt hL_pos)
    rw [intervalIntegral.integral_sub hint1 hint2] at hQ_le
    linarith
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have hJ0 : J 0 = 0 := by
      have h0fn : ((0 : H) : ℝ → ℝ) =ᵐ[μ] (fun _ => (0 : ℝ)) := Lp.coeFn_zero ℝ 2 μ
      have hW0 : ∀ ξ ∈ Set.Icc 0 L, W 0 ξ = 0 := fun ξ hξ => by
        dsimp [W]
        rw [intervalIntegral.integral_of_le hξ.1]
        have := MeasureTheory.integral_congr_ae
          (ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right hξ.2) h0fn)
        simpa using this
      dsimp [J]
      have hcongr : ∫ ξ in (0 : ℝ)..L, W 0 ξ ^ 2 = ∫ _ξ in (0 : ℝ)..L, (0 : ℝ) :=
        intervalIntegral.integral_congr fun ξ hξ => by
          rw [Set.uIcc_of_le (le_of_lt hL_pos)] at hξ; rw [hW0 ξ hξ, zero_pow two_ne_zero]
      exact hcongr.trans intervalIntegral.integral_zero
    rw [h0, hJ0] at hJv₀_pos; exact lt_irrefl 0 hJv₀_pos
  -- Supremum M = sSup {J v | v ∈ K, ‖v‖ ≤ 1} satisfies 1 ≤ M ≤ L^2
  let Sval : Set ℝ := {r : ℝ | ∃ v : H, v ∈ K ∧ ‖v‖ ≤ 1 ∧ r = J v}
  have hSval_bdd : BddAbove Sval := by
    refine ⟨L ^ 2, ?_⟩
    rintro _ ⟨v, _, hv1, rfl⟩
    have hsq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    have := hJ_le v
    nlinarith [sq_nonneg L]
  have hJ_smul : ∀ (a : ℝ) (v : H), J (a • v) = a ^ 2 * J v := by
    intro a v
    dsimp [J]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le (le_of_lt hL_pos)] at hξ
    rw [hW_inner (a • v) ξ hξ, hW_inner v ξ hξ, real_inner_smul_right]; ring
  let u₀ : H := (‖v₀‖⁻¹) • v₀
  have hu₀_mem : u₀ ∈ K := K.smul_mem _ hv₀_memK
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp [u₀]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv₀_ne)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
  have hSval_ne : Sval.Nonempty := ⟨J u₀, u₀, hu₀_mem, le_of_eq hu₀_norm, rfl⟩
  set M : ℝ := sSup Sval
  have hM_ge1 : 1 ≤ M := by
    have hJu₀ : 1 ≤ J u₀ := by
      dsimp [u₀]; rw [hJ_smul, inv_pow]
      have hpos_sq : 0 < ‖v₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv₀_ne) 2
      rw [← div_eq_inv_mul, one_le_div hpos_sq]
      exact hnorm_v₀_le
    exact le_trans hJu₀ (le_csSup hSval_bdd ⟨u₀, hu₀_mem, le_of_eq hu₀_norm, rfl⟩)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  -- Take a maximizing sequence u_k ∈ K with ‖u_k‖ ≤ 1 and J(u_k) → M
  have hex_seq : ∀ k : ℕ, ∃ v : H, v ∈ K ∧ ‖v‖ ≤ 1 ∧ M - 1 / ((k : ℝ) + 1) < J v := by
    intro k
    have hlt : M - 1 / ((k : ℝ) + 1) < M := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨r, ⟨v, hvK, hvn, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hSval_ne hlt
    exact ⟨v, hvK, hvn, hr⟩
  choose u huK hunorm huJ using hex_seq
  -- Extract weakly convergent subsequence u (σ m) ⇀ v* via Cantor diagonalization + Riesz
  obtain ⟨σ, vstar, hσ_mono, hvstar_norm, hweak⟩ := exists_weakly_convergent_subseq u hunorm
  -- v* ∈ K
  have hvstar_K : vstar ∈ K := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    have h0 : ∀ m : ℕ, ⟪y, u (σ m)⟫_ℝ = 0 := fun m =>
      (Submodule.mem_orthogonal Sφ (u (σ m))).mp (huK (σ m)) y hy
    have htend := hweak y
    simp_rw [h0] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  -- Dominated convergence gives J(u (σ m)) → J(v*), hence J(v*) = M
  have hJ_tend : Tendsto (fun m => J (u (σ m))) atTop (nhds (J vstar)) := by
    have hW_pt : ∀ ξ ∈ Set.Icc 0 L, Tendsto (fun m => W (u (σ m)) ξ ^ 2) atTop (nhds (W vstar ξ ^ 2)) := by
      intro ξ hξ
      simp_rw [hW_inner _ ξ hξ]
      exact (hweak (indH ξ)).pow 2
    have hdom : ∀ m : ℕ, ∀ᵐ ξ ∂μ, ‖W (u (σ m)) ξ ^ 2‖ ≤ L := by
      intro m
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hb := hW_bound (u (σ m)) ξ ⟨le_of_lt hξ.1, hξ.2⟩
      have hb1 : |W (u (σ m)) ξ| ≤ Real.sqrt L :=
        le_trans hb (by nlinarith [hunorm (σ m), Real.sqrt_nonneg L])
      have hsq : |W (u (σ m)) ξ| ^ 2 ≤ (Real.sqrt L) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb1 2
      rwa [sq_abs, Real.sq_sqrt (le_of_lt hL_pos)] at hsq
    have hmeas : ∀ m : ℕ, AEStronglyMeasurable (fun ξ => W (u (σ m)) ξ ^ 2) μ := fun m =>
      ((hW_cont (u (σ m))).pow 2).mono Set.Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc
    have hae_tend : ∀ᵐ ξ ∂μ, Tendsto (fun m => W (u (σ m)) ξ ^ 2) atTop (nhds (W vstar ξ ^ 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
      exact hW_pt ξ ⟨le_of_lt hξ.1, hξ.2⟩
    have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => L)
      hmeas (integrable_const L) hdom hae_tend
    simpa [J, μ, intervalIntegral.integral_of_le (le_of_lt hL_pos)] using hdct
  have hJ_vstar : J vstar = M := by
    have hle : J vstar ≤ M := le_csSup hSval_bdd ⟨vstar, hvstar_K, hvstar_norm, rfl⟩
    have hge : M ≤ J vstar := by
      have hlb : ∀ m : ℕ, M - 1 / ((σ m : ℝ) + 1) ≤ J (u (σ m)) := fun m => le_of_lt (huJ (σ m))
      have ht_lb : Tendsto (fun m : ℕ => M - 1 / ((σ m : ℝ) + 1)) atTop (nhds M) := by
        have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / ((σ m : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ_mono.tendsto_atTop
        simpa using tendsto_const_nhds.sub hinv
      exact le_of_tendsto_of_tendsto ht_lb hJ_tend (Eventually.of_forall hlb)
    exact le_antisymm hle hge
  -- Since J(v*) = M > 0 and ‖v*‖ ≤ 1, we must have ‖v*‖ = 1 and J(v) ≤ M * ‖v‖² for all v ∈ K
  have hJ_le_M : ∀ v : H, v ∈ K → J v ≤ M * ‖v‖ ^ 2 := by
    intro v hvK
    by_cases hv0 : v = 0
    · subst hv0
      have hJ0 : J 0 = 0 := by
        have h0fn : ((0 : H) : ℝ → ℝ) =ᵐ[μ] (fun _ => (0 : ℝ)) := Lp.coeFn_zero ℝ 2 μ
        have hW0 : ∀ ξ ∈ Set.Icc 0 L, W 0 ξ = 0 := fun ξ hξ => by
          dsimp [W]
          rw [intervalIntegral.integral_of_le hξ.1]
          simpa using MeasureTheory.integral_congr_ae
            (ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right hξ.2) h0fn)
        dsimp [J]
        have hcongr : ∫ ξ in (0 : ℝ)..L, W 0 ξ ^ 2 = ∫ _ξ in (0 : ℝ)..L, (0 : ℝ) :=
          intervalIntegral.integral_congr fun ξ hξ => by
            rw [Set.uIcc_of_le (le_of_lt hL_pos)] at hξ; rw [hW0 ξ hξ, zero_pow two_ne_zero]
        exact hcongr.trans intervalIntegral.integral_zero
      rw [hJ0]; positivity
    · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hle : J ((‖v‖⁻¹) • v) ≤ M :=
        le_csSup hSval_bdd ⟨(‖v‖⁻¹) • v, K.smul_mem _ hvK, by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
            inv_mul_cancel₀ (ne_of_gt hnorm_pos)], rfl⟩
      rw [hJ_smul, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (pow_pos hnorm_pos 2)] at hle
      exact hle
  have hvstar_norm1 : ‖vstar‖ = 1 := by
    have h1 : M ≤ M * ‖vstar‖ ^ 2 := by have h := hJ_le_M vstar hvstar_K; rwa [hJ_vstar] at h
    have h2 : 1 ≤ ‖vstar‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg vstar]
  -- First variation (Euler–Lagrange): for all η ∈ K, ∫_0^L W(v*) W(η) = M ⟪v*, η⟫
  have hEL : ∀ η : H, η ∈ K → (∫ ξ in (0 : ℝ)..L, W vstar ξ * W η ξ) = M * ⟪vstar, η⟫_ℝ := by
    intro η hηK
    have hquad_le : ∀ ε : ℝ,
        2 * ε * ((∫ ξ in (0 : ℝ)..L, W vstar ξ * W η ξ) - M * ⟪vstar, η⟫_ℝ) +
        ε ^ 2 * (J η - M * ‖η‖ ^ 2) ≤ 0 := by
      intro ε
      have hle := hJ_le_M (vstar + ε • η) (K.add_mem hvstar_K (K.smul_mem ε hηK))
      have hJ_exp : J (vstar + ε • η) =
          J vstar + 2 * ε * (∫ ξ in (0 : ℝ)..L, W vstar ξ * W η ξ) + ε ^ 2 * J η := by
        dsimp [J]
        have hW_add : ∀ ξ ∈ Set.Icc 0 L, W (vstar + ε • η) ξ = W vstar ξ + ε * W η ξ := by
          intro ξ hξ
          rw [hW_inner _ ξ hξ, hW_inner vstar ξ hξ, hW_inner η ξ hξ, inner_add_right, real_inner_smul_right]
        have hcongr : ∫ ξ in (0 : ℝ)..L, W (vstar + ε • η) ξ ^ 2 =
            ∫ ξ in (0 : ℝ)..L, (W vstar ξ ^ 2 + (2 * ε) * (W vstar ξ * W η ξ) + ε ^ 2 * W η ξ ^ 2) :=
          intervalIntegral.integral_congr fun ξ hξ => by
            rw [Set.uIcc_of_le (le_of_lt hL_pos)] at hξ; rw [hW_add ξ hξ]; ring
        have hi1 : IntervalIntegrable (fun ξ => W vstar ξ ^ 2) volume 0 L :=
          ((hW_cont vstar).pow 2).intervalIntegrable_of_Icc (μ := volume) (le_of_lt hL_pos)
        have hi2 : IntervalIntegrable (fun ξ => 2 * ε * (W vstar ξ * W η ξ)) volume 0 L :=
          (((hW_cont vstar).mul (hW_cont η)).const_mul (2 * ε)).intervalIntegrable_of_Icc (μ := volume) (le_of_lt hL_pos)
        have hi3 : IntervalIntegrable (fun ξ => ε ^ 2 * W η ξ ^ 2) volume 0 L :=
          (((hW_cont η).pow 2).const_mul (ε ^ 2)).intervalIntegrable_of_Icc (μ := volume) (le_of_lt hL_pos)
        rw [hcongr, intervalIntegral.integral_add (hi1.add hi2) hi3,
          intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hnorm_exp : ‖vstar + ε • η‖ ^ 2 = ‖vstar‖ ^ 2 + 2 * ε * ⟪vstar, η⟫_ℝ + ε ^ 2 * ‖η‖ ^ 2 := by
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
      rw [hJ_exp, hnorm_exp, hJ_vstar, hvstar_norm1, one_pow] at hle
      linarith
    set A : ℝ := (∫ ξ in (0 : ℝ)..L, W vstar ξ * W η ξ) - M * ⟪vstar, η⟫_ℝ
    set B : ℝ := J η - M * ‖η‖ ^ 2
    by_contra hAne
    have hA_ne : A ≠ 0 := sub_ne_zero.mpr hAne
    -- Pick ε with same sign as A and small enough that 2 ε A + ε^2 B > 0
    let ε : ℝ := A / (2 * (|B| + 1))
    have h1 := hquad_le ε
    have hdenom : 0 < 2 * (|B| + 1) := by positivity
    have h2 : 2 * ε * A + ε ^ 2 * B = A ^ 2 * (4 * (|B| + 1) + B) / (2 * (|B| + 1)) ^ 2 := by
      dsimp [ε]; field_simp [ne_of_gt hdenom]; ring
    have hnum_pos : 0 < A ^ 2 * (4 * (|B| + 1) + B) := by
      have hA2 : 0 < A ^ 2 := sq_pos_of_ne_zero hA_ne
      have hB4 : 0 < 4 * (|B| + 1) + B := by linarith [neg_abs_le B]
      exact mul_pos hA2 hB4
    have hpos : 0 < 2 * ε * A + ε ^ 2 * B := by rw [h2]; exact div_pos hnum_pos (sq_pos_of_ne_zero (ne_of_gt hdenom))
    linarith
  -- Express ∫_0^L W(v*) W(η) = ⟪FH, η⟫_ℝ via Fubini with F_fn(s) = ∫_s^L W(v*)(ξ) dξ
  let F_fn : ℝ → ℝ := fun s => ∫ ξ in s..L, W vstar ξ
  have hF_cont : ContinuousOn F_fn (Set.Icc 0 L) := by
    -- Lipschitz on [0, L] since |W vstar| ≤ √L
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    set Bw : ℝ := Real.sqrt L * ‖vstar‖ + 1
    have hBw_pos : 0 < Bw := by positivity
    refine ⟨ε / Bw, div_pos hε hBw_pos, fun u hu hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hdiff : F_fn u - F_fn s = ∫ ξ in u..s, W vstar ξ := by
      have h1 : IntervalIntegrable (W vstar) volume u s :=
        ((hW_cont vstar).mono (Set.uIcc_subset_Icc hu hs)).intervalIntegrable
      have h2 : IntervalIntegrable (W vstar) volume s L :=
        ((hW_cont vstar).mono (Set.Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc hs.2
      dsimp [F_fn]; linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    rw [hdiff]
    have hbd_int : |∫ ξ in u..s, W vstar ξ| ≤ (Real.sqrt L * ‖vstar‖) * |s - u| := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.sqrt L * ‖vstar‖)
        (a := u) (b := s) (f := W vstar) (fun ξ hξ => by
          rw [Real.norm_eq_abs]
          have hmem : ξ ∈ Set.Icc 0 L :=
            Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hu hs) hξ
          exact hW_bound vstar ξ hmem)
      simpa [Real.norm_eq_abs, mul_comm] using h
    have hlt : (Real.sqrt L * ‖vstar‖) * |s - u| < ε := by
      rw [abs_sub_comm] at hdist
      have h1 : Bw * |s - u| < ε := (lt_div_iff₀ hBw_pos).mp hdist |> fun h => by linarith
      dsimp [Bw] at h1; nlinarith [abs_nonneg (s - u)]
    linarith
  have hF_deriv_Ioo : ∀ s ∈ Set.Ioo 0 L, HasDerivAt F_fn (-W vstar s) s := by
    intro s hs
    have hF_eq : F_fn =ᶠ[nhds s] fun u => (∫ ξ in (0 : ℝ)..L, W vstar ξ) - ∫ ξ in (0 : ℝ)..u, W vstar ξ := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
      have h1 : IntervalIntegrable (W vstar) volume 0 u :=
        ((hW_cont vstar).mono (Set.Icc_subset_Icc_right (le_of_lt hu.2))).intervalIntegrable_of_Icc (le_of_lt hu.1)
      have h2 : IntervalIntegrable (W vstar) volume u L :=
        ((hW_cont vstar).mono (Set.Icc_subset_Icc_left (le_of_lt hu.1))).intervalIntegrable_of_Icc (le_of_lt hu.2)
      dsimp [F_fn]; linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hca : ContinuousAt (W vstar) s :=
      (hW_cont vstar).continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hprim : HasDerivAt (fun u => ∫ ξ in (0 : ℝ)..u, W vstar ξ) (W vstar s) s := by
      let Wext : ℝ → ℝ := fun u => W vstar (max 0 (min L u))
      have hWext_cont : Continuous Wext :=
        (hW_cont vstar).comp_continuous (continuous_const.max (continuous_const.min continuous_id))
          (fun u => ⟨le_max_left _ _, max_le (le_of_lt hL_pos) (min_le_left _ _)⟩)
      have hWext_eq : ∀ u ∈ Set.Icc 0 L, Wext u = W vstar u := fun u hu => by
        dsimp [Wext]; rw [min_eq_right hu.2, max_eq_right hu.1]
      have hd_ext : HasDerivAt (fun u => ∫ ξ in (0 : ℝ)..u, Wext ξ) (Wext s) s :=
        intervalIntegral.integral_hasDerivAt_right (hWext_cont.intervalIntegrable 0 s)
          hWext_cont.stronglyMeasurable.stronglyMeasurableAtFilter hWext_cont.continuousAt
      rw [hWext_eq s ⟨le_of_lt hs.1, le_of_lt hs.2⟩] at hd_ext
      refine hd_ext.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
      exact intervalIntegral.integral_congr fun ξ hξ => by
        rw [Set.uIcc_of_le (le_of_lt hu.1)] at hξ
        exact (hWext_eq ξ ⟨hξ.1, le_trans hξ.2 (le_of_lt hu.2)⟩).symm
    have hd := (hasDerivAt_const s (∫ ξ in (0 : ℝ)..L, W vstar ξ)).fun_sub hprim
    simpa [zero_sub] using hd.congr_of_eventuallyEq hF_eq
  obtain ⟨BF, hBF⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_cont
  let FH : H := (MemLp.of_bound (μ := μ)
    ((hF_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) BF
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hBF s ⟨le_of_lt hs.1, hs.2⟩)).toLp F_fn
  have hF_inner : ∀ η : H, (∫ ξ in (0 : ℝ)..L, W vstar ξ * W η ξ) = ⟪FH, η⟫_ℝ := by
    intro η
    have hfub := integral_mul_antideriv hL_pos
      ((hW_cont vstar).mono Set.Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc)
      ⟨Real.sqrt L * ‖vstar‖, fun ξ hξ => hW_bound vstar ξ ⟨le_of_lt hξ.1, hξ.2⟩⟩
      (hv_int η)
    rw [hfub, L2.inner_def, intervalIntegral.integral_of_le (le_of_lt hL_pos)]
    have hcoe : (FH : ℝ → ℝ) =ᵐ[μ] F_fn := MemLp.coeFn_toLp _
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hcoe] with s hs
    rw [hs, RCLike.inner_apply, conj_trivial, mul_comm]
  -- M • v* - FH ∈ Kᗮ = (Sφᗮ)ᗮ = Sφ = span {φH j}!
  have horth : M • vstar - FH ∈ Sφᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro η hηK
    rw [real_inner_comm, inner_sub_left, real_inner_smul_left, ← hF_inner η, hEL η hηK, sub_self]
  have : FiniteDimensional ℝ Sφ := FiniteDimensional.span_of_finite ℝ (Set.finite_range φH)
  have : CompleteSpace Sφ := Sφ.closed_of_finiteDimensional.completeSpace_coe
  rw [Submodule.orthogonal_orthogonal] at horth
  -- Write M • v* - FH = ∑ j, a j • φH j
  have hspan_comb : ∃ a : Fin n → ℝ, M • vstar - FH = ∑ j : Fin n, a j • φH j := by
    rw [Submodule.mem_span_range_iff_exists_fun] at horth
    obtain ⟨a, ha⟩ := horth
    exact ⟨a, ha.symm⟩
  obtain ⟨a, ha_eq⟩ := hspan_comb
  -- Explicit C⁰ representative u_rhs of v* on [0, L]
  let u_rhs : ℝ → ℝ := fun s => M⁻¹ * (F_fn s + ∑ j : Fin n, a j * φ_fn j s)
  have hu_rhs_cont : ContinuousOn u_rhs (Set.Icc 0 L) :=
    continuousOn_const.mul (hF_cont.add
      (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hφ_cont j).continuousOn))
  have hvstar_ae : (vstar : ℝ → ℝ) =ᵐ[μ] u_rhs := by
    have hv_eq : vstar = M⁻¹ • (FH + ∑ j : Fin n, a j • φH j) := by
      have h1 : M • vstar = FH + ∑ j : Fin n, a j • φH j := eq_add_of_sub_eq' ha_eq
      rw [← h1, smul_smul, inv_mul_cancel₀ (ne_of_gt hM_pos), one_smul]
    -- Push coeFn through smul, add, finset sum
    have hF_ae : (FH : ℝ → ℝ) =ᵐ[μ] F_fn := MemLp.coeFn_toLp _
    have hφ_ae : ∀ j : Fin n, (φH j : ℝ → ℝ) =ᵐ[μ] φ_fn j := fun j => MemLp.coeFn_toLp _
    have hsum_ae : ((∑ j : Fin n, a j • φH j : H) : ℝ → ℝ) =ᵐ[μ]
        (fun s => ∑ j : Fin n, a j * φ_fn j s) := by
      -- Induction over Finset.univ
      have hgen : ∀ S : Finset (Fin n), ((∑ j ∈ S, a j • φH j : H) : ℝ → ℝ) =ᵐ[μ]
          (fun s => ∑ j ∈ S, a j * φ_fn j s) := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          have hz := Lp.coeFn_zero ℝ 2 μ
          filter_upwards [hz] with s hs
          rw [Finset.sum_empty, Finset.sum_empty]
          exact hs
        | @insert j S hj ih =>
          rw [Finset.sum_insert hj]
          filter_upwards [Lp.coeFn_add (a j • φH j) (∑ k ∈ S, a k • φH k),
            Lp.coeFn_smul (a j) (φH j), hφ_ae j, ih] with s h1 h2 h3 h4
          rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Finset.sum_insert hj]
      exact hgen Finset.univ
    rw [hv_eq]
    filter_upwards [Lp.coeFn_smul M⁻¹ (FH + ∑ j : Fin n, a j • φH j),
      Lp.coeFn_add FH (∑ j : Fin n, a j • φH j), hF_ae, hsum_ae] with s h1 h2 h3 h4
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, h3, h4]
  let w : ℝ → ℝ := W vstar
  have hw_eq_int : ∀ ξ ∈ Set.Icc 0 L, w ξ = ∫ s in (0 : ℝ)..ξ, u_rhs s := by
    intro ξ hξ
    dsimp [w, W]
    rw [intervalIntegral.integral_of_le hξ.1, intervalIntegral.integral_of_le hξ.1]
    exact MeasureTheory.integral_congr_ae
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right hξ.2) hvstar_ae)
  have hw_deriv_Ioo : ∀ s ∈ Set.Ioo 0 L, HasDerivAt w (u_rhs s) s := by
    intro s hs
    let u_ext : ℝ → ℝ := fun t => u_rhs (max 0 (min L t))
    have hu_ext_cont : Continuous u_ext :=
      hu_rhs_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        (fun t => ⟨le_max_left _ _, max_le (le_of_lt hL_pos) (min_le_left _ _)⟩)
    have hu_ext_eq : ∀ t ∈ Set.Icc 0 L, u_ext t = u_rhs t := fun t ht => by
      dsimp [u_ext]; rw [min_eq_right ht.2, max_eq_right ht.1]
    have hprim := intervalIntegral.integral_hasDerivAt_right (hu_ext_cont.intervalIntegrable 0 s)
      hu_ext_cont.stronglyMeasurable.stronglyMeasurableAtFilter hu_ext_cont.continuousAt
    rw [hu_ext_eq s ⟨le_of_lt hs.1, le_of_lt hs.2⟩] at hprim
    refine hprim.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    rw [hw_eq_int u ⟨le_of_lt hu.1, le_of_lt hu.2⟩]
    exact intervalIntegral.integral_congr fun ξ hξ => by
      rw [Set.uIcc_of_le (le_of_lt hu.1)] at hξ
      exact (hu_ext_eq ξ ⟨hξ.1, le_trans hξ.2 (le_of_lt hu.2)⟩).symm
  have hw_zero : w 0 = 0 := by dsimp [w, W]; simp
  have hu_rhs_L : u_rhs L = 0 := by
    dsimp [u_rhs, F_fn]
    rw [intervalIntegral.integral_same, zero_add]
    have hsum0 : ∑ j : Fin n, a j * φ_fn j L = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      dsimp [φ_fn]
      have hxj : x j ≤ L := hx_le_L j
      have hprev_lt : prevNode x j < x j := by
        unfold prevNode; split_ifs with h0
        · exact hmono (show (⟨j.val - 1, _⟩ : Fin n) < j by show j.val - 1 < j.val; omega)
        · exact hx_pos j
      have hnot1 : ¬(L ≤ prevNode x j) := by linarith
      simp only [hnot1, ↓reduceIte]
      split_ifs with h2
      · have : x j = L := le_antisymm hxj h2
        rw [this, sub_self, mul_zero]
      · rw [mul_zero]
    rw [hsum0, mul_zero]
  have hu_rhs_deriv : ∀ (k : Fin n) (s : ℝ), s ∈ Set.Ioo (prevNode x k) (x k) →
      HasDerivAt u_rhs (M⁻¹ * (-w s - a k)) s := by
    intro k s hs
    have hprev_nn : 0 ≤ prevNode x k := by
      unfold prevNode; split_ifs with h0
      · exact le_of_lt (hx_pos _)
      · exact le_rfl
    have hs_Ioo : s ∈ Set.Ioo 0 L := ⟨lt_of_le_of_lt hprev_nn hs.1, lt_of_lt_of_le hs.2 (hx_le_L k)⟩
    have hF_s : HasDerivAt F_fn (-w s) s := hF_deriv_Ioo s hs_Ioo
    have hφ_s : ∀ j : Fin n, HasDerivAt (fun u => a j * φ_fn j u) (if j = k then -a k else 0) s := by
      intro j
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · have hjle : x j ≤ prevNode x k := by
          unfold prevNode
          have hkp : 0 < k.val := by have : j.val < k.val := hlt; omega
          simp only [hkp, ↓reduceDIte]
          exact hmono.monotone (show j ≤ ⟨k.val - 1, _⟩ by show j.val ≤ k.val - 1; have : j.val < k.val := hlt; omega)
        have hgt_j : x j < s := lt_of_le_of_lt hjle hs.1
        have hprev_lt : prevNode x j < x j := by
          unfold prevNode; split_ifs with h0
          · exact hmono (show (⟨j.val - 1, _⟩ : Fin n) < j by show j.val - 1 < j.val; omega)
          · exact hx_pos j
        simp only [ne_of_lt hlt, ↓reduceIte]
        refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hgt_j] with u hu
        have hu' : x j < u := hu
        dsimp [φ_fn]
        have h1 : ¬(u ≤ prevNode x j) := by linarith
        have h2 : ¬(u ≤ x j) := by linarith
        simp [h1, h2]
      · simp only [↓reduceIte]
        have hd : HasDerivAt (fun u => a j * (x j - u)) (-a j) s := by
          have h1 : HasDerivAt (fun u : ℝ => a j * (x j - u)) (a j * (0 - 1)) s :=
            ((hasDerivAt_const s (x j)).fun_sub (hasDerivAt_id s)).const_mul (a j)
          convert h1 using 1; ring
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
        dsimp [φ_fn]
        have h1 : ¬(u ≤ prevNode x j) := by linarith [hu.1]
        have h2 : u ≤ x j := le_of_lt hu.2
        simp [h1, h2]
      · have hle_prev : x k ≤ prevNode x j := by
          unfold prevNode
          have hjp : 0 < j.val := by have : k.val < j.val := hgt; omega
          simp only [hjp, ↓reduceDIte]
          exact hmono.monotone (show k ≤ ⟨j.val - 1, _⟩ by show k.val ≤ j.val - 1; have : k.val < j.val := hgt; omega)
        have hlt_prev : s < prevNode x j := lt_of_lt_of_le hs.2 hle_prev
        simp only [ne_of_gt hgt, ↓reduceIte]
        refine (hasDerivAt_const s (a j * (x j - prevNode x j))).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hlt_prev] with u hu
        have hu' : u < prevNode x j := hu
        dsimp [φ_fn]; simp [le_of_lt hu']
    have hsum_d := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) (fun j _ => hφ_s j)
    have hsum_val : (∑ j : Fin n, if j = k then -a k else 0) = -a k := by simp
    rw [hsum_val] at hsum_d
    have hd := (hF_s.fun_add hsum_d).const_mul M⁻¹
    convert hd using 1
  exact ⟨M, w, u_rhs, a, hM_ge1, hW_cont vstar, hu_rhs_cont, hw_zero, hu_rhs_L,
    by rw [show (∫ ξ in (0 : ℝ)..L, w ξ ^ 2) = J vstar from rfl, hJ_vstar]; exact hM_pos,
    (hmemK_iff vstar).mp hvstar_K, hw_deriv_Ioo, hu_rhs_deriv⟩

/-- Second half of `(→)`: rescaling the `C¹` variational eigenmode by `t = M^(-1/2) ∈ (0, 1]`
and applying energy conservation `(r'')² + (r''')² = const` gives `det Δ(t x) = 0`. -/
private lemma exists_det_eq_zero_of_eigenmode {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hpos : 0 < x ⟨0, hn⟩) (hmono : StrictMono x)
    {M : ℝ} {w u_rhs : ℝ → ℝ} {a : Fin n → ℝ}
    (hM_ge1 : 1 ≤ M)
    (hw_cont : ContinuousOn w (Set.Icc 0 (lastNode x)))
    (hu_rhs_cont : ContinuousOn u_rhs (Set.Icc 0 (lastNode x)))
    (hw_zero : w 0 = 0) (hu_rhs_L : u_rhs (lastNode x) = 0)
    (hw_sq_pos : 0 < ∫ ξ in (0 : ℝ)..lastNode x, w ξ ^ 2)
    (hw_means : ∀ j : Fin n, ∫ ξ in prevNode x j..x j, w ξ = 0)
    (hw_deriv_Ioo : ∀ s ∈ Set.Ioo 0 (lastNode x), HasDerivAt w (u_rhs s) s)
    (hu_rhs_deriv : ∀ (k : Fin n) (s : ℝ), s ∈ Set.Ioo (prevNode x k) (x k) →
      HasDerivAt u_rhs (M⁻¹ * (-w s - a k)) s) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (deltaMat (fun i => t * x i)).det = 0 := by
  set L : ℝ := lastNode x
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hx_pos : ∀ i : Fin n, 0 < x i := fun i =>
    lt_of_lt_of_le hpos (hmono.monotone (show (⟨0, hn⟩ : Fin n) ≤ i from Nat.zero_le i.val))
  have hx_le_L : ∀ i : Fin n, x i ≤ L := fun i => by
    dsimp [L]; unfold lastNode; simp only [show 0 < n by omega, ↓reduceDIte]
    exact hmono.monotone (show i ≤ ⟨n - 1, by omega⟩ by show i.val ≤ n - 1; omega)
  have hL_pos : 0 < L := lt_of_lt_of_le (hx_pos ⟨0, hn⟩) (hx_le_L ⟨0, hn⟩)
  set t : ℝ := (Real.sqrt M)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr hM_pos)
  have ht_le1 : t ≤ 1 := by
    dsimp [t]; rw [inv_le_one₀ (Real.sqrt_pos.mpr hM_pos)]
    exact Real.one_le_sqrt.mpr hM_ge1
  have ht_sq : t ^ 2 = M⁻¹ := by
    dsimp [t]; rw [inv_pow, Real.sq_sqrt (le_of_lt hM_pos)]
  let y : Fin n → ℝ := fun i => t * x i
  have hy_mono : StrictMono y := fun i j hij => mul_lt_mul_of_pos_left (hmono hij) ht_pos
  have hy_pos : ∀ i : Fin n, 0 < y i := fun i => mul_pos ht_pos (hx_pos i)
  set Ly : ℝ := lastNode y
  have hLy_eq : Ly = t * L := by
    dsimp [Ly, L]; unfold lastNode; simp [show 0 < n by omega, y]
  have hLy_pos : 0 < Ly := by rw [hLy_eq]; exact mul_pos ht_pos hL_pos
  let Wres : ℝ → ℝ := fun ξ => w (ξ / t)
  let Wres' : ℝ → ℝ := fun ξ => t⁻¹ * u_rhs (ξ / t)
  have hWres_cont : ContinuousOn Wres (Set.Icc 0 Ly) := by
    have hmaps : Set.MapsTo (fun ξ => ξ / t) (Set.Icc 0 Ly) (Set.Icc 0 L) := fun ξ hξ =>
      ⟨div_nonneg hξ.1 (le_of_lt ht_pos), (div_le_iff₀ ht_pos).mpr (by linarith [hξ.2, hLy_eq])⟩
    exact hw_cont.comp (continuousOn_id.div_const t) hmaps
  have hWres'_cont : ContinuousOn Wres' (Set.Icc 0 Ly) := by
    have hmaps : Set.MapsTo (fun ξ => ξ / t) (Set.Icc 0 Ly) (Set.Icc 0 L) := fun ξ hξ =>
      ⟨div_nonneg hξ.1 (le_of_lt ht_pos), (div_le_iff₀ ht_pos).mpr (by linarith [hξ.2, hLy_eq])⟩
    exact continuousOn_const.mul (hu_rhs_cont.comp (continuousOn_id.div_const t) hmaps)
  have hWres_deriv_Ioo : ∀ ξ ∈ Set.Ioo 0 Ly, HasDerivAt Wres (Wres' ξ) ξ := by
    intro ξ hξ
    have hdiv_mem : ξ / t ∈ Set.Ioo 0 L :=
      ⟨div_pos hξ.1 ht_pos, (div_lt_iff₀ ht_pos).mpr (by linarith [hξ.2, hLy_eq])⟩
    have hd : HasDerivAt Wres (u_rhs (ξ / t) * (1 / t)) ξ :=
      (hw_deriv_Ioo (ξ / t) hdiv_mem).comp ξ ((hasDerivAt_id' ξ).div_const t)
    exact hd.congr_deriv (by dsimp [Wres']; ring)
  have hWres'_deriv : ∀ (k : Fin n) (ξ : ℝ), ξ ∈ Set.Ioo (prevNode y k) (y k) →
      HasDerivAt Wres' (-Wres ξ - a k) ξ := by
    intro k ξ hξ
    have hprev_y : prevNode y k = t * prevNode x k := by
      unfold prevNode; split_ifs with h0 <;> simp [y]
    have hdiv_mem : ξ / t ∈ Set.Ioo (prevNode x k) (x k) := by
      constructor
      · rw [lt_div_iff₀ ht_pos]; linarith [hξ.1, hprev_y]
      · rw [div_lt_iff₀ ht_pos]; linarith [hξ.2]
    have hd_u : HasDerivAt (fun u => u_rhs (u / t)) (M⁻¹ * (-w (ξ / t) - a k) * (1 / t)) ξ :=
      (hu_rhs_deriv k (ξ / t) hdiv_mem).comp ξ ((hasDerivAt_id' ξ).div_const t)
    have hd : HasDerivAt Wres' (t⁻¹ * (M⁻¹ * (-w (ξ / t) - a k) * (1 / t))) ξ := hd_u.const_mul t⁻¹
    refine hd.congr_deriv ?_
    dsimp [Wres]
    have htinv_sq : t⁻¹ * (M⁻¹ * (-w (ξ / t) - a k) * (1 / t)) = (t ^ 2)⁻¹ * M⁻¹ * (-w (ξ / t) - a k) := by
      field_simp [ne_of_gt ht_pos]
    rw [htinv_sq, ht_sq, inv_inv, mul_inv_cancel₀ (ne_of_gt hM_pos), one_mul]
  let f : ℝ → ℝ := fun ξ => ∫ s in (0 : ℝ)..ξ, Wres s
  have hf_nodes : ∀ j : Fin n, f (y j) = 0 := by
    have hsub0 : ∀ k : Fin n, ∫ s in prevNode y k..y k, Wres s = 0 := by
      intro k
      have hprev_y : prevNode y k = t * prevNode x k := by
        unfold prevNode; split_ifs with h0 <;> simp [y]
      have hscale := intervalIntegral.integral_comp_div (f := w) (a := prevNode y k) (b := y k) (ne_of_gt ht_pos)
      rw [hprev_y, show y k = t * x k from rfl, mul_div_cancel_left₀ _ (ne_of_gt ht_pos),
        mul_div_cancel_left₀ _ (ne_of_gt ht_pos), smul_eq_mul] at hscale
      rw [hprev_y, show y k = t * x k from rfl]
      change ∫ s in t * prevNode x k..t * x k, w (s / t) = 0
      rw [hscale, hw_means k, mul_zero]
    intro j
    rcases j with ⟨jv, hjv⟩
    induction jv with
    | zero =>
      have hprev0 : prevNode y ⟨0, hjv⟩ = 0 := by unfold prevNode; simp
      dsimp [f]; rw [← hprev0]; exact hsub0 ⟨0, hjv⟩
    | succ k ih =>
      have hprev : prevNode y ⟨k + 1, hjv⟩ = y ⟨k, by omega⟩ := by unfold prevNode; simp
      have h1 : IntervalIntegrable Wres volume 0 (y ⟨k, by omega⟩) :=
        (hWres_cont.mono (Set.Icc_subset_Icc_right (by
          rw [hLy_eq]; exact mul_le_mul_of_nonneg_left (hx_le_L _) (le_of_lt ht_pos)))).intervalIntegrable_of_Icc
          (le_of_lt (hy_pos _))
      have h2 : IntervalIntegrable Wres volume (y ⟨k, by omega⟩) (y ⟨k + 1, hjv⟩) :=
        (hWres_cont.mono (Set.Icc_subset_Icc (le_of_lt (hy_pos _)) (by
          rw [hLy_eq]; exact mul_le_mul_of_nonneg_left (hx_le_L _) (le_of_lt ht_pos)))).intervalIntegrable_of_Icc
          (le_of_lt (hy_mono (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hjv⟩ by show k < k + 1; omega)))
      dsimp [f]
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      change f (y ⟨k, by omega⟩) + ∫ s in y ⟨k, by omega⟩..y ⟨k + 1, hjv⟩, Wres s = 0
      rw [ih (by omega), zero_add, ← hprev]
      exact hsub0 ⟨k + 1, hjv⟩
  let c : Fin n → ℝ := fun j =>
    if hj : j.val + 1 < n then a j - a ⟨j.val + 1, hj⟩ else a j + Wres Ly
  let ftilde : ℝ → ℝ := fun ξ => ∑ j : Fin n, c j * kernelG ξ (y j)
  let Wtilde : ℝ → ℝ := fun ξ => ∑ j : Fin n, c j * kernelG1 ξ (y j)
  let Wtilde' : ℝ → ℝ := fun ξ => ∑ j : Fin n, c j * kernelG2 ξ (y j)
  have hsum_c_tail : ∀ k : Fin n, (∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j), c j) =
      a k + Wres Ly := by
    have hdown : ∀ d : ℕ, (hd : d < n) →
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => (⟨n - 1 - d, by omega⟩ : Fin n) ≤ j), c j) =
          a ⟨n - 1 - d, by omega⟩ + Wres Ly := by
      intro d
      induction d with
      | zero =>
        intro hd
        have hset : Finset.univ.filter (fun j : Fin n => (⟨n - 1 - 0, by omega⟩ : Fin n) ≤ j) =
            {⟨n - 1, by omega⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => Fin.ext (by
              have h' : n - 1 - 0 ≤ j.val := h
              have hj : j.val < n := j.isLt
              change j.val = n - 1
              omega),
            fun h => h ▸ le_rfl⟩
        rw [hset, Finset.sum_singleton]
        dsimp [c]
        have hnot : ¬((n - 1) + 1 < n) := by omega
        simp only [hnot, ↓reduceDIte]
      | succ d ih =>
        intro hd
        let k0 : Fin n := ⟨n - 1 - (d + 1), by omega⟩
        let k1 : Fin n := ⟨n - 1 - d, by omega⟩
        have hset : Finset.univ.filter (fun j : Fin n => k0 ≤ j) =
            insert k0 (Finset.univ.filter (fun j : Fin n => k1 ≤ j)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          change k0.val ≤ j.val ↔ j = k0 ∨ k1.val ≤ j.val
          dsimp [k0, k1]
          constructor
          · intro h
            by_cases he : j.val = n - 1 - (d + 1)
            · left; exact Fin.ext he
            · right; omega
          · rintro (rfl | h)
            · exact le_rfl
            · have : n - 1 - d ≤ j.val := h; omega
        have hnm : k0 ∉ Finset.univ.filter (fun j : Fin n => k1 ≤ j) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro h; have : k1.val ≤ k0.val := h; dsimp [k0, k1] at this; omega
        rw [hset, Finset.sum_insert hnm, ih (by omega)]
        dsimp [c]
        have hlt : k0.val + 1 < n := by dsimp [k0]; omega
        simp only [hlt, ↓reduceDIte]
        have hnext : (⟨k0.val + 1, hlt⟩ : Fin n) = k1 := Fin.ext (by dsimp [k0, k1]; omega)
        rw [hnext]; ring
    intro k
    have hk : k = ⟨n - 1 - (n - 1 - k.val), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hk]
    exact hdown (n - 1 - k.val) (by omega)
  set Cdiff : ℝ := (∑ j : Fin n, c j) - Wres Ly - ∑ j : Fin n, c j * Real.cos (y j)
  let d : ℝ → ℝ := fun ξ => (Wres ξ - Wtilde ξ) + Cdiff
  let h : ℝ → ℝ := fun ξ => Wres' ξ - Wtilde' ξ
  have hWtilde_deriv : ∀ ξ : ℝ, HasDerivAt Wtilde (Wtilde' ξ) ξ := fun ξ => by
    have := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n)))
      (fun j _ => (hasDerivAt_kernelG1 (y j) ξ).const_mul (c j))
    simpa [Wtilde, Wtilde'] using this
  have hWtilde'_cont : Continuous Wtilde' :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_kernelG2 (y j))
  have hWtilde_cont : Continuous Wtilde := continuous_iff_continuousAt.mpr fun ξ => (hWtilde_deriv ξ).continuousAt
  have hd_cont : ContinuousOn d (Set.Icc 0 Ly) :=
    (hWres_cont.sub hWtilde_cont.continuousOn).add continuousOn_const
  have hh_cont : ContinuousOn h (Set.Icc 0 Ly) :=
    hWres'_cont.sub hWtilde'_cont.continuousOn
  let Energy : ℝ → ℝ := fun ξ => d ξ ^ 2 + h ξ ^ 2
  have hEnergy_cont : ContinuousOn Energy (Set.Icc 0 Ly) := (hd_cont.pow 2).add (hh_cont.pow 2)
  have hEnergy_const_sub : ∀ k : Fin n, ∀ ξ ∈ Set.Icc (prevNode y k) (y k), Energy ξ = Energy (y k) := by
    intro k ξ hξ
    have hprev_nn : 0 ≤ prevNode y k := by
      unfold prevNode; split_ifs with h0
      · exact le_of_lt (hy_pos _)
      · exact le_rfl
    have hyk_le : y k ≤ Ly := by
      dsimp [Ly]; unfold lastNode; simp only [show 0 < n by omega, ↓reduceDIte]
      exact hy_mono.monotone (show k ≤ ⟨n - 1, by omega⟩ by show k.val ≤ n - 1; omega)
    have hE_deriv : ∀ s ∈ Set.Ioo (prevNode y k) (y k), HasDerivAt Energy 0 s := by
      intro s hs
      have hs_Ioo : s ∈ Set.Ioo 0 Ly := ⟨lt_of_le_of_lt hprev_nn hs.1, lt_of_lt_of_le hs.2 hyk_le⟩
      have hd_s : HasDerivAt d (h s) s := by
        have h1 : HasDerivAt Wres (Wres' s) s := hWres_deriv_Ioo s hs_Ioo
        have h2 := (h1.fun_sub (hWtilde_deriv s)).fun_add (hasDerivAt_const s Cdiff)
        simpa [d, h] using h2
      have hh_s : HasDerivAt h (-d s) s := by
        have hWtilde'' : HasDerivAt Wtilde'
            ((∑ j : Fin n, c j * (if k ≤ j then -Real.cos (y j) else 1 - Real.cos (y j))) - Wtilde s) s := by
          have hterm : ∀ j : Fin n, HasDerivAt (fun u => c j * kernelG2 u (y j))
              (c j * (if k ≤ j then -Real.cos (y j) else 1 - Real.cos (y j)) -
                c j * kernelG1 s (y j)) s := by
            intro j
            by_cases hkj : k ≤ j
            · have hlt : s < y j := lt_of_lt_of_le hs.2 (hy_mono.monotone hkj)
              have hd := (hasDerivAt_kernelG2_of_lt hlt).const_mul (c j)
              convert hd using 1
              simp only [hkj, ↓reduceIte, kernelG1, le_of_lt hlt]
              rw [show y j - s = -(s - y j) by ring, Real.cos_neg]; ring
            · have hjk : j < k := lt_of_not_ge hkj
              have hle : y j ≤ prevNode y k := by
                unfold prevNode
                have hkp : 0 < k.val := by have : j.val < k.val := hjk; omega
                simp only [hkp, ↓reduceDIte]
                exact hy_mono.monotone (show j ≤ ⟨k.val - 1, _⟩ by show j.val ≤ k.val - 1; have : j.val < k.val := hjk; omega)
              have hgt : y j < s := lt_of_le_of_lt hle hs.1
              have hd := (hasDerivAt_kernelG2_of_gt hgt).const_mul (c j)
              convert hd using 1
              simp only [hkj, ↓reduceIte, kernelG1, not_le_of_gt hgt]; ring
          have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) (fun j _ => hterm j)
          convert hsum using 1
          dsimp [Wtilde]; rw [Finset.sum_sub_distrib]
        have hconst_id : a k + (∑ j : Fin n, c j * (if k ≤ j then -Real.cos (y j) else 1 - Real.cos (y j))) = Cdiff := by
          have hsplit : (∑ j : Fin n, c j * (if k ≤ j then -Real.cos (y j) else 1 - Real.cos (y j))) =
              (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬(k ≤ j)), c j) -
                ∑ j : Fin n, c j * Real.cos (y j) := by
            have h1 : ∀ j : Fin n, c j * (if k ≤ j then -Real.cos (y j) else 1 - Real.cos (y j)) =
                (if ¬(k ≤ j) then c j else 0) - c j * Real.cos (y j) := by
              intro j; split_ifs <;> ring
            simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_filter]
          have hcomp : (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬(k ≤ j)), c j) +
              (∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j), c j) = ∑ j : Fin n, c j := by
            rw [add_comm]; exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => k ≤ j) c
          rw [hsplit, hsum_c_tail k] at *
          dsimp [Cdiff]; linarith
        have hd_h := (hWres'_deriv k s hs).fun_sub hWtilde''
        convert hd_h using 1
        dsimp [d]; linarith
      have hdE_sq : HasDerivAt (fun u => d u * d u + h u * h u)
          ((h s * d s + d s * h s) + ((-d s) * h s + h s * (-d s))) s :=
        (hd_s.fun_mul hd_s).fun_add (hh_s.fun_mul hh_s)
      have hE_eq : (fun u => d u * d u + h u * h u) = Energy := by ext u; dsimp [Energy]; ring
      rw [hE_eq] at hdE_sq
      convert hdE_sq using 1; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ.2
      (hEnergy_cont.mono (Set.Icc_subset_Icc (le_trans hprev_nn hξ.1) hyk_le))
      (fun s hs => hE_deriv s ⟨lt_of_le_of_lt hξ.1 hs.1, hs.2⟩)
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    linarith
  have hEnergy_Ly : Energy Ly = 0 := by
    have hh_Ly : h Ly = 0 := by
      have hWres'_Ly : Wres' Ly = 0 := by
        dsimp [Wres']; rw [hLy_eq, mul_div_cancel_left₀ _ (ne_of_gt ht_pos), hu_rhs_L, mul_zero]
      have hWtilde'_Ly : Wtilde' Ly = 0 := by
        dsimp [Wtilde']
        refine Finset.sum_eq_zero fun j _ => ?_
        have hjle : y j ≤ Ly := by
          dsimp [Ly]; unfold lastNode; simp only [show 0 < n by omega, ↓reduceDIte]
          exact hy_mono.monotone (show j ≤ ⟨n - 1, by omega⟩ by show j.val ≤ n - 1; omega)
        rw [kernelG2_of_ge hjle, mul_zero]
      dsimp [h]; rw [hWres'_Ly, hWtilde'_Ly, sub_zero]
    have hd_Ly : d Ly = 0 := by
      dsimp [d, Wtilde, Cdiff]
      have hWt : ∑ j : Fin n, c j * kernelG1 Ly (y j) =
          (∑ j : Fin n, c j) - ∑ j : Fin n, c j * Real.cos (y j) := by
        have hterm : ∀ j : Fin n, c j * kernelG1 Ly (y j) = c j - c j * Real.cos (y j) := by
          intro j
          have hjle : y j ≤ Ly := by
            dsimp [Ly]; unfold lastNode; simp only [show 0 < n by omega, ↓reduceDIte]
            exact hy_mono.monotone (show j ≤ ⟨n - 1, by omega⟩ by show j.val ≤ n - 1; omega)
          unfold kernelG1
          split_ifs with hle
          · have : Ly = y j := le_antisymm hle hjle
            rw [this, sub_self, Real.cos_zero]; ring
          · ring
        simp_rw [hterm, Finset.sum_sub_distrib]
      rw [hWt]; ring
    dsimp [Energy]; rw [hd_Ly, hh_Ly]; ring
  have hEnergy_node : ∀ k : Fin n, Energy (y k) = 0 := by
    have hdown : ∀ d : ℕ, (hd : d < n) → Energy (y ⟨n - 1 - d, by omega⟩) = 0 := by
      intro d
      induction d with
      | zero =>
        intro _
        have hlast : y ⟨n - 1 - 0, by omega⟩ = Ly := by
          dsimp [Ly]; unfold lastNode; simp [show 0 < n by omega]
        rw [hlast]; exact hEnergy_Ly
      | succ d ih =>
        intro hd
        let k1 : Fin n := ⟨n - 1 - d, by omega⟩
        have hprev : prevNode y k1 = y ⟨n - 1 - (d + 1), by omega⟩ := by
          unfold prevNode
          have hpos1 : 0 < k1.val := by dsimp [k1]; omega
          simp only [hpos1, ↓reduceDIte]
          congr 1
        have hprev_le : prevNode y k1 ≤ y k1 := by
          rw [hprev]; exact le_of_lt (hy_mono (show (⟨n - 1 - (d + 1), by omega⟩ : Fin n) < k1 by
            show n - 1 - (d + 1) < k1.val; dsimp [k1]; omega))
        rw [← hprev, hEnergy_const_sub k1 (prevNode y k1) ⟨le_rfl, hprev_le⟩]
        exact ih (by omega)
    intro k
    have hk : k = ⟨n - 1 - (n - 1 - k.val), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hk]
    exact hdown (n - 1 - k.val) (by omega)
  have hEnergy_zero_all : ∀ ξ ∈ Set.Icc 0 Ly, Energy ξ = 0 := by
    intro ξ hξ
    have hne : (Finset.univ.filter fun k : Fin n => ξ ≤ y k).Nonempty := by
      refine ⟨⟨n - 1, by omega⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlast : y ⟨n - 1, by omega⟩ = Ly := by dsimp [Ly]; unfold lastNode; simp [show 0 < n by omega]
      rw [hlast]; exact hξ.2
    set k : Fin n := (Finset.univ.filter fun k : Fin n => ξ ≤ y k).min' hne
    have hξ_le : ξ ≤ y k := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hprev_le : prevNode y k ≤ ξ := by
      unfold prevNode; split_ifs with h0
      · by_contra hgt
        push Not at hgt
        have hmem : (⟨k.val - 1, Nat.lt_trans (Nat.sub_lt h0 Nat.one_pos) k.isLt⟩ : Fin n) ∈
            Finset.univ.filter (fun k : Fin n => ξ ≤ y k) := by simp [le_of_lt hgt]
        have hle := Finset.min'_le _ _ hmem
        have : k.val ≤ k.val - 1 := hle
        omega
      · exact hξ.1
    rw [hEnergy_const_sub k ξ ⟨hprev_le, hξ_le⟩, hEnergy_node k]
  have hd_zero_all : ∀ ξ ∈ Set.Icc 0 Ly, d ξ = 0 := fun ξ hξ => by
    have hE := hEnergy_zero_all ξ hξ
    dsimp [Energy] at hE
    nlinarith [sq_nonneg (d ξ), sq_nonneg (h ξ)]
  have hCdiff_zero : Cdiff = 0 := by
    have h0 := hd_zero_all 0 ⟨le_rfl, le_of_lt hLy_pos⟩
    dsimp [d, Wres, Wtilde] at h0
    rw [zero_div, hw_zero] at h0
    have hWt0 : ∑ j : Fin n, c j * kernelG1 0 (y j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [kernelG1_zero_of_nonneg (le_of_lt (hy_pos j)), mul_zero]
    rw [hWt0] at h0; linarith
  have hWres_eq_Wtilde : ∀ ξ ∈ Set.Icc 0 Ly, Wres ξ = Wtilde ξ := fun ξ hξ => by
    have h0 := hd_zero_all ξ hξ
    dsimp [d] at h0; linarith
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hWt_zero : ∀ ξ : ℝ, Wtilde ξ = 0 := fun ξ => by
      dsimp [Wtilde]; exact Finset.sum_eq_zero fun j _ => by rw [congrFun hc0 j, Pi.zero_apply, zero_mul]
    have hw_zero_all : ∀ u ∈ Set.Icc 0 L, w u = 0 := fun u hu => by
      have htu : t * u ∈ Set.Icc 0 Ly := ⟨mul_nonneg (le_of_lt ht_pos) hu.1,
        by rw [hLy_eq]; exact mul_le_mul_of_nonneg_left hu.2 (le_of_lt ht_pos)⟩
      have hEq := hWres_eq_Wtilde (t * u) htu
      dsimp [Wres] at hEq
      rw [mul_div_cancel_left₀ _ (ne_of_gt ht_pos), hWt_zero] at hEq
      exact hEq
    have hzero : (∫ u in (0 : ℝ)..L, w u ^ 2) = 0 := by
      have hcongr : (∫ u in (0 : ℝ)..L, w u ^ 2) = ∫ _u in (0 : ℝ)..L, (0 : ℝ) :=
        intervalIntegral.integral_congr fun u hu => by
          rw [Set.uIcc_of_le (le_of_lt hL_pos)] at hu
          rw [hw_zero_all u hu, zero_pow two_ne_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    linarith [hw_sq_pos]
  have hΔc : (deltaMat y).mulVec c = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hft : ftilde (y i) = f (y i) := by
      have hft_deriv : ∀ s : ℝ, HasDerivAt ftilde (Wtilde s) s := fun s => by
        have := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n)))
          (fun j _ => (hasDerivAt_kernelG (y j) s).const_mul (c j))
        simpa [ftilde, Wtilde] using this
      have hft0 : ftilde 0 = 0 := by
        dsimp [ftilde]; exact Finset.sum_eq_zero fun j _ => by
          rw [kernelG_zero_of_nonneg (le_of_lt (hy_pos j)), mul_zero]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hft_deriv s) (hWtilde_cont.intervalIntegrable 0 (y i))
      rw [hft0, sub_zero] at hftc
      rw [← hftc]
      dsimp [f]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (le_of_lt (hy_pos i))] at hs
      have hyi_le : y i ≤ Ly := by
        dsimp [Ly]; unfold lastNode; simp only [show 0 < n by omega, ↓reduceDIte]
        exact hy_mono.monotone (show i ≤ ⟨n - 1, by omega⟩ by show i.val ≤ n - 1; omega)
      exact (hWres_eq_Wtilde s ⟨hs.1, le_trans hs.2 hyi_le⟩).symm
    rw [hf_nodes i] at hft
    rw [← hft]
    dsimp [ftilde]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [kernelG_eq_deltaMat hy_mono i j, mul_comm]
  exact ⟨t, ht_pos, ht_le1, Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc_ne, hΔc⟩⟩

private lemma quadForm_pos_of_det_pos {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hpos : 0 < x ⟨0, hn⟩) (hmono : StrictMono x)
    (hdet_pos : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < (deltaMat (fun i => t * x i)).det)
    {w₀ w₀' : ℝ → ℝ} (hV : InVariationalSpace x w₀ w₀')
    (hnz : ∃ ξ ∈ Set.Icc 0 (lastNode x), w₀ ξ ≠ 0) :
    0 < quadForm (lastNode x) w₀ w₀' := by
  by_contra hQ_le
  push Not at hQ_le
  obtain ⟨M, w, u_rhs, a, hM, hw_c, hu_c, hw0, huL, hsq, hmeans, hwd, hud⟩ :=
    exists_variational_eigenmode hn hpos hmono hV hnz hQ_le
  obtain ⟨t, ht0, ht1, hdet0⟩ :=
    exists_det_eq_zero_of_eigenmode hn hpos hmono hM hw_c hu_c hw0 huL hsq hmeans hwd hud
  linarith [hdet_pos t ht0 ht1]

/-! ### Main Theorem T1b -/

@[expose] public section

/-- **Theorem T1b (`part1_variational_equivalence`).** -/
theorem part1_variational_equivalence {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ)
    (hpos : 0 < x ⟨0, hn⟩) (hmono : StrictMono x) :
    (∀ t : ℝ, 0 < t → t ≤ 1 → 0 < (deltaMat (fun i => t * x i)).det) ↔
      (∀ w w' : ℝ → ℝ, InVariationalSpace x w w' →
        (∃ ξ ∈ Set.Icc 0 (lastNode x), w ξ ≠ 0) → 0 < quadForm (lastNode x) w w') := by
  constructor
  · intro hdet_pos w w' hV hnz
    exact quadForm_pos_of_det_pos hn hpos hmono hdet_pos hV hnz
  · intro hQ_pos t₁ ht₁0 ht₁1
    by_contra hle
    push Not at hle
    have hx_pos : ∀ i : Fin n, 0 < x i := fun i =>
      lt_of_lt_of_le hpos (hmono.monotone (show (⟨0, hn⟩ : Fin n) ≤ i from Nat.zero_le i.val))
    obtain ⟨t₀, ht₀0, _, ht₀_pos⟩ := exists_small_t_det_deltaMat_pos hx_pos hmono
    have ht₀_lt : t₀ < t₁ := by
      by_contra hge
      push Not at hge
      have := ht₀_pos t₁ ht₁0 hge
      linarith
    have hcont : Continuous (fun t : ℝ => (deltaMat (fun i => t * x i)).det) := by
      apply continuous_matrix_det.comp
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
    have hpos0 : 0 < (deltaMat (fun i => t₀ * x i)).det := ht₀_pos t₀ ht₀0 le_rfl
    obtain ⟨t, ht_mem, ht_zero⟩ :=
      intermediate_value_Icc' (le_of_lt ht₀_lt) hcont.continuousOn ⟨hle, le_of_lt hpos0⟩
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀0 ht_mem.1
    have ht_le1 : t ≤ 1 := le_trans ht_mem.2 ht₁1
    obtain ⟨w, w', hV, hnz, hQ_le⟩ :=
      exists_nonpos_quadForm_of_det_eq_zero hn hpos hmono ht_pos ht_le1 ht_zero
    linarith [hQ_pos w w' hV hnz]

end

end FollowerLoadColumn
