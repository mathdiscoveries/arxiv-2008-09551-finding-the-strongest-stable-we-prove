/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false

/-!
# Massless Column with Relocatable Masses under a Follower Load: Core Definitions

Exact definitions matching `Challenge.lean` and the Kirillov–Overton Section 2 physical
stability convention for `n` concentrated masses (`arXiv:2008.09551v2`).
-/

@[expose] public section

namespace FollowerLoadColumn

open MeasureTheory Classical

/-- Characteristic function `Δ₁(x) = sin x - x cos x`, whose positive roots are `0 < κ₀ < κ₁ < ⋯`. -/
noncomputable def Delta1 (x : ℝ) : ℝ :=
  Real.sin x - x * Real.cos x

/-- The `(m + 1)`-st positive root `κ_m ∈ ((m + 1)π, (m + 3/2)π)` of `Δ₁(x) = 0` (`tan x = x`). -/
noncomputable def kappaRoot (m : ℕ) : ℝ :=
  sInf {x : ℝ | (((m + 1 : ℕ) : ℝ) * Real.pi < x ∧ x < ((m : ℝ) + 3 / 2) * Real.pi) ∧ Delta1 x = 0}

/-- Smallest positive root `κ₀ ≈ 4.4934` of `tan x = x`. -/
noncomputable abbrev kappa0 : ℝ := kappaRoot 0

/-- Explicit lower-bound mass-position vector `α*_k = (κ₀ + (k - 1)π) / (κ₀ + (n - 1)π)`. -/
noncomputable def alphaStar (n : ℕ) (i : Fin n) : ℝ :=
  (kappa0 + (i.val : ℝ) * Real.pi) / (kappa0 + ((n : ℝ) - 1) * Real.pi)

/-- Full admissible parameter space `𝒫_n` with fixed tip mass `α_n = 1`, `μ_n = tan(π/4) = 1`. -/
def IsAdmissible {n : ℕ} (α β : Fin n → ℝ) : Prop :=
  Monotone α ∧ (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧
    (∀ i : Fin n, i.val + 1 = n → α i = 1 ∧ β i = Real.pi / 4) ∧
    ∀ i : Fin n, i.val + 1 < n → 0 ≤ β i ∧ β i < Real.pi / 2

/-- Interior parameter space `𝒫_n°` with distinct strictly positive positions and masses. -/
def IsInterior {n : ℕ} (α β : Fin n → ℝ) : Prop :=
  StrictMono α ∧ (∀ i, 0 < α i ∧ α i ≤ 1) ∧
    (∀ i : Fin n, i.val + 1 = n → α i = 1 ∧ β i = Real.pi / 4) ∧
    ∀ i : Fin n, i.val + 1 < n → 0 < β i ∧ β i < Real.pi / 2

/-- Scaled influence matrix `Δ(x)` (Kirillov–Overton eq. (2.11)). -/
noncomputable def deltaMat {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i ≤ j then Real.sin (x j) - x i * Real.cos (x j) + Real.sin (x i - x j)
    else Real.sin (x j) - x j + x i * (1 - Real.cos (x j))

/-- Weighted influence matrix `M(α, β, κ) = Δ(κ α) D_μ` with `μ_i = tan β_i`. -/
noncomputable def influenceMat {n : ℕ} (α β : Fin n → ℝ) (κ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  deltaMat (fun i => κ * α i) * Matrix.diagonal (fun i => Real.tan (β i))

/-- `k`-th elementary symmetric polynomial `e_k(M)` in the eigenvalues of `M`. -/
noncomputable def elemSymm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * M.charpoly.coeff (n - k)

/-- Section 2 physical stability of a matrix `M`: all complex eigenvalues are real,
strictly positive, and semisimple. -/
def IsStableMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → z.im = 0 ∧ 0 < z.re) ∧
    ∀ z : ℂ,
      LinearMap.ker (((M.map Complex.ofReal).toLin' - z • LinearMap.id) ^ 2) ≤
        LinearMap.ker ((M.map Complex.ofReal).toLin' - z • LinearMap.id)

/-- Grouped, normalized interior reduction `(αr, βr) ∈ 𝒫_m°` with merged tip-mass scale `s ≥ 1`. -/
def IsReducedConfig {n m : ℕ} (α β : Fin n → ℝ) (αr βr : Fin m → ℝ) (s : ℝ) : Prop :=
  IsInterior αr βr ∧ 1 ≤ s ∧
    Finset.image αr Finset.univ =
      (Finset.univ.filter fun i : Fin n => 0 < α i ∧ 0 < Real.tan (β i)).image α ∧
    ∀ r : Fin m, s * Real.tan (βr r) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => α i = αr r ∧ 0 < Real.tan (β i)),
        Real.tan (β i)

/-- Active-mode (reduced) boundary stability at load `κ`. -/
def IsActiveStable {n : ℕ} (α β : Fin n → ℝ) (κ : ℝ) : Prop :=
  ∃ (m : ℕ) (αr βr : Fin m → ℝ) (s : ℝ),
    IsReducedConfig α β αr βr s ∧ IsStableMatrix (influenceMat αr βr κ)

/-- Critical load `κ_crit^{strict}(α, β)` under the strict full-matrix Section 2 convention. -/
noncomputable def kappaCritStrict {n : ℕ} (α β : Fin n → ℝ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ ∀ κ : ℝ, 0 < κ → κ < t → IsStableMatrix (influenceMat α β κ)}

/-- Critical load `κ_crit^{active}(α, β)` under the active-mode Section 2 convention. -/
noncomputable def kappaCritActive {n : ℕ} (α β : Fin n → ℝ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ ∀ κ : ℝ, 0 < κ → κ < t → IsActiveStable α β κ}

/-- Supremal critical load over the interior space `𝒫_n°`. -/
noncomputable def kappaStarInterior (n : ℕ) : ℝ :=
  sSup {c : ℝ | ∃ α β : Fin n → ℝ, IsInterior α β ∧ c = kappaCritStrict α β}

/-- Supremal critical load over `𝒫_n` under the strict full-matrix convention. -/
noncomputable def kappaStarStrict (n : ℕ) : ℝ :=
  sSup {c : ℝ | ∃ α β : Fin n → ℝ, IsAdmissible α β ∧ c = kappaCritStrict α β}

/-- Supremal critical load over `𝒫_n` under the active-mode boundary convention. -/
noncomputable def kappaStarActive (n : ℕ) : ℝ :=
  sSup {c : ℝ | ∃ α β : Fin n → ℝ, IsAdmissible α β ∧ c = kappaCritActive α β}

/-- Diagonal tridiagonal-factor function `p(h) = 1/h - cot h`. -/
noncomputable def pFun (h : ℝ) : ℝ :=
  1 / h - Real.cos h / Real.sin h

/-- Off-diagonal tridiagonal-factor function `q(h) = csc h - 1/h`. -/
noncomputable def qFun (h : ℝ) : ℝ :=
  1 / Real.sin h - 1 / h

/-- Previous node `x_{i-1}` with `x₀ := 0`. -/
def prevNode {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if hi : 0 < i.val then x ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt hi Nat.one_pos) i.isLt⟩ else 0

/-- Terminal node `x_n` (or `0` when `n = 0`). -/
def lastNode {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if hn : 0 < n then x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ else 0

/-- Gap vector `h_i = x_i - x_{i-1}` (`x₀ = 0`). -/
def gapVec {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i - prevNode x i

/-- Cumulative prefix sums `x_i = h_1 + ⋯ + h_i`. -/
def prefixSum {n : ℕ} (h : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ i), h j

/-- Symmetric tridiagonal matrix `T_n(h)`. -/
noncomputable def tridiagT {n : ℕ} (h : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j then
      (if hi : 0 < i.val then
        pFun (h ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt hi Nat.one_pos) i.isLt⟩) + pFun (h i)
      else pFun (h i))
    else if i.val + 1 = j.val then qFun (h i)
    else if j.val + 1 = i.val then qFun (h j)
    else 0

/-- Lower-triangular banded difference matrix `L(h)`. -/
noncomputable def lowerBanded {n : ℕ} (h : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j then 1 / h i
    else if j.val + 1 = i.val then -(1 / h j + 1 / h i)
    else if hj : j.val + 2 = i.val then
      1 / h ⟨j.val + 1, Nat.lt_trans (Nat.lt_of_lt_of_eq (Nat.lt_succ_self (j.val + 1)) hj) i.isLt⟩
    else 0

/-- Upper-triangular banded trigonometric difference matrix `U(h)`. -/
noncomputable def upperBanded {n : ℕ} (h : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j then 1 / Real.sin (h i)
    else if i.val + 1 = j.val then
      -(Real.cos (h i) / Real.sin (h i) + Real.cos (h j) / Real.sin (h j))
    else if hi : i.val + 2 = j.val then
      1 / Real.sin (h ⟨i.val + 1, Nat.lt_trans (Nat.lt_of_lt_of_eq (Nat.lt_succ_self (i.val + 1)) hi) j.isLt⟩)
    else 0

/-- Variational Hilbert subspace `V(x) ⊆ H¹(0, x_n)` via the canonical 1D `AC`/`L²`
representation `w(ξ) = ∫_0^ξ w'(t) dt` with `w' ∈ L²(0, x_n)` and zero subinterval means. -/
def InVariationalSpace {n : ℕ} (x : Fin n → ℝ) (w w' : ℝ → ℝ) : Prop :=
  MemLp w' 2 (volume.restrict (Set.Ioc 0 (lastNode x))) ∧
    (∀ ξ ∈ Set.Icc 0 (lastNode x), w ξ = ∫ t in (0 : ℝ)..ξ, w' t) ∧
    ∀ j : Fin n, ∫ ξ in prevNode x j..x j, w ξ = 0

/-- Quadratic form `Q(w) = ∫_0^L (w'(ξ)² - w(ξ)²) dξ`. -/
noncomputable def quadForm (L : ℝ) (w w' : ℝ → ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..L, (w' ξ ^ 2 - w ξ ^ 2)

end FollowerLoadColumn
