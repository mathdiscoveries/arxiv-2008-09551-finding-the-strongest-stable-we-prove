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
@[expose] public section
namespace FollowerLoadColumn
open MeasureTheory Classical
noncomputable def Delta1 (x : ℝ) : ℝ := Real.sin x - x * Real.cos x
noncomputable def kappaRoot (m : ℕ) : ℝ := sInf {x : ℝ | (((m + 1 : ℕ) : ℝ) * Real.pi < x ∧ x < ((m : ℝ) + 3 / 2) * Real.pi) ∧ Delta1 x = 0}
noncomputable abbrev kappa0 : ℝ := kappaRoot 0
noncomputable def alphaStar (n : ℕ) (i : Fin n) : ℝ := (kappa0 + (i.val : ℝ) * Real.pi) / (kappa0 + ((n : ℝ) - 1) * Real.pi)
def IsAdmissible {n : ℕ} (α β : Fin n → ℝ) : Prop :=
  Monotone α ∧ (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧ (∀ i : Fin n, i.val + 1 = n → α i = 1 ∧ β i = Real.pi / 4) ∧ ∀ i : Fin n, i.val + 1 < n → 0 ≤ β i ∧ β i < Real.pi / 2
def IsInterior {n : ℕ} (α β : Fin n → ℝ) : Prop :=
  StrictMono α ∧ (∀ i, 0 < α i ∧ α i ≤ 1) ∧ (∀ i : Fin n, i.val + 1 = n → α i = 1 ∧ β i = Real.pi / 4) ∧ ∀ i : Fin n, i.val + 1 < n → 0 < β i ∧ β i < Real.pi / 2
noncomputable def deltaMat {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
  if i ≤ j then Real.sin (x j) - x i * Real.cos (x j) + Real.sin (x i - x j) else Real.sin (x j) - x j + x i * (1 - Real.cos (x j))
noncomputable def influenceMat {n : ℕ} (α β : Fin n → ℝ) (κ : ℝ) : Matrix (Fin n) (Fin n) ℝ := deltaMat (fun i => κ * α i) * Matrix.diagonal (fun i => Real.tan (β i))
noncomputable def elemSymm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ := (-1 : ℝ) ^ k * M.charpoly.coeff (n - k)
def IsStableMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → z.im = 0 ∧ 0 < z.re) ∧
    ∀ z : ℂ, LinearMap.ker (((M.map Complex.ofReal).toLin' - z • LinearMap.id) ^ 2) ≤ LinearMap.ker ((M.map Complex.ofReal).toLin' - z • LinearMap.id)
def IsReducedConfig {n m : ℕ} (α β : Fin n → ℝ) (αr βr : Fin m → ℝ) (s : ℝ) : Prop :=
  IsInterior αr βr ∧ 1 ≤ s ∧ Finset.image αr Finset.univ = (Finset.univ.filter fun i : Fin n => 0 < α i ∧ 0 < Real.tan (β i)).image α ∧
    ∀ r : Fin m, s * Real.tan (βr r) = ∑ i ∈ Finset.univ.filter (fun i : Fin n => α i = αr r ∧ 0 < Real.tan (β i)), Real.tan (β i)
def IsActiveStable {n : ℕ} (α β : Fin n → ℝ) (κ : ℝ) : Prop := ∃ (m : ℕ) (αr βr : Fin m → ℝ) (s : ℝ), IsReducedConfig α β αr βr s ∧ IsStableMatrix (influenceMat αr βr κ)
noncomputable def kappaCritStrict {n : ℕ} (α β : Fin n → ℝ) : ℝ := sSup {t : ℝ | 0 ≤ t ∧ ∀ κ : ℝ, 0 < κ → κ < t → IsStableMatrix (influenceMat α β κ)}
noncomputable def kappaCritActive {n : ℕ} (α β : Fin n → ℝ) : ℝ := sSup {t : ℝ | 0 ≤ t ∧ ∀ κ : ℝ, 0 < κ → κ < t → IsActiveStable α β κ}
noncomputable def kappaStarInterior (n : ℕ) : ℝ := sSup {c : ℝ | ∃ α β : Fin n → ℝ, IsInterior α β ∧ c = kappaCritStrict α β}
noncomputable def kappaStarStrict (n : ℕ) : ℝ := sSup {c : ℝ | ∃ α β : Fin n → ℝ, IsAdmissible α β ∧ c = kappaCritStrict α β}
noncomputable def kappaStarActive (n : ℕ) : ℝ := sSup {c : ℝ | ∃ α β : Fin n → ℝ, IsAdmissible α β ∧ c = kappaCritActive α β}
noncomputable def pFun (h : ℝ) : ℝ := 1 / h - Real.cos h / Real.sin h
noncomputable def qFun (h : ℝ) : ℝ := 1 / Real.sin h - 1 / h
def prevNode {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ := if hi : 0 < i.val then x ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt hi Nat.one_pos) i.isLt⟩ else 0
def lastNode {n : ℕ} (x : Fin n → ℝ) : ℝ := if hn : 0 < n then x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ else 0
def gapVec {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ := x i - prevNode x i
def prefixSum {n : ℕ} (h : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ i), h j
noncomputable def tridiagT {n : ℕ} (h : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
  if i = j then (if hi : 0 < i.val then pFun (h ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt hi Nat.one_pos) i.isLt⟩) + pFun (h i) else pFun (h i)) else if i.val + 1 = j.val then qFun (h i) else if j.val + 1 = i.val then qFun (h j) else 0
noncomputable def lowerBanded {n : ℕ} (h : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
  if i = j then 1 / h i else if j.val + 1 = i.val then -(1 / h j + 1 / h i) else if hj : j.val + 2 = i.val then 1 / h ⟨j.val + 1, Nat.lt_trans (Nat.lt_of_lt_of_eq (Nat.lt_succ_self (j.val + 1)) hj) i.isLt⟩ else 0
noncomputable def upperBanded {n : ℕ} (h : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
  if i = j then 1 / Real.sin (h i) else if i.val + 1 = j.val then -(Real.cos (h i) / Real.sin (h i) + Real.cos (h j) / Real.sin (h j)) else if hi : i.val + 2 = j.val then 1 / Real.sin (h ⟨i.val + 1, Nat.lt_trans (Nat.lt_of_lt_of_eq (Nat.lt_succ_self (i.val + 1)) hi) j.isLt⟩) else 0
def InVariationalSpace {n : ℕ} (x : Fin n → ℝ) (w w' : ℝ → ℝ) : Prop :=
  MemLp w' 2 (volume.restrict (Set.Ioc 0 (lastNode x))) ∧ (∀ ξ ∈ Set.Icc 0 (lastNode x), w ξ = ∫ t in (0 : ℝ)..ξ, w' t) ∧ ∀ j : Fin n, ∫ ξ in prevNode x j..x j, w ξ = 0
noncomputable def quadForm (L : ℝ) (w w' : ℝ → ℝ) : ℝ := ∫ ξ in (0 : ℝ)..L, (w' ξ ^ 2 - w ξ ^ 2)
theorem degenerate_boundary_reduction {n : ℕ} (hn : 2 ≤ n) (α β : Fin n → ℝ) (hadm : IsAdmissible α β) (hbdy : ¬ IsInterior α β) :
    ∃ (m : ℕ) (αr βr : Fin m → ℝ) (s : ℝ), 1 ≤ m ∧ m < n ∧ IsReducedConfig α β αr βr s ∧ (∀ (m' : ℕ) (α' β' : Fin m' → ℝ) (s' : ℝ), IsReducedConfig α β α' β' s' → ∃ hm : m' = m, s' = s ∧ (∀ r : Fin m', α' r = αr (Fin.cast hm r) ∧ β' r = βr (Fin.cast hm r))) ∧
      (∀ κ : ℝ, 0 < κ → (influenceMat α β κ).charpoly = Polynomial.X ^ (n - m) * (s • influenceMat αr βr κ).charpoly ∧ ∀ z : ℂ, z ≠ 0 → ∀ k : ℕ, 1 ≤ k → Module.finrank ℂ (LinearMap.ker ((((influenceMat α β κ).map Complex.ofReal).toLin' - z • LinearMap.id) ^ k)) = Module.finrank ℂ (LinearMap.ker (((((s • influenceMat αr βr κ).map Complex.ofReal).toLin' - z • LinearMap.id)) ^ k))) ∧
      kappaCritActive α β = kappaCritStrict αr βr ∧ kappaCritStrict α β = 0 := by sorry
theorem part1_banded_factorization_and_minors {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (hpos : 0 < x ⟨0, hn⟩) (hmono : StrictMono x) (hnp : ∀ j : Fin n, ∀ k : ℕ, 1 ≤ k → gapVec x j ≠ (k : ℝ) * Real.pi) :
    lowerBanded (gapVec x) * deltaMat x * upperBanded (gapVec x) = tridiagT (gapVec x) ∧ ∀ k : ℕ, 1 ≤ k → (hk : k ≤ n) → (deltaMat (fun i : Fin k => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)).det = (∏ j : Fin k, gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ * Real.sin (gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)) * (tridiagT (fun j : Fin k => gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)).det := by sorry
theorem part1_variational_equivalence {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (hpos : 0 < x ⟨0, hn⟩) (hmono : StrictMono x) :
    (∀ t : ℝ, 0 < t → t ≤ 1 → 0 < (deltaMat (fun i => t * x i)).det) ↔ (∀ w w' : ℝ → ℝ, InVariationalSpace x w w' → (∃ ξ ∈ Set.Icc 0 (lastNode x), w ξ ≠ 0) → 0 < quadForm (lastNode x) w w') := by sorry
theorem part2_det_pos_and_lower_bound :
    (∀ (n : ℕ) (hn : 1 ≤ n) (h : Fin n → ℝ), 0 < h ⟨0, hn⟩ → h ⟨0, hn⟩ < kappa0 → (∀ i : Fin n, 0 < i.val → 0 < h i ∧ h i < Real.pi) → 0 < (deltaMat (prefixSum h)).det) ∧ (∀ α β : Fin 1 → ℝ, IsInterior α β → kappaCritStrict α β = kappa0) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ η : ℝ, 0 < η → η < kappa0 + ((n : ℝ) - 1) * Real.pi → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → let β : Fin n → ℝ := fun i => Real.arctan ((ε ^ (n - 1 - i.val))⁻¹); IsInterior (alphaStar n) β ∧ ∀ κ : ℝ, 0 < κ → κ ≤ kappa0 + ((n : ℝ) - 1) * Real.pi - η → IsStableMatrix (influenceMat (alphaStar n) β κ) ∧ ∃ r : Fin n → ℝ, StrictMono r ∧ (∀ i, 0 < r i) ∧ (influenceMat (alphaStar n) β κ).charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))) ∧
    (∀ n : ℕ, 1 ≤ n → kappa0 + ((n : ℝ) - 1) * Real.pi ≤ kappaStarInterior n) := by sorry
theorem part2_non_attainment_at_alphaStar {n : ℕ} (hn : 2 ≤ n) (β : Fin n → ℝ) (hadm : IsAdmissible (alphaStar n) β) :
    (IsInterior (alphaStar n) β → elemSymm (influenceMat (alphaStar n) β (kappa0 + ((n : ℝ) - 1) * Real.pi)) n = 0 ∧ elemSymm (influenceMat (alphaStar n) β (kappa0 + ((n : ℝ) - 1) * Real.pi)) (n - 1) = (∏ j ∈ Finset.univ.filter (fun j : Fin n => 0 < j.val ∧ j.val + 1 < n), Real.tan (β j)) * Real.pi ^ (n - 1) * Real.cos kappa0 ∧ elemSymm (influenceMat (alphaStar n) β (kappa0 + ((n : ℝ) - 1) * Real.pi)) (n - 1) < 0) ∧ kappaCritStrict (alphaStar n) β < kappa0 + ((n : ℝ) - 1) * Real.pi ∧ kappaCritActive (alphaStar n) β < kappa0 + ((n : ℝ) - 1) * Real.pi := by sorry
theorem part3_universal_upper_bound_and_sandwich {n : ℕ} (hn : 1 ≤ n) :
    (∀ α β : Fin n → ℝ, IsAdmissible α β → kappaCritStrict α β ≤ kappaRoot (n - 1) ∧ kappaCritActive α β ≤ kappaRoot (n - 1)) ∧ (2 ≤ n → ∀ α β : Fin n → ℝ, IsAdmissible α β → ¬ IsInterior α β → kappaCritActive α β < ((n : ℝ) - 1 / 2) * Real.pi ∧ ((n : ℝ) - 1 / 2) * Real.pi < kappa0 + ((n : ℝ) - 1) * Real.pi) ∧ (kappaStarActive n = kappaStarInterior n ∧ kappaStarStrict n = kappaStarInterior n) ∧ (kappa0 + ((n : ℝ) - 1) * Real.pi ≤ kappaStarActive n ∧ kappaStarActive n ≤ kappaRoot (n - 1) ∧ kappaRoot (n - 1) < ((n : ℝ) + 1 / 2) * Real.pi ∧ 3 * Real.pi / 2 - kappa0 < 219 / 1000) := by sorry
theorem part4_first_mass_horizon {n : ℕ} (hn : 1 ≤ n) :
    (∀ α : Fin n → ℝ, StrictMono α → 0 < α ⟨0, hn⟩ → α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 1 → α ⟨0, hn⟩ ≤ alphaStar n ⟨0, hn⟩ → ∃ ν : ℝ, 0 < ν ∧ ν ≤ kappa0 + ((n : ℝ) - 1) * Real.pi ∧ (deltaMat (fun i => ν * α i)).det = 0 ∧ (α ≠ alphaStar n → ν < kappa0 + ((n : ℝ) - 1) * Real.pi)) ∧ (∀ α β : Fin n → ℝ, IsAdmissible α β → α ⟨0, hn⟩ ≤ alphaStar n ⟨0, hn⟩ → kappaCritActive α β ≤ kappa0 + ((n : ℝ) - 1) * Real.pi ∧ kappaCritStrict α β ≤ kappa0 + ((n : ℝ) - 1) * Real.pi ∧ ((α ≠ alphaStar n ∨ 2 ≤ n) → kappaCritActive α β < kappa0 + ((n : ℝ) - 1) * Real.pi ∧ kappaCritStrict α β < kappa0 + ((n : ℝ) - 1) * Real.pi)) := by sorry
theorem part5_first_mass_horizon_and_exact_supremum_le_three :
    (∀ (n : ℕ) (hn : 1 ≤ n), n ≤ 3 → ∀ (α β : Fin n → ℝ) (κ : ℝ), IsInterior α β → 0 < κ → (∀ ν ∈ Set.Ioc 0 κ, ∀ k : ℕ, 1 ≤ k → k ≤ n → 0 < elemSymm (influenceMat α β ν) k) → α ⟨0, hn⟩ * κ < kappa0) ∧ (∀ (n : ℕ) (hn : 1 ≤ n), n ≤ 3 → ∀ (α β : Fin n → ℝ), IsInterior α β → α ⟨0, hn⟩ * kappaCritStrict α β ≤ kappa0) ∧ (kappaStarActive 1 = kappa0 ∧ kappaStarActive 2 = kappa0 + Real.pi ∧ kappaStarActive 3 = kappa0 + 2 * Real.pi) ∧ (kappaStarStrict 1 = kappa0 ∧ kappaStarStrict 2 = kappa0 + Real.pi ∧ kappaStarStrict 3 = kappa0 + 2 * Real.pi) ∧ (kappaStarInterior 1 = kappa0 ∧ kappaStarInterior 2 = kappa0 + Real.pi ∧ kappaStarInterior 3 = kappa0 + 2 * Real.pi) := by sorry
end FollowerLoadColumn
