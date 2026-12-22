/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FollowerLoadColumn.Defs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Part 1a: Exact Banded Factorization `L(h) Δ(x) U(h) = T_n(h)` and Leading Minors

Purely algebraic proof of `part1_banded_factorization_and_minors` via the 3-term
trigonometric annihilation identity for the columns of `U(h)` and triangular
determinant multiplicativity.
-/

@[expose] public section

namespace FollowerLoadColumn

open Matrix

/-- Fundamental 3-term trigonometric annihilation identity for any `y, x₁, h₁, h₂` with `sin h₁ ≠ 0, sin h₂ ≠ 0`. -/
lemma trig_three_term_sin_zero (y x₁ h₁ h₂ : ℝ) (hs1 : Real.sin h₁ ≠ 0) (hs2 : Real.sin h₂ ≠ 0) :
    Real.sin (y - (x₁ - h₁)) * (1 / Real.sin h₁) +
      Real.sin (y - x₁) * (-(Real.cos h₁ / Real.sin h₁ + Real.cos h₂ / Real.sin h₂)) +
      Real.sin (y - (x₁ + h₂)) * (1 / Real.sin h₂) = 0 := by
  have h1 : y - (x₁ - h₁) = (y - x₁) + h₁ := by ring
  have h2 : y - (x₁ + h₂) = (y - x₁) - h₂ := by ring
  rw [h1, h2, Real.sin_add (y - x₁) h₁, Real.sin_sub (y - x₁) h₂]
  field_simp [hs1, hs2]
  ring

lemma trig_three_term_cos_zero (x₁ h₁ h₂ : ℝ) (hs1 : Real.sin h₁ ≠ 0) (hs2 : Real.sin h₂ ≠ 0) :
    Real.cos (x₁ - h₁) * (1 / Real.sin h₁) +
      Real.cos x₁ * (-(Real.cos h₁ / Real.sin h₁ + Real.cos h₂ / Real.sin h₂)) +
      Real.cos (x₁ + h₂) * (1 / Real.sin h₂) = 0 := by
  rw [Real.cos_sub, Real.cos_add]
  field_simp [hs1, hs2]
  ring

lemma sin_ne_zero_of_ne_nat_mul_pi {h : ℝ} (hpos : 0 < h)
    (hnp : ∀ k : ℕ, 1 ≤ k → h ≠ (k : ℝ) * Real.pi) : Real.sin h ≠ 0 := by
  intro hs
  rw [Real.sin_eq_zero_iff] at hs
  obtain ⟨z, hz⟩ := hs
  have hz_pos : 0 < z := by
    by_contra hle
    push Not at hle
    have h1 : (z : ℝ) ≤ 0 := by exact_mod_cast hle
    have h2 : (z : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 Real.pi_pos.le
    linarith
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hz_pos)
  have hk1 : 1 ≤ k := by omega
  exact hnp k hk1 (by simpa using hz.symm)

lemma gapVec_pos {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hpos : 0 < x ⟨0, hn⟩)
    (hmono : StrictMono x) (i : Fin n) : 0 < gapVec x i := by
  unfold gapVec prevNode
  split_ifs with hi
  · have hlt : (⟨i.val - 1, by omega⟩ : Fin n) < i := by
      show i.val - 1 < i.val; omega
    linarith [hmono hlt]
  · have hi0 : i = ⟨0, hn⟩ := Fin.ext (show i.val = 0 by omega)
    rw [hi0]; linarith

lemma prevNode_add_gapVec {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    prevNode x i + gapVec x i = x i := by
  unfold gapVec; ring

lemma gapVec_succ {n : ℕ} (x : Fin n → ℝ) {i j : Fin n} (hij : i.val + 1 = j.val) :
    x j = x i + gapVec x j := by
  have hjpos : 0 < j.val := by omega
  have hprev : prevNode x j = x i := by
    unfold prevNode
    simp only [hjpos, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega
  have := prevNode_add_gapVec x j
  linarith

/-- Difference quotient `D(i, j) = (Δ_{i,j} - Δ_{i-1,j}) / h_i` (with `Δ_{-1,j} = 0`). -/
noncomputable def diffQ {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (deltaMat x i j -
    if hi : 0 < i.val then deltaMat x ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt hi Nat.one_pos) i.isLt⟩ j
    else 0) / gapVec x i

lemma diffQ_of_le {n : ℕ} {x : Fin n → ℝ} {i j : Fin n} (hij : i ≤ j)
    (hgap : gapVec x i ≠ 0) :
    diffQ x i j = -Real.cos (x j) +
      (Real.sin (x i - x j) - Real.sin (prevNode x i - x j)) / gapVec x i := by
  unfold diffQ
  have hΔi : deltaMat x i j = Real.sin (x j) - x i * Real.cos (x j) + Real.sin (x i - x j) := by
    unfold deltaMat; simp [hij]
  have hprevΔ : (if hi : 0 < i.val then
      deltaMat x ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt hi Nat.one_pos) i.isLt⟩ j else 0) =
      Real.sin (x j) - prevNode x i * Real.cos (x j) + Real.sin (prevNode x i - x j) := by
    unfold prevNode
    split_ifs with hi
    · have hle : (⟨i.val - 1, Nat.lt_trans (Nat.sub_lt hi Nat.one_pos) i.isLt⟩ : Fin n) ≤ j := by
        show i.val - 1 ≤ j.val
        have : i.val ≤ j.val := hij
        omega
      unfold deltaMat; simp [hle]
    · rw [zero_mul, sub_zero, zero_sub, Real.sin_neg]; ring
  rw [hΔi, hprevΔ]
  have hx : x i = prevNode x i + gapVec x i := by unfold gapVec; ring
  field_simp [hgap]
  rw [hx]; ring

lemma diffQ_of_gt {n : ℕ} {x : Fin n → ℝ} {i j : Fin n} (hji : j < i)
    (hgap : gapVec x i ≠ 0) :
    diffQ x i j = 1 - Real.cos (x j) := by
  unfold diffQ
  have hipos : 0 < i.val := by
    have : j.val < i.val := hji; omega
  have hnotle : ¬ (i ≤ j) := not_le_of_gt hji
  have hΔi : deltaMat x i j = Real.sin (x j) - x j + x i * (1 - Real.cos (x j)) := by
    unfold deltaMat; simp [hnotle]
  have hprevΔ : deltaMat x ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt hipos Nat.one_pos) i.isLt⟩ j =
      Real.sin (x j) - x j + prevNode x i * (1 - Real.cos (x j)) := by
    have hprev_eq : prevNode x i = x ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt hipos Nat.one_pos) i.isLt⟩ := by
      unfold prevNode; simp [hipos]
    rw [hprev_eq]
    unfold deltaMat
    simp only [Matrix.of_apply]
    split_ifs with hle
    · have heq : (⟨i.val - 1, Nat.lt_trans (Nat.sub_lt hipos Nat.one_pos) i.isLt⟩ : Fin n) = j := by
        apply Fin.ext; dsimp
        have h1 : j.val < i.val := hji
        have h2 : i.val - 1 ≤ j.val := hle
        omega
      rw [heq, sub_self, Real.sin_zero]; ring
    · rfl
  rw [show (if hi : 0 < i.val then
      deltaMat x ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt hi Nat.one_pos) i.isLt⟩ j else 0) =
      deltaMat x ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt hipos Nat.one_pos) i.isLt⟩ j by simp [hipos],
    hΔi, hprevΔ]
  have hx : x i = prevNode x i + gapVec x i := by unfold gapVec; ring
  field_simp [hgap]
  rw [hx]; ring

lemma lowerBanded_mul_deltaMat_apply {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    (lowerBanded (gapVec x) * deltaMat x) i j =
      if hi : 0 < i.val then
        diffQ x i j - diffQ x ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt hi Nat.one_pos) i.isLt⟩ j
      else diffQ x i j := by
  rw [Matrix.mul_apply]
  split_ifs with hi
  · let i1 : Fin n := ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt hi Nat.one_pos) i.isLt⟩
    by_cases hi2 : 1 < i.val
    · let i2 : Fin n := ⟨i.val - 2, by omega⟩
      have hne01 : i ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega
      have hne02 : i ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i2] at this; omega
      have hne12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
      have hsum : ∑ k : Fin n, lowerBanded (gapVec x) i k * deltaMat x k j =
          lowerBanded (gapVec x) i i * deltaMat x i j +
          lowerBanded (gapVec x) i i1 * deltaMat x i1 j +
          lowerBanded (gapVec x) i i2 * deltaMat x i2 j := by
        have hsupp : ∀ k : Fin n, k ∉ ({i, i1, i2} : Finset (Fin n)) →
            lowerBanded (gapVec x) i k * deltaMat x k j = 0 := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have hL : lowerBanded (gapVec x) i k = 0 := by
            unfold lowerBanded
            simp only [Matrix.of_apply]
            have h1 : i ≠ k := Ne.symm hk.1
            have h2 : k.val + 1 ≠ i.val := by
              intro h; apply hk.2.1; ext; dsimp [i1]; omega
            have h3 : k.val + 2 ≠ i.val := by
              intro h; apply hk.2.2; ext; dsimp [i2]; omega
            simp [h1, h2, h3]
          rw [hL, zero_mul]
        rw [← Finset.sum_subset (Finset.subset_univ {i, i1, i2}) (fun k _ hk => hsupp k hk)]
        rw [Finset.sum_insert (by simp [hne01, hne02]),
          Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
        ring
      rw [hsum]
      have hLii : lowerBanded (gapVec x) i i = 1 / gapVec x i := by
        unfold lowerBanded; simp
      have hLii1 : lowerBanded (gapVec x) i i1 = -(1 / gapVec x i1 + 1 / gapVec x i) := by
        unfold lowerBanded
        have hne : i ≠ i1 := hne01
        have hsucc : i1.val + 1 = i.val := by dsimp [i1]; omega
        simp [hne, hsucc]
      have hLii2 : lowerBanded (gapVec x) i i2 = 1 / gapVec x i1 := by
        unfold lowerBanded
        have hne : i ≠ i2 := hne02
        have h1 : i2.val + 1 ≠ i.val := by dsimp [i2]; omega
        have h2 : i2.val + 2 = i.val := by dsimp [i2]; omega
        simp only [Matrix.of_apply, hne, h1, h2, ↓reduceIte, ↓reduceDIte]
        congr 2; ext; dsimp [i1, i2]; omega
      rw [hLii, hLii1, hLii2]
      unfold diffQ
      have hi1_pos : 0 < i.val - 1 := by omega
      simp only [hi, hi1_pos, ↓reduceDIte]
      have hidx : (⟨i.val - 1 - 1, Nat.lt_trans (Nat.sub_lt hi1_pos Nat.one_pos)
          (Nat.lt_trans (Nat.sub_lt hi Nat.one_pos) i.isLt)⟩ : Fin n) = i2 := by
        ext; dsimp [i2]; omega
      rw [hidx]
      change 1 / gapVec x i * deltaMat x i j + -(1 / gapVec x i1 + 1 / gapVec x i) * deltaMat x i1 j +
          1 / gapVec x i1 * deltaMat x i2 j =
        (deltaMat x i j - deltaMat x i1 j) / gapVec x i -
          (deltaMat x i1 j - deltaMat x i2 j) / gapVec x i1
      ring
    · have hi_eq : i.val = 1 := by omega
      have hne01 : i ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega
      have hsum : ∑ k : Fin n, lowerBanded (gapVec x) i k * deltaMat x k j =
          lowerBanded (gapVec x) i i * deltaMat x i j +
          lowerBanded (gapVec x) i i1 * deltaMat x i1 j := by
        have hsupp : ∀ k : Fin n, k ∉ ({i, i1} : Finset (Fin n)) →
            lowerBanded (gapVec x) i k * deltaMat x k j = 0 := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have hL : lowerBanded (gapVec x) i k = 0 := by
            unfold lowerBanded
            simp only [Matrix.of_apply]
            have h1 : i ≠ k := Ne.symm hk.1
            have h2 : k.val + 1 ≠ i.val := by intro h; apply hk.2; ext; dsimp [i1]; omega
            have h3 : k.val + 2 ≠ i.val := by omega
            simp [h1, h2, h3]
          rw [hL, zero_mul]
        rw [← Finset.sum_subset (Finset.subset_univ {i, i1}) (fun k _ hk => hsupp k hk)]
        rw [Finset.sum_insert (by simp [hne01]), Finset.sum_singleton]
      rw [hsum]
      have hLii : lowerBanded (gapVec x) i i = 1 / gapVec x i := by unfold lowerBanded; simp
      have hLii1 : lowerBanded (gapVec x) i i1 = -(1 / gapVec x i1 + 1 / gapVec x i) := by
        unfold lowerBanded
        have hsucc : i1.val + 1 = i.val := by dsimp [i1]; omega
        simp [hne01, hsucc]
      rw [hLii, hLii1]
      unfold diffQ
      have hi1_zero : ¬ (0 < i.val - 1) := by omega
      simp only [hi, hi1_zero, ↓reduceDIte]
      change 1 / gapVec x i * deltaMat x i j + -(1 / gapVec x i1 + 1 / gapVec x i) * deltaMat x i1 j =
        (deltaMat x i j - deltaMat x i1 j) / gapVec x i - (deltaMat x i1 j - 0) / gapVec x i1
      ring
  · have hi0 : i.val = 0 := by omega
    have hsum : ∑ k : Fin n, lowerBanded (gapVec x) i k * deltaMat x k j =
        lowerBanded (gapVec x) i i * deltaMat x i j := by
      refine Finset.sum_eq_single i (fun k _ hki => ?_) (fun h => absurd (Finset.mem_univ i) h)
      have hL : lowerBanded (gapVec x) i k = 0 := by
        unfold lowerBanded
        simp only [Matrix.of_apply]
        have h1 : i ≠ k := Ne.symm hki
        have h2 : k.val + 1 ≠ i.val := by omega
        have h3 : k.val + 2 ≠ i.val := by omega
        simp [h1, h2, h3]
      rw [hL, zero_mul]
    rw [hsum]
    have hLii : lowerBanded (gapVec x) i i = 1 / gapVec x i := by unfold lowerBanded; simp
    rw [hLii]
    unfold diffQ
    simp only [hi, ↓reduceDIte]
    ring

/-- Closed form of `(L(h) * Δ(x))_{i, j}` in the four index regimes. -/
lemma LDelta_eq_zero_of_ge_add_two {n : ℕ} {x : Fin n → ℝ}
    (hgap : ∀ k : Fin n, gapVec x k ≠ 0) {i j : Fin n} (hij : j.val + 2 ≤ i.val) :
    (lowerBanded (gapVec x) * deltaMat x) i j = 0 := by
  rw [lowerBanded_mul_deltaMat_apply]
  have hipos : 0 < i.val := by omega
  simp only [hipos, ↓reduceDIte]
  have hgt1 : j < i := by show j.val < i.val; omega
  have hgt2 : j < ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt hipos Nat.one_pos) i.isLt⟩ := by
    show j.val < i.val - 1; omega
  rw [diffQ_of_gt hgt1 (hgap i), diffQ_of_gt hgt2 (hgap _), sub_self]

lemma LDelta_eq_subdiag {n : ℕ} {x : Fin n → ℝ}
    (hgap : ∀ k : Fin n, gapVec x k ≠ 0) {i j : Fin n} (hij : j.val + 1 = i.val) :
    (lowerBanded (gapVec x) * deltaMat x) i j = 1 - Real.sin (gapVec x j) / gapVec x j := by
  rw [lowerBanded_mul_deltaMat_apply]
  have hipos : 0 < i.val := by omega
  simp only [hipos, ↓reduceDIte]
  have hgt : j < i := by show j.val < i.val; omega
  have hprev_eq : (⟨i.val - 1, Nat.lt_trans (Nat.sub_lt hipos Nat.one_pos) i.isLt⟩ : Fin n) = j := by
    apply Fin.ext; dsimp; omega
  rw [hprev_eq, diffQ_of_gt hgt (hgap i), diffQ_of_le le_rfl (hgap j), sub_self, Real.sin_zero]
  have hsub : prevNode x j - x j = -gapVec x j := by unfold gapVec; ring
  rw [hsub, Real.sin_neg]
  ring

lemma LDelta_eq_upper {n : ℕ} {x : Fin n → ℝ}
    (hgap : ∀ k : Fin n, gapVec x k ≠ 0) {i j : Fin n} (hij : i ≤ j) :
    (lowerBanded (gapVec x) * deltaMat x) i j =
      if hi : 0 < i.val then
        let i1 : Fin n := ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt hi Nat.one_pos) i.isLt⟩
        (Real.sin (x i - x j) - Real.sin (x i1 - x j)) / gapVec x i -
          (Real.sin (x i1 - x j) - Real.sin (prevNode x i1 - x j)) / gapVec x i1
      else
        -Real.cos (x j) + (Real.sin (x i - x j) + Real.sin (x j)) / gapVec x i := by
  rw [lowerBanded_mul_deltaMat_apply]
  split_ifs with hi
  · let i1 : Fin n := ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt hi Nat.one_pos) i.isLt⟩
    have hi1_le : i1 ≤ j := by
      show i1.val ≤ j.val; dsimp [i1]; have : i.val ≤ j.val := hij; omega
    rw [diffQ_of_le hij (hgap i), diffQ_of_le hi1_le (hgap i1)]
    have hprev_i : prevNode x i = x i1 := by unfold prevNode; simp only [hi, ↓reduceDIte]; rfl
    rw [hprev_i]
    ring
  · rw [diffQ_of_le hij (hgap i)]
    have hprev0 : prevNode x i = 0 := by unfold prevNode; simp only [hi, ↓reduceDIte]
    rw [hprev0, zero_sub, Real.sin_neg]
    ring

/-- Expansion of `((L * Δ) * U)_{i, k}` into the at-most-3 nonzero entries of column `k` of `U`. -/
lemma mul_upperBanded_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (i k : Fin n) :
    (M * upperBanded h) i k =
      M i k * (1 / Real.sin (h k)) +
      (if hk1 : 0 < k.val then
        let k1 : Fin n := ⟨k.val - 1, Nat.lt_trans (Nat.sub_lt hk1 Nat.one_pos) k.isLt⟩
        M i k1 * (-(Real.cos (h k1) / Real.sin (h k1) + Real.cos (h k) / Real.sin (h k))) +
          if hk2 : 1 < k.val then
            let k2 : Fin n := ⟨k.val - 2, by omega⟩
            M i k2 * (1 / Real.sin (h k1))
          else 0
      else 0) := by
  rw [Matrix.mul_apply]
  split_ifs with hk1 hk2
  · let k1 : Fin n := ⟨k.val - 1, Nat.lt_trans (Nat.sub_lt hk1 Nat.one_pos) k.isLt⟩
    let k2 : Fin n := ⟨k.val - 2, by omega⟩
    have hne01 : k ≠ k1 := by intro e; have := congrArg Fin.val e; dsimp [k1] at this; omega
    have hne02 : k ≠ k2 := by intro e; have := congrArg Fin.val e; dsimp [k2] at this; omega
    have hne12 : k1 ≠ k2 := by intro e; have := congrArg Fin.val e; dsimp [k1, k2] at this; omega
    have hsupp : ∀ j : Fin n, j ∉ ({k, k1, k2} : Finset (Fin n)) →
        M i j * upperBanded h j k = 0 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hU : upperBanded h j k = 0 := by
        unfold upperBanded; simp only [Matrix.of_apply]
        have h1 : j ≠ k := hj.1
        have h2 : j.val + 1 ≠ k.val := by intro e; apply hj.2.1; ext; dsimp [k1]; omega
        have h3 : j.val + 2 ≠ k.val := by intro e; apply hj.2.2; ext; dsimp [k2]; omega
        simp [h1, h2, h3]
      rw [hU, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ {k, k1, k2}) (fun j _ hj => hsupp j hj)]
    rw [Finset.sum_insert (by simp [hne01, hne02]),
      Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
    have hU0 : upperBanded h k k = 1 / Real.sin (h k) := by unfold upperBanded; simp
    have hU1 : upperBanded h k1 k = -(Real.cos (h k1) / Real.sin (h k1) + Real.cos (h k) / Real.sin (h k)) := by
      unfold upperBanded
      have h1 : k1 ≠ k := Ne.symm hne01
      have h2 : k1.val + 1 = k.val := by dsimp [k1]; omega
      simp [h1, h2]
    have hU2 : upperBanded h k2 k = 1 / Real.sin (h k1) := by
      unfold upperBanded
      have h1 : k2 ≠ k := Ne.symm hne02
      have h2 : k2.val + 1 ≠ k.val := by dsimp [k2]; omega
      have h3 : k2.val + 2 = k.val := by dsimp [k2]; omega
      simp only [Matrix.of_apply, h1, h2, h3, ↓reduceIte, ↓reduceDIte]
      congr 3; apply Fin.ext; dsimp [k1, k2]; omega
    rw [hU0, hU1, hU2]
  · let k1 : Fin n := ⟨k.val - 1, Nat.lt_trans (Nat.sub_lt hk1 Nat.one_pos) k.isLt⟩
    have hkeq : k.val = 1 := by omega
    have hne01 : k ≠ k1 := by intro e; have := congrArg Fin.val e; dsimp [k1] at this; omega
    have hsupp : ∀ j : Fin n, j ∉ ({k, k1} : Finset (Fin n)) →
        M i j * upperBanded h j k = 0 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hU : upperBanded h j k = 0 := by
        unfold upperBanded; simp only [Matrix.of_apply]
        have h1 : j ≠ k := hj.1
        have h2 : j.val + 1 ≠ k.val := by intro e; apply hj.2; ext; dsimp [k1]; omega
        have h3 : j.val + 2 ≠ k.val := by omega
        simp [h1, h2, h3]
      rw [hU, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ {k, k1}) (fun j _ hj => hsupp j hj)]
    rw [Finset.sum_insert (by simp [hne01]), Finset.sum_singleton]
    have hU0 : upperBanded h k k = 1 / Real.sin (h k) := by unfold upperBanded; simp
    have hU1 : upperBanded h k1 k = -(Real.cos (h k1) / Real.sin (h k1) + Real.cos (h k) / Real.sin (h k)) := by
      unfold upperBanded
      have h1 : k1 ≠ k := Ne.symm hne01
      have h2 : k1.val + 1 = k.val := by dsimp [k1]; omega
      simp [h1, h2]
    rw [hU0, hU1]; ring
  · have hk0 : k.val = 0 := by omega
    have hsum : ∑ j : Fin n, M i j * upperBanded h j k = M i k * upperBanded h k k := by
      refine Finset.sum_eq_single k (fun j _ hjk => ?_) (fun h => absurd (Finset.mem_univ k) h)
      have hU : upperBanded h j k = 0 := by
        unfold upperBanded; simp only [Matrix.of_apply]
        have h2 : j.val + 1 ≠ k.val := by omega
        have h3 : j.val + 2 ≠ k.val := by omega
        simp [hjk, h2, h3]
      rw [hU, mul_zero]
    rw [hsum]
    have hU0 : upperBanded h k k = 1 / Real.sin (h k) := by unfold upperBanded; simp
    rw [hU0]; ring

lemma banded_factorization_eq {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ)
    (hpos : 0 < x ⟨0, hn⟩) (hmono : StrictMono x)
    (hnp : ∀ j : Fin n, ∀ k : ℕ, 1 ≤ k → gapVec x j ≠ (k : ℝ) * Real.pi) :
    lowerBanded (gapVec x) * deltaMat x * upperBanded (gapVec x) = tridiagT (gapVec x) := by
  have hgap_pos : ∀ j : Fin n, 0 < gapVec x j := fun j => gapVec_pos hn hpos hmono j
  have hgap_ne : ∀ j : Fin n, gapVec x j ≠ 0 := fun j => ne_of_gt (hgap_pos j)
  have hsin_ne : ∀ j : Fin n, Real.sin (gapVec x j) ≠ 0 :=
    fun j => sin_ne_zero_of_ne_nat_mul_pi (hgap_pos j) (hnp j)
  ext i k
  rw [mul_upperBanded_apply]
  unfold tridiagT
  simp only [Matrix.of_apply]
  -- Dispatch on the relative position of i.val and k.val
  by_cases hgt2 : k.val + 2 ≤ i.val
  · -- Case 1: i ≥ k + 2 -> 0 = 0
    have hne : i ≠ k := by intro e; subst e; omega
    have h1 : i.val + 1 ≠ k.val := by omega
    have h2 : k.val + 1 ≠ i.val := by omega
    simp only [hne, h1, h2, ↓reduceIte]
    rw [LDelta_eq_zero_of_ge_add_two hgap_ne hgt2, zero_mul, zero_add]
    split_ifs with hk1 hk2
    · rw [LDelta_eq_zero_of_ge_add_two hgap_ne (by dsimp; omega),
        LDelta_eq_zero_of_ge_add_two hgap_ne (by dsimp; omega)]
      ring
    · rw [LDelta_eq_zero_of_ge_add_two hgap_ne (by dsimp; omega)]; ring
    · rfl
  · by_cases hsub : k.val + 1 = i.val
    · -- Case 2: i = k + 1 -> qFun (h k)
      have hne : i ≠ k := by intro e; subst e; omega
      have h1 : i.val + 1 ≠ k.val := by omega
      simp only [hne, h1, hsub, ↓reduceIte]
      rw [LDelta_eq_subdiag hgap_ne hsub]
      split_ifs with hk1 hk2
      · rw [LDelta_eq_zero_of_ge_add_two hgap_ne (by dsimp; omega),
          LDelta_eq_zero_of_ge_add_two hgap_ne (by dsimp; omega)]
        unfold qFun; field_simp [hgap_ne k, hsin_ne k]; ring
      · rw [LDelta_eq_zero_of_ge_add_two hgap_ne (by dsimp; omega)]
        unfold qFun; field_simp [hgap_ne k, hsin_ne k]; ring
      · unfold qFun; field_simp [hgap_ne k, hsin_ne k]; ring
    · by_cases heq : i = k
      · -- Case 3: i = k -> diagonal of T
        subst heq
        simp only [↓reduceIte]
        split_ifs with hk1 hk2
        · -- i = k ≥ 2
          let k1 : Fin n := ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt hk1 Nat.one_pos) i.isLt⟩
          let k2 : Fin n := ⟨i.val - 2, by omega⟩
          have hz_k2 : (lowerBanded (gapVec x) * deltaMat x) i k2 = 0 :=
            LDelta_eq_zero_of_ge_add_two hgap_ne (by dsimp [k2]; omega)
          have hsub_k1 : (lowerBanded (gapVec x) * deltaMat x) i k1 =
              1 - Real.sin (gapVec x k1) / gapVec x k1 :=
            LDelta_eq_subdiag hgap_ne (by dsimp [k1]; omega)
          have hup_i : (lowerBanded (gapVec x) * deltaMat x) i i =
              (Real.sin (x i - x i) - Real.sin (x k1 - x i)) / gapVec x i -
                (Real.sin (x k1 - x i) - Real.sin (prevNode x k1 - x i)) / gapVec x k1 := by
            rw [LDelta_eq_upper hgap_ne le_rfl]; simp [hk1, k1]
          change (lowerBanded (gapVec x) * deltaMat x) i i * (1 / Real.sin (gapVec x i)) +
              ((lowerBanded (gapVec x) * deltaMat x) i k1 *
                -(Real.cos (gapVec x k1) / Real.sin (gapVec x k1) + Real.cos (gapVec x i) / Real.sin (gapVec x i)) +
              (lowerBanded (gapVec x) * deltaMat x) i k2 * (1 / Real.sin (gapVec x k1))) =
              pFun (gapVec x k1) + pFun (gapVec x i)
          rw [hz_k2, zero_mul, add_zero, hsub_k1, hup_i]
          have hxk : x i - x k1 = gapVec x i := by
            have := gapVec_succ x (i := k1) (j := i) (by dsimp [k1]; omega); linarith
          have hxk1 : x k1 - prevNode x k1 = gapVec x k1 := rfl
          have hsub1 : x k1 - x i = -gapVec x i := by linarith
          have hsub2 : prevNode x k1 - x i = -(gapVec x i + gapVec x k1) := by linarith
          rw [sub_self, Real.sin_zero, hsub1, hsub2, Real.sin_neg, Real.sin_neg, Real.sin_add]
          unfold pFun
          field_simp [hgap_ne i, hgap_ne k1, hsin_ne i, hsin_ne k1]
          ring
        · -- i = k = 1
          let k1 : Fin n := ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt hk1 Nat.one_pos) i.isLt⟩
          have hsub_k1 : (lowerBanded (gapVec x) * deltaMat x) i k1 =
              1 - Real.sin (gapVec x k1) / gapVec x k1 :=
            LDelta_eq_subdiag hgap_ne (by dsimp [k1]; omega)
          have hup_i : (lowerBanded (gapVec x) * deltaMat x) i i =
              (Real.sin (x i - x i) - Real.sin (x k1 - x i)) / gapVec x i -
                (Real.sin (x k1 - x i) - Real.sin (prevNode x k1 - x i)) / gapVec x k1 := by
            rw [LDelta_eq_upper hgap_ne le_rfl]; simp [hk1, k1]
          change (lowerBanded (gapVec x) * deltaMat x) i i * (1 / Real.sin (gapVec x i)) +
              ((lowerBanded (gapVec x) * deltaMat x) i k1 *
                -(Real.cos (gapVec x k1) / Real.sin (gapVec x k1) + Real.cos (gapVec x i) / Real.sin (gapVec x i)) + 0) =
              pFun (gapVec x k1) + pFun (gapVec x i)
          rw [add_zero, hsub_k1, hup_i]
          have hxk : x i - x k1 = gapVec x i := by
            have := gapVec_succ x (i := k1) (j := i) (by dsimp [k1]; omega); linarith
          have hxk1 : x k1 - prevNode x k1 = gapVec x k1 := rfl
          have hsub1 : x k1 - x i = -gapVec x i := by linarith
          have hsub2 : prevNode x k1 - x i = -(gapVec x i + gapVec x k1) := by linarith
          rw [sub_self, Real.sin_zero, hsub1, hsub2, Real.sin_neg, Real.sin_neg, Real.sin_add]
          unfold pFun
          field_simp [hgap_ne i, hgap_ne k1, hsin_ne i, hsin_ne k1]
          ring
        · -- i = k = 0
          rw [add_zero, LDelta_eq_upper hgap_ne le_rfl]
          simp only [hk1, ↓reduceDIte, sub_self, Real.sin_zero, zero_add]
          have hxi : x i = gapVec x i := by unfold gapVec prevNode; simp only [hk1, ↓reduceDIte]; ring
          rw [hxi]
          unfold pFun
          field_simp [hgap_ne i, hsin_ne i]
          ring
      · by_cases hsup : i.val + 1 = k.val
        · -- Case 4: i + 1 = k -> qFun (h i)
          simp only [heq, hsup, ↓reduceIte]
          have hk1 : 0 < k.val := by omega
          simp only [hk1, ↓reduceDIte]
          let k1 : Fin n := ⟨k.val - 1, Nat.lt_trans (Nat.sub_lt hk1 Nat.one_pos) k.isLt⟩
          have hk1_eq : k1 = i := by ext; dsimp [k1]; omega
          by_cases hk2 : 1 < k.val
          · -- k ≥ 2, so i ≥ 1 and all 3 terms j = k, k-1 = i, k-2 = i-1 appear
            let k2 : Fin n := ⟨k.val - 2, by omega⟩
            have hi_pos : 0 < i.val := by omega
            have hi1_eq : (⟨i.val - 1, Nat.lt_trans (Nat.sub_lt hi_pos Nat.one_pos) i.isLt⟩ : Fin n) = k2 := by
              apply Fin.ext; dsimp [k2]; omega
            have hM_ik : (lowerBanded (gapVec x) * deltaMat x) i k =
                (Real.sin (x i - x k) - Real.sin (x k2 - x k)) / gapVec x i -
                  (Real.sin (x k2 - x k) - Real.sin (prevNode x k2 - x k)) / gapVec x k2 := by
              rw [LDelta_eq_upper hgap_ne (show i ≤ k by show i.val ≤ k.val; omega)]
              simp [hi_pos, hi1_eq]
            have hM_ii : (lowerBanded (gapVec x) * deltaMat x) i i =
                (Real.sin (x i - x i) - Real.sin (x k2 - x i)) / gapVec x i -
                  (Real.sin (x k2 - x i) - Real.sin (prevNode x k2 - x i)) / gapVec x k2 := by
              rw [LDelta_eq_upper hgap_ne le_rfl]; simp [hi_pos, hi1_eq]
            have hM_ik2 : (lowerBanded (gapVec x) * deltaMat x) i k2 =
                1 - Real.sin (gapVec x k2) / gapVec x k2 :=
              LDelta_eq_subdiag hgap_ne (by dsimp [k2]; omega)
            have hgoal_rw :
                (lowerBanded (gapVec x) * deltaMat x) i k * (1 / Real.sin (gapVec x k)) +
                ((lowerBanded (gapVec x) * deltaMat x) i k1 *
                  -(Real.cos (gapVec x k1) / Real.sin (gapVec x k1) + Real.cos (gapVec x k) / Real.sin (gapVec x k)) +
                (if hk2' : 1 < k.val then
                  (lowerBanded (gapVec x) * deltaMat x) i ⟨k.val - 2, by omega⟩ * (1 / Real.sin (gapVec x k1))
                else 0)) =
                (lowerBanded (gapVec x) * deltaMat x) i k * (1 / Real.sin (gapVec x k)) +
                ((lowerBanded (gapVec x) * deltaMat x) i i *
                  -(Real.cos (gapVec x i) / Real.sin (gapVec x i) + Real.cos (gapVec x k) / Real.sin (gapVec x k)) +
                (lowerBanded (gapVec x) * deltaMat x) i k2 * (1 / Real.sin (gapVec x i))) := by
              simp [hk2, hk1_eq, k2]
            change (lowerBanded (gapVec x) * deltaMat x) i k * (1 / Real.sin (gapVec x k)) +
                ((lowerBanded (gapVec x) * deltaMat x) i k1 *
                  -(Real.cos (gapVec x k1) / Real.sin (gapVec x k1) + Real.cos (gapVec x k) / Real.sin (gapVec x k)) +
                (if hk2' : 1 < k.val then
                  (lowerBanded (gapVec x) * deltaMat x) i ⟨k.val - 2, by omega⟩ * (1 / Real.sin (gapVec x k1))
                else 0)) = qFun (gapVec x i)
            rw [hgoal_rw, hM_ik, hM_ii, hM_ik2]
            have hxk : x k = x i + gapVec x k := gapVec_succ x hsup
            have hxk2 : x k2 = x i - gapVec x i := by
              have := gapVec_succ x (i := k2) (j := i) (by dsimp [k2]; omega); linarith
            have hz1 := trig_three_term_sin_zero (x i) (x i) (gapVec x i) (gapVec x k) (hsin_ne i) (hsin_ne k)
            have hz2 := trig_three_term_sin_zero (x k2) (x i) (gapVec x i) (gapVec x k) (hsin_ne i) (hsin_ne k)
            have hz3 := trig_three_term_sin_zero (prevNode x k2) (x i) (gapVec x i) (gapVec x k) (hsin_ne i) (hsin_ne k)
            rw [← hxk, ← hxk2] at hz1 hz2 hz3
            have hsin_k2 : Real.sin (x i - x k2) = Real.sin (gapVec x i) := by rw [hxk2]; congr 1; ring
            have hsin_pk2 : Real.sin (prevNode x k2 - x k2) = -Real.sin (gapVec x k2) := by
              have : prevNode x k2 - x k2 = -gapVec x k2 := by unfold gapVec; ring
              rw [this, Real.sin_neg]
            have hcomb : ((Real.sin (x i - x k2) * (1 / Real.sin (gapVec x i)) +
                  Real.sin (x i - x i) * (-(Real.cos (gapVec x i) / Real.sin (gapVec x i) + Real.cos (gapVec x k) / Real.sin (gapVec x k))) +
                  Real.sin (x i - x k) * (1 / Real.sin (gapVec x k))) -
                (Real.sin (x k2 - x k2) * (1 / Real.sin (gapVec x i)) +
                  Real.sin (x k2 - x i) * (-(Real.cos (gapVec x i) / Real.sin (gapVec x i) + Real.cos (gapVec x k) / Real.sin (gapVec x k))) +
                  Real.sin (x k2 - x k) * (1 / Real.sin (gapVec x k)))) / gapVec x i -
              ((Real.sin (x k2 - x k2) * (1 / Real.sin (gapVec x i)) +
                  Real.sin (x k2 - x i) * (-(Real.cos (gapVec x i) / Real.sin (gapVec x i) + Real.cos (gapVec x k) / Real.sin (gapVec x k))) +
                  Real.sin (x k2 - x k) * (1 / Real.sin (gapVec x k))) -
                (Real.sin (prevNode x k2 - x k2) * (1 / Real.sin (gapVec x i)) +
                  Real.sin (prevNode x k2 - x i) * (-(Real.cos (gapVec x i) / Real.sin (gapVec x i) + Real.cos (gapVec x k) / Real.sin (gapVec x k))) +
                  Real.sin (prevNode x k2 - x k) * (1 / Real.sin (gapVec x k)))) / gapVec x k2 = 0 := by
              rw [hz1, hz2, hz3]; ring
            simp only [sub_self, Real.sin_zero, hsin_k2, hsin_pk2] at hcomb ⊢
            unfold qFun
            field_simp [hgap_ne i, hgap_ne k2, hsin_ne i, hsin_ne k] at hcomb ⊢
            linarith
          · -- k = 1, i = 0
            have hi0 : ¬ (0 < i.val) := by omega
            have hgoal_rw :
                (lowerBanded (gapVec x) * deltaMat x) i k * (1 / Real.sin (gapVec x k)) +
                ((lowerBanded (gapVec x) * deltaMat x) i k1 *
                  -(Real.cos (gapVec x k1) / Real.sin (gapVec x k1) + Real.cos (gapVec x k) / Real.sin (gapVec x k)) +
                (if hk2' : 1 < k.val then
                  (lowerBanded (gapVec x) * deltaMat x) i ⟨k.val - 2, by omega⟩ * (1 / Real.sin (gapVec x k1))
                else 0)) =
                (lowerBanded (gapVec x) * deltaMat x) i k * (1 / Real.sin (gapVec x k)) +
                (lowerBanded (gapVec x) * deltaMat x) i i *
                  -(Real.cos (gapVec x i) / Real.sin (gapVec x i) + Real.cos (gapVec x k) / Real.sin (gapVec x k)) := by
              simp [hk2, hk1_eq]
            change (lowerBanded (gapVec x) * deltaMat x) i k * (1 / Real.sin (gapVec x k)) +
                ((lowerBanded (gapVec x) * deltaMat x) i k1 *
                  -(Real.cos (gapVec x k1) / Real.sin (gapVec x k1) + Real.cos (gapVec x k) / Real.sin (gapVec x k)) +
                (if hk2' : 1 < k.val then
                  (lowerBanded (gapVec x) * deltaMat x) i ⟨k.val - 2, by omega⟩ * (1 / Real.sin (gapVec x k1))
                else 0)) = qFun (gapVec x i)
            rw [hgoal_rw]
            rw [LDelta_eq_upper hgap_ne (show i ≤ k by show i.val ≤ k.val; omega),
              LDelta_eq_upper hgap_ne le_rfl]
            simp only [hi0, ↓reduceDIte, sub_self, Real.sin_zero, zero_add]
            have hxi : x i = gapVec x i := by unfold gapVec prevNode; simp [hi0]
            have hxk : x k = gapVec x i + gapVec x k := by
              have := gapVec_succ x hsup; linarith
            rw [hxi, hxk]
            have hdiff : gapVec x i - (gapVec x i + gapVec x k) = -gapVec x k := by ring
            rw [hdiff, Real.sin_neg, Real.cos_add, Real.sin_add]
            have hsc := Real.sin_sq_add_cos_sq (gapVec x i)
            unfold qFun
            field_simp [hgap_ne i, hsin_ne i, hsin_ne k]
            have halg : (-((Real.cos (gapVec x i) * Real.cos (gapVec x k) - Real.sin (gapVec x i) * Real.sin (gapVec x k)) * gapVec x i) +
                  (-Real.sin (gapVec x k) + (Real.sin (gapVec x i) * Real.cos (gapVec x k) + Real.cos (gapVec x i) * Real.sin (gapVec x k)))) *
                  Real.sin (gapVec x i) +
                (-(Real.cos (gapVec x i) * gapVec x i) + Real.sin (gapVec x i)) *
                  (-(Real.cos (gapVec x i) * Real.sin (gapVec x k) + Real.sin (gapVec x i) * Real.cos (gapVec x k))) -
                (gapVec x i - Real.sin (gapVec x i)) * Real.sin (gapVec x k) =
                gapVec x i * Real.sin (gapVec x k) * (Real.sin (gapVec x i) ^ 2 + Real.cos (gapVec x i) ^ 2 - 1) := by
              ring
            rw [show Real.sin (gapVec x i) ^ 2 + Real.cos (gapVec x i) ^ 2 - 1 = 0 by linarith,
              mul_zero] at halg
            linarith
        · -- Case 5: i + 2 ≤ k (so k ≥ 2 and all 3 entries j = k, k-1, k-2 satisfy i ≤ j)
          have hlt2 : i.val + 2 ≤ k.val := by
            have hne' : i.val ≠ k.val := fun e => heq (Fin.ext e)
            omega
          have h2 : k.val + 1 ≠ i.val := by omega
          simp only [heq, hsup, h2, ↓reduceIte]
          have hk1 : 0 < k.val := by omega
          have hk2 : 1 < k.val := by omega
          simp only [hk1, hk2, ↓reduceDIte]
          let k1 : Fin n := ⟨k.val - 1, Nat.lt_trans (Nat.sub_lt hk1 Nat.one_pos) k.isLt⟩
          let k2 : Fin n := ⟨k.val - 2, by omega⟩
          have hik : i ≤ k := by show i.val ≤ k.val; omega
          have hik1 : i ≤ k1 := by show i.val ≤ k1.val; dsimp [k1]; omega
          have hik2 : i ≤ k2 := by show i.val ≤ k2.val; dsimp [k2]; omega
          have hxk : x k = x k1 + gapVec x k := gapVec_succ x (by dsimp [k1]; omega)
          have hxk2 : x k2 = x k1 - gapVec x k1 := by
            have := gapVec_succ x (i := k2) (j := k1) (by dsimp [k1, k2]; omega); linarith
          rw [LDelta_eq_upper hgap_ne hik, LDelta_eq_upper hgap_ne hik1, LDelta_eq_upper hgap_ne hik2]
          by_cases hi : 0 < i.val
          · simp only [hi, ↓reduceDIte]
            let i1 : Fin n := ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt hi Nat.one_pos) i.isLt⟩
            have hz1 := trig_three_term_sin_zero (x i) (x k1) (gapVec x k1) (gapVec x k) (hsin_ne k1) (hsin_ne k)
            have hz2 := trig_three_term_sin_zero (x i1) (x k1) (gapVec x k1) (gapVec x k) (hsin_ne k1) (hsin_ne k)
            have hz3 := trig_three_term_sin_zero (prevNode x i1) (x k1) (gapVec x k1) (gapVec x k) (hsin_ne k1) (hsin_ne k)
            rw [← hxk, ← hxk2] at hz1 hz2 hz3
            have : (Real.sin (x i - x k) - Real.sin (x i1 - x k)) / gapVec x i * (1 / Real.sin (gapVec x k)) +
                (Real.sin (x i - x k1) - Real.sin (x i1 - x k1)) / gapVec x i *
                  (-(Real.cos (gapVec x k1) / Real.sin (gapVec x k1) + Real.cos (gapVec x k) / Real.sin (gapVec x k))) +
                (Real.sin (x i - x k2) - Real.sin (x i1 - x k2)) / gapVec x i * (1 / Real.sin (gapVec x k1)) =
                (hz1.symm.trans rfl |> fun _ => (0 : ℝ)) := by
              calc _ = ((Real.sin (x i - x k2) * (1 / Real.sin (gapVec x k1)) +
                    Real.sin (x i - x k1) * (-(Real.cos (gapVec x k1) / Real.sin (gapVec x k1) + Real.cos (gapVec x k) / Real.sin (gapVec x k))) +
                    Real.sin (x i - x k) * (1 / Real.sin (gapVec x k))) -
                  (Real.sin (x i1 - x k2) * (1 / Real.sin (gapVec x k1)) +
                    Real.sin (x i1 - x k1) * (-(Real.cos (gapVec x k1) / Real.sin (gapVec x k1) + Real.cos (gapVec x k) / Real.sin (gapVec x k))) +
                    Real.sin (x i1 - x k) * (1 / Real.sin (gapVec x k)))) / gapVec x i := by ring
                _ = (0 - 0) / gapVec x i := by rw [hz1, hz2]
                _ = 0 := by ring
            have hpart2 : (Real.sin (x i1 - x k) - Real.sin (prevNode x i1 - x k)) / gapVec x i1 * (1 / Real.sin (gapVec x k)) +
                (Real.sin (x i1 - x k1) - Real.sin (prevNode x i1 - x k1)) / gapVec x i1 *
                  (-(Real.cos (gapVec x k1) / Real.sin (gapVec x k1) + Real.cos (gapVec x k) / Real.sin (gapVec x k))) +
                (Real.sin (x i1 - x k2) - Real.sin (prevNode x i1 - x k2)) / gapVec x i1 * (1 / Real.sin (gapVec x k1)) = 0 := by
              calc _ = ((Real.sin (x i1 - x k2) * (1 / Real.sin (gapVec x k1)) +
                    Real.sin (x i1 - x k1) * (-(Real.cos (gapVec x k1) / Real.sin (gapVec x k1) + Real.cos (gapVec x k) / Real.sin (gapVec x k))) +
                    Real.sin (x i1 - x k) * (1 / Real.sin (gapVec x k))) -
                  (Real.sin (prevNode x i1 - x k2) * (1 / Real.sin (gapVec x k1)) +
                    Real.sin (prevNode x i1 - x k1) * (-(Real.cos (gapVec x k1) / Real.sin (gapVec x k1) + Real.cos (gapVec x k) / Real.sin (gapVec x k))) +
                    Real.sin (prevNode x i1 - x k) * (1 / Real.sin (gapVec x k)))) / gapVec x i1 := by ring
                _ = (0 - 0) / gapVec x i1 := by rw [hz2, hz3]
                _ = 0 := by ring
            linarith
          · simp only [hi, ↓reduceDIte]
            have hz1 := trig_three_term_sin_zero (x i) (x k1) (gapVec x k1) (gapVec x k) (hsin_ne k1) (hsin_ne k)
            have hz0 := trig_three_term_sin_zero 0 (x k1) (gapVec x k1) (gapVec x k) (hsin_ne k1) (hsin_ne k)
            have hzc := trig_three_term_cos_zero (x k1) (gapVec x k1) (gapVec x k) (hsin_ne k1) (hsin_ne k)
            rw [← hxk, ← hxk2] at hz1 hz0 hzc
            simp only [zero_sub, Real.sin_neg] at hz0
            calc (-Real.cos (x k) + (Real.sin (x i - x k) + Real.sin (x k)) / gapVec x i) * (1 / Real.sin (gapVec x k)) +
                  ((-Real.cos (x k1) + (Real.sin (x i - x k1) + Real.sin (x k1)) / gapVec x i) *
                    (-(Real.cos (gapVec x k1) / Real.sin (gapVec x k1) + Real.cos (gapVec x k) / Real.sin (gapVec x k))) +
                  (-Real.cos (x k2) + (Real.sin (x i - x k2) + Real.sin (x k2)) / gapVec x i) * (1 / Real.sin (gapVec x k1)))
                = -(Real.cos (x k2) * (1 / Real.sin (gapVec x k1)) +
                    Real.cos (x k1) * (-(Real.cos (gapVec x k1) / Real.sin (gapVec x k1) + Real.cos (gapVec x k) / Real.sin (gapVec x k))) +
                    Real.cos (x k) * (1 / Real.sin (gapVec x k))) +
                  ((Real.sin (x i - x k2) * (1 / Real.sin (gapVec x k1)) +
                    Real.sin (x i - x k1) * (-(Real.cos (gapVec x k1) / Real.sin (gapVec x k1) + Real.cos (gapVec x k) / Real.sin (gapVec x k))) +
                    Real.sin (x i - x k) * (1 / Real.sin (gapVec x k))) -
                  (-Real.sin (x k2) * (1 / Real.sin (gapVec x k1)) +
                    -Real.sin (x k1) * (-(Real.cos (gapVec x k1) / Real.sin (gapVec x k1) + Real.cos (gapVec x k) / Real.sin (gapVec x k))) +
                    -Real.sin (x k) * (1 / Real.sin (gapVec x k)))) / gapVec x i := by ring
              _ = -0 + (0 - 0) / gapVec x i := by rw [hzc, hz1, hz0]
              _ = 0 := by ring

lemma det_lowerBanded {n : ℕ} (h : Fin n → ℝ) :
    (lowerBanded h).det = ∏ j : Fin n, (1 / h j) := by
  have htri : (lowerBanded h).BlockTriangular (fun i : Fin n => OrderDual.toDual i) := by
    intro i j hij
    have hlt : i.val < j.val := hij
    unfold lowerBanded
    simp only [Matrix.of_apply]
    have h1 : i ≠ j := by intro e; subst e; omega
    have h2 : j.val + 1 ≠ i.val := by omega
    have h3 : j.val + 2 ≠ i.val := by omega
    simp [h1, h2, h3]
  rw [Matrix.det_of_isLowerTriangular (lowerBanded h) (fun i j hij => htri hij)]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold lowerBanded; simp

lemma det_upperBanded {n : ℕ} (h : Fin n → ℝ) :
    (upperBanded h).det = ∏ j : Fin n, (1 / Real.sin (h j)) := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_congr rfl fun j _ => ?_
    unfold upperBanded; simp
  · intro i j hij
    have hlt : j.val < i.val := hij
    unfold upperBanded
    simp only [Matrix.of_apply]
    have h1 : i ≠ j := by intro e; subst e; omega
    have h2 : i.val + 1 ≠ j.val := by omega
    have h3 : i.val + 2 ≠ j.val := by omega
    simp [h1, h2, h3]

lemma gapVec_prefix {n k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) (i : Fin k) :
    gapVec (fun j : Fin k => x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) i =
      gapVec x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ := by
  unfold gapVec prevNode
  split_ifs <;> rfl

/-- **Part 1a (`T1a`): Exact Banded Factorization and Leading Principal Minors.** -/
theorem part1_banded_factorization_and_minors {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ)
    (hpos : 0 < x ⟨0, hn⟩) (hmono : StrictMono x)
    (hnp : ∀ j : Fin n, ∀ k : ℕ, 1 ≤ k → gapVec x j ≠ (k : ℝ) * Real.pi) :
    lowerBanded (gapVec x) * deltaMat x * upperBanded (gapVec x) = tridiagT (gapVec x) ∧
      ∀ k : ℕ, 1 ≤ k → (hk : k ≤ n) →
        (deltaMat (fun i : Fin k => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)).det =
          (∏ j : Fin k, gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ *
            Real.sin (gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)) *
            (tridiagT (fun j : Fin k => gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)).det := by
  refine ⟨banded_factorization_eq hn x hpos hmono hnp, fun k hk1 hk => ?_⟩
  let xk : Fin k → ℝ := fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩
  have hpos_k : 0 < xk ⟨0, hk1⟩ := hpos
  have hmono_k : StrictMono xk := fun a b hab => hmono hab
  have hgap_eq : gapVec xk = fun j : Fin k => gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ :=
    funext fun j => gapVec_prefix hk x j
  have hnp_k : ∀ j : Fin k, ∀ m : ℕ, 1 ≤ m → gapVec xk j ≠ (m : ℝ) * Real.pi := by
    intro j m hm
    rw [hgap_eq]
    exact hnp ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ m hm
  have hfac := banded_factorization_eq hk1 xk hpos_k hmono_k hnp_k
  have hdet := congrArg Matrix.det hfac
  rw [Matrix.det_mul, Matrix.det_mul, det_lowerBanded, det_upperBanded, hgap_eq] at hdet
  have hprod_ne : (∏ j : Fin k, gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ *
      Real.sin (gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    have hp := gapVec_pos hn hpos hmono ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩
    have hs := sin_ne_zero_of_ne_nat_mul_pi hp (hnp ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)
    exact mul_ne_zero (ne_of_gt hp) hs
  have hinv_prod : (∏ j : Fin k, (1 / gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)) *
      (∏ j : Fin k, (1 / Real.sin (gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩))) =
      (∏ j : Fin k, gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ *
        Real.sin (gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩))⁻¹ := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ => by ring
  have hdet' : (∏ j : Fin k, gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ *
        Real.sin (gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩))⁻¹ *
      (deltaMat xk).det =
      (tridiagT (fun j : Fin k => gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)).det := by
    calc (∏ j : Fin k, gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ *
            Real.sin (gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩))⁻¹ * (deltaMat xk).det
        = (∏ j : Fin k, (1 / gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)) *
            (deltaMat xk).det *
            (∏ j : Fin k, (1 / Real.sin (gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩))) := by
          rw [← hinv_prod]; ring
      _ = (tridiagT (fun j : Fin k => gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)).det := hdet
  calc (deltaMat xk).det
      = (∏ j : Fin k, gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ *
          Real.sin (gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)) *
        ((∏ j : Fin k, gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ *
          Real.sin (gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩))⁻¹ *
          (deltaMat xk).det) := by rw [← mul_assoc, mul_inv_cancel₀ hprod_ne, one_mul]
    _ = (∏ j : Fin k, gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ *
          Real.sin (gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)) *
        (tridiagT (fun j : Fin k => gapVec x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)).det := by
      rw [hdet']

end FollowerLoadColumn
