/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FollowerLoadColumn.Defs
public import FollowerLoadColumn.G0
public import FollowerLoadColumn.Part1Banded
public import FollowerLoadColumn.Roots
public import FollowerLoadColumn.Spectral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

/-!
# Part 2: Box Positivity, Cleared-Denominator Identities, Hierarchical Lower Bound, and Non-Attainment at `α*`

Proves:
1. Strict positivity `det Δ(prefixSum h) > 0` on `(0, κ₀) × (0, π)^(n - 1)` via Schur-free
   row-0 expansion of `tridiagT h` and positive definiteness of the modified trailing block
   `R` (the trailing `(m + 1) × (m + 1)` principal submatrix minus `p(h 0) e₀ e₀ᵀ`).
2. Global cleared-denominator trigonometric determinant identities for `n = 2` and `n = 3`.
3. Exact attainment `κ_crit = κ₀` for `n = 1` and the fixed-site hierarchical sequence
   converging to `κ₀ + (n - 1)π` for `n ≥ 2`.
4. Exact arithmetic-progression determinant `det Δ(a, a + π, …, a + (m - 1)π) = π^(m - 1) Δ₁(a)`
   and strict interior non-attainment at `α*` for all `n ≥ 2`.
-/

@[expose] public section

namespace FollowerLoadColumn

open Matrix

/-! ### Prefix-sum and gap-vector helpers -/

lemma prefixSum_zero {n : ℕ} (hn : 1 ≤ n) (h : Fin n → ℝ) :
    prefixSum h ⟨0, hn⟩ = h ⟨0, hn⟩ := by
  unfold prefixSum
  have hset : Finset.univ.filter (fun j : Fin n => j ≤ ⟨0, hn⟩) = {⟨0, hn⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      apply Fin.ext
      have : j.val ≤ 0 := hj
      change j.val = 0
      omega
    · intro hj; subst hj; exact le_rfl
  rw [hset, Finset.sum_singleton]

lemma prefixSum_succ {n : ℕ} (h : Fin n → ℝ) {k : ℕ} (hk : k + 1 < n) :
    prefixSum h ⟨k + 1, hk⟩ = prefixSum h ⟨k, Nat.lt_of_succ_lt hk⟩ + h ⟨k + 1, hk⟩ := by
  unfold prefixSum
  have hset : Finset.univ.filter (fun j : Fin n => j ≤ ⟨k + 1, hk⟩) =
      insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun j : Fin n => j ≤ ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hj
      have hjv : j.val ≤ k + 1 := hj
      by_cases hEq : j.val = k + 1
      · left; exact Fin.ext hEq
      · right; show j.val ≤ k; omega
    · rintro (rfl | hj)
      · exact le_rfl
      · show j.val ≤ k + 1; have : j.val ≤ k := hj; omega
  have hnotmem : (⟨k + 1, hk⟩ : Fin n) ∉
      Finset.univ.filter (fun j : Fin n => j ≤ ⟨k, Nat.lt_of_succ_lt hk⟩) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hle
    have : k + 1 ≤ k := hle
    omega
  rw [hset, Finset.sum_insert hnotmem, add_comm]

lemma gapVec_prefixSum {n : ℕ} (h : Fin n → ℝ) (i : Fin n) :
    gapVec (prefixSum h) i = h i := by
  rcases i with ⟨iv, hiv⟩
  cases iv with
  | zero =>
    unfold gapVec prevNode
    simp only [lt_self_iff_false, ↓reduceDIte, sub_zero]
    exact prefixSum_zero hiv h
  | succ k =>
    unfold gapVec prevNode
    simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
    rw [prefixSum_succ h hiv]
    ring

lemma prefixSum_strictMono {n : ℕ} {h : Fin n → ℝ} (hpos : ∀ i, 0 < h i) :
    StrictMono (prefixSum h) := by
  intro i j hij
  unfold prefixSum
  have hsub : Finset.univ.filter (fun k : Fin n => k ≤ i) ⊂
      Finset.univ.filter (fun k : Fin n => k ≤ j) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨j, ?_, ?_⟩
      · simp
      · simp [not_le_of_gt hij]
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact le_trans hk (le_of_lt hij)
  exact Finset.sum_lt_sum_of_subset hsub.subset (by simp) (by simp [not_le_of_gt hij]) (hpos j)
    (fun k _ _ => le_of_lt (hpos k))

lemma prefixSum_eq_self_of_gapVec {n : ℕ} (x : Fin n → ℝ) :
    prefixSum (gapVec x) = x := by
  funext i
  induction hval : i.val generalizing i with
  | zero =>
    have hi0 : i = ⟨0, by omega⟩ := Fin.ext hval
    rw [hi0, prefixSum_zero]
    unfold gapVec prevNode
    simp
  | succ k ih =>
    have hi_eq : i = ⟨k + 1, by omega⟩ := Fin.ext hval
    rw [hi_eq, prefixSum_succ]
    have hprev : prefixSum (gapVec x) ⟨k, by omega⟩ = x ⟨k, by omega⟩ :=
      ih ⟨k, by omega⟩ rfl
    rw [hprev]
    have hgap : gapVec x ⟨k + 1, by omega⟩ = x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩ := by
      unfold gapVec prevNode
      simp
    rw [hgap]
    ring

/-! ### Step 2.1: Trailing block `R`, `B` and box positivity -/

/-- Modified trailing `(m + 1) × (m + 1)` symmetric block `R` of `tridiagT h`,
obtained by subtracting `pFun (h 0) e₀ e₀ᵀ` from the trailing principal submatrix (independent of `h 0`). -/
noncomputable def blockR {m : ℕ} (h : Fin (m + 2) → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then pFun (h 1)
    else tridiagT h i.succ j.succ

/-- Trailing `m × m` principal submatrix `B` of `blockR h`. -/
noncomputable def blockB {m : ℕ} (h : Fin (m + 2) → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (blockR h).submatrix Fin.succ Fin.succ

lemma tridiagT_symm {n : ℕ} (h : Fin n → ℝ) (i j : Fin n) :
    tridiagT h i j = tridiagT h j i := by
  unfold tridiagT
  simp only [Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    by_cases h1 : i.val + 1 = j.val
    · have h2 : j.val + 1 ≠ i.val := by omega
      simp [h1, h2]
    · by_cases h2 : j.val + 1 = i.val
      · simp [h1, h2]
      · simp [h1, h2]

lemma blockR_isHermitian {m : ℕ} (h : Fin (m + 2) → ℝ) : (blockR h).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, blockR, Matrix.of_apply]
  by_cases h0 : j = 0 ∧ i = 0
  · obtain ⟨rfl, rfl⟩ := h0; simp
  · have h0' : ¬(i = 0 ∧ j = 0) := fun ⟨hi, hj⟩ => h0 ⟨hj, hi⟩
    simp only [h0, h0', ↓reduceIte]
    exact tridiagT_symm h j.succ i.succ

lemma blockR_eq_explicit {m : ℕ} (h : Fin (m + 2) → ℝ) (i j : Fin (m + 1)) :
    blockR h i j =
      if i = j then
        (if _hi : 0 < i.val then pFun (h ⟨i.val, by omega⟩) else 0) + pFun (h i.succ)
      else if i.val + 1 = j.val then qFun (h i.succ)
      else if j.val + 1 = i.val then qFun (h j.succ)
      else 0 := by
  unfold blockR tridiagT
  simp only [Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : i = 0
    · subst hi0; simp
    · have hipos : 0 < i.val := Nat.pos_of_ne_zero (fun e => hi0 (Fin.ext e))
      have hnot0 : ¬(i = 0 ∧ i = 0) := fun h' => hi0 h'.1
      have hsucc : 0 < i.succ.val := by simp
      simp only [hnot0, ↓reduceIte, hipos, ↓reduceDIte, hsucc]
      have hprev : (⟨i.succ.val - 1, by omega⟩ : Fin (m + 2)) = ⟨i.val, by omega⟩ := Fin.ext (by simp)
      rw [hprev]
  · have hnot0 : ¬(i = 0 ∧ j = 0) := fun ⟨hi, hj⟩ => hij (hi.trans hj.symm)
    have hsucc_ne : i.succ ≠ j.succ := fun e => hij (Fin.succ_injective _ e)
    simp only [hnot0, hij, hsucc_ne, ↓reduceIte, Fin.val_succ, Nat.add_right_cancel_iff]

lemma blockR_quadForm {m : ℕ} (h : Fin (m + 2) → ℝ) (v : Fin (m + 1) → ℝ) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), v i * blockR h i j * v j) =
      (∑ k : Fin m,
        (pFun (h k.castSucc.succ) * v k.castSucc ^ 2 +
          2 * qFun (h k.castSucc.succ) * v k.castSucc * v k.succ +
          pFun (h k.castSucc.succ) * v k.succ ^ 2)) +
        pFun (h (Fin.last (m + 1))) * v (Fin.last m) ^ 2 := by
  -- Split the double sum into diagonal (i = j), superdiagonal (i + 1 = j), and subdiagonal (j + 1 = i)
  have hrow : ∀ i : Fin (m + 1),
      (∑ j : Fin (m + 1), v i * blockR h i j * v j) =
        v i * blockR h i i * v i +
        (if hi : i.val + 1 < m + 1 then
          v i * qFun (h i.succ) * v ⟨i.val + 1, hi⟩
        else 0) +
        (if hi : 0 < i.val then
          v i * qFun (h ⟨i.val, by omega⟩) * v ⟨i.val - 1, by omega⟩
        else 0) := by
    intro i
    have hdiag : ∀ j : Fin (m + 1),
        v i * blockR h i j * v j =
          (if j = i then v i * blockR h i i * v i else 0) +
          (if hj : i.val + 1 = j.val then v i * qFun (h i.succ) * v j else 0) +
          (if hj : j.val + 1 = i.val then v i * qFun (h j.succ) * v j else 0) := by
      intro j
      by_cases hij : i = j
      · subst hij
        have h1 : i.val + 1 ≠ i.val := by omega
        simp only [↓reduceIte, h1, ↓reduceDIte, add_zero]
      · rw [blockR_eq_explicit]
        split_ifs <;> first | omega | ring
    rw [Finset.sum_congr rfl fun j _ => hdiag j]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · simp
      · split_ifs with hi
        · rw [Finset.sum_eq_single (⟨i.val + 1, hi⟩ : Fin (m + 1))]
          · simp
          · intro j _ hne
            have hne' : i.val + 1 ≠ j.val := fun e => hne (Fin.ext e.symm)
            simp [hne']
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · refine Finset.sum_eq_zero fun j _ => ?_
          have hne : i.val + 1 ≠ j.val := by omega
          simp [hne]
    · split_ifs with hi
      · rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin (m + 1))]
        · have h1 : i.val - 1 + 1 = i.val := by omega
          have hsucc : (⟨i.val - 1, by omega⟩ : Fin (m + 1)).succ = ⟨i.val, by omega⟩ := by
            apply Fin.ext; simp [h1]
          simp [h1, hsucc]
        · intro j _ hne
          have hne' : j.val + 1 ≠ i.val := fun e => hne (Fin.ext (by dsimp; omega))
          simp [hne']
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · refine Finset.sum_eq_zero fun j _ => ?_
        have hne : j.val + 1 ≠ i.val := by omega
        simp [hne]
  simp_rw [hrow, Finset.sum_add_distrib]
  -- Evaluate the three sums over Fin (m + 1)
  have hsum_diag : (∑ i : Fin (m + 1), v i * blockR h i i * v i) =
      (∑ k : Fin m, pFun (h k.castSucc.succ) * v k.castSucc ^ 2) +
      (∑ k : Fin m, pFun (h k.castSucc.succ) * v k.succ ^ 2) +
      pFun (h (Fin.last (m + 1))) * v (Fin.last m) ^ 2 := by
    have hsplit : ∀ i : Fin (m + 1),
        v i * blockR h i i * v i =
          (if hi : 0 < i.val then pFun (h ⟨i.val, by omega⟩) * v i ^ 2 else 0) +
          pFun (h i.succ) * v i ^ 2 := by
      intro i
      rw [blockR_eq_explicit]
      simp only [↓reduceIte]
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin (m + 1), if hi : 0 < i.val then pFun (h ⟨i.val, by omega⟩) * v i ^ 2 else 0) =
        ∑ k : Fin m, pFun (h k.castSucc.succ) * v k.succ ^ 2 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hkpos : 0 < k.succ.val := by simp
      simp only [hkpos, ↓reduceDIte]
      have heq : (⟨k.succ.val, by omega⟩ : Fin (m + 2)) = k.castSucc.succ := Fin.ext (by simp)
      rw [heq]
    have h2 : (∑ i : Fin (m + 1), pFun (h i.succ) * v i ^ 2) =
        (∑ k : Fin m, pFun (h k.castSucc.succ) * v k.castSucc ^ 2) +
        pFun (h (Fin.last (m + 1))) * v (Fin.last m) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [h1, h2]; ring
  have hsum_sup : (∑ i : Fin (m + 1), if hi : i.val + 1 < m + 1 then
        v i * qFun (h i.succ) * v ⟨i.val + 1, hi⟩ else 0) =
      ∑ k : Fin m, qFun (h k.castSucc.succ) * v k.castSucc * v k.succ := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬((Fin.last m).val + 1 < m + 1) := by simp
    simp only [hlast, ↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : k.castSucc.val + 1 < m + 1 := by simp
    simp only [hk, ↓reduceDIte]
    have hsucc : (⟨k.castSucc.val + 1, hk⟩ : Fin (m + 1)) = k.succ := by apply Fin.ext; simp
    rw [hsucc]; ring
  have hsum_sub : (∑ i : Fin (m + 1), if hi : 0 < i.val then
        v i * qFun (h ⟨i.val, by omega⟩) * v ⟨i.val - 1, by omega⟩ else 0) =
      ∑ k : Fin m, qFun (h k.castSucc.succ) * v k.castSucc * v k.succ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : 0 < k.succ.val := by simp
    simp only [hk, ↓reduceDIte]
    have h1 : (⟨k.succ.val, by omega⟩ : Fin (m + 2)) = k.castSucc.succ := by apply Fin.ext; simp
    have h2 : (⟨k.succ.val - 1, by omega⟩ : Fin (m + 1)) = k.castSucc := by apply Fin.ext; simp
    rw [h1, h2]; ring
  rw [hsum_diag, hsum_sup, hsum_sub]
  have h2 : (∑ k : Fin m, 2 * qFun (h k.castSucc.succ) * v k.castSucc * v k.succ) =
      2 * ∑ k : Fin m, qFun (h k.castSucc.succ) * v k.castSucc * v k.succ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h2]; ring

lemma blockR_posDef {m : ℕ} {h : Fin (m + 2) → ℝ}
    (hrest : ∀ i : Fin (m + 2), 0 < i.val → 0 < h i ∧ h i < Real.pi) :
    (blockR h).PosDef := by
  refine ⟨blockR_isHermitian h, fun c hc => ?_⟩
  have hsum_eq : (c.sum fun i xi => c.sum fun j xj => star xi * blockR h i j * xj) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), c i * blockR h i j * c j := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun j _ => by simp [star_trivial]
  rw [hsum_eq, blockR_quadForm]
  have hblock_nn : ∀ k : Fin m,
      0 ≤ pFun (h k.castSucc.succ) * c k.castSucc ^ 2 +
          2 * qFun (h k.castSucc.succ) * c k.castSucc * c k.succ +
          pFun (h k.castSucc.succ) * c k.succ ^ 2 := by
    intro k
    obtain ⟨h0, hpi⟩ := hrest k.castSucc.succ (by simp)
    have hpq1 := pFun_add_qFun_pos_of_Ioo_zero_pi h0 hpi
    have hpq2 := pFun_sub_qFun_pos_of_Ioo_zero_pi h0 hpi
    have hid : pFun (h k.castSucc.succ) * c k.castSucc ^ 2 +
        2 * qFun (h k.castSucc.succ) * c k.castSucc * c k.succ +
        pFun (h k.castSucc.succ) * c k.succ ^ 2 =
        (pFun (h k.castSucc.succ) + qFun (h k.castSucc.succ)) / 2 * (c k.castSucc + c k.succ) ^ 2 +
        (pFun (h k.castSucc.succ) - qFun (h k.castSucc.succ)) / 2 * (c k.castSucc - c k.succ) ^ 2 := by
      ring
    rw [hid]
    positivity
  have hlast_pos : 0 < pFun (h (Fin.last (m + 1))) := by
    obtain ⟨h0, hpi⟩ := hrest (Fin.last (m + 1)) (by simp)
    exact pFun_pos_of_Ioo_zero_pi h0 hpi
  have hlast_nn : 0 ≤ pFun (h (Fin.last (m + 1))) * c (Fin.last m) ^ 2 := by positivity
  have hsum_nn : 0 ≤ ∑ k : Fin m,
      (pFun (h k.castSucc.succ) * c k.castSucc ^ 2 +
        2 * qFun (h k.castSucc.succ) * c k.castSucc * c k.succ +
        pFun (h k.castSucc.succ) * c k.succ ^ 2) :=
    Finset.sum_nonneg (fun k _ => hblock_nn k)
  by_contra hle
  push Not at hle
  have hzero_sum : (∑ k : Fin m,
      (pFun (h k.castSucc.succ) * c k.castSucc ^ 2 +
        2 * qFun (h k.castSucc.succ) * c k.castSucc * c k.succ +
        pFun (h k.castSucc.succ) * c k.succ ^ 2)) = 0 := by linarith
  have hzero_last : pFun (h (Fin.last (m + 1))) * c (Fin.last m) ^ 2 = 0 := by linarith
  have hc_last : c (Fin.last m) = 0 := by
    have hsq : c (Fin.last m) ^ 2 = 0 := (mul_eq_zero.mp hzero_last).resolve_left (ne_of_gt hlast_pos)
    exact sq_eq_zero_iff.mp hsq
  have hterm_zero : ∀ k : Fin m,
      pFun (h k.castSucc.succ) * c k.castSucc ^ 2 +
        2 * qFun (h k.castSucc.succ) * c k.castSucc * c k.succ +
        pFun (h k.castSucc.succ) * c k.succ ^ 2 = 0 := fun k =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hblock_nn j)).mp hzero_sum k (Finset.mem_univ k)
  -- Downward induction shows every coordinate of c is 0
  have hback : ∀ d : ℕ, (hd : d ≤ m) → c ⟨m - d, by omega⟩ = 0 := by
    intro d
    induction d with
    | zero =>
      intro _
      have heq : (⟨m - 0, by omega⟩ : Fin (m + 1)) = Fin.last m := by apply Fin.ext; simp
      rw [heq]; exact hc_last
    | succ d ih =>
      intro hd
      have hk_lt : m - (d + 1) < m := by omega
      let k : Fin m := ⟨m - (d + 1), hk_lt⟩
      have hk_succ : k.succ = ⟨m - d, by omega⟩ := by apply Fin.ext; dsimp [k]; omega
      have hcs : c k.succ = 0 := by rw [hk_succ]; exact ih (by omega)
      have hz := hterm_zero k
      rw [hcs] at hz
      obtain ⟨h0, hpi⟩ := hrest k.castSucc.succ (by simp)
      have hp_pos : 0 < pFun (h k.castSucc.succ) := pFun_pos_of_Ioo_zero_pi h0 hpi
      have hsq : pFun (h k.castSucc.succ) * c k.castSucc ^ 2 = 0 := by linarith
      have hc0 : c k.castSucc = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left (ne_of_gt hp_pos))
      have heq : k.castSucc = ⟨m - (d + 1), by omega⟩ := by apply Fin.ext; simp [k]
      rwa [← heq]
  apply hc
  ext i
  have hi : i = ⟨m - (m - i.val), by omega⟩ := by apply Fin.ext; dsimp; omega
  rw [hi]
  exact hback (m - i.val) (by omega)

lemma blockB_posDef {m : ℕ} {h : Fin (m + 2) → ℝ}
    (hrest : ∀ i : Fin (m + 2), 0 < i.val → 0 < h i ∧ h i < Real.pi) :
    (blockB h).PosDef := by
  have hR := blockR_posDef hrest
  refine ⟨?_, fun c hc => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, blockB, Matrix.submatrix_apply]
    have := congr_fun (congr_fun hR.isHermitian i.succ) j.succ
    simpa [Matrix.conjTranspose_apply, star_trivial] using this
  · -- Lift c : Fin m →₀ ℝ to c' : Fin (m + 1) →₀ ℝ with c' 0 = 0, c' i.succ = c i
    let c' : Fin (m + 1) →₀ ℝ := Finsupp.equivFunOnFinite.symm (Fin.cons 0 c)
    have hc'_ne : c' ≠ 0 := by
      intro h0
      apply hc
      ext i
      have := congr_fun (congr_arg DFunLike.coe h0) i.succ
      simpa [c'] using this
    have hpos := hR.2 hc'_ne
    have h1 : (c'.sum fun i xi => c'.sum fun j xj => star xi * blockR h i j * xj) =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), c' i * blockR h i j * c' j := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      refine Finset.sum_congr rfl fun j _ => by simp [star_trivial]
    have h2 : (c.sum fun i xi => c.sum fun j xj => star xi * blockB h i j * xj) =
        ∑ i : Fin m, ∑ j : Fin m, c i * blockR h i.succ j.succ * c j := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      refine Finset.sum_congr rfl fun j _ => by simp [star_trivial, blockB]
    rw [h1, Fin.sum_univ_succ] at hpos
    have hc'0 : c' 0 = 0 := by simp [c']
    have hc's : ∀ i : Fin m, c' i.succ = c i := fun i => by simp [c']
    simp only [hc'0, zero_mul, Finset.sum_const_zero, zero_add] at hpos
    have h3 : (∑ x : Fin m, ∑ j : Fin (m + 1), c' x.succ * blockR h x.succ j * c' j) =
        ∑ i : Fin m, ∑ j : Fin m, c i * blockR h i.succ j.succ * c j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_succ]
      simp [hc'0, hc's]
    rw [h2, ← h3]
    exact hpos

/-- Schur-complement-free row-0 determinant expansion of `tridiagT h` for `n = m + 2`. -/
lemma det_tridiagT_succ_succ {m : ℕ} (h : Fin (m + 2) → ℝ) :
    (tridiagT h).det =
      (pFun (h 0) ^ 2 - qFun (h 0) ^ 2) * (blockB h).det + pFun (h 0) * (blockR h).det := by
  rw [Matrix.det_succ_row_zero]
  have hrow0 : ∀ j : Fin (m + 2),
      (-1 : ℝ) ^ (j : ℕ) * tridiagT h 0 j *
          ((tridiagT h).submatrix Fin.succ j.succAbove).det =
        if j = 0 then
          pFun (h 0) * ((tridiagT h).submatrix Fin.succ Fin.succ).det
        else if j = 1 then
          -qFun (h 0) * ((tridiagT h).submatrix Fin.succ (1 : Fin (m + 2)).succAbove).det
        else 0 := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      have hT00 : tridiagT h 0 0 = pFun (h 0) := by unfold tridiagT; simp
      have hsa : (0 : Fin (m + 2)).succAbove = Fin.succ := by ext k; simp [Fin.succAbove]
      simp [hT00, hsa]
    · by_cases hj1 : j = 1
      · subst hj1
        have hT01 : tridiagT h 0 1 = qFun (h 0) := by
          unfold tridiagT
          have hne : (0 : Fin (m + 2)) ≠ 1 := by intro e; exact absurd (congr_arg Fin.val e) (by simp)
          simp [hne]
        simp [hj0, hT01]
      · have hT0j : tridiagT h 0 j = 0 := by
          unfold tridiagT
          have hjv : 2 ≤ j.val := by
            have h0 : j.val ≠ 0 := fun e => hj0 (Fin.ext e)
            have h1 : j.val ≠ 1 := fun e => hj1 (Fin.ext e)
            omega
          have hne : (0 : Fin (m + 2)) ≠ j := Ne.symm hj0
          have h1 : (0 : Fin (m + 2)).val + 1 ≠ j.val := by simp; omega
          have h2 : j.val + 1 ≠ (0 : Fin (m + 2)).val := by simp
          simp only [Matrix.of_apply, hne, h1, h2, ↓reduceIte]
        simp [hj0, hj1, hT0j]
  simp_rw [hrow0]
  rw [Fin.sum_univ_succ]
  simp only [↓reduceIte, Fin.succ_ne_zero]
  rw [Fin.sum_univ_succ]
  have h10 : (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) := rfl
  have hgt1 : ∀ k : Fin m, k.succ.succ ≠ (1 : Fin (m + 2)) := by
    intro k e
    have := congr_arg Fin.val e
    simp at this
  simp only [h10, ↓reduceIte, hgt1, Finset.sum_const_zero, add_zero]
  -- Compute M0.det = R.det + pFun (h 0) * B.det
  set M0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (tridiagT h).submatrix Fin.succ Fin.succ
  have hM0_det : M0.det = (blockR h).det + pFun (h 0) * (blockB h).det := by
    rw [Matrix.det_succ_row_zero M0, Matrix.det_succ_row_zero (blockR h)]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hM0_00 : M0 0 0 = blockR h 0 0 + pFun (h 0) := by
      have h1 : M0 0 0 = pFun (h 0) + pFun (h 1) := by
        dsimp [M0, tridiagT]; simp
      have h2 : blockR h 0 0 = pFun (h 1) := by
        dsimp [blockR]
      rw [h1, h2]; ring
    have hM0_sub0 : M0.submatrix Fin.succ (0 : Fin (m + 1)).succAbove = blockB h := by
      ext i j
      have hsa : (0 : Fin (m + 1)).succAbove j = j.succ := by simp [Fin.succAbove]
      simp only [M0, blockB, blockR, Matrix.submatrix_apply, Matrix.of_apply, hsa]
      simp
    have hR_sub0 : (blockR h).submatrix Fin.succ (0 : Fin (m + 1)).succAbove = blockB h := by
      ext i j
      simp [blockB]
    have hrest_eq : ∀ k : Fin m,
        (-1 : ℝ) ^ (k.succ : ℕ) * M0 0 k.succ *
            (M0.submatrix Fin.succ k.succ.succAbove).det =
          (-1 : ℝ) ^ (k.succ : ℕ) * blockR h 0 k.succ *
            ((blockR h).submatrix Fin.succ k.succ.succAbove).det := by
      intro k
      have h0k : M0 0 k.succ = blockR h 0 k.succ := by
        simp [M0, blockR, Fin.succ_ne_zero]
      have hsub : M0.submatrix Fin.succ k.succ.succAbove =
          (blockR h).submatrix Fin.succ k.succ.succAbove := by
        ext i j
        simp [M0, blockR, Fin.succ_ne_zero]
      rw [h0k, hsub]
    simp only [Fin.val_zero, pow_zero, one_mul, hM0_00, hM0_sub0, hR_sub0]
    rw [Finset.sum_congr rfl (fun k _ => hrest_eq k)]
    ring
  -- Compute M1.det = qFun (h 0) * B.det
  set M1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    (tridiagT h).submatrix Fin.succ (1 : Fin (m + 2)).succAbove
  have hM1_det : M1.det = qFun (h 0) * (blockB h).det := by
    rw [Matrix.det_succ_column_zero M1, Fin.sum_univ_succ]
    have hsa0 : (1 : Fin (m + 2)).succAbove 0 = 0 := by
      simp [Fin.succAbove]
    have hM1_00 : M1 0 0 = qFun (h 0) := by
      dsimp [M1]; rw [hsa0]
      unfold tridiagT
      have hne : (0 : Fin (m + 1)).succ ≠ 0 := Fin.succ_ne_zero 0
      simp
    have hM1_sub0 : M1.submatrix (0 : Fin (m + 1)).succAbove Fin.succ = blockB h := by
      ext i j
      have hsa_i : (0 : Fin (m + 1)).succAbove i = i.succ := by simp [Fin.succAbove]
      have hsa_j : (1 : Fin (m + 2)).succAbove j.succ = j.succ.succ := by
        unfold Fin.succAbove
        simp
      simp only [M1, blockB, blockR, Matrix.submatrix_apply, Matrix.of_apply, hsa_i, hsa_j]
      simp
    have hM1_rest : ∀ k : Fin m, M1 k.succ 0 = 0 := by
      intro k
      dsimp [M1]; rw [hsa0]
      unfold tridiagT
      have hne : k.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
      have h1 : k.succ.succ.val + 1 ≠ (0 : Fin (m + 2)).val := by simp
      have h2 : (0 : Fin (m + 2)).val + 1 ≠ k.succ.succ.val := by simp
      simp only [Matrix.of_apply, hne, h1, h2, ↓reduceIte]
    simp only [Fin.val_zero, pow_zero, one_mul, hM1_00, hM1_sub0, hM1_rest, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
  rw [hM0_det, hM1_det]
  ring

/-- Box positivity (Part 2, conjunct 1): `det Δ(prefixSum h) > 0` on `(0, κ₀) × (0, π)^(n - 1)`. -/
lemma det_deltaMat_prefixSum_pos {n : ℕ} (hn : 1 ≤ n) (h : Fin n → ℝ)
    (h1_pos : 0 < h ⟨0, hn⟩) (h1_lt : h ⟨0, hn⟩ < kappa0)
    (hrest : ∀ i : Fin n, 0 < i.val → 0 < h i ∧ h i < Real.pi) :
    0 < (deltaMat (prefixSum h)).det := by
  by_cases hn1 : n = 1
  · subst hn1
    rw [Matrix.det_fin_one]
    have h00 : deltaMat (prefixSum h) 0 0 = Delta1 (h 0) := by
      unfold deltaMat Delta1
      simp only [Matrix.of_apply, le_refl, ↓reduceIte, sub_self, Real.sin_zero, add_zero]
      rw [show (0 : Fin 1) = ⟨0, hn⟩ from rfl, prefixSum_zero]
    rw [h00]
    exact Delta1_pos_of_Ioo_zero_kappa0 h1_pos h1_lt
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
    -- Prove the continuous closed-form formula for all t ∈ (0, κ₀)
    let h' : ℝ → Fin (m + 2) → ℝ := fun t i => if i = 0 then t else h i
    have h'rest : ∀ t : ℝ, ∀ i : Fin (m + 2), 0 < i.val → 0 < h' t i ∧ h' t i < Real.pi := by
      intro t i hi
      have hne : i ≠ 0 := fun e => by subst e; simp at hi
      simpa [h', hne] using hrest i hi
    have hblockR_indep : ∀ t : ℝ, blockR (h' t) = blockR h := by
      intro t; ext i j
      rw [blockR_eq_explicit, blockR_eq_explicit]
      have hne1 : ∀ k : Fin (m + 1), k.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero
      split_ifs with hij hi1 _ _
      · have hne_i : (⟨i.val, by omega⟩ : Fin (m + 2)) ≠ 0 := by
          intro e; have hval : i.val = 0 := congr_arg Fin.val e; omega
        simp [h', hne1, hne_i]
      · simp [h', hne1]
      · simp [h', hne1]
      · simp [h', hne1]
      · rfl
    have hblockB_indep : ∀ t : ℝ, blockB (h' t) = blockB h := by
      intro t; unfold blockB; rw [hblockR_indep t]
    let P_rest : ℝ := ∏ j : Fin (m + 1), h j.succ * Real.sin (h j.succ)
    let rhs : ℝ → ℝ := fun t =>
      P_rest * ((2 - 2 * Real.cos t - t * Real.sin t) * (blockB h).det +
        Delta1 t * (blockR h).det)
    have hformula_ne_pi : ∀ t : ℝ, 0 < t → t < kappa0 → t ≠ Real.pi →
        (deltaMat (prefixSum (h' t))).det = rhs t := by
      intro t ht0 htlt hne_pi
      have hpos_all : ∀ i : Fin (m + 2), 0 < h' t i := by
        intro i
        by_cases hi : i = 0
        · subst hi; simpa [h'] using ht0
        · exact (h'rest t i (Nat.pos_of_ne_zero (fun e => hi (Fin.ext e)))).1
      have hnp : ∀ j : Fin (m + 2), ∀ k : ℕ, 1 ≤ k →
          gapVec (prefixSum (h' t)) j ≠ (k : ℝ) * Real.pi := by
        intro j k hk
        rw [gapVec_prefixSum]
        by_cases hj : j = 0
        · subst hj
          simp only [h', ↓reduceIte]
          by_cases hk1 : k = 1
          · subst hk1; simpa using hne_pi
          · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
            have hlt_2pi : t < 2 * Real.pi := by
              have := kappa0_lt_three_halves_pi
              have := Real.pi_pos
              linarith
            have : 2 * Real.pi ≤ (k : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
            linarith
        · have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun e => hj (Fin.ext e))
          have hjlt : h' t j < Real.pi := (h'rest t j hjpos).2
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have : Real.pi ≤ (k : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
          linarith
      have h0_pos : 0 < prefixSum (h' t) ⟨0, by omega⟩ := by
        rw [prefixSum_zero]; simpa [h'] using ht0
      have hpart1 := (part1_banded_factorization_and_minors (by omega : 1 ≤ m + 2)
        (prefixSum (h' t)) h0_pos (prefixSum_strictMono hpos_all) hnp).2
        (m + 2) (by omega) le_rfl
      have heq_x : (fun i : Fin (m + 2) => prefixSum (h' t) ⟨i.val, i.isLt⟩) = prefixSum (h' t) := by
        ext i; rfl
      have heq_g : (fun j : Fin (m + 2) => gapVec (prefixSum (h' t)) ⟨j.val, j.isLt⟩) = h' t := by
        ext j; exact gapVec_prefixSum (h' t) j
      rw [heq_x, heq_g] at hpart1
      have hprod : (∏ j : Fin (m + 2), gapVec (prefixSum (h' t)) ⟨j.val, j.isLt⟩ *
            Real.sin (gapVec (prefixSum (h' t)) ⟨j.val, j.isLt⟩)) =
          (t * Real.sin t) * P_rest := by
        rw [Fin.prod_univ_succ]
        have h0 : gapVec (prefixSum (h' t)) 0 = t := by rw [gapVec_prefixSum]; simp [h']
        have hs : ∀ j : Fin (m + 1), gapVec (prefixSum (h' t)) j.succ = h j.succ := fun j => by
          rw [gapVec_prefixSum]; simp [h', Fin.succ_ne_zero]
        simp only [h0, hs, P_rest]
      rw [hprod, det_tridiagT_succ_succ, hblockB_indep t, hblockR_indep t] at hpart1
      have h0eq : h' t 0 = t := by simp [h']
      rw [h0eq] at hpart1
      have hsint : Real.sin t ≠ 0 := by
        apply sin_ne_zero_of_ne_nat_mul_pi ht0
        intro k hk
        by_cases hk1 : k = 1
        · subst hk1; simpa using hne_pi
        · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
          have := kappa0_lt_three_halves_pi
          have := Real.pi_pos
          nlinarith
      have hmul1 := h_mul_sin_mul_pFun_sq_sub_qFun_sq (ne_of_gt ht0) hsint
      have hmul2 := h_mul_sin_mul_pFun (ne_of_gt ht0) hsint
      rw [hpart1]
      dsimp only [rhs]
      calc (t * Real.sin t) * P_rest *
              ((pFun t ^ 2 - qFun t ^ 2) * (blockB h).det + pFun t * (blockR h).det)
          = P_rest * ((t * Real.sin t * (pFun t ^ 2 - qFun t ^ 2)) * (blockB h).det +
              (t * Real.sin t * pFun t) * (blockR h).det) := by ring
        _ = P_rest * ((2 - 2 * Real.cos t - t * Real.sin t) * (blockB h).det +
              Delta1 t * (blockR h).det) := by rw [hmul1, hmul2]
    have hformula : (deltaMat (prefixSum h)).det = rhs (h 0) := by
      have hh'_eq : h' (h 0) = h := by
        ext i; by_cases hi : i = 0 <;> simp [h', hi]
      rw [← hh'_eq]
      by_cases hpi : h 0 = Real.pi
      · -- Extend to h 0 = π by continuity from the left (t_k = π - 1/(k + 2))
        have hcont_lhs : Continuous (fun t : ℝ => (deltaMat (prefixSum (h' t))).det) := by
          apply continuous_matrix_det.comp
          change Continuous (fun t : ℝ => fun i j : Fin (m + 2) => deltaMat (prefixSum (h' t)) i j)
          rw [continuous_pi_iff]; intro i
          rw [continuous_pi_iff]; intro j
          have hcont_ps : ∀ k : Fin (m + 2), Continuous (fun t : ℝ => prefixSum (h' t) k) := by
            intro k; unfold prefixSum
            refine continuous_finsetSum _ fun r _ => ?_
            by_cases hr : r = 0
            · subst hr; simp only [h', ↓reduceIte]; exact continuous_id
            · simp only [h', hr, ↓reduceIte]; exact continuous_const
          unfold deltaMat; simp only [Matrix.of_apply]
          split_ifs
          · exact ((Real.continuous_sin.comp (hcont_ps j)).sub
              ((hcont_ps i).mul (Real.continuous_cos.comp (hcont_ps j)))).add
              (Real.continuous_sin.comp ((hcont_ps i).sub (hcont_ps j)))
          · exact ((Real.continuous_sin.comp (hcont_ps j)).sub (hcont_ps j)).add
              ((hcont_ps i).mul (continuous_const.sub (Real.continuous_cos.comp (hcont_ps j))))
        have hcont_rhs : Continuous rhs := by
          dsimp only [rhs]
          exact continuous_const.mul
            ((((continuous_const.sub (continuous_const.mul Real.continuous_cos)).sub
              (continuous_id.mul Real.continuous_sin)).mul continuous_const).add
              (continuous_Delta1.mul continuous_const))
        let seq : ℕ → ℝ := fun k => Real.pi * (1 - 1 / ((k : ℝ) + 2))
        have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds Real.pi) := by
          have hinv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
            have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
            convert h1 using 1
            ext k; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
          have h2 := (tendsto_const_nhds (x := (1 : ℝ)).sub hinv).const_mul Real.pi
          simpa [seq] using h2
        have hlhs_t : Filter.Tendsto (fun k => (deltaMat (prefixSum (h' (seq k)))).det)
            Filter.atTop (nhds (deltaMat (prefixSum (h' Real.pi))).det) :=
          (hcont_lhs.continuousAt).tendsto.comp hseq_tend
        have hrhs_t : Filter.Tendsto (fun k => rhs (seq k)) Filter.atTop (nhds (rhs Real.pi)) :=
          (hcont_rhs.continuousAt).tendsto.comp hseq_tend
        have heq_seq : ∀ k : ℕ, (deltaMat (prefixSum (h' (seq k)))).det = rhs (seq k) := by
          intro k
          have hinv_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
          have hinv_lt1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
            rw [div_lt_one (by positivity)]; linarith
          have hpos_k : 0 < seq k := mul_pos Real.pi_pos (by linarith)
          have hlt_pi : seq k < Real.pi := by dsimp [seq]; nlinarith [Real.pi_pos]
          have hlt_k : seq k < kappa0 := lt_trans hlt_pi kappa0_gt_pi
          have hne_k : seq k ≠ Real.pi := ne_of_lt hlt_pi
          exact hformula_ne_pi (seq k) hpos_k hlt_k hne_k
        rw [hpi]
        have h0eq : h' Real.pi 0 = Real.pi := rfl
        rw [h0eq]
        exact tendsto_nhds_unique hlhs_t (by simpa [heq_seq] using hrhs_t)
      · exact hformula_ne_pi (h 0) h1_pos h1_lt hpi
    rw [hformula]
    dsimp only [rhs]
    have hP_pos : 0 < P_rest := by
      refine Finset.prod_pos fun j _ => ?_
      obtain ⟨h0, hpi⟩ := hrest j.succ (by simp)
      exact mul_pos h0 (Real.sin_pos_of_pos_of_lt_pi h0 hpi)
    have hB_pos : 0 < (blockB h).det := (blockB_posDef hrest).det_pos
    have hR_pos : 0 < (blockR h).det := (blockR_posDef hrest).det_pos
    have haux_pos : 0 < 2 - 2 * Real.cos (h 0) - h 0 * Real.sin (h 0) :=
      auxB_pos_of_Ioo_zero_two_pi h1_pos (lt_trans h1_lt (by linarith [kappa0_lt_three_halves_pi, Real.pi_pos]))
    have hD1_pos : 0 < Delta1 (h 0) := Delta1_pos_of_Ioo_zero_kappa0 h1_pos h1_lt
    positivity

/-! ### Cleared-denominator analytic determinant identities for `n = 2` and `n = 3` -/

/-- Cleared-denominator global determinant identity (2.2) for `n = 2` on all of `ℝ²`. -/
lemma det_deltaMat_fin2 (h1 h2 : ℝ) :
    (deltaMat ![h1, h1 + h2]).det =
      (2 - 2 * Real.cos h1 - h1 * Real.sin h1) * (h2 * Real.sin h2) +
        Delta1 h1 * Delta1 h2 := by
  rw [Matrix.det_fin_two]
  unfold deltaMat Delta1
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    le_refl, ↓reduceIte, Fin.isValue, Fin.zero_le,
    show ¬((1 : Fin 2) ≤ 0) by decide]
  have hsub01 : h1 - (h1 + h2) = -h2 := by ring
  simp only [sub_self, Real.sin_zero, hsub01, Real.sin_neg, Real.sin_add, Real.cos_add]
  have hsc1 : Real.sin h1 ^ 2 + Real.cos h1 ^ 2 - 1 = 0 := by linarith [Real.sin_sq_add_cos_sq h1]
  have hid :
      (Real.sin h1 - h1 * Real.cos h1 + 0) *
          (Real.sin h1 * Real.cos h2 + Real.cos h1 * Real.sin h2 -
            (h1 + h2) * (Real.cos h1 * Real.cos h2 - Real.sin h1 * Real.sin h2) + 0) -
        (Real.sin h1 * Real.cos h2 + Real.cos h1 * Real.sin h2 -
            h1 * (Real.cos h1 * Real.cos h2 - Real.sin h1 * Real.sin h2) + -Real.sin h2) *
          (Real.sin h1 - h1 + (h1 + h2) * (1 - Real.cos h1)) -
        ((2 - 2 * Real.cos h1 - h1 * Real.sin h1) * (h2 * Real.sin h2) +
          (Real.sin h1 - h1 * Real.cos h1) * (Real.sin h2 - h2 * Real.cos h2)) =
      (h2 * Real.sin h2) * (Real.sin h1 ^ 2 + Real.cos h1 ^ 2 - 1) := by ring
  rw [hsc1, mul_zero] at hid
  linarith

/-- Cleared-denominator global determinant identity (2.3) for `n = 3` on all of `ℝ³`. -/
lemma det_deltaMat_fin3 (h1 h2 h3 : ℝ) :
    (deltaMat ![h1, h1 + h2, h1 + h2 + h3]).det =
      (2 - 2 * Real.cos h1 - h1 * Real.sin h1) *
          (Delta1 h2 * (h3 * Real.sin h3) + (h2 * Real.sin h2) * Delta1 h3) +
        Delta1 h1 *
          ((2 - 2 * Real.cos h2 - h2 * Real.sin h2) * (h3 * Real.sin h3) +
            Delta1 h2 * Delta1 h3) := by
  rw [Matrix.det_fin_three]
  unfold deltaMat Delta1
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue, le_refl, ↓reduceIte,
    show (0 : Fin 3) ≤ 1 by decide, show (0 : Fin 3) ≤ 2 by decide,
    show (1 : Fin 3) ≤ 2 by decide, show ¬((1 : Fin 3) ≤ 0) by decide,
    show ¬((2 : Fin 3) ≤ 0) by decide, show ¬((2 : Fin 3) ≤ 1) by decide]
  have hsub01 : h1 - (h1 + h2) = -h2 := by ring
  have hsub02 : h1 - (h1 + h2 + h3) = -(h2 + h3) := by ring
  have hsub12 : h1 + h2 - (h1 + h2 + h3) = -h3 := by ring
  simp only [sub_self, Real.sin_zero, hsub01, hsub02, hsub12, Real.sin_neg]
  rw [Real.sin_add (h1 + h2) h3, Real.cos_add (h1 + h2) h3,
    Real.sin_add h1 h2, Real.cos_add h1 h2, Real.sin_add h2 h3]
  set s1 := Real.sin h1; set c1 := Real.cos h1
  set s2 := Real.sin h2; set c2 := Real.cos h2
  set s3 := Real.sin h3; set c3 := Real.cos h3
  have hsc1 : s1 ^ 2 + c1 ^ 2 - 1 = 0 := by linarith [Real.sin_sq_add_cos_sq h1]
  have hsc2 : s2 ^ 2 + c2 ^ 2 - 1 = 0 := by linarith [Real.sin_sq_add_cos_sq h2]
  have hid :
      ((s1 - h1 * c1 + 0) * (s1 * c2 + c1 * s2 - (h1 + h2) * (c1 * c2 - s1 * s2) + 0) *
          ((s1 * c2 + c1 * s2) * c3 + (c1 * c2 - s1 * s2) * s3 -
            (h1 + h2 + h3) * ((c1 * c2 - s1 * s2) * c3 - (s1 * c2 + c1 * s2) * s3) + 0) -
        (s1 - h1 * c1 + 0) *
          ((s1 * c2 + c1 * s2) * c3 + (c1 * c2 - s1 * s2) * s3 -
            (h1 + h2) * ((c1 * c2 - s1 * s2) * c3 - (s1 * c2 + c1 * s2) * s3) + -s3) *
          (s1 * c2 + c1 * s2 - (h1 + h2) + (h1 + h2 + h3) * (1 - (c1 * c2 - s1 * s2))) -
        (s1 * c2 + c1 * s2 - h1 * (c1 * c2 - s1 * s2) + -s2) * (s1 - h1 + (h1 + h2) * (1 - c1)) *
          ((s1 * c2 + c1 * s2) * c3 + (c1 * c2 - s1 * s2) * s3 -
            (h1 + h2 + h3) * ((c1 * c2 - s1 * s2) * c3 - (s1 * c2 + c1 * s2) * s3) + 0) +
        (s1 * c2 + c1 * s2 - h1 * (c1 * c2 - s1 * s2) + -s2) *
          ((s1 * c2 + c1 * s2) * c3 + (c1 * c2 - s1 * s2) * s3 -
            (h1 + h2) * ((c1 * c2 - s1 * s2) * c3 - (s1 * c2 + c1 * s2) * s3) + -s3) *
          (s1 - h1 + (h1 + h2 + h3) * (1 - c1)) +
        ((s1 * c2 + c1 * s2) * c3 + (c1 * c2 - s1 * s2) * s3 -
          h1 * ((c1 * c2 - s1 * s2) * c3 - (s1 * c2 + c1 * s2) * s3) + -(s2 * c3 + c2 * s3)) *
          (s1 - h1 + (h1 + h2) * (1 - c1)) *
          (s1 * c2 + c1 * s2 - (h1 + h2) + (h1 + h2 + h3) * (1 - (c1 * c2 - s1 * s2))) -
        ((s1 * c2 + c1 * s2) * c3 + (c1 * c2 - s1 * s2) * s3 -
          h1 * ((c1 * c2 - s1 * s2) * c3 - (s1 * c2 + c1 * s2) * s3) + -(s2 * c3 + c2 * s3)) *
          (s1 * c2 + c1 * s2 - (h1 + h2) * (c1 * c2 - s1 * s2) + 0) *
          (s1 - h1 + (h1 + h2 + h3) * (1 - c1))) -
      ((2 - 2 * c1 - h1 * s1) * ((s2 - h2 * c2) * (h3 * s3) + (h2 * s2) * (s3 - h3 * c3)) +
        (s1 - h1 * c1) * ((2 - 2 * c2 - h2 * s2) * (h3 * s3) + (s2 - h2 * c2) * (s3 - h3 * c3))) =
      (-c2 * h2 * h3 * s3 - c3 * h2 * h3 * s2 + h2 * s2 * s3 + h3 * s2 * s3) * (s1 ^ 2 + c1 ^ 2 - 1) +
        (h3 * s3 * (s1 - h1 * c1)) * (s2 ^ 2 + c2 ^ 2 - 1) := by ring
  rw [hsc1, hsc2, mul_zero, mul_zero, add_zero] at hid
  linarith

/-! ### Step 2.2: Exact attainment for `n = 1` and fixed-site hierarchical sequence for `n ≥ 2` -/

lemma influenceMat_fin1_charpoly (α β : Fin 1 → ℝ) (hint : IsInterior α β) (κ : ℝ) :
    (influenceMat α β κ).charpoly = Polynomial.X - Polynomial.C (Delta1 κ) := by
  obtain ⟨_, _, hlast, _⟩ := hint
  obtain ⟨hα0, hβ0⟩ := hlast 0 rfl
  have hM : influenceMat α β κ = Matrix.of (fun _ _ : Fin 1 => Delta1 κ) := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    unfold influenceMat deltaMat Delta1
    simp [Matrix.mul_diagonal, hα0, hβ0, Real.tan_pi_div_four]
  rw [hM, Matrix.charpoly]
  unfold Matrix.charmatrix
  rw [Matrix.det_fin_one]
  simp

lemma isStableMatrix_influenceMat_fin1_iff (α β : Fin 1 → ℝ) (hint : IsInterior α β) (κ : ℝ) :
    IsStableMatrix (influenceMat α β κ) ↔ 0 < Delta1 κ := by
  constructor
  · intro hstab
    have hdet := det_pos_of_isStableMatrix le_rfl hstab
    have heq : (influenceMat α β κ).det = Delta1 κ := by
      rw [← elemSymm_n_eq_det]
      unfold elemSymm
      rw [influenceMat_fin1_charpoly α β hint κ]
      simp
    rwa [← heq]
  · intro hpos
    refine isStableMatrix_of_distinct_pos_roots (r := fun _ : Fin 1 => Delta1 κ)
      (fun i j hij => absurd (Subsingleton.elim i j) (ne_of_lt hij))
      (fun _ => hpos) ?_
    rw [influenceMat_fin1_charpoly α β hint κ, Fin.prod_univ_one]

/-- Exact attainment for `n = 1` (Part 2, conjunct 2). -/
lemma kappaCritStrict_fin1 (α β : Fin 1 → ℝ) (hint : IsInterior α β) :
    kappaCritStrict α β = kappa0 := by
  apply le_antisymm
  · apply kappaCritStrict_le_of_not_stable kappa0_pos
    rw [isStableMatrix_influenceMat_fin1_iff α β hint kappa0, Delta1_kappa0]
    exact lt_irrefl 0
  · apply kappaCritStrict_ge_of_stable (le_of_lt kappa0_pos)
    · intro κ hκ0 hκlt
      rw [isStableMatrix_influenceMat_fin1_iff α β hint κ]
      exact Delta1_pos_of_Ioo_zero_kappa0 hκ0 hκlt
    · refine ⟨kappa0, ?_⟩
      intro t ht
      by_contra hgt
      push Not at hgt
      have hst := ht.2 kappa0 kappa0_pos hgt
      rw [isStableMatrix_influenceMat_fin1_iff α β hint kappa0, Delta1_kappa0] at hst
      exact lt_irrefl 0 hst

/-- Sum of `n - 1 - i` over a `k`-element subset of `Fin n` is uniquely maximized by `{0, …, k - 1}`. -/
lemma sum_rev_lt_of_ne_initial {n k : ℕ} (hk : k ≤ n) (I : Finset (Fin n))
    (hcard : I.card = k) (hne : I ≠ Finset.univ.filter (fun i : Fin n => i.val < k)) :
    (∑ i ∈ I, (n - 1 - i.val)) + 1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (n - 1 - i.val) := by
  set I0 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < k)
  have hcard0 : I0.card = k := by
    have hbij : Finset.image (fun j : Fin k => (⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ : Fin n)) Finset.univ = I0 := by
      ext i; simp only [I0, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨j, rfl⟩; exact j.isLt
      · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    have hinj : Function.Injective (fun j : Fin k => (⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ : Fin n)) :=
      fun a b h => Fin.ext (by simpa using congr_arg Fin.val h)
    rw [← hbij, Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
  -- Compare ∑ i ∈ I, i.val vs ∑ i ∈ I0, i.val
  have hsum_val_gt : (∑ i ∈ I0, i.val) + 1 ≤ ∑ i ∈ I, i.val := by
    set A := I ∩ I0
    set B := I \ I0
    set C := I0 \ I
    have hB_card : B.card = C.card := by
      have h1 : A.card + B.card = I.card := Finset.card_inter_add_card_sdiff I I0
      have h2 : A.card + C.card = I0.card := by
        dsimp [A, C]; rw [Finset.inter_comm]; exact Finset.card_inter_add_card_sdiff I0 I
      omega
    have hB_ne : B.Nonempty := by
      by_contra hB0
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hB0
      exact hne (Finset.eq_of_subset_of_card_le hB0 (by omega))
    have hI_split : ∑ i ∈ I, i.val = (∑ i ∈ A, i.val) + ∑ i ∈ B, i.val := by
      have hsub : A ⊆ I := Finset.inter_subset_left
      have hsdiff : I \ A = B := by ext x; simp [A, B]
      rw [← hsdiff, add_comm, Finset.sum_sdiff hsub]
    have hI0_split : ∑ i ∈ I0, i.val = (∑ i ∈ A, i.val) + ∑ i ∈ C, i.val := by
      have hsub : A ⊆ I0 := Finset.inter_subset_right
      have hsdiff : I0 \ A = C := by ext x; simp [A, C]
      rw [← hsdiff, add_comm, Finset.sum_sdiff hsub]
    have hB_ge : B.card * k ≤ ∑ i ∈ B, i.val := by
      calc B.card * k = ∑ _i ∈ B, k := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ B, i.val := Finset.sum_le_sum fun i hi => by
            have hnot : i ∉ I0 := (Finset.mem_sdiff.mp hi).2
            simp only [I0, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
            exact hnot
    have hC_le : (∑ i ∈ C, i.val) + C.card ≤ C.card * k := by
      calc (∑ i ∈ C, i.val) + C.card = ∑ i ∈ C, (i.val + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ _i ∈ C, k := Finset.sum_le_sum fun i hi => by
            have hmem : i ∈ I0 := (Finset.mem_sdiff.mp hi).1
            simp only [I0, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            omega
        _ = C.card * k := by rw [Finset.sum_const, smul_eq_mul]
    have hC_pos : 1 ≤ C.card := by have := hB_ne.card_pos; omega
    rw [hB_card] at hB_ge
    omega
  have hlin : ∀ S : Finset (Fin n),
      (∑ i ∈ S, (n - 1 - i.val)) + (∑ i ∈ S, i.val) = S.card * (n - 1) := by
    intro S
    rw [← Finset.sum_add_distrib]
    calc ∑ i ∈ S, (n - 1 - i.val + i.val) = ∑ _i ∈ S, (n - 1) :=
          Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (by omega)
      _ = S.card * (n - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have h1 := hlin I
  have h2 := hlin I0
  rw [hcard] at h1; rw [hcard0] at h2
  omega

/-- Monic real polynomial of degree `n` with `n` distinct real roots factors into linear factors. -/
lemma eq_prod_X_sub_C_of_roots {n : ℕ} {P : Polynomial ℝ} (hmon : P.Monic)
    (hdeg : P.natDegree = n) {r : Fin n → ℝ} (hmono : StrictMono r)
    (hroot : ∀ i : Fin n, P.eval (r i) = 0) :
    P = ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i)) := by
  have hPne : P ≠ 0 := hmon.ne_zero
  -- By induction on Finset S ⊆ univ, ∏ i ∈ S, (X - C (r i)) divides P
  have hdvd : ∀ S : Finset (Fin n), (∏ i ∈ S, (Polynomial.X - Polynomial.C (r i))) ∣ P := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha]
      rcases ih with ⟨Q, hQ⟩
      have hQa : Q.eval (r a) = 0 := by
        have hev := hroot a
        rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod] at hev
        have hprod_ne : (∏ i ∈ S, (Polynomial.X - Polynomial.C (r i)).eval (r a)) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro i hi
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
          exact fun e => ha (hmono.injective e ▸ hi)
        exact (mul_eq_zero.mp hev).resolve_left hprod_ne
      obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hQa
      exact ⟨R, by rw [hQ, hR]; ring⟩
  rcases hdvd Finset.univ with ⟨Q, hQ⟩
  set ProdP : Polynomial ℝ := ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))
  have hProd_mon : ProdP.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (r i))
  have hProd_deg : ProdP.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (r i))]
    simp
  have hQne : Q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hQ; exact hPne hQ
  have hQdeg : Q.natDegree = 0 := by
    have hdeg_mul : P.natDegree = ProdP.natDegree + Q.natDegree := by
      rw [hQ]; exact Polynomial.natDegree_mul hProd_mon.ne_zero hQne
    omega
  have hQ_const : Q = Polynomial.C (Q.leadingCoeff) := by
    rw [Polynomial.leadingCoeff, hQdeg]
    exact Polynomial.eq_C_of_natDegree_eq_zero hQdeg
  have hQ_lc : Q.leadingCoeff = 1 := by
    have hlc : P.leadingCoeff = ProdP.leadingCoeff * Q.leadingCoeff := by
      rw [hQ, Polynomial.leadingCoeff_mul]
    rw [hmon.leadingCoeff, hProd_mon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  rw [hQ, hQ_const, hQ_lc, map_one, mul_one]

private lemma aeval_real_ofReal (Q : Polynomial ℝ) (x : ℝ) :
    Polynomial.aeval (x : ℂ) Q = ((Q.eval x : ℝ) : ℂ) := by
  simpa [Polynomial.aeval_def] using Polynomial.eval₂_hom (algebraMap ℝ ℂ) x

/-- Uniform positive lower bound on leading principal minors and uniform upper bound on all
principal minors of `rescaledDeltaMat (alphaStar n) ν` over `ν ∈ [0, κT]`. -/
private lemma rescaledDeltaMat_minor_bounds {n : ℕ} (hn : 2 ≤ n) {κT : ℝ}
    (hκT_pos : 0 < κT) (hκT_lt : κT < kappa0 + ((n : ℝ) - 1) * Real.pi) :
    (∃ c : ℝ, 0 < c ∧ ∀ k : Fin n, ∀ ν ∈ Set.Icc (0 : ℝ) κT,
      c ≤ ((rescaledDeltaMat (alphaStar n) ν).submatrix
        (Subtype.val : Finset.univ.filter (fun i : Fin n => i.val < k.val + 1) → Fin n)
        Subtype.val).det) ∧
    (∃ C : ℝ, 1 ≤ C ∧ ∀ I : Finset (Fin n), ∀ ν ∈ Set.Icc (0 : ℝ) κT,
      |((rescaledDeltaMat (alphaStar n) ν).submatrix (Subtype.val : I → Fin n) Subtype.val).det| ≤ C) := by
  have hn1 : 1 ≤ n := by omega
  have hcont_Mres : Continuous (rescaledDeltaMat (alphaStar n)) :=
    continuous_rescaledDeltaMat (alphaStar_strictMono hn1).monotone
  have hcont_subdet : ∀ (I : Finset (Fin n)),
      Continuous (fun ν : ℝ =>
        ((rescaledDeltaMat (alphaStar n) ν).submatrix (Subtype.val : I → Fin n) Subtype.val).det) := by
    intro I
    have hfun : (fun ν : ℝ =>
        ((rescaledDeltaMat (alphaStar n) ν).submatrix (Subtype.val : I → Fin n) Subtype.val).det) =
        fun ν => ∑ σ : Equiv.Perm I, (Equiv.Perm.sign σ : ℝ) *
          ∏ i : I, rescaledDeltaMat (alphaStar n) ν (σ i).val i.val := by
      ext ν; rw [Matrix.det_apply']; rfl
    rw [hfun]
    refine continuous_finsetSum _ fun σ _ => continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
    exact ((continuous_apply i.val).comp (continuous_apply (σ i).val)).comp hcont_Mres
  let Istar : ∀ k : ℕ, Finset (Fin n) := fun k => Finset.univ.filter (fun i : Fin n => i.val < k)
  have hlead_pos : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ ν ∈ Set.Icc (0 : ℝ) κT,
      0 < ((rescaledDeltaMat (alphaStar n) ν).submatrix (Subtype.val : Istar k → Fin n) Subtype.val).det := by
    intro k hk1 hkn ν hν
    let e : Fin k ≃ Istar k :=
      { toFun := fun j => ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩, by simp [Istar]⟩
        invFun := fun i => ⟨i.val.val, (Finset.mem_filter.mp i.2).2⟩
        left_inv := fun j => Fin.ext rfl
        right_inv := fun i => Subtype.ext (Fin.ext rfl) }
    have hdet_eq : ((rescaledDeltaMat (alphaStar n) ν).submatrix (Subtype.val : Istar k → Fin n) Subtype.val).det =
        ((rescaledDeltaMat (alphaStar n) ν).submatrix (fun j : Fin k => (⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩ : Fin n))
          (fun j : Fin k => (⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩ : Fin n))).det := by
      rw [← Matrix.det_reindex_self e.symm]
      congr 1
    rw [hdet_eq]
    by_cases hν0 : ν = 0
    · subst hν0
      have hG : (rescaledDeltaMat (alphaStar n) 0).submatrix
            (fun j : Fin k => (⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩ : Fin n))
            (fun j : Fin k => (⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩ : Fin n)) =
          G0Mat (fun j : Fin k => alphaStar n ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩) := by
        ext a b; simp [rescaledDeltaMat, G0Mat]
      rw [hG]
      exact G0Mat_det_pos (fun j => alphaStar_pos hn1 _)
        (fun a b hab => alphaStar_strictMono hn1 (show (⟨a.val, _⟩ : Fin n) < ⟨b.val, _⟩ from hab))
    · have hνpos : 0 < ν := lt_of_le_of_ne hν.1 (Ne.symm hν0)
      have hscale : ((rescaledDeltaMat (alphaStar n) ν).submatrix
            (fun j : Fin k => (⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩ : Fin n))
            (fun j : Fin k => (⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩ : Fin n))).det =
          ((ν ^ 3)⁻¹) ^ k * (deltaMat (fun j : Fin k => ν * alphaStar n ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩)).det := by
        have hsub : (rescaledDeltaMat (alphaStar n) ν).submatrix
              (fun j : Fin k => (⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩ : Fin n))
              (fun j : Fin k => (⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩ : Fin n)) =
            (ν ^ 3)⁻¹ • deltaMat (fun j : Fin k => ν * alphaStar n ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩) := by
          ext a b
          simp only [rescaledDeltaMat, hν0, ↓reduceIte, Matrix.submatrix_apply, Matrix.smul_apply,
            deltaMat, Matrix.of_apply]
          have hiff : (⟨a.val, Nat.lt_of_lt_of_le a.isLt hkn⟩ : Fin n) ≤ ⟨b.val, Nat.lt_of_lt_of_le b.isLt hkn⟩ ↔ a ≤ b := Iff.rfl
          simp [hiff]
        rw [hsub, Matrix.det_smul, Fintype.card_fin]
      rw [hscale]
      apply mul_pos (by positivity)
      set denom : ℝ := kappa0 + ((n : ℝ) - 1) * Real.pi
      have hdenom_pos : 0 < denom := by
        have : (0 : ℝ) ≤ (n : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          linarith
        nlinarith [kappa0_pos, Real.pi_pos]
      let hgap : Fin k → ℝ := fun j =>
        if j.val = 0 then ν * (kappa0 / denom) else ν * (Real.pi / denom)
      have hps : prefixSum hgap = fun j : Fin k => ν * alphaStar n ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩ := by
        funext j
        rcases j with ⟨jv, hjv⟩
        induction jv with
        | zero =>
          rw [prefixSum_zero]
          simp [hgap, alphaStar, denom]
        | succ r ih =>
          rw [prefixSum_succ hgap hjv, ih (by omega)]
          simp only [hgap, Nat.succ_ne_zero, ↓reduceIte, alphaStar, denom, Nat.cast_add, Nat.cast_one]
          ring
      rw [← hps]
      have hratio_lt : ν / denom < 1 := by
        rw [div_lt_one hdenom_pos]
        dsimp [denom] at *
        linarith [hν.2]
      apply det_deltaMat_prefixSum_pos hk1 hgap
      · simp only [hgap, ↓reduceIte]
        exact mul_pos hνpos (div_pos kappa0_pos hdenom_pos)
      · simp only [hgap, ↓reduceIte]
        have : ν * (kappa0 / denom) = (ν / denom) * kappa0 := by ring
        rw [this]; nlinarith [kappa0_pos]
      · intro i hi
        have hne : i.val ≠ 0 := Nat.ne_of_gt hi
        simp only [hgap, hne, ↓reduceIte]
        refine ⟨mul_pos hνpos (div_pos Real.pi_pos hdenom_pos), ?_⟩
        have : ν * (Real.pi / denom) = (ν / denom) * Real.pi := by ring
        rw [this]; nlinarith [Real.pi_pos]
  have hcomp : IsCompact (Set.Icc (0 : ℝ) κT) := isCompact_Icc
  have hne_Icc : (Set.Icc (0 : ℝ) κT).Nonempty := ⟨0, le_rfl, le_of_lt hκT_pos⟩
  constructor
  · have hper : ∀ k : Fin n, ∃ ck : ℝ, 0 < ck ∧ ∀ ν ∈ Set.Icc (0 : ℝ) κT,
        ck ≤ ((rescaledDeltaMat (alphaStar n) ν).submatrix (Subtype.val : Istar (k.val + 1) → Fin n) Subtype.val).det := by
      intro k
      obtain ⟨ν0, hν0_mem, hν0_min⟩ := hcomp.exists_isMinOn hne_Icc (hcont_subdet (Istar (k.val + 1))).continuousOn
      exact ⟨_, hlead_pos (k.val + 1) (by omega) (by omega) ν0 hν0_mem, fun ν hν => hν0_min hν⟩
    choose cf hcf_pos hcf_le using hper
    let cmin : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn1⟩⟩) cf
    refine ⟨cmin, ?_, fun k ν hν => le_trans (Finset.inf'_le cf (Finset.mem_univ k)) (hcf_le k ν hν)⟩
    rw [Finset.lt_inf'_iff]
    exact fun k _ => hcf_pos k
  · have hper : ∀ I : Finset (Fin n), ∃ CI : ℝ, ∀ ν ∈ Set.Icc (0 : ℝ) κT,
        |((rescaledDeltaMat (alphaStar n) ν).submatrix (Subtype.val : I → Fin n) Subtype.val).det| ≤ CI := by
      intro I
      obtain ⟨ν0, _, hν0_max⟩ := hcomp.exists_isMaxOn hne_Icc ((hcont_subdet I).abs).continuousOn
      exact ⟨_, fun ν hν => hν0_max hν⟩
    choose Cf hCf using hper
    let Cmax : ℝ := max 1 (Finset.univ.sup' ⟨∅, Finset.mem_univ ∅⟩ Cf)
    exact ⟨Cmax, le_max_left _ _, fun I ν hν =>
      le_trans (hCf I ν hν) (le_trans (Finset.le_sup' Cf (Finset.mem_univ I)) (le_max_right _ _))⟩

/-- Elementary symmetric coefficient expansion and perturbation bounds for the hierarchical
weighted matrix `Aκ = D * diag(s^{-2(n-1-i)})`. -/
private lemma hierarchical_elemSymm_bounds {n : ℕ} (_hn : 2 ≤ n)
    (D : Matrix (Fin n) (Fin n) ℝ) {C s : ℝ} (hC1 : 1 ≤ C) (hs_pos : 0 < s) (hs_le_one : s ≤ 1)
    (hC_ge : ∀ I : Finset (Fin n), |(D.submatrix (Subtype.val : I → Fin n) Subtype.val).det| ≤ C) :
    let μ : Fin n → ℝ := fun i => (s⁻¹) ^ (2 * (n - 1 - i.val))
    let Aκ : Matrix (Fin n) (Fin n) ℝ := D * Matrix.diagonal μ
    let Istar : ℕ → Finset (Fin n) := fun k => Finset.univ.filter (fun i : Fin n => i.val < k)
    let E : ℕ → ℕ := fun m => ∑ i ∈ Istar m, (n - 1 - i.val)
    elemSymm Aκ 0 = 1 ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ n →
      |s ^ (2 * E m) * elemSymm Aκ m - (D.submatrix (Subtype.val : Istar m → Fin n) Subtype.val).det| ≤
        (2 : ℝ) ^ n * C * s ^ 2) ∧
    (∀ m : ℕ, m ≤ n → |s ^ (2 * E m) * elemSymm Aκ m| ≤ (2 : ℝ) ^ n * C) := by
  intro μ Aκ Istar E
  have hC_pos : 0 < C := by linarith
  have hE_zero : E 0 = 0 := by
    have : Istar 0 = ∅ := by ext i; simp [Istar]
    simp [E, this]
  have helem0 : elemSymm Aκ 0 = 1 := by
    unfold elemSymm
    rw [Nat.sub_zero, pow_zero, one_mul]
    have hdeg : Aκ.charpoly.natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hlead : Aκ.charpoly.coeff Aκ.charpoly.natDegree = 1 := Aκ.charpoly_monic.leadingCoeff
    rwa [hdeg] at hlead
  refine ⟨helem0, ?_, ?_⟩
  · intro m hm1 hmn
    rw [elemSymm_mul_diagonal _ _ hmn]
    have hIstar_mem : Istar m ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)) := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hbij : Finset.image (fun j : Fin m => (⟨j.val, Nat.lt_of_lt_of_le j.isLt hmn⟩ : Fin n)) Finset.univ = Istar m := by
        ext i; simp only [Istar, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨j, rfl⟩; exact j.isLt
        · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      have hinj : Function.Injective (fun j : Fin m => (⟨j.val, Nat.lt_of_lt_of_le j.isLt hmn⟩ : Fin n)) :=
        fun a b h => Fin.ext (by simpa using congr_arg Fin.val h)
      rw [← hbij, Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hIstar_mem]
    have hprod_I : ∀ I : Finset (Fin n),
        ∏ i ∈ I, μ i = (s⁻¹) ^ (2 * ∑ i ∈ I, (n - 1 - i.val)) := by
      intro I
      dsimp [μ]
      rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
    have hmain : s ^ (2 * E m) * ((∏ i ∈ Istar m, μ i) *
        (D.submatrix (Subtype.val : Istar m → Fin n) Subtype.val).det) =
        (D.submatrix (Subtype.val : Istar m → Fin n) Subtype.val).det := by
      rw [hprod_I, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hs_pos)), one_mul]
    rw [hmain, add_sub_cancel_left]
    calc |∑ I ∈ (Finset.powersetCard m Finset.univ).erase (Istar m),
            s ^ (2 * E m) * ((∏ i ∈ I, μ i) *
              (D.submatrix (Subtype.val : I → Fin n) Subtype.val).det)|
        ≤ ∑ I ∈ (Finset.powersetCard m Finset.univ).erase (Istar m),
            |s ^ (2 * E m) * ((∏ i ∈ I, μ i) *
              (D.submatrix (Subtype.val : I → Fin n) Subtype.val).det)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _I ∈ (Finset.powersetCard m Finset.univ).erase (Istar m), C * s ^ 2 := by
          refine Finset.sum_le_sum fun I hI => ?_
          have hne : I ≠ Istar m := (Finset.mem_erase.mp hI).1
          have hcard : I.card = m := (Finset.mem_powersetCard.mp (Finset.mem_erase.mp hI).2).2
          have hexp : (∑ i ∈ I, (n - 1 - i.val)) + 1 ≤ E m := sum_rev_lt_of_ne_initial hmn I hcard hne
          rw [hprod_I, ← mul_assoc, abs_mul]
          have hpow_simp : s ^ (2 * E m) * (s⁻¹) ^ (2 * ∑ i ∈ I, (n - 1 - i.val)) =
              s ^ (2 * E m - 2 * ∑ i ∈ I, (n - 1 - i.val)) := by
            have hle : 2 * ∑ i ∈ I, (n - 1 - i.val) ≤ 2 * E m := by omega
            have hsplit : s ^ (2 * E m) =
                s ^ (2 * E m - 2 * ∑ i ∈ I, (n - 1 - i.val)) * s ^ (2 * ∑ i ∈ I, (n - 1 - i.val)) := by
              rw [← pow_add, Nat.sub_add_cancel hle]
            rw [hsplit, mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hs_pos)), mul_one]
          rw [hpow_simp, abs_of_pos (pow_pos hs_pos _)]
          have hspow : s ^ (2 * E m - 2 * ∑ i ∈ I, (n - 1 - i.val)) ≤ s ^ 2 :=
            pow_le_pow_of_le_one (le_of_lt hs_pos) hs_le_one (by omega)
          exact mul_le_mul hspow (hC_ge I) (abs_nonneg _) (pow_nonneg (le_of_lt hs_pos) 2) |> fun h => by linarith
      _ ≤ (2 : ℝ) ^ n * C * s ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard_le : ((Finset.powersetCard m (Finset.univ : Finset (Fin n))).erase (Istar m)).card ≤ 2 ^ n := by
            calc ((Finset.powersetCard m (Finset.univ : Finset (Fin n))).erase (Istar m)).card
                ≤ (Finset.powersetCard m (Finset.univ : Finset (Fin n))).card := Finset.card_erase_le
              _ ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_le_univ _
              _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
          have hcard_r : (((Finset.powersetCard m (Finset.univ : Finset (Fin n))).erase (Istar m)).card : ℝ) ≤ (2 : ℝ) ^ n := by
            exact_mod_cast hcard_le
          have hcs_nn : 0 ≤ C * s ^ 2 := by positivity
          calc (((Finset.powersetCard m (Finset.univ : Finset (Fin n))).erase (Istar m)).card : ℝ) * (C * s ^ 2)
              ≤ (2 : ℝ) ^ n * (C * s ^ 2) := mul_le_mul_of_nonneg_right hcard_r hcs_nn
            _ = (2 : ℝ) ^ n * C * s ^ 2 := by ring
  · intro m hmn
    by_cases hm0 : m = 0
    · subst hm0
      rw [hE_zero, mul_zero, pow_zero, one_mul, helem0, abs_one]
      have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      nlinarith
    · rw [elemSymm_mul_diagonal _ _ hmn, Finset.mul_sum]
      calc |∑ I ∈ Finset.powersetCard m Finset.univ, s ^ (2 * E m) * ((∏ i ∈ I, μ i) *
              (D.submatrix (Subtype.val : I → Fin n) Subtype.val).det)|
          ≤ ∑ I ∈ Finset.powersetCard m Finset.univ, |s ^ (2 * E m) * ((∏ i ∈ I, μ i) *
              (D.submatrix (Subtype.val : I → Fin n) Subtype.val).det)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _I ∈ Finset.powersetCard m Finset.univ, C := by
            refine Finset.sum_le_sum fun I hI => ?_
            have hcard : I.card = m := (Finset.mem_powersetCard.mp hI).2
            have hle_E : ∑ i ∈ I, (n - 1 - i.val) ≤ E m := by
              by_cases hEq : I = Istar m
              · rw [hEq]
              · have hlt := sum_rev_lt_of_ne_initial hmn I hcard hEq; exact Nat.le_of_succ_le hlt
            have hprod_I : ∏ i ∈ I, μ i = (s⁻¹) ^ (2 * ∑ i ∈ I, (n - 1 - i.val)) := by
              dsimp [μ]; rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
            rw [hprod_I, ← mul_assoc, abs_mul]
            have hpow_le : s ^ (2 * E m) * (s⁻¹) ^ (2 * ∑ i ∈ I, (n - 1 - i.val)) ≤ 1 := by
              have hle : 2 * ∑ i ∈ I, (n - 1 - i.val) ≤ 2 * E m := by omega
              have hsplit : s ^ (2 * E m) =
                  s ^ (2 * E m - 2 * ∑ i ∈ I, (n - 1 - i.val)) * s ^ (2 * ∑ i ∈ I, (n - 1 - i.val)) := by
                rw [← pow_add, Nat.sub_add_cancel hle]
              rw [hsplit, mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hs_pos)), mul_one]
              exact pow_le_one₀ (le_of_lt hs_pos) hs_le_one
            rw [abs_of_pos (mul_pos (pow_pos hs_pos _) (pow_pos (inv_pos.mpr hs_pos) _))]
            calc s ^ (2 * E m) * (s⁻¹) ^ (2 * ∑ i ∈ I, (n - 1 - i.val)) *
                  |(D.submatrix (Subtype.val : I → Fin n) Subtype.val).det|
                ≤ 1 * C := mul_le_mul hpow_le (hC_ge I) (abs_nonneg _) zero_le_one
              _ = C := one_mul C
        _ ≤ (2 : ℝ) ^ n * C := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard_le : (Finset.powersetCard m (Finset.univ : Finset (Fin n))).card ≤ 2 ^ n := by
              calc (Finset.powersetCard m (Finset.univ : Finset (Fin n))).card
                  ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_le_univ _
                _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
            have hcard_r : ((Finset.powersetCard m (Finset.univ : Finset (Fin n))).card : ℝ) ≤ (2 : ℝ) ^ n := by
              exact_mod_cast hcard_le
            exact mul_le_mul_of_nonneg_right hcard_r (le_of_lt hC_pos)

/-- Strict sign alternation of `P = (D * diag(s^{-2(n-1-i)})).charpoly` across the hierarchical
grid `τ 0 > τ 1 > ⋯ > τ n = 0`. -/
private lemma hierarchical_charpoly_sign {n : ℕ} (hn : 2 ≤ n)
    (D : Matrix (Fin n) (Fin n) ℝ) {c C s : ℝ} (hc_pos : 0 < c) (hC1 : 1 ≤ C)
    (hs_pos : 0 < s)
    (hs_lt : s < min (1 / 2)
      (min (c / (2 * (((n : ℝ) + 1) * (2 : ℝ) ^ n * C * (2 * C + 1))))
           (1 / (2 * (((n : ℝ) + 1) * (2 : ℝ) ^ n * C * (2 * C + 1))))))
    (hc_le : ∀ k : Fin n,
      c ≤ (D.submatrix
        (Subtype.val : Finset.univ.filter (fun i : Fin n => i.val < k.val + 1) → Fin n)
        Subtype.val).det)
    (hC_ge : ∀ I : Finset (Fin n),
      |(D.submatrix (Subtype.val : I → Fin n) Subtype.val).det| ≤ C) :
    let μ : Fin n → ℝ := fun i => (s⁻¹) ^ (2 * (n - 1 - i.val))
    let Aκ : Matrix (Fin n) (Fin n) ℝ := D * Matrix.diagonal μ
    let M : ℝ := 2 * C + 1
    let τ : ℕ → ℝ := fun k =>
      if k = 0 then M * (s⁻¹) ^ (2 * (n - 1))
      else if k < n then (s⁻¹) ^ (2 * (n - k) - 1)
      else 0
    ∀ k : ℕ, k ≤ n → 0 < (-1 : ℝ) ^ k * Aκ.charpoly.eval (τ k) := by
  intro μ Aκ M τ k hkn
  have hn1 : 1 ≤ n := by omega
  have hC_pos : 0 < C := by linarith
  have hM_ge : 1 ≤ M := by dsimp [M]; linarith
  have hM_pos : 0 < M := by linarith
  set B : ℝ := ((n : ℝ) + 1) * (2 : ℝ) ^ n * C * M
  have hB_pos : 0 < B := by positivity
  have hs_lt_half : s < 1 / 2 := lt_of_lt_of_le hs_lt (min_le_left _ _)
  have hs_le_one : s ≤ 1 := by linarith
  let Istar : ℕ → Finset (Fin n) := fun k => Finset.univ.filter (fun i : Fin n => i.val < k)
  let E : ℕ → ℕ := fun m => ∑ i ∈ Istar m, (n - 1 - i.val)
  have hE_zero : E 0 = 0 := by
    have : Istar 0 = ∅ := by ext i; simp [Istar]
    simp [E, this]
  have hE_succ : ∀ m : ℕ, m < n → E (m + 1) = E m + (n - 1 - m) := by
    intro m hm
    have hset : Istar (m + 1) = insert (⟨m, hm⟩ : Fin n) (Istar m) := by
      ext i; simp only [Istar, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hi
        by_cases he : i.val = m
        · left; exact Fin.ext he
        · right; omega
      · rintro (rfl | hi) <;> simp; omega
    have hnm : (⟨m, hm⟩ : Fin n) ∉ Istar m := by simp [Istar]
    dsimp [E]; rw [hset, Finset.sum_insert hnm, add_comm]
  have hP_eval : ∀ x : ℝ, Aκ.charpoly.eval x =
      ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * elemSymm Aκ m * x ^ (n - m) := by
    intro x
    have hdeg : Aκ.charpoly.natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    rw [Polynomial.eval_eq_sum_range' (show Aκ.charpoly.natDegree < n + 1 by omega)]
    have hbij : (∑ j ∈ Finset.range (n + 1), Aκ.charpoly.coeff j * x ^ j) =
        ∑ m ∈ Finset.range (n + 1), Aκ.charpoly.coeff (n - m) * x ^ (n - m) := by
      refine Finset.sum_nbij (fun j => n - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        dsimp at hab; omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_range] at hm
        exact ⟨n - m, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp; omega⟩
      · intro j hj
        simp only [Finset.mem_range] at hj
        have : n - (n - j) = j := by omega
        rw [this]
    rw [hbij]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold elemSymm
    have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := neg_one_pow_mul_self m
    calc Aκ.charpoly.coeff (n - m) * x ^ (n - m)
        = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * Aκ.charpoly.coeff (n - m) * x ^ (n - m) := by rw [hsq, one_mul]
      _ = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * Aκ.charpoly.coeff (n - m)) * x ^ (n - m) := by ring
  obtain ⟨helem0, helem_decomp, helem_abs⟩ := hierarchical_elemSymm_bounds hn D hC1 hs_pos hs_le_one hC_ge
  by_cases hk0 : k = 0
  · subst hk0
    simp only [pow_zero, one_mul, τ, ↓reduceIte]
    suffices hpos : 0 < s ^ (2 * n * (n - 1)) / M ^ (n - 1) * Aκ.charpoly.eval (M * (s⁻¹) ^ (2 * (n - 1))) by
      have hfac : 0 < s ^ (2 * n * (n - 1)) / M ^ (n - 1) := by positivity
      exact (mul_pos_iff_of_pos_left hfac).mp hpos
    rw [hP_eval, Finset.mul_sum]
    have hrange : Finset.range (n + 1) =
        insert 0 (insert 1 ((Finset.range (n + 1)).filter (fun m => 2 ≤ m))) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]; omega
    rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hE1 : E 1 = n - 1 := by rw [hE_succ 0 (by omega), hE_zero, zero_add, Nat.sub_zero]
    have hE_le : ∀ m : ℕ, m ≤ n → 2 * E m + 2 * (n - m) * (n - 1) + m * (m - 1) = 2 * n * (n - 1) := by
      intro m
      induction m with
      | zero => intro _; rw [hE_zero]; simp
      | succ r ih =>
        intro hr
        rw [hE_succ r (by omega)]
        have ihr := ih (by omega)
        have h1 : n - r = (n - (r + 1)) + 1 := by omega
        have h2 : (r + 1) * r = r * (r - 1) + 2 * r := by
          cases r with | zero => simp | succ t => simp; ring
        have h3 : n - 1 - r + r = n - 1 := by omega
        rw [h1] at ihr
        have h4 : (r + 1) * (r + 1 - 1) = r * (r - 1) + 2 * r := by simpa using h2
        rw [h4]
        calc 2 * (E r + (n - 1 - r)) + 2 * (n - (r + 1)) * (n - 1) + (r * (r - 1) + 2 * r)
            = 2 * E r + 2 * (n - (r + 1)) * (n - 1) + 2 * (n - 1 - r + r) + r * (r - 1) := by ring
          _ = 2 * E r + 2 * (n - (r + 1)) * (n - 1) + 2 * (n - 1) + r * (r - 1) := by rw [h3]
          _ = 2 * E r + 2 * ((n - (r + 1)) + 1) * (n - 1) + r * (r - 1) := by ring
          _ = 2 * n * (n - 1) := ihr
    have hterm0 : s ^ (2 * n * (n - 1)) / M ^ (n - 1) *
        ((-1 : ℝ) ^ 0 * elemSymm Aκ 0 * (M * (s⁻¹) ^ (2 * (n - 1))) ^ (n - 0)) = M := by
      rw [Nat.sub_zero, pow_zero, one_mul, helem0, one_mul, mul_pow, ← pow_mul, inv_pow]
      have hM_split : M ^ n = M ^ (n - 1) * M := by rw [← pow_succ, Nat.sub_add_cancel hn1]
      rw [hM_split, show 2 * (n - 1) * n = 2 * n * (n - 1) by ring]
      field_simp [pow_ne_zero _ (ne_of_gt hs_pos), pow_ne_zero _ (ne_of_gt hM_pos)]
    have hterm1 : s ^ (2 * n * (n - 1)) / M ^ (n - 1) *
        ((-1 : ℝ) ^ 1 * elemSymm Aκ 1 * (M * (s⁻¹) ^ (2 * (n - 1))) ^ (n - 1)) =
        -(s ^ (2 * E 1) * elemSymm Aκ 1) := by
      rw [pow_one, mul_pow, ← pow_mul, inv_pow, hE1]
      have hexp : s ^ (2 * n * (n - 1)) = s ^ (2 * (n - 1)) * s ^ (2 * (n - 1) * (n - 1)) := by
        rw [← pow_add]
        congr 1
        have h1n : 1 + (n - 1) = n := by omega
        calc 2 * n * (n - 1) = 2 * (1 + (n - 1)) * (n - 1) := by rw [h1n]
          _ = 2 * (n - 1) + 2 * (n - 1) * (n - 1) := by ring
      rw [hexp]
      field_simp [pow_ne_zero _ (ne_of_gt hs_pos), pow_ne_zero _ (ne_of_gt hM_pos)]
    have htail_le : |∑ m ∈ (Finset.range (n + 1)).filter (fun m => 2 ≤ m),
        s ^ (2 * n * (n - 1)) / M ^ (n - 1) *
          ((-1 : ℝ) ^ m * elemSymm Aκ m * (M * (s⁻¹) ^ (2 * (n - 1))) ^ (n - m))| ≤
        (n : ℝ) * (2 : ℝ) ^ n * C * s ^ 2 := by
      calc _ ≤ ∑ m ∈ (Finset.range (n + 1)).filter (fun m => 2 ≤ m),
            |s ^ (2 * n * (n - 1)) / M ^ (n - 1) *
              ((-1 : ℝ) ^ m * elemSymm Aκ m * (M * (s⁻¹) ^ (2 * (n - 1))) ^ (n - m))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ (Finset.range (n + 1)).filter (fun m => 2 ≤ m), (2 : ℝ) ^ n * C * s ^ 2 := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmn : m ≤ n := by have := (Finset.mem_filter.mp hm).1; rw [Finset.mem_range] at this; omega
            have hm2 : 2 ≤ m := (Finset.mem_filter.mp hm).2
            have hpow_id := hE_le m hmn
            have hs_split : s ^ (2 * n * (n - 1)) =
                s ^ (2 * E m) * s ^ (2 * (n - m) * (n - 1)) * s ^ (m * (m - 1)) := by
              rw [← pow_add, ← pow_add, hpow_id]
            have hval : s ^ (2 * n * (n - 1)) / M ^ (n - 1) *
                  ((-1 : ℝ) ^ m * elemSymm Aκ m * (M * (s⁻¹) ^ (2 * (n - 1))) ^ (n - m)) =
                (-1 : ℝ) ^ m * (s ^ (2 * E m) * elemSymm Aκ m) *
                  (M ^ (n - m) / M ^ (n - 1)) * s ^ (m * (m - 1)) := by
              rw [hs_split, mul_pow, ← pow_mul, inv_pow,
                show 2 * (n - 1) * (n - m) = 2 * (n - m) * (n - 1) by ring]
              field_simp [pow_ne_zero _ (ne_of_gt hs_pos), pow_ne_zero _ (ne_of_gt hM_pos)]
            rw [hval, abs_mul, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
              abs_of_pos (div_pos (pow_pos hM_pos _) (pow_pos hM_pos _)),
              abs_of_pos (pow_pos hs_pos _)]
            have hM_le1 : M ^ (n - m) / M ^ (n - 1) ≤ 1 := by
              rw [div_le_one (pow_pos hM_pos _)]
              exact pow_le_pow_right₀ hM_ge (by omega)
            have hm_mul : 2 ≤ m * (m - 1) := by
              have hm1 : 1 ≤ m - 1 := by omega
              simpa using Nat.mul_le_mul hm2 hm1
            have hs_le2 : s ^ (m * (m - 1)) ≤ s ^ 2 :=
              pow_le_pow_of_le_one (le_of_lt hs_pos) hs_le_one hm_mul
            have hea := helem_abs m hmn
            have hstep1 : |s ^ (2 * E m) * elemSymm Aκ m| * (M ^ (n - m) / M ^ (n - 1)) ≤ (2 : ℝ) ^ n * C := by
              calc _ ≤ ((2 : ℝ) ^ n * C) * 1 :=
                    mul_le_mul hea hM_le1 (by positivity) (by positivity)
                _ = (2 : ℝ) ^ n * C := mul_one _
            exact mul_le_mul hstep1 hs_le2 (pow_nonneg (le_of_lt hs_pos) _) (by positivity)
        _ ≤ (n : ℝ) * (2 : ℝ) ^ n * C * s ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard_le : ((Finset.range (n + 1)).filter (fun m => 2 ≤ m)).card ≤ n := by
              have hsub : (Finset.range (n + 1)).filter (fun m => 2 ≤ m) ⊆
                  (Finset.range (n + 1)).erase 0 := by
                intro m hm; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hm ⊢; omega
              calc _ ≤ ((Finset.range (n + 1)).erase 0).card := Finset.card_le_card hsub
                _ = n := by rw [Finset.card_erase_of_mem (by simp), Finset.card_range]; omega
            have hcard_r : (((Finset.range (n + 1)).filter (fun m => 2 ≤ m)).card : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast hcard_le
            calc (((Finset.range (n + 1)).filter (fun m => 2 ≤ m)).card : ℝ) * ((2 : ℝ) ^ n * C * s ^ 2)
                ≤ (n : ℝ) * ((2 : ℝ) ^ n * C * s ^ 2) := mul_le_mul_of_nonneg_right hcard_r (by positivity)
              _ = (n : ℝ) * (2 : ℝ) ^ n * C * s ^ 2 := by ring
    rw [hterm0, hterm1]
    have h1_bound := helem_decomp 1 le_rfl hn1
    have hdet1_le := hC_ge (Istar 1)
    have he1_le : s ^ (2 * E 1) * elemSymm Aκ 1 ≤ C + (2 : ℝ) ^ n * C * s ^ 2 := by
      have h1 := (abs_sub_le_iff.mp h1_bound).1
      have h2 := (abs_le.mp hdet1_le).2
      linarith
    have htail_ge := (abs_le.mp htail_le).1
    have herr : ((n : ℝ) + 1) * (2 : ℝ) ^ n * C * s ^ 2 < 1 := by
      have hs_lt_B : s < 1 / (2 * B) := lt_of_lt_of_le hs_lt (le_trans (min_le_right _ _) (min_le_right _ _))
      have h2Bs : 2 * B * s < 1 := by
        have := (lt_div_iff₀ (show (0 : ℝ) < 2 * B by positivity)).mp hs_lt_B
        linarith
      have hss : s ^ 2 ≤ s := by
        calc s ^ 2 = s * s := sq s
          _ ≤ 1 * s := mul_le_mul_of_nonneg_right hs_le_one (le_of_lt hs_pos)
          _ = s := one_mul s
      have hBge : ((n : ℝ) + 1) * (2 : ℝ) ^ n * C ≤ B := by
        dsimp [B]
        calc ((n : ℝ) + 1) * (2 : ℝ) ^ n * C = ((n : ℝ) + 1) * (2 : ℝ) ^ n * C * 1 := (mul_one _).symm
          _ ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ n * C * M := mul_le_mul_of_nonneg_left hM_ge (by positivity)
      have hBs : B * s < 1 / 2 := by linarith
      have h1 : ((n : ℝ) + 1) * (2 : ℝ) ^ n * C * s ^ 2 ≤ B * s :=
        mul_le_mul hBge hss (sq_nonneg s) (le_of_lt hB_pos)
      linarith
    dsimp [M] at *
    linarith
  · by_cases hkn_eq : k = n
    · rw [hkn_eq]
      have hn0 : n ≠ 0 := by omega
      simp only [τ, hn0, lt_self_iff_false, ↓reduceIte]
      rw [hP_eval]
      have hsum : (∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * elemSymm Aκ m * (0 : ℝ) ^ (n - m)) =
          (-1 : ℝ) ^ n * elemSymm Aκ n := by
        rw [Finset.sum_eq_single n]
        · simp
        · intro m hm hne
          rw [Finset.mem_range] at hm
          rw [zero_pow (by omega), mul_zero]
        · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hmem
      rw [hsum, ← mul_assoc, neg_one_pow_mul_self, one_mul]
      suffices hpos : 0 < s ^ (2 * E n) * elemSymm Aκ n from
        (mul_pos_iff_of_pos_left (pow_pos hs_pos _)).mp hpos
      have hdec := helem_decomp n hn1 le_rfl
      have hc := hc_le ⟨n - 1, by omega⟩
      have hIn : Istar (n - 1 + 1) = Istar n := by rw [Nat.sub_add_cancel hn1]
      change c ≤ (D.submatrix (Subtype.val : Istar (n - 1 + 1) → Fin n) Subtype.val).det at hc
      rw [hIn] at hc
      have herr : (2 : ℝ) ^ n * C * s ^ 2 < c := by
        have hs_lt_c : s < c / (2 * B) := lt_of_lt_of_le hs_lt (le_trans (min_le_right _ _) (min_le_left _ _))
        have h2Bs : 2 * B * s < c := by
          have := (lt_div_iff₀ (show (0 : ℝ) < 2 * B by positivity)).mp hs_lt_c; linarith
        have hss : s ^ 2 ≤ s := by
          calc s ^ 2 = s * s := sq s
            _ ≤ 1 * s := mul_le_mul_of_nonneg_right hs_le_one (le_of_lt hs_pos)
            _ = s := one_mul s
        have hBge : (2 : ℝ) ^ n * C ≤ B := by
          dsimp [B]
          have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n by positivity]
          calc (2 : ℝ) ^ n * C = 1 * ((2 : ℝ) ^ n * C) * 1 := by ring
            _ ≤ ((n : ℝ) + 1) * ((2 : ℝ) ^ n * C) * M := by
                have ha : 1 * ((2 : ℝ) ^ n * C) ≤ ((n : ℝ) + 1) * ((2 : ℝ) ^ n * C) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
                exact mul_le_mul ha hM_ge zero_le_one (by positivity)
            _ = ((n : ℝ) + 1) * (2 : ℝ) ^ n * C * M := by ring
        have h1 : (2 : ℝ) ^ n * C * s ^ 2 ≤ B * s :=
          mul_le_mul hBge hss (sq_nonneg s) (le_of_lt hB_pos)
        linarith [mul_pos hB_pos hs_pos]
      linarith [(abs_sub_le_iff.mp hdec).2]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hklt : k < n := lt_of_le_of_ne hkn hkn_eq
      simp only [τ, hk0, hklt, ↓reduceIte]
      let Fk : ℕ → ℕ := fun m => 2 * E m + (n - m) * (2 * (n - k) - 1)
      have hFk_max : ∀ m : ℕ, m ≤ n → m ≠ k → Fk m + 1 ≤ Fk k := by
        have hstep_up : ∀ r : ℕ, r < k → Fk r + 1 ≤ Fk (r + 1) := by
          intro r hr
          dsimp [Fk]
          rw [hE_succ r (by omega)]
          have h1 : n - r = (n - (r + 1)) + 1 := by omega
          rw [h1, Nat.add_mul, one_mul]
          omega
        have hstep_dn : ∀ r : ℕ, k ≤ r → r < n → Fk (r + 1) + 1 ≤ Fk r := by
          intro r hr hrn
          dsimp [Fk]
          rw [hE_succ r hrn]
          have h1 : n - r = (n - (r + 1)) + 1 := by omega
          rw [h1, Nat.add_mul, one_mul]
          omega
        intro m hmn hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨d, hd⟩ : ∃ d : ℕ, k = m + d + 1 := ⟨k - m - 1, by omega⟩
          have hchain : ∀ t : ℕ, m + t + 1 ≤ k → Fk m + 1 ≤ Fk (m + t + 1) := by
            intro t
            induction t with
            | zero => intro _; exact hstep_up m (by omega)
            | succ t ih =>
              intro ht
              have h1 := ih (by omega)
              have h2 := hstep_up (m + t + 1) (by omega)
              rw [show m + (t + 1) + 1 = (m + t + 1) + 1 by omega]
              omega
          rw [hd]; exact hchain d (by omega)
        · obtain ⟨d, hd⟩ : ∃ d : ℕ, m = k + d + 1 := ⟨m - k - 1, by omega⟩
          have hchain : ∀ t : ℕ, k + t + 1 ≤ n → Fk (k + t + 1) + 1 ≤ Fk k := by
            intro t
            induction t with
            | zero => intro _; exact hstep_dn k le_rfl (by omega)
            | succ t ih =>
              intro ht
              have h1 := ih (by omega)
              have h2 := hstep_dn (k + t + 1) (by omega) (by omega)
              rw [show k + (t + 1) + 1 = (k + t + 1) + 1 by omega]
              omega
          rw [hd]; exact hchain d (by omega)
      suffices hpos : 0 < s ^ (Fk k) * ((-1 : ℝ) ^ k * Aκ.charpoly.eval ((s⁻¹) ^ (2 * (n - k) - 1))) from
        (mul_pos_iff_of_pos_left (pow_pos hs_pos _)).mp hpos
      rw [hP_eval, Finset.mul_sum, Finset.mul_sum]
      have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hk_mem]
      have hmain : s ^ (Fk k) * ((-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * elemSymm Aκ k *
          ((s⁻¹) ^ (2 * (n - k) - 1)) ^ (n - k))) =
          s ^ (2 * E k) * elemSymm Aκ k := by
        have hsign1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := neg_one_pow_mul_self k
        dsimp [Fk]
        rw [pow_add, ← pow_mul, inv_pow, mul_comm (2 * (n - k) - 1) (n - k)]
        calc s ^ (2 * E k) * s ^ ((n - k) * (2 * (n - k) - 1)) *
              ((-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * elemSymm Aκ k * (s ^ ((n - k) * (2 * (n - k) - 1)))⁻¹))
            = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (s ^ (2 * E k) * elemSymm Aκ k) *
              (s ^ ((n - k) * (2 * (n - k) - 1)) * (s ^ ((n - k) * (2 * (n - k) - 1)))⁻¹) := by ring
          _ = 1 * (s ^ (2 * E k) * elemSymm Aκ k) * 1 := by
              rw [hsign1, mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hs_pos))]
          _ = s ^ (2 * E k) * elemSymm Aκ k := by ring
      rw [hmain]
      have htail_le : |∑ m ∈ (Finset.range (n + 1)).erase k,
          s ^ (Fk k) * ((-1 : ℝ) ^ k * ((-1 : ℝ) ^ m * elemSymm Aκ m *
            ((s⁻¹) ^ (2 * (n - k) - 1)) ^ (n - m)))| ≤
          (n : ℝ) * (2 : ℝ) ^ n * C * s := by
        calc _ ≤ ∑ m ∈ (Finset.range (n + 1)).erase k,
              |s ^ (Fk k) * ((-1 : ℝ) ^ k * ((-1 : ℝ) ^ m * elemSymm Aκ m *
                ((s⁻¹) ^ (2 * (n - k) - 1)) ^ (n - m)))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m ∈ (Finset.range (n + 1)).erase k, (2 : ℝ) ^ n * C * s := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hne : m ≠ k := (Finset.mem_erase.mp hm).1
              have hmn : m ≤ n := by
                have := Finset.mem_range.mp (Finset.mem_erase.mp hm).2; omega
              have hexp := hFk_max m hmn hne
              have hs_split : s ^ (Fk k) = s ^ (Fk k - Fk m) * s ^ (2 * E m) *
                  s ^ ((n - m) * (2 * (n - k) - 1)) := by
                rw [← pow_add, ← pow_add, add_assoc]
                have : Fk k - Fk m + Fk m = Fk k := Nat.sub_add_cancel (by omega)
                simpa [Fk] using congr_arg (fun e => s ^ e) this.symm
              have hval : s ^ (Fk k) * ((-1 : ℝ) ^ k * ((-1 : ℝ) ^ m * elemSymm Aκ m *
                    ((s⁻¹) ^ (2 * (n - k) - 1)) ^ (n - m))) =
                  (-1 : ℝ) ^ k * (-1 : ℝ) ^ m * (s ^ (2 * E m) * elemSymm Aκ m) *
                    s ^ (Fk k - Fk m) := by
                rw [hs_split, ← pow_mul, inv_pow, mul_comm (2 * (n - k) - 1) (n - m)]
                field_simp [pow_ne_zero _ (ne_of_gt hs_pos)]
              rw [hval, abs_mul, abs_mul, abs_mul, abs_neg_one_pow, abs_neg_one_pow,
                one_mul, one_mul, abs_of_pos (pow_pos hs_pos _)]
              have hs_le : s ^ (Fk k - Fk m) ≤ s := by
                simpa using pow_le_pow_of_le_one (le_of_lt hs_pos) hs_le_one (show 1 ≤ Fk k - Fk m by omega)
              exact mul_le_mul (helem_abs m hmn) hs_le (pow_nonneg (le_of_lt hs_pos) _) (by positivity)
          _ = (n : ℝ) * (2 : ℝ) ^ n * C * s := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hk_mem,
                Finset.card_range]
              simp [mul_assoc]
      have hdec := helem_decomp k hk1 hkn
      have hc := hc_le ⟨k - 1, by omega⟩
      have hIk : Istar (k - 1 + 1) = Istar k := by rw [Nat.sub_add_cancel hk1]
      change c ≤ (D.submatrix (Subtype.val : Istar (k - 1 + 1) → Fin n) Subtype.val).det at hc
      rw [hIk] at hc
      have htail_ge := (abs_le.mp htail_le).1
      have hss : s ^ 2 ≤ s := by
        calc s ^ 2 = s * s := sq s
          _ ≤ 1 * s := mul_le_mul_of_nonneg_right hs_le_one (le_of_lt hs_pos)
          _ = s := one_mul s
      have herr : ((n : ℝ) + 1) * (2 : ℝ) ^ n * C * s < c := by
        have hs_lt_c : s < c / (2 * B) := lt_of_lt_of_le hs_lt (le_trans (min_le_right _ _) (min_le_left _ _))
        have h2Bs : 2 * B * s < c := by
          have := (lt_div_iff₀ (show (0 : ℝ) < 2 * B by positivity)).mp hs_lt_c; linarith
        have hBge : ((n : ℝ) + 1) * (2 : ℝ) ^ n * C ≤ B := by
          dsimp [B]
          calc ((n : ℝ) + 1) * (2 : ℝ) ^ n * C = ((n : ℝ) + 1) * (2 : ℝ) ^ n * C * 1 := (mul_one _).symm
            _ ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ n * C * M := mul_le_mul_of_nonneg_left hM_ge (by positivity)
        have h1 : ((n : ℝ) + 1) * (2 : ℝ) ^ n * C * s ≤ B * s :=
          mul_le_mul_of_nonneg_right hBge (le_of_lt hs_pos)
        linarith [mul_pos hB_pos hs_pos]
      have hdec_s : (2 : ℝ) ^ n * C * s ^ 2 ≤ (2 : ℝ) ^ n * C * s :=
        mul_le_mul_of_nonneg_left hss (by positivity)
      linarith [(abs_sub_le_iff.mp hdec).2]

/-- Fixed-site hierarchical lower-bound sequence (Part 2, conjunct 3). -/
lemma fixed_site_hierarchical_sequence {n : ℕ} (hn : 2 ≤ n) (η : ℝ) (hη0 : 0 < η)
    (hηlt : η < kappa0 + ((n : ℝ) - 1) * Real.pi) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      let β : Fin n → ℝ := fun i => Real.arctan ((ε ^ (n - 1 - i.val))⁻¹)
      IsInterior (alphaStar n) β ∧
        ∀ κ : ℝ, 0 < κ → κ ≤ kappa0 + ((n : ℝ) - 1) * Real.pi - η →
          IsStableMatrix (influenceMat (alphaStar n) β κ) ∧
            ∃ r : Fin n → ℝ, StrictMono r ∧ (∀ i, 0 < r i) ∧
              (influenceMat (alphaStar n) β κ).charpoly =
                ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i)) := by
  have hn1 : 1 ≤ n := by omega
  set κT : ℝ := kappa0 + ((n : ℝ) - 1) * Real.pi - η
  have hκT_pos : 0 < κT := by dsimp [κT]; linarith
  obtain ⟨⟨c, hc_pos, hc_le⟩, ⟨C, hC1, hC_ge⟩⟩ :=
    rescaledDeltaMat_minor_bounds hn hκT_pos (by dsimp [κT]; linarith)
  have hC_pos : 0 < C := by linarith
  set M : ℝ := 2 * C + 1
  have hM_ge : 1 ≤ M := by dsimp [M]; linarith
  set B : ℝ := ((n : ℝ) + 1) * (2 : ℝ) ^ n * C * M
  have hB_pos : 0 < B := by positivity
  set s₀ : ℝ := min (1 / 2) (min (c / (2 * B)) (1 / (2 * B)))
  have hs₀_pos : 0 < s₀ := by
    dsimp [s₀]; exact lt_min (by norm_num) (lt_min (div_pos hc_pos (by positivity)) (div_pos one_pos (by positivity)))
  refine ⟨s₀ ^ 2, by positivity, fun ε hε0 hεlt => ?_⟩
  let β : Fin n → ℝ := fun i => Real.arctan ((ε ^ (n - 1 - i.val))⁻¹)
  have hβ_int : IsInterior (alphaStar n) β := by
    refine ⟨alphaStar_strictMono hn1, fun i => ⟨alphaStar_pos hn1 i, alphaStar_le_one hn1 i⟩,
      fun i hi => ⟨alphaStar_last hi, ?_⟩, fun i hi => ?_⟩
    · have hsub : n - 1 - i.val = 0 := by omega
      simp [β, hsub, Real.arctan_one]
    · refine ⟨?_, Real.arctan_lt_pi_div_two _⟩
      dsimp [β]
      rw [← Real.arctan_zero]
      exact Real.arctan_strictMono (by positivity)
  refine ⟨hβ_int, fun κ hκ0 hκle => ?_⟩
  set s : ℝ := Real.sqrt ε
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hε0
  have hs_sq : s ^ 2 = ε := Real.sq_sqrt (le_of_lt hε0)
  have hs_lt : s < s₀ := by
    have : s ^ 2 < s₀ ^ 2 := by rw [hs_sq]; exact hεlt
    nlinarith [hs_pos, hs₀_pos]
  have hs_lt_half : s < 1 / 2 := lt_of_lt_of_le hs_lt (min_le_left _ _)
  let μ : Fin n → ℝ := fun i => (s⁻¹) ^ (2 * (n - 1 - i.val))
  have hμ_eq : ∀ i : Fin n, Real.tan (β i) = μ i := fun i => by
    dsimp [μ, β]; rw [Real.tan_arctan, ← hs_sq, ← pow_mul, inv_pow]
  set Aκ : Matrix (Fin n) (Fin n) ℝ := rescaledDeltaMat (alphaStar n) κ * Matrix.diagonal μ
  set P : Polynomial ℝ := Aκ.charpoly
  have hκ_mem : κ ∈ Set.Icc (0 : ℝ) κT := ⟨le_of_lt hκ0, hκle⟩
  let τ : ℕ → ℝ := fun k =>
    if k = 0 then M * (s⁻¹) ^ (2 * (n - 1))
    else if k < n then (s⁻¹) ^ (2 * (n - k) - 1)
    else 0
  have hτ_strictAnti : ∀ k : Fin n, τ (k.val + 1) < τ k.val := by
    intro k
    by_cases hk0 : k.val = 0
    · rw [hk0]
      have h1lt : 1 < n := by omega
      simp only [τ, ↓reduceIte, h1lt]
      have hpow : (s⁻¹) ^ (2 * (n - 1) - 1) < (s⁻¹) ^ (2 * (n - 1)) := by
        apply pow_lt_pow_right₀ (by rw [one_lt_inv₀ hs_pos]; linarith) (by omega)
      have hpos : 0 < (s⁻¹) ^ (2 * (n - 1)) := by positivity
      calc (s⁻¹) ^ (2 * (n - 1) - 1) < (s⁻¹) ^ (2 * (n - 1)) := hpow
        _ = 1 * (s⁻¹) ^ (2 * (n - 1)) := (one_mul _).symm
        _ ≤ M * (s⁻¹) ^ (2 * (n - 1)) := mul_le_mul_of_nonneg_right hM_ge (le_of_lt hpos)
    · by_cases hklast : k.val + 1 < n
      · have hklt : k.val < n := k.isLt
        simp only [τ, hk0, Nat.succ_ne_zero, hklt, hklast, ↓reduceIte]
        apply pow_lt_pow_right₀ (by rw [one_lt_inv₀ hs_pos]; linarith) (by omega)
      · have hklt : k.val < n := k.isLt
        simp only [τ, hk0, Nat.succ_ne_zero, hklt, hklast, ↓reduceIte]
        positivity
  have hsign : ∀ k : ℕ, k ≤ n → 0 < (-1 : ℝ) ^ k * P.eval (τ k) :=
    hierarchical_charpoly_sign hn (rescaledDeltaMat (alphaStar n) κ) hc_pos hC1 hs_pos hs_lt
      (fun k => hc_le k κ hκ_mem) (fun I => hC_ge I κ hκ_mem)
  have hex_root : ∀ i : Fin n, ∃ ρ : ℝ, τ (n - i.val) < ρ ∧ ρ < τ (n - 1 - i.val) ∧ P.eval ρ = 0 := by
    intro i
    set a := τ (n - i.val)
    set b := τ (n - 1 - i.val)
    have hab : a < b := by
      have hEq : n - i.val = (n - 1 - i.val) + 1 := by omega
      dsimp [a, b]; rw [hEq]
      exact hτ_strictAnti ⟨n - 1 - i.val, by omega⟩
    have hPa := hsign (n - i.val) (by omega)
    have hPb := hsign (n - 1 - i.val) (by omega)
    have hcont : ContinuousOn (fun x => P.eval x) (Set.Icc a b) := by
      have hP_cont : Continuous (fun x : ℝ => P.eval x) := by
        have hfun : (fun x : ℝ => P.eval x) = fun x => ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * x ^ j :=
          funext fun x => Polynomial.eval_eq_sum_range x
        rw [hfun]
        exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_pow j)
      exact hP_cont.continuousOn
    have hopp : P.eval a < 0 ∧ 0 < P.eval b ∨ 0 < P.eval a ∧ P.eval b < 0 := by
      have hEq : n - i.val = (n - 1 - i.val) + 1 := by omega
      change 0 < (-1 : ℝ) ^ (n - i.val) * P.eval a at hPa
      change 0 < (-1 : ℝ) ^ (n - 1 - i.val) * P.eval b at hPb
      rw [hEq, pow_succ] at hPa
      rcases lt_or_gt_of_ne (pow_ne_zero (n - 1 - i.val) (by norm_num : (-1 : ℝ) ≠ 0)) with hneg | hpos
      · right; exact ⟨by nlinarith, by nlinarith⟩
      · left; exact ⟨by nlinarith, by nlinarith⟩
    rcases hopp with ⟨ha_neg, hb_pos⟩ | ⟨ha_pos, hb_neg⟩
    · obtain ⟨ρ, hρ_mem, hρ_eq⟩ := intermediate_value_Icc (le_of_lt hab) hcont ⟨le_of_lt ha_neg, le_of_lt hb_pos⟩
      refine ⟨ρ, lt_of_le_of_ne hρ_mem.1 (fun e => by rw [← e] at hρ_eq; linarith),
        lt_of_le_of_ne hρ_mem.2 (fun e => by rw [e] at hρ_eq; linarith), hρ_eq⟩
    · obtain ⟨ρ, hρ_mem, hρ_eq⟩ := intermediate_value_Icc' (le_of_lt hab) hcont ⟨le_of_lt hb_neg, le_of_lt ha_pos⟩
      refine ⟨ρ, lt_of_le_of_ne hρ_mem.1 (fun e => by rw [← e] at hρ_eq; linarith),
        lt_of_le_of_ne hρ_mem.2 (fun e => by rw [e] at hρ_eq; linarith), hρ_eq⟩
  choose ρ hρ_gt hρ_lt hρ_root using hex_root
  have hρ_mono : StrictMono ρ := by
    intro i j hij
    have hτ_le : ∀ q p : ℕ, p ≤ q → q ≤ n → τ q ≤ τ p := by
      intro q
      induction q with
      | zero => intro p hpq _; exact le_of_eq (congrArg τ (Nat.eq_zero_of_le_zero hpq).symm)
      | succ t ih =>
        intro p hpq hqn
        by_cases hpe : p = t + 1
        · rw [hpe]
        · exact le_trans (le_of_lt (hτ_strictAnti ⟨t, by omega⟩)) (ih p (by omega) (by omega))
    have hle : τ (n - 1 - i.val) ≤ τ (n - j.val) :=
      hτ_le (n - 1 - i.val) (n - j.val) (by have : i.val < j.val := hij; omega) (by omega)
    exact lt_of_lt_of_le (hρ_lt i) (le_trans hle (le_of_lt (hρ_gt j)))
  have hρ_pos : ∀ i : Fin n, 0 < ρ i := by
    intro i
    have hnn : 0 ≤ τ (n - i.val) := by
      dsimp [τ]; split_ifs <;> positivity
    exact lt_of_le_of_lt hnn (hρ_gt i)
  let r : Fin n → ℝ := fun i => κ ^ 3 * ρ i
  have hr_mono : StrictMono r := fun i j hij => mul_lt_mul_of_pos_left (hρ_mono hij) (pow_pos hκ0 3)
  have hr_pos : ∀ i : Fin n, 0 < r i := fun i => mul_pos (pow_pos hκ0 3) (hρ_pos i)
  have hM_smul : influenceMat (alphaStar n) β κ = (κ ^ 3) • Aκ := by
    ext i j
    simp only [influenceMat, Aκ, rescaledDeltaMat, ne_of_gt hκ0, ↓reduceIte,
      Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul, hμ_eq]
    have hne : κ ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hκ0)
    field_simp [hne]
  have hchar_eq : (influenceMat (alphaStar n) β κ).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i)) := by
    apply eq_prod_X_sub_C_of_roots (Matrix.charpoly_monic _)
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]) hr_mono
    intro i
    have hne : κ ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hκ0)
    have hC : Polynomial.aeval ((r i : ℝ) : ℂ) (influenceMat (alphaStar n) β κ).charpoly = 0 := by
      rw [hM_smul, aeval_charpoly_smul Aκ hne]
      have hdiv : ((κ ^ 3 : ℝ) : ℂ)⁻¹ * ((r i : ℝ) : ℂ) = ((ρ i : ℝ) : ℂ) := by
        dsimp [r]; push_cast
        have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hκ0)
        field_simp [hκc]
      rw [hdiv, show Aκ.charpoly = P from rfl, aeval_real_ofReal P (ρ i), hρ_root i,
        Complex.ofReal_zero, mul_zero]
    rw [aeval_real_ofReal (influenceMat (alphaStar n) β κ).charpoly (r i)] at hC
    exact Complex.ofReal_eq_zero.mp hC
  exact ⟨isStableMatrix_of_distinct_pos_roots hr_mono hr_pos hchar_eq, r, hr_mono, hr_pos, hchar_eq⟩

/-! ### Step 2.3: Arithmetic-progression determinant (2.4) and interior non-attainment at `α*` -/

/-- Exact determinant (2.4): `det Δ(a, a + π, …, a + (m - 1)π) = π^(m - 1) Δ₁(a)`. -/
lemma det_deltaMat_arith_pi : ∀ (m : ℕ) (_hm : 1 ≤ m) (a : ℝ),
    (deltaMat (fun i : Fin m => a + (i.val : ℝ) * Real.pi)).det =
      Real.pi ^ (m - 1) * Delta1 a := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ k ih =>
    intro _ a
    cases k with
    | zero =>
      rw [Matrix.det_fin_one]
      unfold deltaMat Delta1
      simp
    | succ r =>
      -- Dimension is r + 2 ≥ 2; add column (r) to column (r + 1)
      let x : Fin (r + 2) → ℝ := fun i => a + (i.val : ℝ) * Real.pi
      set M : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ := deltaMat x
      let last : Fin (r + 2) := Fin.last (r + 1)
      let prev : Fin (r + 2) := (Fin.last r).castSucc
      have hne_lp : last ≠ prev := by
        intro e; have := congr_arg Fin.val e; simp [last, prev] at this
      let M' : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ :=
        M.updateCol last (fun i => M i last + M i prev)
      have hdet_eq : M.det = M'.det := by
        have := Matrix.det_updateCol_add_smul_self M hne_lp (1 : ℝ)
        simpa [M', one_smul] using this.symm
      rw [hdet_eq]
      -- Compute the last column of M': 0 for i < r + 1, π for i = r + 1
      have hcol_last : ∀ i : Fin (r + 2), M' i last = if i = last then Real.pi else 0 := by
        intro i
        dsimp [M']
        rw [Matrix.updateCol_self]
        by_cases hil : i = last
        · subst hil
          simp only [↓reduceIte, M, deltaMat, Matrix.of_apply, le_refl]
          have hnot : ¬(last ≤ prev) := by
            intro hle; have : r + 1 ≤ r := hle; omega
          simp only [hnot, ↓reduceIte]
          have hstep : x last = x prev + Real.pi := by
            simp only [x, last, prev, Fin.val_last, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
            ring
          rw [hstep, sub_self, Real.sin_zero, add_zero, Real.sin_add_pi, Real.cos_add_pi]
          ring
        · simp only [hil, ↓reduceIte, M, deltaMat, Matrix.of_apply]
          have hi_le_p : i ≤ prev := by
            show i.val ≤ r
            have hlt : i.val < r + 2 := i.isLt
            have hne' : i.val ≠ r + 1 := fun e => hil (Fin.ext e)
            omega
          have hi_le_l : i ≤ last := Fin.le_last i
          simp only [hi_le_l, hi_le_p, ↓reduceIte]
          have hstep : x last = x prev + Real.pi := by
            simp only [x, last, prev, Fin.val_last, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
            ring
          have hsub : x i - (x prev + Real.pi) = (x i - x prev) - Real.pi := by ring
          rw [hstep, hsub, Real.sin_add_pi, Real.cos_add_pi, Real.sin_sub_pi]
          ring
      -- Expand M'.det along column `last` via Matrix.det_succ_column
      rw [Matrix.det_succ_column M' last]
      rw [Finset.sum_eq_single last]
      · have hsign_last : (-1 : ℝ) ^ ((last : ℕ) + (last : ℕ)) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        have hsub_eq : M'.submatrix last.succAbove last.succAbove =
            deltaMat (fun i : Fin (r + 1) => a + (i.val : ℝ) * Real.pi) := by
          ext i j
          have hne_j : last.succAbove j ≠ last := Fin.succAbove_ne last j
          have hval : ∀ k : Fin (r + 1), (last.succAbove k).val = k.val := fun k => by
            simp [last, Fin.succAbove_last]
          simp only [M', Matrix.submatrix_apply, Matrix.updateCol_ne hne_j, M, deltaMat, Matrix.of_apply]
          have hiff : last.succAbove i ≤ last.succAbove j ↔ i ≤ j := by
            change (last.succAbove i).val ≤ (last.succAbove j).val ↔ i.val ≤ j.val
            rw [hval, hval]
          simp only [hiff, x, hval]
        rw [hcol_last last]
        simp only [↓reduceIte, hsign_last, one_mul, hsub_eq, ih (by omega) a, Nat.add_sub_cancel]
        rw [pow_succ']
        ring
      · intro i _ hne
        rw [hcol_last i]
        simp only [hne, ↓reduceIte, mul_zero, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ last) hmem

/-- Interior non-attainment at `α*` for `n ≥ 2` (exact `e_n = 0`, `e_{n-1} < 0`, and `κ_crit < κ₀ + (n - 1)π`). -/
lemma interior_non_attainment_at_alphaStar {n : ℕ} (hn : 2 ≤ n) (β : Fin n → ℝ)
    (hint : IsInterior (alphaStar n) β) :
    elemSymm (influenceMat (alphaStar n) β (kappa0 + ((n : ℝ) - 1) * Real.pi)) n = 0 ∧
    elemSymm (influenceMat (alphaStar n) β (kappa0 + ((n : ℝ) - 1) * Real.pi)) (n - 1) =
      (∏ j ∈ Finset.univ.filter (fun j : Fin n => 0 < j.val ∧ j.val + 1 < n), Real.tan (β j)) *
        Real.pi ^ (n - 1) * Real.cos kappa0 ∧
    elemSymm (influenceMat (alphaStar n) β (kappa0 + ((n : ℝ) - 1) * Real.pi)) (n - 1) < 0 ∧
    kappaCritStrict (alphaStar n) β < kappa0 + ((n : ℝ) - 1) * Real.pi := by
  have hn1 : 1 ≤ n := by omega
  set κbar : ℝ := kappa0 + ((n : ℝ) - 1) * Real.pi
  have hκbar_pos : 0 < κbar := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    nlinarith [kappa0_pos, Real.pi_pos]
  let xstar : Fin n → ℝ := fun i => κbar * alphaStar n i
  have hxstar_eq : ∀ i : Fin n, xstar i = kappa0 + (i.val : ℝ) * Real.pi := by
    intro i
    dsimp [xstar, alphaStar, κbar]
    exact mul_div_cancel₀ _ (ne_of_gt hκbar_pos)
  -- Row 0 of deltaMat xstar is identically zero
  have hrow0 : ∀ j : Fin n, deltaMat xstar ⟨0, hn1⟩ j = 0 := by
    intro j
    unfold deltaMat
    have h0le : (⟨0, hn1⟩ : Fin n) ≤ j := Nat.zero_le j.val
    simp only [Matrix.of_apply, h0le, ↓reduceIte, hxstar_eq, Nat.cast_zero, zero_mul, add_zero]
    have hsub : kappa0 - (kappa0 + (j.val : ℝ) * Real.pi) = -((j.val : ℝ) * Real.pi) := by ring
    rw [hsub, Real.sin_neg, sin_nat_mul_pi, neg_zero, add_zero,
      sin_add_nat_mul_pi, cos_add_nat_mul_pi]
    have hd0 := Delta1_kappa0
    unfold Delta1 at hd0
    calc (-1 : ℝ) ^ j.val * Real.sin kappa0 - kappa0 * ((-1 : ℝ) ^ j.val * Real.cos kappa0)
        = (-1 : ℝ) ^ j.val * (Real.sin kappa0 - kappa0 * Real.cos kappa0) := by ring
      _ = 0 := by rw [hd0, mul_zero]
  have hdet0 : (deltaMat xstar).det = 0 := by
    rw [Matrix.det_eq_zero_of_row_eq_zero ⟨0, hn1⟩ hrow0]
  have hen0 : elemSymm (influenceMat (alphaStar n) β κbar) n = 0 := by
    rw [elemSymm_n_eq_det]
    unfold influenceMat
    rw [Matrix.det_mul, show (fun i => κbar * alphaStar n i) = xstar from rfl, hdet0, zero_mul]
  -- Compute e_{n - 1} using elemSymm_mul_diagonal
  set I1 : Finset (Fin n) := Finset.univ.erase ⟨0, hn1⟩
  have hI1_mem : I1 ∈ Finset.powersetCard (n - 1) (Finset.univ : Finset (Fin n)) := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hen1 : elemSymm (influenceMat (alphaStar n) β κbar) (n - 1) =
      (∏ j ∈ Finset.univ.filter (fun j : Fin n => 0 < j.val ∧ j.val + 1 < n), Real.tan (β j)) *
        Real.pi ^ (n - 1) * Real.cos kappa0 := by
    unfold influenceMat
    rw [elemSymm_mul_diagonal _ _ (Nat.sub_le n 1)]
    rw [Finset.sum_eq_single I1]
    · -- Evaluate ∏_{i ∈ I1} tan(β i) and det (deltaMat xstar)_{I1, I1}
      have hprod_tan : (∏ i ∈ I1, Real.tan (β i)) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin n => 0 < j.val ∧ j.val + 1 < n), Real.tan (β j) := by
        let last : Fin n := ⟨n - 1, by omega⟩
        have hlast_mem : last ∈ I1 := by
          simp only [I1, Finset.mem_erase, Finset.mem_univ, and_true]
          intro e; have := congr_arg Fin.val e; simp [last] at this; omega
        rw [← Finset.mul_prod_erase I1 _ hlast_mem]
        have htan_last : Real.tan (β last) = 1 := by
          have := (hint.2.2.1 last (by dsimp [last]; omega)).2
          rw [this, Real.tan_pi_div_four]
        rw [htan_last, one_mul]
        congr 1
        ext j
        simp only [I1, Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨hnl, hn0⟩
          have h1 : j.val ≠ n - 1 := fun e => hnl (Fin.ext (by dsimp [last]; exact e))
          have h2 : j.val ≠ 0 := fun e => hn0 (Fin.ext (by exact e))
          have hjlt : j.val < n := j.isLt
          exact ⟨by omega, by omega⟩
        · rintro ⟨h0, hlt⟩
          refine ⟨fun e => ?_, fun e => ?_⟩
          · have hj : j.val = n - 1 := by simpa [last] using congr_arg Fin.val e
            omega
          · have hj : j.val = 0 := by simpa using congr_arg Fin.val e
            omega
      have hdet_I1 : ((deltaMat xstar).submatrix (Subtype.val : I1 → Fin n) Subtype.val).det =
          Real.pi ^ (n - 1) * Real.cos kappa0 := by
        let e : Fin (n - 1) ≃ I1 :=
          { toFun := fun j => ⟨⟨j.val + 1, by omega⟩, by
              simp only [I1, Finset.mem_erase, Finset.mem_univ, and_true]
              intro h; have := congr_arg Fin.val h; simp at this⟩
            invFun := fun i => ⟨i.val.val - 1, by
              have hne : i.val ≠ ⟨0, hn1⟩ := (Finset.mem_erase.mp i.2).1
              have : i.val.val ≠ 0 := fun h => hne (Fin.ext h)
              omega⟩
            left_inv := fun j => Fin.ext (by simp)
            right_inv := fun i => Subtype.ext (Fin.ext (by
              have hne : i.val ≠ ⟨0, hn1⟩ := (Finset.mem_erase.mp i.2).1
              have : i.val.val ≠ 0 := fun h => hne (Fin.ext h)
              dsimp; omega)) }
        rw [← Matrix.det_reindex_self e.symm]
        have hsub : Matrix.reindex e.symm e.symm
              ((deltaMat xstar).submatrix (Subtype.val : I1 → Fin n) Subtype.val) =
            deltaMat (fun i : Fin (n - 1) => (kappa0 + Real.pi) + (i.val : ℝ) * Real.pi) := by
          ext i j
          simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, deltaMat,
            Matrix.of_apply, e, Equiv.coe_fn_mk]
          have hiff : (⟨i.val + 1, by omega⟩ : Fin n) ≤ ⟨j.val + 1, by omega⟩ ↔ i ≤ j := by
            change i.val + 1 ≤ j.val + 1 ↔ i.val ≤ j.val; omega
          have hx : ∀ k : Fin (n - 1), xstar ⟨k.val + 1, by omega⟩ =
              kappa0 + Real.pi + (k.val : ℝ) * Real.pi := fun k => by
            rw [hxstar_eq]; simp only [Nat.cast_add, Nat.cast_one]; ring
          simp only [hiff, hx]
        rw [hsub, det_deltaMat_arith_pi (n - 1) (by omega) (kappa0 + Real.pi)]
        have hD1 : Delta1 (kappa0 + Real.pi) = Real.pi * Real.cos kappa0 := by
          unfold Delta1
          rw [Real.sin_add_pi, Real.cos_add_pi]
          have hd0 := Delta1_kappa0; unfold Delta1 at hd0
          linarith
        rw [hD1]
        have hexp : Real.pi ^ (n - 1 - 1) * (Real.pi * Real.cos kappa0) =
            Real.pi ^ (n - 1) * Real.cos kappa0 := by
          have : Real.pi ^ (n - 1 - 1) * Real.pi = Real.pi ^ (n - 1) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n - 1)]
          rw [← mul_assoc, this]
        exact hexp
      rw [show (fun i => κbar * alphaStar n i) = xstar from rfl, hprod_tan, hdet_I1]
      ring
    · intro I hI hne
      have h0mem : ⟨0, hn1⟩ ∈ I := by
        by_contra hnot
        have hsub : I ⊆ I1 := by
          intro x hx
          exact Finset.mem_erase.mpr ⟨fun e => hnot (e ▸ hx), Finset.mem_univ x⟩
        have hcardI : I.card = n - 1 := (Finset.mem_powersetCard.mp hI).2
        have hcardI1 : I1.card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
      have hdet_zero : ((deltaMat xstar).submatrix (Subtype.val : I → Fin n) Subtype.val).det = 0 := by
        apply Matrix.det_eq_zero_of_row_eq_zero ⟨⟨0, hn1⟩, h0mem⟩
        intro j
        exact hrow0 j.val
      rw [show (fun i => κbar * alphaStar n i) = xstar from rfl, hdet_zero, mul_zero]
    · intro hmem; exact absurd hI1_mem hmem
  have hen1_neg : elemSymm (influenceMat (alphaStar n) β κbar) (n - 1) < 0 := by
    rw [hen1]
    have hprod_pos : 0 < ∏ j ∈ Finset.univ.filter (fun j : Fin n => 0 < j.val ∧ j.val + 1 < n), Real.tan (β j) := by
      refine Finset.prod_pos fun j hj => ?_
      have hjlt : j.val + 1 < n := (Finset.mem_filter.mp hj).2.2
      obtain ⟨hβ0, hβpi⟩ := hint.2.2.2 j hjlt
      exact Real.tan_pos_of_pos_of_lt_pi_div_two hβ0 hβpi
    have hpi_pos : 0 < Real.pi ^ (n - 1) := pow_pos Real.pi_pos _
    have hcos_neg : Real.cos kappa0 < 0 := cos_kappa0_neg
    nlinarith [mul_pos hprod_pos hpi_pos]
  -- By continuity of κ ↦ elemSymm (influenceMat (alphaStar n) β κ) (n - 1), there is δ > 0 with e_{n-1} < 0 at κbar - δ
  have hcont_e : Continuous (fun κ : ℝ => elemSymm (influenceMat (alphaStar n) β κ) (n - 1)) := by
    have hfun : (fun κ : ℝ => elemSymm (influenceMat (alphaStar n) β κ) (n - 1)) =
        fun κ => ∑ I ∈ Finset.powersetCard (n - 1) (Finset.univ : Finset (Fin n)),
          (∏ i ∈ I, Real.tan (β i)) *
            ((deltaMat (fun i => κ * alphaStar n i)).submatrix (Subtype.val : I → Fin n) Subtype.val).det := by
      ext κ
      exact elemSymm_mul_diagonal _ _ (Nat.sub_le n 1)
    rw [hfun]
    refine continuous_finsetSum _ fun I _ => continuous_const.mul ?_
    have hdetf : (fun κ : ℝ => ((deltaMat (fun i => κ * alphaStar n i)).submatrix
          (Subtype.val : I → Fin n) Subtype.val).det) =
        fun κ => ∑ σ : Equiv.Perm I, (Equiv.Perm.sign σ : ℝ) *
          ∏ i : I, deltaMat (fun k => κ * alphaStar n k) (σ i).val i.val := by
      ext κ; rw [Matrix.det_apply']; rfl
    rw [hdetf]
    refine continuous_finsetSum _ fun σ _ => continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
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
  have hev : ∀ᶠ κ in nhds κbar, elemSymm (influenceMat (alphaStar n) β κ) (n - 1) < 0 :=
    hcont_e.continuousAt.eventually (gt_mem_nhds hen1_neg)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set κ1 : ℝ := κbar - min (δ / 2) (κbar / 2)
  have hκ1_pos : 0 < κ1 := by dsimp [κ1]; linarith [min_le_right (δ / 2) (κbar / 2)]
  have hκ1_lt : κ1 < κbar := by
    have : 0 < min (δ / 2) (κbar / 2) := lt_min (by positivity) (by positivity)
    dsimp [κ1]; linarith
  have hκ1_neg : elemSymm (influenceMat (alphaStar n) β κ1) (n - 1) < 0 := by
    apply hball
    rw [Real.dist_eq]
    have h1 : κ1 - κbar = -min (δ / 2) (κbar / 2) := by dsimp [κ1]; ring
    rw [h1, abs_neg, abs_of_pos (lt_min (by positivity) (by positivity))]
    linarith [min_le_left (δ / 2) (κbar / 2)]
  have hnot_stab : ¬ IsStableMatrix (influenceMat (alphaStar n) β κ1) := by
    intro hstab
    have hpos := elemSymm_pos_of_isStableMatrix hstab (show 1 ≤ n - 1 by omega) (Nat.sub_le n 1)
    linarith
  have hle : kappaCritStrict (alphaStar n) β ≤ κ1 :=
    kappaCritStrict_le_of_not_stable hκ1_pos hnot_stab
  exact ⟨hen0, hen1, hen1_neg, lt_of_le_of_lt hle hκ1_lt⟩

end FollowerLoadColumn
