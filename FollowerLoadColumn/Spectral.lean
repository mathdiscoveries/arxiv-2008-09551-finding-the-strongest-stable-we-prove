/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FollowerLoadColumn.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Spectral Properties, Elementary Symmetric Polynomials, and Stability Helpers

Establishes:
1. Stability implies `elemSymm M k > 0` for all `1 ≤ k ≤ n` and `det M > 0`.
2. `n` distinct strictly positive real roots of `M.charpoly` imply `IsStableMatrix M`.
3. Positive scaling invariance `IsStableMatrix (s • M) ↔ IsStableMatrix M` for `s > 0`.
4. Principal minor expansion `elemSymm (A * diagonal μ) k = ∑_{|I|=k} (∏_{i∈I} μ i) det(A_{I,I})`.
5. Basic `kappaCritStrict` / `kappaCritActive` upper-bound helpers.
-/

@[expose] public section

namespace FollowerLoadColumn

open Polynomial Matrix

lemma charpoly_map_ofReal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (M.map Complex.ofReal).charpoly = M.charpoly.map (algebraMap ℝ ℂ) := by
  simpa using Matrix.charpoly_map M (algebraMap ℝ ℂ)

lemma aeval_charpoly_eq_eval_map {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    Polynomial.aeval z M.charpoly = (M.charpoly.map (algebraMap ℝ ℂ)).eval z := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

lemma multiset_prod_X_sub_C_monic (s : Multiset ℝ) :
    ((s.map fun r => Polynomial.X - Polynomial.C r).prod).Monic := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (Polynomial.monic_X_sub_C a).mul ih

lemma multiset_prod_X_sub_C_natDegree (s : Multiset ℝ) :
    ((s.map fun r => Polynomial.X - Polynomial.C r).prod).natDegree = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a).ne_zero
      (multiset_prod_X_sub_C_monic t).ne_zero, Polynomial.natDegree_X_sub_C, ih]
    omega

lemma multiset_prod_X_sub_C_coeff_sign (s : Multiset ℝ) (k : ℕ) (hk : k ≤ s.card) :
    (-1 : ℝ) ^ k * ((s.map fun r => Polynomial.X - Polynomial.C r).prod).coeff (s.card - k) =
      ((s.powersetCard k).map Multiset.prod).sum := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [pow_zero, one_mul, Nat.sub_zero, Multiset.powersetCard_zero_left,
        Multiset.map_singleton, Multiset.prod_zero, Multiset.sum_singleton]
      have hmon := multiset_prod_X_sub_C_monic (a ::ₘ t)
      have hdeg := multiset_prod_X_sub_C_natDegree (a ::ₘ t)
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons] at hmon hdeg
      rw [← hdeg]
      exact hmon.leadingCoeff
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rw [Multiset.powersetCard_cons]
      have hjt : j ≤ t.card := Nat.le_of_succ_le_succ (by simpa [Multiset.card_cons] using hk)
      set P : ℝ[X] := (t.map fun r => Polynomial.X - Polynomial.C r).prod
      have hsub : t.card + 1 - (j + 1) = t.card - j := by omega
      rw [hsub, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hlt : j + 1 ≤ t.card
      · have hpred : t.card - j = (t.card - (j + 1)) + 1 := by omega
        rw [hpred, Polynomial.coeff_X_mul]
        have ih1 := ih (j + 1) hlt
        have ih2 := ih j hjt
        simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def,
          Multiset.prod_cons]
        have hsum_a : ((t.powersetCard j).map (fun x => a * x.prod)).sum =
            a * ((t.powersetCard j).map Multiset.prod).sum := by
          rw [← Multiset.sum_map_mul_left]
        rw [hsum_a, ← ih1, ← ih2, ← hpred, pow_succ]
        ring
      · have hjeq : j = t.card := by omega
        subst hjeq
        simp only [Nat.sub_self, Polynomial.coeff_X_mul_zero, zero_sub]
        have hpc_empty : t.powersetCard (t.card + 1) = 0 := by
          rw [← Multiset.card_eq_zero, Multiset.card_powersetCard]
          exact Nat.choose_eq_zero_of_lt (by omega)
        rw [hpc_empty, zero_add]
        have ih2 := ih t.card le_rfl
        simp only [Nat.sub_self] at ih2
        simp only [Multiset.map_map, Function.comp_def, Multiset.prod_cons]
        have hsum_a : ((t.powersetCard t.card).map (fun x => a * x.prod)).sum =
            a * ((t.powersetCard t.card).map Multiset.prod).sum := by
          rw [← Multiset.sum_map_mul_left]
        rw [hsum_a, ← ih2, pow_succ]
        ring

lemma charpoly_eq_prod_real_roots_of_stable {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hstab : IsStableMatrix M) :
    ∃ s : Multiset ℝ, s.card = n ∧ (∀ r ∈ s, 0 < r) ∧
      M.charpoly = (s.map fun r => Polynomial.X - Polynomial.C r).prod := by
  set pC : ℂ[X] := M.charpoly.map (algebraMap ℝ ℂ)
  have hmonC : pC.Monic := (Matrix.charpoly_monic M).map (algebraMap ℝ ℂ)
  have hdegC : pC.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hsplit : pC.Splits := IsAlgClosed.splits pC
  have hprodC : pC = (pC.roots.map fun z => Polynomial.X - Polynomial.C z).prod := by
    simpa [hmonC.leadingCoeff] using hsplit.eq_prod_roots
  have hcardC : pC.roots.card = n := by
    rw [← hdegC]
    exact hsplit.natDegree_eq_card_roots.symm
  set s : Multiset ℝ := pC.roots.map Complex.re
  have hscard : s.card = n := by simpa [s] using hcardC
  have hspos : ∀ r ∈ s, 0 < r := by
    intro r hr
    rcases Multiset.mem_map.mp hr with ⟨z, hz, rfl⟩
    have hzero : pC.eval z = 0 := Polynomial.IsRoot.eq_zero ((Polynomial.mem_roots hmonC.ne_zero).mp hz)
    have haeval : Polynomial.aeval z M.charpoly = 0 := by
      rw [aeval_charpoly_eq_eval_map]; exact hzero
    exact (hstab.1 z haeval).2
  refine ⟨s, hscard, hspos, ?_⟩
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  rw [Polynomial.map_multiset_prod, Multiset.map_map]
  have hmap_eq : (s.map (Polynomial.map (algebraMap ℝ ℂ) ∘ fun r => Polynomial.X - Polynomial.C r)) =
      (pC.roots.map fun z => Polynomial.X - Polynomial.C z) := by
    dsimp [s]
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro z hz
    have hzero : pC.eval z = 0 := Polynomial.IsRoot.eq_zero ((Polynomial.mem_roots hmonC.ne_zero).mp hz)
    have haeval : Polynomial.aeval z M.charpoly = 0 := by
      rw [aeval_charpoly_eq_eval_map]; exact hzero
    have him : z.im = 0 := (hstab.1 z haeval).1
    have hzeq : (z.re : ℂ) = z := Complex.ext rfl (by simpa using him.symm)
    simp [Function.comp_def, hzeq]
  rw [hmap_eq]
  exact hprodC

lemma elemSymm_pos_of_isStableMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hstab : IsStableMatrix M) {k : ℕ} (_hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < elemSymm M k := by
  obtain ⟨s, hcard, hpos, hcp⟩ := charpoly_eq_prod_real_roots_of_stable hstab
  unfold elemSymm
  rw [hcp, ← hcard, multiset_prod_X_sub_C_coeff_sign s k (hcard.symm ▸ hkn)]
  set ms : Multiset ℝ := (s.powersetCard k).map Multiset.prod
  have hne : ms ≠ 0 := by
    intro h0
    have hcard0 : ms.card = 0 := by rw [h0]; rfl
    dsimp [ms] at hcard0
    rw [Multiset.card_map, Multiset.card_powersetCard, hcard] at hcard0
    exact absurd hcard0 (Nat.ne_of_gt (Nat.choose_pos hkn))
  have hterm : ∀ x ∈ ms, 0 < x := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨t, ht, rfl⟩
    have htle : t ≤ s := (Multiset.mem_powersetCard.mp ht).1
    exact Multiset.prod_pos (fun r hr => hpos r (Multiset.mem_of_le htle hr))
  obtain ⟨x₀, hx₀⟩ := Multiset.exists_mem_of_ne_zero hne
  have hcons : x₀ ::ₘ ms.erase x₀ = ms := Multiset.cons_erase hx₀
  rw [← hcons, Multiset.sum_cons]
  have h0_pos : 0 < x₀ := hterm x₀ hx₀
  have hrest_nn : 0 ≤ (ms.erase x₀).sum :=
    Multiset.sum_nonneg (fun y hy => le_of_lt (hterm y (Multiset.mem_of_mem_erase hy)))
  linarith

lemma elemSymm_n_eq_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    elemSymm M n = M.det := by
  unfold elemSymm
  rw [Nat.sub_self]
  have h0 : M.charpoly.coeff 0 = M.charpoly.eval 0 := Polynomial.coeff_zero_eq_eval_zero M.charpoly
  rw [h0, Matrix.eval_charpoly]
  have hmat : Matrix.scalar (Fin n) (0 : ℝ) - M = (-1 : ℝ) • M := by
    ext i j; simp
  rw [hmat, Matrix.det_smul, Fintype.card_fin, ← mul_assoc, ← sq]
  have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hsq, one_mul]

lemma det_pos_of_isStableMatrix {n : ℕ} (hn : 1 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hstab : IsStableMatrix M) : 0 < M.det := by
  rw [← elemSymm_n_eq_det]
  exact elemSymm_pos_of_isStableMatrix hstab hn le_rfl

lemma not_isStableMatrix_of_det_eq_zero {n : ℕ} (hn : 1 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hdet : M.det = 0) : ¬ IsStableMatrix M := by
  intro hstab
  have hpos := det_pos_of_isStableMatrix hn hstab
  linarith

/-- Elementary Bézout witness over `ℂ[X]` for `X - C z` and any polynomial `Q` with `Q.eval z ≠ 0`. -/
lemma bezout_X_sub_C {Q : ℂ[X]} {z : ℂ} (hQz : Q.eval z ≠ 0) :
    ∃ u w : ℂ[X], u * (Polynomial.X - Polynomial.C z) + w * Q = 1 := by
  have hdvd : (Polynomial.X - Polynomial.C z) ∣ (Q - Polynomial.C (Q.eval z)) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C,
      sub_self]
  obtain ⟨R, hR⟩ := hdvd
  set qz : ℂ := Q.eval z
  refine ⟨Polynomial.C (-qz⁻¹) * R, Polynomial.C qz⁻¹, ?_⟩
  have hQeq : Q = Polynomial.C qz + (Polynomial.X - Polynomial.C z) * R := by
    have : Q - Polynomial.C qz = (Polynomial.X - Polynomial.C z) * R := hR
    calc Q = (Q - Polynomial.C qz) + Polynomial.C qz := by ring
      _ = Polynomial.C qz + (Polynomial.X - Polynomial.C z) * R := by rw [this]; ring
  calc Polynomial.C (-qz⁻¹) * R * (Polynomial.X - Polynomial.C z) + Polynomial.C qz⁻¹ * Q
      = Polynomial.C (-qz⁻¹) * ((Polynomial.X - Polynomial.C z) * R) +
        Polynomial.C qz⁻¹ * (Polynomial.C qz + (Polynomial.X - Polynomial.C z) * R) := by
          rw [hQeq]; ring
    _ = Polynomial.C (qz⁻¹ * qz) := by
          rw [map_neg, map_mul]; ring
    _ = 1 := by rw [inv_mul_cancel₀ hQz, map_one]

lemma aeval_toLin'_charpoly_eq_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Polynomial.aeval (M.toLin' : Module.End ℂ (Fin n → ℂ)) M.charpoly = 0 := by
  have h1 := Matrix.aeval_self_charpoly M
  have hpow : ∀ k : ℕ, (M ^ k).toLin' = (M.toLin' : Module.End ℂ (Fin n → ℂ)) ^ k := by
    intro k
    induction k with
    | zero => simp [Matrix.toLin'_one, Module.End.one_eq_id]
    | succ k ihk =>
      rw [pow_succ, pow_succ, Matrix.toLin'_mul, ihk]
      rfl
  have hto : ∀ p : ℂ[X], (Polynomial.aeval M p).toLin' = Polynomial.aeval M.toLin' p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | monomial k a =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, map_smul, hpow k]
  rw [← hto, h1, map_zero]

lemma isStableMatrix_of_distinct_pos_roots {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {r : Fin n → ℝ} (hmono : StrictMono r) (hpos : ∀ i, 0 < r i)
    (hcp : M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))) :
    IsStableMatrix M := by
  constructor
  · intro z hz
    rw [hcp, map_prod] at hz
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hz
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
    have hzeq : z = algebraMap ℝ ℂ (r i) := sub_eq_zero.mp hi
    rw [hzeq]
    exact ⟨by simp, by simpa using hpos i⟩
  · intro z v hv
    rw [LinearMap.mem_ker] at hv ⊢
    set A : Module.End ℂ (Fin n → ℂ) := (M.map Complex.ofReal).toLin'
    have hch : Polynomial.aeval A (M.map Complex.ofReal).charpoly = 0 :=
      aeval_toLin'_charpoly_eq_zero (M.map Complex.ofReal)
    have hcpC : (M.map Complex.ofReal).charpoly =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i : ℂ)) := by
      rw [charpoly_map_ofReal, hcp, Polynomial.map_prod]
      simp
    have haeval_sub : Polynomial.aeval A (Polynomial.X - Polynomial.C z) = A - z • LinearMap.id := by
      simp [Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id]
    by_cases hmem : ∃ i : Fin n, (r i : ℂ) = z
    · obtain ⟨i₀, hi₀⟩ := hmem
      set Q : ℂ[X] := ∏ i ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C (r i : ℂ))
      have hfac : (M.map Complex.ofReal).charpoly = (Polynomial.X - Polynomial.C z) * Q := by
        rw [hcpC, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hi₀]
      have hQz : Q.eval z ≠ 0 := by
        rw [Polynomial.eval_prod]
        apply Finset.prod_ne_zero_iff.mpr
        intro i hi
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ← hi₀]
        intro hsub
        have hreq : r i = r i₀ := Complex.ofReal_injective (sub_eq_zero.mp hsub).symm
        exact hne (hmono.injective hreq)
      obtain ⟨u, w, huw⟩ := bezout_X_sub_C hQz
      have hmul : u * (Polynomial.X - Polynomial.C z) ^ 2 +
          w * (M.map Complex.ofReal).charpoly = Polynomial.X - Polynomial.C z := by
        rw [hfac]
        calc u * (Polynomial.X - Polynomial.C z) ^ 2 + w * ((Polynomial.X - Polynomial.C z) * Q)
            = (u * (Polynomial.X - Polynomial.C z) + w * Q) * (Polynomial.X - Polynomial.C z) := by ring
          _ = 1 * (Polynomial.X - Polynomial.C z) := by rw [huw]
          _ = Polynomial.X - Polynomial.C z := one_mul _
      have heval : Polynomial.aeval A (u * (Polynomial.X - Polynomial.C z) ^ 2 +
          w * (M.map Complex.ofReal).charpoly) v =
          Polynomial.aeval A (Polynomial.X - Polynomial.C z) v :=
        congrArg (fun P => (Polynomial.aeval A P) v) hmul
      rw [map_add, map_mul, map_mul, map_pow, haeval_sub, LinearMap.add_apply,
        Module.End.mul_apply, Module.End.mul_apply, hv, hch, LinearMap.zero_apply,
        map_zero, map_zero, add_zero] at heval
      exact heval.symm
    · push Not at hmem
      have hpz : (M.map Complex.ofReal).charpoly.eval z ≠ 0 := by
        rw [hcpC, Polynomial.eval_prod]
        apply Finset.prod_ne_zero_iff.mpr
        intro i _
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact sub_ne_zero.mpr (Ne.symm (hmem i))
      obtain ⟨u, w, huw⟩ := bezout_X_sub_C hpz
      have hmul : u * (Polynomial.X - Polynomial.C z) ^ 2 +
          w * ((Polynomial.X - Polynomial.C z) * (M.map Complex.ofReal).charpoly) =
          Polynomial.X - Polynomial.C z := by
        calc u * (Polynomial.X - Polynomial.C z) ^ 2 +
              w * ((Polynomial.X - Polynomial.C z) * (M.map Complex.ofReal).charpoly)
            = (u * (Polynomial.X - Polynomial.C z) + w * (M.map Complex.ofReal).charpoly) *
                (Polynomial.X - Polynomial.C z) := by ring
          _ = 1 * (Polynomial.X - Polynomial.C z) := by rw [huw]
          _ = Polynomial.X - Polynomial.C z := one_mul _
      have heval : Polynomial.aeval A (u * (Polynomial.X - Polynomial.C z) ^ 2 +
          w * ((Polynomial.X - Polynomial.C z) * (M.map Complex.ofReal).charpoly)) v =
          Polynomial.aeval A (Polynomial.X - Polynomial.C z) v :=
        congrArg (fun P => (Polynomial.aeval A P) v) hmul
      rw [map_add, map_mul, map_mul, map_mul, map_pow, haeval_sub, LinearMap.add_apply,
        Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, hv, hch,
        LinearMap.zero_apply, map_zero, map_zero, map_zero, add_zero] at heval
      exact heval.symm

lemma aeval_charpoly_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {s : ℝ} (hs : s ≠ 0) (z : ℂ) :
    Polynomial.aeval z (s • M).charpoly =
      ((s : ℂ) ^ n) * Polynomial.aeval ((s : ℂ)⁻¹ * z) M.charpoly := by
  have h1 : Polynomial.aeval z (s • M).charpoly =
      (Matrix.scalar (Fin n) z - (s • M).map Complex.ofReal).det := by
    rw [aeval_charpoly_eq_eval_map, ← charpoly_map_ofReal, Matrix.eval_charpoly]
  have h2 : Polynomial.aeval ((s : ℂ)⁻¹ * z) M.charpoly =
      (Matrix.scalar (Fin n) ((s : ℂ)⁻¹ * z) - M.map Complex.ofReal).det := by
    rw [aeval_charpoly_eq_eval_map, ← charpoly_map_ofReal, Matrix.eval_charpoly]
  rw [h1, h2]
  have hmat : Matrix.scalar (Fin n) z - (s • M).map Complex.ofReal =
      (s : ℂ) • (Matrix.scalar (Fin n) ((s : ℂ)⁻¹ * z) - M.map Complex.ofReal) := by
    ext i j
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, smul_eq_mul, Complex.ofReal_mul]
    split_ifs
    · field_simp [hsc]
    · ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

lemma isStableMatrix_smul_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {s : ℝ} (hs : 0 < s) :
    IsStableMatrix (s • M) ↔ IsStableMatrix M := by
  have hne : s ≠ 0 := ne_of_gt hs
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
  have hpow : (s : ℂ) ^ n ≠ 0 := pow_ne_zero n hsc
  have hmap : ((s • M).map Complex.ofReal).toLin' = (s : ℂ) • (M.map Complex.ofReal).toLin' := by
    apply LinearMap.ext; intro v; ext i
    simp only [Matrix.toLin'_apply, LinearMap.smul_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum,
      mul_assoc]
  set A : Module.End ℂ (Fin n → ℂ) := (M.map Complex.ofReal).toLin'
  set As : Module.End ℂ (Fin n → ℂ) := ((s • M).map Complex.ofReal).toLin'
  constructor
  · intro ⟨hroots, hsemi⟩
    constructor
    · intro z hz
      have hz' : Polynomial.aeval ((s : ℂ) * z) (s • M).charpoly = 0 := by
        rw [aeval_charpoly_smul M hne, inv_mul_cancel_left₀ hsc, hz, mul_zero]
      have ⟨him, hre⟩ := hroots ((s : ℂ) * z) hz'
      have him' : s * z.im = 0 := by simpa [Complex.mul_im] using him
      have hre' : 0 < s * z.re := by simpa [Complex.mul_re] using hre
      exact ⟨(mul_eq_zero.mp him').resolve_left hne, (mul_pos_iff_of_pos_left hs).mp hre'⟩
    · intro z v hv
      rw [LinearMap.mem_ker] at hv ⊢
      have hfactor : (As - ((s : ℂ) * z) • LinearMap.id : Module.End ℂ (Fin n → ℂ)) =
          (s : ℂ) • (A - z • LinearMap.id) := by
        rw [hmap, smul_sub, mul_smul]
      have hv2 : (((As - ((s : ℂ) * z) • LinearMap.id : Module.End ℂ (Fin n → ℂ)) ^ 2)) v = 0 := by
        rw [hfactor, smul_pow, LinearMap.smul_apply, hv, smul_zero]
      have hv1 : (As - ((s : ℂ) * z) • LinearMap.id : Module.End ℂ (Fin n → ℂ)) v = 0 :=
        LinearMap.mem_ker.mp (hsemi ((s : ℂ) * z) (LinearMap.mem_ker.mpr hv2))
      rw [hfactor, LinearMap.smul_apply] at hv1
      exact (smul_eq_zero.mp hv1).resolve_left hsc
  · intro ⟨hroots, hsemi⟩
    constructor
    · intro z hz
      rw [aeval_charpoly_smul M hne] at hz
      have hz' : Polynomial.aeval ((s : ℂ)⁻¹ * z) M.charpoly = 0 :=
        (mul_eq_zero.mp hz).resolve_left hpow
      have ⟨him, hre⟩ := hroots ((s : ℂ)⁻¹ * z) hz'
      have hinv : ((s : ℂ)⁻¹) = ((s⁻¹ : ℝ) : ℂ) := by simp
      rw [hinv] at him hre
      have him' : s⁻¹ * z.im = 0 := by simpa [Complex.mul_im] using him
      have hre' : 0 < s⁻¹ * z.re := by simpa [Complex.mul_re] using hre
      exact ⟨(mul_eq_zero.mp him').resolve_left (inv_ne_zero hne),
        (mul_pos_iff_of_pos_left (inv_pos.mpr hs)).mp hre'⟩
    · intro z v hv
      rw [LinearMap.mem_ker] at hv ⊢
      have hfactor : (As - z • LinearMap.id : Module.End ℂ (Fin n → ℂ)) =
          (s : ℂ) • (A - ((s : ℂ)⁻¹ * z) • LinearMap.id) := by
        rw [hmap, smul_sub, ← mul_smul, mul_inv_cancel_left₀ hsc]
      have hv' : (((As - z • LinearMap.id : Module.End ℂ (Fin n → ℂ)) ^ 2)) v = 0 := hv
      rw [hfactor, smul_pow, LinearMap.smul_apply] at hv'
      have hv2 : (((A - ((s : ℂ)⁻¹ * z) • LinearMap.id : Module.End ℂ (Fin n → ℂ)) ^ 2)) v = 0 :=
        (smul_eq_zero.mp hv').resolve_left (pow_ne_zero 2 hsc)
      have hv1 : (A - ((s : ℂ)⁻¹ * z) • LinearMap.id : Module.End ℂ (Fin n → ℂ)) v = 0 :=
        LinearMap.mem_ker.mp (hsemi ((s : ℂ)⁻¹ * z) (LinearMap.mem_ker.mpr hv2))
      change (As - z • LinearMap.id : Module.End ℂ (Fin n → ℂ)) v = 0
      rw [hfactor, LinearMap.smul_apply, hv1, smul_zero]

lemma kappaCritStrict_le_of_not_stable {n : ℕ} {α β : Fin n → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (hnot : ¬ IsStableMatrix (influenceMat α β κ)) :
    kappaCritStrict α β ≤ κ := by
  unfold kappaCritStrict
  apply csSup_le
  · exact ⟨0, le_rfl, fun _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl 0)⟩
  · intro t ht
    by_contra hgt
    push Not at hgt
    exact hnot (ht.2 κ hκ hgt)

lemma kappaCritActive_le_of_not_stable {n : ℕ} {α β : Fin n → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (hnot : ¬ IsActiveStable α β κ) :
    kappaCritActive α β ≤ κ := by
  unfold kappaCritActive
  apply csSup_le
  · exact ⟨0, le_rfl, fun _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl 0)⟩
  · intro t ht
    by_contra hgt
    push Not at hgt
    exact hnot (ht.2 κ hκ hgt)

lemma kappaCritStrict_nonneg {n : ℕ} (α β : Fin n → ℝ)
    (hbdd : BddAbove {t : ℝ | 0 ≤ t ∧ ∀ κ : ℝ, 0 < κ → κ < t → IsStableMatrix (influenceMat α β κ)}) :
    0 ≤ kappaCritStrict α β := by
  unfold kappaCritStrict
  exact le_csSup hbdd ⟨le_rfl, fun _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl 0)⟩

lemma kappaCritStrict_ge_of_stable {n : ℕ} {α β : Fin n → ℝ} {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (hstab : ∀ κ : ℝ, 0 < κ → κ < t₀ → IsStableMatrix (influenceMat α β κ))
    (hbdd : BddAbove {t : ℝ | 0 ≤ t ∧ ∀ κ : ℝ, 0 < κ → κ < t → IsStableMatrix (influenceMat α β κ)}) :
    t₀ ≤ kappaCritStrict α β := by
  unfold kappaCritStrict
  exact le_csSup hbdd ⟨ht₀, hstab⟩

lemma isStableMatrix_of_lt_kappaCritStrict {n : ℕ} {α β : Fin n → ℝ} {κ : ℝ}
    (hκ0 : 0 < κ) (hκ : κ < kappaCritStrict α β) :
    IsStableMatrix (influenceMat α β κ) := by
  unfold kappaCritStrict at hκ
  have hne : ({t : ℝ | 0 ≤ t ∧ ∀ ν : ℝ, 0 < ν → ν < t → IsStableMatrix (influenceMat α β ν)}).Nonempty :=
    ⟨0, le_rfl, fun _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl 0)⟩
  obtain ⟨t, ht, hlt⟩ := exists_lt_of_lt_csSup hne hκ
  exact ht.2 κ hκ0 hlt

/-- Principal minor expansion of `charpoly (A * diagonal μ)` via Leibniz `Finset.prod_add`. -/
lemma charpoly_mul_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) :
    (A * Matrix.diagonal μ).charpoly =
      ∑ I : Finset (Fin n),
        Polynomial.C ((-1 : ℝ) ^ I.card * (∏ i ∈ I, μ i) *
          (A.submatrix (Subtype.val : I → Fin n) Subtype.val).det) *
        Polynomial.X ^ (n - I.card) := by
  have hcm : (A * Matrix.diagonal μ).charpoly =
      (Matrix.of fun i j : Fin n =>
        (if i = j then (Polynomial.X : ℝ[X]) else 0) +
          Polynomial.C (-(A i j * μ j))).det := by
    rw [Matrix.charpoly, Matrix.charmatrix]
    congr 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.of_apply]
    split_ifs <;> simp [sub_eq_add_neg]
  rw [hcm, Matrix.det_apply]
  have hprod_add : ∀ σ : Equiv.Perm (Fin n),
      (∏ j : Fin n, ((if σ j = j then (Polynomial.X : ℝ[X]) else 0) +
        Polynomial.C (-(A (σ j) j * μ j)))) =
      ∑ I : Finset (Fin n),
        (∏ j ∈ I, Polynomial.C (-(A (σ j) j * μ j))) *
        (∏ j ∈ Iᶜ, if σ j = j then (Polynomial.X : ℝ[X]) else 0) := by
    intro σ
    have hcomm : (∏ j : Fin n, ((if σ j = j then (Polynomial.X : ℝ[X]) else 0) +
        Polynomial.C (-(A (σ j) j * μ j)))) =
        ∏ j : Fin n, (Polynomial.C (-(A (σ j) j * μ j)) +
          (if σ j = j then (Polynomial.X : ℝ[X]) else 0)) :=
      Finset.prod_congr rfl fun j _ => add_comm _ _
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hsdiff : Finset.univ \ I = Iᶜ := by ext x; simp
    rw [hsdiff]
  have hstep1 :
      ∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ • ∏ j : Fin n,
          ((if σ j = j then (Polynomial.X : ℝ[X]) else 0) +
            Polynomial.C (-(A (σ j) j * μ j))) =
      ∑ I : Finset (Fin n),
        ∑ σ : Equiv.Perm (Fin n),
          Equiv.Perm.sign σ •
            ((∏ j ∈ I, Polynomial.C (-(A (σ j) j * μ j))) *
              (∏ j ∈ Iᶜ, if σ j = j then (Polynomial.X : ℝ[X]) else 0)) := by
    trans (∑ σ : Equiv.Perm (Fin n), ∑ I : Finset (Fin n),
      Equiv.Perm.sign σ •
        ((∏ j ∈ I, Polynomial.C (-(A (σ j) j * μ j))) *
          (∏ j ∈ Iᶜ, if σ j = j then (Polynomial.X : ℝ[X]) else 0)))
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hprod_add σ, Finset.smul_sum]
    · exact Finset.sum_comm
  simp only [Matrix.of_apply]
  rw [hstep1]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hfilt : ∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ •
          ((∏ j ∈ I, Polynomial.C (-(A (σ j) j * μ j))) *
            (∏ j ∈ Iᶜ, if σ j = j then (Polynomial.X : ℝ[X]) else 0)) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ j : Fin n, j ∉ I → σ j = j),
        Equiv.Perm.sign σ •
          ((∏ j ∈ I, Polynomial.C (-(A (σ j) j * μ j))) * Polynomial.X ^ (n - I.card)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with hfix
    · have hprodX : (∏ j ∈ Iᶜ, if σ j = j then (Polynomial.X : ℝ[X]) else 0) =
          Polynomial.X ^ (n - I.card) := by
        have h1 : (∏ j ∈ Iᶜ, if σ j = j then (Polynomial.X : ℝ[X]) else 0) =
            ∏ _j ∈ Iᶜ, (Polynomial.X : ℝ[X]) :=
          Finset.prod_congr rfl fun j hj => by simp [hfix j (Finset.mem_compl.mp hj)]
        rw [h1, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
      rw [hprodX]
    · push Not at hfix
      obtain ⟨j, hjI, hne⟩ := hfix
      have hzero : (∏ x ∈ Iᶜ, if σ x = x then (Polynomial.X : ℝ[X]) else 0) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_compl.mpr hjI)
        simp [hne]
      rw [hzero, mul_zero, smul_zero]
  rw [hfilt]
  have hbij : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ j : Fin n, j ∉ I → σ j = j),
      Equiv.Perm.sign σ •
        ((∏ j ∈ I, Polynomial.C (-(A (σ j) j * μ j))) * Polynomial.X ^ (n - I.card)) =
    ∑ τ : Equiv.Perm {x // x ∈ I},
      Equiv.Perm.sign τ •
        ((∏ j : {x // x ∈ I}, Polynomial.C (-(A (τ j).1 j.1 * μ j.1))) * Polynomial.X ^ (n - I.card)) := by
    refine (Finset.sum_nbij (fun τ : Equiv.Perm {x // x ∈ I} => Equiv.Perm.ofSubtype τ)
      ?_ ?_ ?_ ?_).symm
    · intro τ _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun j hj => Equiv.Perm.ofSubtype_apply_of_not_mem τ hj⟩
    · intro τ₁ _ τ₂ _ h
      exact Equiv.Perm.ofSubtype_injective h
    · intro σ hσ
      rw [Finset.mem_coe, Finset.mem_filter] at hσ
      have hmem : ∀ x : Fin n, σ x ∈ I ↔ x ∈ I := by
        intro x
        constructor
        · intro hσx
          by_contra hx
          rw [hσ.2 x hx] at hσx
          exact hx hσx
        · intro hx
          by_contra hσx
          have h1 := hσ.2 (σ x) hσx
          have h2 : σ x = x := σ.injective h1
          rw [h2] at hσx
          exact hσx hx
      refine ⟨Equiv.Perm.subtypePerm σ hmem, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      ext x
      by_cases hx : x ∈ I
      · simp [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx, hσ.2 x hx]
    · intro τ _
      rw [Equiv.Perm.sign_ofSubtype]
      congr 2
      rw [← Finset.prod_coe_sort I]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Equiv.Perm.ofSubtype_apply_of_mem τ j.2]
  rw [hbij]
  have hterm : ∀ τ : Equiv.Perm {x // x ∈ I},
      (∏ j : {x // x ∈ I}, Polynomial.C (-(A (τ j).1 j.1 * μ j.1))) =
      Polynomial.C ((-1 : ℝ) ^ I.card * (∏ i ∈ I, μ i)) *
        Polynomial.C (∏ j : {x // x ∈ I}, A (τ j).1 j.1) := by
    intro τ
    rw [← map_prod, ← map_mul]
    congr 1
    have h1 : (∏ j : {x // x ∈ I}, -(A (τ j).1 j.1 * μ j.1)) =
        (∏ _j : {x // x ∈ I}, (-1 : ℝ)) * (∏ j : {x // x ∈ I}, μ j.1) *
          (∏ j : {x // x ∈ I}, A (τ j).1 j.1) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by ring
    rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.prod_coe_sort I]
  simp_rw [hterm]
  rw [Matrix.det_apply]
  have hfactor : ∑ τ : Equiv.Perm {x // x ∈ I},
      Equiv.Perm.sign τ •
        (Polynomial.C ((-1 : ℝ) ^ I.card * ∏ i ∈ I, μ i) *
          Polynomial.C (∏ j : {x // x ∈ I}, A (τ j).1 j.1) *
          Polynomial.X ^ (n - I.card)) =
    Polynomial.C ((-1 : ℝ) ^ I.card * ∏ i ∈ I, μ i) *
      Polynomial.C (∑ τ : Equiv.Perm {x // x ∈ I},
        Equiv.Perm.sign τ • ∏ j : {x // x ∈ I}, A (τ j).1 j.1) *
      Polynomial.X ^ (n - I.card) := by
    rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Units.smul_def, Units.smul_def, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
    ring
  rw [hfactor, ← map_mul]
  rfl

lemma elemSymm_mul_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ)
    {k : ℕ} (hk : k ≤ n) :
    elemSymm (A * Matrix.diagonal μ) k =
      ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        (∏ i ∈ I, μ i) * (A.submatrix (Subtype.val : I → Fin n) Subtype.val).det := by
  unfold elemSymm
  rw [charpoly_mul_diagonal, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.mul_sum]
  have h1 : (∑ I : Finset (Fin n),
      (-1 : ℝ) ^ k * if n - k = n - I.card then
        (-1 : ℝ) ^ I.card * (∏ i ∈ I, μ i) *
          (A.submatrix (Subtype.val : I → Fin n) Subtype.val).det
      else 0) =
      ∑ I : Finset (Fin n),
        if I.card = k then
          (-1 : ℝ) ^ k * ((-1 : ℝ) ^ I.card * (∏ i ∈ I, μ i) *
            (A.submatrix (Subtype.val : I → Fin n) Subtype.val).det)
        else 0 := by
    refine Finset.sum_congr rfl fun I _ => ?_
    have hIlen : I.card ≤ n := by simpa using Finset.card_le_univ I
    have hiff : n - k = n - I.card ↔ I.card = k := by omega
    by_cases hIk : I.card = k
    · simp [hIk]
    · simp [hiff, hIk]
  rw [h1, ← Finset.sum_filter]
  have hset : Finset.univ.filter (fun I : Finset (Fin n) => I.card = k) =
      Finset.powersetCard k Finset.univ := by
    ext I; simp
  rw [hset]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hIc : I.card = k := (Finset.mem_powersetCard.mp hI).2
  rw [hIc]
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
  calc (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * (∏ i ∈ I, μ i) *
          (A.submatrix (Subtype.val : I → Fin n) Subtype.val).det)
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((∏ i ∈ I, μ i) *
          (A.submatrix (Subtype.val : I → Fin n) Subtype.val).det) := by ring
    _ = (∏ i ∈ I, μ i) * (A.submatrix (Subtype.val : I → Fin n) Subtype.val).det := by
          rw [hsq, one_mul]

end FollowerLoadColumn
