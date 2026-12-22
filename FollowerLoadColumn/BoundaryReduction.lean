/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FollowerLoadColumn.Defs
public import FollowerLoadColumn.Spectral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Degenerate Boundary Reduction Proposition (`P0`)

Proves `degenerate_boundary_reduction`: every degenerate boundary configuration
`(α, β) ∈ 𝒫_n \ 𝒫_n°` (`n ≥ 2`) reduces uniquely to an interior configuration
`(αr, βr) ∈ 𝒫_m°` (`1 ≤ m < n`) with merged tip-mass scale `s ≥ 1`, preserving
characteristic polynomials up to `X^(n - m)` and all nonzero generalized-eigenspace
dimensions, giving `κ_crit^{active}(α, β) = κ_crit(αr, βr)` and `κ_crit^{strict}(α, β) = 0`.
-/

@[expose] public section

namespace FollowerLoadColumn

open Polynomial Matrix Classical

/-- The explicit kernel `G(ξ, η)` agreeing with both branches of `deltaMat` whenever `x` is monotone. -/
noncomputable def deltaKernel (ξ η : ℝ) : ℝ :=
  if ξ ≤ η then Real.sin η - ξ * Real.cos η + Real.sin (ξ - η)
  else Real.sin η - η + ξ * (1 - Real.cos η)

lemma deltaMat_eq_deltaKernel {n : ℕ} {x : Fin n → ℝ} (hmono : Monotone x) (i j : Fin n) :
    deltaMat x i j = deltaKernel (x i) (x j) := by
  unfold deltaMat deltaKernel
  simp only [Matrix.of_apply]
  split_ifs with hij hle hle
  · rfl
  · exact absurd (hmono hij) hle
  · have hge : x j ≤ x i := hmono (le_of_not_ge hij)
    have heq : x i = x j := le_antisymm hle hge
    rw [heq, sub_self, Real.sin_zero]
    ring
  · rfl

lemma deltaKernel_zero_left_of_nonneg {η : ℝ} (hη : 0 ≤ η) : deltaKernel 0 η = 0 := by
  unfold deltaKernel
  simp only [hη, ↓reduceIte, zero_mul, sub_zero, zero_sub, Real.sin_neg]
  ring

lemma deltaKernel_zero_right_of_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) : deltaKernel ξ 0 = 0 := by
  unfold deltaKernel
  split_ifs with h
  · have h0 : ξ = 0 := le_antisymm h hξ
    rw [h0, sub_self, Real.sin_zero, zero_mul]; ring
  · rw [Real.sin_zero, Real.cos_zero]; ring

lemma strictMono_fin_unique {m : ℕ} {f g : Fin m → ℝ}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.image f Finset.univ = Finset.image g Finset.univ) : f = g := by
  ext i
  suffices h : ∀ k : ℕ, (hk : k < m) → f ⟨k, hk⟩ = g ⟨k, hk⟩ from h i.val i.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hmem_f : f ⟨k, hk⟩ ∈ Finset.image g Finset.univ := by
      rw [← him]; exact Finset.mem_image_of_mem f (Finset.mem_univ _)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem_f
    have hmem_g : g ⟨k, hk⟩ ∈ Finset.image f Finset.univ := by
      rw [him]; exact Finset.mem_image_of_mem g (Finset.mem_univ _)
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hmem_g
    have hjk : k ≤ j.val := by
      by_contra hlt
      push Not at hlt
      have hfg := ih j.val hlt j.isLt
      have hlt_f : f j < f ⟨k, hk⟩ := hf hlt
      rw [hfg, hj] at hlt_f
      exact lt_irrefl _ hlt_f
    have hlk : k ≤ l.val := by
      by_contra hlt
      push Not at hlt
      have hfg := ih l.val hlt l.isLt
      have hlt_g : g l < g ⟨k, hk⟩ := hg hlt
      rw [← hfg, hl] at hlt_g
      exact lt_irrefl _ hlt_g
    have hle1 : g ⟨k, hk⟩ ≤ f ⟨k, hk⟩ := by
      rw [← hj]
      exact hg.monotone hjk
    have hle2 : f ⟨k, hk⟩ ≤ g ⟨k, hk⟩ := by
      rw [← hl]
      exact hf.monotone hlk
    exact le_antisymm hle2 hle1

lemma isReducedConfig_unique {n m m' : ℕ} (hm_pos : 1 ≤ m) {α β : Fin n → ℝ}
    {αr βr : Fin m → ℝ} {α' β' : Fin m' → ℝ} {s s' : ℝ}
    (hr : IsReducedConfig α β αr βr s) (hr' : IsReducedConfig α β α' β' s') :
    ∃ hm : m' = m, s' = s ∧
      (∀ r : Fin m', α' r = αr (Fin.cast hm r) ∧ β' r = βr (Fin.cast hm r)) := by
  have him : Finset.image α' Finset.univ = Finset.image αr Finset.univ :=
    hr'.2.2.1.trans hr.2.2.1.symm
  have hcard' : (Finset.image α' Finset.univ).card = m' := by
    rw [Finset.card_image_of_injective _ hr'.1.1.injective, Finset.card_fin]
  have hcard : (Finset.image αr Finset.univ).card = m := by
    rw [Finset.card_image_of_injective _ hr.1.1.injective, Finset.card_fin]
  have hm : m' = m := by rw [← hcard', him, hcard]
  subst hm
  have hαeq : α' = αr := strictMono_fin_unique hr'.1.1 hr.1.1 him
  let last : Fin m' := ⟨m' - 1, by omega⟩
  have hlast_eq : last.val + 1 = m' := by dsimp [last]; omega
  have hβ_last : βr last = Real.pi / 4 := (hr.1.2.2.1 last hlast_eq).2
  have hβ'_last : β' last = Real.pi / 4 := (hr'.1.2.2.1 last hlast_eq).2
  have hs_eq : s' = s := by
    have h1 := hr'.2.2.2 last
    have h2 := hr.2.2.2 last
    rw [hβ'_last, Real.tan_pi_div_four, mul_one, hαeq] at h1
    rw [hβ_last, Real.tan_pi_div_four, mul_one] at h2
    exact h1.trans h2.symm
  refine ⟨rfl, hs_eq, fun r => ⟨congrFun hαeq r, ?_⟩⟩
  by_cases hrl : r.val + 1 = m'
  · simp only [Fin.cast_refl, id_eq]
    rw [(hr'.1.2.2.1 r hrl).2, (hr.1.2.2.1 r hrl).2]
  · have hlt : r.val + 1 < m' := by omega
    have htan : Real.tan (β' r) = Real.tan (βr r) := by
      have h1 := hr'.2.2.2 r
      have h2 := hr.2.2.2 r
      rw [hs_eq, hαeq] at h1
      have hmul : s * Real.tan (β' r) = s * Real.tan (βr r) := h1.trans h2.symm
      exact mul_left_cancel₀ (by linarith [hr.2.1]) hmul
    have hIoo1 : β' r ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      have ⟨h0, h2⟩ := hr'.1.2.2.2 r hlt
      exact ⟨by linarith [Real.pi_pos], h2⟩
    have hIoo2 : βr r ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      have ⟨h0, h2⟩ := hr.1.2.2.2 r hlt
      exact ⟨by linarith [Real.pi_pos], h2⟩
    exact Real.strictMonoOn_tan.injOn hIoo1 hIoo2 htan

lemma isReducedConfig_self_of_isInterior {n : ℕ} {α β : Fin n → ℝ} (hint : IsInterior α β) :
    IsReducedConfig α β α β 1 := by
  have htan_pos : ∀ i : Fin n, 0 < Real.tan (β i) := by
    intro i
    by_cases hi : i.val + 1 = n
    · rw [(hint.2.2.1 i hi).2, Real.tan_pi_div_four]; norm_num
    · have ⟨h0, h2⟩ := hint.2.2.2 i (by omega)
      exact Real.tan_pos_of_pos_of_lt_pi_div_two h0 h2
  refine ⟨hint, le_rfl, ?_, ?_⟩
  · have hfilt : Finset.univ.filter (fun i : Fin n => 0 < α i ∧ 0 < Real.tan (β i)) = Finset.univ := by
      ext i; simp [ (hint.2.1 i).1, htan_pos i]
    rw [hfilt]
  · intro r
    have hfilt : Finset.univ.filter (fun i : Fin n => α i = α r ∧ 0 < Real.tan (β i)) = {r} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨heq, _⟩ => hint.1.injective heq, by rintro rfl; exact ⟨rfl, htan_pos i⟩⟩
    rw [hfilt, Finset.sum_singleton, one_mul]

lemma kappaCritActive_eq_kappaCritStrict_of_isInterior {n : ℕ} (hn : 1 ≤ n)
    {α β : Fin n → ℝ} (hint : IsInterior α β) :
    kappaCritActive α β = kappaCritStrict α β := by
  unfold kappaCritActive kappaCritStrict
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ht, hact⟩
    refine ⟨ht, fun κ hκ0 hκt => ?_⟩
    obtain ⟨m, αr, βr, s, hred, hstab⟩ := hact κ hκ0 hκt
    obtain ⟨hm, _, hfg⟩ := isReducedConfig_unique hn (isReducedConfig_self_of_isInterior hint) hred
    subst hm
    have hα : αr = α := funext fun r => (hfg r).1
    have hβ : βr = β := funext fun r => (hfg r).2
    simpa [hα, hβ] using hstab
  · rintro ⟨ht, hst⟩
    refine ⟨ht, fun κ hκ0 hκt => ⟨n, α, β, 1, isReducedConfig_self_of_isInterior hint, hst κ hκ0 hκt⟩⟩

/-- Existence of the reduced interior configuration for any admissible `(α, β)` with `n ≥ 1`. -/
lemma exists_isReducedConfig {n : ℕ} (hn : 1 ≤ n) {α β : Fin n → ℝ} (hadm : IsAdmissible α β) :
    ∃ (m : ℕ) (αr βr : Fin m → ℝ) (s : ℝ),
      1 ≤ m ∧ m ≤ n ∧ IsReducedConfig α β αr βr s ∧ (¬ IsInterior α β → m < n) := by
  set A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 0 < α i ∧ 0 < Real.tan (β i))
  set posSet : Finset ℝ := A.image α
  let last_n : Fin n := ⟨n - 1, by omega⟩
  have hlast_eq : last_n.val + 1 = n := by dsimp [last_n]; omega
  have hlast_α : α last_n = 1 := (hadm.2.2.1 last_n hlast_eq).1
  have hlast_β : β last_n = Real.pi / 4 := (hadm.2.2.1 last_n hlast_eq).2
  have hlast_mem_A : last_n ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hlast_α, hlast_β,
      Real.tan_pi_div_four]
    norm_num
  have hone_mem : (1 : ℝ) ∈ posSet := by
    rw [← hlast_α]
    exact Finset.mem_image_of_mem α hlast_mem_A
  set m : ℕ := posSet.card
  have hm1 : 1 ≤ m := Finset.card_pos.mpr ⟨1, hone_mem⟩
  have hmn : m ≤ n := by
    calc posSet.card ≤ A.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ A
      _ = n := Finset.card_fin n
  set αr : Fin m → ℝ := fun r => (posSet.orderEmbOfFin rfl r : ℝ)
  have hαr_mono : StrictMono αr := (posSet.orderEmbOfFin rfl).strictMono
  have hαr_img : Finset.image αr Finset.univ = posSet := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, αr]
    constructor
    · rintro ⟨r, rfl⟩
      exact Finset.orderEmbOfFin_mem posSet rfl r
    · intro hx
      have hrange := Finset.range_orderEmbOfFin posSet rfl
      have hx' : x ∈ Set.range (posSet.orderEmbOfFin rfl) := by
        rw [hrange]; exact hx
      exact hx'
  have hαr_pos_le : ∀ r : Fin m, 0 < αr r ∧ αr r ≤ 1 := by
    intro r
    have hmem : αr r ∈ posSet := by
      rw [← hαr_img]; exact Finset.mem_image_of_mem αr (Finset.mem_univ r)
    obtain ⟨i, hiA, hiα⟩ := Finset.mem_image.mp hmem
    have hi_pos : 0 < α i := (Finset.mem_filter.mp hiA).2.1
    have hi_le : α i ≤ 1 := (hadm.2.1 i).2
    rw [← hiα]
    exact ⟨hi_pos, hi_le⟩
  have hαr_last : ∀ r : Fin m, r.val + 1 = m → αr r = 1 := by
    intro r hr
    have h1mem : (1 : ℝ) ∈ Finset.image αr Finset.univ := by rw [hαr_img]; exact hone_mem
    obtain ⟨r₁, _, hr₁⟩ := Finset.mem_image.mp h1mem
    have hle1 : αr r ≤ 1 := (hαr_pos_le r).2
    have hle2 : r₁ ≤ r := by
      show r₁.val ≤ r.val
      omega
    have hge1 : 1 ≤ αr r := hr₁ ▸ hαr_mono.monotone hle2
    exact le_antisymm hle1 hge1
  set w : Fin m → ℝ := fun r =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => α i = αr r ∧ 0 < Real.tan (β i)), Real.tan (β i)
  have hw_pos : ∀ r : Fin m, 0 < w r := by
    intro r
    have hmem : αr r ∈ posSet := by
      rw [← hαr_img]; exact Finset.mem_image_of_mem αr (Finset.mem_univ r)
    obtain ⟨i₀, hi₀A, hi₀α⟩ := Finset.mem_image.mp hmem
    have hi₀_tan : 0 < Real.tan (β i₀) := (Finset.mem_filter.mp hi₀A).2.2
    have hi₀_in : i₀ ∈ Finset.univ.filter (fun i : Fin n => α i = αr r ∧ 0 < Real.tan (β i)) := by
      simp [hi₀α, hi₀_tan]
    have hle : Real.tan (β i₀) ≤ w r := by
      dsimp [w]
      exact Finset.single_le_sum (f := fun i => Real.tan (β i))
        (fun i hi => le_of_lt (Finset.mem_filter.mp hi).2.2) hi₀_in
    linarith
  let last_m : Fin m := ⟨m - 1, by omega⟩
  have hlast_m_eq : last_m.val + 1 = m := by dsimp [last_m]; omega
  set s : ℝ := w last_m
  have hs_ge1 : 1 ≤ s := by
    have hmem : last_n ∈ Finset.univ.filter (fun i : Fin n => α i = αr last_m ∧ 0 < Real.tan (β i)) := by
      simp [hlast_α, hαr_last last_m hlast_m_eq, hlast_β, Real.tan_pi_div_four]
    have hle : Real.tan (β last_n) ≤ s := by
      dsimp [s, w]
      exact Finset.single_le_sum (f := fun i => Real.tan (β i))
        (fun i hi => le_of_lt (Finset.mem_filter.mp hi).2.2) hmem
    rw [hlast_β, Real.tan_pi_div_four] at hle
    exact hle
  set βr : Fin m → ℝ := fun r => Real.arctan (w r / s)
  have hβr_last : ∀ r : Fin m, r.val + 1 = m → βr r = Real.pi / 4 := by
    intro r hr
    have hr_eq : r = last_m := Fin.ext (by dsimp [last_m]; omega)
    rw [hr_eq]
    dsimp [βr, s]
    rw [div_self (by linarith [hs_ge1]), Real.arctan_one]
  have hβr_int : ∀ r : Fin m, r.val + 1 < m → 0 < βr r ∧ βr r < Real.pi / 2 := by
    intro r _
    dsimp [βr]
    have hdiv_pos : 0 < w r / s := div_pos (hw_pos r) (by linarith)
    exact ⟨Real.arctan_pos.mpr hdiv_pos, Real.arctan_lt_pi_div_two _⟩
  have hint_r : IsInterior αr βr :=
    ⟨hαr_mono, hαr_pos_le, fun r hr => ⟨hαr_last r hr, hβr_last r hr⟩, hβr_int⟩
  have hred : IsReducedConfig α β αr βr s := by
    refine ⟨hint_r, hs_ge1, hαr_img, fun r => ?_⟩
    dsimp [βr]
    rw [Real.tan_arctan]
    field_simp [show s ≠ 0 by linarith]
    rfl
  refine ⟨m, αr, βr, s, hm1, hmn, hred, ?_⟩
  intro hnot
  by_contra hge
  have hmeq : m = n := by omega
  have hAcard : A.card = n := by
    have h1 : posSet.card ≤ A.card := Finset.card_image_le
    have h2 : A.card ≤ n := by simpa using Finset.card_le_univ A
    omega
  have hAuniv : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hAcard)
  have hinj : Function.Injective α := by
    have hcard_img : (Finset.univ.image α).card = (Finset.univ : Finset (Fin n)).card := by
      rw [← hAuniv, hAcard]; exact hmeq
    have h := Finset.card_image_iff.mp hcard_img
    exact fun x y hxy => h (Finset.mem_univ x) (Finset.mem_univ y) hxy
  have hα_smono : StrictMono α := hadm.1.strictMono_of_injective hinj
  have hα_pos : ∀ i : Fin n, 0 < α i ∧ α i ≤ 1 := by
    intro i
    have hiA : i ∈ A := hAuniv ▸ Finset.mem_univ i
    exact ⟨(Finset.mem_filter.mp hiA).2.1, (hadm.2.1 i).2⟩
  have hβ_pos : ∀ i : Fin n, i.val + 1 < n → 0 < β i ∧ β i < Real.pi / 2 := by
    intro i hi
    have hiA : i ∈ A := hAuniv ▸ Finset.mem_univ i
    have htan_pos : 0 < Real.tan (β i) := (Finset.mem_filter.mp hiA).2.2
    have ⟨hge0, hlt⟩ := hadm.2.2.2 i hi
    have hne0 : β i ≠ 0 := by
      intro h0; rw [h0, Real.tan_zero] at htan_pos; exact lt_irrefl 0 htan_pos
    exact ⟨lt_of_le_of_ne hge0 (Ne.symm hne0), hlt⟩
  exact hnot ⟨hα_smono, hα_pos, hadm.2.2.1, hβ_pos⟩

/-- Step 0.1 helper: block lower-triangular matrix `[A, 0; B, 0]` has charpoly `X^|q| * A.charpoly`. -/
lemma charpoly_fromBlocks_zero_right {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q]
    (A : Matrix p p ℝ) (B : Matrix q p ℝ) :
    (Matrix.fromBlocks A (0 : Matrix p q ℝ) B (0 : Matrix q q ℝ)).charpoly =
      Polynomial.X ^ (Fintype.card q) * A.charpoly := by
  rw [Matrix.charpoly, Matrix.charmatrix]
  have hblk : Matrix.scalar (p ⊕ q) Polynomial.X -
      Polynomial.C.mapMatrix (Matrix.fromBlocks A 0 B 0) =
      Matrix.fromBlocks (Matrix.scalar p Polynomial.X - Polynomial.C.mapMatrix A)
        (0 : Matrix p q ℝ[X])
        (-(B.map Polynomial.C))
        (Matrix.scalar q Polynomial.X) := by
    apply Matrix.ext; intro i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.scalar_apply, Matrix.diagonal_apply,
      RingHom.mapMatrix_apply]
  rw [hblk, Matrix.det_fromBlocks_zero₁₂,
    show (Matrix.scalar q (Polynomial.X : ℝ[X])).det = Polynomial.X ^ Fintype.card q by
      rw [Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ],
    mul_comm]
  rfl

/-- Step 0.1 helper: block lower-triangular operator `(T, 0; B, 0) - zI` has the same generalized
eigenspace dimension as `T - zI` for every `z ≠ 0` and `k ≥ 1`. -/
lemma finrank_ker_fromBlocks_zero_right {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q]
    (A : Matrix p p ℂ) (B : Matrix q p ℂ) {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    Module.finrank ℂ (LinearMap.ker (((Matrix.fromBlocks A (0 : Matrix p q ℂ) B 0).toLin' -
        z • LinearMap.id) ^ k)) =
      Module.finrank ℂ (LinearMap.ker ((A.toLin' - z • LinearMap.id) ^ k)) := by
  set M := Matrix.fromBlocks A (0 : Matrix p q ℂ) B (0 : Matrix q q ℂ)
  set T : Module.End ℂ (p ⊕ q → ℂ) := M.toLin' - z • LinearMap.id
  set TA : Module.End ℂ (p → ℂ) := A.toLin' - z • LinearMap.id
  -- By induction on k, there exists a linear map C_k : (p → ℂ) →ₗ[ℂ] (q → ℂ) such that
  -- `(T ^ k) (Sum.elim v₁ v₂) = Sum.elim ((TA ^ k) v₁) (C_k v₁ + (-z)^k • v₂)`.
  have hpow : ∀ k : ℕ, ∃ Ck : (p → ℂ) →ₗ[ℂ] (q → ℂ),
      ∀ (v₁ : p → ℂ) (v₂ : q → ℂ),
        (T ^ k) (Sum.elim v₁ v₂) = Sum.elim ((TA ^ k) v₁) (Ck v₁ + (-z) ^ k • v₂) := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, fun v₁ v₂ => ?_⟩
      ext x; cases x <;> simp
    | succ k ih =>
      obtain ⟨Ck, hCk⟩ := ih
      let Cnext : (p → ℂ) →ₗ[ℂ] (q → ℂ) := B.toLin'.comp (TA ^ k) + (-z) • Ck
      refine ⟨Cnext, fun v₁ v₂ => ?_⟩
      rw [pow_succ', Module.End.mul_apply, hCk v₁ v₂]
      ext x
      cases x with
      | inl i =>
        simp [T, TA, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          pow_succ', Module.End.mul_apply]
      | inr j =>
        simp only [T, M, Cnext, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          LinearMap.add_apply, LinearMap.comp_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          Sum.elim_inr, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, Sum.elim_inl, smul_eq_mul, pow_succ']
        ring
  obtain ⟨Ck, hCk⟩ := hpow k
  have hnegz_pow : (-z) ^ k ≠ 0 := pow_ne_zero k (neg_ne_zero.mpr hz)
  -- Explicit linear equivalence `ker (T ^ k) ≃ₗ[ℂ] ker (TA ^ k)` via projection to `p`.
  let fwd : LinearMap.ker (T ^ k) →ₗ[ℂ] LinearMap.ker (TA ^ k) :=
    { toFun := fun v => ⟨fun i => v.1 (Sum.inl i), by
        rw [LinearMap.mem_ker]
        have hv : (T ^ k) v.1 = 0 := LinearMap.mem_ker.mp v.2
        have hdecomp : v.1 = Sum.elim (fun i => v.1 (Sum.inl i)) (fun j => v.1 (Sum.inr j)) := by
          ext x; cases x <;> rfl
        rw [hdecomp, hCk] at hv
        ext i
        simpa using congrFun hv (Sum.inl i)⟩
      map_add' := fun u v => by ext i; rfl
      map_smul' := fun c u => by ext i; rfl }
  let bwd : LinearMap.ker (TA ^ k) →ₗ[ℂ] LinearMap.ker (T ^ k) :=
    { toFun := fun v₁ => ⟨Sum.elim v₁.1 (-(((-z) ^ k)⁻¹ • Ck v₁.1)), by
        rw [LinearMap.mem_ker, hCk]
        have hv₁ : (TA ^ k) v₁.1 = 0 := LinearMap.mem_ker.mp v₁.2
        rw [hv₁]
        ext x
        cases x with
        | inl i => rfl
        | inr j =>
          simp only [Sum.elim_inr, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply,
            smul_eq_mul]
          calc Ck v₁.1 j + (-z) ^ k * -(((-z) ^ k)⁻¹ * Ck v₁.1 j)
              = Ck v₁.1 j - ((-z) ^ k * ((-z) ^ k)⁻¹) * Ck v₁.1 j := by ring
            _ = 0 := by rw [mul_inv_cancel₀ hnegz_pow, one_mul, sub_self]⟩
      map_add' := fun u v => by
        ext x
        cases x with
        | inl i => rfl
        | inr j =>
          simp only [Sum.elim_inr, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, map_add,
            smul_eq_mul, Submodule.coe_add]
          ring
      map_smul' := fun c u => by
        ext x
        cases x with
        | inl i => rfl
        | inr j =>
          simp only [Sum.elim_inr, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
            Submodule.coe_smul_of_tower, map_smul, RingHom.id_apply]
          ring }
  have hleft : Function.LeftInverse bwd fwd := by
    intro v
    ext x
    cases x with
    | inl i => rfl
    | inr j =>
      have hv : (T ^ k) v.1 = 0 := LinearMap.mem_ker.mp v.2
      have hdecomp : v.1 = Sum.elim (fun i => v.1 (Sum.inl i)) (fun j => v.1 (Sum.inr j)) := by
        ext y; cases y <;> rfl
      rw [hdecomp, hCk] at hv
      have hj : Ck (fun i => v.1 (Sum.inl i)) j + (-z) ^ k * v.1 (Sum.inr j) = 0 := by
        simpa using congrFun hv (Sum.inr j)
      change -(((-z) ^ k)⁻¹ * Ck (fun i => v.1 (Sum.inl i)) j) = v.1 (Sum.inr j)
      have h1 : (-z) ^ k * v.1 (Sum.inr j) = -Ck (fun i => v.1 (Sum.inl i)) j :=
        eq_neg_of_add_eq_zero_right hj
      calc -(((-z) ^ k)⁻¹ * Ck (fun i => v.1 (Sum.inl i)) j)
          = ((-z) ^ k)⁻¹ * (-Ck (fun i => v.1 (Sum.inl i)) j) := by ring
        _ = ((-z) ^ k)⁻¹ * ((-z) ^ k * v.1 (Sum.inr j)) := by rw [← h1]
        _ = v.1 (Sum.inr j) := inv_mul_cancel_left₀ hnegz_pow _
  have hright : Function.RightInverse bwd fwd := by
    intro v₁
    ext i; rfl
  exact (LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hright) (LinearMap.ext hleft)).finrank_eq

/-- Step 0.2 helper: Sylvester/Flanders charpoly identity `X^|q| * (E*F).charpoly = X^|p| * (F*E).charpoly`. -/
lemma charpoly_mul_comm_pow {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q]
    (E : Matrix p q ℝ) (F : Matrix q p ℝ) :
    Polynomial.X ^ Fintype.card q * (E * F).charpoly =
      Polynomial.X ^ Fintype.card p * (F * E).charpoly := by
  let EC : Matrix p q ℝ[X] := E.map Polynomial.C
  let FC : Matrix q p ℝ[X] := F.map Polynomial.C
  let U : Matrix (p ⊕ q) (p ⊕ q) ℝ[X] := Matrix.fromBlocks 1 EC 0 1
  let L : Matrix (p ⊕ q) (p ⊕ q) ℝ[X] :=
    Matrix.fromBlocks (Matrix.scalar p Polynomial.X - EC * FC) 0 FC (Matrix.scalar q Polynomial.X)
  let R : Matrix (p ⊕ q) (p ⊕ q) ℝ[X] :=
    Matrix.fromBlocks (Matrix.scalar p Polynomial.X) 0 FC (Matrix.scalar q Polynomial.X - FC * EC)
  have hmul : U * L = R * U := by
    have hsm1 : Matrix.scalar p (Polynomial.X : ℝ[X]) * EC = (Polynomial.X : ℝ[X]) • EC := by
      apply Matrix.ext; intro i j; simp [Matrix.scalar_apply, Matrix.diagonal_mul]
    have hsm2 : EC * Matrix.scalar q (Polynomial.X : ℝ[X]) = (Polynomial.X : ℝ[X]) • EC := by
      apply Matrix.ext; intro i j; simp [Matrix.scalar_apply, Matrix.mul_diagonal, mul_comm]
    have hsm3 : Matrix.scalar q (Polynomial.X : ℝ[X]) * FC = (Polynomial.X : ℝ[X]) • FC := by
      apply Matrix.ext; intro i j; simp [Matrix.scalar_apply, Matrix.diagonal_mul]
    have hsm4 : FC * Matrix.scalar p (Polynomial.X : ℝ[X]) = (Polynomial.X : ℝ[X]) • FC := by
      apply Matrix.ext; intro i j; simp [Matrix.scalar_apply, Matrix.mul_diagonal, mul_comm]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1
    · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, add_zero, sub_add_cancel]
    · simp only [Matrix.mul_one, Matrix.one_mul, zero_add, add_zero, hsm1, hsm2]
    · simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, zero_add, add_zero]
    · simp only [Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul, zero_add, add_sub_cancel]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  have hdetU : U.det = 1 := by
    dsimp [U]; rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  rw [hdetU, one_mul, mul_one] at hdet
  have hdetL : L.det = (E * F).charpoly * Polynomial.X ^ Fintype.card q := by
    dsimp [L]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
    congr 1
    rw [Matrix.charpoly, Matrix.charmatrix]
    congr 1
    ext i j
    simp [EC, FC, Matrix.mul_apply]
  have hdetR : R.det = Polynomial.X ^ Fintype.card p * (F * E).charpoly := by
    dsimp [R]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
    congr 1
    rw [Matrix.charpoly, Matrix.charmatrix]
    congr 1
    ext i j
    simp [EC, FC, Matrix.mul_apply]
  rw [hdetL, hdetR] at hdet
  rw [mul_comm]
  exact hdet

/-- Step 0.2 helper (one direction): `dim ker ((P*Q - zI)^k) ≤ dim ker ((Q*P - zI)^k)` for `z ≠ 0`. -/
lemma finrank_ker_mul_comm_le {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b]
    (P : Matrix a b ℂ) (Q : Matrix b a ℂ) {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    Module.finrank ℂ (LinearMap.ker (((P * Q).toLin' - z • LinearMap.id) ^ k)) ≤
      Module.finrank ℂ (LinearMap.ker (((Q * P).toLin' - z • LinearMap.id) ^ k)) := by
  set TPQ : Module.End ℂ (a → ℂ) := (P * Q).toLin' - z • LinearMap.id
  set TQP : Module.End ℂ (b → ℂ) := (Q * P).toLin' - z • LinearMap.id
  have hintertwine : ∀ m : ℕ, (TQP ^ m).comp Q.toLin' = Q.toLin'.comp (TPQ ^ m) := by
    intro m
    induction m with
    | zero => apply LinearMap.ext; intro v; ext j; rfl
    | succ m ih =>
      have h1 : TQP.comp Q.toLin' = Q.toLin'.comp TPQ := by
        apply LinearMap.ext; intro v; ext j
        change ((Q * P).toLin' (Q.toLin' v) - z • Q.toLin' v) j =
          (Q.toLin' ((P * Q).toLin' v - z • v)) j
        rw [map_sub, map_smul]
        simp only [Pi.sub_apply, Pi.smul_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
          Matrix.mul_assoc]
      calc (TQP ^ (m + 1)).comp Q.toLin'
          = (TQP ^ m).comp (TQP.comp Q.toLin') := by rw [pow_succ]; rfl
        _ = (TQP ^ m).comp (Q.toLin'.comp TPQ) := by rw [h1]
        _ = ((TQP ^ m).comp Q.toLin').comp TPQ := rfl
        _ = (Q.toLin'.comp (TPQ ^ m)).comp TPQ := by rw [ih]
        _ = Q.toLin'.comp (TPQ ^ (m + 1)) := by rw [pow_succ]; rfl
  let φ : LinearMap.ker (TPQ ^ k) →ₗ[ℂ] LinearMap.ker (TQP ^ k) :=
    { toFun := fun v => ⟨Q.toLin' v.1, by
        rw [LinearMap.mem_ker]
        have h := congrFun (congrArg DFunLike.coe (hintertwine k)) v.1
        simp only [LinearMap.comp_apply] at h
        rw [h, LinearMap.mem_ker.mp v.2, map_zero]⟩
      map_add' := fun u v => Subtype.ext (map_add Q.toLin' u.1 v.1)
      map_smul' := fun c u => Subtype.ext (map_smul Q.toLin' c u.1) }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hQv : Q.toLin' v.1 = 0 := congrArg Subtype.val hv
    have hPQv : (P * Q).toLin' v.1 = 0 := by
      rw [Matrix.toLin'_mul, LinearMap.comp_apply, hQv, map_zero]
    have hpow_v : ∀ m : ℕ, (TPQ ^ m) v.1 = (-z) ^ m • v.1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul]
        have hstep : TPQ v.1 = (-z) • v.1 := by
          change (P * Q).toLin' v.1 - z • v.1 = (-z) • v.1
          rw [hPQv, zero_sub, neg_smul]
        rw [hstep, smul_smul, pow_succ]
    have hk0 : (TPQ ^ k) v.1 = 0 := LinearMap.mem_ker.mp v.2
    rw [hpow_v k] at hk0
    have hv0 : v.1 = 0 := (smul_eq_zero.mp hk0).resolve_left (pow_ne_zero k (neg_ne_zero.mpr hz))
    exact Subtype.ext hv0
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- Step 0.2 helper: nonzero generalized-eigenspace dimensions of `E * F` and `F * E` coincide. -/
lemma finrank_ker_mul_comm {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q]
    (E : Matrix p q ℂ) (F : Matrix q p ℂ) {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    Module.finrank ℂ (LinearMap.ker (((E * F).toLin' - z • LinearMap.id) ^ k)) =
      Module.finrank ℂ (LinearMap.ker (((F * E).toLin' - z • LinearMap.id) ^ k)) :=
  le_antisymm (finrank_ker_mul_comm_le E F hz k) (finrank_ker_mul_comm_le F E hz k)

/-- **Proposition (Degenerate Boundary Reduction, `P0`).** -/
theorem degenerate_boundary_reduction {n : ℕ} (hn : 2 ≤ n) (α β : Fin n → ℝ)
    (hadm : IsAdmissible α β) (hbdy : ¬ IsInterior α β) :
    ∃ (m : ℕ) (αr βr : Fin m → ℝ) (s : ℝ),
      1 ≤ m ∧ m < n ∧ IsReducedConfig α β αr βr s ∧
      (∀ (m' : ℕ) (α' β' : Fin m' → ℝ) (s' : ℝ), IsReducedConfig α β α' β' s' →
        ∃ hm : m' = m, s' = s ∧
          (∀ r : Fin m', α' r = αr (Fin.cast hm r) ∧ β' r = βr (Fin.cast hm r))) ∧
      (∀ κ : ℝ, 0 < κ →
        (influenceMat α β κ).charpoly = Polynomial.X ^ (n - m) * (s • influenceMat αr βr κ).charpoly ∧
        ∀ z : ℂ, z ≠ 0 → ∀ k : ℕ, 1 ≤ k →
          Module.finrank ℂ (LinearMap.ker ((((influenceMat α β κ).map Complex.ofReal).toLin' - z • LinearMap.id) ^ k)) =
            Module.finrank ℂ (LinearMap.ker (((((s • influenceMat αr βr κ).map Complex.ofReal).toLin' - z • LinearMap.id)) ^ k))) ∧
      kappaCritActive α β = kappaCritStrict αr βr ∧ kappaCritStrict α β = 0 := by
  obtain ⟨m, αr, βr, s, hm1, hmn, hred, hstrict⟩ := exists_isReducedConfig (by omega) hadm
  have hmlt : m < n := hstrict hbdy
  have hpartA : ∀ κ : ℝ, 0 < κ →
      (influenceMat α β κ).charpoly = Polynomial.X ^ (n - m) * (s • influenceMat αr βr κ).charpoly ∧
      ∀ z : ℂ, z ≠ 0 → ∀ k : ℕ, 1 ≤ k →
        Module.finrank ℂ (LinearMap.ker ((((influenceMat α β κ).map Complex.ofReal).toLin' - z • LinearMap.id) ^ k)) =
          Module.finrank ℂ (LinearMap.ker (((((s • influenceMat αr βr κ).map Complex.ofReal).toLin' - z • LinearMap.id)) ^ k)) := by
    intro κ hκ
    set A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 0 < α i ∧ 0 < Real.tan (β i))
    set M := influenceMat α β κ
    set Mr := s • influenceMat αr βr κ
    let e : Fin n ≃ {i : Fin n // i ∈ A} ⊕ {i : Fin n // i ∉ A} :=
      (Equiv.sumCompl (· ∈ A)).symm
    let M_AA : Matrix {i : Fin n // i ∈ A} {i : Fin n // i ∈ A} ℝ :=
      Matrix.of fun i j => M i.1 j.1
    let M_AcA : Matrix {i : Fin n // i ∉ A} {i : Fin n // i ∈ A} ℝ :=
      Matrix.of fun i j => M i.1 j.1
    -- For j ∉ A, column j of M is identically zero.
    have hcol_zero : ∀ i j : Fin n, j ∉ A → M i j = 0 := by
      intro i j hj
      dsimp [M, influenceMat]
      rw [Matrix.mul_diagonal]
      have hnot : ¬ (0 < α j ∧ 0 < Real.tan (β j)) := by
        simpa [A] using hj
      have hαnn : 0 ≤ α j := (hadm.2.1 j).1
      have htan_nn : 0 ≤ Real.tan (β j) := by
        by_cases hjlast : j.val + 1 = n
        · rw [(hadm.2.2.1 j hjlast).2, Real.tan_pi_div_four]; norm_num
        · have ⟨h0, h2⟩ := hadm.2.2.2 j (by omega)
          exact Real.tan_nonneg_of_nonneg_of_le_pi_div_two h0 (le_of_lt h2)
      by_cases hα0 : α j = 0
      · have hmono_κ : Monotone (fun k : Fin n => κ * α k) :=
          fun a b hab => mul_le_mul_of_nonneg_left (hadm.1 hab) (le_of_lt hκ)
        rw [deltaMat_eq_deltaKernel hmono_κ, hα0, mul_zero,
          deltaKernel_zero_right_of_nonneg (mul_nonneg (le_of_lt hκ) (hadm.2.1 i).1), zero_mul]
      · have hαpos : 0 < α j := lt_of_le_of_ne hαnn (Ne.symm hα0)
        have htan0 : Real.tan (β j) = 0 := by
          have : ¬ (0 < Real.tan (β j)) := fun h => hnot ⟨hαpos, h⟩
          linarith
        rw [htan0, mul_zero]
    have hreindex : M.reindex e e = Matrix.fromBlocks M_AA 0 M_AcA 0 := by
      ext x y
      cases x with
      | inl i =>
        cases y with
        | inl j => simp [e, M_AA, Matrix.reindex_apply, Matrix.submatrix_apply]
        | inr j =>
          simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, Matrix.fromBlocks_apply₁₂,
            Matrix.zero_apply]
          exact hcol_zero i.1 j.1 j.2
      | inr i =>
        cases y with
        | inl j => simp [e, M_AcA, Matrix.reindex_apply, Matrix.submatrix_apply]
        | inr j =>
          simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Equiv.sumCompl_apply_inr, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
          exact hcol_zero i.1 j.1 j.2
    -- Construct E : A × Fin m and F : Fin m × A with E * F = M_AA and F * E = Mr.
    let E : Matrix {i : Fin n // i ∈ A} (Fin m) ℝ :=
      Matrix.of fun i r => if α i.1 = αr r then 1 else 0
    let F : Matrix (Fin m) {i : Fin n // i ∈ A} ℝ :=
      deltaMat (fun r => κ * αr r) * E.transpose *
        Matrix.diagonal (fun j : {i : Fin n // i ∈ A} => Real.tan (β j.1))
    have hα_in_img : ∀ i : {i : Fin n // i ∈ A}, ∃! r : Fin m, α i.1 = αr r := by
      intro i
      have hmem : α i.1 ∈ Finset.image αr Finset.univ := by
        rw [hred.2.2.1]
        exact Finset.mem_image_of_mem α i.2
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
      exact ⟨r, hr.symm, fun r' hr' => hred.1.1.injective (hr'.symm.trans hr.symm)⟩
    have hEF : E * F = M_AA := by
      ext i j
      obtain ⟨ri, hri, hri_u⟩ := hα_in_img i
      obtain ⟨rj, hrj, hrj_u⟩ := hα_in_img j
      have hrowE : ∀ r : Fin m, E i r = if r = ri then 1 else 0 := by
        intro r
        dsimp [E]
        by_cases hr : r = ri
        · subst hr; simp [hri]
        · have hne : α i.1 ≠ αr r := fun h => hr (hri_u r h)
          simp [hr, hne]
      have hcolE : ∀ r : Fin m, E j r = if r = rj then 1 else 0 := by
        intro r
        dsimp [E]
        by_cases hr : r = rj
        · subst hr; simp [hrj]
        · have hne : α j.1 ≠ αr r := fun h => hr (hrj_u r h)
          simp [hr, hne]
      have hF_ij : F ri j = deltaMat (fun r => κ * αr r) ri rj * Real.tan (β j.1) := by
        dsimp [F]
        rw [Matrix.mul_diagonal, Matrix.mul_apply]
        have hsum : ∑ r : Fin m, deltaMat (fun r => κ * αr r) ri r * E.transpose r j =
            deltaMat (fun r => κ * αr r) ri rj := by
          trans (∑ r : Fin m, if r = rj then deltaMat (fun r => κ * αr r) ri r else 0)
          · refine Finset.sum_congr rfl fun r _ => ?_
            rw [Matrix.transpose_apply, hcolE r]
            split_ifs <;> ring
          · simp
        rw [hsum]
      rw [Matrix.mul_apply]
      have hsum : ∑ r : Fin m, E i r * F r j = F ri j := by
        trans (∑ r : Fin m, if r = ri then F r j else 0)
        · refine Finset.sum_congr rfl fun r _ => ?_
          rw [hrowE r]; split_ifs <;> ring
        · simp
      rw [hsum, hF_ij]
      dsimp [M_AA, M, influenceMat]
      rw [Matrix.mul_diagonal]
      have hmono_κ : Monotone (fun k : Fin n => κ * α k) :=
        fun a b hab => mul_le_mul_of_nonneg_left (hadm.1 hab) (le_of_lt hκ)
      have hmono_κr : Monotone (fun r : Fin m => κ * αr r) :=
        fun a b hab => mul_le_mul_of_nonneg_left (hred.1.1.monotone hab) (le_of_lt hκ)
      rw [deltaMat_eq_deltaKernel hmono_κ, deltaMat_eq_deltaKernel hmono_κr, hri, hrj]
    have hFE : F * E = Mr := by
      have hmid : E.transpose * (Matrix.diagonal (fun j : {i : Fin n // i ∈ A} => Real.tan (β j.1)) * E) =
          Matrix.diagonal (fun t : Fin m => s * Real.tan (βr t)) := by
        ext t u
        rw [Matrix.mul_apply]
        simp only [Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.diagonal_apply]
        by_cases htu : t = u
        · subst htu
          simp only [↓reduceIte]
          have hsum : ∑ j : {i : Fin n // i ∈ A}, E j t * (Real.tan (β j.1) * E j t) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin n => α i = αr t ∧ 0 < Real.tan (β i)),
                Real.tan (β i) := by
            have h1 : ∑ j : {i : Fin n // i ∈ A}, E j t * (Real.tan (β j.1) * E j t) =
                ∑ i ∈ A, if α i = αr t then Real.tan (β i) else 0 := by
              rw [← Finset.sum_coe_sort A]
              refine Finset.sum_congr rfl fun j _ => ?_
              dsimp [E]; split_ifs <;> ring
            rw [h1, ← Finset.sum_filter]
            congr 1
            ext i
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨_, ht⟩, hαeq⟩; exact ⟨hαeq, ht⟩
            · rintro ⟨hαeq, ht⟩
              exact ⟨⟨hαeq.symm ▸ (hred.1.2.1 t).1, ht⟩, hαeq⟩
          rw [hsum, ← hred.2.2.2 t]
        · simp only [htu, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro j _
          dsimp [E]
          split_ifs with h1 h2
          · exact absurd (hred.1.1.injective (h1.symm.trans h2)) htu
          · ring
          · ring
          · ring
      dsimp [F, Mr, influenceMat]
      calc (deltaMat fun r => κ * αr r) * E.transpose *
              Matrix.diagonal (fun j : {i : Fin n // i ∈ A} => Real.tan (β j.1)) * E
          = (deltaMat fun r => κ * αr r) *
              (E.transpose * (Matrix.diagonal (fun j : {i : Fin n // i ∈ A} => Real.tan (β j.1)) * E)) := by
            simp only [Matrix.mul_assoc]
        _ = (deltaMat fun r => κ * αr r) * Matrix.diagonal (fun t : Fin m => s * Real.tan (βr t)) := by
            rw [hmid]
        _ = s • ((deltaMat fun i => κ * αr i) * Matrix.diagonal (fun i => Real.tan (βr i))) := by
            ext r q; simp [Matrix.mul_diagonal, Matrix.smul_apply]; ring
    -- Combine Step 0.1 and Step 0.2 for charpoly
    have hcard_split : Fintype.card {i : Fin n // i ∈ A} + Fintype.card {i : Fin n // i ∉ A} = n := by
      have h1 := Fintype.card_congr e
      rw [Fintype.card_sum, Fintype.card_fin] at h1
      exact h1.symm
    have hm_le_A : m ≤ Fintype.card {i : Fin n // i ∈ A} := by
      have h1 : m = (A.image α).card := by
        have hc : (Finset.image αr Finset.univ).card = m := by
          rw [Finset.card_image_of_injective _ hred.1.1.injective, Finset.card_fin]
        rw [← hc, hred.2.2.1]
      rw [h1, Fintype.card_coe]
      exact Finset.card_image_le
    constructor
    · have hcp1 : M.charpoly = Polynomial.X ^ Fintype.card {i : Fin n // i ∉ A} * M_AA.charpoly := by
        have hre : M.charpoly = (M.reindex e e).charpoly := (Matrix.charpoly_reindex e M).symm
        rw [hre, hreindex, charpoly_fromBlocks_zero_right]
      have hcp2 : Polynomial.X ^ m * M_AA.charpoly =
          Polynomial.X ^ Fintype.card {i : Fin n // i ∈ A} * Mr.charpoly := by
        rw [← hEF, ← hFE]
        simpa [Fintype.card_fin] using charpoly_mul_comm_pow E F
      have hcp2' : M_AA.charpoly =
          Polynomial.X ^ (Fintype.card {i : Fin n // i ∈ A} - m) * Mr.charpoly := by
        have hXne : (Polynomial.X : ℝ[X]) ^ m ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
        apply mul_left_cancel₀ hXne
        rw [hcp2, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hm_le_A]
      rw [hcp1, hcp2', ← mul_assoc, ← pow_add]
      have hexp : Fintype.card {i : Fin n // i ∉ A} +
          (Fintype.card {i : Fin n // i ∈ A} - m) = n - m := by omega
      rw [hexp]
    · intro z hz k _
      -- Reindex invariance of ker dimension
      have hre_dim : Module.finrank ℂ (LinearMap.ker (((M.map Complex.ofReal).toLin' - z • LinearMap.id) ^ k)) =
          Module.finrank ℂ (LinearMap.ker ((((M.reindex e e).map Complex.ofReal).toLin' - z • LinearMap.id) ^ k)) := by
        let L1 : Module.End ℂ (Fin n → ℂ) := (M.map Complex.ofReal).toLin' - z • LinearMap.id
        let L2 : Module.End ℂ ({i : Fin n // i ∈ A} ⊕ {i : Fin n // i ∉ A} → ℂ) :=
          ((M.reindex e e).map Complex.ofReal).toLin' - z • LinearMap.id
        let reEquiv : (Fin n → ℂ) ≃ₗ[ℂ] ({i : Fin n // i ∈ A} ⊕ {i : Fin n // i ∉ A} → ℂ) :=
          LinearEquiv.funCongrLeft ℂ ℂ e.symm
        have hconj : ∀ m' : ℕ, (L2 ^ m').comp reEquiv.toLinearMap = reEquiv.toLinearMap.comp (L1 ^ m') := by
          intro m'
          induction m' with
          | zero => apply LinearMap.ext; intro v; ext x; rfl
          | succ m' ih =>
            have h1 : L2.comp reEquiv.toLinearMap = reEquiv.toLinearMap.comp L1 := by
              apply LinearMap.ext; intro v; ext x
              simp only [L1, L2, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
                LinearMap.id_apply, Pi.sub_apply, Pi.smul_apply, reEquiv, LinearEquiv.coe_coe,
                LinearEquiv.funCongrLeft_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
                Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
              congr 1
              exact (e.symm.sum_comp fun j =>
                Complex.ofReal (M (e.symm x) j) * v j)
            calc (L2 ^ (m' + 1)).comp reEquiv.toLinearMap
                = (L2 ^ m').comp (L2.comp reEquiv.toLinearMap) := by rw [pow_succ]; rfl
              _ = (L2 ^ m').comp (reEquiv.toLinearMap.comp L1) := by rw [h1]
              _ = ((L2 ^ m').comp reEquiv.toLinearMap).comp L1 := rfl
              _ = (reEquiv.toLinearMap.comp (L1 ^ m')).comp L1 := by rw [ih]
              _ = reEquiv.toLinearMap.comp (L1 ^ (m' + 1)) := by rw [pow_succ]; rfl
        let kerEquiv : LinearMap.ker (L1 ^ k) ≃ₗ[ℂ] LinearMap.ker (L2 ^ k) :=
          LinearEquiv.ofLinearMap
            { toFun := fun v => ⟨reEquiv v.1, by
                rw [LinearMap.mem_ker]
                have h := congrFun (congrArg DFunLike.coe (hconj k)) v.1
                change (L2 ^ k) (reEquiv v.1) = reEquiv ((L1 ^ k) v.1) at h
                rw [h, LinearMap.mem_ker.mp v.2, map_zero]⟩
              map_add' := fun u v => Subtype.ext (map_add reEquiv u.1 v.1)
              map_smul' := fun c u => Subtype.ext (map_smul reEquiv c u.1) }
            { toFun := fun w => ⟨reEquiv.symm w.1, by
                rw [LinearMap.mem_ker]
                apply reEquiv.injective
                have h := congrFun (congrArg DFunLike.coe (hconj k)) (reEquiv.symm w.1)
                change (L2 ^ k) (reEquiv (reEquiv.symm w.1)) = reEquiv ((L1 ^ k) (reEquiv.symm w.1)) at h
                rw [reEquiv.apply_symm_apply] at h
                rw [← h, LinearMap.mem_ker.mp w.2, map_zero]⟩
              map_add' := fun u v => Subtype.ext (map_add reEquiv.symm u.1 v.1)
              map_smul' := fun c u => Subtype.ext (map_smul reEquiv.symm c u.1) }
            (LinearMap.ext fun w => Subtype.ext (reEquiv.apply_symm_apply w.1))
            (LinearMap.ext fun v => Subtype.ext (reEquiv.symm_apply_apply v.1))
        exact kerEquiv.finrank_eq
      rw [hre_dim, hreindex]
      have hmap_blk : (Matrix.fromBlocks M_AA (0 : Matrix _ {i : Fin n // i ∉ A} ℝ) M_AcA
            (0 : Matrix _ {i : Fin n // i ∉ A} ℝ)).map Complex.ofReal =
          Matrix.fromBlocks (M_AA.map Complex.ofReal) (0 : Matrix _ {i : Fin n // i ∉ A} ℂ)
            (M_AcA.map Complex.ofReal) (0 : Matrix _ {i : Fin n // i ∉ A} ℂ) := by
        apply Matrix.ext; intro x y; cases x <;> cases y <;> simp [Matrix.fromBlocks]
      rw [hmap_blk, finrank_ker_fromBlocks_zero_right _ _ hz k]
      have hEF_C : M_AA.map Complex.ofReal = E.map Complex.ofReal * F.map Complex.ofReal := by
        rw [← hEF]; ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
      have hFE_C : Mr.map Complex.ofReal = F.map Complex.ofReal * E.map Complex.ofReal := by
        rw [← hFE]; ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [hEF_C, hFE_C]
      exact finrank_ker_mul_comm (E.map Complex.ofReal) (F.map Complex.ofReal) hz k
  refine ⟨m, αr, βr, s, hm1, hmlt, hred,
    fun m' α' β' s' hr' => isReducedConfig_unique hm1 hred hr', hpartA, ?_, ?_⟩
  -- Part B: kappaCritActive α β = kappaCritStrict αr βr
  · unfold kappaCritActive kappaCritStrict
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ht, hact⟩
      refine ⟨ht, fun κ hκ0 hκt => ?_⟩
      obtain ⟨m', α', β', s', hr', hstab⟩ := hact κ hκ0 hκt
      obtain ⟨hm, _, hfg⟩ := isReducedConfig_unique hm1 hred hr'
      subst hm
      have hα : α' = αr := funext fun r => (hfg r).1
      have hβ : β' = βr := funext fun r => (hfg r).2
      simpa [hα, hβ] using hstab
    · rintro ⟨ht, hst⟩
      exact ⟨ht, fun κ hκ0 hκt => ⟨m, αr, βr, s, hred, hst κ hκ0 hκt⟩⟩
  -- Part C: kappaCritStrict α β = 0
  · have hnot : ∀ κ : ℝ, 0 < κ → ¬ IsStableMatrix (influenceMat α β κ) := by
      intro κ hκ hstab
      have hzero_root : Polynomial.aeval (0 : ℂ) (influenceMat α β κ).charpoly = 0 := by
        rw [(hpartA κ hκ).1, map_mul, map_pow, Polynomial.aeval_X, zero_pow (by omega), zero_mul]
      have hpos := (hstab.1 0 hzero_root).2
      simp at hpos
    have hset : {t : ℝ | 0 ≤ t ∧ ∀ κ : ℝ, 0 < κ → κ < t → IsStableMatrix (influenceMat α β κ)} = {0} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨ht0, hst⟩
        by_contra hne
        have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hne)
        exact hnot (t / 2) (by linarith) (hst (t / 2) (by linarith) (by linarith))
      · rintro rfl
        exact ⟨le_rfl, fun _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl 0)⟩
    unfold kappaCritStrict
    rw [hset, csSup_singleton]

end FollowerLoadColumn
