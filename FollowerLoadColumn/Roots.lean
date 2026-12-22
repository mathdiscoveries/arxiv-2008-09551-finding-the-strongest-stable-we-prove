/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FollowerLoadColumn.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Analytical Properties of `Δ₁(x) = sin x - x cos x`, Roots `κ_m`, and `p`, `q`

Establishes existence, uniqueness, monotonicity, and sign patterns of `Δ₁` and `κ_m`
for all `m : ℕ`, together with auxiliary identities for `2 - 2 cos x - x sin x`, `p(h)`,
and `q(h)`.
-/

@[expose] public section

namespace FollowerLoadColumn

lemma hasDerivAt_Delta1 (x : ℝ) : HasDerivAt Delta1 (x * Real.sin x) x := by
  unfold Delta1
  have h1 : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
  have h2 : HasDerivAt (fun t : ℝ => t * Real.cos t) (1 * Real.cos x + x * (-Real.sin x)) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
  convert h1.sub h2 using 1
  ring

lemma differentiable_Delta1 : Differentiable ℝ Delta1 :=
  fun x => (hasDerivAt_Delta1 x).differentiableAt

lemma continuous_Delta1 : Continuous Delta1 :=
  differentiable_Delta1.continuous

lemma deriv_Delta1 (x : ℝ) : deriv Delta1 x = x * Real.sin x :=
  (hasDerivAt_Delta1 x).deriv

lemma sin_add_nat_mul_pi (x : ℝ) (k : ℕ) :
    Real.sin (x + (k : ℝ) * Real.pi) = (-1 : ℝ) ^ k * Real.sin x := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [show x + ((k : ℝ) + 1) * Real.pi = (x + (k : ℝ) * Real.pi) + Real.pi by ring]
    rw [Real.sin_add_pi, ih, pow_succ]
    ring

lemma cos_add_nat_mul_pi (x : ℝ) (k : ℕ) :
    Real.cos (x + (k : ℝ) * Real.pi) = (-1 : ℝ) ^ k * Real.cos x := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [show x + ((k : ℝ) + 1) * Real.pi = (x + (k : ℝ) * Real.pi) + Real.pi by ring]
    rw [Real.cos_add_pi, ih, pow_succ]
    ring

lemma sin_nat_mul_pi (k : ℕ) : Real.sin ((k : ℝ) * Real.pi) = 0 := by
  have h := sin_add_nat_mul_pi 0 k
  rw [zero_add, Real.sin_zero, mul_zero] at h
  exact h

lemma cos_nat_mul_pi (k : ℕ) : Real.cos ((k : ℝ) * Real.pi) = (-1 : ℝ) ^ k := by
  have h := cos_add_nat_mul_pi 0 k
  rw [zero_add, Real.cos_zero, mul_one] at h
  exact h

lemma neg_one_pow_mul_self (k : ℕ) : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
  rw [← sq, ← pow_mul, mul_comm, pow_mul]
  norm_num

lemma Delta1_mul_pi (k : ℕ) :
    Delta1 ((k : ℝ) * Real.pi) = (-1 : ℝ) ^ (k + 1) * ((k : ℝ) * Real.pi) := by
  unfold Delta1
  rw [sin_nat_mul_pi, cos_nat_mul_pi, pow_succ]
  ring

lemma Delta1_add_half_pi (k : ℕ) :
    Delta1 (((k : ℝ) + 1 / 2) * Real.pi) = (-1 : ℝ) ^ k := by
  unfold Delta1
  have harg : (((k : ℝ) + 1 / 2) * Real.pi) = Real.pi / 2 + (k : ℝ) * Real.pi := by ring
  rw [harg, sin_add_nat_mul_pi, cos_add_nat_mul_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

lemma neg_one_pow_mul_sin_pos {k : ℕ} {x : ℝ}
    (hlo : (k : ℝ) * Real.pi < x) (hhi : x < ((k + 1 : ℕ) : ℝ) * Real.pi) :
    0 < (-1 : ℝ) ^ k * Real.sin x := by
  have hsub : 0 < x - (k : ℝ) * Real.pi := by linarith
  have hlt : x - (k : ℝ) * Real.pi < Real.pi := by
    push_cast at hhi
    linarith
  have hsin := Real.sin_pos_of_pos_of_lt_pi hsub hlt
  have heq : Real.sin x = (-1 : ℝ) ^ k * Real.sin (x - (k : ℝ) * Real.pi) := by
    have h1 : x = (x - (k : ℝ) * Real.pi) + (k : ℝ) * Real.pi := by ring
    conv_lhs => rw [h1]
    exact sin_add_nat_mul_pi _ k
  rw [heq, ← mul_assoc, neg_one_pow_mul_self, one_mul]
  exact hsin

lemma signed_Delta1_strictMonoOn (k : ℕ) :
    StrictMonoOn (fun x => (-1 : ℝ) ^ k * Delta1 x)
      (Set.Icc ((k : ℝ) * Real.pi) (((k + 1 : ℕ) : ℝ) * Real.pi)) := by
  intro a ha b hb hab
  have hftc : ∫ t in a..b, (-1 : ℝ) ^ k * (t * Real.sin t) =
      (-1 : ℝ) ^ k * Delta1 b - (-1 : ℝ) ^ k * Delta1 a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      exact (hasDerivAt_Delta1 x).const_mul ((-1 : ℝ) ^ k)
    · exact (continuous_const.mul (continuous_id.mul Real.continuous_sin)).intervalIntegrable a b
  have hpos_int : 0 < ∫ t in a..b, (-1 : ℝ) ^ k * (t * Real.sin t) := by
    apply intervalIntegral.integral_pos hab
    · exact (continuous_const.mul (continuous_id.mul Real.continuous_sin)).continuousOn
    · intro x hx
      by_cases hleft : x = (k : ℝ) * Real.pi
      · subst hleft; rw [sin_nat_mul_pi]; simp
      · by_cases hright : x = ((k + 1 : ℕ) : ℝ) * Real.pi
        · subst hright; rw [sin_nat_mul_pi]; simp
        · have hxlo : (k : ℝ) * Real.pi < x := lt_of_le_of_lt ha.1 hx.1
          have hxhi : x < ((k + 1 : ℕ) : ℝ) * Real.pi := lt_of_le_of_ne (le_trans hx.2 hb.2) hright
          have hxpos : 0 < x := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ (k : ℝ) * Real.pi) hxlo
          have hs : 0 < (-1 : ℝ) ^ k * Real.sin x := neg_one_pow_mul_sin_pos hxlo hxhi
          have hmul : (-1 : ℝ) ^ k * (x * Real.sin x) = x * ((-1 : ℝ) ^ k * Real.sin x) := by ring
          rw [hmul]
          exact le_of_lt (mul_pos hxpos hs)
    · refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have hlo : (k : ℝ) * Real.pi < (a + b) / 2 := by linarith [ha.1]
      have hhi : (a + b) / 2 < ((k + 1 : ℕ) : ℝ) * Real.pi := by linarith [hb.2]
      have hpos : 0 < (a + b) / 2 := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ (k : ℝ) * Real.pi) hlo
      have hs : 0 < (-1 : ℝ) ^ k * Real.sin ((a + b) / 2) := neg_one_pow_mul_sin_pos hlo hhi
      have hmul : (-1 : ℝ) ^ k * ((a + b) / 2 * Real.sin ((a + b) / 2)) =
          (a + b) / 2 * ((-1 : ℝ) ^ k * Real.sin ((a + b) / 2)) := by ring
      rw [hmul]
      exact mul_pos hpos hs
  linarith

lemma exists_unique_kappaRoot (m : ℕ) :
    ∃! x : ℝ, ((((m + 1 : ℕ) : ℝ) * Real.pi < x ∧ x < ((m : ℝ) + 3 / 2) * Real.pi) ∧
      Delta1 x = 0) := by
  set k : ℕ := m + 1
  set a : ℝ := (k : ℝ) * Real.pi
  set b : ℝ := ((m : ℝ) + 3 / 2) * Real.pi
  set c : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hab : a < b := by dsimp [a, b, k]; push_cast; linarith
  have hbc : b < c := by dsimp [b, c, k]; push_cast; linarith
  set f : ℝ → ℝ := fun x => (-1 : ℝ) ^ k * Delta1 x
  have hmono : StrictMonoOn f (Set.Icc a c) := signed_Delta1_strictMonoOn k
  have hfa : f a < 0 := by
    have h1 : f a = (-1 : ℝ) ^ k * Delta1 ((k : ℝ) * Real.pi) := rfl
    have hprod : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (k + 1) * ((k : ℝ) * Real.pi)) =
        -((k : ℝ) * Real.pi) := by
      rw [pow_succ]
      have hsq := neg_one_pow_mul_self k
      calc (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * -1 * ((k : ℝ) * Real.pi))
          = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (-((k : ℝ) * Real.pi)) := by ring
        _ = 1 * (-((k : ℝ) * Real.pi)) := by rw [hsq]
        _ = -((k : ℝ) * Real.pi) := one_mul _
    rw [h1, Delta1_mul_pi k, hprod]
    have hkpos : (0 : ℝ) < (k : ℝ) := by dsimp [k]; positivity
    nlinarith
  have hfb : 0 < f b := by
    change 0 < (-1 : ℝ) ^ k * Delta1 (((m : ℝ) + 3 / 2) * Real.pi)
    have hb_eq : (((m : ℝ) + 3 / 2) * Real.pi) = (((k : ℝ) + 1 / 2) * Real.pi) := by
      dsimp [k]; push_cast; ring
    rw [hb_eq, Delta1_add_half_pi k, neg_one_pow_mul_self k]
    norm_num
  have hcont : ContinuousOn f (Set.Icc a b) :=
    (continuous_const.mul continuous_Delta1).continuousOn
  obtain ⟨x, hxIoo, hfx⟩ := intermediate_value_Ioo (le_of_lt hab) hcont ⟨hfa, hfb⟩
  have hpow_ne : (-1 : ℝ) ^ k ≠ 0 := by positivity
  have hDx : Delta1 x = 0 := by
    dsimp [f] at hfx
    exact (mul_eq_zero.mp hfx).resolve_left hpow_ne
  refine ⟨x, ⟨hxIoo, hDx⟩, ?_⟩
  intro y hy
  have hfy : f y = 0 := by dsimp [f]; rw [hy.2, mul_zero]
  have hxIcc : x ∈ Set.Icc a c := ⟨le_of_lt hxIoo.1, le_of_lt (lt_trans hxIoo.2 hbc)⟩
  have hyIcc : y ∈ Set.Icc a c := ⟨le_of_lt hy.1.1, le_of_lt (lt_trans hy.1.2 hbc)⟩
  rcases lt_trichotomy y x with hlt | heq | hgt
  · exact absurd (hmono hyIcc hxIcc hlt) (by linarith)
  · exact heq
  · exact absurd (hmono hxIcc hyIcc hgt) (by linarith)

lemma kappaRoot_spec (m : ℕ) :
    ((((m + 1 : ℕ) : ℝ) * Real.pi < kappaRoot m ∧
      kappaRoot m < ((m : ℝ) + 3 / 2) * Real.pi) ∧ Delta1 (kappaRoot m) = 0) := by
  obtain ⟨x, hx, huniq⟩ := exists_unique_kappaRoot m
  have hset : {t : ℝ | (((m + 1 : ℕ) : ℝ) * Real.pi < t ∧ t < ((m : ℝ) + 3 / 2) * Real.pi) ∧
      Delta1 t = 0} = {x} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ht => huniq t ht, fun ht => ht ▸ hx⟩
  unfold kappaRoot
  rw [hset, csInf_singleton]
  exact hx

lemma kappaRoot_mem_Ioo (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * Real.pi < kappaRoot m ∧ kappaRoot m < ((m : ℝ) + 3 / 2) * Real.pi :=
  (kappaRoot_spec m).1

lemma Delta1_kappaRoot (m : ℕ) : Delta1 (kappaRoot m) = 0 :=
  (kappaRoot_spec m).2

lemma kappaRoot_pos (m : ℕ) : 0 < kappaRoot m := by
  have h1 := (kappaRoot_mem_Ioo m).1
  have h2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * Real.pi := by positivity
  linarith

lemma kappa0_gt_pi : Real.pi < kappa0 := by
  simpa using (kappaRoot_mem_Ioo 0).1

lemma kappa0_lt_three_halves_pi : kappa0 < 3 / 2 * Real.pi := by
  simpa using (kappaRoot_mem_Ioo 0).2

lemma kappa0_pos : 0 < kappa0 := kappaRoot_pos 0

lemma Delta1_kappa0 : Delta1 kappa0 = 0 := Delta1_kappaRoot 0

lemma sin_kappaRoot (m : ℕ) : Real.sin (kappaRoot m) = kappaRoot m * Real.cos (kappaRoot m) := by
  have h := Delta1_kappaRoot m
  unfold Delta1 at h
  linarith

lemma cos_kappaRoot_ne_zero (m : ℕ) : Real.cos (kappaRoot m) ≠ 0 := by
  intro hc
  have hs : Real.sin (kappaRoot m) = 0 := by rw [sin_kappaRoot, hc, mul_zero]
  have hsc := Real.sin_sq_add_cos_sq (kappaRoot m)
  rw [hs, hc] at hsc
  norm_num at hsc

lemma tan_kappaRoot (m : ℕ) : Real.tan (kappaRoot m) = kappaRoot m := by
  rw [Real.tan_eq_sin_div_cos, sin_kappaRoot]
  field_simp [cos_kappaRoot_ne_zero m]

lemma kappaRoot_unique {m : ℕ} {x : ℝ}
    (hlo : ((m + 1 : ℕ) : ℝ) * Real.pi ≤ x)
    (hhi : x ≤ ((m + 2 : ℕ) : ℝ) * Real.pi)
    (h0 : Delta1 x = 0) : x = kappaRoot m := by
  have hmono := signed_Delta1_strictMonoOn (m + 1)
  have hkm := kappaRoot_mem_Ioo m
  have hpi := Real.pi_pos
  have hkm_Icc : kappaRoot m ∈ Set.Icc (((m + 1 : ℕ) : ℝ) * Real.pi) (((m + 2 : ℕ) : ℝ) * Real.pi) := by
    constructor
    · exact le_of_lt hkm.1
    · have : ((m : ℝ) + 3 / 2) * Real.pi < ((m + 2 : ℕ) : ℝ) * Real.pi := by push_cast; linarith
      exact le_of_lt (lt_trans hkm.2 this)
  have hx_Icc : x ∈ Set.Icc (((m + 1 : ℕ) : ℝ) * Real.pi) (((m + 2 : ℕ) : ℝ) * Real.pi) := ⟨hlo, hhi⟩
  rcases lt_trichotomy x (kappaRoot m) with hlt | heq | hgt
  · have hlt' := hmono hx_Icc hkm_Icc hlt
    dsimp only at hlt'
    rw [h0, Delta1_kappaRoot m, mul_zero] at hlt'
    exact absurd hlt' (lt_irrefl 0)
  · exact heq
  · have hgt' := hmono hkm_Icc hx_Icc hgt
    dsimp only at hgt'
    rw [h0, Delta1_kappaRoot m, mul_zero] at hgt'
    exact absurd hgt' (lt_irrefl 0)

lemma kappaRoot_strictMono : StrictMono kappaRoot := by
  intro i j hij
  have hi := (kappaRoot_mem_Ioo i).2
  have hj := (kappaRoot_mem_Ioo j).1
  have hpi := Real.pi_pos
  have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
  have hmid : ((i : ℝ) + 3 / 2) * Real.pi < ((j + 1 : ℕ) : ℝ) * Real.pi := by
    push_cast; nlinarith
  linarith

lemma cos_kappa0_neg : Real.cos kappa0 < 0 := by
  have h1 := kappa0_gt_pi
  have h2 := kappa0_lt_three_halves_pi
  have hsin : Real.sin kappa0 < 0 := by
    have h := neg_one_pow_mul_sin_pos (k := 1) (x := kappa0) (by simpa using h1)
      (by push_cast; linarith [Real.pi_pos])
    simpa using h
  have hsc := sin_kappaRoot 0
  have hkp := kappa0_pos
  nlinarith

lemma cos_kappa1_pos : 0 < Real.cos (kappaRoot 1) := by
  have h1 := (kappaRoot_mem_Ioo 1).1
  have h2 := (kappaRoot_mem_Ioo 1).2
  have hsin : 0 < Real.sin (kappaRoot 1) := by
    have h := neg_one_pow_mul_sin_pos (k := 2) (x := kappaRoot 1)
      (by push_cast at h1 ⊢; linarith) (by push_cast at h2 ⊢; linarith [Real.pi_pos])
    simpa using h
  have hsc := sin_kappaRoot 1
  have hkp := kappaRoot_pos 1
  nlinarith

lemma Delta1_pos_of_Ioo_zero_kappa0 {x : ℝ} (h0 : 0 < x) (h1 : x < kappa0) :
    0 < Delta1 x := by
  have hpi := Real.pi_pos
  by_cases hle : x ≤ Real.pi
  · have hmono := signed_Delta1_strictMonoOn 0
    have hlt := hmono ⟨by simp, by push_cast; linarith⟩ ⟨by simp; linarith, by push_cast; linarith⟩ h0
    dsimp only at hlt
    have hd0 : Delta1 0 = 0 := by simp [Delta1]
    simpa [hd0] using hlt
  · push Not at hle
    have hmono := signed_Delta1_strictMonoOn 1
    have hk0_lt := kappa0_lt_three_halves_pi
    have hlt := hmono ⟨by push_cast; linarith, by push_cast; linarith⟩
      ⟨by push_cast; linarith [kappa0_gt_pi], by push_cast; linarith⟩ h1
    dsimp only at hlt
    rw [Delta1_kappa0] at hlt
    simpa using hlt

lemma isLeast_pos_root_kappa0 : IsLeast {x : ℝ | 0 < x ∧ Delta1 x = 0} kappa0 := by
  refine ⟨⟨kappa0_pos, Delta1_kappa0⟩, ?_⟩
  intro x hx
  by_contra hlt
  push Not at hlt
  exact absurd hx.2 (ne_of_gt (Delta1_pos_of_Ioo_zero_kappa0 hx.1 hlt))

lemma Delta1_neg_of_Ioo_kappa0_kappa1 {x : ℝ} (h0 : kappa0 < x) (h1 : x < kappaRoot 1) :
    Delta1 x < 0 := by
  have hpi := Real.pi_pos
  have hk0_gt := kappa0_gt_pi
  have hk0_lt := kappa0_lt_three_halves_pi
  by_cases hle : x ≤ 2 * Real.pi
  · have hmono := signed_Delta1_strictMonoOn 1
    have hlt := hmono ⟨by push_cast; linarith, by push_cast; linarith⟩
      ⟨by push_cast; linarith, by push_cast; linarith⟩ h0
    dsimp only at hlt
    rw [Delta1_kappa0] at hlt
    simpa using hlt
  · push Not at hle
    have hmono := signed_Delta1_strictMonoOn 2
    have hk1 := kappaRoot_mem_Ioo 1
    have hlt := hmono ⟨by push_cast; linarith, by push_cast at hk1 ⊢; linarith⟩
      ⟨by push_cast at hk1 ⊢; linarith, by push_cast at hk1 ⊢; linarith⟩ h1
    dsimp only at hlt
    rw [Delta1_kappaRoot 1] at hlt
    simpa using hlt

lemma Delta1_pos_of_Ioo_kappa1_kappa2 {x : ℝ} (h0 : kappaRoot 1 < x) (h1 : x < kappaRoot 2) :
    0 < Delta1 x := by
  have hpi := Real.pi_pos
  have hk1 := kappaRoot_mem_Ioo 1
  have hk2 := kappaRoot_mem_Ioo 2
  by_cases hle : x ≤ 3 * Real.pi
  · have hmono := signed_Delta1_strictMonoOn 2
    have hlt := hmono ⟨by push_cast at hk1 ⊢; linarith, by push_cast at hk1 ⊢; linarith⟩
      ⟨by push_cast at hk1 ⊢; linarith, by push_cast; linarith⟩ h0
    dsimp only at hlt
    rw [Delta1_kappaRoot 1] at hlt
    simpa using hlt
  · push Not at hle
    have hmono := signed_Delta1_strictMonoOn 3
    have hlt := hmono ⟨by push_cast; linarith, by push_cast at hk2 ⊢; linarith⟩
      ⟨by push_cast at hk2 ⊢; linarith, by push_cast at hk2 ⊢; linarith⟩ h1
    dsimp only at hlt
    rw [Delta1_kappaRoot 2] at hlt
    norm_num at hlt
    linarith

lemma auxB_eq_four_sin_half (x : ℝ) :
    2 - 2 * Real.cos x - x * Real.sin x = 4 * Real.sin (x / 2) * Delta1 (x / 2) := by
  have h1 : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul' (x / 2)
    have hsc := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    linarith
  have h2 : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    have := Real.sin_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    exact this
  unfold Delta1
  rw [h1, h2]
  ring

lemma auxB_pos_of_Ioo_zero_two_pi {x : ℝ} (h0 : 0 < x) (h1 : x < 2 * Real.pi) :
    0 < 2 - 2 * Real.cos x - x * Real.sin x := by
  rw [auxB_eq_four_sin_half]
  have hs : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hd : 0 < Delta1 (x / 2) :=
    Delta1_pos_of_Ioo_zero_kappa0 (by linarith) (lt_trans (by linarith) kappa0_gt_pi)
  positivity

lemma auxB_neg_of_Ioo_two_pi_two_kappa0 {x : ℝ} (h0 : 2 * Real.pi < x) (h1 : x < 2 * kappa0) :
    2 - 2 * Real.cos x - x * Real.sin x < 0 := by
  rw [auxB_eq_four_sin_half]
  have hpi := Real.pi_pos
  have hs : Real.sin (x / 2) < 0 := by
    have h := neg_one_pow_mul_sin_pos (k := 1) (x := x / 2) (by push_cast; linarith)
      (by push_cast; linarith [kappa0_lt_three_halves_pi])
    simpa using h
  have hd : 0 < Delta1 (x / 2) := Delta1_pos_of_Ioo_zero_kappa0 (by linarith) (by linarith)
  nlinarith

lemma pFun_pos_of_Ioo_zero_pi {h : ℝ} (h0 : 0 < h) (h1 : h < Real.pi) : 0 < pFun h := by
  unfold pFun
  have hs : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hd : 0 < Delta1 h := Delta1_pos_of_Ioo_zero_kappa0 h0 (lt_trans h1 kappa0_gt_pi)
  have heq : 1 / h - Real.cos h / Real.sin h = Delta1 h / (h * Real.sin h) := by
    unfold Delta1; field_simp [ne_of_gt h0, ne_of_gt hs]
  rw [heq]
  exact div_pos hd (mul_pos h0 hs)

lemma pFun_add_qFun_pos_of_Ioo_zero_pi {h : ℝ} (h0 : 0 < h) (h1 : h < Real.pi) :
    0 < pFun h + qFun h := by
  unfold pFun qFun
  have hs : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hc : Real.cos h < 1 := by
    have hne : Real.cos h ≠ 1 := by
      intro heq
      have hsc := Real.sin_sq_add_cos_sq h
      rw [heq] at hsc
      nlinarith
    exact lt_of_le_of_ne (Real.cos_le_one h) hne
  have heq : 1 / h - Real.cos h / Real.sin h + (1 / Real.sin h - 1 / h) =
      (1 - Real.cos h) / Real.sin h := by
    field_simp [ne_of_gt h0, ne_of_gt hs]; ring
  rw [heq]
  exact div_pos (by linarith) hs

lemma pFun_sub_qFun_pos_of_Ioo_zero_pi {h : ℝ} (h0 : 0 < h) (h1 : h < Real.pi) :
    0 < pFun h - qFun h := by
  unfold pFun qFun
  have hs : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hd : 0 < Delta1 (h / 2) :=
    Delta1_pos_of_Ioo_zero_kappa0 (by linarith) (lt_trans (by linarith) kappa0_gt_pi)
  have heq : 1 / h - Real.cos h / Real.sin h - (1 / Real.sin h - 1 / h) =
      (2 * Real.sin h - h * (1 + Real.cos h)) / (h * Real.sin h) := by
    field_simp [ne_of_gt h0, ne_of_gt hs]; ring
  rw [heq]
  apply div_pos _ (mul_pos h0 hs)
  have hnum : 2 * Real.sin h - h * (1 + Real.cos h) =
      4 * Real.cos (h / 2) * Delta1 (h / 2) := by
    have hsin : Real.sin h = 2 * Real.sin (h / 2) * Real.cos (h / 2) := by
      have := Real.sin_two_mul (h / 2)
      rw [show 2 * (h / 2) = h by ring] at this; exact this
    have hcos : 1 + Real.cos h = 2 * Real.cos (h / 2) ^ 2 := by
      have := Real.cos_two_mul (h / 2)
      rw [show 2 * (h / 2) = h by ring] at this; linarith
    unfold Delta1; rw [hsin, hcos]; ring
  rw [hnum]
  have hch : 0 < Real.cos (h / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  positivity

lemma h_mul_sin_mul_pFun {h : ℝ} (hh : h ≠ 0) (hs : Real.sin h ≠ 0) :
    h * Real.sin h * pFun h = Delta1 h := by
  unfold pFun Delta1
  field_simp [hh, hs]

lemma h_mul_sin_mul_pFun_sq_sub_qFun_sq {h : ℝ} (hh : h ≠ 0) (hs : Real.sin h ≠ 0) :
    h * Real.sin h * (pFun h ^ 2 - qFun h ^ 2) = 2 - 2 * Real.cos h - h * Real.sin h := by
  unfold pFun qFun
  have hsc := Real.sin_sq_add_cos_sq h
  field_simp [hh, hs]
  have hdiff : (Real.sin h - h * Real.cos h) ^ 2 - (h - Real.sin h) ^ 2 -
      h * Real.sin h * (2 * (1 - Real.cos h) - h * Real.sin h) =
      h ^ 2 * (Real.cos h ^ 2 + Real.sin h ^ 2 - 1) := by ring
  rw [show Real.cos h ^ 2 + Real.sin h ^ 2 - 1 = 0 by linarith, mul_zero] at hdiff
  linarith

lemma alphaStar_strictMono {n : ℕ} (hn : 1 ≤ n) : StrictMono (alphaStar n) := by
  intro i j hij
  unfold alphaStar
  have hden : 0 < kappa0 + ((n : ℝ) - 1) * Real.pi := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : 0 ≤ ((n : ℝ) - 1) * Real.pi := mul_nonneg (by linarith) Real.pi_pos.le
    linarith [kappa0_pos]
  apply div_lt_div_of_pos_right _ hden
  have hlt : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
  nlinarith [Real.pi_pos]

lemma alphaStar_last {n : ℕ} {i : Fin n} (hi : i.val + 1 = n) : alphaStar n i = 1 := by
  unfold alphaStar
  have hden : kappa0 + ((n : ℝ) - 1) * Real.pi ≠ 0 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have h2 : 0 ≤ ((n : ℝ) - 1) * Real.pi := mul_nonneg (by linarith) Real.pi_pos.le
    linarith [kappa0_pos]
  have hnum : (i.val : ℝ) = (n : ℝ) - 1 := by
    have h : (i.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hi
    linarith
  rw [hnum, div_self hden]

lemma alphaStar_pos {n : ℕ} (hn : 1 ≤ n) (i : Fin n) : 0 < alphaStar n i := by
  unfold alphaStar
  have hden : 0 < kappa0 + ((n : ℝ) - 1) * Real.pi := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : 0 ≤ ((n : ℝ) - 1) * Real.pi := mul_nonneg (by linarith) Real.pi_pos.le
    linarith [kappa0_pos]
  have hnum : 0 < kappa0 + (i.val : ℝ) * Real.pi := by
    have h2 : 0 ≤ (i.val : ℝ) * Real.pi := by positivity
    linarith [kappa0_pos]
  exact div_pos hnum hden

lemma alphaStar_le_one {n : ℕ} (hn : 1 ≤ n) (i : Fin n) : alphaStar n i ≤ 1 := by
  have hlast : alphaStar n ⟨n - 1, by omega⟩ = 1 := alphaStar_last (by simp; omega)
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt i.isLt) with heq | hlt
  · have : i = ⟨n - 1, by omega⟩ := Fin.ext heq
    rw [this, hlast]
  · exact le_of_lt (by simpa [hlast] using alphaStar_strictMono hn (show i < ⟨n - 1, by omega⟩ from hlt))

end FollowerLoadColumn
