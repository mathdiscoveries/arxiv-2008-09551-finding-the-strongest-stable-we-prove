/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FollowerLoadColumn.Defs
public import FollowerLoadColumn.Roots
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Pure-Kernel Fixed-Point Interval Arithmetic and Numerical Certifications

Implements outward-rounded `Int` fixed-point interval arithmetic at scale `S = 10^10`
with formally proved soundness for `+`, `-`, `*`, `^2`, `/`, and `sin`/`cos`
(via 8-term alternating Taylor series on `[-1, 1]` + 4 angle doublings + 2nd-order
midpoint bounds), plus adaptive 1D and 2D bisection checkers verified purely inside the
Lean kernel (`decide +kernel`).

Certifies every numerical enclosure needed for Parts 3 and 5:
- `π`, `κ₀`, `κ₁`, `κ₂`, and `3π/2 - κ₀ < 219/1000` (Part 3);
- `G'`, `G''`, `G` positivity for Step 3.3.1;
- `y*` bracket and `Φ(y*) > Φ(10.61 - κ₀)` for Step 3.3.2;
- `Δ₃` bracket `< 0`, Load `9.0` inequalities, and the 5-step monotone staircase for Step 3.3.3.
-/

namespace FollowerLoadColumn

/-! ### Fixed-point interval core (`S = 10^10`) -/

private abbrev SCALE : ℤ := 10000000000

private lemma scale_pos_int : (0 : ℤ) < SCALE := by decide
private lemma scale_pos_real : (0 : ℝ) < (SCALE : ℝ) := by norm_num

private structure Iv where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq

private def Iv.Mem (x : ℝ) (I : Iv) : Prop :=
  (I.lo : ℝ) / (SCALE : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (SCALE : ℝ)

private def fdiv (a d : ℤ) : ℤ := a / d
private def cdiv (a d : ℤ) : ℤ := -((-a) / d)

private lemma fdiv_le (a : ℤ) {d : ℤ} (hd : 0 < d) :
    (fdiv a d : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hd_r]
  have h1 : d * (a / d) + a % d = a := Int.mul_ediv_add_emod a d
  have h2 : 0 ≤ a % d := Int.emod_nonneg a (ne_of_gt hd)
  have h3 : d * (a / d) ≤ a := by omega
  have h4 : (d : ℝ) * ((a / d : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast h3
  dsimp [fdiv]; linarith

private lemma le_cdiv (a : ℤ) {d : ℤ} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (cdiv a d : ℝ) := by
  have h := fdiv_le (-a) hd
  dsimp [cdiv, fdiv] at *
  push_cast at *
  rw [neg_div] at h
  linarith

private def ivConst (c : ℤ) : Iv := ⟨c, c⟩
private def ivAdd (a b : Iv) : Iv := ⟨a.lo + b.lo, a.hi + b.hi⟩
private def ivSub (a b : Iv) : Iv := ⟨a.lo - b.hi, a.hi - b.lo⟩
private def ivNeg (a : Iv) : Iv := ⟨-a.hi, -a.lo⟩

private def ivMul (a b : Iv) : Iv :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨fdiv (min (min p1 p2) (min p3 p4)) SCALE, cdiv (max (max p1 p2) (max p3 p4)) SCALE⟩

private def ivSq (a : Iv) : Iv :=
  if 0 ≤ a.lo then ⟨fdiv (a.lo * a.lo) SCALE, cdiv (a.hi * a.hi) SCALE⟩
  else if a.hi ≤ 0 then ⟨fdiv (a.hi * a.hi) SCALE, cdiv (a.lo * a.lo) SCALE⟩
  else
    let m := max (-a.lo) a.hi
    ⟨0, cdiv (m * m) SCALE⟩

private def ivDivPos (a b : Iv) : Iv :=
  let lo := if 0 ≤ a.lo then fdiv (a.lo * SCALE) b.hi else fdiv (a.lo * SCALE) b.lo
  let hi := if 0 ≤ a.hi then cdiv (a.hi * SCALE) b.lo else cdiv (a.hi * SCALE) b.hi
  ⟨lo, hi⟩

private def ivDiv (a b : Iv) : Iv :=
  if 0 < b.lo then ivDivPos a b
  else if b.hi < 0 then ivDivPos (ivNeg a) (ivNeg b)
  else ⟨0, 0⟩

private def ivDivInt (a : Iv) (d : ℤ) : Iv :=
  ⟨fdiv a.lo d, cdiv a.hi d⟩

private def ivClampUnit (a : Iv) : Iv :=
  ⟨max (-SCALE) a.lo, min SCALE a.hi⟩

private def ivAbsMax (a : Iv) : ℤ :=
  max (max (-a.lo) a.lo) (max (-a.hi) a.hi)

private lemma ivConst_mem (c : ℤ) : Iv.Mem ((c : ℝ) / (SCALE : ℝ)) (ivConst c) :=
  ⟨le_rfl, le_rfl⟩

private lemma ivAdd_mem {x y : ℝ} {a b : Iv} (hx : Iv.Mem x a) (hy : Iv.Mem y b) :
    Iv.Mem (x + y) (ivAdd a b) := by
  constructor
  · dsimp [ivAdd]; push_cast; rw [add_div]; linarith [hx.1, hy.1]
  · dsimp [ivAdd]; push_cast; rw [add_div]; linarith [hx.2, hy.2]

private lemma ivSub_mem {x y : ℝ} {a b : Iv} (hx : Iv.Mem x a) (hy : Iv.Mem y b) :
    Iv.Mem (x - y) (ivSub a b) := by
  constructor
  · dsimp [ivSub]; push_cast; rw [sub_div]; linarith [hx.1, hy.2]
  · dsimp [ivSub]; push_cast; rw [sub_div]; linarith [hx.2, hy.1]

private lemma ivNeg_mem {x : ℝ} {a : Iv} (hx : Iv.Mem x a) :
    Iv.Mem (-x) (ivNeg a) := by
  constructor
  · dsimp [ivNeg]; push_cast; rw [neg_div]; linarith [hx.2]
  · dsimp [ivNeg]; push_cast; rw [neg_div]; linarith [hx.1]

private lemma mul_mem_corners {x y a1 a2 b1 b2 : ℝ}
    (hx1 : a1 ≤ x) (hx2 : x ≤ a2) (hy1 : b1 ≤ y) (hy2 : y ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ x * y ∧
    x * y ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  have hlin_y : ∀ u : ℝ, b1 ≤ y → y ≤ b2 → min (u * b1) (u * b2) ≤ u * y ∧ u * y ≤ max (u * b1) (u * b2) := by
    intro u h1 h2
    rcases le_total 0 u with hu | hu
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left h1 hu),
        le_trans (mul_le_mul_of_nonneg_left h2 hu) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left h2 hu),
        le_trans (mul_le_mul_of_nonpos_left h1 hu) (le_max_left _ _)⟩
  have hlin_x : ∀ v : ℝ, a1 ≤ x → x ≤ a2 → min (a1 * v) (a2 * v) ≤ x * v ∧ x * v ≤ max (a1 * v) (a2 * v) := by
    intro v h1 h2
    rcases le_total 0 v with hv | hv
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right h1 hv),
        le_trans (mul_le_mul_of_nonneg_right h2 hv) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right h2 hv),
        le_trans (mul_le_mul_of_nonpos_right h1 hv) (le_max_left _ _)⟩
  have h1 := hlin_x y hx1 hx2
  have ha1 := hlin_y a1 hy1 hy2
  have ha2 := hlin_y a2 hy1 hy2
  constructor
  · exact le_trans (min_le_min ha1.1 ha2.1) h1.1
  · exact le_trans h1.2 (max_le_max ha1.2 ha2.2)

private lemma ivMul_mem {x y : ℝ} {a b : Iv} (hx : Iv.Mem x a) (hy : Iv.Mem y b) :
    Iv.Mem (x * y) (ivMul a b) := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_real
  have hc := mul_mem_corners hx.1 hx.2 hy.1 hy.2
  constructor
  · dsimp [ivMul]
    have hfl := fdiv_le (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))) scale_pos_int
    have hdiv : ((fdiv (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))) SCALE : ℤ) : ℝ) / (SCALE : ℝ) ≤
        ((min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) :=
      div_le_div_of_nonneg_right hfl (le_of_lt hS)
    refine le_trans hdiv (le_trans ?_ hc.1)
    have hdiv_le : ∀ z w : ℤ, z ≤ w → (z : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) ≤ (w : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) :=
      fun z w hzw => div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hzw) (le_of_lt hS)) (le_of_lt hS)
    have hmul_div : ∀ u v : ℤ, ((u * v : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) = ((u : ℝ) / (SCALE : ℝ)) * ((v : ℝ) / (SCALE : ℝ)) :=
      fun u v => by push_cast; ring
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · rw [← hmul_div]; exact hdiv_le _ _ (le_trans (min_le_left _ _) (min_le_left _ _))
    · rw [← hmul_div]; exact hdiv_le _ _ (le_trans (min_le_left _ _) (min_le_right _ _))
    · rw [← hmul_div]; exact hdiv_le _ _ (le_trans (min_le_right _ _) (min_le_left _ _))
    · rw [← hmul_div]; exact hdiv_le _ _ (le_trans (min_le_right _ _) (min_le_right _ _))
  · dsimp [ivMul]
    have hcl := le_cdiv (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))) scale_pos_int
    have hdiv : ((max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) ≤
        ((cdiv (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))) SCALE : ℤ) : ℝ) / (SCALE : ℝ) :=
      div_le_div_of_nonneg_right hcl (le_of_lt hS)
    refine le_trans hc.2 (le_trans ?_ hdiv)
    have hdiv_le : ∀ z w : ℤ, z ≤ w → (z : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) ≤ (w : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) :=
      fun z w hzw => div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hzw) (le_of_lt hS)) (le_of_lt hS)
    have hmul_div : ∀ u v : ℤ, ((u * v : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) = ((u : ℝ) / (SCALE : ℝ)) * ((v : ℝ) / (SCALE : ℝ)) :=
      fun u v => by push_cast; ring
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · rw [← hmul_div]; exact hdiv_le _ _ (le_trans (le_max_left _ _) (le_max_left _ _))
    · rw [← hmul_div]; exact hdiv_le _ _ (le_trans (le_max_right _ _) (le_max_left _ _))
    · rw [← hmul_div]; exact hdiv_le _ _ (le_trans (le_max_left _ _) (le_max_right _ _))
    · rw [← hmul_div]; exact hdiv_le _ _ (le_trans (le_max_right _ _) (le_max_right _ _))

private lemma ivSq_mem {x : ℝ} {a : Iv} (hx : Iv.Mem x a) :
    Iv.Mem (x ^ 2) (ivSq a) := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_real
  dsimp [ivSq]
  split_ifs with h1 h2
  · have hlo_nn : (0 : ℝ) ≤ (a.lo : ℝ) / (SCALE : ℝ) := div_nonneg (by exact_mod_cast h1) (le_of_lt hS)
    have hx_nn : 0 ≤ x := le_trans hlo_nn hx.1
    constructor
    · have hfl := fdiv_le (a.lo * a.lo) scale_pos_int
      have hd := div_le_div_of_nonneg_right hfl (le_of_lt hS)
      have hsq : ((a.lo : ℝ) / (SCALE : ℝ)) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hlo_nn hx.1 2
      refine le_trans hd (le_trans ?_ hsq)
      push_cast; rw [div_div, sq, div_mul_div_comm]
    · have hcl := le_cdiv (a.hi * a.hi) scale_pos_int
      have hd := div_le_div_of_nonneg_right hcl (le_of_lt hS)
      have hsq : x ^ 2 ≤ ((a.hi : ℝ) / (SCALE : ℝ)) ^ 2 := pow_le_pow_left₀ hx_nn hx.2 2
      refine le_trans hsq (le_trans ?_ hd)
      push_cast; rw [div_div, sq, div_mul_div_comm]
  · have hhi_np : (a.hi : ℝ) / (SCALE : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2) (le_of_lt hS)
    have hx_np : x ≤ 0 := le_trans hx.2 hhi_np
    constructor
    · have hfl := fdiv_le (a.hi * a.hi) scale_pos_int
      have hd := div_le_div_of_nonneg_right hfl (le_of_lt hS)
      have hsq : (-(a.hi : ℝ) / (SCALE : ℝ)) ^ 2 ≤ (-x) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith [hx.2]) 2
      have hsq' : ((a.hi : ℝ) / (SCALE : ℝ)) ^ 2 ≤ x ^ 2 := by nlinarith
      refine le_trans hd (le_trans ?_ hsq')
      push_cast; rw [div_div, sq, div_mul_div_comm]
    · have hcl := le_cdiv (a.lo * a.lo) scale_pos_int
      have hd := div_le_div_of_nonneg_right hcl (le_of_lt hS)
      have hsq : (-x) ^ 2 ≤ (-(a.lo : ℝ) / (SCALE : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith [hx.1]) 2
      have hsq' : x ^ 2 ≤ ((a.lo : ℝ) / (SCALE : ℝ)) ^ 2 := by nlinarith
      refine le_trans hsq' (le_trans ?_ hd)
      push_cast; rw [div_div, sq, div_mul_div_comm]
  · constructor
    · simp only [Int.cast_zero, zero_div]; exact sq_nonneg x
    · set m : ℤ := max (-a.lo) a.hi
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) / (SCALE : ℝ) := by
        have hm0 : (0 : ℤ) ≤ m := le_trans (by omega) (le_max_right (-a.lo) a.hi)
        exact div_nonneg (by exact_mod_cast hm0) (le_of_lt hS)
      have habs : |x| ≤ (m : ℝ) / (SCALE : ℝ) := by
        rw [abs_le]
        have hml : -(m : ℝ) ≤ (a.lo : ℝ) := by
          have : -a.lo ≤ m := le_max_left (-a.lo) a.hi
          have : (-(a.lo : ℝ)) ≤ (m : ℝ) := by exact_mod_cast this
          linarith
        have hmr : (a.hi : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right (-a.lo) a.hi
        exact ⟨le_trans (by rw [← neg_div]; exact div_le_div_of_nonneg_right hml (le_of_lt hS)) hx.1,
          le_trans hx.2 (div_le_div_of_nonneg_right hmr (le_of_lt hS))⟩
      have hsq : x ^ 2 ≤ ((m : ℝ) / (SCALE : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) habs 2
      have hcl := le_cdiv (m * m) scale_pos_int
      have hd := div_le_div_of_nonneg_right hcl (le_of_lt hS)
      refine le_trans hsq (le_trans ?_ hd)
      push_cast; rw [div_div, sq, div_mul_div_comm]

private lemma ivDivPos_mem {x y : ℝ} {a b : Iv} (hx : Iv.Mem x a) (hy : Iv.Mem y b)
    (hb : 0 < b.lo) : Iv.Mem (x / y) (ivDivPos a b) := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_real
  have hblo_r : (0 : ℝ) < (b.lo : ℝ) := by exact_mod_cast hb
  have hbhi_int : 0 < b.hi := by
    have : (b.lo : ℝ) / (SCALE : ℝ) ≤ (b.hi : ℝ) / (SCALE : ℝ) := le_trans hy.1 hy.2
    have hle : (b.lo : ℝ) ≤ (b.hi : ℝ) := (div_le_div_iff_of_pos_right hS).mp this
    have hle_i : b.lo ≤ b.hi := by exact_mod_cast hle
    omega
  have hbhi_r : (0 : ℝ) < (b.hi : ℝ) := by exact_mod_cast hbhi_int
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hblo_r hS) hy.1
  constructor
  · dsimp [ivDivPos]
    split_ifs with h0
    · have halo_nn : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast h0
      have hfl := fdiv_le (a.lo * SCALE) hbhi_int
      have h1 : ((fdiv (a.lo * SCALE) b.hi : ℤ) : ℝ) / (SCALE : ℝ) ≤ (a.lo : ℝ) / (b.hi : ℝ) := by
        have := div_le_div_of_nonneg_right hfl (le_of_lt hS)
        refine le_trans this ?_
        push_cast; field_simp [ne_of_gt hS, ne_of_gt hbhi_r]; rfl
      refine le_trans h1 ?_
      rw [div_le_div_iff₀ hbhi_r hy_pos]
      have h1' : (a.lo : ℝ) ≤ x * (SCALE : ℝ) := (div_le_iff₀ hS).mp hx.1
      have h2' : y * (SCALE : ℝ) ≤ (b.hi : ℝ) := (le_div_iff₀ hS).mp hy.2
      have hx_nn : 0 ≤ x := le_trans (div_nonneg halo_nn (le_of_lt hS)) hx.1
      have hmul : (a.lo : ℝ) * (y * (SCALE : ℝ)) ≤ (x * (SCALE : ℝ)) * (b.hi : ℝ) :=
        mul_le_mul h1' h2' (mul_nonneg (le_of_lt hy_pos) (le_of_lt hS)) (mul_nonneg hx_nn (le_of_lt hS))
      nlinarith
    · have halo_np : (a.lo : ℝ) ≤ 0 := by exact_mod_cast (show a.lo ≤ 0 by omega)
      have hfl := fdiv_le (a.lo * SCALE) hb
      have h1 : ((fdiv (a.lo * SCALE) b.lo : ℤ) : ℝ) / (SCALE : ℝ) ≤ (a.lo : ℝ) / (b.lo : ℝ) := by
        have := div_le_div_of_nonneg_right hfl (le_of_lt hS)
        refine le_trans this ?_
        push_cast; field_simp [ne_of_gt hS, ne_of_gt hblo_r]; rfl
      refine le_trans h1 ?_
      rw [div_le_div_iff₀ hblo_r hy_pos]
      have h1' : (a.lo : ℝ) ≤ x * (SCALE : ℝ) := (div_le_iff₀ hS).mp hx.1
      have h2' : (b.lo : ℝ) ≤ y * (SCALE : ℝ) := (div_le_iff₀ hS).mp hy.1
      have h3 : (a.lo : ℝ) * (y * (SCALE : ℝ)) ≤ (a.lo : ℝ) * (b.lo : ℝ) :=
        mul_le_mul_of_nonpos_left h2' halo_np
      have h4 : (a.lo : ℝ) * (b.lo : ℝ) ≤ (x * (SCALE : ℝ)) * (b.lo : ℝ) :=
        mul_le_mul_of_nonneg_right h1' (le_of_lt hblo_r)
      nlinarith
  · dsimp [ivDivPos]
    split_ifs with h0
    · have hahi_nn : (0 : ℝ) ≤ (a.hi : ℝ) := by exact_mod_cast h0
      have hcl := le_cdiv (a.hi * SCALE) hb
      have h1 : (a.hi : ℝ) / (b.lo : ℝ) ≤ ((cdiv (a.hi * SCALE) b.lo : ℤ) : ℝ) / (SCALE : ℝ) := by
        have := div_le_div_of_nonneg_right hcl (le_of_lt hS)
        refine le_trans ?_ this
        push_cast; field_simp [ne_of_gt hS, ne_of_gt hblo_r]; rfl
      refine le_trans ?_ h1
      rw [div_le_div_iff₀ hy_pos hblo_r]
      have h1' : x * (SCALE : ℝ) ≤ (a.hi : ℝ) := (le_div_iff₀ hS).mp hx.2
      have h2' : (b.lo : ℝ) ≤ y * (SCALE : ℝ) := (div_le_iff₀ hS).mp hy.1
      have h3 : (x * (SCALE : ℝ)) * (b.lo : ℝ) ≤ (a.hi : ℝ) * (b.lo : ℝ) :=
        mul_le_mul_of_nonneg_right h1' (le_of_lt hblo_r)
      have h4 : (a.hi : ℝ) * (b.lo : ℝ) ≤ (a.hi : ℝ) * (y * (SCALE : ℝ)) :=
        mul_le_mul_of_nonneg_left h2' hahi_nn
      nlinarith
    · have hahi_np : (a.hi : ℝ) ≤ 0 := by exact_mod_cast (show a.hi ≤ 0 by omega)
      have hcl := le_cdiv (a.hi * SCALE) hbhi_int
      have h1 : (a.hi : ℝ) / (b.hi : ℝ) ≤ ((cdiv (a.hi * SCALE) b.hi : ℤ) : ℝ) / (SCALE : ℝ) := by
        have := div_le_div_of_nonneg_right hcl (le_of_lt hS)
        refine le_trans ?_ this
        push_cast; field_simp [ne_of_gt hS, ne_of_gt hbhi_r]; rfl
      refine le_trans ?_ h1
      rw [div_le_div_iff₀ hy_pos hbhi_r]
      have h1' : x * (SCALE : ℝ) ≤ (a.hi : ℝ) := (le_div_iff₀ hS).mp hx.2
      have h2' : y * (SCALE : ℝ) ≤ (b.hi : ℝ) := (le_div_iff₀ hS).mp hy.2
      have h3 : (x * (SCALE : ℝ)) * (b.hi : ℝ) ≤ (a.hi : ℝ) * (b.hi : ℝ) :=
        mul_le_mul_of_nonneg_right h1' (le_of_lt hbhi_r)
      have h4 : (a.hi : ℝ) * (b.hi : ℝ) ≤ (a.hi : ℝ) * (y * (SCALE : ℝ)) :=
        mul_le_mul_of_nonpos_left h2' hahi_np
      nlinarith

private lemma ivDiv_mem {x y : ℝ} {a b : Iv} (hx : Iv.Mem x a) (hy : Iv.Mem y b)
    (hb : 0 < b.lo ∨ b.hi < 0) : Iv.Mem (x / y) (ivDiv a b) := by
  dsimp [ivDiv]
  rcases hb with hpos | hneg
  · simp only [hpos, ↓reduceIte]; exact ivDivPos_mem hx hy hpos
  · have hnot : ¬(0 < b.lo) := by
      have hle : (b.lo : ℝ) ≤ (b.hi : ℝ) := (div_le_div_iff_of_pos_right scale_pos_real).mp (le_trans hy.1 hy.2)
      have hle_i : b.lo ≤ b.hi := by exact_mod_cast hle
      omega
    simp only [hnot, hneg, ↓reduceIte]
    have hdiv : x / y = (-x) / (-y) := by ring
    rw [hdiv]
    exact ivDivPos_mem (ivNeg_mem hx) (ivNeg_mem hy) (by dsimp [ivNeg]; omega)

private lemma ivDivInt_mem {x : ℝ} {a : Iv} (hx : Iv.Mem x a) {d : ℤ} (hd : 0 < d) :
    Iv.Mem (x / (d : ℝ)) (ivDivInt a d) := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_real
  have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  constructor
  · dsimp [ivDivInt]
    have hfl := fdiv_le a.lo hd
    calc ((fdiv a.lo d : ℤ) : ℝ) / (SCALE : ℝ)
        ≤ ((a.lo : ℝ) / (d : ℝ)) / (SCALE : ℝ) := div_le_div_of_nonneg_right hfl (le_of_lt hS)
      _ = ((a.lo : ℝ) / (SCALE : ℝ)) / (d : ℝ) := by ring
      _ ≤ x / (d : ℝ) := div_le_div_of_nonneg_right hx.1 (le_of_lt hd_r)
  · dsimp [ivDivInt]
    have hcl := le_cdiv a.hi hd
    calc x / (d : ℝ)
        ≤ ((a.hi : ℝ) / (SCALE : ℝ)) / (d : ℝ) := div_le_div_of_nonneg_right hx.2 (le_of_lt hd_r)
      _ = ((a.hi : ℝ) / (d : ℝ)) / (SCALE : ℝ) := by ring
      _ ≤ ((cdiv a.hi d : ℤ) : ℝ) / (SCALE : ℝ) := div_le_div_of_nonneg_right hcl (le_of_lt hS)

private lemma ivClampUnit_mem {x : ℝ} {a : Iv} (hx : Iv.Mem x a) (hunit : -1 ≤ x ∧ x ≤ 1) :
    Iv.Mem x (ivClampUnit a) := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_real
  dsimp [ivClampUnit]
  constructor
  · rw [div_le_iff₀ hS, Int.cast_max, max_le_iff]
    exact ⟨by push_cast; linarith [hunit.1], (div_le_iff₀ hS).mp hx.1⟩
  · rw [le_div_iff₀ hS, Int.cast_min, le_min_iff]
    exact ⟨by push_cast; linarith [hunit.2], (le_div_iff₀ hS).mp hx.2⟩

private lemma abs_le_ivAbsMax {x : ℝ} {a : Iv} (hx : Iv.Mem x a) :
    |x| ≤ (ivAbsMax a : ℝ) / (SCALE : ℝ) := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_pos_real
  rw [abs_le]
  have h1 : (-a.lo : ℤ) ≤ ivAbsMax a := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : a.hi ≤ ivAbsMax a := le_trans (le_max_right _ _) (le_max_right _ _)
  have h1r : -(a.lo : ℝ) ≤ (ivAbsMax a : ℝ) := by exact_mod_cast h1
  have h2r : (a.hi : ℝ) ≤ (ivAbsMax a : ℝ) := by exact_mod_cast h2
  exact ⟨le_trans (by rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hS)) hx.1,
    le_trans hx.2 (div_le_div_of_nonneg_right h2r (le_of_lt hS))⟩

/-! ### Verified alternating Taylor bounds and `sin`/`cos` interval arithmetic -/

private noncomputable def taylorCos (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℝ)

private noncomputable def taylorSin (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)

private lemma hasDerivAt_taylorSin (k : ℕ) (x : ℝ) :
    HasDerivAt (taylorSin k) (taylorCos k x) x := by
  unfold taylorSin taylorCos
  have hterm : ∀ j ∈ Finset.range k,
      HasDerivAt (fun s : ℝ => (-1 : ℝ) ^ j * s ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
        ((-1 : ℝ) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℝ)) x := by
    intro j _
    have h1 := ((hasDerivAt_pow (2 * j + 1) x).const_mul ((-1 : ℝ) ^ j)).div_const (((2 * j + 1).factorial : ℝ))
    convert h1 using 1
    rw [Nat.factorial_succ]
    have hpos : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : (((2 * j).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hpos, hfac]
  exact HasDerivAt.fun_sum hterm

private lemma hasDerivAt_taylorCos_succ (k : ℕ) (x : ℝ) :
    HasDerivAt (taylorCos (k + 1)) (-taylorSin k x) x := by
  unfold taylorCos taylorSin
  have hsplit : (fun s : ℝ => ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * s ^ (2 * j) / ((2 * j).factorial : ℝ)) =
      fun s => (1 : ℝ) + ∑ j ∈ Finset.range k, (-1 : ℝ) ^ (j + 1) * s ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ) := by
    ext s; rw [Finset.sum_range_succ']; simp [Nat.mul_add, add_comm]
  rw [hsplit]
  have hterm : ∀ j ∈ Finset.range k,
      HasDerivAt (fun s : ℝ => (-1 : ℝ) ^ (j + 1) * s ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ))
        (-((-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))) x := by
    intro j _
    have h1 := ((hasDerivAt_pow (2 * j + 2) x).const_mul ((-1 : ℝ) ^ (j + 1))).div_const (((2 * j + 2).factorial : ℝ))
    convert h1 using 1
    have hfac_eq : (((2 * j + 2).factorial : ℕ) : ℝ) =
        ((2 * j + 2 : ℕ) : ℝ) * (((2 * j + 1).factorial : ℕ) : ℝ) := by
      rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hpos : ((2 * j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : (((2 * j + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hfac_eq, pow_succ, show 2 * j + 2 - 1 = 2 * j + 1 by omega]
    field_simp [hpos, hfac]
    ring
  have hsum := (hasDerivAt_const x (1 : ℝ)).fun_add (HasDerivAt.fun_sum hterm)
  convert hsum using 1
  rw [zero_add, Finset.sum_neg_distrib]

private lemma sin_cos_taylor_alt_succ (k : ℕ) :
    ∀ x : ℝ, 0 ≤ x →
      (0 ≤ (-1 : ℝ) ^ (k + 1) * (Real.cos x - taylorCos (k + 1) x) ∧
        (-1 : ℝ) ^ (k + 1) * (Real.cos x - taylorCos (k + 1) x) ≤
          x ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)) ∧
      (0 ≤ (-1 : ℝ) ^ (k + 1) * (Real.sin x - taylorSin (k + 1) x) ∧
        (-1 : ℝ) ^ (k + 1) * (Real.sin x - taylorSin (k + 1) x) ≤
          x ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ)) := by
  have hint_step : ∀ {f g : ℝ → ℝ} {m : ℕ} {x : ℝ}, 0 ≤ x →
      f 0 = 0 → Continuous g → (∀ s, HasDerivAt f (g s) s) →
      (∀ s, 0 ≤ s → 0 ≤ g s ∧ g s ≤ s ^ m / (m.factorial : ℝ)) →
      0 ≤ f x ∧ f x ≤ x ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    intro f g m x hx hf0 hg_cont hf_deriv hg_bd
    have hftc : ∫ s in (0 : ℝ)..x, g s = f x := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf_deriv s) (hg_cont.intervalIntegrable 0 x)
      linarith
    have hftc_rhs : ∫ s in (0 : ℝ)..x, s ^ m / (m.factorial : ℝ) = x ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      have hderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ => u ^ (m + 1) / ((m + 1).factorial : ℝ))
          (s ^ m / (m.factorial : ℝ)) s := fun s => by
        have h1 := (hasDerivAt_pow (m + 1) s).div_const (((m + 1).factorial : ℝ))
        convert h1 using 1
        rw [Nat.factorial_succ]
        have hp : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hf : ((m.factorial : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hp, hf]
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
        (((continuous_pow m).div_const _).intervalIntegrable 0 x)
      rw [zero_pow (Nat.succ_ne_zero m), zero_div, sub_zero] at h
      exact h
    constructor
    · rw [← hftc]
      exact intervalIntegral.integral_nonneg hx (fun s hs => (hg_bd s hs.1).1)
    · rw [← hftc, ← hftc_rhs]
      exact intervalIntegral.integral_mono_on hx (hg_cont.intervalIntegrable 0 x)
        (((continuous_pow m).div_const _).intervalIntegrable 0 x)
        (fun s hs => (hg_bd s hs.1).2)
  induction k with
  | zero =>
    intro x hx
    have hcos_bd : ∀ t : ℝ, 0 ≤ t → 0 ≤ 1 - Real.cos t ∧ 1 - Real.cos t ≤ t ^ 2 / 2 := by
      intro t ht
      have h1 : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
      have h2 : 1 - Real.cos t ≤ t ^ 2 / 2 := by
        have hs : ∀ s : ℝ, 0 ≤ s → 0 ≤ s - Real.sin s := by
          intro s hs0
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => u - Real.sin u)
            (fun u _ => (hasDerivAt_id u).fun_sub (Real.hasDerivAt_sin u))
            ((continuous_const.sub Real.continuous_cos).intervalIntegrable 0 s)
          have hnn := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hs0
            (fun u _ => show 0 ≤ 1 - Real.cos u by linarith [Real.cos_le_one u])
          simp only [Real.sin_zero, sub_zero] at hftc; linarith
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u => u ^ 2 / 2 - (1 - Real.cos u))
          (fun u _ => by
            have hd := ((hasDerivAt_pow 2 u).div_const 2).fun_sub ((hasDerivAt_const u (1 : ℝ)).fun_sub (Real.hasDerivAt_cos u))
            convert hd using 1; norm_num)
          ((continuous_id.sub Real.continuous_sin).intervalIntegrable 0 t)
        have hnn := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) ht (fun s hsm => hs s hsm.1)
        simp only [zero_pow two_ne_zero, zero_div, Real.cos_zero, sub_self, sub_zero] at hftc
        have hftc' : ∫ y in (0 : ℝ)..t, (y - Real.sin y) = t ^ 2 / 2 - (1 - Real.cos t) := hftc
        linarith
      exact ⟨h1, h2⟩
    have hc_step : ∀ t : ℝ, 0 ≤ t →
        0 ≤ (-1 : ℝ) ^ 1 * (Real.cos t - taylorCos 1 t) ∧
        (-1 : ℝ) ^ 1 * (Real.cos t - taylorCos 1 t) ≤ t ^ 2 / ((2 : ℕ).factorial : ℝ) := by
      intro t ht
      have htc : taylorCos 1 t = 1 := by simp [taylorCos]
      rw [htc]
      simpa [Nat.factorial] using hcos_bd t ht
    have hs_step : 0 ≤ (-1 : ℝ) ^ 1 * (Real.sin x - taylorSin 1 x) ∧
        (-1 : ℝ) ^ 1 * (Real.sin x - taylorSin 1 x) ≤ x ^ 3 / ((3 : ℕ).factorial : ℝ) := by
      have hts : taylorSin 1 x = x := by simp [taylorSin]
      refine hint_step (f := fun t => (-1 : ℝ) ^ 1 * (Real.sin t - taylorSin 1 t))
        (g := fun t => (-1 : ℝ) ^ 1 * (Real.cos t - taylorCos 1 t)) (m := 2) hx
        (by simp [taylorSin])
        (continuous_const.mul (Real.continuous_cos.sub
          (continuous_finsetSum _ fun j _ => (continuous_const.mul (continuous_pow _)).div_const _)))
        (fun s => ((Real.hasDerivAt_sin s).fun_sub (hasDerivAt_taylorSin 1 s)).const_mul ((-1 : ℝ) ^ 1))
        hc_step
    exact ⟨hc_step x hx, hs_step⟩
  | succ k ih =>
    have hc_next : ∀ t : ℝ, 0 ≤ t →
        0 ≤ (-1 : ℝ) ^ (k + 2) * (Real.cos t - taylorCos (k + 2) t) ∧
        (-1 : ℝ) ^ (k + 2) * (Real.cos t - taylorCos (k + 2) t) ≤
          t ^ (2 * (k + 2)) / ((2 * (k + 2)).factorial : ℝ) := by
      intro t ht
      refine hint_step (f := fun u => (-1 : ℝ) ^ (k + 2) * (Real.cos u - taylorCos (k + 2) u))
        (g := fun u => (-1 : ℝ) ^ (k + 1) * (Real.sin u - taylorSin (k + 1) u))
        (m := 2 * (k + 1) + 1) ht ?_ ?_ ?_ (fun s hs => (ih s hs).2)
      · have h0 : taylorCos (k + 2) 0 = 1 := by
          unfold taylorCos
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j _ hj; rw [zero_pow (by omega)]; simp
          · intro hm; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hm
        rw [Real.cos_zero, h0, sub_self, mul_zero]
      · exact continuous_const.mul (Real.continuous_sin.sub
          (continuous_finsetSum _ fun j _ => (continuous_const.mul (continuous_pow _)).div_const _))
      · intro s
        have hd := ((Real.hasDerivAt_cos s).fun_sub (hasDerivAt_taylorCos_succ (k + 1) s)).const_mul ((-1 : ℝ) ^ (k + 2))
        convert hd using 1
        rw [pow_succ]; ring
    intro x hx
    have hs_next : 0 ≤ (-1 : ℝ) ^ (k + 2) * (Real.sin x - taylorSin (k + 2) x) ∧
        (-1 : ℝ) ^ (k + 2) * (Real.sin x - taylorSin (k + 2) x) ≤
          x ^ (2 * (k + 2) + 1) / ((2 * (k + 2) + 1).factorial : ℝ) := by
      refine hint_step (f := fun u => (-1 : ℝ) ^ (k + 2) * (Real.sin u - taylorSin (k + 2) u))
        (g := fun u => (-1 : ℝ) ^ (k + 2) * (Real.cos u - taylorCos (k + 2) u))
        (m := 2 * (k + 2)) hx ?_ ?_ ?_ hc_next
      · have h0 : taylorSin (k + 2) 0 = 0 := by
          unfold taylorSin
          refine Finset.sum_eq_zero fun j _ => by rw [zero_pow (Nat.succ_ne_zero _)]; simp
        rw [Real.sin_zero, h0, sub_self, mul_zero]
      · exact continuous_const.mul (Real.continuous_cos.sub
          (continuous_finsetSum _ fun j _ => (continuous_const.mul (continuous_pow _)).div_const _))
      · intro s
        exact ((Real.hasDerivAt_sin s).fun_sub (hasDerivAt_taylorSin (k + 2) s)).const_mul ((-1 : ℝ) ^ (k + 2))
    exact ⟨hc_next x hx, hs_next⟩

private lemma sin_cos_taylor8_bound {u : ℝ} (hu : |u| ≤ 1) :
    |Real.cos u - taylorCos 8 u| ≤ 1 / (SCALE : ℝ) ∧
    |Real.sin u - taylorSin 8 u| ≤ 1 / (SCALE : ℝ) := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |Real.cos x - taylorCos 8 x| ≤ 1 / (SCALE : ℝ) ∧
      |Real.sin x - taylorSin 8 x| ≤ 1 / (SCALE : ℝ) := by
    intro x hx0 hx1
    obtain ⟨⟨hc1, hc2⟩, ⟨hs1, hs2⟩⟩ := sin_cos_taylor_alt_succ 7 x hx0
    have hpow8 : (-1 : ℝ) ^ (7 + 1) = 1 := by norm_num
    rw [hpow8, one_mul] at hc1 hc2 hs1 hs2
    have h16 : x ^ 16 / ((16 : ℕ).factorial : ℝ) ≤ 1 / (SCALE : ℝ) := by
      have hx16 : x ^ 16 ≤ 1 := pow_le_one₀ hx0 hx1
      have hfac : (SCALE : ℝ) ≤ ((16 : ℕ).factorial : ℝ) := by norm_num [Nat.factorial]
      calc x ^ 16 / ((16 : ℕ).factorial : ℝ)
          ≤ 1 / ((16 : ℕ).factorial : ℝ) := div_le_div_of_nonneg_right hx16 (by positivity)
        _ ≤ 1 / (SCALE : ℝ) := one_div_le_one_div_of_le scale_pos_real hfac
    have h17 : x ^ 17 / ((17 : ℕ).factorial : ℝ) ≤ 1 / (SCALE : ℝ) := by
      have hx17 : x ^ 17 ≤ 1 := pow_le_one₀ hx0 hx1
      have hfac : (SCALE : ℝ) ≤ ((17 : ℕ).factorial : ℝ) := by norm_num [Nat.factorial]
      calc x ^ 17 / ((17 : ℕ).factorial : ℝ)
          ≤ 1 / ((17 : ℕ).factorial : ℝ) := div_le_div_of_nonneg_right hx17 (by positivity)
        _ ≤ 1 / (SCALE : ℝ) := one_div_le_one_div_of_le scale_pos_real hfac
    exact ⟨by rw [abs_of_nonneg hc1]; exact le_trans hc2 h16,
      by rw [abs_of_nonneg hs1]; exact le_trans hs2 h17⟩
  rcases le_total 0 u with hu0 | hu0
  · exact hnonneg u hu0 (by rwa [abs_of_nonneg hu0] at hu)
  · obtain ⟨hc, hs⟩ := hnonneg (-u) (by linarith) (by rwa [abs_of_nonpos hu0] at hu)
    have htc_neg : taylorCos 8 (-u) = taylorCos 8 u := by
      unfold taylorCos; refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_mul, neg_sq, ← pow_mul]
    have hts_neg : taylorSin 8 (-u) = -taylorSin 8 u := by
      unfold taylorSin; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
    rw [Real.cos_neg, htc_neg] at hc
    rw [Real.sin_neg, hts_neg, show -Real.sin u - -taylorSin 8 u = -(Real.sin u - taylorSin 8 u) by ring, abs_neg] at hs
    exact ⟨hc, hs⟩

/-- 8-term fixed-point interval evaluator for `(sin (v/S), cos (v/S))` on `|v| ≤ S`. -/
private def ivSinCosSmall (v : ℤ) : Iv × Iv :=
  let p1 := ivConst v
  let p2 := ivMul p1 p1
  let p3 := ivMul p2 p1
  let p4 := ivMul p2 p2
  let p5 := ivMul p4 p1
  let p6 := ivMul p4 p2
  let p7 := ivMul p6 p1
  let p8 := ivMul p4 p4
  let p9 := ivMul p8 p1
  let p10 := ivMul p8 p2
  let p11 := ivMul p10 p1
  let p12 := ivMul p8 p4
  let p13 := ivMul p12 p1
  let p14 := ivMul p12 p2
  let p15 := ivMul p14 p1
  let c0 := ivConst SCALE
  let c1 := ivSub c0 (ivDivInt p2 2)
  let c2 := ivAdd c1 (ivDivInt p4 24)
  let c3 := ivSub c2 (ivDivInt p6 720)
  let c4 := ivAdd c3 (ivDivInt p8 40320)
  let c5 := ivSub c4 (ivDivInt p10 3628800)
  let c6 := ivAdd c5 (ivDivInt p12 479001600)
  let c7 := ivSub c6 (ivDivInt p14 87178291200)
  let c := ivClampUnit ⟨c7.lo - 1, c7.hi + 1⟩
  let s1 := ivSub p1 (ivDivInt p3 6)
  let s2 := ivAdd s1 (ivDivInt p5 120)
  let s3 := ivSub s2 (ivDivInt p7 5040)
  let s4 := ivAdd s3 (ivDivInt p9 362880)
  let s5 := ivSub s4 (ivDivInt p11 39916800)
  let s6 := ivAdd s5 (ivDivInt p13 6227020800)
  let s7 := ivSub s6 (ivDivInt p15 1307674368000)
  let s := ivClampUnit ⟨s7.lo - 1, s7.hi + 1⟩
  (s, c)

private lemma ivSinCosSmall_mem {v : ℤ} (hv : -SCALE ≤ v ∧ v ≤ SCALE) :
    Iv.Mem (Real.sin ((v : ℝ) / (SCALE : ℝ))) (ivSinCosSmall v).1 ∧
    Iv.Mem (Real.cos ((v : ℝ) / (SCALE : ℝ))) (ivSinCosSmall v).2 := by
  set u : ℝ := (v : ℝ) / (SCALE : ℝ)
  have hu : |u| ≤ 1 := by
    rw [abs_le]
    have h1 : (-(SCALE : ℝ)) ≤ (v : ℝ) := by exact_mod_cast hv.1
    have h2 : (v : ℝ) ≤ (SCALE : ℝ) := by exact_mod_cast hv.2
    exact ⟨by dsimp [u]; rw [le_div_iff₀ scale_pos_real]; linarith,
      by dsimp [u]; rw [div_le_iff₀ scale_pos_real]; linarith⟩
  let p1 := ivConst v
  let p2 := ivMul p1 p1
  let p3 := ivMul p2 p1
  let p4 := ivMul p2 p2
  let p5 := ivMul p4 p1
  let p6 := ivMul p4 p2
  let p7 := ivMul p6 p1
  let p8 := ivMul p4 p4
  let p9 := ivMul p8 p1
  let p10 := ivMul p8 p2
  let p11 := ivMul p10 p1
  let p12 := ivMul p8 p4
  let p13 := ivMul p12 p1
  let p14 := ivMul p12 p2
  let p15 := ivMul p14 p1
  have h1 : Iv.Mem u p1 := ivConst_mem v
  have h2 : Iv.Mem (u ^ 2) p2 := by rw [sq]; exact ivMul_mem h1 h1
  have h3 : Iv.Mem (u ^ 3) p3 := by rw [show u ^ 3 = u ^ 2 * u by ring]; exact ivMul_mem h2 h1
  have h4 : Iv.Mem (u ^ 4) p4 := by rw [show u ^ 4 = u ^ 2 * u ^ 2 by ring]; exact ivMul_mem h2 h2
  have h5 : Iv.Mem (u ^ 5) p5 := by rw [show u ^ 5 = u ^ 4 * u by ring]; exact ivMul_mem h4 h1
  have h6 : Iv.Mem (u ^ 6) p6 := by rw [show u ^ 6 = u ^ 4 * u ^ 2 by ring]; exact ivMul_mem h4 h2
  have h7 : Iv.Mem (u ^ 7) p7 := by rw [show u ^ 7 = u ^ 6 * u by ring]; exact ivMul_mem h6 h1
  have h8 : Iv.Mem (u ^ 8) p8 := by rw [show u ^ 8 = u ^ 4 * u ^ 4 by ring]; exact ivMul_mem h4 h4
  have h9 : Iv.Mem (u ^ 9) p9 := by rw [show u ^ 9 = u ^ 8 * u by ring]; exact ivMul_mem h8 h1
  have h10 : Iv.Mem (u ^ 10) p10 := by rw [show u ^ 10 = u ^ 8 * u ^ 2 by ring]; exact ivMul_mem h8 h2
  have h11 : Iv.Mem (u ^ 11) p11 := by rw [show u ^ 11 = u ^ 10 * u by ring]; exact ivMul_mem h10 h1
  have h12 : Iv.Mem (u ^ 12) p12 := by rw [show u ^ 12 = u ^ 8 * u ^ 4 by ring]; exact ivMul_mem h8 h4
  have h13 : Iv.Mem (u ^ 13) p13 := by rw [show u ^ 13 = u ^ 12 * u by ring]; exact ivMul_mem h12 h1
  have h14 : Iv.Mem (u ^ 14) p14 := by rw [show u ^ 14 = u ^ 12 * u ^ 2 by ring]; exact ivMul_mem h12 h2
  have h15 : Iv.Mem (u ^ 15) p15 := by rw [show u ^ 15 = u ^ 14 * u by ring]; exact ivMul_mem h14 h1
  have htc_eq : taylorCos 8 u =
      1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 -
        u ^ 10 / 3628800 + u ^ 12 / 479001600 - u ^ 14 / 87178291200 := by
    simp only [taylorCos, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]; ring
  have hts_eq : taylorSin 8 u =
      u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 -
        u ^ 11 / 39916800 + u ^ 13 / 6227020800 - u ^ 15 / 1307674368000 := by
    simp only [taylorSin, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]; ring
  have h0 : Iv.Mem (1 : ℝ) (ivConst SCALE) := by
    have := ivConst_mem SCALE; rwa [div_self (ne_of_gt scale_pos_real)] at this
  let c7 := ivSub (ivAdd (ivSub (ivAdd (ivSub (ivAdd (ivSub (ivConst SCALE) (ivDivInt p2 2))
    (ivDivInt p4 24)) (ivDivInt p6 720)) (ivDivInt p8 40320)) (ivDivInt p10 3628800))
    (ivDivInt p12 479001600)) (ivDivInt p14 87178291200)
  let s7 := ivSub (ivAdd (ivSub (ivAdd (ivSub (ivAdd (ivSub p1 (ivDivInt p3 6))
    (ivDivInt p5 120)) (ivDivInt p7 5040)) (ivDivInt p9 362880)) (ivDivInt p11 39916800))
    (ivDivInt p13 6227020800)) (ivDivInt p15 1307674368000)
  have htc_mem : Iv.Mem (taylorCos 8 u) c7 := by
    rw [htc_eq]
    exact ivSub_mem (ivAdd_mem (ivSub_mem (ivAdd_mem (ivSub_mem (ivAdd_mem (ivSub_mem h0
      (ivDivInt_mem h2 (by decide))) (ivDivInt_mem h4 (by decide))) (ivDivInt_mem h6 (by decide)))
      (ivDivInt_mem h8 (by decide))) (ivDivInt_mem h10 (by decide))) (ivDivInt_mem h12 (by decide)))
      (ivDivInt_mem h14 (by decide))
  have hts_mem : Iv.Mem (taylorSin 8 u) s7 := by
    rw [hts_eq]
    exact ivSub_mem (ivAdd_mem (ivSub_mem (ivAdd_mem (ivSub_mem (ivAdd_mem (ivSub_mem h1
      (ivDivInt_mem h3 (by decide))) (ivDivInt_mem h5 (by decide))) (ivDivInt_mem h7 (by decide)))
      (ivDivInt_mem h9 (by decide))) (ivDivInt_mem h11 (by decide))) (ivDivInt_mem h13 (by decide)))
      (ivDivInt_mem h15 (by decide))
  obtain ⟨hbc, hbs⟩ := sin_cos_taylor8_bound hu
  have hbc' := abs_le.mp hbc
  have hbs' := abs_le.mp hbs
  unfold ivSinCosSmall; dsimp only
  constructor
  · apply ivClampUnit_mem _ ⟨Real.neg_one_le_sin u, Real.sin_le_one u⟩
    exact ⟨by push_cast; rw [sub_div]; linarith [hts_mem.1, hbs'.1],
      by push_cast; rw [add_div]; linarith [hts_mem.2, hbs'.2]⟩
  · apply ivClampUnit_mem _ ⟨Real.neg_one_le_cos u, Real.cos_le_one u⟩
    exact ⟨by push_cast; rw [sub_div]; linarith [htc_mem.1, hbc'.1],
      by push_cast; rw [add_div]; linarith [htc_mem.2, hbc'.2]⟩

private def ivDouble (sc : Iv × Iv) : Iv × Iv :=
  let two := ivConst (2 * SCALE)
  let one := ivConst SCALE
  let s2 := ivClampUnit (ivMul two (ivMul sc.1 sc.2))
  let c2 := ivClampUnit (ivSub (ivMul two (ivSq sc.2)) one)
  (s2, c2)

private lemma ivDouble_mem {θ : ℝ} {sc : Iv × Iv}
    (hs : Iv.Mem (Real.sin θ) sc.1) (hc : Iv.Mem (Real.cos θ) sc.2) :
    Iv.Mem (Real.sin (2 * θ)) (ivDouble sc).1 ∧
    Iv.Mem (Real.cos (2 * θ)) (ivDouble sc).2 := by
  have htwo : Iv.Mem (2 : ℝ) (ivConst (2 * SCALE)) := by
    have := ivConst_mem (2 * SCALE); norm_num at this ⊢; exact this
  have hone : Iv.Mem (1 : ℝ) (ivConst SCALE) := by
    have := ivConst_mem SCALE; rwa [div_self (ne_of_gt scale_pos_real)] at this
  dsimp [ivDouble]
  constructor
  · rw [Real.sin_two_mul, mul_assoc]
    exact ivClampUnit_mem (ivMul_mem htwo (ivMul_mem hs hc))
      ⟨by rw [← mul_assoc, ← Real.sin_two_mul]; exact Real.neg_one_le_sin _,
       by rw [← mul_assoc, ← Real.sin_two_mul]; exact Real.sin_le_one _⟩
  · rw [Real.cos_two_mul]
    exact ivClampUnit_mem (ivSub_mem (ivMul_mem htwo (ivSq_mem hc)) hone)
      ⟨by rw [← Real.cos_two_mul]; exact Real.neg_one_le_cos _,
       by rw [← Real.cos_two_mul]; exact Real.cos_le_one _⟩

private def ivSinCosPt (m : ℤ) : Iv × Iv :=
  let v0 := m / 16
  let (s0, c0) := ivSinCosSmall v0
  let sc0 := (ivClampUnit ⟨s0.lo - 1, s0.hi + 1⟩, ivClampUnit ⟨c0.lo - 1, c0.hi + 1⟩)
  ivDouble (ivDouble (ivDouble (ivDouble sc0)))

private lemma abs_sin_sub_sin_le_local (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := x) (f := Real.sin)
    (fun s _ => Real.hasDerivAt_sin s) (Real.continuous_cos.intervalIntegrable y x)
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (f := Real.cos)
    (C := 1) (fun s _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one s)
  rw [hftc, Real.norm_eq_abs, one_mul] at hbd
  exact hbd

private lemma abs_cos_sub_cos_le_local (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := x) (f := Real.cos)
    (fun s _ => Real.hasDerivAt_cos s) (Real.continuous_sin.neg.intervalIntegrable y x)
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x)
    (f := fun s => -Real.sin s) (C := 1) (fun s _ => by rw [Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one s)
  rw [hftc, Real.norm_eq_abs, one_mul] at hbd
  exact hbd

private lemma ivSinCosPt_mem {m : ℤ} (hm : -16 * SCALE ≤ m ∧ m ≤ 16 * SCALE) :
    Iv.Mem (Real.sin ((m : ℝ) / (SCALE : ℝ))) (ivSinCosPt m).1 ∧
    Iv.Mem (Real.cos ((m : ℝ) / (SCALE : ℝ))) (ivSinCosPt m).2 := by
  set v0 : ℤ := m / 16
  have hv0 : -SCALE ≤ v0 ∧ v0 ≤ SCALE := by
    dsimp [v0]; constructor <;> omega
  obtain ⟨hs0, hc0⟩ := ivSinCosSmall_mem hv0
  set θ0 : ℝ := ((m : ℝ) / (SCALE : ℝ)) / 16
  have hdiff : |θ0 - (v0 : ℝ) / (SCALE : ℝ)| ≤ 1 / (SCALE : ℝ) := by
    have hrem : 0 ≤ m % 16 ∧ m % 16 < 16 := ⟨Int.emod_nonneg m (by decide), Int.emod_lt_of_pos m (by decide)⟩
    have hdiv : 16 * v0 + m % 16 = m := Int.mul_ediv_add_emod m 16
    have hdiv_r : 16 * (v0 : ℝ) + ((m % 16 : ℤ) : ℝ) = (m : ℝ) := by exact_mod_cast hdiv
    have hsub : θ0 - (v0 : ℝ) / (SCALE : ℝ) = ((m % 16 : ℤ) : ℝ) / (16 * (SCALE : ℝ)) := by
      dsimp [θ0]; rw [← hdiv_r]; field_simp [ne_of_gt scale_pos_real]; ring
    rw [hsub, abs_of_nonneg (div_nonneg (by exact_mod_cast hrem.1) (by positivity))]
    have hlt : ((m % 16 : ℤ) : ℝ) ≤ 16 := by exact_mod_cast le_of_lt hrem.2
    calc ((m % 16 : ℤ) : ℝ) / (16 * (SCALE : ℝ))
        ≤ 16 / (16 * (SCALE : ℝ)) := div_le_div_of_nonneg_right hlt (by positivity)
      _ = 1 / (SCALE : ℝ) := by field_simp [ne_of_gt scale_pos_real]
  have hs_lip : |Real.sin θ0 - Real.sin ((v0 : ℝ) / (SCALE : ℝ))| ≤ 1 / (SCALE : ℝ) :=
    le_trans (abs_sin_sub_sin_le_local _ _) hdiff
  have hc_lip : |Real.cos θ0 - Real.cos ((v0 : ℝ) / (SCALE : ℝ))| ≤ 1 / (SCALE : ℝ) :=
    le_trans (abs_cos_sub_cos_le_local _ _) hdiff
  let sc0 : Iv × Iv := (ivClampUnit ⟨(ivSinCosSmall v0).1.lo - 1, (ivSinCosSmall v0).1.hi + 1⟩,
    ivClampUnit ⟨(ivSinCosSmall v0).2.lo - 1, (ivSinCosSmall v0).2.hi + 1⟩)
  have hs_sc0 : Iv.Mem (Real.sin θ0) sc0.1 := by
    apply ivClampUnit_mem _ ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    have hb := abs_le.mp hs_lip
    exact ⟨by push_cast; rw [sub_div]; linarith [hs0.1, hb.1],
      by push_cast; rw [add_div]; linarith [hs0.2, hb.2]⟩
  have hc_sc0 : Iv.Mem (Real.cos θ0) sc0.2 := by
    apply ivClampUnit_mem _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have hb := abs_le.mp hc_lip
    exact ⟨by push_cast; rw [sub_div]; linarith [hc0.1, hb.1],
      by push_cast; rw [add_div]; linarith [hc0.2, hb.2]⟩
  obtain ⟨hs1, hc1⟩ := ivDouble_mem hs_sc0 hc_sc0
  obtain ⟨hs2, hc2⟩ := ivDouble_mem hs1 hc1
  obtain ⟨hs3, hc3⟩ := ivDouble_mem hs2 hc2
  obtain ⟨hs4, hc4⟩ := ivDouble_mem hs3 hc3
  have h16 : 2 * (2 * (2 * (2 * θ0))) = (m : ℝ) / (SCALE : ℝ) := by dsimp [θ0]; ring
  rw [h16] at hs4 hc4
  unfold ivSinCosPt; dsimp only
  exact ⟨hs4, hc4⟩

private def ivSinCos (a : Iv) : Iv × Iv :=
  let m := (a.lo + a.hi) / 2
  let r := max (m - a.lo) (a.hi - m)
  let (sm, cm) := ivSinCosPt m
  if r = 0 then (sm, cm)
  else
    let r2_half := cdiv (r * r) (2 * SCALE)
    let err_s := cdiv (ivAbsMax cm * r) SCALE + r2_half
    let err_c := cdiv (ivAbsMax sm * r) SCALE + r2_half
    (ivClampUnit ⟨sm.lo - err_s, sm.hi + err_s⟩, ivClampUnit ⟨cm.lo - err_c, cm.hi + err_c⟩)

private lemma sin_cos_second_order (m u : ℝ) :
    |Real.sin (m + u) - Real.sin m| ≤ |Real.cos m| * |u| + u ^ 2 / 2 ∧
    |Real.cos (m + u) - Real.cos m| ≤ |Real.sin m| * |u| + u ^ 2 / 2 := by
  have hcos_u : |Real.cos u - 1| ≤ u ^ 2 / 2 := by
    have hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ 1 - Real.cos t ∧ 1 - Real.cos t ≤ t ^ 2 / 2 := by
      intro t ht
      obtain ⟨⟨h1, h2⟩, _⟩ := sin_cos_taylor_alt_succ 0 t ht
      have htc : taylorCos 1 t = 1 := by simp [taylorCos]
      rw [htc] at h1 h2
      simpa [Nat.factorial] using And.intro h1 h2
    rcases le_total 0 u with hu | hu
    · obtain ⟨h1, h2⟩ := hnonneg u hu
      rw [show Real.cos u - 1 = -(1 - Real.cos u) by ring, abs_neg, abs_of_nonneg h1]; exact h2
    · obtain ⟨h1, h2⟩ := hnonneg (-u) (by linarith)
      rw [Real.cos_neg] at h1 h2
      rw [neg_sq] at h2
      rw [show Real.cos u - 1 = -(1 - Real.cos u) by ring, abs_neg, abs_of_nonneg h1]; exact h2
  have hsin_u : |Real.sin u| ≤ |u| := by
    simpa [Real.sin_zero] using abs_sin_sub_sin_le_local u 0
  constructor
  · have hid : Real.sin (m + u) - Real.sin m = Real.sin m * (Real.cos u - 1) + Real.cos m * Real.sin u := by
      rw [Real.sin_add]; ring
    rw [hid]
    calc |Real.sin m * (Real.cos u - 1) + Real.cos m * Real.sin u|
        ≤ |Real.sin m * (Real.cos u - 1)| + |Real.cos m * Real.sin u| := abs_add_le _ _
      _ = |Real.sin m| * |Real.cos u - 1| + |Real.cos m| * |Real.sin u| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * (u ^ 2 / 2) + |Real.cos m| * |u| := by
          gcongr
          exact Real.abs_sin_le_one m
      _ = |Real.cos m| * |u| + u ^ 2 / 2 := by ring
  · have hid : Real.cos (m + u) - Real.cos m = Real.cos m * (Real.cos u - 1) - Real.sin m * Real.sin u := by
      rw [Real.cos_add]; ring
    rw [hid]
    calc |Real.cos m * (Real.cos u - 1) - Real.sin m * Real.sin u|
        ≤ |Real.cos m * (Real.cos u - 1)| + |Real.sin m * Real.sin u| := abs_sub _ _
      _ = |Real.cos m| * |Real.cos u - 1| + |Real.sin m| * |Real.sin u| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * (u ^ 2 / 2) + |Real.sin m| * |u| := by
          gcongr
          exact Real.abs_cos_le_one m
      _ = |Real.sin m| * |u| + u ^ 2 / 2 := by ring

private lemma ivSinCos_mem {x : ℝ} {a : Iv} (hx : Iv.Mem x a)
    (hbd : -16 * SCALE ≤ (a.lo + a.hi) / 2 ∧ (a.lo + a.hi) / 2 ≤ 16 * SCALE) :
    Iv.Mem (Real.sin x) (ivSinCos a).1 ∧ Iv.Mem (Real.cos x) (ivSinCos a).2 := by
  set m : ℤ := (a.lo + a.hi) / 2
  set r : ℤ := max (m - a.lo) (a.hi - m)
  obtain ⟨hsm, hcm⟩ := ivSinCosPt_mem hbd
  set mr : ℝ := (m : ℝ) / (SCALE : ℝ)
  set rr : ℝ := (r : ℝ) / (SCALE : ℝ)
  have hu_le : |x - mr| ≤ rr := by
    rw [abs_le]
    have h1 : m - a.lo ≤ r := le_max_left _ _
    have h2 : a.hi - m ≤ r := le_max_right _ _
    have h1r : (m : ℝ) - (a.lo : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
    have h2r : (a.hi : ℝ) - (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast h2
    have hS := scale_pos_real
    constructor
    · have : (m : ℝ) / (SCALE : ℝ) - (r : ℝ) / (SCALE : ℝ) ≤ (a.lo : ℝ) / (SCALE : ℝ) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hS)
      dsimp [mr, rr]; linarith [hx.1]
    · have : (a.hi : ℝ) / (SCALE : ℝ) ≤ (m : ℝ) / (SCALE : ℝ) + (r : ℝ) / (SCALE : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hS)
      dsimp [mr, rr]; linarith [hx.2]
  dsimp [ivSinCos]
  split_ifs with hr0
  · have hrr0 : rr = 0 := by dsimp [rr, r]; rw [hr0]; simp
    have hxeq : x = mr := by
      have : |x - mr| ≤ 0 := by rwa [hrr0] at hu_le
      have := abs_nonpos_iff.mp this
      linarith
    rw [hxeq]; exact ⟨hsm, hcm⟩
  · have hx_split : x = mr + (x - mr) := by ring
    obtain ⟨hso_s, hso_c⟩ := sin_cos_second_order mr (x - mr)
    rw [← hx_split] at hso_s hso_c
    have hS := scale_pos_real
    have hrr_nn : 0 ≤ rr := le_trans (abs_nonneg _) hu_le
    have hr2_le : (x - mr) ^ 2 / 2 ≤ ((cdiv (r * r) (2 * SCALE) : ℤ) : ℝ) / (SCALE : ℝ) := by
      have h1 : (x - mr) ^ 2 ≤ rr ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_le 2
      have hcl := le_cdiv (r * r) (show (0 : ℤ) < 2 * SCALE by decide)
      calc (x - mr) ^ 2 / 2 ≤ rr ^ 2 / 2 := div_le_div_of_nonneg_right h1 zero_le_two
        _ = ((r * r : ℤ) : ℝ) / ((2 * SCALE : ℤ) : ℝ) / (SCALE : ℝ) := by
            dsimp [rr]; push_cast; ring
        _ ≤ ((cdiv (r * r) (2 * SCALE) : ℤ) : ℝ) / (SCALE : ℝ) :=
            div_le_div_of_nonneg_right hcl (le_of_lt hS)
    have hcm_le : |Real.cos mr| * |x - mr| ≤ ((cdiv (ivAbsMax (ivSinCosPt m).2 * r) SCALE : ℤ) : ℝ) / (SCALE : ℝ) := by
      have h1 := abs_le_ivAbsMax hcm
      have hcl := le_cdiv (ivAbsMax (ivSinCosPt m).2 * r) scale_pos_int
      calc |Real.cos mr| * |x - mr|
          ≤ ((ivAbsMax (ivSinCosPt m).2 : ℝ) / (SCALE : ℝ)) * rr :=
            mul_le_mul h1 hu_le (abs_nonneg _) (le_trans (abs_nonneg _) h1)
        _ = ((ivAbsMax (ivSinCosPt m).2 * r : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) := by
            dsimp [rr]; push_cast; ring
        _ ≤ ((cdiv (ivAbsMax (ivSinCosPt m).2 * r) SCALE : ℤ) : ℝ) / (SCALE : ℝ) :=
            div_le_div_of_nonneg_right hcl (le_of_lt hS)
    have hsm_le : |Real.sin mr| * |x - mr| ≤ ((cdiv (ivAbsMax (ivSinCosPt m).1 * r) SCALE : ℤ) : ℝ) / (SCALE : ℝ) := by
      have h1 := abs_le_ivAbsMax hsm
      have hcl := le_cdiv (ivAbsMax (ivSinCosPt m).1 * r) scale_pos_int
      calc |Real.sin mr| * |x - mr|
          ≤ ((ivAbsMax (ivSinCosPt m).1 : ℝ) / (SCALE : ℝ)) * rr :=
            mul_le_mul h1 hu_le (abs_nonneg _) (le_trans (abs_nonneg _) h1)
        _ = ((ivAbsMax (ivSinCosPt m).1 * r : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) := by
            dsimp [rr]; push_cast; ring
        _ ≤ ((cdiv (ivAbsMax (ivSinCosPt m).1 * r) SCALE : ℤ) : ℝ) / (SCALE : ℝ) :=
            div_le_div_of_nonneg_right hcl (le_of_lt hS)
    constructor
    · apply ivClampUnit_mem _ ⟨Real.neg_one_le_sin x, Real.sin_le_one x⟩
      have hb := abs_le.mp (le_trans hso_s (add_le_add hcm_le hr2_le))
      exact ⟨by push_cast; rw [sub_div, add_div]; linarith [hsm.1, hb.1],
        by push_cast; rw [add_div, add_div]; linarith [hsm.2, hb.2]⟩
    · apply ivClampUnit_mem _ ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩
      have hb := abs_le.mp (le_trans hso_c (add_le_add hsm_le hr2_le))
      exact ⟨by push_cast; rw [sub_div, add_div]; linarith [hcm.1, hb.1],
        by push_cast; rw [add_div, add_div]; linarith [hcm.2, hb.2]⟩

/-! ### Adaptive 1D and 2D bisection checkers -/

private def check1D (pred : Iv → Bool) (lo hi : ℤ) : ℕ → Bool
  | 0 => pred ⟨lo, hi⟩
  | fuel + 1 =>
    if pred ⟨lo, hi⟩ then true
    else
      let mid := (lo + hi) / 2
      check1D pred lo mid fuel && check1D pred mid hi fuel

private lemma check1D_sound {pred : Iv → Bool} {lo hi : ℤ} {fuel : ℕ}
    (hok : check1D pred lo hi fuel = true) :
    ∀ x : ℝ, Iv.Mem x ⟨lo, hi⟩ → ∃ I : Iv, Iv.Mem x I ∧ pred I = true := by
  induction fuel generalizing lo hi with
  | zero =>
    intro x hx
    exact ⟨⟨lo, hi⟩, hx, hok⟩
  | succ fuel ih =>
    intro x hx
    unfold check1D at hok
    by_cases hp : pred ⟨lo, hi⟩ = true
    · exact ⟨⟨lo, hi⟩, hx, hp⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
      set mid : ℤ := (lo + hi) / 2
      rcases le_total x ((mid : ℝ) / (SCALE : ℝ)) with hle | hge
      · exact ih hok.1 x ⟨hx.1, hle⟩
      · exact ih hok.2 x ⟨hge, hx.2⟩

private def check2D (pred : Iv → Iv → Bool) (x0 x1 y0 y1 : ℤ) : ℕ → Bool
  | 0 => pred ⟨x0, x1⟩ ⟨y0, y1⟩
  | fuel + 1 =>
    if pred ⟨x0, x1⟩ ⟨y0, y1⟩ then true
    else if x1 - x0 ≥ y1 - y0 then
      let xm := (x0 + x1) / 2
      check2D pred x0 xm y0 y1 fuel && check2D pred xm x1 y0 y1 fuel
    else
      let ym := (y0 + y1) / 2
      check2D pred x0 x1 y0 ym fuel && check2D pred x0 x1 ym y1 fuel

private lemma check2D_sound {pred : Iv → Iv → Bool} {x0 x1 y0 y1 : ℤ} {fuel : ℕ}
    (hok : check2D pred x0 x1 y0 y1 fuel = true) :
    ∀ x y : ℝ, Iv.Mem x ⟨x0, x1⟩ → Iv.Mem y ⟨y0, y1⟩ →
      ∃ Ix Iy : Iv, Iv.Mem x Ix ∧ Iv.Mem y Iy ∧ pred Ix Iy = true := by
  induction fuel generalizing x0 x1 y0 y1 with
  | zero =>
    intro x y hx hy
    exact ⟨⟨x0, x1⟩, ⟨y0, y1⟩, hx, hy, hok⟩
  | succ fuel ih =>
    intro x y hx hy
    unfold check2D at hok
    by_cases hp : pred ⟨x0, x1⟩ ⟨y0, y1⟩ = true
    · exact ⟨⟨x0, x1⟩, ⟨y0, y1⟩, hx, hy, hp⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hok
      split_ifs at hok with hwide
      · rw [Bool.and_eq_true] at hok
        set xm : ℤ := (x0 + x1) / 2
        rcases le_total x ((xm : ℝ) / (SCALE : ℝ)) with hle | hge
        · exact ih hok.1 x y ⟨hx.1, hle⟩ hy
        · exact ih hok.2 x y ⟨hge, hx.2⟩ hy
      · rw [Bool.and_eq_true] at hok
        set ym : ℤ := (y0 + y1) / 2
        rcases le_total y ((ym : ℝ) / (SCALE : ℝ)) with hle | hge
        · exact ih hok.1 x y hx ⟨hy.1, hle⟩
        · exact ih hok.2 x y hx ⟨hge, hy.2⟩

/-! ### Certified enclosures for `π`, `κ₀`, `κ₁`, `κ₂` and Part 3 bound -/

private def ivPI : Iv := ⟨31415920000, 31415930000⟩
private def ivK0 : Iv := ⟨44934090000, 44934100000⟩
private def ivK1 : Iv := ⟨77252510000, 77252520000⟩
private def ivK2 : Iv := ⟨109041210000, 109041220000⟩

private def ivDelta1 (x : Iv) : Iv :=
  let (s, c) := ivSinCos x
  ivSub s (ivMul x c)

private lemma ivDelta1_mem {x : ℝ} {a : Iv} (hx : Iv.Mem x a)
    (hbd : -16 * SCALE ≤ (a.lo + a.hi) / 2 ∧ (a.lo + a.hi) / 2 ≤ 16 * SCALE) :
    Iv.Mem (Delta1 x) (ivDelta1 a) := by
  obtain ⟨hs, hc⟩ := ivSinCos_mem hx hbd
  exact ivSub_mem hs (ivMul_mem hx hc)

private lemma pos_of_iv_lo_pos {x : ℝ} {I : Iv} (hx : Iv.Mem x I) (hlo : 0 < I.lo) : 0 < x := by
  have h1 : (0 : ℝ) < (I.lo : ℝ) / (SCALE : ℝ) := div_pos (by exact_mod_cast hlo) scale_pos_real
  linarith [hx.1]

private lemma neg_of_iv_hi_neg {x : ℝ} {I : Iv} (hx : Iv.Mem x I) (hhi : I.hi < 0) : x < 0 := by
  have h1 : (I.hi : ℝ) / (SCALE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hhi) scale_pos_real
  linarith [hx.2]

private lemma pi_mem_ivPI : Iv.Mem Real.pi ivPI := by
  have hlo_sin : 0 < (ivSinCosPt 31415920000).1.lo := by decide +kernel
  have hhi_sin : (ivSinCosPt 31415930000).1.hi < 0 := by decide +kernel
  have hsin_lo : 0 < Real.sin ((31415920000 : ℝ) / (SCALE : ℝ)) :=
    pos_of_iv_lo_pos (ivSinCosPt_mem (by decide)).1 hlo_sin
  have hsin_hi : Real.sin ((31415930000 : ℝ) / (SCALE : ℝ)) < 0 :=
    neg_of_iv_hi_neg (ivSinCosPt_mem (by decide)).1 hhi_sin
  have hpi_gt2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  constructor
  · dsimp [ivPI]
    by_contra hgt
    push Not at hgt
    have hpos_sub : 0 < (31415920000 : ℝ) / (SCALE : ℝ) - Real.pi := by norm_num at hgt ⊢; linarith
    have hlt_pi : (31415920000 : ℝ) / (SCALE : ℝ) - Real.pi < Real.pi := by norm_num; linarith
    have hsin_sub : 0 < Real.sin ((31415920000 : ℝ) / (SCALE : ℝ) - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi hpos_sub hlt_pi
    have hsub : Real.sin ((31415920000 : ℝ) / (SCALE : ℝ)) =
        -Real.sin ((31415920000 : ℝ) / (SCALE : ℝ) - Real.pi) := by
      rw [Real.sin_sub_pi]; ring
    linarith
  · dsimp [ivPI]
    by_contra hlt
    push Not at hlt
    have hpos : 0 < Real.sin ((31415930000 : ℝ) / (SCALE : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by norm_num at hlt ⊢; exact hlt)
    linarith

private lemma kappa0_mem_ivK0 : Iv.Mem kappa0 ivK0 := by
  have hlo : 0 < (ivDelta1 (ivConst 44934090000)).lo := by decide +kernel
  have hhi : (ivDelta1 (ivConst 44934100000)).hi < 0 := by decide +kernel
  have hd_lo : 0 < Delta1 ((44934090000 : ℝ) / (SCALE : ℝ)) :=
    pos_of_iv_lo_pos (ivDelta1_mem (ivConst_mem _) (by decide)) hlo
  have hd_hi : Delta1 ((44934100000 : ℝ) / (SCALE : ℝ)) < 0 :=
    neg_of_iv_hi_neg (ivDelta1_mem (ivConst_mem _) (by decide)) hhi
  have hpi := pi_mem_ivPI
  have hk1_gt : 2 * Real.pi < kappaRoot 1 := by
    have := (kappaRoot_mem_Ioo 1).1; push_cast at this; linarith
  constructor
  · dsimp [ivK0]
    by_contra hgt
    push Not at hgt
    have hlt_k1 : (44934090000 : ℝ) / (SCALE : ℝ) < kappaRoot 1 := by
      have : (31415920000 : ℝ) / (SCALE : ℝ) ≤ Real.pi := hpi.1
      norm_num at this ⊢; linarith
    have hneg := Delta1_neg_of_Ioo_kappa0_kappa1 (by norm_num at hgt ⊢; exact hgt) hlt_k1
    linarith
  · dsimp [ivK0]
    by_contra hlt
    push Not at hlt
    have hpos := Delta1_pos_of_Ioo_zero_kappa0 (x := (44934100000 : ℝ) / (SCALE : ℝ))
      (by norm_num) (by norm_num at hlt ⊢; exact hlt)
    linarith

private lemma kappa1_mem_ivK1 : Iv.Mem (kappaRoot 1) ivK1 := by
  have hlo : (ivDelta1 (ivConst 77252510000)).hi < 0 := by decide +kernel
  have hhi : 0 < (ivDelta1 (ivConst 77252520000)).lo := by decide +kernel
  have hd_lo : Delta1 ((77252510000 : ℝ) / (SCALE : ℝ)) < 0 :=
    neg_of_iv_hi_neg (ivDelta1_mem (ivConst_mem _) (by decide)) hlo
  have hd_hi : 0 < Delta1 ((77252520000 : ℝ) / (SCALE : ℝ)) :=
    pos_of_iv_lo_pos (ivDelta1_mem (ivConst_mem _) (by decide)) hhi
  have hpi := pi_mem_ivPI
  have hk0 := kappa0_mem_ivK0
  have hk2_gt : 3 * Real.pi < kappaRoot 2 := by
    have := (kappaRoot_mem_Ioo 2).1; push_cast at this; linarith
  constructor
  · dsimp [ivK1]
    by_contra hgt
    push Not at hgt
    have hlt_k2 : (77252510000 : ℝ) / (SCALE : ℝ) < kappaRoot 2 := by
      have : (31415920000 : ℝ) / (SCALE : ℝ) ≤ Real.pi := hpi.1
      norm_num at this ⊢; linarith
    have hpos := Delta1_pos_of_Ioo_kappa1_kappa2 (by norm_num at hgt ⊢; exact hgt) hlt_k2
    linarith
  · dsimp [ivK1]
    by_contra hlt
    push Not at hlt
    have hgt_k0 : kappa0 < (77252520000 : ℝ) / (SCALE : ℝ) := by
      have : kappa0 ≤ (44934100000 : ℝ) / (SCALE : ℝ) := hk0.2
      norm_num at this ⊢; linarith
    have hneg := Delta1_neg_of_Ioo_kappa0_kappa1 hgt_k0 (by norm_num at hlt ⊢; exact hlt)
    linarith

private lemma kappa2_mem_ivK2 : Iv.Mem (kappaRoot 2) ivK2 := by
  have hlo : 0 < (ivDelta1 (ivConst 109041210000)).lo := by decide +kernel
  have hhi : (ivDelta1 (ivConst 109041220000)).hi < 0 := by decide +kernel
  have hd_lo : 0 < Delta1 ((109041210000 : ℝ) / (SCALE : ℝ)) :=
    pos_of_iv_lo_pos (ivDelta1_mem (ivConst_mem _) (by decide)) hlo
  have hd_hi : Delta1 ((109041220000 : ℝ) / (SCALE : ℝ)) < 0 :=
    neg_of_iv_hi_neg (ivDelta1_mem (ivConst_mem _) (by decide)) hhi
  have hpi := pi_mem_ivPI
  have hk1 := kappa1_mem_ivK1
  have hk2_mem := kappaRoot_mem_Ioo 2
  have hmono_k3 : StrictMonoOn (fun x => (-1 : ℝ) ^ 3 * Delta1 x) (Set.Icc (3 * Real.pi) (4 * Real.pi)) := by
    have := signed_Delta1_strictMonoOn 3; push_cast at this; exact this
  have h3pi_le_lo : 3 * Real.pi ≤ (109041210000 : ℝ) / (SCALE : ℝ) := by
    have : Real.pi ≤ (31415930000 : ℝ) / (SCALE : ℝ) := hpi.2
    norm_num at this ⊢; linarith
  have hhi_le_4pi : (109041220000 : ℝ) / (SCALE : ℝ) ≤ 4 * Real.pi := by
    have : (31415920000 : ℝ) / (SCALE : ℝ) ≤ Real.pi := hpi.1
    norm_num at this ⊢; linarith
  have hk2_Icc : kappaRoot 2 ∈ Set.Icc (3 * Real.pi) (4 * Real.pi) := by
    push_cast at hk2_mem
    exact ⟨le_of_lt hk2_mem.1, by linarith [hk2_mem.2, Real.pi_pos]⟩
  constructor
  · by_contra hgt
    push Not at hgt
    have hlt := hmono_k3 hk2_Icc ⟨h3pi_le_lo, by linarith⟩ hgt
    simp only [Delta1_kappaRoot 2, mul_zero] at hlt
    have hpow : (-1 : ℝ) ^ 3 = -1 := by norm_num
    rw [hpow] at hlt; linarith
  · by_contra hlt
    push Not at hlt
    have hlt' := hmono_k3 ⟨by linarith, hhi_le_4pi⟩ hk2_Icc hlt
    simp only [Delta1_kappaRoot 2, mul_zero] at hlt'
    have hpow : (-1 : ℝ) ^ 3 = -1 := by norm_num
    rw [hpow] at hlt'; linarith

/-! ### Part 5 Step 3.3.1: `G`, `G'`, `G''` interval certificates -/

private def ivG (d : Iv) : Iv :=
  let (s, c) := ivSinCos d
  let two := ivConst (2 * SCALE)
  let one := ivConst SCALE
  let s2 := ivMul two (ivMul s c)
  let t1 := ivMul ivPI (ivSub (ivAdd (ivMul (ivMul two ivK0) (ivSq s)) s2) (ivMul two d))
  let inner := ivSub (ivMul ivK0 (ivSub one c)) (ivSub d s)
  ivSub t1 (ivSq inner)

private def ivGp (d : Iv) : Iv :=
  let (s, c) := ivSinCos d
  let two := ivConst (2 * SCALE)
  let one := ivConst SCALE
  let s2 := ivMul two (ivMul s c)
  let c2 := ivSub (ivMul two (ivSq c)) one
  let t1 := ivMul ivPI (ivSub (ivAdd (ivMul (ivMul two ivK0) s2) (ivMul two c2)) two)
  let inner := ivSub (ivMul ivK0 (ivSub one c)) (ivSub d s)
  let innerp := ivSub (ivMul ivK0 s) (ivSub one c)
  ivSub t1 (ivMul two (ivMul inner innerp))

private def ivGpp (d : Iv) : Iv :=
  let (s, c) := ivSinCos d
  let two := ivConst (2 * SCALE)
  let four := ivConst (4 * SCALE)
  let one := ivConst SCALE
  let s2 := ivMul two (ivMul s c)
  let c2 := ivSub (ivMul two (ivSq c)) one
  let t1 := ivMul ivPI (ivSub (ivMul (ivMul four ivK0) c2) (ivMul four s2))
  let inner := ivSub (ivMul ivK0 (ivSub one c)) (ivSub d s)
  let innerp := ivSub (ivMul ivK0 s) (ivSub one c)
  let innerpp := ivSub (ivMul ivK0 c) s
  ivSub t1 (ivMul two (ivAdd (ivSq innerp) (ivMul inner innerpp)))

private lemma iv_const_one : Iv.Mem (1 : ℝ) (ivConst SCALE) := by
  have := ivConst_mem SCALE; rwa [div_self (ne_of_gt scale_pos_real)] at this

private lemma iv_const_two : Iv.Mem (2 : ℝ) (ivConst (2 * SCALE)) := by
  have := ivConst_mem (2 * SCALE); norm_num at this ⊢; exact this

private lemma iv_const_four : Iv.Mem (4 : ℝ) (ivConst (4 * SCALE)) := by
  have := ivConst_mem (4 * SCALE); norm_num at this ⊢; exact this

private lemma iv_const_nine : Iv.Mem (9 : ℝ) (ivConst (9 * SCALE)) := by
  have := ivConst_mem (9 * SCALE); norm_num at this ⊢; exact this

private lemma iv_const_22_10 : Iv.Mem ((22 : ℝ) / 10) (ivConst 22000000000) := by
  have := ivConst_mem 22000000000; norm_num at this ⊢; exact this

private lemma ivG_mem {d : ℝ} {a : Iv} (hd : Iv.Mem d a)
    (hbd : -16 * SCALE ≤ (a.lo + a.hi) / 2 ∧ (a.lo + a.hi) / 2 ≤ 16 * SCALE) :
    Iv.Mem (Real.pi * (2 * kappa0 * Real.sin d ^ 2 + Real.sin (2 * d) - 2 * d) -
      (kappa0 * (1 - Real.cos d) - (d - Real.sin d)) ^ 2) (ivG a) := by
  obtain ⟨hs, hc⟩ := ivSinCos_mem hd hbd
  have hs2 : Iv.Mem (Real.sin (2 * d)) (ivMul (ivConst (2 * SCALE)) (ivMul (ivSinCos a).1 (ivSinCos a).2)) := by
    rw [Real.sin_two_mul, mul_assoc]; exact ivMul_mem iv_const_two (ivMul_mem hs hc)
  have ht1 := ivMul_mem pi_mem_ivPI (ivSub_mem (ivAdd_mem (ivMul_mem (ivMul_mem iv_const_two kappa0_mem_ivK0)
    (ivSq_mem hs)) hs2) (ivMul_mem iv_const_two hd))
  have hinner := ivSub_mem (ivMul_mem kappa0_mem_ivK0 (ivSub_mem iv_const_one hc)) (ivSub_mem hd hs)
  exact ivSub_mem ht1 (ivSq_mem hinner)

private lemma ivGp_mem {d : ℝ} {a : Iv} (hd : Iv.Mem d a)
    (hbd : -16 * SCALE ≤ (a.lo + a.hi) / 2 ∧ (a.lo + a.hi) / 2 ≤ 16 * SCALE) :
    Iv.Mem (Real.pi * (2 * kappa0 * Real.sin (2 * d) + 2 * Real.cos (2 * d) - 2) -
      2 * ((kappa0 * (1 - Real.cos d) - (d - Real.sin d)) *
        (kappa0 * Real.sin d - (1 - Real.cos d)))) (ivGp a) := by
  obtain ⟨hs, hc⟩ := ivSinCos_mem hd hbd
  have hs2 : Iv.Mem (Real.sin (2 * d)) (ivMul (ivConst (2 * SCALE)) (ivMul (ivSinCos a).1 (ivSinCos a).2)) := by
    rw [Real.sin_two_mul, mul_assoc]; exact ivMul_mem iv_const_two (ivMul_mem hs hc)
  have hc2 : Iv.Mem (Real.cos (2 * d)) (ivSub (ivMul (ivConst (2 * SCALE)) (ivSq (ivSinCos a).2)) (ivConst SCALE)) := by
    rw [Real.cos_two_mul]; exact ivSub_mem (ivMul_mem iv_const_two (ivSq_mem hc)) iv_const_one
  have ht1 := ivMul_mem pi_mem_ivPI (ivSub_mem (ivAdd_mem (ivMul_mem (ivMul_mem iv_const_two kappa0_mem_ivK0) hs2)
    (ivMul_mem iv_const_two hc2)) iv_const_two)
  have hinner := ivSub_mem (ivMul_mem kappa0_mem_ivK0 (ivSub_mem iv_const_one hc)) (ivSub_mem hd hs)
  have hinnerp := ivSub_mem (ivMul_mem kappa0_mem_ivK0 hs) (ivSub_mem iv_const_one hc)
  exact ivSub_mem ht1 (ivMul_mem iv_const_two (ivMul_mem hinner hinnerp))

private lemma ivGpp_mem {d : ℝ} {a : Iv} (hd : Iv.Mem d a)
    (hbd : -16 * SCALE ≤ (a.lo + a.hi) / 2 ∧ (a.lo + a.hi) / 2 ≤ 16 * SCALE) :
    Iv.Mem (Real.pi * (4 * kappa0 * Real.cos (2 * d) - 4 * Real.sin (2 * d)) -
      2 * ((kappa0 * Real.sin d - (1 - Real.cos d)) ^ 2 +
        (kappa0 * (1 - Real.cos d) - (d - Real.sin d)) * (kappa0 * Real.cos d - Real.sin d))) (ivGpp a) := by
  obtain ⟨hs, hc⟩ := ivSinCos_mem hd hbd
  have hs2 : Iv.Mem (Real.sin (2 * d)) (ivMul (ivConst (2 * SCALE)) (ivMul (ivSinCos a).1 (ivSinCos a).2)) := by
    rw [Real.sin_two_mul, mul_assoc]; exact ivMul_mem iv_const_two (ivMul_mem hs hc)
  have hc2 : Iv.Mem (Real.cos (2 * d)) (ivSub (ivMul (ivConst (2 * SCALE)) (ivSq (ivSinCos a).2)) (ivConst SCALE)) := by
    rw [Real.cos_two_mul]; exact ivSub_mem (ivMul_mem iv_const_two (ivSq_mem hc)) iv_const_one
  have ht1 := ivMul_mem pi_mem_ivPI (ivSub_mem (ivMul_mem (ivMul_mem iv_const_four kappa0_mem_ivK0) hc2)
    (ivMul_mem iv_const_four hs2))
  have hinner := ivSub_mem (ivMul_mem kappa0_mem_ivK0 (ivSub_mem iv_const_one hc)) (ivSub_mem hd hs)
  have hinnerp := ivSub_mem (ivMul_mem kappa0_mem_ivK0 hs) (ivSub_mem iv_const_one hc)
  have hinnerpp := ivSub_mem (ivMul_mem kappa0_mem_ivK0 hc) hs
  exact ivSub_mem ht1 (ivMul_mem iv_const_two (ivAdd_mem (ivSq_mem hinnerp) (ivMul_mem hinner hinnerpp)))

private def predGp (I : Iv) : Bool :=
  decide (-16 * SCALE ≤ (I.lo + I.hi) / 2 ∧ (I.lo + I.hi) / 2 ≤ 16 * SCALE ∧ 0 < (ivGp I).lo)

private def predGpp (I : Iv) : Bool :=
  decide (-16 * SCALE ≤ (I.lo + I.hi) / 2 ∧ (I.lo + I.hi) / 2 ≤ 16 * SCALE ∧ 0 < (ivGpp I).lo)

private def predG (I : Iv) : Bool :=
  decide (-16 * SCALE ≤ (I.lo + I.hi) / 2 ∧ (I.lo + I.hi) / 2 ≤ 16 * SCALE ∧ 0 < (ivG I).lo)

private lemma cert_Gp : check1D predGp (-17897770000) (-15000000000) 4 = true := by decide +kernel
private lemma cert_Gpp : check1D predGpp (-3000000000) 3000000000 4 = true := by decide +kernel
private lemma cert_G_left : check1D predG (-15000000000) (-3000000000) 4 = true := by decide +kernel
private lemma cert_G_right : check1D predG 3000000000 13518180000 4 = true := by decide +kernel

/-! ### Part 5 Step 3.3.2 & 3.3.3: `Φ`, `Δ₃` bracket, Load `9.0`, and 5-step staircase -/

private def ivPhi (y : Iv) : Iv :=
  let (s, _) := ivSinCos y
  let d1 := ivDelta1 (ivAdd ivK0 y)
  ivDiv (ivNeg d1) (ivMul y s)

private def ivD2_ah (a h : Iv) : Iv :=
  let (sa, ca) := ivSinCos a
  let (sh, ch) := ivSinCos h
  let two := ivConst (2 * SCALE)
  let B := ivSub (ivSub two (ivMul two ca)) (ivMul a sa)
  let D1a := ivSub sa (ivMul a ca)
  let D1h := ivSub sh (ivMul h ch)
  ivAdd (ivMul B (ivMul h sh)) (ivMul D1a D1h)

private lemma ivD2_ah_mem {a h : ℝ} {Ia Ih : Iv} (ha : Iv.Mem a Ia) (hh : Iv.Mem h Ih)
    (hbda : -16 * SCALE ≤ (Ia.lo + Ia.hi) / 2 ∧ (Ia.lo + Ia.hi) / 2 ≤ 16 * SCALE)
    (hbdh : -16 * SCALE ≤ (Ih.lo + Ih.hi) / 2 ∧ (Ih.lo + Ih.hi) / 2 ≤ 16 * SCALE) :
    Iv.Mem ((2 - 2 * Real.cos a - a * Real.sin a) * (h * Real.sin h) + Delta1 a * Delta1 h)
      (ivD2_ah Ia Ih) := by
  obtain ⟨hsa, hca⟩ := ivSinCos_mem ha hbda
  obtain ⟨hsh, hch⟩ := ivSinCos_mem hh hbdh
  have hB := ivSub_mem (ivSub_mem iv_const_two (ivMul_mem iv_const_two hca)) (ivMul_mem ha hsa)
  have hD1a : Iv.Mem (Delta1 a) _ := ivSub_mem hsa (ivMul_mem ha hca)
  have hD1h : Iv.Mem (Delta1 h) _ := ivSub_mem hsh (ivMul_mem hh hch)
  exact ivAdd_mem (ivMul_mem hB (ivMul_mem hh hsh)) (ivMul_mem hD1a hD1h)

private def predDelta3 (Iy2 Iy3 : Iv) : Bool :=
  let Ih3 := ivSub Iy3 Iy2
  let okBd :=
    -16 * SCALE ≤ (Iy2.lo + Iy2.hi) / 2 ∧ (Iy2.lo + Iy2.hi) / 2 ≤ 16 * SCALE ∧
    -16 * SCALE ≤ (Ih3.lo + Ih3.hi) / 2 ∧ (Ih3.lo + Ih3.hi) / 2 ≤ 16 * SCALE
  let (s2, c2) := ivSinCos Iy2
  let (s3, c3) := ivSinCos Ih3
  let d2 := ivSub s2 (ivMul Iy2 c2)
  let d3 := ivSub s3 (ivMul Ih3 c3)
  let val := ivAdd (ivMul d2 (ivMul Ih3 s3)) (ivMul (ivMul Iy2 s2) d3)
  decide (okBd ∧ val.hi < 0)

private lemma cert_delta3 : check2D predDelta3 16200000000 24500000000 61165900000 62831860000 10 = true := by
  decide +kernel

private def predLoad9_v13 (Ia1 : Iv) : Bool :=
  let nine := ivConst (9 * SCALE)
  let Ih13 := ivSub nine Ia1
  let okBd :=
    -16 * SCALE ≤ (Ia1.lo + Ia1.hi) / 2 ∧ (Ia1.lo + Ia1.hi) / 2 ≤ 16 * SCALE ∧
    -16 * SCALE ≤ (Ih13.lo + Ih13.hi) / 2 ∧ (Ih13.lo + Ih13.hi) / 2 ≤ 16 * SCALE
  decide (okBd ∧ (ivD2_ah Ia1 Ih13).hi < 0)

private def predLoad9_v23 (Ia2 : Iv) : Bool :=
  let nine := ivConst (9 * SCALE)
  let Ih23 := ivSub nine Ia2
  let okBd :=
    -16 * SCALE ≤ (Ia2.lo + Ia2.hi) / 2 ∧ (Ia2.lo + Ia2.hi) / 2 ≤ 16 * SCALE ∧
    -16 * SCALE ≤ (Ih23.lo + Ih23.hi) / 2 ∧ (Ih23.lo + Ih23.hi) / 2 ≤ 16 * SCALE
  decide (okBd ∧ (ivD2_ah Ia2 Ih23).hi < 0)

private def predLoad9_ratio (Iy2 Inu : Iv) : Bool :=
  let nine := ivConst (9 * SCALE)
  let c22 := ivConst 22000000000
  let two := ivConst (2 * SCALE)
  let Ia1 := ivDiv (ivMul nine ivK0) Inu
  let Ih12 := ivDiv (ivMul nine Iy2) Inu
  let Ih13 := ivSub nine Ia1
  let okBd :=
    0 < Inu.lo ∧
    -16 * SCALE ≤ (Ia1.lo + Ia1.hi) / 2 ∧ (Ia1.lo + Ia1.hi) / 2 ≤ 16 * SCALE ∧
    -16 * SCALE ≤ (Ih12.lo + Ih12.hi) / 2 ∧ (Ih12.lo + Ih12.hi) / 2 ≤ 16 * SCALE ∧
    -16 * SCALE ≤ (Ih13.lo + Ih13.hi) / 2 ∧ (Ih13.lo + Ih13.hi) / 2 ≤ 16 * SCALE
  let (sa1, ca1) := ivSinCos Ia1
  let B1 := ivSub (ivSub two (ivMul two ca1)) (ivMul Ia1 sa1)
  let D1a1 := ivSub sa1 (ivMul Ia1 ca1)
  let (sh12, ch12) := ivSinCos Ih12
  let (sh13, ch13) := ivSinCos Ih13
  let d12 := ivSub sh12 (ivMul Ih12 ch12)
  let d13 := ivSub sh13 (ivMul Ih13 ch13)
  let hs12 := ivMul Ih12 sh12
  let hs13 := ivMul Ih13 sh13
  let v12 := ivAdd (ivMul B1 hs12) (ivMul D1a1 d12)
  let comb := ivAdd (ivMul B1 (ivAdd hs13 (ivMul c22 hs12))) (ivMul D1a1 (ivAdd d13 (ivMul c22 d12)))
  decide (okBd ∧ 0 < v12.lo ∧ comb.hi < 0)

-- Precompute a1_box and a2_box bounds cleanly:
-- a1 = 9*K0/nu ∈ [9*4.493409/10.776596, 9*4.493410/10.61] ⊆ [3.7526, 3.8116]
-- a2 = 9*x2/nu ∈ [9*6.943409/10.776596, 9*7.635003/10.61] ⊆ [5.7987, 6.4765]
private lemma cert_load9_v13 : check1D predLoad9_v13 37526000000 38116000000 4 = true := by decide +kernel
private lemma cert_load9_v23 : check1D predLoad9_v23 57987000000 64765000000 4 = true := by decide +kernel
private lemma cert_load9_ratio : check2D predLoad9_ratio 24500000000 31415930000 106100000000 107765960000 12 = true := by
  decide +kernel

/-! ### Public Certified Theorems for Parts 3 and 5 -/

@[expose] public section

lemma pi_bounds_cert : (3141592 : ℝ) / 1000000 ≤ Real.pi ∧ Real.pi ≤ (3141593 : ℝ) / 1000000 := by
  have h := pi_mem_ivPI
  dsimp [Iv.Mem, ivPI] at h
  norm_num at h ⊢; exact h

lemma kappa0_bounds_cert : (4493409 : ℝ) / 1000000 ≤ kappa0 ∧ kappa0 ≤ (4493410 : ℝ) / 1000000 := by
  have h := kappa0_mem_ivK0
  dsimp [Iv.Mem, ivK0] at h
  norm_num at h ⊢; exact h

lemma kappa1_bounds_cert : (7725251 : ℝ) / 1000000 ≤ kappaRoot 1 ∧ kappaRoot 1 ≤ (7725252 : ℝ) / 1000000 := by
  have h := kappa1_mem_ivK1
  dsimp [Iv.Mem, ivK1] at h
  norm_num at h ⊢; exact h

lemma kappa2_bounds_cert : (10904121 : ℝ) / 1000000 ≤ kappaRoot 2 ∧ kappaRoot 2 ≤ (10904122 : ℝ) / 1000000 := by
  have h := kappa2_mem_ivK2
  dsimp [Iv.Mem, ivK2] at h
  norm_num at h ⊢; exact h

/-- Part 3 numerical gap bound: `3π / 2 - κ₀ < 219 / 1000`. -/
lemma three_pi_div_two_sub_kappa0_lt : 3 * Real.pi / 2 - kappa0 < 219 / 1000 := by
  have hpi := pi_bounds_cert
  have hk0 := kappa0_bounds_cert
  linarith

/-- Step 3.3.1: `G'(d) > 0` on `[κ₀ - 2π, -3/2]`. -/
lemma part5_G_deriv_pos {d : ℝ} (hlo : kappa0 - 2 * Real.pi ≤ d) (hhi : d ≤ -(3 / 2)) :
    0 < Real.pi * (2 * kappa0 * Real.sin (2 * d) + 2 * Real.cos (2 * d) - 2) -
      2 * ((kappa0 * (1 - Real.cos d) - (d - Real.sin d)) *
        (kappa0 * Real.sin d - (1 - Real.cos d))) := by
  have hpi := pi_bounds_cert; have hk0 := kappa0_bounds_cert
  have hmem : Iv.Mem d ⟨-17897770000, -15000000000⟩ := by
    dsimp [Iv.Mem]; norm_num; constructor <;> linarith
  obtain ⟨I, hI, hp⟩ := check1D_sound cert_Gp d hmem
  dsimp [predGp] at hp; rw [decide_eq_true_eq] at hp
  exact pos_of_iv_lo_pos (ivGp_mem hI ⟨hp.1, hp.2.1⟩) hp.2.2

/-- Step 3.3.1: `G''(d) > 0` on `[-3/10, 3/10]`. -/
lemma part5_G_deriv2_pos {d : ℝ} (hlo : -(3 / 10) ≤ d) (hhi : d ≤ 3 / 10) :
    0 < Real.pi * (4 * kappa0 * Real.cos (2 * d) - 4 * Real.sin (2 * d)) -
      2 * ((kappa0 * Real.sin d - (1 - Real.cos d)) ^ 2 +
        (kappa0 * (1 - Real.cos d) - (d - Real.sin d)) * (kappa0 * Real.cos d - Real.sin d)) := by
  have hmem : Iv.Mem d ⟨-3000000000, 3000000000⟩ := by
    dsimp [Iv.Mem]; norm_num; exact ⟨hlo, hhi⟩
  obtain ⟨I, hI, hp⟩ := check1D_sound cert_Gpp d hmem
  dsimp [predGpp] at hp; rw [decide_eq_true_eq] at hp
  exact pos_of_iv_lo_pos (ivGpp_mem hI ⟨hp.1, hp.2.1⟩) hp.2.2

/-- Step 3.3.1: `G(d) > 0` on `[-3/2, -3/10]`. -/
lemma part5_G_pos_left {d : ℝ} (hlo : -(3 / 2) ≤ d) (hhi : d ≤ -(3 / 10)) :
    0 < Real.pi * (2 * kappa0 * Real.sin d ^ 2 + Real.sin (2 * d) - 2 * d) -
      (kappa0 * (1 - Real.cos d) - (d - Real.sin d)) ^ 2 := by
  have hmem : Iv.Mem d ⟨-15000000000, -3000000000⟩ := by
    dsimp [Iv.Mem]; norm_num; exact ⟨hlo, hhi⟩
  obtain ⟨I, hI, hp⟩ := check1D_sound cert_G_left d hmem
  dsimp [predG] at hp; rw [decide_eq_true_eq] at hp
  exact pos_of_iv_lo_pos (ivG_mem hI ⟨hp.1, hp.2.1⟩) hp.2.2

/-- Step 3.3.1: `G(d) > 0` on `[3/10, κ₀ - π]`. -/
lemma part5_G_pos_right {d : ℝ} (hlo : 3 / 10 ≤ d) (hhi : d ≤ kappa0 - Real.pi) :
    0 < Real.pi * (2 * kappa0 * Real.sin d ^ 2 + Real.sin (2 * d) - 2 * d) -
      (kappa0 * (1 - Real.cos d) - (d - Real.sin d)) ^ 2 := by
  have hpi := pi_bounds_cert; have hk0 := kappa0_bounds_cert
  have hmem : Iv.Mem d ⟨3000000000, 13518180000⟩ := by
    dsimp [Iv.Mem]; norm_num; constructor <;> linarith
  obtain ⟨I, hI, hp⟩ := check1D_sound cert_G_right d hmem
  dsimp [predG] at hp; rw [decide_eq_true_eq] at hp
  exact pos_of_iv_lo_pos (ivG_mem hI ⟨hp.1, hp.2.1⟩) hp.2.2

/-- Step 3.3.2: `y* ∈ (2.55356, 2.55357)` bracket and `Φ(y) > Φ(10.61 - κ₀)` on `[2.55356, 2.55357]`. -/
lemma part5_ystar_and_Phi_cert :
    -Real.cos kappa0 < Real.sin ((255356 : ℝ) / 100000) / ((255356 : ℝ) / 100000) ∧
    Real.sin ((255357 : ℝ) / 100000) / ((255357 : ℝ) / 100000) < -Real.cos kappa0 ∧
    ∀ y : ℝ, (255356 : ℝ) / 100000 ≤ y → y ≤ (255357 : ℝ) / 100000 →
      (-Delta1 (1061 / 100)) / ((1061 / 100 - kappa0) * Real.sin (1061 / 100 - kappa0)) <
        (-Delta1 (kappa0 + y)) / (y * Real.sin y) := by
  have h1_ok : 0 < (ivSub (ivDiv (ivSinCos (ivConst 25535600000)).1 (ivConst 25535600000))
      (ivNeg (ivSinCos ivK0).2)).lo := by decide +kernel
  have h2_ok : (ivSub (ivDiv (ivSinCos (ivConst 25535700000)).1 (ivConst 25535700000))
      (ivNeg (ivSinCos ivK0).2)).hi < 0 := by decide +kernel
  have h3_ok : 0 < (ivSub (ivPhi ⟨25535600000, 25535700000⟩)
      (ivPhi (ivSub (ivConst 106100000000) ivK0))).lo := by decide +kernel
  have hden1 : 0 < (ivMul ⟨25535600000, 25535700000⟩ (ivSinCos ⟨25535600000, 25535700000⟩).1).lo := by decide +kernel
  have hden2 : (ivMul (ivSub (ivConst 106100000000) ivK0)
      (ivSinCos (ivSub (ivConst 106100000000) ivK0)).1).hi < 0 := by decide +kernel
  have hck0 := (ivSinCos_mem kappa0_mem_ivK0 (by decide)).2
  refine ⟨?_, ?_, fun y hy1 hy2 => ?_⟩
  · have hmem := ivSub_mem (ivDiv_mem (ivSinCos_mem (ivConst_mem 25535600000) (by decide)).1
      (ivConst_mem 25535600000) (Or.inl (by decide))) (ivNeg_mem hck0)
    have hpos := pos_of_iv_lo_pos hmem h1_ok
    have heq : ((25535600000 : ℤ) : ℝ) / (SCALE : ℝ) = (255356 : ℝ) / 100000 := by norm_num
    rw [heq] at hpos; linarith
  · have hmem := ivSub_mem (ivDiv_mem (ivSinCos_mem (ivConst_mem 25535700000) (by decide)).1
      (ivConst_mem 25535700000) (Or.inl (by decide))) (ivNeg_mem hck0)
    have hneg := neg_of_iv_hi_neg hmem h2_ok
    have heq : ((25535700000 : ℤ) : ℝ) / (SCALE : ℝ) = (255357 : ℝ) / 100000 := by norm_num
    rw [heq] at hneg; linarith
  · have hy_mem : Iv.Mem y ⟨25535600000, 25535700000⟩ := by
      dsimp [Iv.Mem]; norm_num; constructor <;> linarith
    have h1061_mem : Iv.Mem ((1061 : ℝ) / 100) (ivConst 106100000000) := by
      have := ivConst_mem 106100000000; norm_num at this ⊢; exact this
    have hy3_mem : Iv.Mem ((1061 : ℝ) / 100 - kappa0) (ivSub (ivConst 106100000000) ivK0) :=
      ivSub_mem h1061_mem kappa0_mem_ivK0
    have hphi1 : Iv.Mem ((-Delta1 (kappa0 + y)) / (y * Real.sin y)) (ivPhi ⟨25535600000, 25535700000⟩) := by
      dsimp [ivPhi]
      exact ivDiv_mem (ivNeg_mem (ivDelta1_mem (ivAdd_mem kappa0_mem_ivK0 hy_mem) (by decide)))
        (ivMul_mem hy_mem (ivSinCos_mem hy_mem (by decide)).1) (Or.inl hden1)
    have hphi2 : Iv.Mem ((-Delta1 ((1061 : ℝ) / 100)) / ((1061 / 100 - kappa0) * Real.sin (1061 / 100 - kappa0)))
        (ivPhi (ivSub (ivConst 106100000000) ivK0)) := by
      dsimp [ivPhi]
      have hadd_eq : kappa0 + ((1061 : ℝ) / 100 - kappa0) = 1061 / 100 := by ring
      have hnum : Iv.Mem (-Delta1 ((1061 : ℝ) / 100)) (ivNeg (ivDelta1 (ivAdd ivK0 (ivSub (ivConst 106100000000) ivK0)))) := by
        rw [← hadd_eq]
        exact ivNeg_mem (ivDelta1_mem (ivAdd_mem kappa0_mem_ivK0 hy3_mem) (by decide))
      exact ivDiv_mem hnum (ivMul_mem hy3_mem (ivSinCos_mem hy3_mem (by decide)).1) (Or.inr hden2)
    have hpos := pos_of_iv_lo_pos (ivSub_mem hphi1 hphi2) h3_ok
    linarith

/-- Step 3.3.3(1): `Δ₃` bracket is strictly negative on `[1.62, 2.45] × [10.61 - κ₀, 2π]`. -/
lemma part5_delta3_bracket_neg {y2 y3 : ℝ}
    (hy2_lo : (162 : ℝ) / 100 ≤ y2) (hy2_hi : y2 ≤ (245 : ℝ) / 100)
    (hy3_lo : (1061 : ℝ) / 100 - kappa0 ≤ y3) (hy3_hi : y3 ≤ 2 * Real.pi) :
    Delta1 y2 * ((y3 - y2) * Real.sin (y3 - y2)) + (y2 * Real.sin y2) * Delta1 (y3 - y2) < 0 := by
  have hpi := pi_bounds_cert; have hk0 := kappa0_bounds_cert
  have hmem2 : Iv.Mem y2 ⟨16200000000, 24500000000⟩ := by
    dsimp [Iv.Mem]; norm_num; constructor <;> linarith
  have hmem3 : Iv.Mem y3 ⟨61165900000, 62831860000⟩ := by
    dsimp [Iv.Mem]; norm_num; constructor <;> linarith
  obtain ⟨Iy2, Iy3, hIy2, hIy3, hp⟩ := check2D_sound cert_delta3 y2 y3 hmem2 hmem3
  dsimp [predDelta3] at hp; rw [decide_eq_true_eq] at hp
  have hh3 : Iv.Mem (y3 - y2) (ivSub Iy3 Iy2) := ivSub_mem hIy3 hIy2
  obtain ⟨hs2, hc2⟩ := ivSinCos_mem hIy2 ⟨hp.1.1, hp.1.2.1⟩
  obtain ⟨hs3, hc3⟩ := ivSinCos_mem hh3 ⟨hp.1.2.2.1, hp.1.2.2.2⟩
  have hd2 : Iv.Mem (Delta1 y2) _ := ivSub_mem hs2 (ivMul_mem hIy2 hc2)
  have hd3 : Iv.Mem (Delta1 (y3 - y2)) _ := ivSub_mem hs3 (ivMul_mem hh3 hc3)
  have hval := ivAdd_mem (ivMul_mem hd2 (ivMul_mem hh3 hs3)) (ivMul_mem (ivMul_mem hIy2 hs2) hd3)
  exact neg_of_iv_hi_neg hval hp.2

/-- Step 3.3.3(2): Load `9.0` determinant signs and ratio bound on `[κ₀ + 2.45, κ₀ + π] × [10.61, κ₀ + 2π]`. -/
lemma part5_load9_certs {x2 ν : ℝ}
    (hx2_lo : kappa0 + 245 / 100 ≤ x2) (hx2_hi : x2 ≤ kappa0 + Real.pi)
    (hν_lo : 1061 / 100 ≤ ν) (hν_hi : ν ≤ kappa0 + 2 * Real.pi) :
    let a1 := 9 * kappa0 / ν
    let a2 := 9 * x2 / ν
    let v12 := (2 - 2 * Real.cos a1 - a1 * Real.sin a1) * ((a2 - a1) * Real.sin (a2 - a1)) +
      Delta1 a1 * Delta1 (a2 - a1)
    let v13 := (2 - 2 * Real.cos a1 - a1 * Real.sin a1) * ((9 - a1) * Real.sin (9 - a1)) +
      Delta1 a1 * Delta1 (9 - a1)
    let v23 := (2 - 2 * Real.cos a2 - a2 * Real.sin a2) * ((9 - a2) * Real.sin (9 - a2)) +
      Delta1 a2 * Delta1 (9 - a2)
    0 < v12 ∧ v13 < 0 ∧ v23 < 0 ∧ v13 + (22 / 10) * v12 < 0 := by
  have hpi := pi_bounds_cert; have hk0 := kappa0_bounds_cert
  have hν_pos : 0 < ν := by linarith
  have ha1_mem : Iv.Mem (9 * kappa0 / ν) ⟨37526000000, 38116000000⟩ := by
    dsimp [Iv.Mem]; norm_num
    constructor
    · rw [le_div_iff₀ hν_pos]; nlinarith
    · rw [div_le_iff₀ hν_pos]; nlinarith
  have ha2_mem : Iv.Mem (9 * x2 / ν) ⟨57987000000, 64765000000⟩ := by
    dsimp [Iv.Mem]; norm_num
    constructor
    · rw [le_div_iff₀ hν_pos]; nlinarith
    · rw [div_le_iff₀ hν_pos]; nlinarith
  have hv13 : (2 - 2 * Real.cos (9 * kappa0 / ν) - (9 * kappa0 / ν) * Real.sin (9 * kappa0 / ν)) *
      ((9 - 9 * kappa0 / ν) * Real.sin (9 - 9 * kappa0 / ν)) +
      Delta1 (9 * kappa0 / ν) * Delta1 (9 - 9 * kappa0 / ν) < 0 := by
    obtain ⟨I, hI, hp⟩ := check1D_sound cert_load9_v13 (9 * kappa0 / ν) ha1_mem
    dsimp [predLoad9_v13] at hp; rw [decide_eq_true_eq] at hp
    exact neg_of_iv_hi_neg (ivD2_ah_mem hI (ivSub_mem iv_const_nine hI)
      ⟨hp.1.1, hp.1.2.1⟩ ⟨hp.1.2.2.1, hp.1.2.2.2⟩) hp.2
  have hv23 : (2 - 2 * Real.cos (9 * x2 / ν) - (9 * x2 / ν) * Real.sin (9 * x2 / ν)) *
      ((9 - 9 * x2 / ν) * Real.sin (9 - 9 * x2 / ν)) +
      Delta1 (9 * x2 / ν) * Delta1 (9 - 9 * x2 / ν) < 0 := by
    obtain ⟨I, hI, hp⟩ := check1D_sound cert_load9_v23 (9 * x2 / ν) ha2_mem
    dsimp [predLoad9_v23] at hp; rw [decide_eq_true_eq] at hp
    exact neg_of_iv_hi_neg (ivD2_ah_mem hI (ivSub_mem iv_const_nine hI)
      ⟨hp.1.1, hp.1.2.1⟩ ⟨hp.1.2.2.1, hp.1.2.2.2⟩) hp.2
  -- 2D certificate for v12 > 0 and v13 + (22/10) * v12 < 0
  have hy2_mem : Iv.Mem (x2 - kappa0) ⟨24500000000, 31415930000⟩ := by
    dsimp [Iv.Mem]; norm_num; constructor <;> linarith
  have hν_mem : Iv.Mem ν ⟨106100000000, 107765960000⟩ := by
    dsimp [Iv.Mem]; norm_num; constructor <;> linarith
  obtain ⟨Iy2, Inu, hIy2, hInu, hp⟩ := check2D_sound cert_load9_ratio (x2 - kappa0) ν hy2_mem hν_mem
  dsimp [predLoad9_ratio] at hp; rw [decide_eq_true_eq] at hp
  have ha1_i : Iv.Mem (9 * kappa0 / ν) (ivDiv (ivMul (ivConst (9 * SCALE)) ivK0) Inu) :=
    ivDiv_mem (ivMul_mem iv_const_nine kappa0_mem_ivK0) hInu (Or.inl hp.1.1)
  have hh12_eq : 9 * x2 / ν - 9 * kappa0 / ν = 9 * (x2 - kappa0) / ν := by ring
  have hh12_i : Iv.Mem (9 * (x2 - kappa0) / ν) (ivDiv (ivMul (ivConst (9 * SCALE)) Iy2) Inu) :=
    ivDiv_mem (ivMul_mem iv_const_nine hIy2) hInu (Or.inl hp.1.1)
  have hh13_i : Iv.Mem (9 - 9 * kappa0 / ν) (ivSub (ivConst (9 * SCALE)) _) :=
    ivSub_mem iv_const_nine ha1_i
  obtain ⟨hsa1, hca1⟩ := ivSinCos_mem ha1_i ⟨hp.1.2.1, hp.1.2.2.1⟩
  obtain ⟨hsh12, hch12⟩ := ivSinCos_mem hh12_i ⟨hp.1.2.2.2.1, hp.1.2.2.2.2.1⟩
  obtain ⟨hsh13, hch13⟩ := ivSinCos_mem hh13_i ⟨hp.1.2.2.2.2.2.1, hp.1.2.2.2.2.2.2⟩
  have hB1 := ivSub_mem (ivSub_mem iv_const_two (ivMul_mem iv_const_two hca1)) (ivMul_mem ha1_i hsa1)
  have hD1a1 : Iv.Mem (Delta1 (9 * kappa0 / ν)) _ := ivSub_mem hsa1 (ivMul_mem ha1_i hca1)
  have hd12 : Iv.Mem (Delta1 (9 * (x2 - kappa0) / ν)) _ := ivSub_mem hsh12 (ivMul_mem hh12_i hch12)
  have hd13 : Iv.Mem (Delta1 (9 - 9 * kappa0 / ν)) _ := ivSub_mem hsh13 (ivMul_mem hh13_i hch13)
  have hhs12 := ivMul_mem hh12_i hsh12
  have hhs13 := ivMul_mem hh13_i hsh13
  have hv12_i := ivAdd_mem (ivMul_mem hB1 hhs12) (ivMul_mem hD1a1 hd12)
  have hcomb_i := ivAdd_mem (ivMul_mem hB1 (ivAdd_mem hhs13 (ivMul_mem iv_const_22_10 hhs12)))
    (ivMul_mem hD1a1 (ivAdd_mem hd13 (ivMul_mem iv_const_22_10 hd12)))
  have hv12_pos : 0 < (2 - 2 * Real.cos (9 * kappa0 / ν) - (9 * kappa0 / ν) * Real.sin (9 * kappa0 / ν)) *
      ((9 * x2 / ν - 9 * kappa0 / ν) * Real.sin (9 * x2 / ν - 9 * kappa0 / ν)) +
      Delta1 (9 * kappa0 / ν) * Delta1 (9 * x2 / ν - 9 * kappa0 / ν) := by
    rw [hh12_eq]; exact pos_of_iv_lo_pos hv12_i hp.2.1
  have hcomb_neg : ((2 - 2 * Real.cos (9 * kappa0 / ν) - (9 * kappa0 / ν) * Real.sin (9 * kappa0 / ν)) *
      ((9 - 9 * kappa0 / ν) * Real.sin (9 - 9 * kappa0 / ν)) +
      Delta1 (9 * kappa0 / ν) * Delta1 (9 - 9 * kappa0 / ν)) +
      (22 / 10) * ((2 - 2 * Real.cos (9 * kappa0 / ν) - (9 * kappa0 / ν) * Real.sin (9 * kappa0 / ν)) *
      ((9 * x2 / ν - 9 * kappa0 / ν) * Real.sin (9 * x2 / ν - 9 * kappa0 / ν)) +
      Delta1 (9 * kappa0 / ν) * Delta1 (9 * x2 / ν - 9 * kappa0 / ν)) < 0 := by
    have hneg := neg_of_iv_hi_neg hcomb_i hp.2.2
    rw [hh12_eq]; linarith
  exact ⟨hv12_pos, hv13, hv23, hcomb_neg⟩

/-- Step 3.3.3(3): All five monotone staircase numerical inequalities. -/
lemma part5_staircase_certs :
    -- Step 1: [10.61, 10.700], x_c = 7.535
    (Delta1 (1061 / 100) / (-Delta1 (7535 / 1000)) < 22 / 10 ∧
     (-Delta1 (10700 / 1000)) / ((10700 / 1000 - kappa0) * Real.sin (10700 / 1000 - kappa0)) <
       (-Delta1 (7535 / 1000)) / ((7535 / 1000 - kappa0) * Real.sin (7535 / 1000 - kappa0))) ∧
    -- Step 2: [10.700, 10.739], x_c = 7.594
    (Delta1 (10700 / 1000) / (-Delta1 (7594 / 1000)) < 22 / 10 ∧
     (-Delta1 (10739 / 1000)) / ((10739 / 1000 - kappa0) * Real.sin (10739 / 1000 - kappa0)) <
       (-Delta1 (7594 / 1000)) / ((7594 / 1000 - kappa0) * Real.sin (7594 / 1000 - kappa0))) ∧
    -- Step 3: [10.739, 10.760], x_c = 7.619
    (Delta1 (10739 / 1000) / (-Delta1 (7619 / 1000)) < 22 / 10 ∧
     (-Delta1 (10760 / 1000)) / ((10760 / 1000 - kappa0) * Real.sin (10760 / 1000 - kappa0)) <
       (-Delta1 (7619 / 1000)) / ((7619 / 1000 - kappa0) * Real.sin (7619 / 1000 - kappa0))) ∧
    -- Step 4: [10.760, 10.770], x_c = 7.630
    (Delta1 (10760 / 1000) / (-Delta1 (7630 / 1000)) < 22 / 10 ∧
     (-Delta1 (10770 / 1000)) / ((10770 / 1000 - kappa0) * Real.sin (10770 / 1000 - kappa0)) <
       (-Delta1 (7630 / 1000)) / ((7630 / 1000 - kappa0) * Real.sin (7630 / 1000 - kappa0))) ∧
    -- Step 5: [10.770, κ₀ + 2π)
    (Delta1 (10770 / 1000) / (-Delta1 (kappa0 + Real.pi)) < 22 / 10) := by
  -- Helper proving Delta1 (va/S) / (-Delta1 (xc/S)) < 22/10 and Phi(vb/S - k0) < Phi(xc/S - k0)
  have hstep : ∀ (va vb xc : ℤ),
      -16 * SCALE ≤ va ∧ va ≤ 16 * SCALE →
      -16 * SCALE ≤ vb ∧ vb ≤ 16 * SCALE →
      -16 * SCALE ≤ xc ∧ xc ≤ 16 * SCALE →
      0 < (ivNeg (ivDelta1 (ivConst xc))).lo →
      (ivDiv (ivDelta1 (ivConst va)) (ivNeg (ivDelta1 (ivConst xc)))).hi < 22000000000 →
      0 < (ivMul (ivSub (ivConst xc) ivK0) (ivSinCos (ivSub (ivConst xc) ivK0)).1).lo →
      (ivMul (ivSub (ivConst vb) ivK0) (ivSinCos (ivSub (ivConst vb) ivK0)).1).hi < 0 →
      0 < (ivSub (ivPhi (ivSub (ivConst xc) ivK0)) (ivPhi (ivSub (ivConst vb) ivK0))).lo →
      -16 * SCALE ≤ ((ivSub (ivConst xc) ivK0).lo + (ivSub (ivConst xc) ivK0).hi) / 2 ∧
        ((ivSub (ivConst xc) ivK0).lo + (ivSub (ivConst xc) ivK0).hi) / 2 ≤ 16 * SCALE →
      -16 * SCALE ≤ ((ivSub (ivConst vb) ivK0).lo + (ivSub (ivConst vb) ivK0).hi) / 2 ∧
        ((ivSub (ivConst vb) ivK0).lo + (ivSub (ivConst vb) ivK0).hi) / 2 ≤ 16 * SCALE →
      -16 * SCALE ≤ ((ivAdd ivK0 (ivSub (ivConst xc) ivK0)).lo + (ivAdd ivK0 (ivSub (ivConst xc) ivK0)).hi) / 2 ∧
        ((ivAdd ivK0 (ivSub (ivConst xc) ivK0)).lo + (ivAdd ivK0 (ivSub (ivConst xc) ivK0)).hi) / 2 ≤ 16 * SCALE →
      -16 * SCALE ≤ ((ivAdd ivK0 (ivSub (ivConst vb) ivK0)).lo + (ivAdd ivK0 (ivSub (ivConst vb) ivK0)).hi) / 2 ∧
        ((ivAdd ivK0 (ivSub (ivConst vb) ivK0)).lo + (ivAdd ivK0 (ivSub (ivConst vb) ivK0)).hi) / 2 ≤ 16 * SCALE →
      Delta1 ((va : ℝ) / (SCALE : ℝ)) / (-Delta1 ((xc : ℝ) / (SCALE : ℝ))) < 22 / 10 ∧
      (-Delta1 ((vb : ℝ) / (SCALE : ℝ))) /
          (((vb : ℝ) / (SCALE : ℝ) - kappa0) * Real.sin ((vb : ℝ) / (SCALE : ℝ) - kappa0)) <
        (-Delta1 ((xc : ℝ) / (SCALE : ℝ))) /
          (((xc : ℝ) / (SCALE : ℝ) - kappa0) * Real.sin ((xc : ℝ) / (SCALE : ℝ) - kappa0)) := by
    intro va vb xc hva hvb hxc hdpos hrat hden_c hden_b hphi hbd1 hbd2 hbd3 hbd4
    have h1 := ivDiv_mem (ivDelta1_mem (ivConst_mem va) (by dsimp [ivConst]; omega))
      (ivNeg_mem (ivDelta1_mem (ivConst_mem xc) (by dsimp [ivConst]; omega))) (Or.inl hdpos)
    have hrat_r : Delta1 ((va : ℝ) / (SCALE : ℝ)) / (-Delta1 ((xc : ℝ) / (SCALE : ℝ))) < 22 / 10 := by
      have hlt : ((ivDiv (ivDelta1 (ivConst va)) (ivNeg (ivDelta1 (ivConst xc)))).hi : ℝ) / (SCALE : ℝ) <
          (22000000000 : ℝ) / (SCALE : ℝ) :=
        div_lt_div_of_pos_right (by exact_mod_cast hrat) scale_pos_real
      norm_num at hlt; linarith [h1.2]
    have hyc : Iv.Mem ((xc : ℝ) / (SCALE : ℝ) - kappa0) (ivSub (ivConst xc) ivK0) :=
      ivSub_mem (ivConst_mem xc) kappa0_mem_ivK0
    have hyb : Iv.Mem ((vb : ℝ) / (SCALE : ℝ) - kappa0) (ivSub (ivConst vb) ivK0) :=
      ivSub_mem (ivConst_mem vb) kappa0_mem_ivK0
    have hpc : Iv.Mem ((-Delta1 ((xc : ℝ) / (SCALE : ℝ))) /
          (((xc : ℝ) / (SCALE : ℝ) - kappa0) * Real.sin ((xc : ℝ) / (SCALE : ℝ) - kappa0)))
        (ivPhi (ivSub (ivConst xc) ivK0)) := by
      dsimp [ivPhi]
      have heq : kappa0 + ((xc : ℝ) / (SCALE : ℝ) - kappa0) = (xc : ℝ) / (SCALE : ℝ) := by ring
      have hnum : Iv.Mem (-Delta1 ((xc : ℝ) / (SCALE : ℝ)))
          (ivNeg (ivDelta1 (ivAdd ivK0 (ivSub (ivConst xc) ivK0)))) := by
        rw [← heq]
        exact ivNeg_mem (ivDelta1_mem (ivAdd_mem kappa0_mem_ivK0 hyc) hbd3)
      exact ivDiv_mem hnum (ivMul_mem hyc (ivSinCos_mem hyc hbd1).1) (Or.inl hden_c)
    have hpb : Iv.Mem ((-Delta1 ((vb : ℝ) / (SCALE : ℝ))) /
          (((vb : ℝ) / (SCALE : ℝ) - kappa0) * Real.sin ((vb : ℝ) / (SCALE : ℝ) - kappa0)))
        (ivPhi (ivSub (ivConst vb) ivK0)) := by
      dsimp [ivPhi]
      have heq : kappa0 + ((vb : ℝ) / (SCALE : ℝ) - kappa0) = (vb : ℝ) / (SCALE : ℝ) := by ring
      have hnum : Iv.Mem (-Delta1 ((vb : ℝ) / (SCALE : ℝ)))
          (ivNeg (ivDelta1 (ivAdd ivK0 (ivSub (ivConst vb) ivK0)))) := by
        rw [← heq]
        exact ivNeg_mem (ivDelta1_mem (ivAdd_mem kappa0_mem_ivK0 hyb) hbd4)
      exact ivDiv_mem hnum (ivMul_mem hyb (ivSinCos_mem hyb hbd2).1) (Or.inr hden_b)
    have hdiff := pos_of_iv_lo_pos (ivSub_mem hpc hpb) hphi
    exact ⟨hrat_r, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := hstep 106100000000 107000000000 75350000000 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
    norm_num at h ⊢; exact h
  · have h := hstep 107000000000 107390000000 75940000000 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
    norm_num at h ⊢; exact h
  · have h := hstep 107390000000 107600000000 76190000000 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
    norm_num at h ⊢; exact h
  · have h := hstep 107600000000 107700000000 76300000000 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
    norm_num at h ⊢; exact h
  · have hdpos : 0 < (ivNeg (ivDelta1 (ivAdd ivK0 ivPI))).lo := by decide +kernel
    have hrat : (ivDiv (ivDelta1 (ivConst 107700000000)) (ivNeg (ivDelta1 (ivAdd ivK0 ivPI)))).hi < 22000000000 := by
      decide +kernel
    have h1 := ivDiv_mem (ivDelta1_mem (ivConst_mem 107700000000) (by decide))
      (ivNeg_mem (ivDelta1_mem (ivAdd_mem kappa0_mem_ivK0 pi_mem_ivPI) (by decide))) (Or.inl hdpos)
    have hlt : ((ivDiv (ivDelta1 (ivConst 107700000000)) (ivNeg (ivDelta1 (ivAdd ivK0 ivPI)))).hi : ℝ) / (SCALE : ℝ) <
        (22000000000 : ℝ) / (SCALE : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hrat) scale_pos_real
    have h2 := h1.2
    norm_num at hlt h2 ⊢
    linarith

end

end FollowerLoadColumn
