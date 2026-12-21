/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Bachoc–Vallentin three-point bound for spherical codes

Source: C. Bachoc and F. Vallentin, *New upper bounds for kissing numbers from semidefinite
programming*, J. Amer. Math. Soc. 21 (2008), 909–924, DOI 10.1090/S0894-0347-07-00589-9,
Theorem 4.1 (stated there for `s = 1/2`; the proof is the same for any `s`).

Let `C` be a finite set of unit vectors in a real inner product space whose distinct members
have inner product at most `s`. The bound combines

* a *two-point* function `G` with `∑_{x,y ∈ C} G(x·y) ≥ 0` for every such `C`
  (`TwoPointPositive`; Delsarte's Gegenbauer positivity),
* a *three-point* function `F` with `∑_{x,y,z ∈ C} F(x·y, x·z, y·z) ≥ 0` for every such `C`
  (`ThreePointPositive`; Bachoc–Vallentin's positivity of the matrices `S_k`), and
* a positive semidefinite `2 × 2` matrix `B = (b₁₁ b₁₂; b₁₂ b₂₂)`,

and reads: if `G(u) + 2b₁₂ + b₂₂ + F(1,u,u) + F(u,1,u) + F(u,u,1) ≤ -1` for `u ∈ [-1, s]` and
`b₂₂ + F(u,v,t) ≤ 0` on the triples `(u,v,t)` that three distinct points of such a code can have
(`TripleDomain`), then `|C| ≤ 1 + G(1) + b₁₁ + F(1,1,1)` (`card_le_of_bachocVallentin`).

For Bachoc–Vallentin's own `F = ∑_k ⟨F_k, S_k⟩` the value `F(1,1,1)` is `⟨F_0, J⟩`, and for
`G = ∑_{k ≥ 1} a_k P_k` it is `∑ a_k`, so the conclusion is their objective
`1 + ∑ a_k + b₁₁ + ⟨F_0, J⟩`. Here `F` need not be symmetric: the three ways in which an ordered
triple of a code can have exactly two equal entries are listed separately.

The positivity of the concrete Bachoc–Vallentin kernels is not proved in this file; it enters
through `TwoPointPositive` and `ThreePointPositive`, which `BachocVallentinCert` bundles with the
inequalities. `sphericalCodeBound_of_bachocVallentinCert` turns a certificate into a bound for
every (possibly infinite) code.

* `gram_det_nonneg`: three unit vectors have `1 + 2uvt - u² - v² - t² ≥ 0`.
* `ThreePointPositive.swap₁₂`, `ThreePointPositive.swap₂₃`, `ThreePointPositive.symmetrize`:
  three-point positivity is invariant under relabelling the triple.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset

noncomputable section

namespace MathlibExt.Geometry.BachocVallentin

section Defs

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Two-point positivity.** `∑_{x,y ∈ C} G(⟪x,y⟫) ≥ 0` for every finite set `C` of unit
vectors. -/
def TwoPointPositive (G : ℝ → ℝ) : Prop :=
  ∀ C : Finset E, (∀ x ∈ C, ‖x‖ = 1) → 0 ≤ ∑ x ∈ C, ∑ y ∈ C, G ⟪x, y⟫

/-- **Three-point positivity.** `∑_{x,y,z ∈ C} F(⟪x,y⟫, ⟪x,z⟫, ⟪y,z⟫) ≥ 0` for every finite set
`C` of unit vectors. -/
def ThreePointPositive (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ C : Finset E, (∀ x ∈ C, ‖x‖ = 1) →
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, F ⟪x, y⟫ ⟪x, z⟫ ⟪y, z⟫

/-- **Spherical-code bound.** Every set of unit vectors whose pairwise inner products are at most
`s` has at most `U` elements. For `E = ℝ⁴` this is `NearTangencyShells.SphericalCodeBound4`. -/
def SphericalCodeBound (s : ℝ) (U : ℕ) : Prop :=
  ∀ S : Set E, (∀ u ∈ S, ‖u‖ = 1) → S.Pairwise (fun u v => ⟪u, v⟫ ≤ s) → S.encard ≤ U

end Defs

/-- The inner products `(u, v, t) = (⟪x,y⟫, ⟪x,z⟫, ⟪y,z⟫)` that three distinct points of a
spherical code with maximal inner product `s` can have: each lies in `[-1, s]` and the Gram
determinant `1 + 2uvt - u² - v² - t²` is nonnegative. -/
def TripleDomain (s u v t : ℝ) : Prop :=
  -1 ≤ u ∧ u ≤ s ∧ -1 ≤ v ∧ v ≤ s ∧ -1 ≤ t ∧ t ≤ s ∧
    0 ≤ 1 + 2 * u * v * t - u ^ 2 - v ^ 2 - t ^ 2

/-- **Bachoc–Vallentin certificate** for the spherical-code bound `A(E, s) ≤ U`: a two-point
function `G`, a three-point function `F`, and a positive semidefinite `2 × 2` matrix
`(b₁₁ b₁₂; b₁₂ b₂₂)`, with the positivity properties, the pair and triple inequalities of
Bachoc–Vallentin Theorem 4.1, and objective `1 + G(1) + b₁₁ + F(1,1,1) < U + 1`. -/
def BachocVallentinCert (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s : ℝ)
    (U : ℕ) : Prop :=
  ∃ (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ) (b₁₁ b₁₂ b₂₂ : ℝ),
    TwoPointPositive E G ∧ ThreePointPositive E F ∧
    0 ≤ b₁₁ ∧ 0 ≤ b₂₂ ∧ b₁₂ ^ 2 ≤ b₁₁ * b₂₂ ∧
    (∀ u, -1 ≤ u → u ≤ s → G u + 2 * b₁₂ + b₂₂ + (F 1 u u + F u 1 u + F u u 1) ≤ -1) ∧
    (∀ u v t, TripleDomain s u v t → b₂₂ + F u v t ≤ 0) ∧
    1 + G 1 + b₁₁ + F 1 1 1 < U + 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A positive semidefinite `2 × 2` matrix gives a nonnegative quadratic form. -/
theorem quad_nonneg_of_psd {b₁₁ b₁₂ b₂₂ : ℝ} (h₁₁ : 0 ≤ b₁₁) (h₂₂ : 0 ≤ b₂₂)
    (hdet : b₁₂ ^ 2 ≤ b₁₁ * b₂₂) (m : ℝ) : 0 ≤ b₁₁ + 2 * b₁₂ * m + b₂₂ * m ^ 2 := by
  rcases h₂₂.lt_or_eq with h | h
  · have key : b₂₂ * (b₁₁ + 2 * b₁₂ * m + b₂₂ * m ^ 2) =
        (b₂₂ * m + b₁₂) ^ 2 + (b₁₁ * b₂₂ - b₁₂ ^ 2) := by ring
    have : 0 ≤ b₂₂ * (b₁₁ + 2 * b₁₂ * m + b₂₂ * m ^ 2) := by
      rw [key]; nlinarith [sq_nonneg (b₂₂ * m + b₁₂)]
    by_contra hq
    push Not at hq
    linarith [mul_neg_of_pos_of_neg h hq]
  · subst h
    have : b₁₂ = 0 := by nlinarith [sq_nonneg b₁₂]
    subst this
    simpa using h₁₁

/-- Inner products of unit vectors are at least `-1`. -/
theorem neg_one_le_inner {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : -1 ≤ ⟪x, y⟫ := by
  have := abs_real_inner_le_norm x y
  rw [hx, hy, one_mul] at this
  linarith [neg_abs_le ⟪x, y⟫]

/-- **The Gram determinant of three unit vectors is nonnegative.** With `u = ⟪x,y⟫`,
`v = ⟪x,z⟫`, `t = ⟪y,z⟫`: Cauchy–Schwarz for `y - u x` and `z - v x`. -/
theorem gram_det_nonneg {x y z : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    0 ≤ 1 + 2 * ⟪x, y⟫ * ⟪x, z⟫ * ⟪y, z⟫ - ⟪x, y⟫ ^ 2 - ⟪x, z⟫ ^ 2 - ⟪y, z⟫ ^ 2 := by
  have cs := real_inner_mul_inner_self_le (y - ⟪x, y⟫ • x) (z - ⟪x, z⟫ • x)
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have hyy : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have hzz : ⟪z, z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hxx, hyy, hzz, real_inner_comm x y, real_inner_comm x z] at cs
  nlinarith [cs]

/-- Three distinct points of a code with maximal inner product `s` have their inner products in
`TripleDomain s`. -/
theorem tripleDomain_of_mem {s : ℝ} {x y z : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : ⟪x, y⟫ ≤ s) (hxz : ⟪x, z⟫ ≤ s) (hyz : ⟪y, z⟫ ≤ s) :
    TripleDomain s ⟪x, y⟫ ⟪x, z⟫ ⟪y, z⟫ :=
  ⟨neg_one_le_inner hx hy, hxy, neg_one_le_inner hx hz, hxz, neg_one_le_inner hy hz, hyz,
    gram_det_nonneg hx hy hz⟩

/-- The sum over `x, y ∈ C` of `G ⟪x,y⟫` at a fixed `x ∈ C`, with the diagonal split off. -/
private theorem sum_two_split (C : Finset E) [DecidableEq E] {x : E} (hx : x ∈ C)
    (hxx : ⟪x, x⟫ = 1) (G : ℝ → ℝ) :
    ∑ y ∈ C, G ⟪x, y⟫ = G 1 + ∑ y ∈ C.erase x, G ⟪x, y⟫ := by
  rw [← Finset.add_sum_erase C (fun y => G ⟪x, y⟫) hx, hxx]

/-- The sum over `y, z ∈ C` of `F(⟪x,y⟫, ⟪x,z⟫, ⟪y,z⟫)` at a fixed `x ∈ C`, split by which of
`x, y, z` coincide. -/
private theorem sum_three_split (C : Finset E) [DecidableEq E] {x : E} (hx : x ∈ C)
    (hC : ∀ x ∈ C, ‖x‖ = 1) (F : ℝ → ℝ → ℝ → ℝ) :
    ∑ y ∈ C, ∑ z ∈ C, F ⟪x, y⟫ ⟪x, z⟫ ⟪y, z⟫ =
      F 1 1 1 + ∑ y ∈ C.erase x, (F 1 ⟪x, y⟫ ⟪x, y⟫ + F ⟪x, y⟫ 1 ⟪x, y⟫ + F ⟪x, y⟫ ⟪x, y⟫ 1)
        + ∑ y ∈ C.erase x, ∑ z ∈ (C.erase x).erase y, F ⟪x, y⟫ ⟪x, z⟫ ⟪y, z⟫ := by
  have hone : ∀ w ∈ C, ⟪w, w⟫ = 1 := fun w hw => by
    rw [real_inner_self_eq_norm_sq, hC w hw]; norm_num
  have hxx := hone x hx
  -- split the outer sum at `y = x`
  rw [← Finset.add_sum_erase C (fun y => ∑ z ∈ C, F ⟪x, y⟫ ⟪x, z⟫ ⟪y, z⟫) hx]
  simp only [hxx]
  -- the `y = x` slice
  rw [← Finset.add_sum_erase C (fun z => F 1 ⟪x, z⟫ ⟪x, z⟫) hx]
  simp only [hxx]
  -- the slices `y ≠ x`
  have hslice : ∀ y ∈ C.erase x, ∑ z ∈ C, F ⟪x, y⟫ ⟪x, z⟫ ⟪y, z⟫ =
      F ⟪x, y⟫ 1 ⟪x, y⟫ + F ⟪x, y⟫ ⟪x, y⟫ 1 +
        ∑ z ∈ (C.erase x).erase y, F ⟪x, y⟫ ⟪x, z⟫ ⟪y, z⟫ := by
    intro y hy
    have hyC : y ∈ C := Finset.mem_of_mem_erase hy
    rw [← Finset.add_sum_erase C (fun z => F ⟪x, y⟫ ⟪x, z⟫ ⟪y, z⟫) hx,
      ← Finset.add_sum_erase (C.erase x) (fun z => F ⟪x, y⟫ ⟪x, z⟫ ⟪y, z⟫) hy]
    simp only [hxx, hone y hyC, real_inner_comm x y]
    ring
  rw [Finset.sum_congr rfl hslice]
  simp only [Finset.sum_add_distrib]
  ring

/-- **Bachoc–Vallentin bound for a finite code** (Theorem 4.1 of the source, any `s`). -/
theorem card_le_of_bachocVallentin (C : Finset E) (hne : C.Nonempty) (hC : ∀ x ∈ C, ‖x‖ = 1)
    {s : ℝ} (hs : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ⟪x, y⟫ ≤ s)
    (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ) (b₁₁ b₁₂ b₂₂ : ℝ)
    (hG : 0 ≤ ∑ x ∈ C, ∑ y ∈ C, G ⟪x, y⟫)
    (hF : 0 ≤ ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, F ⟪x, y⟫ ⟪x, z⟫ ⟪y, z⟫)
    (hB : ∀ m : ℝ, 0 ≤ b₁₁ + 2 * b₁₂ * m + b₂₂ * m ^ 2)
    (hpair : ∀ u, -1 ≤ u → u ≤ s → G u + 2 * b₁₂ + b₂₂ + (F 1 u u + F u 1 u + F u u 1) ≤ -1)
    (htriple : ∀ u v t, TripleDomain s u v t → b₂₂ + F u v t ≤ 0) :
    (C.card : ℝ) ≤ 1 + G 1 + b₁₁ + F 1 1 1 := by
  classical
  set n : ℝ := (C.card : ℝ) with hn
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast hne.card_pos
  have hone : ∀ w ∈ C, ⟪w, w⟫ = 1 := fun w hw => by
    rw [real_inner_self_eq_norm_sq, hC w hw]; norm_num
  -- the per-`x` bound
  have hx_bound : ∀ x ∈ C,
      ∑ y ∈ C, G ⟪x, y⟫ + ∑ y ∈ C, ∑ z ∈ C, F ⟪x, y⟫ ⟪x, z⟫ ⟪y, z⟫ ≤
        G 1 + F 1 1 1 + (n - 1) * (-1 - 2 * b₁₂ - b₂₂) + (n - 1) * (n - 2) * (-b₂₂) := by
    intro x hx
    rw [sum_two_split C hx (hone x hx), sum_three_split C hx hC]
    have hcard1 : (((C.erase x).card : ℕ) : ℝ) = n - 1 := by
      have := Finset.card_erase_add_one hx
      rw [hn, ← this]; push_cast; ring
    have hpairs : ∑ y ∈ C.erase x, G ⟪x, y⟫ +
        ∑ y ∈ C.erase x, (F 1 ⟪x, y⟫ ⟪x, y⟫ + F ⟪x, y⟫ 1 ⟪x, y⟫ + F ⟪x, y⟫ ⟪x, y⟫ 1) ≤
        (n - 1) * (-1 - 2 * b₁₂ - b₂₂) := by
      rw [← Finset.sum_add_distrib]
      calc ∑ y ∈ C.erase x, (G ⟪x, y⟫ +
              (F 1 ⟪x, y⟫ ⟪x, y⟫ + F ⟪x, y⟫ 1 ⟪x, y⟫ + F ⟪x, y⟫ ⟪x, y⟫ 1))
          ≤ ∑ _y ∈ C.erase x, (-1 - 2 * b₁₂ - b₂₂) := by
            apply Finset.sum_le_sum
            intro y hy
            have hyC := Finset.mem_of_mem_erase hy
            have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
            have := hpair _ (neg_one_le_inner (hC x hx) (hC y hyC)) (hs x hx y hyC hxy)
            linarith
        _ = (n - 1) * (-1 - 2 * b₁₂ - b₂₂) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard1]
    have htriples : ∑ y ∈ C.erase x, ∑ z ∈ (C.erase x).erase y, F ⟪x, y⟫ ⟪x, z⟫ ⟪y, z⟫ ≤
        (n - 1) * (n - 2) * (-b₂₂) := by
      calc ∑ y ∈ C.erase x, ∑ z ∈ (C.erase x).erase y, F ⟪x, y⟫ ⟪x, z⟫ ⟪y, z⟫
          ≤ ∑ y ∈ C.erase x, ∑ _z ∈ (C.erase x).erase y, (-b₂₂) := by
            apply Finset.sum_le_sum
            intro y hy
            apply Finset.sum_le_sum
            intro z hz
            have hyC := Finset.mem_of_mem_erase hy
            have hzD := Finset.mem_of_mem_erase hz
            have hzC := Finset.mem_of_mem_erase hzD
            have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
            have hxz : x ≠ z := (Finset.ne_of_mem_erase hzD).symm
            have hyz : y ≠ z := (Finset.ne_of_mem_erase hz).symm
            have := htriple _ _ _ (tripleDomain_of_mem (hC x hx) (hC y hyC) (hC z hzC)
              (hs x hx y hyC hxy) (hs x hx z hzC hxz) (hs y hyC z hzC hyz))
            linarith
        _ = ∑ _y ∈ C.erase x, (n - 2) * (-b₂₂) := by
            apply Finset.sum_congr rfl
            intro y hy
            rw [Finset.sum_const, nsmul_eq_mul]
            congr 1
            have := Finset.card_erase_add_one hy
            have h2 : ((((C.erase x).erase y).card : ℕ) : ℝ) + 1 = n - 1 := by
              rw [← hcard1, ← this]; push_cast; ring
            linarith
        _ = (n - 1) * (n - 2) * (-b₂₂) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard1]; ring
    linarith
  -- sum the per-`x` bounds
  have htotal : 0 ≤ n * (G 1 + F 1 1 1 + (n - 1) * (-1 - 2 * b₁₂ - b₂₂) +
      (n - 1) * (n - 2) * (-b₂₂)) := by
    calc (0 : ℝ) ≤ ∑ x ∈ C, ∑ y ∈ C, G ⟪x, y⟫ +
          ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, F ⟪x, y⟫ ⟪x, z⟫ ⟪y, z⟫ := by linarith
      _ = ∑ x ∈ C, (∑ y ∈ C, G ⟪x, y⟫ + ∑ y ∈ C, ∑ z ∈ C, F ⟪x, y⟫ ⟪x, z⟫ ⟪y, z⟫) := by
          rw [Finset.sum_add_distrib]
      _ ≤ ∑ _x ∈ C, (G 1 + F 1 1 1 + (n - 1) * (-1 - 2 * b₁₂ - b₂₂) +
            (n - 1) * (n - 2) * (-b₂₂)) := Finset.sum_le_sum hx_bound
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hBn : 0 ≤ n * (b₁₁ + 2 * b₁₂ * (n - 1) + b₂₂ * (n - 1) ^ 2) :=
    mul_nonneg hnpos.le (hB (n - 1))
  have key : 0 ≤ n * (1 + G 1 + b₁₁ + F 1 1 1 - n) := by nlinarith [htotal, hBn]
  by_contra hlt
  push Not at hlt
  linarith [mul_neg_of_pos_of_neg hnpos (by linarith : 1 + G 1 + b₁₁ + F 1 1 1 - n < 0)]

/-- If every finite subset of `S` has at most `U` elements then `S.encard ≤ U`. -/
theorem encard_le_of_forall_finset {α : Type*} {S : Set α} {U : ℕ}
    (h : ∀ C : Finset α, (C : Set α) ⊆ S → C.card ≤ U) : S.encard ≤ U := by
  by_contra hlt
  push Not at hlt
  have hle : ((U + 1 : ℕ) : ℕ∞) ≤ S.encard := by
    have := Order.add_one_le_of_lt hlt
    exact_mod_cast this
  obtain ⟨t, hts, htc⟩ := Set.exists_subset_encard_eq hle
  have hfin : t.Finite := Set.finite_of_encard_eq_coe htc
  have hcard := h hfin.toFinset (by simpa using hts)
  rw [hfin.encard_eq_coe_toFinset_card] at htc
  have : hfin.toFinset.card = U + 1 := by exact_mod_cast htc
  omega

/-- **Bachoc–Vallentin certificates bound spherical codes.** -/
theorem sphericalCodeBound_of_bachocVallentinCert {s : ℝ} {U : ℕ}
    (h : BachocVallentinCert E s U) : SphericalCodeBound E s U := by
  classical
  obtain ⟨G, F, b₁₁, b₁₂, b₂₂, hG, hF, h₁₁, h₂₂, hdet, hpair, htriple, hobj⟩ := h
  intro S hS hpw
  apply encard_le_of_forall_finset
  intro C hCS
  rcases C.eq_empty_or_nonempty with hC0 | hne
  · simp [hC0]
  have hC : ∀ x ∈ C, ‖x‖ = 1 := fun x hx => hS x (hCS hx)
  have hs : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ⟪x, y⟫ ≤ s := fun x hx y hy hxy =>
    hpw (hCS hx) (hCS hy) hxy
  have hb := card_le_of_bachocVallentin C hne hC hs G F b₁₁ b₁₂ b₂₂ (hG C hC) (hF C hC)
    (quad_nonneg_of_psd h₁₁ h₂₂ hdet) hpair htriple
  have : (C.card : ℝ) < U + 1 := lt_of_le_of_lt hb hobj
  have : C.card < U + 1 := by exact_mod_cast this
  omega

/-! ### Relabelling the triple -/

/-- Three-point positivity survives swapping the first two points of the triple. -/
theorem ThreePointPositive.swap₁₂ {F : ℝ → ℝ → ℝ → ℝ} (h : ThreePointPositive E F) :
    ThreePointPositive E (fun u v t => F u t v) := by
  intro C hC
  have := h C hC
  rw [Finset.sum_comm] at this
  simpa only [real_inner_comm] using this

/-- Three-point positivity survives swapping the last two points of the triple. -/
theorem ThreePointPositive.swap₂₃ {F : ℝ → ℝ → ℝ → ℝ} (h : ThreePointPositive E F) :
    ThreePointPositive E (fun u v t => F v u t) := by
  intro C hC
  have := h C hC
  have hc : ∀ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, F ⟪x, y⟫ ⟪x, z⟫ ⟪y, z⟫ =
      ∑ y ∈ C, ∑ z ∈ C, F ⟪x, z⟫ ⟪x, y⟫ ⟪z, y⟫ := fun x _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hc] at this
  simpa only [real_inner_comm] using this

/-- Three-point positivity is closed under addition. -/
theorem ThreePointPositive.add {F F' : ℝ → ℝ → ℝ → ℝ} (h : ThreePointPositive E F)
    (h' : ThreePointPositive E F') : ThreePointPositive E (fun u v t => F u v t + F' u v t) := by
  intro C hC
  simp only [Finset.sum_add_distrib]
  exact add_nonneg (h C hC) (h' C hC)

/-- Three-point positivity is closed under nonnegative scaling. -/
theorem ThreePointPositive.smul {F : ℝ → ℝ → ℝ → ℝ} (h : ThreePointPositive E F) {c : ℝ}
    (hc : 0 ≤ c) : ThreePointPositive E (fun u v t => c * F u v t) := by
  intro C hC
  simp only [← Finset.mul_sum]
  exact mul_nonneg hc (h C hC)

/-- Three-point positivity is closed under finite nonnegative combinations. -/
theorem ThreePointPositive.sum {ι : Type*} (I : Finset ι) {F : ι → ℝ → ℝ → ℝ → ℝ}
    (h : ∀ i ∈ I, ThreePointPositive E (F i)) :
    ThreePointPositive E (fun u v t => ∑ i ∈ I, F i u v t) := by
  intro C hC
  have : ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, ∑ i ∈ I, F i ⟪x, y⟫ ⟪x, z⟫ ⟪y, z⟫ =
      ∑ i ∈ I, ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, F i ⟪x, y⟫ ⟪x, z⟫ ⟪y, z⟫ := by
    simp only [Finset.sum_comm (s := I)]
  rw [this]
  exact Finset.sum_nonneg fun i hi => h i hi C hC

/-- **Symmetrization.** The average of a three-point positive function over the six
relabellings of the triple is three-point positive (Bachoc–Vallentin's `S_k` from `Y_k`). -/
theorem ThreePointPositive.symmetrize {F : ℝ → ℝ → ℝ → ℝ} (h : ThreePointPositive E F) :
    ThreePointPositive E (fun u v t =>
      (F u v t + F u t v + F v u t + F v t u + F t u v + F t v u) / 6) := by
  have h12 := h.swap₁₂
  have h23 := h.swap₂₃
  have h1223 := h12.swap₂₃
  have h2312 := h23.swap₁₂
  have h121 := h1223.swap₁₂
  have hsum := ((((h.add h12).add h23).add h1223).add h2312).add h121
  have := hsum.smul (by norm_num : (0 : ℝ) ≤ 1 / 6)
  intro C hC
  have hC' := this C hC
  convert hC' using 5 with x _ y _ z _
  ring

/-- Two-point positivity is closed under finite nonnegative combinations. -/
theorem TwoPointPositive.sum {ι : Type*} (I : Finset ι) {G : ι → ℝ → ℝ}
    (h : ∀ i ∈ I, TwoPointPositive E (G i)) :
    TwoPointPositive E (fun u => ∑ i ∈ I, G i u) := by
  intro C hC
  have : ∑ x ∈ C, ∑ y ∈ C, ∑ i ∈ I, G i ⟪x, y⟫ = ∑ i ∈ I, ∑ x ∈ C, ∑ y ∈ C, G i ⟪x, y⟫ := by
    simp only [Finset.sum_comm (s := I)]
  rw [this]
  exact Finset.sum_nonneg fun i hi => h i hi C hC

/-- Two-point positivity is closed under nonnegative scaling. -/
theorem TwoPointPositive.smul {G : ℝ → ℝ} (h : TwoPointPositive E G) {c : ℝ} (hc : 0 ≤ c) :
    TwoPointPositive E (fun u => c * G u) := by
  intro C hC
  simp only [← Finset.mul_sum]
  exact mul_nonneg hc (h C hC)

end MathlibExt.Geometry.BachocVallentin
