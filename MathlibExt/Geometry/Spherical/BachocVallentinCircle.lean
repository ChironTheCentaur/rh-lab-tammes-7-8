/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/

module

public import MathlibExt.Geometry.Spherical.BachocVallentin
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-point positivity on `S³` from a decomposition down to the circle

Positivity of the Bachoc–Vallentin kernels on `S³` is usually derived from the addition theorem
for Legendre polynomials on `S²`. This file reduces it further, to the circle, where it is a
square: for complex numbers `ζ_y` and real weights `g_y`,
`∑_{y,z} g_y g_z Re((ζ_y conj ζ_z)^j) = |∑_y g_y ζ_y^j|² ≥ 0` (`sum_re_pow_nonneg`).

Fix a unit vector `e` in a real inner product space of dimension `4` and complete it to an
orthonormal basis `e, b₁, b₂, b₃`. A vector `y` then has coordinates `u = ⟪e,y⟫`,
`α = ⟪b₁,y⟫` and `ζ = ⟪b₂,y⟫ + i⟪b₃,y⟫`, and `⟪y,z⟫ = u u' + α α' + Re(ζ conj ζ')`. A kernel
`K(u,v,t)` has a *circle decomposition* (`CircleDecomposition`) if on the unit sphere
`K(u, v, uv + αβ + Re(ζ conj ξ)) = ∑_m c_m f_m(u,α) f_m(v,β) Re((ζ conj ξ)^{j_m})` with
`c_m ≥ 0`. Such a kernel satisfies `∑_{y,z ∈ C} K(⟪e,y⟫, ⟪e,z⟫, ⟪y,z⟫) ≥ 0` for every finite set
`C` of unit vectors and every unit `e` (`sum_kernel_nonneg_of_circleDecomposition`), hence:

* `threePointPositive_of_circleDecomposition`: `K` is three-point positive (take `e = x`);
* `twoPointPositive_of_circleDecomposition`: if `K(u,v,t) = G(t)`, then `G` is two-point
  positive (take any unit `e`).

For a Bachoc–Vallentin block `w(u) w(v) Q_k(u,v,t)` the decomposition is the addition theorem
for Legendre polynomials on `S²` written in solid form, a polynomial identity for each `k`; for
Delsarte's `P_k(t) = U_k(t)/(k+1)` it is the addition theorem on `S³`. Those identities are
certificates for later files; no addition theorem is assumed here.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace ComplexConjugate
open Finset

noncomputable section

namespace MathlibExt.Geometry.BachocVallentin

/-- **The circle base.** `∑_{y,z ∈ C} g_y g_z Re((ζ_y conj ζ_z)^j) = |∑ g_y ζ_y^j|² ≥ 0`. -/
theorem sum_re_pow_nonneg {ι : Type*} (C : Finset ι) (g : ι → ℝ) (ζ : ι → ℂ) (j : ℕ) :
    0 ≤ ∑ y ∈ C, ∑ z ∈ C, g y * g z * ((ζ y * conj (ζ z)) ^ j).re := by
  set S : ℂ := ∑ y ∈ C, (g y : ℂ) * ζ y ^ j
  have hS : S * conj S = ∑ y ∈ C, ∑ z ∈ C, ((g y * g z : ℝ) : ℂ) * (ζ y * conj (ζ z)) ^ j := by
    simp only [S, map_sum, map_mul, Complex.conj_ofReal, map_pow, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    push_cast
    ring
  have h0 : 0 ≤ (S * conj S).re := by
    rw [Complex.mul_conj]; simp [Complex.normSq_nonneg]
  rw [hS, Complex.re_sum] at h0
  simpa only [Complex.re_sum, Complex.re_ofReal_mul] using h0

/-- **Circle decomposition** of a kernel `K(u,v,t)` on `S³`: on the unit sphere, in coordinates
`(u, α, ζ) ∈ ℝ × ℝ × ℂ` with `u² + α² + |ζ|² = 1`, `K(u, v, uv + αβ + Re(ζ conj ξ))` is a
nonnegative combination of `f_m(u,α) f_m(v,β) Re((ζ conj ξ)^{j_m})`. -/
def CircleDecomposition (K : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ (M : ℕ) (c : Fin M → ℝ) (f : Fin M → ℝ → ℝ → ℝ) (j : Fin M → ℕ), (∀ m, 0 ≤ c m) ∧
    ∀ (u v α β : ℝ) (ζ ξ : ℂ), u ^ 2 + α ^ 2 + Complex.normSq ζ = 1 →
      v ^ 2 + β ^ 2 + Complex.normSq ξ = 1 →
      K u v (u * v + α * β + (ζ * conj ξ).re) =
        ∑ m, c m * (f m u α * f m v β) * ((ζ * conj ξ) ^ j m).re

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A unit vector is the first vector of some orthonormal basis indexed by `Fin 4`, in
dimension `4`. -/
theorem exists_orthonormalBasis_fin4 (hE : Module.finrank ℝ E = 4) {e : E} (he : ‖e‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 4) ℝ E, b 0 = e := by
  have hon : Orthonormal ℝ (({0} : Set (Fin 4)).domRestrict (fun _ => e)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have : i = j := Subsingleton.elim i j
    subst this
    change ⟪e, e⟫ = _
    rw [real_inner_self_eq_norm_sq, he]
    simp
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simpa using hE) hon
  exact ⟨b, hb 0 rfl⟩

/-- **The reduction to the circle.** A kernel with a circle decomposition has
`∑_{y,z ∈ C} K(⟪e,y⟫, ⟪e,z⟫, ⟪y,z⟫) ≥ 0` for every unit `e` and every finite set `C` of unit
vectors in a real inner product space of dimension `4`. -/
theorem sum_kernel_nonneg_of_circleDecomposition (hE : Module.finrank ℝ E = 4)
    {K : ℝ → ℝ → ℝ → ℝ} (hK : CircleDecomposition K) {e : E} (he : ‖e‖ = 1) (C : Finset E)
    (hC : ∀ x ∈ C, ‖x‖ = 1) : 0 ≤ ∑ y ∈ C, ∑ z ∈ C, K ⟪e, y⟫ ⟪e, z⟫ ⟪y, z⟫ := by
  obtain ⟨M, c, f, j, hc, hdec⟩ := hK
  obtain ⟨b, hb0⟩ := exists_orthonormalBasis_fin4 hE he
  -- coordinates
  let α : E → ℝ := fun y => ⟪b 1, y⟫
  let ζ : E → ℂ := fun y => ⟨⟪b 2, y⟫, ⟪b 3, y⟫⟩
  have hinner : ∀ y z : E, ⟪y, z⟫ = ⟪e, y⟫ * ⟪e, z⟫ + α y * α z + (ζ y * conj (ζ z)).re := by
    intro y z
    rw [← b.sum_inner_mul_inner y z, Fin.sum_univ_four, hb0]
    simp only [α, ζ, Complex.mul_re, Complex.conj_re, Complex.conj_im, real_inner_comm y]
    ring
  have hnorm : ∀ y ∈ C, ⟪e, y⟫ ^ 2 + α y ^ 2 + Complex.normSq (ζ y) = 1 := by
    intro y hy
    have h1 : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hC y hy]; norm_num
    rw [hinner y y, Complex.mul_conj] at h1
    simp only [Complex.ofReal_re] at h1
    linarith
  have hterm : ∀ y ∈ C, ∀ z ∈ C, K ⟪e, y⟫ ⟪e, z⟫ ⟪y, z⟫ =
      ∑ m, c m * (f m ⟪e, y⟫ (α y) * f m ⟪e, z⟫ (α z)) * ((ζ y * conj (ζ z)) ^ j m).re := by
    intro y hy z hz
    rw [hinner y z]
    exact hdec _ _ _ _ _ _ (hnorm y hy) (hnorm z hz)
  rw [Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun z hz => hterm y hy z hz]
  have hswap : ∑ y ∈ C, ∑ z ∈ C,
      ∑ m, c m * (f m ⟪e, y⟫ (α y) * f m ⟪e, z⟫ (α z)) * ((ζ y * conj (ζ z)) ^ j m).re =
      ∑ m, c m * ∑ y ∈ C, ∑ z ∈ C,
        f m ⟪e, y⟫ (α y) * f m ⟪e, z⟫ (α z) * ((ζ y * conj (ζ z)) ^ j m).re := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun y _ => Finset.sum_comm (s := C) (t := Finset.univ),
      Finset.sum_comm (s := C) (t := Finset.univ)]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => by ring
  rw [hswap]
  exact Finset.sum_nonneg fun m _ =>
    mul_nonneg (hc m) (sum_re_pow_nonneg C (fun y => f m ⟪e, y⟫ (α y)) ζ (j m))

/-- **Three-point positivity on `S³` from a circle decomposition.** -/
theorem threePointPositive_of_circleDecomposition (hE : Module.finrank ℝ E = 4)
    {K : ℝ → ℝ → ℝ → ℝ} (hK : CircleDecomposition K) : ThreePointPositive E K := by
  intro C hC
  exact Finset.sum_nonneg fun x hx =>
    sum_kernel_nonneg_of_circleDecomposition hE hK (hC x hx) C hC

/-- **Two-point positivity on `S³` from a circle decomposition** of `(u,v,t) ↦ G(t)`. -/
theorem twoPointPositive_of_circleDecomposition (hE : Module.finrank ℝ E = 4)
    {G : ℝ → ℝ} (hG : CircleDecomposition (fun _ _ t => G t)) : TwoPointPositive E G := by
  intro C hC
  have hpos : 0 < Module.finrank ℝ E := by omega
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 := by
    have : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨‖v‖⁻¹ • v, ?_⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  exact sum_kernel_nonneg_of_circleDecomposition hE hG he C hC

/-- Circle decompositions are closed under addition. -/
theorem CircleDecomposition.add {K K' : ℝ → ℝ → ℝ → ℝ} (h : CircleDecomposition K)
    (h' : CircleDecomposition K') : CircleDecomposition (fun u v t => K u v t + K' u v t) := by
  obtain ⟨M, c, f, j, hc, hd⟩ := h
  obtain ⟨M', c', f', j', hc', hd'⟩ := h'
  refine ⟨M + M', Fin.append c c', Fin.append f f', Fin.append j j', ?_, ?_⟩
  · intro m
    refine Fin.addCases (fun i => ?_) (fun i => ?_) m
    · simpa using hc i
    · simpa using hc' i
  · intro u v α β ζ ξ hu hv
    dsimp only
    rw [hd u v α β ζ ξ hu hv, hd' u v α β ζ ξ hu hv, Fin.sum_univ_add]
    simp

/-- Circle decompositions are closed under nonnegative scaling. -/
theorem CircleDecomposition.smul {K : ℝ → ℝ → ℝ → ℝ} (h : CircleDecomposition K) {a : ℝ}
    (ha : 0 ≤ a) : CircleDecomposition (fun u v t => a * K u v t) := by
  obtain ⟨M, c, f, j, hc, hd⟩ := h
  refine ⟨M, fun m => a * c m, f, j, fun m => mul_nonneg ha (hc m), ?_⟩
  intro u v α β ζ ξ hu hv
  dsimp only
  rw [hd u v α β ζ ξ hu hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- Multiplying a decomposable kernel by `w(u) w(v)` keeps it decomposable (Bachoc–Vallentin's
`p_i(u) p_j(v) Q_k(u,v,t)`, after diagonalising the positive semidefinite `F_k`). -/
theorem CircleDecomposition.mul_outer {K : ℝ → ℝ → ℝ → ℝ} (h : CircleDecomposition K)
    (w : ℝ → ℝ) : CircleDecomposition (fun u v t => w u * w v * K u v t) := by
  obtain ⟨M, c, f, j, hc, hd⟩ := h
  refine ⟨M, c, fun m u α => w u * f m u α, j, hc, ?_⟩
  intro u v α β ζ ξ hu hv
  dsimp only
  rw [hd u v α β ζ ξ hu hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

/-! ### The circle kernels in real coordinates -/

/-- The homogeneous Chebyshev kernel: `chebKernel j a b = Re(ω^j)` whenever `a = Re ω` and
`b = |ω|²` (`re_pow_eq_chebKernel`); on unit vectors it is `T_j(cos θ)`. -/
def chebKernel : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, a, _ => a
  | (n + 2), a, b => 2 * a * chebKernel (n + 1) a b - b * chebKernel n a b

@[simp] theorem chebKernel_zero (a b : ℝ) : chebKernel 0 a b = 1 := rfl
@[simp] theorem chebKernel_one (a b : ℝ) : chebKernel 1 a b = a := rfl
theorem chebKernel_add_two (n : ℕ) (a b : ℝ) :
    chebKernel (n + 2) a b = 2 * a * chebKernel (n + 1) a b - b * chebKernel n a b := rfl

/-- `Re(ω^n)` is the Chebyshev kernel in `Re ω` and `|ω|²`. -/
theorem re_pow_eq_chebKernel (ω : ℂ) : ∀ n : ℕ, (ω ^ n).re = chebKernel n ω.re (Complex.normSq ω)
  | 0 => by simp
  | 1 => by simp
  | (n + 2) => by
    have key : ω ^ 2 = ((2 * ω.re : ℝ) : ℂ) * ω - ((Complex.normSq ω : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [sq, Complex.normSq_apply] <;> ring
    have h : ω ^ (n + 2) =
        ((2 * ω.re : ℝ) : ℂ) * ω ^ (n + 1) - ((Complex.normSq ω : ℝ) : ℂ) * ω ^ n := by
      rw [pow_add, key]; ring
    rw [h, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      re_pow_eq_chebKernel ω (n + 1), re_pow_eq_chebKernel ω n, chebKernel_add_two]

/-- **Circle decompositions from a real identity.** It suffices to check the decomposition in
the real coordinates `a = Re(ζ conj ξ)`, `P = |ζ|²`, `Q = |ξ|²`, with `Re((ζ conj ξ)^j)` written
as `chebKernel j a (P Q)`. For polynomial kernels this is a polynomial identity (`ring`). -/
theorem circleDecomposition_of_cheb {K : ℝ → ℝ → ℝ → ℝ} (M : ℕ) (c : Fin M → ℝ)
    (f : Fin M → ℝ → ℝ → ℝ) (j : Fin M → ℕ) (hc : ∀ m, 0 ≤ c m)
    (h : ∀ u v α β a P Q : ℝ, u ^ 2 + α ^ 2 + P = 1 → v ^ 2 + β ^ 2 + Q = 1 →
      K u v (u * v + α * β + a) = ∑ m, c m * (f m u α * f m v β) * chebKernel (j m) a (P * Q)) :
    CircleDecomposition K := by
  refine ⟨M, c, f, j, hc, fun u v α β ζ ξ hu hv => ?_⟩
  rw [h u v α β (ζ * conj ξ).re (Complex.normSq ζ) (Complex.normSq ξ) hu hv]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [re_pow_eq_chebKernel, Complex.normSq_mul, Complex.normSq_conj]

/-! ### Certificates with the positivity built in -/

/-- The average of `K` over the six relabellings of the triple (Bachoc–Vallentin's `S_k` from
`Y_k`). -/
def sym3 (K : ℝ → ℝ → ℝ → ℝ) (u v t : ℝ) : ℝ :=
  (K u v t + K u t v + K v u t + K v t u + K t u v + K t v u) / 6

/-- **Bachoc–Vallentin certificate on `S³` with circle decompositions.** As
`BachocVallentinCert`, with `G` given by a circle decomposition of `(u,v,t) ↦ G(t)` and the
three-point function given as `sym3 K` for a kernel `K` with a circle decomposition (in
Bachoc–Vallentin's notation `K = ∑_k ⟨F_k, Y_k⟩` and `sym3 K = ∑_k ⟨F_k, S_k⟩`). What remains to
check is polynomial identities and polynomial inequalities on `[-1, s]` and on
`TripleDomain s`. -/
def BachocVallentinCircleCert (s : ℝ) (U : ℕ) : Prop :=
  ∃ (G : ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (b₁₁ b₁₂ b₂₂ : ℝ),
    CircleDecomposition (fun _ _ t => G t) ∧ CircleDecomposition K ∧
    0 ≤ b₁₁ ∧ 0 ≤ b₂₂ ∧ b₁₂ ^ 2 ≤ b₁₁ * b₂₂ ∧
    (∀ u, -1 ≤ u → u ≤ s →
      G u + 2 * b₁₂ + b₂₂ + (sym3 K 1 u u + sym3 K u 1 u + sym3 K u u 1) ≤ -1) ∧
    (∀ u v t, TripleDomain s u v t → b₂₂ + sym3 K u v t ≤ 0) ∧
    1 + G 1 + b₁₁ + sym3 K 1 1 1 < U + 1

/-- A circle certificate is a Bachoc–Vallentin certificate in every real inner product space of
dimension `4`. -/
theorem BachocVallentinCircleCert.cert (hE : Module.finrank ℝ E = 4) {s : ℝ} {U : ℕ}
    (h : BachocVallentinCircleCert s U) : BachocVallentinCert E s U := by
  obtain ⟨G, K, b₁₁, b₁₂, b₂₂, hG, hK, rest⟩ := h
  exact ⟨G, sym3 K, b₁₁, b₁₂, b₂₂, twoPointPositive_of_circleDecomposition hE hG,
    (threePointPositive_of_circleDecomposition hE hK).symmetrize, rest⟩

/-- **Spherical-code bound on `S³` from a circle certificate.** -/
theorem sphericalCodeBound_of_circleCert (hE : Module.finrank ℝ E = 4) {s : ℝ} {U : ℕ}
    (h : BachocVallentinCircleCert s U) : SphericalCodeBound E s U :=
  sphericalCodeBound_of_bachocVallentinCert (h.cert hE)

end MathlibExt.Geometry.BachocVallentin
