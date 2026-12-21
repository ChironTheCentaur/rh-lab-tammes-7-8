/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/

module

public import MathlibExt.Geometry.Spherical.BachocVallentinPolyCheck

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bachoc–Vallentin certificates on `S²`

On `S²` the stabiliser of a point is the circle itself, so the three-point kernels of
Bachoc–Vallentin are the homogeneous Chebyshev kernels
`chebR k u v t = r^k T_k((t - uv)/r)`, `r² = (1-u²)(1-v²)` (`chebKernel k (t - uv) r²`), and their
positivity is the circle base `sum_re_pow_nonneg` with no addition theorem in between.

Fix a unit vector `e` in a real inner product space of dimension `3` and complete it to an
orthonormal basis `e, b₁, b₂`. A vector `y` has coordinates `u = ⟪e,y⟫`,
`ζ = ⟪b₁,y⟫ + i⟪b₂,y⟫` and `⟪y,z⟫ = u u' + Re(ζ conj ζ')`. A kernel has a *circle decomposition
on `S²`* (`CircleDecomposition2`) if on the unit sphere
`K(u, v, uv + Re(ζ conj ξ)) = ∑_m c_m f_m(u) f_m(v) Re((ζ conj ξ)^{j_m})` with `c_m ≥ 0`.

* `sum_kernel_nonneg_of_circleDecomposition2`, `threePointPositive_of_circleDecomposition2`,
  `twoPointPositive_of_circleDecomposition2`: the positivity consequences, as on `S³`
  (`MathlibExt.Geometry.Spherical.BachocVallentinCircle`).
* `circleDecomposition2_chebR`: every `chebR k` decomposes, for every `k` (one term).
* `BachocVallentinCircleCert2 s U` ⇒ `SphericalCodeBound E s U` for `finrank ℝ E = 3`.
* `PolyCheck.BVData.circleCert2Of`: kernel-checkable data (the `BVData` of `S³`, read with
  Legendre `P_k` for `G` and `chebR k` for `K`) is a `BachocVallentinCircleCert2`. Two-point
  positivity of `G = ∑ a_k P_k` is checked as `G(t) = ∑_m ⟨GF_m, (u^i v^l)⟩ chebR m` with `GF_m`
  positive semidefinite (the addition theorem on `S²`, verified per certificate as a polynomial
  identity, not assumed).
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace ComplexConjugate
open Finset

noncomputable section

namespace MathlibExt.Geometry.BachocVallentin

/-- **Circle decomposition on `S²`** of a kernel `K(u,v,t)`: on the unit sphere, in coordinates
`(u, ζ) ∈ ℝ × ℂ` with `u² + |ζ|² = 1`, `K(u, v, uv + Re(ζ conj ξ))` is a nonnegative combination
of `f_m(u) f_m(v) Re((ζ conj ξ)^{j_m})`. -/
def CircleDecomposition2 (K : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ (M : ℕ) (c : Fin M → ℝ) (f : Fin M → ℝ → ℝ) (j : Fin M → ℕ), (∀ m, 0 ≤ c m) ∧
    ∀ (u v : ℝ) (ζ ξ : ℂ), u ^ 2 + Complex.normSq ζ = 1 → v ^ 2 + Complex.normSq ξ = 1 →
      K u v (u * v + (ζ * conj ξ).re) = ∑ m, c m * (f m u * f m v) * ((ζ * conj ξ) ^ j m).re

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A unit vector is the first vector of some orthonormal basis indexed by `Fin 3`, in
dimension `3`. -/
theorem exists_orthonormalBasis_fin3 (hE : Module.finrank ℝ E = 3) {e : E} (he : ‖e‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E, b 0 = e := by
  have hon : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ => e)) := by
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

/-- **The reduction to the circle on `S²`.** A kernel with a circle decomposition has
`∑_{y,z ∈ C} K(⟪e,y⟫, ⟪e,z⟫, ⟪y,z⟫) ≥ 0` for every unit `e` and every finite set `C` of unit
vectors in a real inner product space of dimension `3`. -/
theorem sum_kernel_nonneg_of_circleDecomposition2 (hE : Module.finrank ℝ E = 3)
    {K : ℝ → ℝ → ℝ → ℝ} (hK : CircleDecomposition2 K) {e : E} (he : ‖e‖ = 1) (C : Finset E)
    (hC : ∀ x ∈ C, ‖x‖ = 1) : 0 ≤ ∑ y ∈ C, ∑ z ∈ C, K ⟪e, y⟫ ⟪e, z⟫ ⟪y, z⟫ := by
  obtain ⟨M, c, f, j, hc, hdec⟩ := hK
  obtain ⟨b, hb0⟩ := exists_orthonormalBasis_fin3 hE he
  let ζ : E → ℂ := fun y => ⟨⟪b 1, y⟫, ⟪b 2, y⟫⟩
  have hinner : ∀ y z : E, ⟪y, z⟫ = ⟪e, y⟫ * ⟪e, z⟫ + (ζ y * conj (ζ z)).re := by
    intro y z
    rw [← b.sum_inner_mul_inner y z, Fin.sum_univ_three, hb0]
    simp only [ζ, Complex.mul_re, Complex.conj_re, Complex.conj_im, real_inner_comm y]
    ring
  have hnorm : ∀ y ∈ C, ⟪e, y⟫ ^ 2 + Complex.normSq (ζ y) = 1 := by
    intro y hy
    have h1 : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hC y hy]; norm_num
    rw [hinner y y, Complex.mul_conj] at h1
    simp only [Complex.ofReal_re] at h1
    linarith
  have hterm : ∀ y ∈ C, ∀ z ∈ C, K ⟪e, y⟫ ⟪e, z⟫ ⟪y, z⟫ =
      ∑ m, c m * (f m ⟪e, y⟫ * f m ⟪e, z⟫) * ((ζ y * conj (ζ z)) ^ j m).re := by
    intro y hy z hz
    rw [hinner y z]
    exact hdec _ _ _ _ (hnorm y hy) (hnorm z hz)
  rw [Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun z hz => hterm y hy z hz]
  have hswap : ∑ y ∈ C, ∑ z ∈ C,
      ∑ m, c m * (f m ⟪e, y⟫ * f m ⟪e, z⟫) * ((ζ y * conj (ζ z)) ^ j m).re =
      ∑ m, c m * ∑ y ∈ C, ∑ z ∈ C,
        f m ⟪e, y⟫ * f m ⟪e, z⟫ * ((ζ y * conj (ζ z)) ^ j m).re := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun y _ => Finset.sum_comm (s := C) (t := Finset.univ),
      Finset.sum_comm (s := C) (t := Finset.univ)]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => by ring
  rw [hswap]
  exact Finset.sum_nonneg fun m _ =>
    mul_nonneg (hc m) (sum_re_pow_nonneg C (fun y => f m ⟪e, y⟫) ζ (j m))

/-- **Three-point positivity on `S²` from a circle decomposition.** -/
theorem threePointPositive_of_circleDecomposition2 (hE : Module.finrank ℝ E = 3)
    {K : ℝ → ℝ → ℝ → ℝ} (hK : CircleDecomposition2 K) : ThreePointPositive E K := by
  intro C hC
  exact Finset.sum_nonneg fun x hx =>
    sum_kernel_nonneg_of_circleDecomposition2 hE hK (hC x hx) C hC

/-- **Two-point positivity on `S²` from a circle decomposition** of `(u,v,t) ↦ G(t)`. -/
theorem twoPointPositive_of_circleDecomposition2 (hE : Module.finrank ℝ E = 3)
    {G : ℝ → ℝ} (hG : CircleDecomposition2 (fun _ _ t => G t)) : TwoPointPositive E G := by
  intro C hC
  have hpos : 0 < Module.finrank ℝ E := by omega
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 := by
    have : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨‖v‖⁻¹ • v, ?_⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  exact sum_kernel_nonneg_of_circleDecomposition2 hE hG he C hC

/-- Circle decompositions on `S²` are closed under addition. -/
theorem CircleDecomposition2.add {K K' : ℝ → ℝ → ℝ → ℝ} (h : CircleDecomposition2 K)
    (h' : CircleDecomposition2 K') : CircleDecomposition2 (fun u v t => K u v t + K' u v t) := by
  obtain ⟨M, c, f, j, hc, hd⟩ := h
  obtain ⟨M', c', f', j', hc', hd'⟩ := h'
  refine ⟨M + M', Fin.append c c', Fin.append f f', Fin.append j j', ?_, ?_⟩
  · intro m
    refine Fin.addCases (fun i => ?_) (fun i => ?_) m
    · simpa using hc i
    · simpa using hc' i
  · intro u v ζ ξ hu hv
    dsimp only
    rw [hd u v ζ ξ hu hv, hd' u v ζ ξ hu hv, Fin.sum_univ_add]
    simp

/-- Circle decompositions on `S²` are closed under nonnegative scaling. -/
theorem CircleDecomposition2.smul {K : ℝ → ℝ → ℝ → ℝ} (h : CircleDecomposition2 K) {a : ℝ}
    (ha : 0 ≤ a) : CircleDecomposition2 (fun u v t => a * K u v t) := by
  obtain ⟨M, c, f, j, hc, hd⟩ := h
  refine ⟨M, fun m => a * c m, f, j, fun m => mul_nonneg ha (hc m), ?_⟩
  intro u v ζ ξ hu hv
  dsimp only
  rw [hd u v ζ ξ hu hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- Multiplying by `w(u) w(v)` keeps a circle decomposition on `S²`. -/
theorem CircleDecomposition2.mul_outer {K : ℝ → ℝ → ℝ → ℝ} (h : CircleDecomposition2 K)
    (w : ℝ → ℝ) : CircleDecomposition2 (fun u v t => w u * w v * K u v t) := by
  obtain ⟨M, c, f, j, hc, hd⟩ := h
  refine ⟨M, c, fun m u => w u * f m u, j, hc, ?_⟩
  intro u v ζ ξ hu hv
  dsimp only
  rw [hd u v ζ ξ hu hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- Circle decompositions on `S²` transfer along pointwise equality. -/
theorem CircleDecomposition2.congr {K K' : ℝ → ℝ → ℝ → ℝ} (h : CircleDecomposition2 K)
    (e : ∀ u v t, K u v t = K' u v t) : CircleDecomposition2 K' := by
  have : K = K' := funext fun u => funext fun v => funext fun t => e u v t
  exact this ▸ h

/-- The zero kernel. -/
theorem circleDecomposition2_zero : CircleDecomposition2 (fun _ _ _ => 0) :=
  ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun _ _ _ _ _ _ => by simp⟩

/-- Finite sums of decomposable kernels. -/
theorem circleDecomposition2_list_sum {ι : Type*} (L : List ι) (K : ι → ℝ → ℝ → ℝ → ℝ)
    (h : ∀ i ∈ L, CircleDecomposition2 (K i)) :
    CircleDecomposition2 (fun u v t => (L.map fun i => K i u v t).sum) := by
  induction L with
  | nil => simpa using circleDecomposition2_zero
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

/-- **The Bachoc–Vallentin kernel on `S²`**: `r^k T_k((t - uv)/r)` with `r² = (1-u²)(1-v²)`,
written as the homogeneous Chebyshev kernel (a polynomial in `u, v, t`). -/
def chebR (k : ℕ) (u v t : ℝ) : ℝ := chebKernel k (t - u * v) ((1 - u ^ 2) * (1 - v ^ 2))

/-- **Every `chebR k` has a circle decomposition on `S²`**, with one term: on the sphere it is
`Re((ζ conj ξ)^k)`. -/
theorem circleDecomposition2_chebR (k : ℕ) : CircleDecomposition2 (chebR k) := by
  refine ⟨1, fun _ => 1, fun _ _ => 1, fun _ => k, fun _ => zero_le_one, ?_⟩
  intro u v ζ ξ hu hv
  have hζ : 1 - u ^ 2 = Complex.normSq ζ := by linarith
  have hξ : 1 - v ^ 2 = Complex.normSq ξ := by linarith
  simp only [chebR, Fin.sum_univ_one, one_mul, mul_one, add_sub_cancel_left, hζ, hξ]
  rw [re_pow_eq_chebKernel, Complex.normSq_mul, Complex.normSq_conj]

/-- **Bachoc–Vallentin certificate on `S²` with circle decompositions** (as
`BachocVallentinCircleCert` on `S³`, with `CircleDecomposition2`). -/
def BachocVallentinCircleCert2 (s : ℝ) (U : ℕ) : Prop :=
  ∃ (G : ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (b₁₁ b₁₂ b₂₂ : ℝ),
    CircleDecomposition2 (fun _ _ t => G t) ∧ CircleDecomposition2 K ∧
    0 ≤ b₁₁ ∧ 0 ≤ b₂₂ ∧ b₁₂ ^ 2 ≤ b₁₁ * b₂₂ ∧
    (∀ u, -1 ≤ u → u ≤ s →
      G u + 2 * b₁₂ + b₂₂ + (sym3 K 1 u u + sym3 K u 1 u + sym3 K u u 1) ≤ -1) ∧
    (∀ u v t, TripleDomain s u v t → b₂₂ + sym3 K u v t ≤ 0) ∧
    1 + G 1 + b₁₁ + sym3 K 1 1 1 < U + 1

/-- A circle certificate on `S²` is a Bachoc–Vallentin certificate in every real inner product
space of dimension `3`. -/
theorem BachocVallentinCircleCert2.cert (hE : Module.finrank ℝ E = 3) {s : ℝ} {U : ℕ}
    (h : BachocVallentinCircleCert2 s U) : BachocVallentinCert E s U := by
  obtain ⟨G, K, b₁₁, b₁₂, b₂₂, hG, hK, rest⟩ := h
  exact ⟨G, sym3 K, b₁₁, b₁₂, b₂₂, twoPointPositive_of_circleDecomposition2 hE hG,
    (threePointPositive_of_circleDecomposition2 hE hK).symmetrize, rest⟩

/-- **Spherical-code bound on `S²` from a circle certificate.** -/
theorem sphericalCodeBound_of_circleCert2 (hE : Module.finrank ℝ E = 3) {s : ℝ} {U : ℕ}
    (h : BachocVallentinCircleCert2 s U) : SphericalCodeBound E s U :=
  sphericalCodeBound_of_bachocVallentinCert (h.cert hE)

end MathlibExt.Geometry.BachocVallentin

namespace MathlibExt.Geometry.BachocVallentin.PolyCheck

/-! ### The `S²` kernels as polynomials -/

/-- `(R_n, R_{n+1})` of `chebKernel` with arguments given as polynomials. -/
def chebRPair (τ p : P3) : ℕ → P3 × P3
  | 0 => (constP 1, τ)
  | n + 1 =>
    let q := chebRPair τ p n
    (q.2, merge (mulP (scale 2 τ) q.2) (scale (-1) (mulP p q.1)))

theorem eval_chebRPair (τ p : P3) (u v t : ℝ) : ∀ n : ℕ,
    eval (chebRPair τ p n).1 u v t = chebKernel n (eval τ u v t) (eval p u v t) ∧
    eval (chebRPair τ p n).2 u v t = chebKernel (n + 1) (eval τ u v t) (eval p u v t)
  | 0 => by simp [chebRPair]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := eval_chebRPair τ p u v t n
    refine ⟨h2, ?_⟩
    simp only [chebRPair, eval_merge, eval_mulP, eval_scale, h1, h2, chebKernel_add_two]
    push_cast; ring

/-- `chebR k` as a polynomial. -/
def chebRP (k : ℕ) : P3 := (chebRPair tauP prodP k).1

theorem eval_chebRP (k : ℕ) (u v t : ℝ) : eval (chebRP k) u v t = chebR k u v t := by
  rw [chebRP, (eval_chebRPair tauP prodP u v t k).1, chebR]
  simp [tauP, prodP, eval_merge, eval_scale, eval_mulP]
  ring_nf

/-- The Legendre polynomial `P_k(x)`, as `legendreKernel k x 1` (Bonnet's recursion). -/
def legendreP (k : ℕ) (x : ℝ) : ℝ := legendreKernel k x 1

/-- `G = ∑_k a_k P_k` (Legendre), `k = 0, 1, …`, as a polynomial in `u`. -/
def gAux2 : ℕ → List ℚ → List P3
  | _, [] => []
  | k, c :: a => scale c (legPair uP (constP 1) k).1 :: gAux2 (k + 1) a

/-- `G = ∑_k a_k P_k`. -/
noncomputable def gFun2 : ℕ → List ℚ → ℝ → ℝ
  | _, [], _ => 0
  | k, c :: a, x => c * legendreP k x + gFun2 (k + 1) a x

theorem eval_gAux2 (u v t : ℝ) : ∀ (k : ℕ) (a : List ℚ),
    ((gAux2 k a).map (eval · u v t)).sum = gFun2 k a u
  | _, [] => by simp [gAux2, gFun2]
  | k, c :: a => by
    simp only [gAux2, gFun2, List.map_cons, List.sum_cons, eval_scale, eval_gAux2 u v t (k + 1) a,
      (eval_legPair uP (constP 1) u v t k).1, eval_uP, eval_constP, legendreP]
    push_cast; ring

/-- `K = ∑_k ⟨F_k, (u^i v^j)⟩ chebR k` as a polynomial. -/
def kAux2 : ℕ → List (List (List ℚ)) → List P3
  | _, [] => []
  | k, f :: F =>
    mulP (bfP f (powsP f.length false) (powsP f.length true)) (chebRP k) :: kAux2 (k + 1) F

/-- `K = ∑_k ⟨F_k, (u^i v^j)⟩ chebR k`. -/
noncomputable def kFun2 : ℕ → List (List (List ℚ)) → ℝ → ℝ → ℝ → ℝ
  | _, [], _, _, _ => 0
  | k, f :: F, u, v, t =>
    bf f (powsR f.length u) (powsR f.length v) * chebR k u v t + kFun2 (k + 1) F u v t

theorem eval_kAux2 (u v t : ℝ) : ∀ (k : ℕ) (F : List (List (List ℚ))),
    ((kAux2 k F).map (eval · u v t)).sum = kFun2 k F u v t
  | _, [] => by simp [kAux2, kFun2]
  | k, f :: F => by
    simp only [kAux2, kFun2, List.map_cons, List.sum_cons, eval_mulP, eval_bfP,
      map_eval_powsP_false, map_eval_powsP_true, eval_chebRP, eval_kAux2 u v t (k + 1) F]

theorem circleDecomposition2_kFun2 : ∀ (k : ℕ) (F : List (List (List ℚ))),
    (∀ f ∈ F, PSDForm f) → CircleDecomposition2 (kFun2 k F)
  | k, [], _ => by
    exact circleDecomposition2_zero.congr fun u v t => by simp [kFun2]
  | k, f :: F, hF => by
    obtain ⟨D, hD, hbf⟩ := hF f (by simp)
    have hQ := circleDecomposition2_chebR k
    have h1 : CircleDecomposition2 (fun u v t => (D.map fun p =>
        (p.1 : ℝ) *
          (dotR p.2 (powsR f.length u) * dotR p.2 (powsR f.length v) * chebR k u v t)).sum) :=
      circleDecomposition2_list_sum D _ fun p hp =>
        (hQ.mul_outer (fun x => dotR p.2 (powsR f.length x))).smul (by exact_mod_cast hD p hp)
    have h2 := circleDecomposition2_kFun2 (k + 1) F (fun f' hf' => hF f' (by simp [hf']))
    refine (h1.add h2).congr fun u v t => ?_
    simp only [kFun2, hbf]
    congr 1
    rw [← List.sum_map_mul_right]
    exact congrArg List.sum (List.map_congr_left fun p _ => by ring)

namespace BVData

variable (D : BVData)

/-! ### The checks, read on `S²` -/

/-- `G = ∑ a_k P_k` as a polynomial. -/
def gP2 : P3 := sumAll (gAux2 0 D.a)
/-- `G(t) - ∑_m ⟨GF_m, (u^i v^l)⟩ chebR m`, which the certificate makes `0`. -/
def gCheckP2 : P3 := sumAll [relabS fT D.gP2, scale (-1) (sumAll (kAux2 0 D.GF))]
/-- `sym3 K` as a polynomial. -/
def symKP2 : P3 := symP (sumAll (kAux2 0 D.F))

/-- Pair identity on `S²` (as `pairP`). -/
def pairP2 : P3 :=
  sumAll [D.gP2, constP (2 * D.b₁₂ + D.b₂₂ + 1), relabS f1UU D.symKP2, relabS fU1U D.symKP2,
    relabS fUU1 D.symKP2, gramP D.T₀ (powsP D.T₀.length false),
    mulP (linP D.s) (gramP D.T₁ (powsP D.T₁.length false))]

/-- Triple identity on `S²` (as `tripleP`). -/
def tripleP2 : P3 := sumAll [constP D.b₂₂, D.symKP2, symP D.sosP]

/-- `b` positive semidefinite. -/
def checkScalars2 : Bool :=
  decide (0 ≤ D.b₁₁) && decide (0 ≤ D.b₂₂) && decide (D.b₁₂ ^ 2 ≤ D.b₁₁ * D.b₂₂)

/-- The objective: `1 + G(1) + b₁₁ + sym3 K (1,1,1) < U + 1`. -/
def checkObjective2 (U : ℕ) : Bool :=
  decide (1 + sumCoeffs D.gP2 + D.b₁₁ + sumCoeffs D.symKP2 < U + 1)

theorem eval_symKP2 (a b c : ℝ) : eval D.symKP2 a b c = sym3 (kFun2 0 D.F) a b c := by
  rw [symKP2, eval_symP]
  have : (fun a b c => eval (sumAll (kAux2 0 D.F)) a b c) = kFun2 0 D.F := by
    funext a b c; rw [eval_sumAll, eval_kAux2]
  rw [this]

theorem eval_gP2 (u v t : ℝ) : eval D.gP2 u v t = gFun2 0 D.a u := by
  rw [gP2, eval_sumAll, eval_gAux2]

theorem tripleP2_eval_zero_of_split {G₀ Gᵤ G_g : List P3} {KS : P3}
    (h₀ : List.Forall₂ BlockEq D.S₀ G₀)
    (hᵤ : List.Forall₂ BlockEq D.Sᵤ Gᵤ) (h_g : List.Forall₂ BlockEq D.S_g G_g)
    (hK : isZero (sumAll [D.symKP2, scale (-1) KS]) = true)
    (h : isZero (D.tripleSplitP G₀ Gᵤ G_g KS) = true) (u v t : ℝ) :
    eval D.tripleP2 u v t = 0 := by
  have hs : (fun a b c => eval D.sosP a b c) = fun a b c => eval (D.sosSplitP G₀ Gᵤ G_g) a b c := by
    funext a b c
    simp only [sosP, sosSplitP, eval_sumAll, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, eval_mulP, eval_blocksP_of_forall₂ h₀, eval_blocksP_of_forall₂ hᵤ,
      eval_blocksP_of_forall₂ h_g]
  have e := eval_eq_zero_of_isZero h u v t
  have eK := eval_eq_zero_of_isZero hK u v t
  simp only [tripleSplitP, tripleP2, eval_sumAll, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, eval_symP, eval_scale, add_zero] at e eK ⊢
  rw [hs]
  push_cast at eK
  linarith

/-- `tripleP2_eval_zero_of_split` with the `σ` side `sosSplitP` first replaced by a polynomial
`S` with the same values (so that the final identity check works on one written-out
polynomial). -/
theorem tripleP2_eval_zero_of_sos {G₀ Gᵤ G_g : List P3} {KS S : P3}
    (h₀ : List.Forall₂ BlockEq D.S₀ G₀)
    (hᵤ : List.Forall₂ BlockEq D.Sᵤ Gᵤ) (h_g : List.Forall₂ BlockEq D.S_g G_g)
    (hK : isZero (sumAll [D.symKP2, scale (-1) KS]) = true)
    (hS : ∀ u v t : ℝ, eval (D.sosSplitP G₀ Gᵤ G_g) u v t = eval S u v t)
    (h : isZero (sumAll [constP D.b₂₂, KS, symP S]) = true) (u v t : ℝ) :
    eval D.tripleP2 u v t = 0 := by
  have hs : (fun a b c => eval D.sosP a b c) = fun a b c => eval S a b c := by
    funext a b c
    rw [← hS]
    simp only [sosP, sosSplitP, eval_sumAll, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, eval_mulP, eval_blocksP_of_forall₂ h₀, eval_blocksP_of_forall₂ hᵤ,
      eval_blocksP_of_forall₂ h_g]
  have e := eval_eq_zero_of_isZero h u v t
  have eK := eval_eq_zero_of_isZero hK u v t
  simp only [tripleP2, eval_sumAll, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, eval_symP, eval_scale, eval_constP, add_zero] at e eK ⊢
  rw [hs]
  push_cast at eK
  linarith

/-- `kAux2` on a concatenation. -/
theorem kAux2_append : ∀ (k : ℕ) (F F' : List (List (List ℚ))),
    kAux2 k (F ++ F') = kAux2 k F ++ kAux2 (k + F.length) F'
  | k, [], F' => by simp [kAux2]
  | k, f :: F, F' => by
    simp only [List.cons_append, kAux2, List.length_cons, kAux2_append (k + 1) F F']
    rw [show k + 1 + F.length = k + (F.length + 1) by omega]

theorem eval_sumAll_kAux2_append (k : ℕ) (F F' : List (List (List ℚ))) (u v t : ℝ) :
    eval (sumAll (kAux2 k (F ++ F'))) u v t =
      eval (sumAll (kAux2 k F)) u v t + eval (sumAll (kAux2 (k + F.length) F')) u v t := by
  rw [kAux2_append]
  simp only [eval_sumAll, List.map_append, List.sum_append]

/-- **Soundness of the checks on `S²`**, with the positive semidefiniteness of every matrix
given as `PSDForm` and the two-point identity given pointwise (so that it can be checked in
pieces). -/
theorem circleCert2Of' (U : ℕ) (ha : ∀ f ∈ D.GF, PSDForm f) (hF : ∀ f ∈ D.F, PSDForm f)
    (hT0 : PSDForm D.T₀) (hT1 : PSDForm D.T₁) (hS0 : ∀ x ∈ D.S₀, PSDForm x.1)
    (hSu : ∀ x ∈ D.Sᵤ, PSDForm x.1) (hSg : ∀ x ∈ D.S_g, PSDForm x.1)
    (hc : D.checkScalars2 = true) (hg : ∀ u v t : ℝ, eval D.gCheckP2 u v t = 0)
    (hp : isZero D.pairP2 = true)
    (ht : ∀ u v t : ℝ, eval D.tripleP2 u v t = 0) (ho : D.checkObjective2 U = true) :
    BachocVallentinCircleCert2 (D.s : ℝ) U := by
  simp only [checkScalars2, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hb11, hb22⟩, hb12⟩ := hc
  have hG : CircleDecomposition2 (fun _ _ t => gFun2 0 D.a t) := by
    refine (circleDecomposition2_kFun2 0 D.GF ha).congr fun u v t => ?_
    have h := hg u v t
    simp only [gCheckP2, eval_sumAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      eval_relab_fT, eval_gP2, eval_scale, eval_kAux2, add_zero] at h
    push_cast at h
    linarith
  refine ⟨gFun2 0 D.a, kFun2 0 D.F, D.b₁₁, D.b₁₂, D.b₂₂, hG,
    circleDecomposition2_kFun2 0 D.F hF,
    by exact_mod_cast hb11, by exact_mod_cast hb22, by exact_mod_cast hb12, ?_, ?_, ?_⟩
  · intro u hu1 hu2
    have h := eval_eq_zero_of_isZero hp u 1 1
    simp only [pairP2, eval_sumAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      eval_constP, eval_relab_f1UU, eval_relab_fU1U, eval_relab_fUU1, eval_symKP2, eval_gP2,
      eval_gramP, eval_mulP, eval_linP, map_eval_powsP_false, add_zero] at h
    have hT0' := hT0.self_nonneg (powsR D.T₀.length u)
    have hT1' := hT1.self_nonneg (powsR D.T₁.length u)
    have hl : 0 ≤ (u + 1) * ((D.s : ℝ) - u) := mul_nonneg (by linarith) (by linarith)
    have := mul_nonneg hl hT1'
    push_cast at h
    linarith
  · intro u v t hdom
    have h := ht u v t
    simp only [tripleP2, eval_sumAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      eval_constP, eval_symKP2, eval_symP, add_zero] at h
    have hd2 := hdom
    obtain ⟨hu1, hu2, hv1, hv2, ht1, ht2, -⟩ := hd2
    have p1 := D.sosP_nonneg hS0 hSu hSg hdom
    have p2 := D.sosP_nonneg hS0 hSu hSg (tripleDomain_perm hdom u t v
      ⟨⟨hu1, hu2⟩, ⟨ht1, ht2⟩, ⟨hv1, hv2⟩⟩ (by ring))
    have p3 := D.sosP_nonneg hS0 hSu hSg (tripleDomain_perm hdom v u t
      ⟨⟨hv1, hv2⟩, ⟨hu1, hu2⟩, ⟨ht1, ht2⟩⟩ (by ring))
    have p4 := D.sosP_nonneg hS0 hSu hSg (tripleDomain_perm hdom v t u
      ⟨⟨hv1, hv2⟩, ⟨ht1, ht2⟩, ⟨hu1, hu2⟩⟩ (by ring))
    have p5 := D.sosP_nonneg hS0 hSu hSg (tripleDomain_perm hdom t u v
      ⟨⟨ht1, ht2⟩, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩ (by ring))
    have p6 := D.sosP_nonneg hS0 hSu hSg (tripleDomain_perm hdom t v u
      ⟨⟨ht1, ht2⟩, ⟨hv1, hv2⟩, ⟨hu1, hu2⟩⟩ (by ring))
    simp only [sym3] at h ⊢
    linarith
  · simp only [checkObjective2, decide_eq_true_eq] at ho
    have e1 := D.eval_gP2 1 1 1
    have e2 := D.eval_symKP2 1 1 1
    rw [eval_one_one_one] at e1 e2
    rw [← e1, ← e2]
    exact_mod_cast ho

/-- **Soundness of the checks on `S²`**, with the positive semidefiniteness of every matrix
given as `PSDForm`. -/
theorem circleCert2Of (U : ℕ) (ha : ∀ f ∈ D.GF, PSDForm f) (hF : ∀ f ∈ D.F, PSDForm f)
    (hT0 : PSDForm D.T₀) (hT1 : PSDForm D.T₁) (hS0 : ∀ x ∈ D.S₀, PSDForm x.1)
    (hSu : ∀ x ∈ D.Sᵤ, PSDForm x.1) (hSg : ∀ x ∈ D.S_g, PSDForm x.1)
    (hc : D.checkScalars2 = true) (hg : isZero D.gCheckP2 = true) (hp : isZero D.pairP2 = true)
    (ht : ∀ u v t : ℝ, eval D.tripleP2 u v t = 0) (ho : D.checkObjective2 U = true) :
    BachocVallentinCircleCert2 (D.s : ℝ) U :=
  D.circleCert2Of' U ha hF hT0 hT1 hS0 hSu hSg hc (eval_eq_zero_of_isZero hg) hp ht ho

end BVData

end MathlibExt.Geometry.BachocVallentin.PolyCheck
