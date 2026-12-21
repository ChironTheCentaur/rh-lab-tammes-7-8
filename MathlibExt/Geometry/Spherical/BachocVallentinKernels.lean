/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/

module

public import MathlibExt.Geometry.Spherical.BachocVallentinCircle

import Mathlib.Tactic.Ring

/-!
# The Bachoc–Vallentin kernels on `S³`

Source: C. Bachoc and F. Vallentin, *New upper bounds for kissing numbers from semidefinite
programming*, J. Amer. Math. Soc. 21 (2008), Sections 2–3, specialised to `n = 4`.

* `legendreKernel k τ p`: the Legendre polynomial `P_k` on `S²`, homogenised:
  `legendreKernel k τ (r² s²) = r^k s^k P_k(τ/(r s))`. Bonnet's recursion defines it.
* `bvQ k u v t = legendreKernel k (t - uv) ((1 - u²)(1 - v²))`: Bachoc–Vallentin's `Q_k^{3}`, so
  that `w(u) w(v) bvQ k u v t` are the entries of their matrices `Y_k^4` after diagonalising.
* `gegenbauer4 k t = U_k(t)/(k+1)`: the Gegenbauer polynomial `P_k^4` for `S³`, normalised by
  `P_k^4(1) = 1`.

The positivity of `bvQ k` on `S³` is the addition theorem for `P_k` on `S²`; with
`circleDecomposition_of_cheb` it is a polynomial identity for each `k`. This file proves it for
`k ≤ 2` (`circleDecomposition_bvQ_zero`, `_one`, `_two`); larger `k` are certificates, generated
and checked per `k` like the bound's own certificate.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Geometry.BachocVallentin

/-- Homogenised Legendre polynomials: `(k+2) L_{k+2} = (2k+3) τ L_{k+1} - (k+1) p L_k`. -/
def legendreKernel : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, τ, _ => τ
  | (k + 2), τ, p =>
    ((2 * k + 3) * τ * legendreKernel (k + 1) τ p - (k + 1) * p * legendreKernel k τ p) / (k + 2)

/-- Bachoc–Vallentin's `Q_k^{3}(u,v,t) = ((1-u²)(1-v²))^{k/2} P_k((t-uv)/√((1-u²)(1-v²)))`. -/
def bvQ (k : ℕ) (u v t : ℝ) : ℝ := legendreKernel k (t - u * v) ((1 - u ^ 2) * (1 - v ^ 2))

/-- Gegenbauer polynomials for `S³`: `P_k^4(t) = U_k(t)/(k+1)`, with `U` the Chebyshev
polynomials of the second kind (`U_{k+2} = 2t U_{k+1} - U_k`). -/
def chebU : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => 2 * t
  | (k + 2), t => 2 * t * chebU (k + 1) t - chebU k t

/-- `P_k^4(t) = U_k(t)/(k+1)`, normalised so that `P_k^4(1) = 1`. -/
def gegenbauer4 (k : ℕ) (t : ℝ) : ℝ := chebU k t / (k + 1)

theorem legendreKernel_two (τ p : ℝ) : legendreKernel 2 τ p = (3 * τ ^ 2 - p) / 2 := by
  simp only [legendreKernel]; push_cast; ring

/-- `Q_0 = 1`. -/
theorem circleDecomposition_bvQ_zero : CircleDecomposition (bvQ 0) :=
  circleDecomposition_of_cheb 1 (fun _ => 1) (fun _ _ _ => 1) (fun _ => 0) (fun _ => zero_le_one)
    (fun u v α β a P Q _ _ => by simp [bvQ, legendreKernel])

/-- `Q_1(u,v,t) = t - uv = αβ + Re(ζ conj ξ)`. -/
theorem circleDecomposition_bvQ_one : CircleDecomposition (bvQ 1) :=
  circleDecomposition_of_cheb 2 (fun _ => 1) (fun m _ α => if m = 0 then α else 1)
    (fun m => if m = 0 then 0 else 1) (fun _ => zero_le_one)
    (fun u v α β a P Q _ _ => by
      simp [bvQ, legendreKernel, Fin.sum_univ_two]
      ring)

/-- **The addition theorem for `P_2` on `S²`**, in solid form:
`Q_2 = R₀(α)R₀(β) + (1/3) · 9αβ Re ω + (1/12) · 9 Re ω²` with `R₀(α) = (3α² - (1-u²))/2`. -/
theorem circleDecomposition_bvQ_two : CircleDecomposition (bvQ 2) :=
  circleDecomposition_of_cheb 3 ![1, 1 / 3, 1 / 12]
    ![fun u α => (3 * α ^ 2 - (1 - u ^ 2)) / 2, fun _ α => 3 * α, fun _ _ => 3] ![0, 1, 2]
    (fun m => by fin_cases m <;> norm_num)
    (fun u v α β a P Q hu hv => by
      have hP : P = 1 - u ^ 2 - α ^ 2 := by linarith
      have hQ : Q = 1 - v ^ 2 - β ^ 2 := by linarith
      subst hP hQ
      simp only [bvQ, legendreKernel_two, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        chebKernel_add_two, zero_add, chebKernel_zero, chebKernel_one]
      ring)

/-- `P_1^4(t) = t` on `S³`: `t = uv + αβ + Re(ζ conj ξ)`. -/
theorem circleDecomposition_id : CircleDecomposition (fun _ _ t => t) :=
  circleDecomposition_of_cheb 3 (fun _ => 1) ![fun u _ => u, fun _ α => α, fun _ _ => 1] ![0, 0, 1]
    (fun _ => zero_le_one)
    (fun u v α β a P Q _ _ => by
      simp [Fin.sum_univ_three])

end MathlibExt.Geometry.BachocVallentin
