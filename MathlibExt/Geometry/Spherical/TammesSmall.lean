/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/

module

public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7
public import MathlibExt.Geometry.Spherical.BachocVallentinTammes8

import Mathlib.Tactic.NormNum

/-!
# Tammes values on `S²` from Bachoc–Vallentin certificates

`exists_le_inner_of_sphericalCodeBound`: if every spherical code with maximal inner product `s < 1`
has at most `U` points and `U < N`, then among any `N` unit vectors two (distinct indices) have
inner product at least `s`.

* `tammes7`: among any `7` points of `S²`, two have cosine at least `0.210`, from the exact
  kernel-checked certificate `A(3, 21/100) ≤ 6` (`PolyCheck.Tammes7.circleCert`, degree 12,
  bound `6.99833…`).
* `tammes8`: among any `8` points of `S²`, two have cosine at least `0.2612`, from the exact
  kernel-checked certificate `A(3, 653/2500) ≤ 7` (`PolyCheck.Tammes8.circleCert`). The optimal
  value is `(2√2 - 1)/7 = 0.26120387…` (Schütte–van der Waerden 1951); the three-point bound is
  sharp there (Dostert–de Laat–Moustrou, Cohn–de Laat–Leijenhorst), so the certificate uses the
  slack `3.9 · 10⁻⁶` between `0.2612` and the optimum.

The statements of `tammes7` and `tammes8` are the two conjuncts of `TammesValues` in M. Jaswal's
package (`D4Packing/Engine/Radial/Tammes.lean`, doi:10.5281/zenodo.25255650).
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace MathlibExt.Geometry.BachocVallentin

/-- **Pigeonhole from a spherical-code bound.** If `A(E, s) ≤ U < N` with `s < 1`, then among any
`N` unit vectors two, with distinct indices, have inner product at least `s`. -/
theorem exists_le_inner_of_sphericalCodeBound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : ℝ} {U N : ℕ} (hs : s < 1) (hUN : U < N)
    (h : SphericalCodeBound E s U) (p : Fin N → E) (hp : ∀ i, ‖p i‖ = 1) :
    ∃ i j, i ≠ j ∧ s ≤ ⟪p i, p j⟫ := by
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective p := by
    intro i j hij
    by_contra hne
    have h1 := hcon i j hne
    rw [hij, real_inner_self_eq_norm_sq, hp j] at h1
    norm_num at h1
    linarith
  have hpair : (Set.range p).Pairwise (fun u v => ⟪u, v⟫ ≤ s) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact (hcon i j fun e => hne (e ▸ rfl)).le
  have hcard := h (Set.range p) (by rintro _ ⟨i, rfl⟩; exact hp i) hpair
  rw [hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hcard
  exact absurd (by exact_mod_cast hcard) (not_le.mpr hUN)

/-- `EuclideanSpace ℝ (Fin 3)` has dimension `3`. -/
theorem finrank_euclideanSpace_three : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 :=
  finrank_euclideanSpace_fin

/-- **`A(3, 0.210) ≤ 6`.** -/
theorem sphericalCodeBound_three_tammes7 :
    SphericalCodeBound (EuclideanSpace ℝ (Fin 3)) (0.210 : ℝ) 6 := by
  have h := sphericalCodeBound_of_circleCert2 finrank_euclideanSpace_three
    PolyCheck.Tammes7.circleCert
  convert h using 2
  norm_num

/-- **Tammes value for 7 points.** Among any 7 points of `S²`, two have cosine at least
`0.210`. -/
theorem tammes7 :
    ∀ p : Fin 7 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖p i‖ = 1) →
      ∃ i j, i ≠ j ∧ (0.210 : ℝ) ≤ inner ℝ (p i) (p j) :=
  fun p hp => exists_le_inner_of_sphericalCodeBound (by norm_num) (by norm_num)
    sphericalCodeBound_three_tammes7 p hp

/-- **`A(3, 0.2612) ≤ 7`.** -/
theorem sphericalCodeBound_three_tammes8 :
    SphericalCodeBound (EuclideanSpace ℝ (Fin 3)) (0.2612 : ℝ) 7 := by
  have h := sphericalCodeBound_of_circleCert2 finrank_euclideanSpace_three
    PolyCheck.Tammes8.circleCert
  convert h using 2
  norm_num

/-- **Tammes value for 8 points.** Among any 8 points of `S²`, two have cosine at least
`0.2612` (the optimum is `(2√2 - 1)/7 = 0.26120387…`). -/
theorem tammes8 :
    ∀ p : Fin 8 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖p i‖ = 1) →
      ∃ i j, i ≠ j ∧ (0.2612 : ℝ) ≤ inner ℝ (p i) (p j) :=
  fun p hp => exists_le_inner_of_sphericalCodeBound (by norm_num) (by norm_num)
    sphericalCodeBound_three_tammes8 p hp

end MathlibExt.Geometry.BachocVallentin
