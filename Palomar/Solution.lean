/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/

module

public import Mathlib
public import Tammes78

/-!
# Solution: Tammes Problem Bounds for `N = 7` and `N = 8` on `S²`
-/

@[expose] public section

set_option autoImplicit false

namespace Tammes78Challenge

/-- **Tammes bound for 7 points on `S²`:** among any `7` unit vectors in `ℝ³`, two distinct
vectors have inner product at least `0.210`. -/
theorem tammes7 :
    ∀ p : Fin 7 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖p i‖ = 1) →
      ∃ i j, i ≠ j ∧ (0.210 : ℝ) ≤ inner ℝ (p i) (p j) :=
  MathlibExt.Geometry.BachocVallentin.tammes7

/-- **Tammes bound for 8 points on `S²`:** among any `8` unit vectors in `ℝ³`, two distinct
vectors have inner product at least `0.2612`. -/
theorem tammes8 :
    ∀ p : Fin 8 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖p i‖ = 1) →
      ∃ i j, i ≠ j ∧ (0.2612 : ℝ) ≤ inner ℝ (p i) (p j) :=
  MathlibExt.Geometry.BachocVallentin.tammes8

/-- **Spherical-code upper bound `A(3, 0.210) ≤ 6`:** every set of unit vectors on `S²` whose
distinct pairs have inner product at most `0.210` has `encard ≤ 6`. -/
theorem sphericalCodeBound_three_tammes7 :
    ∀ S : Set (EuclideanSpace ℝ (Fin 3)),
      (∀ u ∈ S, ‖u‖ = 1) →
      S.Pairwise (fun u v => inner ℝ u v ≤ (0.210 : ℝ)) →
      S.encard ≤ 6 :=
  MathlibExt.Geometry.BachocVallentin.sphericalCodeBound_three_tammes7

/-- **Spherical-code upper bound `A(3, 0.2612) ≤ 7`:** every set of unit vectors on `S²` whose
distinct pairs have inner product at most `0.2612` has `encard ≤ 7`. -/
theorem sphericalCodeBound_three_tammes8 :
    ∀ S : Set (EuclideanSpace ℝ (Fin 3)),
      (∀ u ∈ S, ‖u‖ = 1) →
      S.Pairwise (fun u v => inner ℝ u v ≤ (0.2612 : ℝ)) →
      S.encard ≤ 7 :=
  MathlibExt.Geometry.BachocVallentin.sphericalCodeBound_three_tammes8

end Tammes78Challenge
