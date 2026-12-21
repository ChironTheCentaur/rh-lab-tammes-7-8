/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/

module

public import MathlibExt.Geometry.Spherical.TammesSmall

/-!
# Tammes Problem Bounds for `N = 7` and `N = 8` on `S²`

Top-level library entry point re-exporting the kernel-checked Bachoc–Vallentin three-point
semidefinite programming certificates and resulting spherical-code bounds on `S² ⊂ ℝ³`:

* `MathlibExt.Geometry.BachocVallentin.sphericalCodeBound_three_tammes7` (`A(3, 0.210) ≤ 6`)
* `MathlibExt.Geometry.BachocVallentin.tammes7`
* `MathlibExt.Geometry.BachocVallentin.sphericalCodeBound_three_tammes8` (`A(3, 0.2612) ≤ 7`)
* `MathlibExt.Geometry.BachocVallentin.tammes8`
-/
