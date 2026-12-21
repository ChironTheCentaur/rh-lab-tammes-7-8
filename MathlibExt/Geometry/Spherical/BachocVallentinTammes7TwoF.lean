/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/

module

public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Data
import MathlibExt.Geometry.Spherical.BachocVallentinTammes7TwoP2

/-!
# Bachoc–Vallentin certificate: `A(3, 21/100) ≤ 6` on `S²` (generated, part `TwoF`)

GENERATED from an
exact rational certificate; do not edit by hand. The data is an SDP solution (Bachoc–Vallentin
three-point bound on `S²`, degree 12, every positive semidefinite block shifted by `10⁻⁸ I I`),
rounded to rationals with an exact correction of the residual; every identity and every
sign is re-checked here by kernel evaluation.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false
set_option maxRecDepth 100000

set_option Elab.async false

namespace MathlibExt.Geometry.BachocVallentin.PolyCheck.Tammes7

theorem g_fin : isZero (sumAll [relabS fT data.gP2, scale (-1) (sumAll [KG0, KG1, KG2, KG3, KG4, KG5, KG6, KG7, KG8, KG9, KG10, KG11, KG12, KG13, KG14, KG15, KG16, KG17, KG18, KG19, KG20, KG21, KG22, KG23, KG24])]) = true := by
  decide +kernel


end MathlibExt.Geometry.BachocVallentin.PolyCheck.Tammes7
