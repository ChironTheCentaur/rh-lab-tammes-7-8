/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/

module

public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Data
import MathlibExt.Geometry.Spherical.BachocVallentinTammes7TwoP0

/-!
# Bachoc–Vallentin certificate: `A(3, 21/100) ≤ 6` on `S²` (generated, part `TwoP1`)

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

theorem g_p1 : isZero (sumAll [mulP (bfP GF1 (powsP GF1.length false) (powsP GF1.length true)) RL1, scale (-1) KG1]) = true := by
  decide +kernel


theorem g_p4 : isZero (sumAll [mulP (bfP GF4 (powsP GF4.length false) (powsP GF4.length true)) RL4, scale (-1) KG4]) = true := by
  decide +kernel


theorem g_p7 : isZero (sumAll [mulP (bfP GF7 (powsP GF7.length false) (powsP GF7.length true)) RL7, scale (-1) KG7]) = true := by
  decide +kernel


theorem g_p10 : isZero (sumAll [mulP (bfP GF10 (powsP GF10.length false) (powsP GF10.length true)) RL10, scale (-1) KG10]) = true := by
  decide +kernel


theorem g_p13 : isZero (sumAll [mulP (bfP GF13 (powsP GF13.length false) (powsP GF13.length true)) RL13, scale (-1) KG13]) = true := by
  decide +kernel


theorem g_p16 : isZero (sumAll [mulP (bfP GF16 (powsP GF16.length false) (powsP GF16.length true)) RL16, scale (-1) KG16]) = true := by
  decide +kernel


theorem g_p19 : isZero (sumAll [mulP (bfP GF19 (powsP GF19.length false) (powsP GF19.length true)) RL19, scale (-1) KG19]) = true := by
  decide +kernel


theorem g_p22 : isZero (sumAll [mulP (bfP GF22 (powsP GF22.length false) (powsP GF22.length true)) RL22, scale (-1) KG22]) = true := by
  decide +kernel


end MathlibExt.Geometry.BachocVallentin.PolyCheck.Tammes7
