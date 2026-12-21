/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/

module

public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Data
import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Tri

/-!
# Bachoc–Vallentin certificate: `A(3, 21/100) ≤ 6` on `S²` (generated, part `TwoP0`)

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

theorem g_p0 : isZero (sumAll [mulP (bfP GF0 (powsP GF0.length false) (powsP GF0.length true)) RL0, scale (-1) KG0]) = true := by
  decide +kernel


theorem g_p3 : isZero (sumAll [mulP (bfP GF3 (powsP GF3.length false) (powsP GF3.length true)) RL3, scale (-1) KG3]) = true := by
  decide +kernel


theorem g_p6 : isZero (sumAll [mulP (bfP GF6 (powsP GF6.length false) (powsP GF6.length true)) RL6, scale (-1) KG6]) = true := by
  decide +kernel


theorem g_p9 : isZero (sumAll [mulP (bfP GF9 (powsP GF9.length false) (powsP GF9.length true)) RL9, scale (-1) KG9]) = true := by
  decide +kernel


theorem g_p12 : isZero (sumAll [mulP (bfP GF12 (powsP GF12.length false) (powsP GF12.length true)) RL12, scale (-1) KG12]) = true := by
  decide +kernel


theorem g_p15 : isZero (sumAll [mulP (bfP GF15 (powsP GF15.length false) (powsP GF15.length true)) RL15, scale (-1) KG15]) = true := by
  decide +kernel


theorem g_p18 : isZero (sumAll [mulP (bfP GF18 (powsP GF18.length false) (powsP GF18.length true)) RL18, scale (-1) KG18]) = true := by
  decide +kernel


theorem g_p21 : isZero (sumAll [mulP (bfP GF21 (powsP GF21.length false) (powsP GF21.length true)) RL21, scale (-1) KG21]) = true := by
  decide +kernel


theorem g_p24 : isZero (sumAll [mulP (bfP GF24 (powsP GF24.length false) (powsP GF24.length true)) RL24, scale (-1) KG24]) = true := by
  decide +kernel


end MathlibExt.Geometry.BachocVallentin.PolyCheck.Tammes7
