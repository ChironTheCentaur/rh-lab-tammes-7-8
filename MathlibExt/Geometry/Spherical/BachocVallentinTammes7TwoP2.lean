/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/

module

public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Data
import MathlibExt.Geometry.Spherical.BachocVallentinTammes7TwoP1

/-!
# Bachoc–Vallentin certificate: `A(3, 21/100) ≤ 6` on `S²` (generated, part `TwoP2`)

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

theorem g_p2 : isZero (sumAll [mulP (bfP GF2 (powsP GF2.length false) (powsP GF2.length true)) RL2, scale (-1) KG2]) = true := by
  decide +kernel


theorem g_p5 : isZero (sumAll [mulP (bfP GF5 (powsP GF5.length false) (powsP GF5.length true)) RL5, scale (-1) KG5]) = true := by
  decide +kernel


theorem g_p8 : isZero (sumAll [mulP (bfP GF8 (powsP GF8.length false) (powsP GF8.length true)) RL8, scale (-1) KG8]) = true := by
  decide +kernel


theorem g_p11 : isZero (sumAll [mulP (bfP GF11 (powsP GF11.length false) (powsP GF11.length true)) RL11, scale (-1) KG11]) = true := by
  decide +kernel


theorem g_p14 : isZero (sumAll [mulP (bfP GF14 (powsP GF14.length false) (powsP GF14.length true)) RL14, scale (-1) KG14]) = true := by
  decide +kernel


theorem g_p17 : isZero (sumAll [mulP (bfP GF17 (powsP GF17.length false) (powsP GF17.length true)) RL17, scale (-1) KG17]) = true := by
  decide +kernel


theorem g_p20 : isZero (sumAll [mulP (bfP GF20 (powsP GF20.length false) (powsP GF20.length true)) RL20, scale (-1) KG20]) = true := by
  decide +kernel


theorem g_p23 : isZero (sumAll [mulP (bfP GF23 (powsP GF23.length false) (powsP GF23.length true)) RL23, scale (-1) KG23]) = true := by
  decide +kernel


end MathlibExt.Geometry.BachocVallentin.PolyCheck.Tammes7
