/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/

module

public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Data

/-!
# Bachoc–Vallentin certificate: `A(3, 21/100) ≤ 6` on `S²` (generated, part `Blk1`)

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

theorem blk_S0_0_p0 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ (S0_0_Z.take 26) S0_0BZ), scaleZ (-1) G_S0_0_P0Z]) = true := by
  decide +kernel


theorem blk_S0_0_p1 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ ((S0_0_Z.drop 26).take 26) (S0_0BZ.drop 26)), scaleZ (-1) G_S0_0_P1Z]) = true := by
  decide +kernel


theorem blk_S0_0_p2 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ (((S0_0_Z.drop 26).drop 26).take 25) ((S0_0BZ.drop 26).drop 26)), scaleZ (-1) G_S0_0_P2Z]) = true := by
  decide +kernel


theorem blk_S0_0_p3 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ (((S0_0_Z.drop 26).drop 26).drop 25) (((S0_0BZ.drop 26).drop 26).drop 25)), scaleZ (-1) G_S0_0_P3Z]) = true := by
  decide +kernel


theorem blk_S0_0_sum : isZeroZ (sumAllZ (scaleZ (-1) G_S0_0Z :: [G_S0_0_P0Z, G_S0_0_P1Z, G_S0_0_P2Z, G_S0_0_P3Z])) = true := by
  decide +kernel


theorem blk_S0_2_p0 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ (S0_2_Z.take 19) S0_2BZ), scaleZ (-1) G_S0_2_P0Z]) = true := by
  decide +kernel


theorem blk_S0_2_p1 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ ((S0_2_Z.drop 19).take 19) (S0_2BZ.drop 19)), scaleZ (-1) G_S0_2_P1Z]) = true := by
  decide +kernel


theorem blk_S0_2_p2 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ (((S0_2_Z.drop 19).drop 19).take 19) ((S0_2BZ.drop 19).drop 19)), scaleZ (-1) G_S0_2_P2Z]) = true := by
  decide +kernel


theorem blk_S0_2_p3 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ ((((S0_2_Z.drop 19).drop 19).drop 19).take 19) (((S0_2BZ.drop 19).drop 19).drop 19)), scaleZ (-1) G_S0_2_P3Z]) = true := by
  decide +kernel


theorem blk_S0_2_p4 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ (((((S0_2_Z.drop 19).drop 19).drop 19).drop 19).take 19) ((((S0_2BZ.drop 19).drop 19).drop 19).drop 19)), scaleZ (-1) G_S0_2_P4Z]) = true := by
  decide +kernel


theorem blk_S0_2_p5 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ ((((((S0_2_Z.drop 19).drop 19).drop 19).drop 19).drop 19).take 19) (((((S0_2BZ.drop 19).drop 19).drop 19).drop 19).drop 19)), scaleZ (-1) G_S0_2_P5Z]) = true := by
  decide +kernel


theorem blk_S0_2_p6 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ (((((((S0_2_Z.drop 19).drop 19).drop 19).drop 19).drop 19).drop 19).take 18) ((((((S0_2BZ.drop 19).drop 19).drop 19).drop 19).drop 19).drop 19)), scaleZ (-1) G_S0_2_P6Z]) = true := by
  decide +kernel


theorem blk_S0_2_p7 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ (((((((S0_2_Z.drop 19).drop 19).drop 19).drop 19).drop 19).drop 19).drop 18) (((((((S0_2BZ.drop 19).drop 19).drop 19).drop 19).drop 19).drop 19).drop 18)), scaleZ (-1) G_S0_2_P7Z]) = true := by
  decide +kernel


theorem blk_S0_2_sum : isZeroZ (sumAllZ (scaleZ (-1) G_S0_2Z :: [G_S0_2_P0Z, G_S0_2_P1Z, G_S0_2_P2Z, G_S0_2_P3Z, G_S0_2_P4Z, G_S0_2_P5Z, G_S0_2_P6Z, G_S0_2_P7Z])) = true := by
  decide +kernel


theorem blk_Su_0_p0 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ (Su_0_Z.take 15) Su_0BZ), scaleZ (-1) G_Su_0_P0Z]) = true := by
  decide +kernel


theorem blk_Su_0_p1 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ ((Su_0_Z.drop 15).take 15) (Su_0BZ.drop 15)), scaleZ (-1) G_Su_0_P1Z]) = true := by
  decide +kernel


theorem blk_Su_0_p2 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ (((Su_0_Z.drop 15).drop 15).take 15) ((Su_0BZ.drop 15).drop 15)), scaleZ (-1) G_Su_0_P2Z]) = true := by
  decide +kernel


theorem blk_Su_0_p3 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ ((((Su_0_Z.drop 15).drop 15).drop 15).take 15) (((Su_0BZ.drop 15).drop 15).drop 15)), scaleZ (-1) G_Su_0_P3Z]) = true := by
  decide +kernel


theorem blk_Su_0_p4 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ (((((Su_0_Z.drop 15).drop 15).drop 15).drop 15).take 15) ((((Su_0BZ.drop 15).drop 15).drop 15).drop 15)), scaleZ (-1) G_Su_0_P4Z]) = true := by
  decide +kernel


theorem blk_Su_0_p5 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ ((((((Su_0_Z.drop 15).drop 15).drop 15).drop 15).drop 15).take 15) (((((Su_0BZ.drop 15).drop 15).drop 15).drop 15).drop 15)), scaleZ (-1) G_Su_0_P5Z]) = true := by
  decide +kernel


theorem blk_Su_0_p6 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ (((((((Su_0_Z.drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).take 15) ((((((Su_0BZ.drop 15).drop 15).drop 15).drop 15).drop 15).drop 15)), scaleZ (-1) G_Su_0_P6Z]) = true := by
  decide +kernel


theorem blk_Su_0_p7 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ ((((((((Su_0_Z.drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).take 14) (((((((Su_0BZ.drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 15)), scaleZ (-1) G_Su_0_P7Z]) = true := by
  decide +kernel


theorem blk_Su_0_p8 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ (((((((((Su_0_Z.drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 14).take 14) ((((((((Su_0BZ.drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 14)), scaleZ (-1) G_Su_0_P8Z]) = true := by
  decide +kernel


theorem blk_Su_0_p9 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ ((((((((((Su_0_Z.drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 14).drop 14).take 14) (((((((((Su_0BZ.drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 14).drop 14)), scaleZ (-1) G_Su_0_P9Z]) = true := by
  decide +kernel


theorem blk_Su_0_p10 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ (((((((((((Su_0_Z.drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 14).drop 14).drop 14).take 14) ((((((((((Su_0BZ.drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 14).drop 14).drop 14)), scaleZ (-1) G_Su_0_P10Z]) = true := by
  decide +kernel


theorem blk_Su_0_p11 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ ((((((((((((Su_0_Z.drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 14).drop 14).drop 14).drop 14).take 14) (((((((((((Su_0BZ.drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 14).drop 14).drop 14).drop 14)), scaleZ (-1) G_Su_0_P11Z]) = true := by
  decide +kernel


theorem blk_Su_0_p12 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ (((((((((((((Su_0_Z.drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) ((((((((((((Su_0BZ.drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 14).drop 14).drop 14).drop 14).drop 14)), scaleZ (-1) G_Su_0_P12Z]) = true := by
  decide +kernel


theorem blk_Su_0_p13 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ (((((((((((((Su_0_Z.drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14) (((((((((((((Su_0BZ.drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14)), scaleZ (-1) G_Su_0_P13Z]) = true := by
  decide +kernel


theorem blk_Su_0_sum : isZeroZ (sumAllZ (scaleZ (-1) G_Su_0Z :: [G_Su_0_P0Z, G_Su_0_P1Z, G_Su_0_P2Z, G_Su_0_P3Z, G_Su_0_P4Z, G_Su_0_P5Z, G_Su_0_P6Z, G_Su_0_P7Z, G_Su_0_P8Z, G_Su_0_P9Z, G_Su_0_P10Z, G_Su_0_P11Z, G_Su_0_P12Z, G_Su_0_P13Z])) = true := by
  decide +kernel


end MathlibExt.Geometry.BachocVallentin.PolyCheck.Tammes7
