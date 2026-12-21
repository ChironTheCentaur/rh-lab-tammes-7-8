/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/

module

public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Data
import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Blk1

/-!
# Bachoc–Vallentin certificate: `A(3, 21/100) ≤ 6` on `S²` (generated, part `Blk2`)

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

theorem blk_Su_1_p0 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ (Su_1_Z.take 18) Su_1BZ), scaleZ (-1) G_Su_1_P0Z]) = true := by
  decide +kernel


theorem blk_Su_1_p1 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ ((Su_1_Z.drop 18).take 18) (Su_1BZ.drop 18)), scaleZ (-1) G_Su_1_P1Z]) = true := by
  decide +kernel


theorem blk_Su_1_p2 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ (((Su_1_Z.drop 18).drop 18).take 18) ((Su_1BZ.drop 18).drop 18)), scaleZ (-1) G_Su_1_P2Z]) = true := by
  decide +kernel


theorem blk_Su_1_p3 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ ((((Su_1_Z.drop 18).drop 18).drop 18).take 18) (((Su_1BZ.drop 18).drop 18).drop 18)), scaleZ (-1) G_Su_1_P3Z]) = true := by
  decide +kernel


theorem blk_Su_1_p4 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ (((((Su_1_Z.drop 18).drop 18).drop 18).drop 18).take 18) ((((Su_1BZ.drop 18).drop 18).drop 18).drop 18)), scaleZ (-1) G_Su_1_P4Z]) = true := by
  decide +kernel


theorem blk_Su_1_p5 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ ((((((Su_1_Z.drop 18).drop 18).drop 18).drop 18).drop 18).take 18) (((((Su_1BZ.drop 18).drop 18).drop 18).drop 18).drop 18)), scaleZ (-1) G_Su_1_P5Z]) = true := by
  decide +kernel


theorem blk_Su_1_p6 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ (((((((Su_1_Z.drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).take 18) ((((((Su_1BZ.drop 18).drop 18).drop 18).drop 18).drop 18).drop 18)), scaleZ (-1) G_Su_1_P6Z]) = true := by
  decide +kernel


theorem blk_Su_1_p7 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ ((((((((Su_1_Z.drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).take 18) (((((((Su_1BZ.drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18)), scaleZ (-1) G_Su_1_P7Z]) = true := by
  decide +kernel


theorem blk_Su_1_p8 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ ((((((((Su_1_Z.drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18) ((((((((Su_1BZ.drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18)), scaleZ (-1) G_Su_1_P8Z]) = true := by
  decide +kernel


theorem blk_Su_1_sum : isZeroZ (sumAllZ (scaleZ (-1) G_Su_1Z :: [G_Su_1_P0Z, G_Su_1_P1Z, G_Su_1_P2Z, G_Su_1_P3Z, G_Su_1_P4Z, G_Su_1_P5Z, G_Su_1_P6Z, G_Su_1_P7Z, G_Su_1_P8Z])) = true := by
  decide +kernel


theorem blk_Sg_0_p0 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ (Sg_0_Z.take 34) Sg_0BZ), scaleZ (-1) G_Sg_0_P0Z]) = true := by
  decide +kernel


theorem blk_Sg_0_p1 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ (Sg_0_Z.drop 34) (Sg_0BZ.drop 34)), scaleZ (-1) G_Sg_0_P1Z]) = true := by
  decide +kernel


theorem blk_Sg_0_sum : isZeroZ (sumAllZ (scaleZ (-1) G_Sg_0Z :: [G_Sg_0_P0Z, G_Sg_0_P1Z])) = true := by
  decide +kernel


theorem blk_Sg_2_p0 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ (Sg_2_Z.take 32) Sg_2BZ), scaleZ (-1) G_Sg_2_P0Z]) = true := by
  decide +kernel


theorem blk_Sg_2_p1 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ ((Sg_2_Z.drop 32).take 31) (Sg_2BZ.drop 32)), scaleZ (-1) G_Sg_2_P1Z]) = true := by
  decide +kernel


theorem blk_Sg_2_p2 : isZeroZ (sumAllZ [sumAllZ (gramRowsZ ((Sg_2_Z.drop 32).drop 31) ((Sg_2BZ.drop 32).drop 31)), scaleZ (-1) G_Sg_2_P2Z]) = true := by
  decide +kernel


theorem blk_Sg_2_sum : isZeroZ (sumAllZ (scaleZ (-1) G_Sg_2Z :: [G_Sg_2_P0Z, G_Sg_2_P1Z, G_Sg_2_P2Z])) = true := by
  decide +kernel


end MathlibExt.Geometry.BachocVallentin.PolyCheck.Tammes7
