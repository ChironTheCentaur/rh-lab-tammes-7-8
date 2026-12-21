/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/

module

public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Data
import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Blk2

/-!
# Bachoc–Vallentin certificate: `A(3, 21/100) ≤ 6` on `S²` (generated, part `Tri`)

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

theorem check_scalars : data.checkScalars2 = true := by decide +kernel


theorem check_objective : data.checkObjective2 6 = true := by decide +kernel


theorem check_pair : isZero data.pairP2 = true := by decide +kernel


theorem spl_a : isZero (sumAll [G_S0_0, G_S0_1, G_S0_2, scale (-1) SplA]) = true := by
  decide +kernel


theorem spl_m_Su_0 : isZero (sumAll [mulP (linP data.s) G_Su_0, scale (-1) SplM_Su_0]) = true := by
  decide +kernel


theorem spl_m_Su_1 : isZero (sumAll [mulP (linP data.s) G_Su_1, scale (-1) SplM_Su_1]) = true := by
  decide +kernel


theorem spl_m_Sg_0 : isZero (sumAll [mulP gramDetP G_Sg_0, scale (-1) SplM_Sg_0]) = true := by
  decide +kernel


theorem spl_m_Sg_1 : isZero (sumAll [mulP gramDetP G_Sg_1, scale (-1) SplM_Sg_1]) = true := by
  decide +kernel


theorem spl_m_Sg_2 : isZero (sumAll [mulP gramDetP G_Sg_2, scale (-1) SplM_Sg_2]) = true := by
  decide +kernel



theorem spl_s : isZero (sumAll [SplA, SplM_Su_0, SplM_Su_1, SplM_Sg_0, SplM_Sg_1, SplM_Sg_2, scale (-1) SplS]) = true := by
  decide +kernel


theorem spl_eq (u v t : ℝ) : eval (data.sosSplitP [G_S0_0, G_S0_1, G_S0_2]
    [G_Su_0, G_Su_1] [G_Sg_0, G_Sg_1, G_Sg_2]) u v t = eval SplS u v t := by
  have h0 := eval_eq_zero_of_isZero spl_a u v t
  have hs := eval_eq_zero_of_isZero spl_s u v t
  have hm_Su_0 := eval_eq_zero_of_isZero spl_m_Su_0 u v t
  have hm_Su_1 := eval_eq_zero_of_isZero spl_m_Su_1 u v t
  have hm_Sg_0 := eval_eq_zero_of_isZero spl_m_Sg_0 u v t
  have hm_Sg_1 := eval_eq_zero_of_isZero spl_m_Sg_1 u v t
  have hm_Sg_2 := eval_eq_zero_of_isZero spl_m_Sg_2 u v t
  simp only [BVData.sosSplitP, eval_sumAll, eval_mulP, eval_scale, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil] at *
  linear_combination h0 + hs + hm_Su_0 + hm_Su_1 + hm_Sg_0 + hm_Sg_1 + hm_Sg_2


theorem check_triple_split : isZero (sumAll [constP data.b₂₂, KS, symP SplS]) = true := by
  decide +kernel


theorem check_ks : isZero (sumAll [data.symKP2, scale (-1) KS]) = true := by decide +kernel


end MathlibExt.Geometry.BachocVallentin.PolyCheck.Tammes7
