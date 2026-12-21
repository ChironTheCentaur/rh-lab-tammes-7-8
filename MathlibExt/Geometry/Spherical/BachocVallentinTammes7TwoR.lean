/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/

module

public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Data
import MathlibExt.Geometry.Spherical.BachocVallentinTammes7TwoF

/-!
# Bachoc–Vallentin certificate: `A(3, 21/100) ≤ 6` on `S²` (generated, part `TwoR`)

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

theorem g_rb0 : isZero (sumAll [constP 1, scale (-1) RL0]) = true := by
  decide +kernel


theorem g_rb1 : isZero (sumAll [tauP, scale (-1) RL1]) = true := by
  decide +kernel


theorem g_rl0 (u v t : ℝ) : eval RL0 u v t = chebKernel 0 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rb0 u v t
  simp only [eval_sumAll, eval_scale, eval_constP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  simp only [chebKernel_zero]
  push_cast at h
  linarith


theorem g_rl1 (u v t : ℝ) : eval RL1 u v t = chebKernel 1 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rb1 u v t
  simp only [eval_sumAll, eval_scale, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  simp only [chebKernel_one]
  push_cast at h
  linarith


theorem g_rs0 : isZero (sumAll [mulP (scale 2 tauP) RL1, scale (-1) (mulP prodP RL0), scale (-1) RL2]) = true := by
  decide +kernel


theorem g_rl2 (u v t : ℝ) : eval RL2 u v t = chebKernel 2 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rs0 u v t
  have h1 := g_rl0 u v t
  have h2 := g_rl1 u v t
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [chebKernel_add_two, ← h1, ← h2]
  push_cast at h
  linarith


theorem g_rs1 : isZero (sumAll [mulP (scale 2 tauP) RL2, scale (-1) (mulP prodP RL1), scale (-1) RL3]) = true := by
  decide +kernel


theorem g_rl3 (u v t : ℝ) : eval RL3 u v t = chebKernel 3 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rs1 u v t
  have h1 := g_rl1 u v t
  have h2 := g_rl2 u v t
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [chebKernel_add_two, ← h1, ← h2]
  push_cast at h
  linarith


theorem g_rs2 : isZero (sumAll [mulP (scale 2 tauP) RL3, scale (-1) (mulP prodP RL2), scale (-1) RL4]) = true := by
  decide +kernel


theorem g_rl4 (u v t : ℝ) : eval RL4 u v t = chebKernel 4 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rs2 u v t
  have h1 := g_rl2 u v t
  have h2 := g_rl3 u v t
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [chebKernel_add_two, ← h1, ← h2]
  push_cast at h
  linarith


theorem g_rs3 : isZero (sumAll [mulP (scale 2 tauP) RL4, scale (-1) (mulP prodP RL3), scale (-1) RL5]) = true := by
  decide +kernel


theorem g_rl5 (u v t : ℝ) : eval RL5 u v t = chebKernel 5 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rs3 u v t
  have h1 := g_rl3 u v t
  have h2 := g_rl4 u v t
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [chebKernel_add_two, ← h1, ← h2]
  push_cast at h
  linarith


theorem g_rs4 : isZero (sumAll [mulP (scale 2 tauP) RL5, scale (-1) (mulP prodP RL4), scale (-1) RL6]) = true := by
  decide +kernel


theorem g_rl6 (u v t : ℝ) : eval RL6 u v t = chebKernel 6 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rs4 u v t
  have h1 := g_rl4 u v t
  have h2 := g_rl5 u v t
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [chebKernel_add_two, ← h1, ← h2]
  push_cast at h
  linarith


theorem g_rs5 : isZero (sumAll [mulP (scale 2 tauP) RL6, scale (-1) (mulP prodP RL5), scale (-1) RL7]) = true := by
  decide +kernel


theorem g_rl7 (u v t : ℝ) : eval RL7 u v t = chebKernel 7 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rs5 u v t
  have h1 := g_rl5 u v t
  have h2 := g_rl6 u v t
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [chebKernel_add_two, ← h1, ← h2]
  push_cast at h
  linarith


theorem g_rs6 : isZero (sumAll [mulP (scale 2 tauP) RL7, scale (-1) (mulP prodP RL6), scale (-1) RL8]) = true := by
  decide +kernel


theorem g_rl8 (u v t : ℝ) : eval RL8 u v t = chebKernel 8 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rs6 u v t
  have h1 := g_rl6 u v t
  have h2 := g_rl7 u v t
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [chebKernel_add_two, ← h1, ← h2]
  push_cast at h
  linarith


theorem g_rs7 : isZero (sumAll [mulP (scale 2 tauP) RL8, scale (-1) (mulP prodP RL7), scale (-1) RL9]) = true := by
  decide +kernel


theorem g_rl9 (u v t : ℝ) : eval RL9 u v t = chebKernel 9 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rs7 u v t
  have h1 := g_rl7 u v t
  have h2 := g_rl8 u v t
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [chebKernel_add_two, ← h1, ← h2]
  push_cast at h
  linarith


theorem g_rs8 : isZero (sumAll [mulP (scale 2 tauP) RL9, scale (-1) (mulP prodP RL8), scale (-1) RL10]) = true := by
  decide +kernel


theorem g_rl10 (u v t : ℝ) : eval RL10 u v t = chebKernel 10 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rs8 u v t
  have h1 := g_rl8 u v t
  have h2 := g_rl9 u v t
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [chebKernel_add_two, ← h1, ← h2]
  push_cast at h
  linarith


theorem g_rs9 : isZero (sumAll [mulP (scale 2 tauP) RL10, scale (-1) (mulP prodP RL9), scale (-1) RL11]) = true := by
  decide +kernel


theorem g_rl11 (u v t : ℝ) : eval RL11 u v t = chebKernel 11 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rs9 u v t
  have h1 := g_rl9 u v t
  have h2 := g_rl10 u v t
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [chebKernel_add_two, ← h1, ← h2]
  push_cast at h
  linarith


theorem g_rs10 : isZero (sumAll [mulP (scale 2 tauP) RL11, scale (-1) (mulP prodP RL10), scale (-1) RL12]) = true := by
  decide +kernel


theorem g_rl12 (u v t : ℝ) : eval RL12 u v t = chebKernel 12 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rs10 u v t
  have h1 := g_rl10 u v t
  have h2 := g_rl11 u v t
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [chebKernel_add_two, ← h1, ← h2]
  push_cast at h
  linarith


theorem g_rs11 : isZero (sumAll [mulP (scale 2 tauP) RL12, scale (-1) (mulP prodP RL11), scale (-1) RL13]) = true := by
  decide +kernel


theorem g_rl13 (u v t : ℝ) : eval RL13 u v t = chebKernel 13 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rs11 u v t
  have h1 := g_rl11 u v t
  have h2 := g_rl12 u v t
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [chebKernel_add_two, ← h1, ← h2]
  push_cast at h
  linarith


theorem g_rs12 : isZero (sumAll [mulP (scale 2 tauP) RL13, scale (-1) (mulP prodP RL12), scale (-1) RL14]) = true := by
  decide +kernel


theorem g_rl14 (u v t : ℝ) : eval RL14 u v t = chebKernel 14 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rs12 u v t
  have h1 := g_rl12 u v t
  have h2 := g_rl13 u v t
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [chebKernel_add_two, ← h1, ← h2]
  push_cast at h
  linarith


theorem g_rs13 : isZero (sumAll [mulP (scale 2 tauP) RL14, scale (-1) (mulP prodP RL13), scale (-1) RL15]) = true := by
  decide +kernel


theorem g_rl15 (u v t : ℝ) : eval RL15 u v t = chebKernel 15 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rs13 u v t
  have h1 := g_rl13 u v t
  have h2 := g_rl14 u v t
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [chebKernel_add_two, ← h1, ← h2]
  push_cast at h
  linarith


theorem g_rs14 : isZero (sumAll [mulP (scale 2 tauP) RL15, scale (-1) (mulP prodP RL14), scale (-1) RL16]) = true := by
  decide +kernel


theorem g_rl16 (u v t : ℝ) : eval RL16 u v t = chebKernel 16 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rs14 u v t
  have h1 := g_rl14 u v t
  have h2 := g_rl15 u v t
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [chebKernel_add_two, ← h1, ← h2]
  push_cast at h
  linarith


theorem g_rs15 : isZero (sumAll [mulP (scale 2 tauP) RL16, scale (-1) (mulP prodP RL15), scale (-1) RL17]) = true := by
  decide +kernel


theorem g_rl17 (u v t : ℝ) : eval RL17 u v t = chebKernel 17 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rs15 u v t
  have h1 := g_rl15 u v t
  have h2 := g_rl16 u v t
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [chebKernel_add_two, ← h1, ← h2]
  push_cast at h
  linarith


theorem g_rs16 : isZero (sumAll [mulP (scale 2 tauP) RL17, scale (-1) (mulP prodP RL16), scale (-1) RL18]) = true := by
  decide +kernel


theorem g_rl18 (u v t : ℝ) : eval RL18 u v t = chebKernel 18 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rs16 u v t
  have h1 := g_rl16 u v t
  have h2 := g_rl17 u v t
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [chebKernel_add_two, ← h1, ← h2]
  push_cast at h
  linarith


theorem g_rs17 : isZero (sumAll [mulP (scale 2 tauP) RL18, scale (-1) (mulP prodP RL17), scale (-1) RL19]) = true := by
  decide +kernel


theorem g_rl19 (u v t : ℝ) : eval RL19 u v t = chebKernel 19 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rs17 u v t
  have h1 := g_rl17 u v t
  have h2 := g_rl18 u v t
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [chebKernel_add_two, ← h1, ← h2]
  push_cast at h
  linarith


theorem g_rs18 : isZero (sumAll [mulP (scale 2 tauP) RL19, scale (-1) (mulP prodP RL18), scale (-1) RL20]) = true := by
  decide +kernel


theorem g_rl20 (u v t : ℝ) : eval RL20 u v t = chebKernel 20 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rs18 u v t
  have h1 := g_rl18 u v t
  have h2 := g_rl19 u v t
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [chebKernel_add_two, ← h1, ← h2]
  push_cast at h
  linarith


theorem g_rs19 : isZero (sumAll [mulP (scale 2 tauP) RL20, scale (-1) (mulP prodP RL19), scale (-1) RL21]) = true := by
  decide +kernel


theorem g_rl21 (u v t : ℝ) : eval RL21 u v t = chebKernel 21 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rs19 u v t
  have h1 := g_rl19 u v t
  have h2 := g_rl20 u v t
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [chebKernel_add_two, ← h1, ← h2]
  push_cast at h
  linarith


theorem g_rs20 : isZero (sumAll [mulP (scale 2 tauP) RL21, scale (-1) (mulP prodP RL20), scale (-1) RL22]) = true := by
  decide +kernel


theorem g_rl22 (u v t : ℝ) : eval RL22 u v t = chebKernel 22 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rs20 u v t
  have h1 := g_rl20 u v t
  have h2 := g_rl21 u v t
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [chebKernel_add_two, ← h1, ← h2]
  push_cast at h
  linarith


theorem g_rs21 : isZero (sumAll [mulP (scale 2 tauP) RL22, scale (-1) (mulP prodP RL21), scale (-1) RL23]) = true := by
  decide +kernel


theorem g_rl23 (u v t : ℝ) : eval RL23 u v t = chebKernel 23 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rs21 u v t
  have h1 := g_rl21 u v t
  have h2 := g_rl22 u v t
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [chebKernel_add_two, ← h1, ← h2]
  push_cast at h
  linarith


theorem g_rs22 : isZero (sumAll [mulP (scale 2 tauP) RL23, scale (-1) (mulP prodP RL22), scale (-1) RL24]) = true := by
  decide +kernel


theorem g_rl24 (u v t : ℝ) : eval RL24 u v t = chebKernel 24 (eval tauP u v t) (eval prodP u v t) := by
  have h := eval_eq_zero_of_isZero g_rs22 u v t
  have h1 := g_rl22 u v t
  have h2 := g_rl23 u v t
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [chebKernel_add_two, ← h1, ← h2]
  push_cast at h
  linarith


end MathlibExt.Geometry.BachocVallentin.PolyCheck.Tammes7
