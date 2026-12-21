/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/

module

public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Blk1
public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Blk2
public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Flat00
public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Flat01
public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Flat02
public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Flat03
public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Flat04
public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Flat05
public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Flat06
public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Flat07
public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Flat08
public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Tri
public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7TwoF
public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7TwoP0
public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7TwoP1
public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7TwoP2
public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7TwoR

/-!
# Bachoc–Vallentin certificate: `A(3, 21/100) ≤ 6` on `S²` (generated)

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

open Flat

theorem g_k0 (u v t : ℝ) : eval (sumAll (kAux2 0 [GF0])) u v t = eval KG0 u v t := by
  have h := eval_eq_zero_of_isZero g_p0 u v t
  have hr := g_rl0 u v t
  change eval (sumAll [mulP (bfP GF0 (powsP GF0.length false) (powsP GF0.length true)) (chebRP 0)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 0).1, ← hr]
  push_cast at h
  linarith


theorem g_k1 (u v t : ℝ) : eval (sumAll (kAux2 1 [GF1])) u v t = eval KG1 u v t := by
  have h := eval_eq_zero_of_isZero g_p1 u v t
  have hr := g_rl1 u v t
  change eval (sumAll [mulP (bfP GF1 (powsP GF1.length false) (powsP GF1.length true)) (chebRP 1)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 1).1, ← hr]
  push_cast at h
  linarith


theorem g_k2 (u v t : ℝ) : eval (sumAll (kAux2 2 [GF2])) u v t = eval KG2 u v t := by
  have h := eval_eq_zero_of_isZero g_p2 u v t
  have hr := g_rl2 u v t
  change eval (sumAll [mulP (bfP GF2 (powsP GF2.length false) (powsP GF2.length true)) (chebRP 2)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 2).1, ← hr]
  push_cast at h
  linarith


theorem g_k3 (u v t : ℝ) : eval (sumAll (kAux2 3 [GF3])) u v t = eval KG3 u v t := by
  have h := eval_eq_zero_of_isZero g_p3 u v t
  have hr := g_rl3 u v t
  change eval (sumAll [mulP (bfP GF3 (powsP GF3.length false) (powsP GF3.length true)) (chebRP 3)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 3).1, ← hr]
  push_cast at h
  linarith


theorem g_k4 (u v t : ℝ) : eval (sumAll (kAux2 4 [GF4])) u v t = eval KG4 u v t := by
  have h := eval_eq_zero_of_isZero g_p4 u v t
  have hr := g_rl4 u v t
  change eval (sumAll [mulP (bfP GF4 (powsP GF4.length false) (powsP GF4.length true)) (chebRP 4)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 4).1, ← hr]
  push_cast at h
  linarith


theorem g_k5 (u v t : ℝ) : eval (sumAll (kAux2 5 [GF5])) u v t = eval KG5 u v t := by
  have h := eval_eq_zero_of_isZero g_p5 u v t
  have hr := g_rl5 u v t
  change eval (sumAll [mulP (bfP GF5 (powsP GF5.length false) (powsP GF5.length true)) (chebRP 5)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 5).1, ← hr]
  push_cast at h
  linarith


theorem g_k6 (u v t : ℝ) : eval (sumAll (kAux2 6 [GF6])) u v t = eval KG6 u v t := by
  have h := eval_eq_zero_of_isZero g_p6 u v t
  have hr := g_rl6 u v t
  change eval (sumAll [mulP (bfP GF6 (powsP GF6.length false) (powsP GF6.length true)) (chebRP 6)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 6).1, ← hr]
  push_cast at h
  linarith


theorem g_k7 (u v t : ℝ) : eval (sumAll (kAux2 7 [GF7])) u v t = eval KG7 u v t := by
  have h := eval_eq_zero_of_isZero g_p7 u v t
  have hr := g_rl7 u v t
  change eval (sumAll [mulP (bfP GF7 (powsP GF7.length false) (powsP GF7.length true)) (chebRP 7)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 7).1, ← hr]
  push_cast at h
  linarith


theorem g_k8 (u v t : ℝ) : eval (sumAll (kAux2 8 [GF8])) u v t = eval KG8 u v t := by
  have h := eval_eq_zero_of_isZero g_p8 u v t
  have hr := g_rl8 u v t
  change eval (sumAll [mulP (bfP GF8 (powsP GF8.length false) (powsP GF8.length true)) (chebRP 8)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 8).1, ← hr]
  push_cast at h
  linarith


theorem g_k9 (u v t : ℝ) : eval (sumAll (kAux2 9 [GF9])) u v t = eval KG9 u v t := by
  have h := eval_eq_zero_of_isZero g_p9 u v t
  have hr := g_rl9 u v t
  change eval (sumAll [mulP (bfP GF9 (powsP GF9.length false) (powsP GF9.length true)) (chebRP 9)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 9).1, ← hr]
  push_cast at h
  linarith


theorem g_k10 (u v t : ℝ) : eval (sumAll (kAux2 10 [GF10])) u v t = eval KG10 u v t := by
  have h := eval_eq_zero_of_isZero g_p10 u v t
  have hr := g_rl10 u v t
  change eval (sumAll [mulP (bfP GF10 (powsP GF10.length false) (powsP GF10.length true)) (chebRP 10)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 10).1, ← hr]
  push_cast at h
  linarith


theorem g_k11 (u v t : ℝ) : eval (sumAll (kAux2 11 [GF11])) u v t = eval KG11 u v t := by
  have h := eval_eq_zero_of_isZero g_p11 u v t
  have hr := g_rl11 u v t
  change eval (sumAll [mulP (bfP GF11 (powsP GF11.length false) (powsP GF11.length true)) (chebRP 11)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 11).1, ← hr]
  push_cast at h
  linarith


theorem g_k12 (u v t : ℝ) : eval (sumAll (kAux2 12 [GF12])) u v t = eval KG12 u v t := by
  have h := eval_eq_zero_of_isZero g_p12 u v t
  have hr := g_rl12 u v t
  change eval (sumAll [mulP (bfP GF12 (powsP GF12.length false) (powsP GF12.length true)) (chebRP 12)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 12).1, ← hr]
  push_cast at h
  linarith


theorem g_k13 (u v t : ℝ) : eval (sumAll (kAux2 13 [GF13])) u v t = eval KG13 u v t := by
  have h := eval_eq_zero_of_isZero g_p13 u v t
  have hr := g_rl13 u v t
  change eval (sumAll [mulP (bfP GF13 (powsP GF13.length false) (powsP GF13.length true)) (chebRP 13)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 13).1, ← hr]
  push_cast at h
  linarith


theorem g_k14 (u v t : ℝ) : eval (sumAll (kAux2 14 [GF14])) u v t = eval KG14 u v t := by
  have h := eval_eq_zero_of_isZero g_p14 u v t
  have hr := g_rl14 u v t
  change eval (sumAll [mulP (bfP GF14 (powsP GF14.length false) (powsP GF14.length true)) (chebRP 14)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 14).1, ← hr]
  push_cast at h
  linarith


theorem g_k15 (u v t : ℝ) : eval (sumAll (kAux2 15 [GF15])) u v t = eval KG15 u v t := by
  have h := eval_eq_zero_of_isZero g_p15 u v t
  have hr := g_rl15 u v t
  change eval (sumAll [mulP (bfP GF15 (powsP GF15.length false) (powsP GF15.length true)) (chebRP 15)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 15).1, ← hr]
  push_cast at h
  linarith


theorem g_k16 (u v t : ℝ) : eval (sumAll (kAux2 16 [GF16])) u v t = eval KG16 u v t := by
  have h := eval_eq_zero_of_isZero g_p16 u v t
  have hr := g_rl16 u v t
  change eval (sumAll [mulP (bfP GF16 (powsP GF16.length false) (powsP GF16.length true)) (chebRP 16)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 16).1, ← hr]
  push_cast at h
  linarith


theorem g_k17 (u v t : ℝ) : eval (sumAll (kAux2 17 [GF17])) u v t = eval KG17 u v t := by
  have h := eval_eq_zero_of_isZero g_p17 u v t
  have hr := g_rl17 u v t
  change eval (sumAll [mulP (bfP GF17 (powsP GF17.length false) (powsP GF17.length true)) (chebRP 17)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 17).1, ← hr]
  push_cast at h
  linarith


theorem g_k18 (u v t : ℝ) : eval (sumAll (kAux2 18 [GF18])) u v t = eval KG18 u v t := by
  have h := eval_eq_zero_of_isZero g_p18 u v t
  have hr := g_rl18 u v t
  change eval (sumAll [mulP (bfP GF18 (powsP GF18.length false) (powsP GF18.length true)) (chebRP 18)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 18).1, ← hr]
  push_cast at h
  linarith


theorem g_k19 (u v t : ℝ) : eval (sumAll (kAux2 19 [GF19])) u v t = eval KG19 u v t := by
  have h := eval_eq_zero_of_isZero g_p19 u v t
  have hr := g_rl19 u v t
  change eval (sumAll [mulP (bfP GF19 (powsP GF19.length false) (powsP GF19.length true)) (chebRP 19)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 19).1, ← hr]
  push_cast at h
  linarith


theorem g_k20 (u v t : ℝ) : eval (sumAll (kAux2 20 [GF20])) u v t = eval KG20 u v t := by
  have h := eval_eq_zero_of_isZero g_p20 u v t
  have hr := g_rl20 u v t
  change eval (sumAll [mulP (bfP GF20 (powsP GF20.length false) (powsP GF20.length true)) (chebRP 20)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 20).1, ← hr]
  push_cast at h
  linarith


theorem g_k21 (u v t : ℝ) : eval (sumAll (kAux2 21 [GF21])) u v t = eval KG21 u v t := by
  have h := eval_eq_zero_of_isZero g_p21 u v t
  have hr := g_rl21 u v t
  change eval (sumAll [mulP (bfP GF21 (powsP GF21.length false) (powsP GF21.length true)) (chebRP 21)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 21).1, ← hr]
  push_cast at h
  linarith


theorem g_k22 (u v t : ℝ) : eval (sumAll (kAux2 22 [GF22])) u v t = eval KG22 u v t := by
  have h := eval_eq_zero_of_isZero g_p22 u v t
  have hr := g_rl22 u v t
  change eval (sumAll [mulP (bfP GF22 (powsP GF22.length false) (powsP GF22.length true)) (chebRP 22)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 22).1, ← hr]
  push_cast at h
  linarith


theorem g_k23 (u v t : ℝ) : eval (sumAll (kAux2 23 [GF23])) u v t = eval KG23 u v t := by
  have h := eval_eq_zero_of_isZero g_p23 u v t
  have hr := g_rl23 u v t
  change eval (sumAll [mulP (bfP GF23 (powsP GF23.length false) (powsP GF23.length true)) (chebRP 23)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 23).1, ← hr]
  push_cast at h
  linarith


theorem g_k24 (u v t : ℝ) : eval (sumAll (kAux2 24 [GF24])) u v t = eval KG24 u v t := by
  have h := eval_eq_zero_of_isZero g_p24 u v t
  have hr := g_rl24 u v t
  change eval (sumAll [mulP (bfP GF24 (powsP GF24.length false) (powsP GF24.length true)) (chebRP 24)]) u v t = _
  simp only [eval_sumAll, eval_scale, eval_mulP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [chebRP, (eval_chebRPair tauP prodP u v t 24).1, ← hr]
  push_cast at h
  linarith



theorem g_eq (u v t : ℝ) : eval data.gCheckP2 u v t = 0 := by
  have hk : eval (sumAll (kAux2 0 data.GF)) u v t = eval (sumAll (kAux2 0 [GF0])) u v t + eval (sumAll (kAux2 1 [GF1])) u v t + eval (sumAll (kAux2 2 [GF2])) u v t + eval (sumAll (kAux2 3 [GF3])) u v t + eval (sumAll (kAux2 4 [GF4])) u v t + eval (sumAll (kAux2 5 [GF5])) u v t + eval (sumAll (kAux2 6 [GF6])) u v t + eval (sumAll (kAux2 7 [GF7])) u v t + eval (sumAll (kAux2 8 [GF8])) u v t + eval (sumAll (kAux2 9 [GF9])) u v t + eval (sumAll (kAux2 10 [GF10])) u v t + eval (sumAll (kAux2 11 [GF11])) u v t + eval (sumAll (kAux2 12 [GF12])) u v t + eval (sumAll (kAux2 13 [GF13])) u v t + eval (sumAll (kAux2 14 [GF14])) u v t + eval (sumAll (kAux2 15 [GF15])) u v t + eval (sumAll (kAux2 16 [GF16])) u v t + eval (sumAll (kAux2 17 [GF17])) u v t + eval (sumAll (kAux2 18 [GF18])) u v t + eval (sumAll (kAux2 19 [GF19])) u v t + eval (sumAll (kAux2 20 [GF20])) u v t + eval (sumAll (kAux2 21 [GF21])) u v t + eval (sumAll (kAux2 22 [GF22])) u v t + eval (sumAll (kAux2 23 [GF23])) u v t + eval (sumAll (kAux2 24 [GF24])) u v t := by
    rw [show data.GF = [GF0] ++ ([GF1] ++ ([GF2] ++ ([GF3] ++ ([GF4] ++ ([GF5] ++ ([GF6] ++ ([GF7] ++ ([GF8] ++ ([GF9] ++ ([GF10] ++ ([GF11] ++ ([GF12] ++ ([GF13] ++ ([GF14] ++ ([GF15] ++ ([GF16] ++ ([GF17] ++ ([GF18] ++ ([GF19] ++ ([GF20] ++ ([GF21] ++ ([GF22] ++ ([GF23] ++ ([GF24])))))))))))))))))))))))) from rfl]
    simp only [BVData.eval_sumAll_kAux2_append, List.length_cons, List.length_nil, Nat.reduceAdd]
    ring
  have hf := eval_eq_zero_of_isZero g_fin u v t
  have hg0 := g_k0 u v t
  have hg1 := g_k1 u v t
  have hg2 := g_k2 u v t
  have hg3 := g_k3 u v t
  have hg4 := g_k4 u v t
  have hg5 := g_k5 u v t
  have hg6 := g_k6 u v t
  have hg7 := g_k7 u v t
  have hg8 := g_k8 u v t
  have hg9 := g_k9 u v t
  have hg10 := g_k10 u v t
  have hg11 := g_k11 u v t
  have hg12 := g_k12 u v t
  have hg13 := g_k13 u v t
  have hg14 := g_k14 u v t
  have hg15 := g_k15 u v t
  have hg16 := g_k16 u v t
  have hg17 := g_k17 u v t
  have hg18 := g_k18 u v t
  have hg19 := g_k19 u v t
  have hg20 := g_k20 u v t
  have hg21 := g_k21 u v t
  have hg22 := g_k22 u v t
  have hg23 := g_k23 u v t
  have hg24 := g_k24 u v t
  rw [hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10, hg11, hg12, hg13, hg14, hg15, hg16, hg17, hg18, hg19, hg20, hg21, hg22, hg23, hg24] at hk
  have e : eval data.gCheckP2 u v t =
      eval (relabS fT data.gP2) u v t - eval (sumAll (kAux2 0 data.GF)) u v t := by
    simp only [BVData.gCheckP2, eval_sumAll, eval_scale, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    push_cast
    ring
  rw [e, hk]
  simp only [eval_sumAll, eval_scale, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hf
  push_cast at hf
  linarith


theorem psd_GF0 : PSDForm GF0 :=
  Flat.psdN_sound GF0Num 348449143727040986586495598010130648530944 6277101735386680763835789423207666416102355444464034512896 _ _ (by decide) (by decide)
    (GF0_f0)


theorem psd_GF1 : PSDForm GF1 :=
  Flat.psdN_sound GF1Num 87112285931760246646623899502532662132736 1329227995784915872903807060280344576 _ _ (by decide) (by decide)
    (GF1_f0)


theorem psd_GF2 : PSDForm GF2 :=
  Flat.psdN_sound GF2Num 43556142965880123323311949751266331066368 1329227995784915872903807060280344576 _ _ (by decide) (by decide)
    (GF2_f0)


theorem psd_GF3 : PSDForm GF3 :=
  Flat.psdN_sound GF3Num 87112285931760246646623899502532662132736 1329227995784915872903807060280344576 _ _ (by decide) (by decide)
    (GF3_f0)


theorem psd_GF4 : PSDForm GF4 :=
  Flat.psdN_sound GF4Num 87112285931760246646623899502532662132736 1329227995784915872903807060280344576 _ _ (by decide) (by decide)
    (GF4_f0)


theorem psd_GF5 : PSDForm GF5 :=
  Flat.psdN_sound GF5Num 87112285931760246646623899502532662132736 1329227995784915872903807060280344576 _ _ (by decide) (by decide)
    (GF5_f0)


theorem psd_GF6 : PSDForm GF6 :=
  Flat.psdN_sound GF6Num 43556142965880123323311949751266331066368 1329227995784915872903807060280344576 _ _ (by decide) (by decide)
    (GF6_f0)


theorem psd_GF7 : PSDForm GF7 :=
  Flat.psdN_sound GF7Num 87112285931760246646623899502532662132736 1329227995784915872903807060280344576 _ _ (by decide) (by decide)
    (GF7_f0)


theorem psd_GF8 : PSDForm GF8 :=
  Flat.psdN_sound GF8Num 696898287454081973172991196020261297061888 1329227995784915872903807060280344576 _ _ (by decide) (by decide)
    (GF8_f0)


theorem psd_GF9 : PSDForm GF9 :=
  Flat.psdN_sound GF9Num 174224571863520493293247799005065324265472 1329227995784915872903807060280344576 _ _ (by decide) (by decide)
    (GF9_f0)


theorem psd_GF10 : PSDForm GF10 :=
  Flat.psdN_sound GF10Num 87112285931760246646623899502532662132736 1329227995784915872903807060280344576 _ _ (by decide) (by decide)
    (GF10_f0)


theorem psd_GF11 : PSDForm GF11 :=
  Flat.psdN_sound GF11Num 174224571863520493293247799005065324265472 1329227995784915872903807060280344576 _ _ (by decide) (by decide)
    (GF11_f0)


theorem psd_GF12 : PSDForm GF12 :=
  Flat.psdN_sound GF12Num 174224571863520493293247799005065324265472 1329227995784915872903807060280344576 _ _ (by decide) (by decide)
    (GF12_f0)


theorem psd_GF13 : PSDForm GF13 :=
  psdForm_of_psdCheck (n := 12) (by decide +kernel)


theorem psd_GF14 : PSDForm GF14 :=
  psdForm_of_psdCheck (n := 11) (by decide +kernel)


theorem psd_GF15 : PSDForm GF15 :=
  psdForm_of_psdCheck (n := 10) (by decide +kernel)


theorem psd_GF16 : PSDForm GF16 :=
  psdForm_of_psdCheck (n := 9) (by decide +kernel)


theorem psd_GF17 : PSDForm GF17 :=
  psdForm_of_psdCheck (n := 8) (by decide +kernel)


theorem psd_GF18 : PSDForm GF18 :=
  psdForm_of_psdCheck (n := 7) (by decide +kernel)


theorem psd_GF19 : PSDForm GF19 :=
  psdForm_of_psdCheck (n := 6) (by decide +kernel)


theorem psd_GF20 : PSDForm GF20 :=
  psdForm_of_psdCheck (n := 5) (by decide +kernel)


theorem psd_GF21 : PSDForm GF21 :=
  psdForm_of_psdCheck (n := 4) (by decide +kernel)


theorem psd_GF22 : PSDForm GF22 :=
  psdForm_of_psdCheck (n := 3) (by decide +kernel)


theorem psd_GF23 : PSDForm GF23 :=
  psdForm_of_psdCheck (n := 2) (by decide +kernel)


theorem psd_GF24 : PSDForm GF24 :=
  psdForm_of_psdCheck (n := 1) (by decide +kernel)


theorem psd_F0 : PSDForm F0 :=
  Flat.psdN_sound F0Num 686057274227797159255933961436894405119180800 1329227995784915872903807060280344576 _ _ (by decide) (by decide)
    (F0_f0)


theorem psd_F1 : PSDForm F1 :=
  psdForm_of_psdCheck (n := 12) (by decide +kernel)


theorem psd_F2 : PSDForm F2 :=
  psdForm_of_psdCheck (n := 11) (by decide +kernel)


theorem psd_F3 : PSDForm F3 :=
  psdForm_of_psdCheck (n := 10) (by decide +kernel)


theorem psd_F4 : PSDForm F4 :=
  psdForm_of_psdCheck (n := 9) (by decide +kernel)


theorem psd_F5 : PSDForm F5 :=
  psdForm_of_psdCheck (n := 8) (by decide +kernel)


theorem psd_F6 : PSDForm F6 :=
  psdForm_of_psdCheck (n := 7) (by decide +kernel)


theorem psd_F7 : PSDForm F7 :=
  psdForm_of_psdCheck (n := 6) (by decide +kernel)


theorem psd_F8 : PSDForm F8 :=
  psdForm_of_psdCheck (n := 5) (by decide +kernel)


theorem psd_F9 : PSDForm F9 :=
  psdForm_of_psdCheck (n := 4) (by decide +kernel)


theorem psd_F10 : PSDForm F10 :=
  psdForm_of_psdCheck (n := 3) (by decide +kernel)


theorem psd_F11 : PSDForm F11 :=
  psdForm_of_psdCheck (n := 2) (by decide +kernel)


theorem psd_F12 : PSDForm F12 :=
  psdForm_of_psdCheck (n := 1) (by decide +kernel)


theorem psd_T0 : PSDForm T0 :=
  Flat.psdN_sound T0Num 343028637113898579627966980718447202559590400 1329227995784915872903807060280344576 _ _ (by decide) (by decide)
    (T0_f0)


theorem psd_T1 : PSDForm T1 :=
  psdForm_of_psdCheck (n := 12) (by decide +kernel)


theorem psd_S0_0 : PSDForm S0_0 :=
  Flat.psdN_sound S0_0Num 36226183729152741100776964678615000280746670807428839009415394610275942400000000000000 6277101735386680763835789423207666416102355444464034512896 _ _ (by decide) (by decide)
    (chkN_of_runN _ _ _ _ _ _ _ _ S0_0_f0
      (chkN_of_runN _ _ _ _ _ _ _ _ S0_0_f1
      (S0_0_f2)))


theorem psd_S0_1 : PSDForm S0_1 :=
  Flat.psdN_sound S0_1Num 1877707451588064800966991622963200 6277101735386680763835789423207666416102355444464034512896 _ _ (by decide) (by decide)
    (S0_1_f0)


theorem psd_S0_2 : PSDForm S0_2 :=
  Flat.psdN_sound S0_2Num 79228162514264337593543950336 6277101735386680763835789423207666416102355444464034512896 _ _ (by decide) (by decide)
    (chkN_of_runN _ _ _ _ _ _ _ _ S0_2_f0
      (chkN_of_runN _ _ _ _ _ _ _ _ S0_2_f1
      (chkN_of_runN _ _ _ _ _ _ _ _ S0_2_f2
      (chkN_of_runN _ _ _ _ _ _ _ _ S0_2_f3
      (chkN_of_runN _ _ _ _ _ _ _ _ S0_2_f4
      (chkN_of_runN _ _ _ _ _ _ _ _ S0_2_f5
      (chkN_of_runN _ _ _ _ _ _ _ _ S0_2_f6
      (chkN_of_runN _ _ _ _ _ _ _ _ S0_2_f7
      (chkN_of_runN _ _ _ _ _ _ _ _ S0_2_f8
      (S0_2_f9))))))))))


theorem psd_Su_0 : PSDForm Su_0 :=
  Flat.psdN_sound Su_0Num 859595029412607166383244422814230665189998309933056000000000000 6277101735386680763835789423207666416102355444464034512896 _ _ (by decide) (by decide)
    (chkN_of_runN _ _ _ _ _ _ _ _ Su_0_f0
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_0_f1
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_0_f2
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_0_f3
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_0_f4
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_0_f5
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_0_f6
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_0_f7
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_0_f8
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_0_f9
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_0_f10
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_0_f11
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_0_f12
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_0_f13
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_0_f14
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_0_f15
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_0_f16
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_0_f17
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_0_f18
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_0_f19
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_0_f20
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_0_f21
      (Su_0_f22)))))))))))))))))))))))


theorem psd_Su_1 : PSDForm Su_1 :=
  Flat.psdN_sound Su_1Num 79228162514264337593543950336 6277101735386680763835789423207666416102355444464034512896 _ _ (by decide) (by decide)
    (chkN_of_runN _ _ _ _ _ _ _ _ Su_1_f0
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_1_f1
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_1_f2
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_1_f3
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_1_f4
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_1_f5
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_1_f6
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_1_f7
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_1_f8
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_1_f9
      (chkN_of_runN _ _ _ _ _ _ _ _ Su_1_f10
      (Su_1_f11))))))))))))


theorem psd_Sg_0 : PSDForm Sg_0 :=
  Flat.psdN_sound Sg_0Num 44562368558689304639100131695898551910400 6277101735386680763835789423207666416102355444464034512896 _ _ (by decide) (by decide)
    (Sg_0_f0)


theorem psd_Sg_1 : PSDForm Sg_1 :=
  Flat.psdN_sound Sg_1Num 79228162514264337593543950336 6277101735386680763835789423207666416102355444464034512896 _ _ (by decide) (by decide)
    (Sg_1_f0)


theorem psd_Sg_2 : PSDForm Sg_2 :=
  Flat.psdN_sound Sg_2Num 79228162514264337593543950336 6277101735386680763835789423207666416102355444464034512896 _ _ (by decide) (by decide)
    (chkN_of_runN _ _ _ _ _ _ _ _ Sg_2_f0
      (chkN_of_runN _ _ _ _ _ _ _ _ Sg_2_f1
      (Sg_2_f2)))



theorem blk_S0_0 : BlockEq (S0_0, S0_0B) G_S0_0 :=
  blockEqZ_sound S0_0_Z 36226183729152741100776964678615000280746670807428839009415394610275942400000000000000 S0_0BZ 1 G_S0_0Z
    (gramPZ_eval_of_chunks S0_0_Z S0_0BZ [26, 26, 25] [G_S0_0_P0Z, G_S0_0_P1Z, G_S0_0_P2Z, G_S0_0_P3Z] G_S0_0Z
      (.cons blk_S0_0_p0 (.cons blk_S0_0_p1 (.cons blk_S0_0_p2 (.cons blk_S0_0_p3 .nil)))) blk_S0_0_sum)


theorem blk_S0_1 : BlockEq (S0_1, S0_1B) G_S0_1 :=
  blockEqZ_sound S0_1_Z 1877707451588064800966991622963200 S0_1BZ 1 G_S0_1Z
    (gramPZ_eval_of_isZero (by decide +kernel))


theorem blk_S0_2 : BlockEq (S0_2, S0_2B) G_S0_2 :=
  blockEqZ_sound S0_2_Z 79228162514264337593543950336 S0_2BZ 2 G_S0_2Z
    (gramPZ_eval_of_chunks S0_2_Z S0_2BZ [19, 19, 19, 19, 19, 19, 18] [G_S0_2_P0Z, G_S0_2_P1Z, G_S0_2_P2Z, G_S0_2_P3Z, G_S0_2_P4Z, G_S0_2_P5Z, G_S0_2_P6Z, G_S0_2_P7Z] G_S0_2Z
      (.cons blk_S0_2_p0 (.cons blk_S0_2_p1 (.cons blk_S0_2_p2 (.cons blk_S0_2_p3 (.cons blk_S0_2_p4 (.cons blk_S0_2_p5 (.cons blk_S0_2_p6 (.cons blk_S0_2_p7 .nil)))))))) blk_S0_2_sum)


theorem blk_Su_0 : BlockEq (Su_0, Su_0B) G_Su_0 :=
  blockEqZ_sound Su_0_Z 859595029412607166383244422814230665189998309933056000000000000 Su_0BZ 1 G_Su_0Z
    (gramPZ_eval_of_chunks Su_0_Z Su_0BZ [15, 15, 15, 15, 15, 15, 15, 14, 14, 14, 14, 14, 14] [G_Su_0_P0Z, G_Su_0_P1Z, G_Su_0_P2Z, G_Su_0_P3Z, G_Su_0_P4Z, G_Su_0_P5Z, G_Su_0_P6Z, G_Su_0_P7Z, G_Su_0_P8Z, G_Su_0_P9Z, G_Su_0_P10Z, G_Su_0_P11Z, G_Su_0_P12Z, G_Su_0_P13Z] G_Su_0Z
      (.cons blk_Su_0_p0 (.cons blk_Su_0_p1 (.cons blk_Su_0_p2 (.cons blk_Su_0_p3 (.cons blk_Su_0_p4 (.cons blk_Su_0_p5 (.cons blk_Su_0_p6 (.cons blk_Su_0_p7 (.cons blk_Su_0_p8 (.cons blk_Su_0_p9 (.cons blk_Su_0_p10 (.cons blk_Su_0_p11 (.cons blk_Su_0_p12 (.cons blk_Su_0_p13 .nil)))))))))))))) blk_Su_0_sum)


theorem blk_Su_1 : BlockEq (Su_1, Su_1B) G_Su_1 :=
  blockEqZ_sound Su_1_Z 79228162514264337593543950336 Su_1BZ 1 G_Su_1Z
    (gramPZ_eval_of_chunks Su_1_Z Su_1BZ [18, 18, 18, 18, 18, 18, 18, 18] [G_Su_1_P0Z, G_Su_1_P1Z, G_Su_1_P2Z, G_Su_1_P3Z, G_Su_1_P4Z, G_Su_1_P5Z, G_Su_1_P6Z, G_Su_1_P7Z, G_Su_1_P8Z] G_Su_1Z
      (.cons blk_Su_1_p0 (.cons blk_Su_1_p1 (.cons blk_Su_1_p2 (.cons blk_Su_1_p3 (.cons blk_Su_1_p4 (.cons blk_Su_1_p5 (.cons blk_Su_1_p6 (.cons blk_Su_1_p7 (.cons blk_Su_1_p8 .nil))))))))) blk_Su_1_sum)


theorem blk_Sg_0 : BlockEq (Sg_0, Sg_0B) G_Sg_0 :=
  blockEqZ_sound Sg_0_Z 44562368558689304639100131695898551910400 Sg_0BZ 1 G_Sg_0Z
    (gramPZ_eval_of_chunks Sg_0_Z Sg_0BZ [34] [G_Sg_0_P0Z, G_Sg_0_P1Z] G_Sg_0Z
      (.cons blk_Sg_0_p0 (.cons blk_Sg_0_p1 .nil)) blk_Sg_0_sum)


theorem blk_Sg_1 : BlockEq (Sg_1, Sg_1B) G_Sg_1 :=
  blockEqZ_sound Sg_1_Z 79228162514264337593543950336 Sg_1BZ 1 G_Sg_1Z
    (gramPZ_eval_of_isZero (by decide +kernel))


theorem blk_Sg_2 : BlockEq (Sg_2, Sg_2B) G_Sg_2 :=
  blockEqZ_sound Sg_2_Z 79228162514264337593543950336 Sg_2BZ 2 G_Sg_2Z
    (gramPZ_eval_of_chunks Sg_2_Z Sg_2BZ [32, 31] [G_Sg_2_P0Z, G_Sg_2_P1Z, G_Sg_2_P2Z] G_Sg_2Z
      (.cons blk_Sg_2_p0 (.cons blk_Sg_2_p1 (.cons blk_Sg_2_p2 .nil))) blk_Sg_2_sum)



theorem triple_zero (u v t : ℝ) : eval data.tripleP2 u v t = 0 :=
  data.tripleP2_eval_zero_of_sos (.cons blk_S0_0 (.cons blk_S0_1 (.cons blk_S0_2 .nil))) (.cons blk_Su_0 (.cons blk_Su_1 .nil)) (.cons blk_Sg_0 (.cons blk_Sg_1 (.cons blk_Sg_2 .nil))) check_ks spl_eq check_triple_split u v t


/-- **`A(3, 21/100) ≤ 6` on `S²`**: a Bachoc–Vallentin circle certificate. -/
theorem circleCert : BachocVallentinCircleCert2 (((21 / 100 : ℚ) : ℚ) : ℝ) 6 :=
  data.circleCert2Of' 6 (fun f h => by
      simp only [data, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [psd_GF0, psd_GF1, psd_GF2, psd_GF3, psd_GF4, psd_GF5, psd_GF6, psd_GF7, psd_GF8, psd_GF9, psd_GF10, psd_GF11, psd_GF12, psd_GF13, psd_GF14, psd_GF15, psd_GF16, psd_GF17, psd_GF18, psd_GF19, psd_GF20, psd_GF21, psd_GF22, psd_GF23, psd_GF24]) (fun f h => by
      simp only [data, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [psd_F0, psd_F1, psd_F2, psd_F3, psd_F4, psd_F5, psd_F6, psd_F7, psd_F8, psd_F9, psd_F10, psd_F11, psd_F12]) psd_T0 psd_T1 (fun x h => by
      simp only [data, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      exacts [psd_S0_0, psd_S0_1, psd_S0_2]) (fun x h => by
      simp only [data, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      exacts [psd_Su_0, psd_Su_1]) (fun x h => by
      simp only [data, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      exacts [psd_Sg_0, psd_Sg_1, psd_Sg_2]) check_scalars g_eq
    check_pair triple_zero check_objective

end MathlibExt.Geometry.BachocVallentin.PolyCheck.Tammes7
