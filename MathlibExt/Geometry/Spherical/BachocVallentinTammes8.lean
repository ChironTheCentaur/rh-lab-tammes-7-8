/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/

module

public import MathlibExt.Geometry.Spherical.BachocVallentinTammes8Data

/-!
# Bachoc–Vallentin certificate: `A(3, 653/2500) ≤ 7` on `S²` (generated)

GENERATED from an
exact rational certificate; do not edit by hand. The data is an SDP solution (Bachoc–Vallentin
three-point bound on `S²`, degree 7, every positive semidefinite block shifted by `10⁻⁹ I`),
rounded to rationals with an exact correction of the residual; every identity and every
sign is re-checked here by kernel evaluation.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false
set_option maxRecDepth 100000

set_option Elab.async false

namespace MathlibExt.Geometry.BachocVallentin.PolyCheck.Tammes8


theorem check_scalars : data.checkScalars2 = true := by decide +kernel

theorem check_g : isZero data.gCheckP2 = true := by decide +kernel

theorem check_objective : data.checkObjective2 7 = true := by decide +kernel

theorem check_pair : isZero data.pairP2 = true := by decide +kernel

theorem GF0_c0 : ldlCheckZ (GF0_Z.map (·.map (· * 1329227995784915872903807060280344576))) GF0W0 = true := by decide +kernel

theorem psd_GF0 : PSDForm GF0 :=
  psdZ_sound GF0_Z 25554681788495148669622453753775692107186629868785687410507776000000 1329227995784915872903807060280344576 GF0W0
    (psdZ_of_check (by decide) GF0_c0)

theorem GF1_c0 : ldlCheckZ (GF1_Z.map (·.map (· * 1329227995784915872903807060280344576))) GF1W0 = true := by decide +kernel

theorem psd_GF1 : PSDForm GF1 :=
  psdZ_sound GF1_Z 425911363141585811160374229229594868453110497813094790175129600000 1329227995784915872903807060280344576 GF1W0
    (psdZ_of_check (by decide) GF1_c0)

theorem GF2_c0 : ldlCheckZ (GF2_Z.map (·.map (· * 1329227995784915872903807060280344576))) GF2W0 = true := by decide +kernel

theorem psd_GF2 : PSDForm GF2 :=
  psdZ_sound GF2_Z 6814581810265372978565987667673517895249767965009516642802073600000 1329227995784915872903807060280344576 GF2W0
    (psdZ_of_check (by decide) GF2_c0)

theorem psd_GF3 : PSDForm GF3 :=
  psdForm_of_psdCheck (n := 12) (by decide +kernel)

theorem psd_GF4 : PSDForm GF4 :=
  psdForm_of_psdCheck (n := 11) (by decide +kernel)

theorem psd_GF5 : PSDForm GF5 :=
  psdForm_of_psdCheck (n := 10) (by decide +kernel)

theorem psd_GF6 : PSDForm GF6 :=
  psdForm_of_psdCheck (n := 9) (by decide +kernel)

theorem psd_GF7 : PSDForm GF7 :=
  psdForm_of_psdCheck (n := 8) (by decide +kernel)

theorem psd_GF8 : PSDForm GF8 :=
  psdForm_of_psdCheck (n := 7) (by decide +kernel)

theorem psd_GF9 : PSDForm GF9 :=
  psdForm_of_psdCheck (n := 6) (by decide +kernel)

theorem psd_GF10 : PSDForm GF10 :=
  psdForm_of_psdCheck (n := 5) (by decide +kernel)

theorem psd_GF11 : PSDForm GF11 :=
  psdForm_of_psdCheck (n := 4) (by decide +kernel)

theorem psd_GF12 : PSDForm GF12 :=
  psdForm_of_psdCheck (n := 3) (by decide +kernel)

theorem psd_GF13 : PSDForm GF13 :=
  psdForm_of_psdCheck (n := 2) (by decide +kernel)

theorem psd_GF14 : PSDForm GF14 :=
  psdForm_of_psdCheck (n := 1) (by decide +kernel)

theorem psd_F0 : PSDForm F0 :=
  psdForm_of_psdCheck (n := 8) (by decide +kernel)

theorem psd_F1 : PSDForm F1 :=
  psdForm_of_psdCheck (n := 7) (by decide +kernel)

theorem psd_F2 : PSDForm F2 :=
  psdForm_of_psdCheck (n := 6) (by decide +kernel)

theorem psd_F3 : PSDForm F3 :=
  psdForm_of_psdCheck (n := 5) (by decide +kernel)

theorem psd_F4 : PSDForm F4 :=
  psdForm_of_psdCheck (n := 4) (by decide +kernel)

theorem psd_F5 : PSDForm F5 :=
  psdForm_of_psdCheck (n := 3) (by decide +kernel)

theorem psd_F6 : PSDForm F6 :=
  psdForm_of_psdCheck (n := 2) (by decide +kernel)

theorem psd_F7 : PSDForm F7 :=
  psdForm_of_psdCheck (n := 1) (by decide +kernel)

theorem psd_T0 : PSDForm T0 :=
  psdForm_of_psdCheck (n := 8) (by decide +kernel)

theorem psd_T1 : PSDForm T1 :=
  psdForm_of_psdCheck (n := 7) (by decide +kernel)

theorem S0_0_c0 : ldlCheckZ (S0_0_Z.map (·.map (· * 1329227995784915872903807060280344576))) S0_0W0 = true := by decide +kernel

theorem psd_S0_0 : PSDForm S0_0 :=
  psdZ_sound S0_0_Z 10780881379521390844996972677374120107719359475893961876307968000000 1329227995784915872903807060280344576 S0_0W0
    (psdZ_of_check (by decide) S0_0_c0)

theorem psd_S0_1 : PSDForm S0_1 :=
  psdForm_of_psdCheck (n := 11) (by decide +kernel)

theorem S0_2_c0 : ldlCheckZ (S0_2_Z.map (·.map (· * 1329227995784915872903807060280344576))) S0_2W0 = true := by decide +kernel

theorem psd_S0_2 : PSDForm S0_2 :=
  psdZ_sound S0_2_Z 157064122662024924897974543668037880357216775581205738291200000 1329227995784915872903807060280344576 S0_2W0
    (psdZ_of_check (by decide) S0_2_c0)

theorem Su_0_c0 : ldlCheckZ (Su_0_Z.map (·.map (· * 1329227995784915872903807060280344576))) Su_0W0 = true := by decide +kernel

theorem psd_Su_0 : PSDForm Su_0 :=
  psdZ_sound Su_0_Z 4611686018427387904 1329227995784915872903807060280344576 Su_0W0
    (psdZ_of_check (by decide) Su_0_c0)

theorem Su_1_c0 : ldlCheckZ (Su_1_Z.map (·.map (· * 1329227995784915872903807060280344576))) Su_1W0 = true := by decide +kernel

theorem psd_Su_1 : PSDForm Su_1 :=
  psdZ_sound Su_1_Z 288230376151711744 1329227995784915872903807060280344576 Su_1W0
    (psdZ_of_check (by decide) Su_1_c0)

theorem Sg_0_c0 : ldlCheckZ (Sg_0_Z.map (·.map (· * 1329227995784915872903807060280344576))) Sg_0W0 = true := by decide +kernel

theorem psd_Sg_0 : PSDForm Sg_0 :=
  psdZ_sound Sg_0_Z 3593627126507130281665657559124706702573119825297987292102656000000 1329227995784915872903807060280344576 Sg_0W0
    (psdZ_of_check (by decide) Sg_0_c0)

theorem psd_Sg_1 : PSDForm Sg_1 :=
  psdForm_of_psdCheck (n := 4) (by decide +kernel)

theorem Sg_2_c0 : ldlCheckZ (Sg_2_Z.map (·.map (· * 1329227995784915872903807060280344576))) Sg_2W0 = true := by decide +kernel

theorem psd_Sg_2 : PSDForm Sg_2 :=
  psdZ_sound Sg_2_Z 74792439362869011856178354127637085884388940752955113472000000 1329227995784915872903807060280344576 Sg_2W0
    (psdZ_of_check (by decide) Sg_2_c0)


theorem blk_S0_0 : BlockEq (S0_0, S0_0B) G_S0_0 :=
  blockEqZ_sound S0_0_Z 10780881379521390844996972677374120107719359475893961876307968000000 S0_0BZ 1 G_S0_0Z
    (gramPZ_eval_of_isZero (by decide +kernel))

theorem blk_S0_1 : BlockEq (S0_1, S0_1B) G_S0_1 :=
  blockEqZ_sound S0_1_Z 4261197881026906423296 S0_1BZ 1 G_S0_1Z
    (gramPZ_eval_of_isZero (by decide +kernel))

theorem blk_S0_2 : BlockEq (S0_2, S0_2B) G_S0_2 :=
  blockEqZ_sound S0_2_Z 157064122662024924897974543668037880357216775581205738291200000 S0_2BZ 2 G_S0_2Z
    (gramPZ_eval_of_isZero (by decide +kernel))

theorem blk_Su_0 : BlockEq (Su_0, Su_0B) G_Su_0 :=
  blockEqZ_sound Su_0_Z 4611686018427387904 Su_0BZ 1 G_Su_0Z
    (gramPZ_eval_of_isZero (by decide +kernel))

theorem blk_Su_1 : BlockEq (Su_1, Su_1B) G_Su_1 :=
  blockEqZ_sound Su_1_Z 288230376151711744 Su_1BZ 1 G_Su_1Z
    (gramPZ_eval_of_isZero (by decide +kernel))

theorem blk_Sg_0 : BlockEq (Sg_0, Sg_0B) G_Sg_0 :=
  blockEqZ_sound Sg_0_Z 3593627126507130281665657559124706702573119825297987292102656000000 Sg_0BZ 1 G_Sg_0Z
    (gramPZ_eval_of_isZero (by decide +kernel))

theorem blk_Sg_1 : BlockEq (Sg_1, Sg_1B) G_Sg_1 :=
  blockEqZ_sound Sg_1_Z 692522586693231591260910686367010054485082784749584384000000 Sg_1BZ 1 G_Sg_1Z
    (gramPZ_eval_of_isZero (by decide +kernel))

theorem blk_Sg_2 : BlockEq (Sg_2, Sg_2B) G_Sg_2 :=
  blockEqZ_sound Sg_2_Z 74792439362869011856178354127637085884388940752955113472000000 Sg_2BZ 2 G_Sg_2Z
    (gramPZ_eval_of_isZero (by decide +kernel))


theorem check_triple_split : isZero (data.tripleSplitP [G_S0_0, G_S0_1, G_S0_2]
    [G_Su_0, G_Su_1] [G_Sg_0, G_Sg_1, G_Sg_2] KS) = true := by
  decide +kernel

theorem check_ks : isZero (sumAll [data.symKP2, scale (-1) KS]) = true := by decide +kernel

theorem triple_zero (u v t : ℝ) : eval data.tripleP2 u v t = 0 :=
  data.tripleP2_eval_zero_of_split (.cons blk_S0_0 (.cons blk_S0_1 (.cons blk_S0_2 .nil))) (.cons blk_Su_0 (.cons blk_Su_1 .nil)) (.cons blk_Sg_0 (.cons blk_Sg_1 (.cons blk_Sg_2 .nil))) check_ks check_triple_split u v t

/-- **`A(3, 653/2500) ≤ 7` on `S²`**: a Bachoc–Vallentin circle certificate. -/
theorem circleCert : BachocVallentinCircleCert2 (((653 / 2500 : ℚ) : ℚ) : ℝ) 7 :=
  data.circleCert2Of 7 (fun f h => by
      simp only [data, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [psd_GF0, psd_GF1, psd_GF2, psd_GF3, psd_GF4, psd_GF5, psd_GF6, psd_GF7, psd_GF8, psd_GF9, psd_GF10, psd_GF11, psd_GF12, psd_GF13, psd_GF14]) (fun f h => by
      simp only [data, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [psd_F0, psd_F1, psd_F2, psd_F3, psd_F4, psd_F5, psd_F6, psd_F7]) psd_T0 psd_T1 (fun x h => by
      simp only [data, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      exacts [psd_S0_0, psd_S0_1, psd_S0_2]) (fun x h => by
      simp only [data, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      exacts [psd_Su_0, psd_Su_1]) (fun x h => by
      simp only [data, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      exacts [psd_Sg_0, psd_Sg_1, psd_Sg_2]) check_scalars check_g
    check_pair triple_zero check_objective

end MathlibExt.Geometry.BachocVallentin.PolyCheck.Tammes8
