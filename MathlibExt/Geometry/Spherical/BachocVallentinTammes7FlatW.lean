/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/

module

public import MathlibExt.Geometry.Spherical.BachocVallentinTammes7Data
public import MathlibExt.Geometry.Spherical.BachocVallentinFlatCheck
import MathlibExt.Geometry.Spherical.BachocVallentinTammes7TwoR

/-!
# Bachoc–Vallentin certificate: `A(3, 21/100) ≤ 6` on `S²` (generated, part `FlatW`)

GENERATED from the data of `BachocVallentinTammes7Data`;
do not edit by hand. The witnesses of the flat checks.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false
set_option maxRecDepth 100000

set_option Elab.async false

namespace MathlibExt.Geometry.BachocVallentin.PolyCheck.Tammes7

open Flat

/-- The rounded `LDLᵀ` columns of block `GF0` (the flat check's witness). -/
def GF0Wf : List (ℕ × List ℕ) := GF0W0Num ++ GF0W1Num ++ GF0W2Num

/-- The rounded `LDLᵀ` columns of block `GF1` (the flat check's witness). -/
def GF1Wf : List (ℕ × List ℕ) := GF1W0Num ++ GF1W1Num ++ GF1W2Num

/-- The rounded `LDLᵀ` columns of block `GF2` (the flat check's witness). -/
def GF2Wf : List (ℕ × List ℕ) := GF2W0Num ++ GF2W1Num ++ GF2W2Num

/-- The rounded `LDLᵀ` columns of block `GF3` (the flat check's witness). -/
def GF3Wf : List (ℕ × List ℕ) := GF3W0Num ++ GF3W1Num ++ GF3W2Num

/-- The rounded `LDLᵀ` columns of block `GF4` (the flat check's witness). -/
def GF4Wf : List (ℕ × List ℕ) := GF4W0Num ++ GF4W1Num ++ GF4W2Num

/-- The rounded `LDLᵀ` columns of block `GF5` (the flat check's witness). -/
def GF5Wf : List (ℕ × List ℕ) := GF5W0Num ++ GF5W1Num

/-- The rounded `LDLᵀ` columns of block `GF6` (the flat check's witness). -/
def GF6Wf : List (ℕ × List ℕ) := GF6W0Num ++ GF6W1Num

/-- The rounded `LDLᵀ` columns of block `GF7` (the flat check's witness). -/
def GF7Wf : List (ℕ × List ℕ) := GF7W0Num ++ GF7W1Num

/-- The rounded `LDLᵀ` columns of block `GF8` (the flat check's witness). -/
def GF8Wf : List (ℕ × List ℕ) := GF8W0Num ++ GF8W1Num

/-- The rounded `LDLᵀ` columns of block `GF9` (the flat check's witness). -/
def GF9Wf : List (ℕ × List ℕ) := GF9W0Num ++ GF9W1Num

/-- The rounded `LDLᵀ` columns of block `GF10` (the flat check's witness). -/
def GF10Wf : List (ℕ × List ℕ) := GF10W0Num ++ GF10W1Num

/-- The rounded `LDLᵀ` columns of block `GF11` (the flat check's witness). -/
def GF11Wf : List (ℕ × List ℕ) := GF11W0Num ++ GF11W1Num

/-- The rounded `LDLᵀ` columns of block `GF12` (the flat check's witness). -/
def GF12Wf : List (ℕ × List ℕ) := GF12W0Num ++ GF12W1Num

/-- The rounded `LDLᵀ` columns of block `F0` (the flat check's witness). -/
def F0Wf : List (ℕ × List ℕ) := F0W0Num ++ F0W1Num

/-- The rounded `LDLᵀ` columns of block `T0` (the flat check's witness). -/
def T0Wf : List (ℕ × List ℕ) := T0W0Num ++ T0W1Num

/-- The rounded `LDLᵀ` columns of block `S0_0` (the flat check's witness). -/
def S0_0Wf : List (ℕ × List ℕ) := S0_0W0Num ++ S0_0W1Num ++ S0_0W2Num ++ S0_0W3Num ++ S0_0W4Num ++ S0_0W5Num ++ S0_0W6Num ++ S0_0W7Num ++ S0_0W8Num ++ S0_0W9Num ++ S0_0W10Num

/-- The rounded `LDLᵀ` columns of block `S0_1` (the flat check's witness). -/
def S0_1Wf : List (ℕ × List ℕ) := S0_1W0Num ++ S0_1W1Num ++ S0_1W2Num ++ S0_1W3Num ++ S0_1W4Num ++ S0_1W5Num

/-- The rounded `LDLᵀ` columns of block `S0_2` (the flat check's witness). -/
def S0_2Wf : List (ℕ × List ℕ) := S0_2W0Num ++ S0_2W1Num ++ S0_2W2Num ++ S0_2W3Num ++ S0_2W4Num ++ S0_2W5Num ++ S0_2W6Num ++ S0_2W7Num ++ S0_2W8Num ++ S0_2W9Num ++ S0_2W10Num ++ S0_2W11Num ++ S0_2W12Num ++ S0_2W13Num ++ S0_2W14Num

/-- The rounded `LDLᵀ` columns of block `Su_0` (the flat check's witness). -/
def Su_0Wf : List (ℕ × List ℕ) := Su_0W0Num ++ Su_0W1Num ++ Su_0W2Num ++ Su_0W3Num ++ Su_0W4Num ++ Su_0W5Num ++ Su_0W6Num ++ Su_0W7Num ++ Su_0W8Num ++ Su_0W9Num ++ Su_0W10Num ++ Su_0W11Num ++ Su_0W12Num ++ Su_0W13Num ++ Su_0W14Num ++ Su_0W15Num ++ Su_0W16Num ++ Su_0W17Num ++ Su_0W18Num ++ Su_0W19Num ++ Su_0W20Num

/-- The rounded `LDLᵀ` columns of block `Su_1` (the flat check's witness). -/
def Su_1Wf : List (ℕ × List ℕ) := Su_1W0Num ++ Su_1W1Num ++ Su_1W2Num ++ Su_1W3Num ++ Su_1W4Num ++ Su_1W5Num ++ Su_1W6Num ++ Su_1W7Num ++ Su_1W8Num ++ Su_1W9Num ++ Su_1W10Num ++ Su_1W11Num ++ Su_1W12Num ++ Su_1W13Num ++ Su_1W14Num ++ Su_1W15Num ++ Su_1W16Num

/-- The rounded `LDLᵀ` columns of block `Sg_0` (the flat check's witness). -/
def Sg_0Wf : List (ℕ × List ℕ) := Sg_0W0Num ++ Sg_0W1Num ++ Sg_0W2Num ++ Sg_0W3Num ++ Sg_0W4Num ++ Sg_0W5Num ++ Sg_0W6Num

/-- The rounded `LDLᵀ` columns of block `Sg_1` (the flat check's witness). -/
def Sg_1Wf : List (ℕ × List ℕ) := Sg_1W0Num ++ Sg_1W1Num ++ Sg_1W2Num ++ Sg_1W3Num

/-- The rounded `LDLᵀ` columns of block `Sg_2` (the flat check's witness). -/
def Sg_2Wf : List (ℕ × List ℕ) := Sg_2W0Num ++ Sg_2W1Num ++ Sg_2W2Num ++ Sg_2W3Num ++ Sg_2W4Num ++ Sg_2W5Num ++ Sg_2W6Num ++ Sg_2W7Num ++ Sg_2W8Num ++ Sg_2W9Num

end MathlibExt.Geometry.BachocVallentin.PolyCheck.Tammes7
