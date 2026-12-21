/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/

module

public import MathlibExt.Geometry.Spherical.BachocVallentinPolyCheck

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A flat, natural-number positive-semidefiniteness check

`ldlCheckZ` (in `BachocVallentinPolyCheck`) certifies `Q ⪰ 0` from a rounded `LDLᵀ` witness by
updating the whole remaining matrix after every pivot. Kernel evaluation of those nested updates
is slow, and integer arithmetic in the kernel is several times slower than natural-number
arithmetic (only `Nat` operations are accelerated).

`chkN` checks the same certificate *flat*, in `ℕ` only: with `L` the unit lower triangular factor
(row `s` is `[L_s0, …, L_ss]`), `d ≥ 0` the pivots and `M = Q - L diag(d) Lᵀ`, every entry
`M_sj = Q_sj - ∑_{r ≤ s} d_r L_sr L_jr` is computed directly from the literals, and row `s` of the
upper storage must dominate: `M_ss ≥ ∑_{j > s} |M_sj| + ∑_{i < s} |M_is|` (the second sum is
carried along as a list). Signed numbers are zigzag-coded naturals (`unzigZ`); a signed sum is
kept as a pair of natural numbers (positive and negative part) and `|P - N|` is `(P - N) + (N - P)`
in truncated subtraction.

Soundness (`psdN_sound`): `bf Q x y = ∑_r d_r ⟨L_{·r}, x⟩ ⟨L_{·r}, y⟩ + bf M x y`, and a
diagonally dominant `M` is a nonnegative combination of squares (`absorbL`). The witness `(d, L)`
needs no proof of anything: any lists of naturals that pass the check give a decomposition.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.BachocVallentin.PolyCheck
namespace Flat

open Finset

/-! ### The rational statement -/

/-- `∑_{r < N} d_r a_r b_r` (entries past the end of a list are `0`). -/
def gdot (d : ℕ → ℚ) (N : ℕ) (a b : List ℚ) : ℚ :=
  ∑ r ∈ range N, d r * a.getD r 0 * b.getD r 0

/-- Column `r` of a list of rows. -/
def col (r : ℕ) (L : List (List ℚ)) : List ℚ := L.map fun a => a.getD r 0

/-- The form `∑_{r < N} d_r ⟨L_{·r}, x⟩ ⟨L_{·r}, y⟩`. -/
noncomputable def gf (d : ℕ → ℚ) (N : ℕ) (L : List (List ℚ)) (x y : List ℝ) : ℝ :=
  ∑ r ∈ range N, (d r : ℝ) * dotR (col r L) x * dotR (col r L) y

/-- The diagonal form `∑_k c_k x_k y_k`. -/
noncomputable def diagF : List ℚ → List ℝ → List ℝ → ℝ
  | [], _, _ => 0
  | a :: c, x, y => (a : ℝ) * x.headD 0 * y.headD 0 + diagF c x.tail y.tail

/-- Entrywise sum, padding the shorter list. -/
def addL : List ℚ → List ℚ → List ℚ
  | a :: as, b :: bs => (a + b) :: addL as bs
  | a :: as, [] => a :: as
  | [], bs => bs

theorem diagF_addL : ∀ (a b : List ℚ) (x y : List ℝ),
    diagF (addL a b) x y = diagF a x y + diagF b x y
  | a :: as, b :: bs, x, y => by
    simp only [addL, diagF, diagF_addL as bs]; push_cast; ring
  | a :: as, [], x, y => by simp [addL, diagF]
  | [], bs, x, y => by simp [addL, diagF]

theorem diagF_zero : ∀ (c : List ℚ), (∀ a ∈ c, a = 0) → ∀ x y : List ℝ, diagF c x y = 0
  | [], _, x, y => rfl
  | a :: c, h, x, y => by
    simp only [diagF, h a List.mem_cons_self, Rat.cast_zero, zero_mul, zero_add]
    exact diagF_zero c (fun b hb => h b (List.mem_cons_of_mem a hb)) _ _

theorem diagF_headD_tail (c : List ℚ) (x y : List ℝ) :
    diagF c x y = (c.headD 0 : ℝ) * x.headD 0 * y.headD 0 + diagF c.tail x.tail y.tail := by
  cases c with
  | nil => simp [diagF]
  | cons a c => simp [diagF]

theorem bf_absDiag : ∀ (e : List ℚ) (x y : List ℝ), bf (absDiag e) x y = diagF (e.map abs) x y
  | [], x, y => by simp [absDiag, diagF]
  | a :: e, x, y => by
    have ih := bf_absDiag e x.tail y.tail
    simp only [absDiag] at ih
    simp only [absDiag, List.map_cons, diagF]
    rw [bf_headD_tail, ih]
    simp

theorem dotR_cons_left (c : ℚ) (cs : List ℚ) (x : List ℝ) :
    dotR (c :: cs) x = (c : ℝ) * x.headD 0 + dotR cs x.tail := by
  rw [dotR_headD_tail]; rfl

theorem dotR_map_gdot (d : ℕ → ℚ) (N : ℕ) (a : List ℚ) :
    ∀ (L : List (List ℚ)) (y : List ℝ),
      dotR (L.map (gdot d N a)) y =
        ∑ r ∈ range N, (d r : ℝ) * (a.getD r 0 : ℝ) * dotR (col r L) y
  | [], y => by simp [col]
  | b :: L, y => by
    rw [List.map_cons, dotR_cons_left, dotR_map_gdot d N a L y.tail]
    simp only [col, List.map_cons, dotR_cons_left]
    unfold gdot
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring

theorem gf_cons (d : ℕ → ℚ) (N : ℕ) (a : List ℚ) (L : List (List ℚ)) (x y : List ℝ) :
    gf d N (a :: L) x y =
      (gdot d N a a : ℝ) * x.headD 0 * y.headD 0 + x.headD 0 * dotR (L.map (gdot d N a)) y.tail +
        y.headD 0 * dotR (L.map (gdot d N a)) x.tail + gf d N L x.tail y.tail := by
  rw [dotR_map_gdot, dotR_map_gdot]
  unfold gf gdot
  simp only [col, List.map_cons, dotR_cons_left]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

theorem gf_nil (d : ℕ → ℚ) (N : ℕ) (x y : List ℝ) : gf d N [] x y = 0 := by
  simp [gf, col]

theorem gf_zero (d : ℕ → ℚ) (L : List (List ℚ)) (x y : List ℝ) : gf d 0 L x y = 0 := by
  simp [gf]

/-- Row `s` of `M` from column `s + 1` on: `q_k - gdot a b_k` (the rows `b_k` of `L` below). -/
def eRow (d : ℕ → ℚ) (N : ℕ) (a : List ℚ) : List ℚ → List (List ℚ) → List ℚ
  | q, b :: L => (q.headD 0 - gdot d N a b) :: eRow d N a q.tail L
  | _, [] => []

theorem dotR_eRow (d : ℕ → ℚ) (N : ℕ) (a : List ℚ) :
    ∀ (L : List (List ℚ)) (q : List ℚ) (y : List ℝ), q.length ≤ L.length →
      dotR (eRow d N a q L) y = dotR q y - dotR (L.map (gdot d N a)) y
  | [], q, y, h => by
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp h)]
    simp [eRow]
  | b :: L, q, y, h => by
    rw [eRow, dotR_cons_left, dotR_eRow d N a L q.tail y.tail (by simp; simp at h; omega),
      List.map_cons, dotR_cons_left, dotR_headD_tail q]
    push_cast
    ring

/-- The flat check over `ℚ`, as a proposition: row by row, with the carried column sums `c`. -/
def OK (d : ℕ → ℚ) : ℕ → List (List ℚ) → List (List ℚ) → List ℚ → Prop
  | _, [], [], c => ∀ a ∈ c, a = 0
  | s, q :: Q, a :: L, c =>
    q.length ≤ L.length + 1 ∧
      ((eRow d (s + 1) a q.tail L).map abs).sum + c.headD 0 ≤ q.headD 0 - gdot d (s + 1) a a ∧
      OK d (s + 1) Q L (addL c.tail ((eRow d (s + 1) a q.tail L).map abs))
  | _, _, _, _ => False

theorem OK_sound (d : ℕ → ℚ) (hd : ∀ r, 0 ≤ d r) :
    ∀ (s : ℕ) (Q L : List (List ℚ)) (c : List ℚ), OK d s Q L c →
      ∃ D : List (ℚ × List ℚ), (∀ p ∈ D, 0 ≤ p.1) ∧ ∀ x y : List ℝ,
        bf Q x y - gf d s L x y - diagF c x y =
          (D.map fun p => (p.1 : ℝ) * dotR p.2 x * dotR p.2 y).sum
  | s, [], [], c, h => ⟨[], by simp, fun x y => by
      simp only [OK] at h
      simp [gf_nil, diagF_zero c h]⟩
  | s, q :: Q, a :: L, c, h => by
    simp only [OK] at h
    obtain ⟨hlen, hdom, hrest⟩ := h
    set et := eRow d (s + 1) a q.tail L with het
    obtain ⟨D, hD, hbf⟩ := OK_sound d hd (s + 1) Q L _ hrest
    refine ⟨(d s, col s (a :: L)) ::
      (q.headD 0 - gdot d (s + 1) a a - c.headD 0 - (et.map abs).sum, [1]) ::
        absorbL et ++ D.map (fun p => (p.1, 0 :: p.2)), ?_, fun x y => ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.mem_append, List.mem_map] at hp
      rcases hp with (rfl | rfl | hp) | ⟨q, hq, rfl⟩
      · exact hd s
      · simp only; linarith
      · exact absorbL_nonneg _ p hp
      · exact hD q hq
    · have hmap : ((D.map fun p => (p.1, 0 :: p.2)).map
            fun p => (p.1 : ℝ) * dotR p.2 x * dotR p.2 y).sum =
          (D.map fun p => (p.1 : ℝ) * dotR p.2 x.tail * dotR p.2 y.tail).sum := by
        simp only [List.map_map, Function.comp_def]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        rw [dotR_cons_left, dotR_cons_left]
        simp
      have hgs : gf d s (a :: L) x y = gf d (s + 1) (a :: L) x y -
          (d s : ℝ) * dotR (col s (a :: L)) x * dotR (col s (a :: L)) y := by
        simp only [gf, Finset.sum_range_succ]; ring
      have hq : q.tail.length ≤ L.length := by simp; omega
      have hA := absorbL_sum et x y
      rw [bf_absDiag, dotR_eRow d _ a L q.tail _ hq, dotR_eRow d _ a L q.tail _ hq] at hA
      have hIH := hbf x.tail y.tail
      rw [diagF_addL] at hIH
      rw [List.map_append, List.map_cons, List.map_cons, List.sum_append, List.sum_cons,
        List.sum_cons, hmap, ← hIH, hA, hgs, gf_cons, bf_headD_tail, diagF_headD_tail c x y,
        dotR_cons_left, dotR_cons_left]
      simp only [dotR_nil_left]
      push_cast
      ring
  | _, [], _ :: _, _, h => by simp [OK] at h
  | _, _ :: _, [], _, h => by simp [OK] at h

/-! ### The natural-number check -/

/-- `|v|` of the zigzag-coded `v`. -/
def zabs (z : ℕ) : ℕ := (z + 1) / 2

/-- `max v 0` and `max (-v) 0` of the zigzag-coded `v`. -/
def zpos (z : ℕ) : ℕ := if z % 2 = 1 then 0 else zabs z
def zneg (z : ℕ) : ℕ := if z % 2 = 1 then zabs z else 0

/-- `∑ d_r |a_r| |b_r|` over the indices where `a_r, b_r` have the same sign (product `≥ 0`). -/
def dP : List ℕ → List ℕ → List ℕ → ℕ
  | d :: ds, x :: xs, y :: ys =>
    (if (x + y) % 2 = 0 then d * zabs x * zabs y else 0) + dP ds xs ys
  | _, _, _ => 0

/-- `∑ d_r |a_r| |b_r|` over the indices where the product `a_r b_r` is negative. -/
def dN : List ℕ → List ℕ → List ℕ → ℕ
  | d :: ds, x :: xs, y :: ys =>
    (if (x + y) % 2 = 0 then 0 else d * zabs x * zabs y) + dN ds xs ys
  | _, _, _ => 0

/-- `|P - N|` in truncated subtraction. -/
def absDiff (P N : ℕ) : ℕ := (P - N) + (N - P)

/-- `|M_{s,s+1+k}|` for the rows `b_k` of `L` below row `a`. -/
def eAbs (d : List ℕ) (m : ℕ) (a : List ℕ) : List ℕ → List (List ℕ) → List ℕ
  | q, b :: L => absDiff (zpos (q.headD 0) * m + dN d a b) (zneg (q.headD 0) * m + dP d a b) ::
      eAbs d m a q.tail L
  | _, [] => []

/-- Entrywise sum of naturals, padding the shorter list. -/
def addN : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => (a + b) :: addN as bs
  | a :: as, [] => a :: as
  | [], bs => bs

/-- The flat check of `m Q - L diag(d) Lᵀ` (upper rows `Q`, rows `L`, carried sums `c`). -/
def chkN (d : List ℕ) (m : ℕ) : ℕ → List (List ℕ) → List (List ℕ) → List ℕ → Bool
  | _, [], [], c => c.all (· == 0)
  | s, q :: Q, a :: L, c =>
    Nat.ble q.length (L.length + 1) && Nat.ble a.length (s + 1) &&
      Nat.ble (zneg (q.headD 0) * m + dP d a a + c.headD 0 + (eAbs d m a q.tail L).sum)
        (zpos (q.headD 0) * m + dN d a a) &&
      chkN d m (s + 1) Q L (addN c.tail (eAbs d m a q.tail L))
  | _, _, _, _ => false

/-! ### Soundness of the natural-number check -/

/-- The zigzag value, in `ℚ`. -/
def zq (z : ℕ) : ℚ := (unzigZ z : ℚ)

theorem zq_zero : zq 0 = 0 := by simp [zq, unzigZ]

theorem zabs_two_mul (i : ℕ) : zabs (2 * i) = i := by unfold zabs; omega
theorem zabs_two_mul_add_one (i : ℕ) : zabs (2 * i + 1) = i + 1 := by unfold zabs; omega
theorem unzigZ_two_mul (i : ℕ) : unzigZ (2 * i) = i := by
  have h1 : (2 * i) % 2 = 0 := by omega
  have h2 : (2 * i) / 2 = i := by omega
  simp [unzigZ, h1, h2]
theorem unzigZ_two_mul_add_one (i : ℕ) : unzigZ (2 * i + 1) = -(i : ℤ) - 1 := by
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  simp [unzigZ, h1, h2]

theorem zpos_sub_zneg (z : ℕ) : ((zpos z : ℤ) - zneg z) = unzigZ z := by
  rcases Nat.even_or_odd' z with ⟨i, rfl | rfl⟩
  · have hc : ¬(2 * i) % 2 = 1 := by omega
    simp only [zpos, zneg, hc, ↓reduceIte, zabs_two_mul, unzigZ_two_mul]; simp
  · have hc : (2 * i + 1) % 2 = 1 := by omega
    simp only [zpos, zneg, hc, ↓reduceIte, zabs_two_mul_add_one, unzigZ_two_mul_add_one]
    push_cast; ring

theorem zabs_mul_zabs (x y : ℕ) :
    ((zabs x : ℤ) * zabs y) =
      if (x + y) % 2 = 0 then unzigZ x * unzigZ y else -(unzigZ x * unzigZ y) := by
  rcases Nat.even_or_odd' x with ⟨i, rfl | rfl⟩ <;> rcases Nat.even_or_odd' y with ⟨j, rfl | rfl⟩
  · have hc : (2 * i + 2 * j) % 2 = 0 := by omega
    simp only [hc, ↓reduceIte, zabs_two_mul, unzigZ_two_mul]
  · have hc : ¬(2 * i + (2 * j + 1)) % 2 = 0 := by omega
    simp only [hc, ↓reduceIte, zabs_two_mul, zabs_two_mul_add_one, unzigZ_two_mul,
      unzigZ_two_mul_add_one]; push_cast; ring
  · have hc : ¬(2 * i + 1 + 2 * j) % 2 = 0 := by omega
    simp only [hc, ↓reduceIte, zabs_two_mul, zabs_two_mul_add_one, unzigZ_two_mul,
      unzigZ_two_mul_add_one]; push_cast; ring
  · have hc : (2 * i + 1 + (2 * j + 1)) % 2 = 0 := by omega
    simp only [hc, ↓reduceIte, zabs_two_mul_add_one, unzigZ_two_mul_add_one]; push_cast; ring

theorem dP_sub_dN : ∀ (d a b : List ℕ) (N : ℕ), a.length ≤ N →
    ((dP d a b : ℚ) - dN d a b) =
      ∑ r ∈ range N, ((d.getD r 0 : ℕ) : ℚ) * zq (a.getD r 0) * zq (b.getD r 0)
  | [], a, b, N, _ => by simp [dP, dN]
  | _ :: _, [], b, N, _ => by simp [dP, dN, zq_zero]
  | _ :: _, _ :: _, [], N, _ => by simp [dP, dN, zq_zero]
  | d :: ds, x :: xs, y :: ys, N, h => by
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← dP_sub_dN ds xs ys N (by simp at h; omega)]
    simp only [dP, dN]
    have hz : ((zabs x : ℚ) * zabs y) =
        if (x + y) % 2 = 0 then zq x * zq y else -(zq x * zq y) := by
      have := zabs_mul_zabs x y
      unfold zq
      split_ifs with hxy <;> simp only [hxy, ite_true, ite_false] at this <;> exact_mod_cast this
    split_ifs with hxy <;> simp only [hxy, ite_true, ite_false] at hz <;> push_cast
    · linear_combination (d : ℚ) * hz
    · linear_combination -(d : ℚ) * hz

theorem gdot_map (d : List ℕ) (N : ℕ) (a b : List ℕ) (h : a.length ≤ N) :
    gdot (fun r => ((d.getD r 0 : ℕ) : ℚ)) N (a.map zq) (b.map zq) = (dP d a b : ℚ) - dN d a b := by
  rw [dP_sub_dN d a b N h]
  unfold gdot
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases a[r]? <;> cases b[r]? <;> simp [zq_zero]

/-- The rows of `m Q`, decoded. -/
def decQ (m : ℕ) (Q : List (List ℕ)) : List (List ℚ) := Q.map (·.map fun z => zq z * m)

theorem natAbs_absDiff (P N : ℕ) : ((absDiff P N : ℕ) : ℚ) = |(P : ℚ) - N| := by
  unfold absDiff
  rcases le_total P N with h | h
  · have h' : (P : ℚ) ≤ N := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith)]; ring
  · have h' : (N : ℚ) ≤ P := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by linarith)]

theorem zpos_zneg_q (z m : ℕ) : ((zpos z * m : ℕ) : ℚ) - ((zneg z * m : ℕ) : ℚ) = zq z * m := by
  have := zpos_sub_zneg z
  unfold zq
  push_cast
  rw [← sub_mul]
  congr 1
  exact_mod_cast this

theorem eAbs_eq (d : List ℕ) (m s : ℕ) (a : List ℕ) (ha : a.length ≤ s + 1) :
    ∀ (L : List (List ℕ)) (q : List ℕ),
      ((eRow (fun r => ((d.getD r 0 : ℕ) : ℚ)) (s + 1) (a.map zq) (q.map fun z => zq z * m)
          (L.map (·.map zq))).map abs) = (eAbs d m a q L).map (fun n : ℕ => (n : ℚ))
  | [], q => by simp [eRow, eAbs]
  | b :: L, q => by
    have ht : (q.map fun z => zq z * m).tail = q.tail.map fun z => zq z * m := by cases q <;> rfl
    simp only [List.map_cons, eRow, eAbs]
    rw [ht, eAbs_eq d m s a ha L q.tail, natAbs_absDiff, gdot_map d _ a b ha]
    congr 2
    have hh : (q.map fun z => zq z * m).headD 0 = zq (q.headD 0) * m := by
      cases q <;> simp [zq_zero]
    rw [hh, ← zpos_zneg_q]
    push_cast
    ring

theorem addN_cast : ∀ (a b : List ℕ),
    (addN a b).map (fun n : ℕ => (n : ℚ)) = addL (a.map (↑)) (b.map (↑))
  | a :: as, b :: bs => by simp [addN, addL, addN_cast as bs]
  | a :: as, [] => by simp [addN, addL]
  | [], bs => by simp [addN, addL]

theorem chkN_OK (d : List ℕ) (m : ℕ) : ∀ (s : ℕ) (Q L : List (List ℕ)) (c : List ℕ),
    chkN d m s Q L c = true →
      OK (fun r => ((d.getD r 0 : ℕ) : ℚ)) s (decQ m Q) (L.map (·.map zq)) (c.map (↑))
  | s, [], [], c, h => by
    simp only [chkN, List.all_eq_true, beq_iff_eq] at h
    simp only [decQ, List.map_nil, OK, List.mem_map]
    rintro _ ⟨n, hn, rfl⟩
    simp [h n hn]
  | s, q :: Q, a :: L, c, h => by
    simp only [chkN, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨hlen, ha⟩, hdom⟩, hrest⟩ := h
    have hE := eAbs_eq d m s a ha L q.tail
    simp only [decQ, List.map_cons, OK, List.map_tail] at hE ⊢
    rw [hE]
    refine ⟨by simpa using hlen, ?_, ?_⟩
    · rw [← Nat.cast_list_sum, gdot_map d _ a a ha]
      have hh : (q.map fun z => zq z * m).headD 0 = zq (q.headD 0) * m := by
        cases q <;> simp [zq_zero]
      have hc : (c.map (fun n : ℕ => (n : ℚ))).headD 0 = ((c.headD 0 : ℕ) : ℚ) := by
        cases c <;> simp
      rw [hh, hc, ← zpos_zneg_q]
      have : ((zneg (q.headD 0) * m + dP d a a + c.headD 0 + (eAbs d m a q.tail L).sum : ℕ) : ℚ)
          ≤ ((zpos (q.headD 0) * m + dN d a a : ℕ) : ℚ) := by exact_mod_cast hdom
      push_cast at this ⊢
      linarith
    · have := chkN_OK d m (s + 1) Q L _ hrest
      rw [addN_cast] at this
      simpa [decQ, List.map_tail] using this
  | _, [], _ :: _, _, h => by simp [chkN] at h
  | _, _ :: _, [], _, h => by simp [chkN] at h

/-- **Soundness.** If the flat check passes on `m Q` (upper rows, zigzag-coded), then `Q / den` is
positive semidefinite, in the form `PSDForm` that the certificates consume. -/
theorem psdN_sound (Q : List (List ℕ)) (den : ℚ) (m : ℕ) (d : List ℕ) (L : List (List ℕ))
    (hden : 0 < den) (hm : 0 < m) (h : chkN d m 0 Q L [] = true) :
    PSDForm ((Q.map (·.map unzigZ)).map (·.map fun z : ℤ => (z : ℚ) / den)) := by
  obtain ⟨D, hD, hbf⟩ := OK_sound _ (fun r => by positivity) 0 _ _ _ (chkN_OK d m 0 Q L [] h)
  have h0 : PSDForm (decQ m Q) :=
    ⟨D, hD, fun x y => by simpa [gf_zero, diagF] using hbf x y⟩
  have h1 := h0.map_mul (k := 1 / (den * m)) (by positivity)
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  convert h1 using 1
  simp only [decQ, List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun z _ => ?_
  simp only [Function.comp_apply, zq]
  field_simp


/-! ### Splitting a check into kernel pieces -/

/-- The first `k` rows of `chkN`, returning the carried sums (for checks split into several kernel
evaluations). -/
def runN (d : List ℕ) (m : ℕ) : ℕ → ℕ → List (List ℕ) → List (List ℕ) → List ℕ → Option (List ℕ)
  | 0, _, _, _, c => some c
  | k + 1, s, q :: Q, a :: L, c =>
    if (Nat.ble q.length (L.length + 1) && Nat.ble a.length (s + 1) &&
        Nat.ble (zneg (q.headD 0) * m + dP d a a + c.headD 0 + (eAbs d m a q.tail L).sum)
          (zpos (q.headD 0) * m + dN d a a)) = true then
      runN d m k (s + 1) Q L (addN c.tail (eAbs d m a q.tail L))
    else none
  | _ + 1, _, _, _, _ => none

theorem chkN_of_runN (d : List ℕ) (m : ℕ) : ∀ (k s : ℕ) (Q L : List (List ℕ)) (c c' : List ℕ),
    runN d m k s Q L c = some c' → chkN d m (s + k) (Q.drop k) (L.drop k) c' = true →
      chkN d m s Q L c = true
  | 0, s, Q, L, c, c', h, h' => by
    simp only [runN, Option.some.injEq] at h
    subst h
    simpa using h'
  | k + 1, s, q :: Q, a :: L, c, c', h, h' => by
    simp only [runN] at h
    split_ifs at h with hc
    have := chkN_of_runN d m k (s + 1) Q L _ c' h (by
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using h')
    simp only [chkN, hc, this, Bool.and_true]
  | k + 1, s, [], L, c, c', h, _ => by cases L <;> simp [runN] at h
  | k + 1, s, _ :: _, [], c, c', h, _ => by simp [runN] at h

/-! ### Witness from a column-stored `LDLᵀ` -/

/-- Rows of `L` from its columns (column `r` written from row `r` on), and the pivots. -/
def rowsAux : List (List ℕ) → List (List ℕ) → List (List ℕ)
  | pend, c :: cs =>
    ((pend ++ [c]).map fun l => l.headD 0) :: rowsAux ((pend ++ [c]).map List.tail) cs
  | _, [] => []

def rowsOf (W : List (ℕ × List ℕ)) : List (List ℕ) := rowsAux [] (W.map Prod.snd)

/-- Pivots: the zigzag code of `d ≥ 0` is `2 d`. -/
def pivOf (W : List (ℕ × List ℕ)) : List ℕ := W.map fun p => p.1 / 2

end Flat
end MathlibExt.Geometry.BachocVallentin.PolyCheck
