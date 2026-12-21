/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/

module

public import MathlibExt.Geometry.Spherical.BachocVallentinAddition

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kernel-checkable polynomial identities and Gram matrices for Bachoc–Vallentin certificates

A Bachoc–Vallentin certificate on `S³` comes down to polynomial identities in three variables of
degree up to `20` and to positive semidefinite Gram matrices of size up to about `125`. This file
gives the tools to check both by kernel evaluation (`decide +kernel`), with every tool proved
sound here:

* `P3`: sparse polynomials in `u, v, t` with rational coefficients, as lists of
  (exponent triple, coefficient). Only `eval` gives them meaning; every operation (`merge`,
  `scale`, `mulP`, `sumAll`, `relab`, `gramP`, `bfP`) is proved to commute with `eval`, so the
  checks need no normal form: `isZero p = true` (every coefficient is `0`) gives `eval p = 0`.
  `merge` combines sorted lists in one pass, which keeps the kernel's work near linear.
* `bf Q x y`: the bilinear form of a symmetric matrix stored as upper rows
  (row `i` is `[Q_ii, Q_i,i+1, …]`). `psdCheck` runs Gaussian elimination by Schur complements
  in exact rational arithmetic; `psdCheck_decomp` turns a successful run into an explicit
  decomposition `bf Q x y = ∑ d_r ⟨ℓ_r, x⟩ ⟨ℓ_r, y⟩` with `d_r > 0`, which gives both
  positivity (`bf_self_nonneg`) and, applied to `x = (u^i)`, `y = (v^j)`, the rank-one kernels
  that `CircleDecomposition.mul_outer` needs.
* `legP`, `chebUP`: the kernels `bvQ k` and `chebU k` as `P3`, with `eval` lemmas.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.BachocVallentin.PolyCheck

/-! ### Sparse trivariate polynomials -/

/-- Exponents of `u^a v^b t^c`. -/
abbrev Mon := ℕ × ℕ × ℕ

/-- A polynomial in `u, v, t`: a list of terms (exponents, coefficient), in any order. -/
abbrev P3 := List (Mon × ℚ)

/-- The monomial `u^a v^b t^c`. -/
noncomputable def mono (m : Mon) (u v t : ℝ) : ℝ := u ^ m.1 * v ^ m.2.1 * t ^ m.2.2

/-- The value of a polynomial at `(u, v, t)`. -/
noncomputable def eval : P3 → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | x :: p, u, v, t => (x.2 : ℝ) * mono x.1 u v t + eval p u v t

@[simp] theorem eval_nil (u v t : ℝ) : eval [] u v t = 0 := rfl

@[simp] theorem eval_cons (x : Mon × ℚ) (p : P3) (u v t : ℝ) :
    eval (x :: p) u v t = (x.2 : ℝ) * mono x.1 u v t + eval p u v t := rfl

theorem eval_append (p q : P3) (u v t : ℝ) :
    eval (p ++ q) u v t = eval p u v t + eval q u v t := by
  induction p with
  | nil => simp
  | cons x p ih => simp [ih]; ring

/-- Lexicographic order on exponent triples. -/
def monLt (m m' : Mon) : Bool :=
  m.1 < m'.1 || (m.1 = m'.1 && (m.2.1 < m'.2.1 || (m.2.1 = m'.2.1 && m.2.2 < m'.2.2)))

/-- Merge two lists, adding the coefficients of equal monomials met at the heads and dropping
sums equal to `0` (a one-pass merge when both lists are sorted by `monLt`). `n` is fuel. -/
def mergeF : ℕ → P3 → P3 → P3
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, x :: p, [] => x :: p
  | n + 1, x :: p, y :: q =>
    if x.1 = y.1 then
      (if x.2 + y.2 = 0 then mergeF n p q else (x.1, x.2 + y.2) :: mergeF n p q)
    else if monLt x.1 y.1 then x :: mergeF n p (y :: q)
    else y :: mergeF n (x :: p) q

theorem eval_mergeF : ∀ (n : ℕ) (p q : P3) (u v t : ℝ),
    eval (mergeF n p q) u v t = eval p u v t + eval q u v t
  | 0, p, q, u, v, t => by simp [mergeF, eval_append]
  | _ + 1, [], q, u, v, t => by simp [mergeF]
  | _ + 1, x :: p, [], u, v, t => by simp [mergeF]
  | n + 1, x :: p, y :: q, u, v, t => by
    simp only [mergeF]
    split_ifs with h1 h2 h3
    · have h2' : (x.2 : ℝ) + y.2 = 0 := by exact_mod_cast h2
      rw [eval_mergeF n p q, eval_cons, eval_cons, h1]
      have : (x.2 : ℝ) * mono y.1 u v t + y.2 * mono y.1 u v t = 0 := by
        rw [← add_mul, h2', zero_mul]
      linarith
    · rw [eval_cons, eval_mergeF n p q, eval_cons, eval_cons, h1]; push_cast; ring
    · rw [eval_cons, eval_mergeF n p (y :: q), eval_cons, eval_cons]; ring
    · rw [eval_cons, eval_mergeF n (x :: p) q, eval_cons, eval_cons]; ring

/-- Sum of two polynomials. -/
def merge (p q : P3) : P3 := mergeF (p.length + q.length) p q

@[simp] theorem eval_merge (p q : P3) (u v t : ℝ) :
    eval (merge p q) u v t = eval p u v t + eval q u v t := eval_mergeF _ _ _ _ _ _

/-- `c • p`. -/
def scale (c : ℚ) (p : P3) : P3 := p.map fun x => (x.1, c * x.2)

@[simp] theorem eval_scale (c : ℚ) (p : P3) (u v t : ℝ) :
    eval (scale c p) u v t = c * eval p u v t := by
  induction p with
  | nil => simp [scale]
  | cons x p ih =>
    simp only [scale, List.map_cons, eval_cons] at ih ⊢
    rw [ih]; push_cast; ring

/-- Pairwise sums, halving the length of a list of polynomials. -/
def sumPairs : List P3 → List P3
  | p :: q :: r => merge p q :: sumPairs r
  | l => l

theorem sum_sumPairs (u v t : ℝ) : ∀ l : List P3,
    ((sumPairs l).map (eval · u v t)).sum = (l.map (eval · u v t)).sum
  | p :: q :: r => by
    simp only [sumPairs, List.map_cons, List.sum_cons, eval_merge, sum_sumPairs u v t r]; ring
  | [p] => by simp [sumPairs]
  | [] => by simp [sumPairs]

/-- Balanced sum of a list of polynomials (`n` is fuel). -/
def sumAllF : ℕ → List P3 → P3
  | 0, l => l.foldr merge []
  | _ + 1, [] => []
  | _ + 1, [p] => p
  | n + 1, p :: q :: r => sumAllF n (sumPairs (p :: q :: r))

theorem eval_sumAllF (u v t : ℝ) : ∀ (n : ℕ) (l : List P3),
    eval (sumAllF n l) u v t = (l.map (eval · u v t)).sum
  | 0, l => by
    induction l with
    | nil => simp [sumAllF]
    | cons p l ih => simp only [sumAllF, List.foldr_cons, eval_merge, List.map_cons,
        List.sum_cons] at ih ⊢; rw [ih]
  | _ + 1, [] => by simp [sumAllF]
  | _ + 1, [p] => by simp [sumAllF]
  | n + 1, p :: q :: r => by
    rw [sumAllF, eval_sumAllF u v t n, sum_sumPairs]

/-- Balanced sum of a list of polynomials. -/
def sumAll (l : List P3) : P3 := sumAllF l.length l

@[simp] theorem eval_sumAll (l : List P3) (u v t : ℝ) :
    eval (sumAll l) u v t = (l.map (eval · u v t)).sum := eval_sumAllF _ _ _ _ _

/-- `c u^m · q`. -/
def smulM (c : ℚ) (m : Mon) (q : P3) : P3 :=
  q.map fun y => ((m.1 + y.1.1, m.2.1 + y.1.2.1, m.2.2 + y.1.2.2), c * y.2)

theorem mono_add (m m' : Mon) (u v t : ℝ) :
    mono (m.1 + m'.1, m.2.1 + m'.2.1, m.2.2 + m'.2.2) u v t = mono m u v t * mono m' u v t := by
  simp only [mono, pow_add]; ring

theorem eval_smulM (c : ℚ) (m : Mon) (q : P3) (u v t : ℝ) :
    eval (smulM c m q) u v t = c * mono m u v t * eval q u v t := by
  induction q with
  | nil => simp [smulM]
  | cons y q ih =>
    simp only [smulM, List.map_cons, eval_cons] at ih ⊢
    rw [ih, mono_add]; push_cast; ring

/-- Product of two polynomials. -/
def mulP (p q : P3) : P3 := sumAll (p.map fun x => smulM x.2 x.1 q)

@[simp] theorem eval_mulP (p q : P3) (u v t : ℝ) :
    eval (mulP p q) u v t = eval p u v t * eval q u v t := by
  rw [mulP, eval_sumAll]
  induction p with
  | nil => simp
  | cons x p ih =>
    simp only [List.map_cons, List.sum_cons, eval_smulM, eval_cons] at ih ⊢
    rw [ih]; ring

/-- Every coefficient is `0`. -/
def isZero (p : P3) : Bool := p.all fun x => decide (x.2 = 0)

theorem eval_eq_zero_of_isZero {p : P3} (h : isZero p = true) (u v t : ℝ) : eval p u v t = 0 := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [isZero, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h ih
    rw [eval_cons, h.1, ih h.2]; simp

/-- The sum of the coefficients, the value at `(1, 1, 1)`. -/
def sumCoeffs (p : P3) : ℚ := (p.map Prod.snd).sum

theorem eval_one_one_one (p : P3) : eval p 1 1 1 = (sumCoeffs p : ℝ) := by
  induction p with
  | nil => simp [sumCoeffs]
  | cons x p ih =>
    simp only [sumCoeffs, List.map_cons, List.sum_cons] at ih ⊢
    rw [eval_cons, ih]; simp [mono]

/-- Relabel the exponents: `relab f p` is `p` after a substitution of variables that sends each
monomial to a monomial (permutations, or setting a variable to `1`). -/
def relab (f : Mon → Mon) (p : P3) : P3 := p.map fun x => (f x.1, x.2)

theorem eval_relab (f : Mon → Mon) (p : P3) {u v t u' v' t' : ℝ}
    (hf : ∀ m, mono (f m) u v t = mono m u' v' t') :
    eval (relab f p) u v t = eval p u' v' t' := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [relab, List.map_cons, eval_cons] at ih ⊢
    rw [ih, hf]

/-- `relab f p`, sorted and with equal monomials combined (a balanced merge of the single terms),
so that later merges stay one-pass. -/
def relabS (f : Mon → Mon) (p : P3) : P3 := sumAll ((relab f p).map fun x => [x])

theorem eval_relabS (f : Mon → Mon) (p : P3) {u v t u' v' t' : ℝ}
    (hf : ∀ m, mono (f m) u v t = mono m u' v' t') :
    eval (relabS f p) u v t = eval p u' v' t' := by
  rw [relabS, eval_sumAll, ← eval_relab f p hf]
  induction relab f p with
  | nil => rfl
  | cons x q ih =>
    simp only [List.map_cons, List.sum_cons, eval_cons, eval_nil, add_zero] at ih ⊢
    rw [ih]

/-- The single term `c u^a v^b t^c`. -/
def term (c : ℚ) (m : Mon) : P3 := [(m, c)]

/-- Zigzag decoding of a natural number to a rational integer (`2z ↦ z`, `2z+1 ↦ -z-1`);
used only to store certificate data compactly. -/
def unzig (n : ℕ) : ℚ := if n % 2 = 0 then ((n / 2 : ℕ) : ℚ) else -((n / 2 : ℕ) : ℚ) - 1

/-- Decode a zigzag-encoded list of terms `(i, j, l, z)` into a polynomial. -/
def unzigP (l : List (ℕ × ℕ × ℕ × ℕ)) : P3 :=
  l.map fun x => ((x.1, x.2.1, x.2.2.1), unzig x.2.2.2)

@[simp] theorem eval_term (c : ℚ) (m : Mon) (u v t : ℝ) :
    eval (term c m) u v t = c * mono m u v t := by simp [term]

/-! ### Symmetric matrices as upper rows, and Schur-complement elimination -/

/-- `∑ c_i x_i` (stops at the shorter list). -/
def dotR : List ℚ → List ℝ → ℝ
  | c :: r, x :: xs => c * x + dotR r xs
  | _, _ => 0

@[simp] theorem dotR_nil_left (x : List ℝ) : dotR [] x = 0 := by cases x <;> rfl
@[simp] theorem dotR_nil_right (r : List ℚ) : dotR r [] = 0 := by cases r <;> rfl
@[simp] theorem dotR_cons_cons (c : ℚ) (r : List ℚ) (x : ℝ) (xs : List ℝ) :
    dotR (c :: r) (x :: xs) = c * x + dotR r xs := rfl

/-- The bilinear form `∑_{i,j} Q_ij x_i y_j` of a symmetric matrix stored as upper rows
(row `i` is `[Q_ii, Q_i,i+1, …]`; a short row is padded by zeros). -/
noncomputable def bf : List (List ℚ) → List ℝ → List ℝ → ℝ
  | row :: rows, x :: xs, y :: ys =>
    (row.headD 0 : ℝ) * x * y + x * dotR row.tail ys + y * dotR row.tail xs + bf rows xs ys
  | _, _, _ => 0

@[simp] theorem bf_nil_left (x y : List ℝ) : bf [] x y = 0 := by cases x <;> cases y <;> rfl
@[simp] theorem bf_nil_x (Q : List (List ℚ)) (y : List ℝ) : bf Q [] y = 0 := by
  cases Q <;> cases y <;> rfl
@[simp] theorem bf_nil_y (Q : List (List ℚ)) (x : List ℝ) : bf Q x [] = 0 := by
  cases Q <;> cases x <;> rfl

/-- Entrywise difference, padding the shorter list by zeros. -/
def subL : List ℚ → List ℚ → List ℚ
  | a :: as, b :: bs => (a - b) :: subL as bs
  | as, [] => as
  | [], bs => bs.map (- ·)

theorem subL_nil_right (a : List ℚ) : subL a [] = a := by cases a <;> rfl

theorem headD_subL (a b : List ℚ) : (subL a b).headD 0 = a.headD 0 - b.headD 0 := by
  cases a <;> cases b <;> simp [subL]

theorem tail_subL (a b : List ℚ) : (subL a b).tail = subL a.tail b.tail := by
  cases a with
  | nil => cases b with
    | nil => rfl
    | cons b bs => cases bs <;> simp [subL]
  | cons a as => cases b with
    | nil => simp [subL, subL_nil_right]
    | cons b bs => simp [subL]

theorem dotR_subL : ∀ (a b : List ℚ) (x : List ℝ), dotR (subL a b) x = dotR a x - dotR b x
  | a :: as, b :: bs, [] => by simp [subL]
  | a :: as, b :: bs, x :: xs => by
    simp only [subL, dotR_cons_cons, dotR_subL as bs xs]; push_cast; ring
  | as, [], x => by rw [subL_nil_right]; simp
  | [], b :: bs, x => by
    simp only [subL, dotR_nil_left, zero_sub]
    induction (b :: bs) generalizing x with
    | nil => simp
    | cons c cs ih => cases x with
      | nil => simp
      | cons x xs => simp only [List.map_cons, dotR_cons_cons, ih]; push_cast; ring

theorem dotR_map_mul (k : ℚ) : ∀ (r : List ℚ) (x : List ℝ),
    dotR (r.map (k * ·)) x = k * dotR r x
  | [], x => by simp
  | c :: r, [] => by simp
  | c :: r, x :: xs => by
    simp only [List.map_cons, dotR_cons_cons, dotR_map_mul k r xs]; push_cast; ring

/-- Row-wise difference, padding by zero rows. -/
def subRows : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | a :: A, b :: B => subL a b :: subRows A B
  | A, [] => A
  | [], B => B.map fun b => subL [] b

theorem bf_subRows : ∀ (A B : List (List ℚ)) (x y : List ℝ),
    bf (subRows A B) x y = bf A x y - bf B x y
  | a :: A, b :: B, x :: xs, y :: ys => by
    simp only [subRows, bf, headD_subL, tail_subL, dotR_subL, bf_subRows A B xs ys]
    push_cast; ring
  | a :: A, b :: B, [], y => by simp [subRows]
  | a :: A, b :: B, x :: xs, [] => by simp [subRows]
  | A, [], x, y => by cases A <;> simp [subRows]
  | [], b :: B, x, y => by
    have : ∀ (B : List (List ℚ)) (x y : List ℝ),
        bf (B.map fun b => subL [] b) x y = - bf B x y := by
      intro B
      induction B with
      | nil => intro x y; simp
      | cons b B ih =>
        intro x y
        cases x with
        | nil => simp
        | cons x xs => cases y with
          | nil => simp
          | cons y ys =>
            simp only [List.map_cons, bf, headD_subL, tail_subL, dotR_subL, ih]
            simp; ring
    simp only [subRows]
    rw [this]; simp

/-- Upper rows of `c r rᵀ`. -/
def outer (c : ℚ) : List ℚ → List (List ℚ)
  | [] => []
  | a :: r => (c * a * a :: r.map (c * a * ·)) :: outer c r

theorem bf_outer (c : ℚ) : ∀ (r : List ℚ) (x y : List ℝ),
    bf (outer c r) x y = c * dotR r x * dotR r y
  | [], x, y => by simp [outer]
  | a :: r, [], y => by simp
  | a :: r, x :: xs, [] => by simp
  | a :: r, x :: xs, y :: ys => by
    simp only [outer, bf, List.headD_cons, List.tail_cons, dotR_map_mul, bf_outer c r xs ys,
      dotR_cons_cons]
    push_cast; ring

/-- The Schur complement of the pivot `d` with first row `r`. -/
def schur (d : ℚ) (r : List ℚ) (rows : List (List ℚ)) : List (List ℚ) :=
  subRows rows (outer (1 / d) r)

/-- Exact Gaussian elimination: every pivot is positive (`n` is fuel). -/
def psdCheck : ℕ → List (List ℚ) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | _ + 1, [] :: _ => false
  | n + 1, (d :: r) :: rows => decide (0 < d) && psdCheck n (schur d r rows)

/-- The bilinear form of a matrix that passes `psdCheck` is a positive combination of products
of linear forms. -/
theorem psdCheck_decomp : ∀ (n : ℕ) (Q : List (List ℚ)), psdCheck n Q = true →
    ∃ D : List (ℚ × List ℚ), (∀ p ∈ D, 0 ≤ p.1) ∧ ∀ x y : List ℝ,
      bf Q x y = (D.map fun p => (p.1 : ℝ) * dotR p.2 x * dotR p.2 y).sum
  | _, [], _ => ⟨[], by simp, fun x y => by simp⟩
  | 0, _ :: _, h => by simp [psdCheck] at h
  | _ + 1, [] :: _, h => by simp [psdCheck] at h
  | n + 1, (d :: r) :: rows, h => by
    simp only [psdCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hd, hS⟩ := h
    obtain ⟨D, hD, hbf⟩ := psdCheck_decomp n _ hS
    refine ⟨(d, 1 :: r.map ((1 / d) * ·)) :: D.map (fun p => (p.1, 0 :: p.2)), ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | ⟨q, hq, rfl⟩
      · exact hd.le
      · exact hD q hq
    · intro x y
      rcases x with _ | ⟨x, xs⟩
      · simp [Function.comp_def]
      rcases y with _ | ⟨y, ys⟩
      · simp [Function.comp_def]
      have hS' := hbf xs ys
      rw [schur, bf_subRows, bf_outer] at hS'
      have hmap : ((D.map fun p => (p.1, 0 :: p.2)).map
            fun p => (p.1 : ℝ) * dotR p.2 (x :: xs) * dotR p.2 (y :: ys)).sum =
          (D.map fun p => (p.1 : ℝ) * dotR p.2 xs * dotR p.2 ys).sum := by
        simp [List.map_map, Function.comp_def]
      rw [List.map_cons, List.sum_cons, hmap, ← hS']
      simp only [bf, List.headD_cons, List.tail_cons, dotR_cons_cons, dotR_map_mul]
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      push_cast
      field_simp
      ring

/-- A matrix that passes `psdCheck` is positive semidefinite. -/
theorem bf_self_nonneg {n : ℕ} {Q : List (List ℚ)} (h : psdCheck n Q = true) (x : List ℝ) :
    0 ≤ bf Q x x := by
  obtain ⟨D, hD, hbf⟩ := psdCheck_decomp n Q h
  rw [hbf]
  refine List.sum_nonneg fun z hz => ?_
  simp only [List.mem_map] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  have := hD p hp
  rw [mul_assoc]
  exact mul_nonneg (by exact_mod_cast this) (mul_self_nonneg _)

/-! ### Positive semidefiniteness from a rounded `LDLᵀ` and a diagonally dominant remainder

Exact Schur complements of the large Gram matrices produce rationals of thousands of digits.
`ldlCheck Q W` instead takes a witness `W = [(d₀, l₀), (d₁, l₁), …]` (rounded `LDLᵀ` factors,
`lᵢ` written from column `i` on) and at each step subtracts `dᵢ lᵢ lᵢᵀ`, checks that the
remaining first row is diagonally dominant, and moves its off-diagonal mass onto the later
diagonal. Only short dyadic numbers appear. -/

/-- The bilinear form of `Q` is a nonnegative combination of products of linear forms. -/
def PSDForm (Q : List (List ℚ)) : Prop :=
  ∃ D : List (ℚ × List ℚ), (∀ p ∈ D, 0 ≤ p.1) ∧ ∀ x y : List ℝ,
    bf Q x y = (D.map fun p => (p.1 : ℝ) * dotR p.2 x * dotR p.2 y).sum

theorem psdForm_of_psdCheck {n : ℕ} {Q : List (List ℚ)} (h : psdCheck n Q = true) : PSDForm Q :=
  psdCheck_decomp n Q h

theorem PSDForm.self_nonneg {Q : List (List ℚ)} (h : PSDForm Q) (x : List ℝ) : 0 ≤ bf Q x x := by
  obtain ⟨D, hD, hbf⟩ := h
  rw [hbf]
  refine List.sum_nonneg fun z hz => ?_
  simp only [List.mem_map] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  have := hD p hp
  rw [mul_assoc]
  exact mul_nonneg (by exact_mod_cast this) (mul_self_nonneg _)

theorem dotR_headD_tail : ∀ (r : List ℚ) (x : List ℝ),
    dotR r x = (r.headD 0 : ℝ) * x.headD 0 + dotR r.tail x.tail
  | [], x => by simp
  | c :: r, [] => by simp
  | c :: r, x :: xs => by simp

theorem bf_headD_tail (row : List ℚ) (R : List (List ℚ)) (x y : List ℝ) :
    bf (row :: R) x y = (row.headD 0 : ℝ) * x.headD 0 * y.headD 0 +
      x.headD 0 * dotR row.tail y.tail + y.headD 0 * dotR row.tail x.tail + bf R x.tail y.tail := by
  rcases x with _ | ⟨x, xs⟩
  · simp
  rcases y with _ | ⟨y, ys⟩
  · simp
  rfl

/-- Diagonal matrix `diag |e|` as upper rows. -/
def absDiag (e : List ℚ) : List (List ℚ) := e.map fun a => [|a|]

/-- `v ↦ v₀ :: 0 :: v.tail`. -/
def shift1 (v : List ℚ) : List ℚ := v.headD 0 :: 0 :: v.tail

theorem dotR_shift1 (v : List ℚ) (x : List ℝ) :
    dotR (shift1 v) x = dotR v (x.headD 0 :: x.tail.tail) := by
  rw [dotR_headD_tail (shift1 v), dotR_headD_tail v]
  simp only [shift1, List.headD_cons, List.tail_cons]
  rw [dotR_headD_tail (0 :: v.tail)]
  simp

/-- The decomposition of the off-diagonal mass: `|a| (x₀ + sgn a · xⱼ)(y₀ + sgn a · yⱼ)`. -/
def absorbL : List ℚ → List (ℚ × List ℚ)
  | [] => []
  | a :: e => (|a|, [1, if a < 0 then -1 else 1]) :: (absorbL e).map fun p => (p.1, shift1 p.2)

theorem absorbL_nonneg : ∀ (e : List ℚ), ∀ p ∈ absorbL e, 0 ≤ p.1
  | [], p, hp => by simp [absorbL] at hp
  | a :: e, p, hp => by
    simp only [absorbL, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · exact abs_nonneg a
    · exact absorbL_nonneg e q hq

theorem absorbL_sum : ∀ (e : List ℚ) (x y : List ℝ),
    ((absorbL e).map fun p => (p.1 : ℝ) * dotR p.2 x * dotR p.2 y).sum =
      (((e.map abs).sum : ℚ) : ℝ) * x.headD 0 * y.headD 0 + x.headD 0 * dotR e y.tail +
        y.headD 0 * dotR e x.tail + bf (absDiag e) x.tail y.tail
  | [], x, y => by simp [absorbL, absDiag]
  | a :: e, x, y => by
    have ih := absorbL_sum e (x.headD 0 :: x.tail.tail) (y.headD 0 :: y.tail.tail)
    simp only [List.headD_cons, List.tail_cons] at ih
    simp only [absorbL, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
      dotR_shift1]
    rw [ih]
    simp only [absDiag, List.map_cons] at *
    rw [bf_headD_tail, dotR_headD_tail [1, _] x, dotR_headD_tail [1, _] y,
      dotR_headD_tail (a :: e) x.tail, dotR_headD_tail (a :: e) y.tail]
    simp only [List.headD_cons, List.tail_cons, dotR_headD_tail [_] x.tail,
      dotR_headD_tail [_] y.tail, dotR_nil_left]
    have hs : ((|a| : ℚ) : ℝ) * ((if a < 0 then -1 else 1 : ℚ) : ℝ) = (a : ℝ) ∧
        ((|a| : ℚ) : ℝ) * ((if a < 0 then -1 else 1 : ℚ) : ℝ) ^ 2 = ((|a| : ℚ) : ℝ) := by
      split_ifs with h
      · rw [abs_of_neg h]; push_cast; constructor <;> ring
      · rw [abs_of_nonneg (not_lt.mp h)]; push_cast; constructor <;> ring
    push_cast at hs ⊢
    linear_combination (x.headD 0 * y.tail.headD 0 + x.tail.headD 0 * y.headD 0) * hs.1 +
      x.tail.headD 0 * y.tail.headD 0 * hs.2

/-- The rounded-`LDLᵀ` check (structural on the witness). -/
def ldlCheck : List (List ℚ) → List (ℚ × List ℚ) → Bool
  | Q, [] => Q.isEmpty
  | Q, (d, l) :: W =>
    match subRows Q (outer d l) with
    | [] => decide (0 ≤ d)
    | e :: R => decide (0 ≤ d) && decide ((e.tail.map abs).sum ≤ e.headD 0) &&
        ldlCheck (subRows R (absDiag e.tail)) W

theorem ldlCheck_sound : ∀ (Q : List (List ℚ)) (W : List (ℚ × List ℚ)),
    ldlCheck Q W = true → PSDForm Q
  | Q, [], h => by
    simp only [ldlCheck, List.isEmpty_iff] at h
    subst h
    exact ⟨[], by simp, fun x y => by simp⟩
  | Q, (d, l) :: W, h => by
    have hO : ∀ x y, bf Q x y = (d : ℝ) * dotR l x * dotR l y + bf (subRows Q (outer d l)) x y :=
      fun x y => by rw [bf_subRows, bf_outer]; ring
    simp only [ldlCheck] at h
    split at h
    · rename_i hM
      refine ⟨[(d, l)], fun p hp => ?_, fun x y => ?_⟩
      · simp only [List.mem_singleton] at hp
        subst hp
        simpa using h
      · rw [hO, hM]; simp
    · rename_i e R hM
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hd, hdd⟩, hW⟩ := h
      obtain ⟨D, hD, hbf⟩ := ldlCheck_sound _ W hW
      refine ⟨(d, l) :: (e.headD 0 - (e.tail.map abs).sum, [1]) :: absorbL e.tail ++
        D.map (fun p => (p.1, 0 :: p.2)), ?_, fun x y => ?_⟩
      · intro p hp
        simp only [List.mem_cons, List.mem_append, List.mem_map] at hp
        rcases hp with (rfl | rfl | hp) | ⟨q, hq, rfl⟩
        · exact hd
        · exact sub_nonneg.mpr hdd
        · exact absorbL_nonneg _ p hp
        · exact hD q hq
      · rw [hO, hM, bf_headD_tail]
        have hR : bf R x.tail y.tail =
            bf (subRows R (absDiag e.tail)) x.tail y.tail + bf (absDiag e.tail) x.tail y.tail := by
          rw [bf_subRows]; ring
        have hmap : ((D.map fun p => (p.1, 0 :: p.2)).map
              fun p => (p.1 : ℝ) * dotR p.2 x * dotR p.2 y).sum =
            (D.map fun p => (p.1 : ℝ) * dotR p.2 x.tail * dotR p.2 y.tail).sum := by
          simp only [List.map_map, Function.comp_def]
          congr 1
          refine List.map_congr_left fun p _ => ?_
          rw [dotR_headD_tail (0 :: p.2) x, dotR_headD_tail (0 :: p.2) y]
          simp
        rw [hR, hbf, List.map_append, List.sum_append, hmap, List.map_cons, List.map_cons,
          List.sum_cons, List.sum_cons, absorbL_sum, dotR_headD_tail [1] x, dotR_headD_tail [1] y]
        simp only [List.headD_cons, List.tail_cons, dotR_nil_left]
        push_cast
        ring

/-! ### The same check in integer arithmetic

Kernel evaluation of rational arithmetic is slow and memory-hungry (every operation normalises by a
`gcd` and carries proof fields). `psdZ` runs `ldlCheck` on an integer matrix in `ℤ`, and
`ldlCheckZ_eq` transfers the run to `ℚ`. -/

/-- Zigzag decoding to `ℤ`. -/
def unzigZ (n : ℕ) : ℤ := if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -((n / 2 : ℕ) : ℤ) - 1

def subLZ : List ℤ → List ℤ → List ℤ
  | a :: as, b :: bs => (a - b) :: subLZ as bs
  | as, [] => as
  | [], bs => bs.map (- ·)

def subRowsZ : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | a :: A, b :: B => subLZ a b :: subRowsZ A B
  | A, [] => A
  | [], B => B.map fun b => subLZ [] b

def outerZ (c : ℤ) : List ℤ → List (List ℤ)
  | [] => []
  | a :: r => (c * a * a :: r.map (c * a * ·)) :: outerZ c r

def absDiagZ (e : List ℤ) : List (List ℤ) := e.map fun a => [|a|]

def ldlCheckZ : List (List ℤ) → List (ℤ × List ℤ) → Bool
  | Q, [] => Q.isEmpty
  | Q, (d, l) :: W =>
    match subRowsZ Q (outerZ d l) with
    | [] => decide (0 ≤ d)
    | e :: R => decide (0 ≤ d) && decide ((e.tail.map abs).sum ≤ e.headD 0) &&
        ldlCheckZ (subRowsZ R (absDiagZ e.tail)) W

/-- Cast an integer matrix. -/
def castQ (Q : List (List ℤ)) : List (List ℚ) := Q.map (·.map Int.cast)

theorem subLZ_cast : ∀ a b : List ℤ,
    subL (a.map Int.cast) (b.map Int.cast) = (subLZ a b).map (Int.cast : ℤ → ℚ)
  | a :: as, b :: bs => by simp [subL, subLZ, subLZ_cast as bs]
  | as, [] => by cases as <;> simp [subL, subLZ]
  | [], b :: bs => by simp [subL, subLZ, Function.comp_def]

theorem subRowsZ_cast : ∀ A B : List (List ℤ),
    subRows (castQ A) (castQ B) = castQ (subRowsZ A B)
  | a :: A, b :: B => by
    simp only [castQ, List.map_cons, subRows, subRowsZ] at *
    rw [subLZ_cast, ← castQ, ← castQ, subRowsZ_cast A B, castQ]
  | A, [] => by cases A <;> simp [castQ, subRows, subRowsZ]
  | [], b :: B => by
    simp only [castQ, List.map_cons, List.map_nil, subRows, subRowsZ, List.map_map]
    congr 1
    · exact subLZ_cast [] b
    · exact List.map_congr_left fun x _ => subLZ_cast [] x

theorem outerZ_cast (c : ℤ) : ∀ l : List ℤ,
    outer (c : ℚ) (l.map Int.cast) = castQ (outerZ c l)
  | [] => by simp [outer, outerZ, castQ]
  | a :: r => by
    simp only [List.map_cons, outer, outerZ, castQ] at *
    rw [outerZ_cast c r, castQ]
    simp [List.map_map, Function.comp_def]

theorem absDiagZ_cast (e : List ℤ) : absDiag (e.map Int.cast) = castQ (absDiagZ e) := by
  simp [absDiag, absDiagZ, castQ, Function.comp_def]

theorem ldlCheckZ_eq : ∀ (Q : List (List ℤ)) (W : List (ℤ × List ℤ)),
    ldlCheckZ Q W = ldlCheck (castQ Q) (W.map fun p => ((p.1 : ℚ), p.2.map Int.cast))
  | Q, [] => by cases Q <;> simp [ldlCheckZ, ldlCheck, castQ]
  | Q, (d, l) :: W => by
    simp only [ldlCheckZ, ldlCheck, List.map_cons]
    rw [outerZ_cast, subRowsZ_cast]
    rcases h : subRowsZ Q (outerZ d l) with _ | ⟨e, R⟩
    · simp [castQ]
    · simp only [castQ, List.map_cons]
      rw [← castQ]
      have hR : subRows (castQ R) (absDiag ((e.map Int.cast).tail)) =
          castQ (subRowsZ R (absDiagZ e.tail)) := by
        rw [← List.map_tail, absDiagZ_cast, subRowsZ_cast]
      rw [hR, ← ldlCheckZ_eq]
      have e1 : ((e.map (Int.cast : ℤ → ℚ)).tail.map abs).sum = ((e.tail.map abs).sum : ℤ) := by
        rw [← List.map_tail, List.map_map, Int.cast_list_sum, List.map_map]
        congr 1
        exact List.map_congr_left fun x _ => by simp
      have e2 : (e.map (Int.cast : ℤ → ℚ)).headD 0 = ((e.headD 0 : ℤ) : ℚ) := by cases e <;> simp
      have e3 : decide (0 ≤ (d : ℚ)) = decide (0 ≤ d) := by simp
      rw [e1, e2, e3]
      simp only [Int.cast_le]

theorem bf_map_mul (k : ℚ) : ∀ (Q : List (List ℚ)) (x y : List ℝ),
    bf (Q.map (·.map (k * ·))) x y = k * bf Q x y
  | [], x, y => by simp
  | row :: Q, x, y => by
    rw [List.map_cons, bf_headD_tail, bf_headD_tail, bf_map_mul k Q, ← List.map_tail,
      dotR_map_mul, dotR_map_mul]
    rcases row with _ | ⟨a, row⟩ <;> simp; ring

theorem PSDForm.map_mul {Q : List (List ℚ)} (h : PSDForm Q) {k : ℚ} (hk : 0 ≤ k) :
    PSDForm (Q.map (·.map (k * ·))) := by
  obtain ⟨D, hD, hbf⟩ := h
  refine ⟨D.map fun p => (k * p.1, p.2), fun p hp => ?_, fun x y => ?_⟩
  · simp only [List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact mul_nonneg hk (hD q hq)
  · rw [bf_map_mul, hbf, List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply]
    push_cast
    ring

/-- Integer positive-semidefiniteness check of `Q / den`: run `ldlCheck` on `m Q` in `ℤ`. -/
def psdZ (Q : List (List ℤ)) (den : ℚ) (m : ℤ) (W : List (ℤ × List ℤ)) : Bool :=
  decide (0 < den) && decide (0 < m) && ldlCheckZ (Q.map (·.map (· * m))) W

theorem psdZ_sound (Q : List (List ℤ)) (den : ℚ) (m : ℤ) (W : List (ℤ × List ℤ))
    (h : psdZ Q den m W = true) : PSDForm (Q.map (·.map fun z : ℤ => (z : ℚ) / den)) := by
  simp only [psdZ, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hden, hm⟩, hW⟩ := h
  rw [ldlCheckZ_eq] at hW
  have h1 := (ldlCheck_sound _ _ hW).map_mul (k := 1 / (den * m)) (by positivity)
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  convert h1 using 1
  unfold castQ
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun z _ => ?_
  simp only [Function.comp_apply]
  push_cast
  field_simp

/-- Run `ldlCheckZ` over part of a witness, returning the remaining matrix (for checks split into
several kernel evaluations). -/
def ldlRunZ : List (List ℤ) → List (ℤ × List ℤ) → Option (List (List ℤ))
  | Q, [] => some Q
  | Q, (d, l) :: W =>
    match subRowsZ Q (outerZ d l) with
    | [] => if 0 ≤ d then some [] else none
    | e :: R => if 0 ≤ d ∧ (e.tail.map abs).sum ≤ e.headD 0 then
        ldlRunZ (subRowsZ R (absDiagZ e.tail)) W else none

theorem ldlCheckZ_append : ∀ (Q : List (List ℤ)) (W₁ W₂ : List (ℤ × List ℤ)) (M : List (List ℤ)),
    ldlRunZ Q W₁ = some M → ldlCheckZ M W₂ = true → ldlCheckZ Q (W₁ ++ W₂) = true
  | Q, [], W₂, M, h₁, h₂ => by
    simp only [ldlRunZ, Option.some.injEq] at h₁
    subst h₁
    simpa using h₂
  | Q, (d, l) :: W, W₂, M, h₁, h₂ => by
    simp only [ldlRunZ] at h₁
    simp only [List.cons_append, ldlCheckZ]
    split at h₁
    · rename_i hM
      split_ifs at h₁ with hd
      simpa using hd
    · rename_i e R hM
      split_ifs at h₁ with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hc, ldlCheckZ_append _ W W₂ M h₁ h₂⟩

theorem psdZ_of_check {Q : List (List ℤ)} {den : ℚ} {m : ℤ} {W : List (ℤ × List ℤ)}
    (h₀ : (decide (0 < den) && decide (0 < m)) = true)
    (h : ldlCheckZ (Q.map (·.map (· * m))) W = true) : psdZ Q den m W = true := by
  simp only [psdZ, h, Bool.and_true]
  exact h₀

/-! ### Polynomial versions of the kernels and of Gram forms -/

/-- The constant `c`. -/
def constP (c : ℚ) : P3 := term c (0, 0, 0)

@[simp] theorem eval_constP (c : ℚ) (u v t : ℝ) : eval (constP c) u v t = c := by
  simp [constP, mono]

/-- The variable `u`. -/
def uP : P3 := term 1 (1, 0, 0)
/-- The variable `v`. -/
def vP : P3 := term 1 (0, 1, 0)
/-- The variable `t`. -/
def tP : P3 := term 1 (0, 0, 1)

@[simp] theorem eval_uP (u v t : ℝ) : eval uP u v t = u := by simp [uP, mono]
@[simp] theorem eval_vP (u v t : ℝ) : eval vP u v t = v := by simp [vP, mono]
@[simp] theorem eval_tP (u v t : ℝ) : eval tP u v t = t := by simp [tP, mono]

/-- `(L_n, L_{n+1})` of `legendreKernel` with arguments given as polynomials. -/
def legPair (τ p : P3) : ℕ → P3 × P3
  | 0 => (constP 1, τ)
  | n + 1 =>
    let q := legPair τ p n
    (q.2, merge (scale ((2 * n + 3 : ℚ) / (n + 2)) (mulP τ q.2))
      (scale (-((n + 1 : ℚ) / (n + 2))) (mulP p q.1)))

theorem eval_legPair (τ p : P3) (u v t : ℝ) : ∀ n : ℕ,
    eval (legPair τ p n).1 u v t = legendreKernel n (eval τ u v t) (eval p u v t) ∧
    eval (legPair τ p n).2 u v t = legendreKernel (n + 1) (eval τ u v t) (eval p u v t)
  | 0 => by simp [legPair, legendreKernel]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := eval_legPair τ p u v t n
    refine ⟨h2, ?_⟩
    simp only [legPair, eval_merge, eval_scale, eval_mulP, h1, h2]
    rw [show n + 1 + 1 = n + 2 from rfl, legendreKernel]
    have : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- `t - uv`. -/
def tauP : P3 := merge tP (scale (-1) (mulP uP vP))
/-- `(1 - u²)(1 - v²)`. -/
def prodP : P3 :=
  mulP (merge (constP 1) (scale (-1) (mulP uP uP))) (merge (constP 1) (scale (-1) (mulP vP vP)))

/-- `bvQ k` as a polynomial. -/
def legP (k : ℕ) : P3 := (legPair tauP prodP k).1

theorem eval_legP (k : ℕ) (u v t : ℝ) : eval (legP k) u v t = bvQ k u v t := by
  rw [legP, (eval_legPair tauP prodP u v t k).1, bvQ]
  congr 1
  · simp [tauP]; ring
  · simp [prodP]; ring

/-- `(U_n, U_{n+1})` of `chebU` in the variable `u`. -/
def chebPair : ℕ → P3 × P3
  | 0 => (constP 1, scale 2 uP)
  | n + 1 =>
    let q := chebPair n
    (q.2, merge (scale 2 (mulP uP q.2)) (scale (-1) q.1))

theorem eval_chebPair (u v t : ℝ) : ∀ n : ℕ,
    eval (chebPair n).1 u v t = chebU n u ∧ eval (chebPair n).2 u v t = chebU (n + 1) u
  | 0 => by simp [chebPair, chebU]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := eval_chebPair u v t n
    refine ⟨h2, ?_⟩
    simp only [chebPair, eval_merge, eval_scale, eval_mulP, h1, h2, eval_uP]
    rw [show n + 1 + 1 = n + 2 from rfl, chebU]
    push_cast; ring

/-- `∑ r_i b_i`. -/
def combP (r : List ℚ) (b : List P3) : P3 := sumAll (List.zipWith scale r b)

theorem eval_combP (r : List ℚ) (b : List P3) (u v t : ℝ) :
    eval (combP r b) u v t = dotR r (b.map (eval · u v t)) := by
  rw [combP, eval_sumAll]
  induction r generalizing b with
  | nil => simp
  | cons c r ih => cases b with
    | nil => simp
    | cons p b =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, eval_scale, ih,
        dotR_cons_cons]

/-- The polynomial `∑_{i,j} Q_ij b_i c_j` (upper rows). -/
def bfP : List (List ℚ) → List P3 → List P3 → P3
  | row :: rows, b :: bs, c :: cs =>
    sumAll [scale (row.headD 0) (mulP b c), mulP b (combP row.tail cs),
      mulP c (combP row.tail bs), bfP rows bs cs]
  | _, _, _ => []

theorem eval_bfP (u v t : ℝ) : ∀ (Q : List (List ℚ)) (b c : List P3),
    eval (bfP Q b c) u v t = bf Q (b.map (eval · u v t)) (c.map (eval · u v t))
  | [], b, c => by simp [bfP]
  | _ :: _, [], c => by simp [bfP]
  | _ :: _, _ :: _, [] => by simp [bfP]
  | row :: rows, b :: bs, c :: cs => by
    simp only [bfP, eval_sumAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      eval_scale, eval_mulP, eval_combP, eval_bfP u v t rows bs cs, bf]
    ring

/-- Rows of the Gram polynomial `∑_{i,j} Q_ij b_i b_j`. -/
def gramRows : List (List ℚ) → List P3 → List P3
  | row :: rows, b :: bs =>
    mulP b (merge (scale (row.headD 0) b) (scale 2 (combP row.tail bs))) :: gramRows rows bs
  | _, _ => []

/-- The Gram polynomial `∑_{i,j} Q_ij b_i b_j` (upper rows). -/
def gramP (Q : List (List ℚ)) (b : List P3) : P3 := sumAll (gramRows Q b)

theorem eval_gramP (Q : List (List ℚ)) (b : List P3) (u v t : ℝ) :
    eval (gramP Q b) u v t = bf Q (b.map (eval · u v t)) (b.map (eval · u v t)) := by
  rw [gramP, eval_sumAll]
  induction Q generalizing b with
  | nil => cases b <;> simp [gramRows]
  | cons row rows ih => cases b with
    | nil => simp [gramRows]
    | cons p b =>
      simp only [gramRows, List.map_cons, List.sum_cons, eval_mulP, eval_merge, eval_scale,
        eval_combP, ih, bf]
      push_cast; ring

/-! ### Integer polynomials

The same operations with integer coefficients, for the large Gram-block identities (kernel
arithmetic on `ℤ` is several times cheaper than on `ℚ`). `toQ` reads them as rational
polynomials. -/

/-- A polynomial with integer coefficients. -/
abbrev P3Z := List (Mon × ℤ)

/-- The rational polynomial with the same coefficients. -/
def toQ (p : P3Z) : P3 := p.map fun x => (x.1, (x.2 : ℚ))

@[simp] theorem toQ_nil : toQ [] = [] := rfl
@[simp] theorem toQ_cons (x : Mon × ℤ) (p : P3Z) : toQ (x :: p) = (x.1, (x.2 : ℚ)) :: toQ p := rfl
theorem toQ_append (p q : P3Z) : toQ (p ++ q) = toQ p ++ toQ q := List.map_append ..

/-- Decode a zigzag-encoded list of terms into an integer polynomial. -/
def unzigPZ (l : List (ℕ × ℕ × ℕ × ℕ)) : P3Z :=
  l.map fun x => ((x.1, x.2.1, x.2.2.1), unzigZ x.2.2.2)

def mergeFZ : ℕ → P3Z → P3Z → P3Z
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, x :: p, [] => x :: p
  | n + 1, x :: p, y :: q =>
    if x.1 = y.1 then
      (if x.2 + y.2 = 0 then mergeFZ n p q else (x.1, x.2 + y.2) :: mergeFZ n p q)
    else if monLt x.1 y.1 then x :: mergeFZ n p (y :: q)
    else y :: mergeFZ n (x :: p) q

theorem eval_mergeFZ : ∀ (n : ℕ) (p q : P3Z) (u v t : ℝ),
    eval (toQ (mergeFZ n p q)) u v t = eval (toQ p) u v t + eval (toQ q) u v t
  | 0, p, q, u, v, t => by simp [mergeFZ, toQ_append, eval_append]
  | _ + 1, [], q, u, v, t => by simp [mergeFZ]
  | _ + 1, x :: p, [], u, v, t => by simp [mergeFZ]
  | n + 1, x :: p, y :: q, u, v, t => by
    simp only [mergeFZ]
    split_ifs with h1 h2 h3
    · have h2' : ((x.2 : ℚ) : ℝ) + ((y.2 : ℚ) : ℝ) = 0 := by exact_mod_cast h2
      rw [eval_mergeFZ n p q, toQ_cons, toQ_cons, eval_cons, eval_cons, h1]
      have : ((x.2 : ℚ) : ℝ) * mono y.1 u v t + ((y.2 : ℚ) : ℝ) * mono y.1 u v t = 0 := by
        rw [← add_mul, h2', zero_mul]
      simp only at this ⊢
      linarith
    · rw [toQ_cons, eval_cons, eval_mergeFZ n p q, toQ_cons, toQ_cons, eval_cons, eval_cons, h1]
      push_cast; ring
    · rw [toQ_cons, eval_cons, eval_mergeFZ n p (y :: q), toQ_cons, toQ_cons, eval_cons, eval_cons]
      ring
    · rw [toQ_cons, eval_cons, eval_mergeFZ n (x :: p) q, toQ_cons, toQ_cons, eval_cons, eval_cons]
      ring

def mergeZ (p q : P3Z) : P3Z := mergeFZ (p.length + q.length) p q

@[simp] theorem eval_mergeZ (p q : P3Z) (u v t : ℝ) :
    eval (toQ (mergeZ p q)) u v t = eval (toQ p) u v t + eval (toQ q) u v t :=
  eval_mergeFZ _ _ _ _ _ _

def scaleZ (c : ℤ) (p : P3Z) : P3Z := p.map fun x => (x.1, c * x.2)

@[simp] theorem eval_scaleZ (c : ℤ) (p : P3Z) (u v t : ℝ) :
    eval (toQ (scaleZ c p)) u v t = c * eval (toQ p) u v t := by
  induction p with
  | nil => simp [scaleZ]
  | cons x p ih =>
    simp only [scaleZ, List.map_cons, toQ_cons, eval_cons] at ih ⊢
    rw [ih]; push_cast; ring

def sumPairsZ : List P3Z → List P3Z
  | p :: q :: r => mergeZ p q :: sumPairsZ r
  | l => l

theorem sum_sumPairsZ (u v t : ℝ) : ∀ l : List P3Z,
    ((sumPairsZ l).map (fun p => eval (toQ p) u v t)).sum =
      (l.map (fun p => eval (toQ p) u v t)).sum
  | p :: q :: r => by
    simp only [sumPairsZ, List.map_cons, List.sum_cons, eval_mergeZ, sum_sumPairsZ u v t r]; ring
  | [p] => by simp [sumPairsZ]
  | [] => by simp [sumPairsZ]

def sumAllFZ : ℕ → List P3Z → P3Z
  | 0, l => l.foldr mergeZ []
  | _ + 1, [] => []
  | _ + 1, [p] => p
  | n + 1, p :: q :: r => sumAllFZ n (sumPairsZ (p :: q :: r))

theorem eval_sumAllFZ (u v t : ℝ) : ∀ (n : ℕ) (l : List P3Z),
    eval (toQ (sumAllFZ n l)) u v t = (l.map (fun p => eval (toQ p) u v t)).sum
  | 0, l => by
    induction l with
    | nil => simp [sumAllFZ]
    | cons p l ih => simp only [sumAllFZ, List.foldr_cons, eval_mergeZ, List.map_cons,
        List.sum_cons] at ih ⊢; rw [ih]
  | _ + 1, [] => by simp [sumAllFZ]
  | _ + 1, [p] => by simp [sumAllFZ]
  | n + 1, p :: q :: r => by
    rw [sumAllFZ, eval_sumAllFZ u v t n, sum_sumPairsZ]

def sumAllZ (l : List P3Z) : P3Z := sumAllFZ l.length l

@[simp] theorem eval_sumAllZ (l : List P3Z) (u v t : ℝ) :
    eval (toQ (sumAllZ l)) u v t = (l.map (fun p => eval (toQ p) u v t)).sum :=
  eval_sumAllFZ _ _ _ _ _

def smulMZ (c : ℤ) (m : Mon) (q : P3Z) : P3Z :=
  q.map fun y => ((m.1 + y.1.1, m.2.1 + y.1.2.1, m.2.2 + y.1.2.2), c * y.2)

theorem eval_smulMZ (c : ℤ) (m : Mon) (q : P3Z) (u v t : ℝ) :
    eval (toQ (smulMZ c m q)) u v t = c * mono m u v t * eval (toQ q) u v t := by
  induction q with
  | nil => simp [smulMZ]
  | cons y q ih =>
    simp only [smulMZ, List.map_cons, toQ_cons, eval_cons] at ih ⊢
    rw [ih, mono_add]; push_cast; ring

def mulPZ (p q : P3Z) : P3Z := sumAllZ (p.map fun x => smulMZ x.2 x.1 q)

@[simp] theorem eval_mulPZ (p q : P3Z) (u v t : ℝ) :
    eval (toQ (mulPZ p q)) u v t = eval (toQ p) u v t * eval (toQ q) u v t := by
  rw [mulPZ, eval_sumAllZ]
  induction p with
  | nil => simp
  | cons x p ih =>
    simp only [List.map_cons, List.sum_cons, eval_smulMZ, toQ_cons, eval_cons] at ih ⊢
    rw [ih]; push_cast; ring

def isZeroZ (p : P3Z) : Bool := p.all fun x => decide (x.2 = 0)

theorem eval_eq_zero_of_isZeroZ {p : P3Z} (h : isZeroZ p = true) (u v t : ℝ) :
    eval (toQ p) u v t = 0 := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [isZeroZ, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h ih
    rw [toQ_cons, eval_cons, h.1, ih h.2]; simp

def combPZ (r : List ℤ) (b : List P3Z) : P3Z := sumAllZ (List.zipWith scaleZ r b)

theorem eval_combPZ (r : List ℤ) (b : List P3Z) (u v t : ℝ) :
    eval (toQ (combPZ r b)) u v t =
      dotR (r.map Int.cast) (b.map (fun p => eval (toQ p) u v t)) := by
  rw [combPZ, eval_sumAllZ]
  induction r generalizing b with
  | nil => simp
  | cons c r ih => cases b with
    | nil => simp
    | cons p b =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, eval_scaleZ, ih,
        dotR_cons_cons]
      push_cast; ring

def gramRowsZ : List (List ℤ) → List P3Z → List P3Z
  | row :: rows, b :: bs =>
    mulPZ b (mergeZ (scaleZ (row.headD 0) b) (scaleZ 2 (combPZ row.tail bs))) :: gramRowsZ rows bs
  | _, _ => []

/-- The Gram polynomial `∑_{i,j} Q_ij b_i b_j` in integer arithmetic. -/
def gramPZ (Q : List (List ℤ)) (b : List P3Z) : P3Z := sumAllZ (gramRowsZ Q b)

theorem eval_gramPZ (Q : List (List ℤ)) (b : List P3Z) (u v t : ℝ) :
    eval (toQ (gramPZ Q b)) u v t =
      bf (castQ Q) (b.map (fun p => eval (toQ p) u v t)) (b.map (fun p => eval (toQ p) u v t)) := by
  rw [gramPZ, eval_sumAllZ]
  induction Q generalizing b with
  | nil => cases b <;> simp [gramRowsZ, castQ]
  | cons row rows ih => cases b with
    | nil => simp [gramRowsZ, castQ]
    | cons p b =>
      simp only [gramRowsZ, List.map_cons, List.sum_cons, eval_mulPZ, eval_mergeZ, eval_scaleZ,
        eval_combPZ, ih, castQ, bf]
      rw [← castQ]
      have : ((row.map (Int.cast : ℤ → ℚ)).headD 0 : ℝ) = ((row.headD 0 : ℤ) : ℝ) := by
        cases row <;> simp
      rw [this, ← List.map_tail]
      push_cast; ring

theorem dotR_map_mul_right (k : ℝ) : ∀ (r : List ℚ) (x : List ℝ),
    dotR r (x.map (k * ·)) = k * dotR r x
  | [], x => by simp
  | c :: r, [] => by simp
  | c :: r, x :: xs => by
    simp only [List.map_cons, dotR_cons_cons, dotR_map_mul_right k r xs]; ring

theorem bf_map_mul_args (k : ℝ) : ∀ (Q : List (List ℚ)) (x y : List ℝ),
    bf Q (x.map (k * ·)) (y.map (k * ·)) = k ^ 2 * bf Q x y
  | [], x, y => by simp
  | row :: Q, x, y => by
    rw [bf_headD_tail, bf_headD_tail, ← List.map_tail, ← List.map_tail, bf_map_mul_args k Q,
      dotR_map_mul_right, dotR_map_mul_right]
    rcases x with _ | ⟨a, x⟩ <;> rcases y with _ | ⟨b, y⟩ <;> simp; ring

/-- `u^0, …, u^{n-1}` (slot `0`) or `v^0, …, v^{n-1}` (slot `1`). -/
def powsP (n : ℕ) (slot : Bool) : List P3 :=
  (List.range n).map fun i => term 1 (if slot then (0, i, 0) else (i, 0, 0))

/-- `x^0, …, x^{n-1}`. -/
noncomputable def powsR (n : ℕ) (x : ℝ) : List ℝ := (List.range n).map (x ^ ·)

theorem map_eval_powsP_false (n : ℕ) (u v t : ℝ) :
    (powsP n false).map (eval · u v t) = powsR n u := by
  simp [powsP, powsR, mono, Function.comp_def]

theorem map_eval_powsP_true (n : ℕ) (u v t : ℝ) :
    (powsP n true).map (eval · u v t) = powsR n v := by
  simp [powsP, powsR, mono, Function.comp_def]

/-! ### The six relabellings and `sym3` -/

/-- `K(u,t,v)`. -/ def fUTV (m : Mon) : Mon := (m.1, m.2.2, m.2.1)
/-- `K(v,u,t)`. -/ def fVUT (m : Mon) : Mon := (m.2.1, m.1, m.2.2)
/-- `K(v,t,u)`. -/ def fVTU (m : Mon) : Mon := (m.2.2, m.1, m.2.1)
/-- `K(t,u,v)`. -/ def fTUV (m : Mon) : Mon := (m.2.1, m.2.2, m.1)
/-- `K(t,v,u)`. -/ def fTVU (m : Mon) : Mon := (m.2.2, m.2.1, m.1)
/-- `K(1,u,u)`. -/ def f1UU (m : Mon) : Mon := (m.2.1 + m.2.2, 0, 0)
/-- `K(u,1,u)`. -/ def fU1U (m : Mon) : Mon := (m.1 + m.2.2, 0, 0)
/-- `K(u,u,1)`. -/ def fUU1 (m : Mon) : Mon := (m.1 + m.2.1, 0, 0)
/-- `p(t,1,1)`. -/ def fT (m : Mon) : Mon := (0, 0, m.1)

/-- The `S₃` average `sym3` as a polynomial. -/
def symP (p : P3) : P3 :=
  scale (1 / 6)
    (sumAll [p, relabS fUTV p, relabS fVUT p, relabS fVTU p, relabS fTUV p, relabS fTVU p])

theorem eval_symP (p : P3) (u v t : ℝ) :
    eval (symP p) u v t = sym3 (fun a b c => eval p a b c) u v t := by
  have e1 := eval_relabS fUTV p (u := u) (v := v) (t := t) (u' := u) (v' := t) (t' := v)
    (fun m => by simp only [fUTV, mono]; ring)
  have e2 := eval_relabS fVUT p (u := u) (v := v) (t := t) (u' := v) (v' := u) (t' := t)
    (fun m => by simp only [fVUT, mono]; ring)
  have e3 := eval_relabS fVTU p (u := u) (v := v) (t := t) (u' := v) (v' := t) (t' := u)
    (fun m => by simp only [fVTU, mono]; ring)
  have e4 := eval_relabS fTUV p (u := u) (v := v) (t := t) (u' := t) (v' := u) (t' := v)
    (fun m => by simp only [fTUV, mono]; ring)
  have e5 := eval_relabS fTVU p (u := u) (v := v) (t := t) (u' := t) (v' := v) (t' := u)
    (fun m => by simp only [fTVU, mono]; ring)
  simp only [symP, eval_scale, eval_sumAll, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, e1, e2, e3, e4, e5, sym3]
  push_cast; ring

theorem eval_relab_f1UU (p : P3) (u v t : ℝ) : eval (relabS f1UU p) u v t = eval p 1 u u :=
  eval_relabS _ _ fun m => by simp [f1UU, mono, pow_add]

theorem eval_relab_fU1U (p : P3) (u v t : ℝ) : eval (relabS fU1U p) u v t = eval p u 1 u :=
  eval_relabS _ _ fun m => by simp [fU1U, mono, pow_add]

theorem eval_relab_fUU1 (p : P3) (u v t : ℝ) : eval (relabS fUU1 p) u v t = eval p u u 1 :=
  eval_relabS _ _ fun m => by simp [fUU1, mono, pow_add]

theorem eval_relab_fT (p : P3) (u v t : ℝ) : eval (relabS fT p) u v t = eval p t 1 1 :=
  eval_relabS _ _ fun m => by simp [fT, mono]

/-! ### Certificate data and the checks -/

/-- Data of a Bachoc–Vallentin certificate on `S³`, all rational:
`G = ∑_k a_k gegenbauer4 k` (`k = 0, 1, …`) together with matrices `GF_j` such that
`G(t) = ∑_j ⟨GF_j, (u^i v^l)⟩ bvQ j` identically (the addition theorem on `S³`, which makes `G`
two-point positive once every `GF_j` passes `psdCheck`), `K = ∑_k ⟨F_k, (u^i v^j)⟩ bvQ k`, the
matrix `b`, the Gram
matrices `T₀, T₁` of the pair inequality on `[-1, s]` (bases `u^i`), and the Gram matrices of the
triple inequality with their bases, multiplied by `1`, by `(u+1)(s-u)` and by
`g = 1 + 2uvt - u² - v² - t²`. -/
structure BVData where
  s : ℚ
  a : List ℚ
  GF : List (List (List ℚ))
  F : List (List (List ℚ))
  b₁₁ : ℚ
  b₁₂ : ℚ
  b₂₂ : ℚ
  T₀ : List (List ℚ)
  T₁ : List (List ℚ)
  S₀ : List (List (List ℚ) × List P3)
  Sᵤ : List (List (List ℚ) × List P3)
  S_g : List (List (List ℚ) × List P3)

/-- `G` as a polynomial in the variable `u`. -/
def gAux : ℕ → List ℚ → List P3
  | _, [] => []
  | k, c :: a => scale (c / (k + 1)) (chebPair k).1 :: gAux (k + 1) a

/-- `G = ∑_k a_k gegenbauer4 k`. -/
noncomputable def gFun : ℕ → List ℚ → ℝ → ℝ
  | _, [], _ => 0
  | k, c :: a, x => c * gegenbauer4 k x + gFun (k + 1) a x

theorem eval_gAux (u v t : ℝ) : ∀ (k : ℕ) (a : List ℚ),
    ((gAux k a).map (eval · u v t)).sum = gFun k a u
  | _, [] => by simp [gAux, gFun]
  | k, c :: a => by
    simp only [gAux, gFun, List.map_cons, List.sum_cons, eval_scale, eval_gAux u v t (k + 1) a,
      (eval_chebPair u v t k).1, gegenbauer4]
    push_cast; ring

/-- `K = ∑_k ⟨F_k, (u^i v^j)⟩ bvQ k` as a polynomial. -/
def kAux : ℕ → List (List (List ℚ)) → List P3
  | _, [] => []
  | k, f :: F =>
    mulP (bfP f (powsP f.length false) (powsP f.length true)) (legP k) :: kAux (k + 1) F

/-- `K = ∑_k ⟨F_k, (u^i v^j)⟩ bvQ k`. -/
noncomputable def kFun : ℕ → List (List (List ℚ)) → ℝ → ℝ → ℝ → ℝ
  | _, [], _, _, _ => 0
  | k, f :: F, u, v, t =>
    bf f (powsR f.length u) (powsR f.length v) * bvQ k u v t + kFun (k + 1) F u v t

theorem eval_kAux (u v t : ℝ) : ∀ (k : ℕ) (F : List (List (List ℚ))),
    ((kAux k F).map (eval · u v t)).sum = kFun k F u v t
  | _, [] => by simp [kAux, kFun]
  | k, f :: F => by
    simp only [kAux, kFun, List.map_cons, List.sum_cons, eval_mulP, eval_bfP,
      map_eval_powsP_false, map_eval_powsP_true, eval_legP, eval_kAux u v t (k + 1) F]

/-- `(u + 1)(s - u)`. -/
def linP (s : ℚ) : P3 := mulP (merge uP (constP 1)) (merge (constP s) (scale (-1) uP))
/-- `g = 1 + 2uvt - u² - v² - t²`. -/
def gramDetP : P3 :=
  sumAll [constP 1, scale 2 (mulP uP (mulP vP tP)), scale (-1) (mulP uP uP),
    scale (-1) (mulP vP vP), scale (-1) (mulP tP tP)]

@[simp] theorem eval_linP (s : ℚ) (u v t : ℝ) : eval (linP s) u v t = (u + 1) * (s - u) := by
  simp only [linP, eval_mulP, eval_merge, eval_uP, eval_constP, eval_scale]; push_cast; ring

@[simp] theorem eval_gramDetP (u v t : ℝ) :
    eval gramDetP u v t = 1 + 2 * u * v * t - u ^ 2 - v ^ 2 - t ^ 2 := by
  simp only [gramDetP, eval_sumAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    eval_constP, eval_scale, eval_mulP, eval_uP, eval_vP, eval_tP]
  push_cast; ring

/-- The sum of the Gram polynomials of a list of blocks. -/
def blocksP (L : List (List (List ℚ) × List P3)) : P3 := sumAll (L.map fun x => gramP x.1 x.2)

namespace BVData

variable (D : BVData)

/-- `G` as a polynomial. -/
def gP : P3 := sumAll (gAux 0 D.a)
/-- `G(t) - ∑_j ⟨GF_j, (u^i v^l)⟩ bvQ j`, which the certificate makes `0`. -/
def gCheckP : P3 := sumAll [relabS fT D.gP, scale (-1) (sumAll (kAux 0 D.GF))]

/-- `sym3 K` as a polynomial. -/
def symKP : P3 := symP (sumAll (kAux 0 D.F))
/-- `σ₀ + (u+1)(s-u) σᵤ + g σ_g`. -/
def sosP : P3 :=
  sumAll [blocksP D.S₀, mulP (linP D.s) (blocksP D.Sᵤ), mulP gramDetP (blocksP D.S_g)]

/-- Pair identity:
`G(u) + 2b₁₂ + b₂₂ + 1 + (sym3 K)(1,u,u) + (u,1,u) + (u,u,1) + τ₀ + (u+1)(s-u) τ₁`,
which the certificate makes `0`. -/
def pairP : P3 :=
  sumAll [D.gP, constP (2 * D.b₁₂ + D.b₂₂ + 1), relabS f1UU D.symKP, relabS fU1U D.symKP,
    relabS fUU1 D.symKP, gramP D.T₀ (powsP D.T₀.length false),
    mulP (linP D.s) (gramP D.T₁ (powsP D.T₁.length false))]

/-- Triple identity: `b₂₂ + sym3 K + sym3 (σ₀ + (u+1)(s-u) σᵤ + g σ_g)`, which the certificate
makes `0`. -/
def tripleP : P3 := sumAll [constP D.b₂₂, D.symKP, symP D.sosP]

/-- The scalar sign conditions: `b` positive semidefinite, and the degrees covered by the
generated addition theorems. -/
def checkScalars : Bool :=
  decide (0 ≤ D.b₁₁) && decide (0 ≤ D.b₂₂) && decide (D.b₁₂ ^ 2 ≤ D.b₁₁ * D.b₂₂) &&
    decide (D.F.length ≤ 11) && decide (D.GF.length ≤ 11)

/-- The sign conditions: every matrix positive definite by `psdCheck`, `b` positive
semidefinite, and the degrees covered by the generated addition theorems. -/
def checkSigns : Bool :=
  D.GF.all (fun f => psdCheck f.length f) && D.F.all (fun f => psdCheck f.length f) &&
    psdCheck D.T₀.length D.T₀ && psdCheck D.T₁.length D.T₁ &&
    D.S₀.all (fun x => psdCheck x.1.length x.1) && D.Sᵤ.all (fun x => psdCheck x.1.length x.1) &&
    D.S_g.all (fun x => psdCheck x.1.length x.1) && D.checkScalars

/-- The objective: `1 + G(1) + b₁₁ + sym3 K (1,1,1) < U + 1`. -/
def checkObjective (U : ℕ) : Bool :=
  decide (1 + sumCoeffs D.gP + D.b₁₁ + sumCoeffs D.symKP < U + 1)

end BVData

/-! ### Circle decompositions from the data -/

/-- Circle decompositions transfer along pointwise equality. -/
theorem circleDecomposition_congr {K K' : ℝ → ℝ → ℝ → ℝ} (h : CircleDecomposition K)
    (e : ∀ u v t, K u v t = K' u v t) : CircleDecomposition K' := by
  have : K = K' := funext fun u => funext fun v => funext fun t => e u v t
  exact this ▸ h

/-- The zero kernel. -/
theorem circleDecomposition_zero : CircleDecomposition (fun _ _ _ => 0) :=
  ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun _ _ _ _ _ _ _ _ => by simp⟩

/-- Finite sums of decomposable kernels. -/
theorem circleDecomposition_list_sum {ι : Type*} (L : List ι) (K : ι → ℝ → ℝ → ℝ → ℝ)
    (h : ∀ i ∈ L, CircleDecomposition (K i)) :
    CircleDecomposition (fun u v t => (L.map fun i => K i u v t).sum) := by
  induction L with
  | nil => simpa using circleDecomposition_zero
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

/-- `bvQ k` for `k ≤ 10`, from the generated addition theorems. -/
theorem circleDecomposition_bvQ_le : ∀ k : ℕ, k ≤ 10 → CircleDecomposition (bvQ k)
  | 0, _ => circleDecomposition_bvQ_zero
  | 1, _ => circleDecomposition_bvQ_one
  | 2, _ => circleDecomposition_bvQ_two
  | 3, _ => circleDecomposition_bvQ_3
  | 4, _ => circleDecomposition_bvQ_4
  | 5, _ => circleDecomposition_bvQ_5
  | 6, _ => circleDecomposition_bvQ_6
  | 7, _ => circleDecomposition_bvQ_7
  | 8, _ => circleDecomposition_bvQ_8
  | 9, _ => circleDecomposition_bvQ_9
  | 10, _ => circleDecomposition_bvQ_10
  | _ + 11, h => absurd h (by omega)

theorem circleDecomposition_kFun : ∀ (k : ℕ) (F : List (List (List ℚ))), k + F.length ≤ 11 →
    (∀ f ∈ F, PSDForm f) → CircleDecomposition (kFun k F)
  | k, [], _, _ => by
    exact circleDecomposition_congr circleDecomposition_zero fun u v t => by simp [kFun]
  | k, f :: F, hl, hF => by
    obtain ⟨D, hD, hbf⟩ := hF f (by simp)
    have hQ := circleDecomposition_bvQ_le k (by simp at hl; omega)
    have h1 : CircleDecomposition (fun u v t => (D.map fun p =>
        (p.1 : ℝ) *
          (dotR p.2 (powsR f.length u) * dotR p.2 (powsR f.length v) * bvQ k u v t)).sum) :=
      circleDecomposition_list_sum D _ fun p hp =>
        (hQ.mul_outer (fun x => dotR p.2 (powsR f.length x))).smul (by exact_mod_cast hD p hp)
    have h2 := circleDecomposition_kFun (k + 1) F (by simp at hl; omega)
      (fun f' hf' => hF f' (by simp [hf']))
    refine circleDecomposition_congr (h1.add h2) fun u v t => ?_
    simp only [kFun, hbf]
    congr 1
    rw [← List.sum_map_mul_right]
    exact congrArg List.sum (List.map_congr_left fun p _ => by ring)

/-! ### Soundness -/

theorem eval_blocksP_nonneg (L : List (List (List ℚ) × List P3))
    (hL : ∀ x ∈ L, PSDForm x.1) (u v t : ℝ) : 0 ≤ eval (blocksP L) u v t := by
  rw [blocksP, eval_sumAll, List.map_map]
  refine List.sum_nonneg fun z hz => ?_
  simp only [List.mem_map, Function.comp_apply] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [eval_gramP]
  exact (hL x hx).self_nonneg _

theorem tripleDomain_perm {s u v t : ℝ} (h : TripleDomain s u v t) (u' v' t' : ℝ)
    (hb : (-1 ≤ u' ∧ u' ≤ s) ∧ (-1 ≤ v' ∧ v' ≤ s) ∧ (-1 ≤ t' ∧ t' ≤ s))
    (hg : 1 + 2 * u' * v' * t' - u' ^ 2 - v' ^ 2 - t' ^ 2 =
      1 + 2 * u * v * t - u ^ 2 - v ^ 2 - t ^ 2) :
    TripleDomain s u' v' t' :=
  ⟨hb.1.1, hb.1.2, hb.2.1.1, hb.2.1.2, hb.2.2.1, hb.2.2.2, hg ▸ h.2.2.2.2.2.2⟩

/-! ### Splitting the triple identity

The triple identity is checked in pieces so that each kernel check stays small: one check per Gram
block `gramP Qᵦ Bᵦ = Gᵦ` against a polynomial `Gᵦ` written out in the data, then one check of the
identity with every block replaced by its `Gᵦ`. -/

/-- A Gram block evaluates to the given polynomial. -/
def BlockEq (x : List (List ℚ) × List P3) (G : P3) : Prop :=
  ∀ u v t : ℝ, eval (gramP x.1 x.2) u v t = eval G u v t

/-- A Gram block identity from an integer check: the matrix is `Q / den`, the basis `B / bd`,
and the polynomial `G / (den bd²)`, with `Q, B, G` integral. -/
theorem blockEqZ_sound (Q : List (List ℤ)) (den : ℚ) (B : List P3Z) (bd : ℚ) (G : P3Z)
    (h : ∀ u v t : ℝ, eval (toQ (gramPZ Q B)) u v t = eval (toQ G) u v t) :
    BlockEq (Q.map (·.map fun z : ℤ => (z : ℚ) / den), B.map fun p => scale (1 / bd) (toQ p))
      (scale (1 / (den * bd ^ 2)) (toQ G)) := by
  intro u v t
  have e := h u v t
  rw [eval_gramPZ] at e
  have hQ : Q.map (·.map fun z : ℤ => (z : ℚ) / den) = (castQ Q).map (·.map ((1 / den) * ·)) := by
    unfold castQ
    rw [List.map_map]
    refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp_apply, List.map_map]
    refine List.map_congr_left fun z _ => ?_
    simp only [Function.comp_apply]
    ring
  have hB : ((B.map fun p => scale (1 / bd) (toQ p)).map (eval · u v t)) =
      (B.map (fun p => eval (toQ p) u v t)).map (((1 / bd : ℚ) : ℝ) * ·) := by
    simp only [List.map_map]
    exact List.map_congr_left fun p _ => by simp
  simp only
  rw [eval_gramP, hQ, bf_map_mul, hB, bf_map_mul_args, eval_scale]
  push_cast
  rw [e]
  ring

/-- The Gram polynomial cut into row chunks of the given lengths (the last chunk takes the rest). -/
def gramChunksZ : List (List ℤ) → List P3Z → List ℕ → List P3Z
  | Q, B, [] => [sumAllZ (gramRowsZ Q B)]
  | Q, B, k :: ks => sumAllZ (gramRowsZ (Q.take k) B) :: gramChunksZ (Q.drop k) (B.drop k) ks

theorem gramRowsZ_split : ∀ (k : ℕ) (Q : List (List ℤ)) (B : List P3Z),
    gramRowsZ Q B = gramRowsZ (Q.take k) B ++ gramRowsZ (Q.drop k) (B.drop k)
  | 0, Q, B => by simp [gramRowsZ]
  | k + 1, [], B => by simp [gramRowsZ]
  | k + 1, row :: rows, [] => by simp [gramRowsZ]
  | k + 1, row :: rows, b :: bs => by
    simp only [List.take_succ_cons, List.drop_succ_cons, gramRowsZ, List.cons_append]
    rw [gramRowsZ_split k rows bs]

theorem eval_gramChunksZ (u v t : ℝ) : ∀ (Q : List (List ℤ)) (B : List P3Z) (ks : List ℕ),
    ((gramChunksZ Q B ks).map fun p => eval (toQ p) u v t).sum = eval (toQ (gramPZ Q B)) u v t
  | Q, B, [] => by simp [gramChunksZ, gramPZ]
  | Q, B, k :: ks => by
    rw [gramChunksZ, List.map_cons, List.sum_cons, eval_gramChunksZ u v t _ _ ks, gramPZ, gramPZ,
      eval_sumAllZ, eval_sumAllZ, eval_sumAllZ, gramRowsZ_split k Q B, List.map_append,
      List.sum_append]

/-- A Gram identity checked chunk by chunk: each chunk against a given polynomial, then their
sum. -/
theorem gramPZ_eval_of_chunks (Q : List (List ℤ)) (B : List P3Z) (ks : List ℕ) (Gs : List P3Z)
    (G : P3Z)
    (hc : List.Forall₂ (fun c g => isZeroZ (sumAllZ [c, scaleZ (-1) g]) = true)
      (gramChunksZ Q B ks) Gs)
    (hs : isZeroZ (sumAllZ (scaleZ (-1) G :: Gs)) = true) (u v t : ℝ) :
    eval (toQ (gramPZ Q B)) u v t = eval (toQ G) u v t := by
  rw [← eval_gramChunksZ u v t Q B ks]
  have e := eval_eq_zero_of_isZeroZ hs u v t
  simp only [eval_sumAllZ, List.map_cons, List.sum_cons, eval_scaleZ] at e
  have key : ∀ {cs gs : List P3Z},
      List.Forall₂ (fun c g => isZeroZ (sumAllZ [c, scaleZ (-1) g]) = true) cs gs →
      (cs.map fun p => eval (toQ p) u v t).sum = (gs.map fun p => eval (toQ p) u v t).sum := by
    intro cs gs h
    induction h with
    | nil => rfl
    | cons h _ ih =>
      have e1 := eval_eq_zero_of_isZeroZ h u v t
      simp only [eval_sumAllZ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        eval_scaleZ, add_zero] at e1
      simp only [List.map_cons, List.sum_cons, ih]
      push_cast at e1
      linarith
  rw [key hc]
  push_cast at e
  linarith

/-- The unsplit integer check. -/
theorem gramPZ_eval_of_isZero {Q : List (List ℤ)} {B : List P3Z} {G : P3Z}
    (h : isZeroZ (sumAllZ [gramPZ Q B, scaleZ (-1) G]) = true) (u v t : ℝ) :
    eval (toQ (gramPZ Q B)) u v t = eval (toQ G) u v t := by
  have e := eval_eq_zero_of_isZeroZ h u v t
  simp only [eval_sumAllZ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eval_scaleZ,
    add_zero] at e
  push_cast at e
  linarith

theorem eval_blocksP_of_forall₂ : ∀ {L : List (List (List ℚ) × List P3)} {G : List P3},
    List.Forall₂ BlockEq L G → ∀ u v t : ℝ, eval (blocksP L) u v t = eval (sumAll G) u v t
  | _, _, .nil, u, v, t => by simp [blocksP]
  | x :: L, g :: G, .cons h hL, u, v, t => by
    have e := h u v t
    have ih := eval_blocksP_of_forall₂ hL u v t
    simp only [blocksP, eval_sumAll, List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def] at ih ⊢
    rw [ih, e]

namespace BVData

variable (D : BVData)

/-- `sosP` with every Gram block replaced by a given polynomial. -/
def sosSplitP (G₀ Gᵤ G_g : List P3) : P3 :=
  sumAll [sumAll G₀, mulP (linP D.s) (sumAll Gᵤ), mulP gramDetP (sumAll G_g)]

/-- The triple identity with every Gram block replaced by a given polynomial. -/
def tripleSplitP (G₀ Gᵤ G_g : List P3) (KS : P3) : P3 :=
  sumAll [constP D.b₂₂, KS, symP (D.sosSplitP G₀ Gᵤ G_g)]

theorem tripleP_eval_zero_of_split {G₀ Gᵤ G_g : List P3} {KS : P3}
    (h₀ : List.Forall₂ BlockEq D.S₀ G₀)
    (hᵤ : List.Forall₂ BlockEq D.Sᵤ Gᵤ) (h_g : List.Forall₂ BlockEq D.S_g G_g)
    (hK : isZero (sumAll [D.symKP, scale (-1) KS]) = true)
    (h : isZero (D.tripleSplitP G₀ Gᵤ G_g KS) = true) (u v t : ℝ) : eval D.tripleP u v t = 0 := by
  have hs : (fun a b c => eval D.sosP a b c) = fun a b c => eval (D.sosSplitP G₀ Gᵤ G_g) a b c := by
    funext a b c
    simp only [sosP, sosSplitP, eval_sumAll, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, eval_mulP, eval_blocksP_of_forall₂ h₀, eval_blocksP_of_forall₂ hᵤ,
      eval_blocksP_of_forall₂ h_g]
  have e := eval_eq_zero_of_isZero h u v t
  have eK := eval_eq_zero_of_isZero hK u v t
  simp only [tripleSplitP, tripleP, eval_sumAll, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, eval_symP, eval_scale, add_zero] at e eK ⊢
  rw [hs]
  push_cast at eK
  linarith

end BVData

namespace BVData

variable (D : BVData)

theorem eval_symKP (a b c : ℝ) : eval D.symKP a b c = sym3 (kFun 0 D.F) a b c := by
  rw [symKP, eval_symP]
  have : (fun a b c => eval (sumAll (kAux 0 D.F)) a b c) = kFun 0 D.F := by
    funext a b c; rw [eval_sumAll, eval_kAux]
  rw [this]

theorem eval_gP (u v t : ℝ) : eval D.gP u v t = gFun 0 D.a u := by
  rw [gP, eval_sumAll, eval_gAux]

theorem sosP_nonneg (hS : ∀ x ∈ D.S₀, PSDForm x.1) (hU : ∀ x ∈ D.Sᵤ, PSDForm x.1)
    (hG : ∀ x ∈ D.S_g, PSDForm x.1)
    {u v t : ℝ} (h : TripleDomain D.s u v t) : 0 ≤ eval D.sosP u v t := by
  obtain ⟨hu1, hu2, -, -, -, -, hg⟩ := h
  simp only [sosP, eval_sumAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    eval_mulP, eval_linP, eval_gramDetP, add_zero]
  have h0 := eval_blocksP_nonneg _ hS u v t
  have h1 := eval_blocksP_nonneg _ hU u v t
  have h2 := eval_blocksP_nonneg _ hG u v t
  have hl : 0 ≤ (u + 1) * ((D.s : ℝ) - u) := mul_nonneg (by linarith) (by linarith)
  have := mul_nonneg hl h1
  have := mul_nonneg hg h2
  linarith

/-- **Soundness of the checks**, with the positive semidefiniteness of every matrix given as
`PSDForm` (from `psdCheck` or `ldlCheck`, one kernel check per matrix). -/
theorem circleCertOf (U : ℕ) (ha : ∀ f ∈ D.GF, PSDForm f) (hF : ∀ f ∈ D.F, PSDForm f)
    (hT0 : PSDForm D.T₀) (hT1 : PSDForm D.T₁) (hS0 : ∀ x ∈ D.S₀, PSDForm x.1)
    (hSu : ∀ x ∈ D.Sᵤ, PSDForm x.1) (hSg : ∀ x ∈ D.S_g, PSDForm x.1)
    (hc : D.checkScalars = true) (hg : isZero D.gCheckP = true) (hp : isZero D.pairP = true)
    (ht : ∀ u v t : ℝ, eval D.tripleP u v t = 0) (ho : D.checkObjective U = true) :
    BachocVallentinCircleCert (D.s : ℝ) U := by
  simp only [checkScalars, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hb11, hb22⟩, hb12⟩, hFl⟩, hal⟩ := hc
  have hG : CircleDecomposition (fun _ _ t => gFun 0 D.a t) := by
    refine circleDecomposition_congr (circleDecomposition_kFun 0 D.GF (by omega) ha)
      fun u v t => ?_
    have h := eval_eq_zero_of_isZero hg u v t
    simp only [gCheckP, eval_sumAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      eval_relab_fT, eval_gP, eval_scale, eval_kAux, add_zero] at h
    push_cast at h
    linarith
  refine ⟨gFun 0 D.a, kFun 0 D.F, D.b₁₁, D.b₁₂, D.b₂₂, hG,
    circleDecomposition_kFun 0 D.F (by omega) hF,
    by exact_mod_cast hb11, by exact_mod_cast hb22, by exact_mod_cast hb12, ?_, ?_, ?_⟩
  · intro u hu1 hu2
    have h := eval_eq_zero_of_isZero hp u 1 1
    simp only [pairP, eval_sumAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      eval_constP, eval_relab_f1UU, eval_relab_fU1U, eval_relab_fUU1, eval_symKP, eval_gP,
      eval_gramP, eval_mulP, eval_linP, map_eval_powsP_false, add_zero] at h
    have hT0' := hT0.self_nonneg (powsR D.T₀.length u)
    have hT1' := hT1.self_nonneg (powsR D.T₁.length u)
    have hl : 0 ≤ (u + 1) * ((D.s : ℝ) - u) := mul_nonneg (by linarith) (by linarith)
    have := mul_nonneg hl hT1'
    push_cast at h
    linarith
  · intro u v t hdom
    have h := ht u v t
    simp only [tripleP, eval_sumAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      eval_constP, eval_symKP, eval_symP, add_zero] at h
    have hd2 := hdom
    obtain ⟨hu1, hu2, hv1, hv2, ht1, ht2, -⟩ := hd2
    have p1 := D.sosP_nonneg hS0 hSu hSg hdom
    have p2 := D.sosP_nonneg hS0 hSu hSg (tripleDomain_perm hdom u t v
      ⟨⟨hu1, hu2⟩, ⟨ht1, ht2⟩, ⟨hv1, hv2⟩⟩ (by ring))
    have p3 := D.sosP_nonneg hS0 hSu hSg (tripleDomain_perm hdom v u t
      ⟨⟨hv1, hv2⟩, ⟨hu1, hu2⟩, ⟨ht1, ht2⟩⟩ (by ring))
    have p4 := D.sosP_nonneg hS0 hSu hSg (tripleDomain_perm hdom v t u
      ⟨⟨hv1, hv2⟩, ⟨ht1, ht2⟩, ⟨hu1, hu2⟩⟩ (by ring))
    have p5 := D.sosP_nonneg hS0 hSu hSg (tripleDomain_perm hdom t u v
      ⟨⟨ht1, ht2⟩, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩ (by ring))
    have p6 := D.sosP_nonneg hS0 hSu hSg (tripleDomain_perm hdom t v u
      ⟨⟨ht1, ht2⟩, ⟨hv1, hv2⟩, ⟨hu1, hu2⟩⟩ (by ring))
    simp only [sym3] at h ⊢
    linarith
  · simp only [checkObjective, decide_eq_true_eq] at ho
    have e1 := D.eval_gP 1 1 1
    have e2 := D.eval_symKP 1 1 1
    rw [eval_one_one_one] at e1 e2
    rw [← e1, ← e2]
    exact_mod_cast ho

/-- **Soundness of the checks.** Data passing the four kernel checks is a circle certificate
(every matrix checked by exact Schur complements). -/
theorem circleCert (U : ℕ) (hs : D.checkSigns = true) (hg : isZero D.gCheckP = true)
    (hp : isZero D.pairP = true)
    (ht : isZero D.tripleP = true) (ho : D.checkObjective U = true) :
    BachocVallentinCircleCert (D.s : ℝ) U := by
  simp only [checkSigns, Bool.and_eq_true, List.all_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, hF⟩, hT0⟩, hT1⟩, hS0⟩, hSu⟩, hSg⟩, hc⟩ := hs
  exact D.circleCertOf U (fun f hf => psdForm_of_psdCheck (ha f hf))
    (fun f hf => psdForm_of_psdCheck (hF f hf)) (psdForm_of_psdCheck hT0)
    (psdForm_of_psdCheck hT1) (fun x hx => psdForm_of_psdCheck (hS0 x hx))
    (fun x hx => psdForm_of_psdCheck (hSu x hx)) (fun x hx => psdForm_of_psdCheck (hSg x hx))
    hc hg hp (eval_eq_zero_of_isZero ht) ho

end BVData

end MathlibExt.Geometry.BachocVallentin.PolyCheck
