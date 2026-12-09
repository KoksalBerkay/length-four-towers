import Yamamura996Target
import Yamamura996Degree
import Mathlib.GroupTheory.Solvable

/-!
# Galois group identification for Yamamura's discriminant -996 case

Proves:
1. A normal-form presentation of `GL₂(𝔽₃)` (`gl2HomOfRelations`),
2. `yamamura996_group`: from `π : J →* S₄ × C₂ × C₂` with `|ker π| = 2`,
   odd `|Abelianization B|`, and the four local inertia/Frobenius/conjugation
   hypotheses at `83, 3, 2, ∞`, we get `J ≃* TargetJ` and `J_K ≃* TargetG96`,
3. `yamamura996_galois_group`: combining `yamamura996_degree` and `yamamura996_group`
   with the coprime-degree splitting `G ≃* J_K × C₃`, we conclude
   `Gal(K_ur/K) ≃* TargetG288 = ((SL₂(𝔽₃) ⋊ Q₈) / ⟨(-I, -1)⟩) × C₃` (order 288).
-/

namespace Yamamura996

open Subgroup

/-! ### Part 1: Normal-form presentation of `GL₂(𝔽₃)` -/

/-- Generators of `GL₂(𝔽₃)`. -/
def glZ : GL2F3 := negI_GL2
def glI : GL2F3 := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0 : ZMod 3), 1; 2, 0] (by decide)
def glJ : GL2F3 := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(2 : ZMod 3), 1; 1, 1] (by decide)
def glC : GL2F3 := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : ZMod 3), 0; 1, 1] (by decide)
def glS : GL2F3 := diagNegOne

/-- Normal form `(a, b, d, e, f)` representing `z^a * i^b * j^d * c^e * s^f`. -/
abbrev GL2NF := Fin 2 × Fin 2 × Fin 2 × Fin 3 × Fin 2

/-- Evaluate a normal form in any group `H` given five elements `z, i, j, c, s`. -/
def evalNF {H : Type*} [Group H] (z i j c s : H) (t : GL2NF) : H :=
  z ^ t.1.val * i ^ t.2.1.val * j ^ t.2.2.1.val * c ^ t.2.2.2.1.val * s ^ t.2.2.2.2.val

/-- Evaluate a normal form in `GL₂(𝔽₃)`. -/
def evalGL2 (t : GL2NF) : GL2F3 := evalNF glZ glI glJ glC glS t

private def fin2Add (x y : Fin 2) : Fin 2 := ⟨(x.val + y.val) % 2, Nat.mod_lt _ (by decide)⟩
private def fin3Add (x y : Fin 3) : Fin 3 := ⟨(x.val + y.val) % 3, Nat.mod_lt _ (by decide)⟩

private def mulI0 (a b d : Fin 2) : Fin 2 × Fin 2 × Fin 2 :=
  (fin2Add (fin2Add a d) b, fin2Add b 1, d)

private def mulJ0 (a b d : Fin 2) : Fin 2 × Fin 2 × Fin 2 :=
  (fin2Add a d, b, fin2Add d 1)

def nfMulZ (t : GL2NF) : GL2NF :=
  (fin2Add t.1 1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2)

def nfMulS (t : GL2NF) : GL2NF :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1, fin2Add t.2.2.2.2 1)

def nfMulC (t : GL2NF) : GL2NF :=
  let (a, b, d, e, f) := t
  (a, b, d, fin3Add e (match f with | 0 => 1 | 1 => 2), f)

def nfMulI (t : GL2NF) : GL2NF :=
  let (a, b, d, e, f) := t
  let a' := match f with | 0 => a | 1 => fin2Add a 1
  let (a1, b1, d1) :=
    match e with
    | 0 => mulI0 a' b d
    | 1 => mulJ0 a' b d
    | 2 =>
      let (a0, b0, d0) := mulI0 a' b d
      mulJ0 a0 b0 d0
  (a1, b1, d1, e, f)

def nfMulJ0 (a b d : Fin 2) (e : Fin 3) : GL2NF :=
  let (a1, b1, d1) :=
    match e with
    | 0 => mulJ0 a b d
    | 1 =>
      let (a0, b0, d0) := mulI0 a b d
      mulJ0 a0 b0 d0
    | 2 => mulI0 a b d
  (a1, b1, d1, e, 0)

def nfMulJ (t : GL2NF) : GL2NF :=
  let (a, b, d, e, f) := t
  match f with
  | 0 => nfMulJ0 a b d e
  | 1 =>
    let tI := nfMulI (a, b, d, e, 0)
    let t0 := nfMulJ0 tI.1 tI.2.1 tI.2.2.1 tI.2.2.2.1
    (fin2Add t0.1 1, t0.2.1, t0.2.2.1, t0.2.2.2.1, 1)

/-- Right multiplication of a normal form by another normal form. -/
def nfMul (x y : GL2NF) : GL2NF :=
  let x1 := match y.1 with | 0 => x | 1 => nfMulZ x
  let x2 := match y.2.1 with | 0 => x1 | 1 => nfMulI x1
  let x3 := match y.2.2.1 with | 0 => x2 | 1 => nfMulJ x2
  let x4 := match y.2.2.2.1 with | 0 => x3 | 1 => nfMulC x3 | 2 => nfMulC (nfMulC x3)
  match y.2.2.2.2 with | 0 => x4 | 1 => nfMulS x4

lemma evalGL2_injective : Function.Injective evalGL2 := by
  decide

lemma evalGL2_bijective : Function.Bijective evalGL2 := by
  have hcard : Fintype.card GL2NF = Fintype.card GL2F3 := by
    rw [card_GL2F3]; decide
  exact (Fintype.bijective_iff_injective_and_card evalGL2).mpr ⟨evalGL2_injective, hcard⟩

/-- Bijection `GL2NF ≃ GL₂(𝔽₃)`. -/
noncomputable def gl2NFEquiv : GL2NF ≃ GL2F3 :=
  Equiv.ofBijective evalGL2 evalGL2_bijective

lemma evalGL2_nfMulZ (t : GL2NF) : evalGL2 (nfMulZ t) = evalGL2 t * glZ := by revert t; decide
lemma evalGL2_nfMulS (t : GL2NF) : evalGL2 (nfMulS t) = evalGL2 t * glS := by revert t; decide
lemma evalGL2_nfMulC (t : GL2NF) : evalGL2 (nfMulC t) = evalGL2 t * glC := by revert t; decide
lemma evalGL2_nfMulI (t : GL2NF) : evalGL2 (nfMulI t) = evalGL2 t * glI := by revert t; decide
lemma evalGL2_nfMulJ (t : GL2NF) : evalGL2 (nfMulJ t) = evalGL2 t * glJ := by revert t; decide

lemma evalGL2_nfMul (x y : GL2NF) : evalGL2 (nfMul x y) = evalGL2 x * evalGL2 y := by
  have hZ : ∀ (t : GL2NF) (a : Fin 2),
      evalGL2 (match a with | 0 => t | 1 => nfMulZ t) = evalGL2 t * glZ ^ a.val := by
    intro t a; match a with | 0 => simp | 1 => simpa using evalGL2_nfMulZ t
  have hI : ∀ (t : GL2NF) (b : Fin 2),
      evalGL2 (match b with | 0 => t | 1 => nfMulI t) = evalGL2 t * glI ^ b.val := by
    intro t b; match b with | 0 => simp | 1 => simpa using evalGL2_nfMulI t
  have hJ : ∀ (t : GL2NF) (d : Fin 2),
      evalGL2 (match d with | 0 => t | 1 => nfMulJ t) = evalGL2 t * glJ ^ d.val := by
    intro t d; match d with | 0 => simp | 1 => simpa using evalGL2_nfMulJ t
  have hC : ∀ (t : GL2NF) (e : Fin 3),
      evalGL2 (match e with | 0 => t | 1 => nfMulC t | 2 => nfMulC (nfMulC t)) =
        evalGL2 t * glC ^ e.val := by
    intro t e
    match e with
    | 0 => simp
    | 1 => simpa using evalGL2_nfMulC t
    | 2 => simp [evalGL2_nfMulC, sq, mul_assoc]
  have hS : ∀ (t : GL2NF) (f : Fin 2),
      evalGL2 (match f with | 0 => t | 1 => nfMulS t) = evalGL2 t * glS ^ f.val := by
    intro t f; match f with | 0 => simp | 1 => simpa using evalGL2_nfMulS t
  simp only [nfMul, hS, hC, hJ, hI, hZ]
  change _ = evalGL2 x * (glZ ^ y.1.val * glI ^ y.2.1.val * glJ ^ y.2.2.1.val *
    glC ^ y.2.2.2.1.val * glS ^ y.2.2.2.2.val)
  simp [mul_assoc]

/-- The 10 defining relations of `GL₂(𝔽₃)` on five elements `z, i, j, c, s` of a group `H`. -/
structure GL2Relations {H : Type*} [Group H] (z i j c s : H) : Prop where
  hz2 : z * z = 1
  hzi : z * i = i * z
  hzj : z * j = j * z
  hzc : z * c = c * z
  hzs : z * s = s * z
  hi2 : i * i = z
  hj2 : j * j = z
  hij : i * j = z * j * i
  hc3 : c ^ 3 = 1
  hci : c * i = j * c
  hcj : c * j = i * j * c
  hs2 : s * s = 1
  hsc : s * c = c ^ 2 * s
  hsi : s * i = z * i * s
  hsj : s * j = z * i * j * s

section GL2Universal

variable {H : Type*} [Group H] {z i j c s : H} (R : GL2Relations z i j c s)
include R

set_option linter.unusedSimpArgs false

private lemma rel_evalNF_mulZ (t : GL2NF) :
    evalNF z i j c s (nfMulZ t) = evalNF z i j c s t * z := by
  have h1 : evalNF z i j c s t * z = z * evalNF z i j c s t := by
    rcases t with ⟨a, b, d, e, f⟩
    have hpow : ∀ (x : H) (n : ℕ), x * z = z * x → x ^ n * z = z * x ^ n := by
      intro x n hxz
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_assoc, hxz, ← mul_assoc, ih, mul_assoc]
    simp only [evalNF]
    rw [mul_assoc _ (s ^ f.val) z, hpow s _ R.hzs.symm, ← mul_assoc _ z (s ^ f.val),
      mul_assoc _ (c ^ e.val) z, hpow c _ R.hzc.symm, ← mul_assoc _ z (c ^ e.val),
      mul_assoc _ (j ^ d.val) z, hpow j _ R.hzj.symm, ← mul_assoc _ z (j ^ d.val),
      mul_assoc _ (i ^ b.val) z, hpow i _ R.hzi.symm, ← mul_assoc _ z (i ^ b.val),
      hpow z _ rfl]
    simp [mul_assoc]
  rw [h1]
  rcases t with ⟨a, b, d, e, f⟩
  fin_cases a
  · simp [nfMulZ, fin2Add, evalNF, mul_assoc]
  · simp only [nfMulZ, fin2Add, evalNF, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul,
      show (1 + 1) % 2 = 0 by decide]
    simp only [← mul_assoc, R.hz2, one_mul]

private lemma rel_evalNF_mulS (t : GL2NF) :
    evalNF z i j c s (nfMulS t) = evalNF z i j c s t * s := by
  rcases t with ⟨a, b, d, e, f⟩
  fin_cases f
  · simp [nfMulS, fin2Add, evalNF, mul_assoc]
  · simp [nfMulS, fin2Add, evalNF, mul_assoc, R.hs2]

private lemma rel_evalNF_mulC (t : GL2NF) :
    evalNF z i j c s (nfMulC t) = evalNF z i j c s t * c := by
  rcases t with ⟨a, b, d, e, f⟩
  have hc3' : c * (c * c) = 1 := by simpa [pow_succ, pow_zero, one_mul, mul_assoc] using R.hc3
  have hc3'' : c * c * c = 1 := by rw [mul_assoc, hc3']
  have hsc' : s * c = c * c * s := by simpa [sq] using R.hsc
  have hc4 : c * (c * (c * s)) = s := by rw [← mul_assoc, ← mul_assoc, hc3'', one_mul]
  fin_cases f <;> fin_cases e <;>
    simp [nfMulC, fin3Add, evalNF, sq, mul_assoc, hsc', hc3', hc3'', hc4]

private lemma rel_ji : j * i = z * i * j := by
  calc j * i = z * z * j * i := by rw [R.hz2, one_mul]
    _ = z * (z * j * i) := by simp [mul_assoc]
    _ = z * (i * j) := by rw [R.hij]
    _ = z * i * j := by simp [mul_assoc]

private lemma rel_c2i : c * c * i = i * j * (c * c) := by
  calc c * c * i = c * (c * i) := by rw [mul_assoc]
    _ = c * (j * c) := by rw [R.hci]
    _ = (c * j) * c := by rw [mul_assoc]
    _ = (i * j * c) * c := by rw [R.hcj]
    _ = i * j * (c * c) := by simp [mul_assoc]

private lemma rel_c2j : c * c * j = i * (c * c) := by
  calc c * c * j = c * (c * j) := by rw [mul_assoc]
    _ = c * (i * j * c) := by rw [R.hcj]
    _ = (c * i) * j * c := by simp [mul_assoc]
    _ = (j * c) * j * c := by rw [R.hci]
    _ = j * (c * j) * c := by simp [mul_assoc]
    _ = j * (i * j * c) * c := by rw [R.hcj]
    _ = (j * i) * j * (c * c) := by simp [mul_assoc]
    _ = (z * i * j) * j * (c * c) := by rw [rel_ji R]
    _ = z * i * (j * j) * (c * c) := by simp [mul_assoc]
    _ = z * i * z * (c * c) := by rw [R.hj2]
    _ = z * (z * i) * (c * c) := by rw [mul_assoc z i z, ← R.hzi]
    _ = (z * z) * i * (c * c) := by simp [mul_assoc]
    _ = i * (c * c) := by rw [R.hz2, one_mul]

private lemma rel_mulI0 (a b d : Fin 2) :
    let (a1, b1, d1) := mulI0 a b d
    z ^ a1.val * i ^ b1.val * j ^ d1.val = z ^ a.val * i ^ b.val * j ^ d.val * i := by
  have hji := rel_ji R
  have hziz : z * (i * z) = i := by rw [← R.hzi, ← mul_assoc, R.hz2, one_mul]
  have hzjz : z * (j * z) = j := by rw [← R.hzj, ← mul_assoc, R.hz2, one_mul]
  have hizj : i * (z * j) = z * (i * j) := by rw [← mul_assoc, ← R.hzi, mul_assoc]
  have hizi : i * (z * i) = 1 := by rw [← mul_assoc, ← R.hzi, mul_assoc, R.hi2, R.hz2]
  have hz1 : z * (z * j) = j := by rw [← mul_assoc, R.hz2, one_mul]
  have hz2' : z * (z * (i * j)) = i * j := by rw [← mul_assoc, R.hz2, one_mul]
  fin_cases a <;> fin_cases b <;> fin_cases d <;>
    simp [mulI0, fin2Add, mul_assoc, hji, R.hi2, R.hz2, hizj, hizi, hziz, hzjz, hz1, hz2']
  · rw [← mul_assoc i z (i * j), ← R.hzi, mul_assoc z i (i * j), ← mul_assoc i i j, R.hi2,
      ← mul_assoc, R.hz2, one_mul]
  · rw [← mul_assoc i z (i * j), ← R.hzi, mul_assoc z i (i * j), ← mul_assoc i i j, R.hi2,
      ← mul_assoc, R.hz2, one_mul]

private lemma rel_mulJ0 (a b d : Fin 2) :
    let (a1, b1, d1) := mulJ0 a b d
    z ^ a1.val * i ^ b1.val * j ^ d1.val = z ^ a.val * i ^ b.val * j ^ d.val * j := by
  have hziz : z * (i * z) = i := by rw [← R.hzi, ← mul_assoc, R.hz2, one_mul]
  fin_cases a <;> fin_cases b <;> fin_cases d <;>
    simp [mulJ0, fin2Add, mul_assoc, R.hj2, R.hz2, R.hzi, hziz]

private lemma rel_evalNF_mulI (t : GL2NF) :
    evalNF z i j c s (nfMulI t) = evalNF z i j c s t * i := by
  rcases t with ⟨a, b, d, e, f⟩
  have hc2i := rel_c2i R
  have hmulI0 := rel_mulI0 R
  have hmulJ0 := rel_mulJ0 R
  have hbase : ∀ (a0 b0 d0 : Fin 2) (e0 : Fin 3),
      evalNF z i j c s (nfMulI (a0, b0, d0, e0, 0)) =
        evalNF z i j c s (a0, b0, d0, e0, 0) * i := by
    intro a0 b0 d0 e0
    fin_cases e0
    · simp only [nfMulI, evalNF, Fin.val_zero, pow_zero, mul_one]
      exact hmulI0 a0 b0 d0
    · simp only [nfMulI, evalNF, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
      rw [mul_assoc _ c i, R.hci, ← mul_assoc _ j c]
      congr 1
      exact hmulJ0 a0 b0 d0
    · simp only [nfMulI, evalNF, Fin.val_zero, Fin.val_two, pow_zero, pow_two, mul_one]
      rw [mul_assoc _ (c * c) i, hc2i, ← mul_assoc _ (i * j) (c * c)]
      congr 1
      have h1 := hmulI0 a0 b0 d0
      dsimp only at h1 ⊢
      have h2 := hmulJ0 (mulI0 a0 b0 d0).1 (mulI0 a0 b0 d0).2.1 (mulI0 a0 b0 d0).2.2
      dsimp only at h2
      rw [h2, h1, mul_assoc]
  fin_cases f
  · exact hbase a b d e
  · change evalNF z i j c s (nfMulI (a, b, d, e, 1)) = evalNF z i j c s (a, b, d, e, 1) * i
    have hstep : evalNF z i j c s (a, b, d, e, 1) * i =
        evalNF z i j c s (fin2Add a 1, b, d, e, 0) * i * s := by
      have h1 : evalNF z i j c s (a, b, d, e, 1) * i =
          evalNF z i j c s (a, b, d, e, 0) * z * i * s := by
        simp only [evalNF, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
        rw [mul_assoc _ s i, R.hsi]
        simp [mul_assoc]
      rw [h1, ← rel_evalNF_mulZ R (a, b, d, e, 0)]
      rfl
    rw [hstep, ← hbase (fin2Add a 1) b d e]
    simp only [nfMulI, evalNF, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]

private lemma rel_evalNF_mulJ0 (a b d : Fin 2) (e : Fin 3) :
    evalNF z i j c s (nfMulJ0 a b d e) = evalNF z i j c s (a, b, d, e, 0) * j := by
  have hc2j := rel_c2j R
  have hmulI0 := rel_mulI0 R
  have hmulJ0 := rel_mulJ0 R
  fin_cases e
  · simp only [nfMulJ0, evalNF, Fin.val_zero, pow_zero, mul_one]
    exact hmulJ0 a b d
  · simp only [nfMulJ0, evalNF, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
    rw [mul_assoc _ c j, R.hcj, ← mul_assoc _ (i * j) c]
    congr 1
    have h1 := hmulI0 a b d
    dsimp only at h1 ⊢
    have h2 := hmulJ0 (mulI0 a b d).1 (mulI0 a b d).2.1 (mulI0 a b d).2.2
    dsimp only at h2
    rw [h2, h1, mul_assoc]
  · simp only [nfMulJ0, evalNF, Fin.val_zero, Fin.val_two, pow_zero, pow_two, mul_one]
    rw [mul_assoc _ (c * c) j, hc2j, ← mul_assoc _ i (c * c)]
    congr 1
    exact hmulI0 a b d

private lemma rel_evalNF_mulJ (t : GL2NF) :
    evalNF z i j c s (nfMulJ t) = evalNF z i j c s t * j := by
  rcases t with ⟨a, b, d, e, f⟩
  fin_cases f
  · exact rel_evalNF_mulJ0 R a b d e
  · change evalNF z i j c s (nfMulJ (a, b, d, e, 1)) = evalNF z i j c s (a, b, d, e, 1) * j
    have h1 : evalNF z i j c s (a, b, d, e, 1) * j =
        evalNF z i j c s (a, b, d, e, 0) * i * j * z * s := by
      simp only [evalNF, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
      rw [mul_assoc _ s j, R.hsj]
      have hzij : z * i * j = i * j * z := by
        rw [R.hzi, mul_assoc i z j, R.hzj, ← mul_assoc]
      rw [hzij]; simp [mul_assoc]
    rw [h1]
    set tI := nfMulI (a, b, d, e, 0)
    have htIf : tI.2.2.2.2 = 0 := by simp [tI, nfMulI]
    have htI_eq : (tI.1, tI.2.1, tI.2.2.1, tI.2.2.2.1, (0 : Fin 2)) = tI := by
      rcases tI with ⟨a1, b1, d1, e1, f1⟩; simp at htIf; subst htIf; rfl
    set t0 := nfMulJ0 tI.1 tI.2.1 tI.2.2.1 tI.2.2.2.1
    have ht0f : t0.2.2.2.2 = 0 := rfl
    have h2 : evalNF z i j c s (a, b, d, e, 0) * i * j * z =
        evalNF z i j c s (nfMulZ t0) := by
      rw [rel_evalNF_mulZ R t0, rel_evalNF_mulJ0 R, htI_eq, rel_evalNF_mulI R]
    rw [h2]
    simp only [nfMulJ, nfMulZ, evalNF, ht0f, Fin.val_zero, Fin.val_one,
      pow_zero, pow_one, mul_one]
    rfl

private lemma rel_evalNF_nfMul (x y : GL2NF) :
    evalNF z i j c s (nfMul x y) = evalNF z i j c s x * evalNF z i j c s y := by
  have hZ : ∀ (t : GL2NF) (a : Fin 2),
      evalNF z i j c s (match a with | 0 => t | 1 => nfMulZ t) = evalNF z i j c s t * z ^ a.val := by
    intro t a; match a with | 0 => simp | 1 => simpa using rel_evalNF_mulZ R t
  have hI : ∀ (t : GL2NF) (b : Fin 2),
      evalNF z i j c s (match b with | 0 => t | 1 => nfMulI t) = evalNF z i j c s t * i ^ b.val := by
    intro t b; match b with | 0 => simp | 1 => simpa using rel_evalNF_mulI R t
  have hJ : ∀ (t : GL2NF) (d : Fin 2),
      evalNF z i j c s (match d with | 0 => t | 1 => nfMulJ t) = evalNF z i j c s t * j ^ d.val := by
    intro t d; match d with | 0 => simp | 1 => simpa using rel_evalNF_mulJ R t
  have hC : ∀ (t : GL2NF) (e : Fin 3),
      evalNF z i j c s (match e with | 0 => t | 1 => nfMulC t | 2 => nfMulC (nfMulC t)) =
        evalNF z i j c s t * c ^ e.val := by
    intro t e
    match e with
    | 0 => simp
    | 1 => simpa using rel_evalNF_mulC R t
    | 2 => simp [rel_evalNF_mulC R, sq, mul_assoc]
  have hS : ∀ (t : GL2NF) (f : Fin 2),
      evalNF z i j c s (match f with | 0 => t | 1 => nfMulS t) = evalNF z i j c s t * s ^ f.val := by
    intro t f; match f with | 0 => simp | 1 => simpa using rel_evalNF_mulS R t
  simp only [nfMul, hS, hC, hJ, hI, hZ]
  change _ = evalNF z i j c s x * (z ^ y.1.val * i ^ y.2.1.val * j ^ y.2.2.1.val *
    c ^ y.2.2.2.1.val * s ^ y.2.2.2.2.val)
  simp [mul_assoc]

/-- Universal property of `GL₂(𝔽₃)`: any five elements of `H` satisfying `GL2Relations`
define a group homomorphism `GL₂(𝔽₃) →* H`. -/
noncomputable def gl2HomOfRelations : GL2F3 →* H where
  toFun g := evalNF z i j c s (gl2NFEquiv.symm g)
  map_one' := by
    have h1 : gl2NFEquiv.symm 1 = (0, 0, 0, 0, 0) :=
      gl2NFEquiv.injective (by simp [gl2NFEquiv, evalGL2, evalNF])
    rw [h1]; simp [evalNF]
  map_mul' g₁ g₂ := by
    set x := gl2NFEquiv.symm g₁
    set y := gl2NFEquiv.symm g₂
    have hxy : gl2NFEquiv.symm (g₁ * g₂) = nfMul x y := by
      apply gl2NFEquiv.injective
      rw [Equiv.apply_symm_apply]
      change g₁ * g₂ = evalGL2 (nfMul x y)
      rw [evalGL2_nfMul]
      have hx : evalGL2 x = g₁ := gl2NFEquiv.apply_symm_apply g₁
      have hy : evalGL2 y = g₂ := gl2NFEquiv.apply_symm_apply g₂
      rw [hx, hy]
    rw [hxy, rel_evalNF_nfMul R x y]

lemma gl2HomOfRelations_glZ : gl2HomOfRelations R glZ = z := by
  have h : gl2NFEquiv.symm glZ = (1, 0, 0, 0, 0) :=
    gl2NFEquiv.injective (by simp [gl2NFEquiv, evalGL2, evalNF])
  simp [gl2HomOfRelations, h, evalNF]

lemma gl2HomOfRelations_glI : gl2HomOfRelations R glI = i := by
  have h : gl2NFEquiv.symm glI = (0, 1, 0, 0, 0) :=
    gl2NFEquiv.injective (by simp [gl2NFEquiv, evalGL2, evalNF])
  simp [gl2HomOfRelations, h, evalNF]

lemma gl2HomOfRelations_glJ : gl2HomOfRelations R glJ = j := by
  have h : gl2NFEquiv.symm glJ = (0, 0, 1, 0, 0) :=
    gl2NFEquiv.injective (by simp [gl2NFEquiv, evalGL2, evalNF])
  simp [gl2HomOfRelations, h, evalNF]

lemma gl2HomOfRelations_glC : gl2HomOfRelations R glC = c := by
  have h : gl2NFEquiv.symm glC = (0, 0, 0, 1, 0) :=
    gl2NFEquiv.injective (by simp [gl2NFEquiv, evalGL2, evalNF])
  simp [gl2HomOfRelations, h, evalNF]

lemma gl2HomOfRelations_glS : gl2HomOfRelations R glS = s := by
  have h : gl2NFEquiv.symm glS = (0, 0, 0, 0, 1) :=
    gl2NFEquiv.injective (by simp [gl2NFEquiv, evalGL2, evalNF])
  simp [gl2HomOfRelations, h, evalNF]

end GL2Universal

/-! ### Part 2: Parity subgroup of `S₄ × C₂ × C₂` -/

/-- The parity homomorphism `S₄ × C₂ × C₂ →* C₂` cutting out `Gal(F/K)`. -/
def s4c2c2Parity :
    Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →*
      Multiplicative (ZMod 2) where
  toFun p :=
    Multiplicative.ofAdd
      ((if Equiv.Perm.sign p.1 = 1 then (0 : ZMod 2) else 1) +
        Multiplicative.toAdd p.2.1 + Multiplicative.toAdd p.2.2)
  map_one' := by decide
  map_mul' p q := by
    rcases p with ⟨σ₁, u₁, v₁⟩
    rcases q with ⟨σ₂, u₂, v₂⟩
    rw [← ofAdd_add]
    congr 1
    have hsign : ∀ x : ℤˣ, x = 1 ∨ x = -1 := Int.units_eq_one_or
    change (if Equiv.Perm.sign (σ₁ * σ₂) = 1 then (0 : ZMod 2) else 1) +
        Multiplicative.toAdd (u₁ * u₂) + Multiplicative.toAdd (v₁ * v₂) = _
    rw [map_mul, toAdd_mul, toAdd_mul]
    rcases hsign (Equiv.Perm.sign σ₁) with h1 | h1 <;>
      rcases hsign (Equiv.Perm.sign σ₂) with h2 | h2
    · rw [h1, h2]; simp only [mul_one, ↓reduceIte]; ring
    · rw [h1, h2]; simp only [one_mul, ↓reduceIte, show (-1 : ℤˣ) ≠ 1 by decide]; ring
    · rw [h1, h2]; simp only [mul_one, ↓reduceIte, show (-1 : ℤˣ) ≠ 1 by decide]; ring
    · rw [h1, h2]; simp only [show (-1 : ℤˣ) * (-1 : ℤˣ) = 1 by decide,
        show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte]
      have h20 : (2 : ZMod 2) = 0 := by decide
      ring_nf; simp [h20]

/-! ### Part 3: Local-inertia identification of `Gal(E/ℚ)` and `Gal(E/K)` -/

/-- Standard transposition `σ₈₃ = (0 1)` in `S₄`. -/
def swap01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1

/-- Standard double transposition `τ₂ = (0 1)(2 3)` in `V₄ ⊂ S₄`. -/
def tau2 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

/-- Standard 3-cycle `(0 2 1)` in `A₄ ⊂ S₄`, conjugating `(0 1)(2 3)` to `(0 2)(1 3)`. -/
def cycle3 : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 0 1

/-- Generator of `Multiplicative (ZMod 2)`. -/
def c2Gen : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)

/-- Homomorphism `GL₂(𝔽₃) →* S₄` induced by the projective action `PGL₂(𝔽₃) ≅ S₄`,
sending `glZ ↦ 1, glI ↦ (0 1)(2 3), glJ ↦ (0 2)(1 3), glC ↦ (0 2 1), glS ↦ (0 1)`. -/
noncomputable def gl2ToS4 : GL2F3 →* Equiv.Perm (Fin 4) :=
  gl2HomOfRelations (z := (1 : Equiv.Perm (Fin 4)))
    (i := Equiv.swap 0 1 * Equiv.swap 2 3)
    (j := Equiv.swap 0 2 * Equiv.swap 1 3)
    (c := cycle3)
    (s := Equiv.swap 0 1)
    { hz2 := by decide
      hzi := by decide
      hzj := by decide
      hzc := by decide
      hzs := by decide
      hi2 := by decide
      hj2 := by decide
      hij := by decide
      hc3 := by decide
      hci := by decide
      hcj := by decide
      hs2 := by decide
      hsc := by decide
      hsi := by decide
      hsj := by decide }

lemma gl2ToS4_det_sign (g : GL2F3) :
    (if Equiv.Perm.sign (gl2ToS4 g) = 1 then (0 : ZMod 2) else 1) =
      (if g.det = 1 then (0 : ZMod 2) else 1) := by
  set t := gl2NFEquiv.symm g
  have hg : g = evalGL2 t := (gl2NFEquiv.apply_symm_apply g).symm
  rw [hg]
  have hsign : Equiv.Perm.sign (gl2ToS4 (evalGL2 t)) =
      if t.2.2.2.2 = 0 then 1 else -1 := by
    have h1 : gl2ToS4 (evalGL2 t) =
        evalNF (1 : Equiv.Perm (Fin 4))
          (Equiv.swap 0 1 * Equiv.swap 2 3)
          (Equiv.swap 0 2 * Equiv.swap 1 3)
          cycle3
          (Equiv.swap 0 1) t := by
      change evalNF _ _ _ _ _ (gl2NFEquiv.symm (gl2NFEquiv t)) = _
      rw [Equiv.symm_apply_apply]
    rw [h1]
    rcases t with ⟨a, b, d, e, f⟩
    fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;> fin_cases f <;> decide
  have hdet : (evalGL2 t).det = if t.2.2.2.2 = 0 then 1 else (-1 : (ZMod 3)ˣ) := by
    rcases t with ⟨a, b, d, e, f⟩
    fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
      (ext; decide)
  rw [hsign, hdet]
  cases hf : t.2.2.2.2 using Fin.cases
  · simp
  · simp [show (-1 : ℤˣ) ≠ 1 by decide, show (-1 : (ZMod 3)ˣ) ≠ 1 by decide]

private lemma gl2ToS4_eq_one_iff (g : GL2F3) : gl2ToS4 g = 1 → g = 1 ∨ g = negI_GL2 := by
  intro h1
  set t := gl2NFEquiv.symm g
  have hg : g = evalGL2 t := (gl2NFEquiv.apply_symm_apply g).symm
  rw [hg] at h1 ⊢
  have h1' : evalNF (1 : Equiv.Perm (Fin 4))
      (Equiv.swap 0 1 * Equiv.swap 2 3)
      (Equiv.swap 0 2 * Equiv.swap 1 3)
      cycle3
      (Equiv.swap 0 1) t = 1 := by
    simpa [gl2ToS4, gl2HomOfRelations, gl2NFEquiv] using h1
  rcases t with ⟨a, b, d, e, f⟩
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;> fin_cases f
  all_goals
    first
    | (left; ext r c; fin_cases r <;> fin_cases c <;> decide)
    | (right; ext r c; fin_cases r <;> fin_cases c <;> decide)
    | (exfalso; revert h1'; decide)

set_option maxHeartbeats 600000 in
/-- **Main group-identification theorem for Yamamura's discriminant `-996` case.**

Given a finite group `J` (modelling `Gal(E/ℚ)`) with a surjective map
`π : J →* S₄ × C₂ × C₂` whose kernel has order 2, such that:
- `hB_odd`: `B = π⁻¹(A₄ × 1 × 1)` has odd abelianization (from `|Cl(K₁)| = 3`),
- `h83`: inertia at `83` gives an involution `s ∈ J` lifting `((0 1), 1, 1)`,
- `h3`: inertia and Frobenius at `3` give commuting `v, f₃ ∈ J` with `v^2 = 1`,
  `π(v) = (1, 1, c₂)`, `(π f₃).1 ∈ A₄`, `(π f₃).2.1 = c₂`,
- `h2`: inertia and Frobenius at `2` give commuting `i₂, f₂ ∈ J` with `i₂^2 = 1`,
  `π(i₂) = ((0 1)(2 3), c₂, 1)`, `(π f₂).1 ^ 2 = (0 1)(2 3)`, `sign (π f₂).1 = -1`,
- `hInf`: complex conjugation at `∞` gives an involution `c∞ ∈ J` with
  `π(c∞) = ((0 1), c₂, c₂)`,

then `J ≃* TargetJ` and the index-2 subgroup `J_K = π⁻¹(ker s4c2c2Parity)` satisfies
`J_K ≃* TargetG96 = (SL₂(𝔽₃) ⋊ Q₈) / ⟨(-I, -1)⟩`. -/
theorem yamamura996_group {J : Type*} [Group J] [Finite J]
    (π : J →* Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
    (hπ_surj : Function.Surjective π)
    (hker2 : Nat.card π.ker = 2)
    (hB_odd : Odd (Nat.card (Abelianization
      (Subgroup.comap π ((alternatingGroup (Fin 4)).prod
        ((⊥ : Subgroup (Multiplicative (ZMod 2))).prod
          (⊥ : Subgroup (Multiplicative (ZMod 2)))))))))
    (h83 : ∃ s : J, π s = (swap01, 1, 1) ∧ s ^ 2 = 1)
    (h3 : ∃ v f3 : J, π v = (1, 1, c2Gen) ∧ v ^ 2 = 1 ∧
      (π f3).1 ∈ alternatingGroup (Fin 4) ∧ (π f3).2.1 = c2Gen ∧ f3 * v = v * f3)
    (h2 : ∃ i2 f2 : J, π i2 = (tau2, c2Gen, 1) ∧ i2 ^ 2 = 1 ∧
      (π f2).1 ^ 2 = tau2 ∧ Equiv.Perm.sign (π f2).1 = -1 ∧ f2 * i2 = i2 * f2)
    (hInf : ∃ cInf : J, π cInf = (swap01, c2Gen, c2Gen) ∧ cInf ^ 2 = 1) :
    Nonempty (J ≃* TargetJ) ∧
      Nonempty ((Subgroup.comap π s4c2c2Parity.ker) ≃* TargetG96) := by
  classical
  -- Step 1: Central involution `z` generating `π.ker`.
  have hnt_ker : Nontrivial π.ker := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨zsub, hzsub_ne1⟩ := exists_ne (1 : π.ker)
  let z : J := zsub.1
  have hz_mem : z ∈ π.ker := zsub.2
  have hz_ne1 : z ≠ 1 := fun h => hzsub_ne1 (Subtype.ext h)
  have hz_ord : orderOf zsub = 2 := by
    have hdvd : orderOf zsub ∣ Nat.card π.ker := orderOf_dvd_natCard zsub
    rw [hker2] at hdvd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hdvd with h1 | h2'
    · exact (hzsub_ne1 (orderOf_eq_one_iff.mp h1)).elim
    · exact h2'
  have hz2 : z * z = 1 := by
    have h := pow_orderOf_eq_one zsub
    rw [hz_ord, sq] at h
    exact congrArg Subtype.val h
  have hker_eq : ∀ x ∈ π.ker, x = 1 ∨ x = z := by
    intro x hx
    haveI : Fintype π.ker := Fintype.ofFinite _
    have hpair : ({1, zsub} : Finset π.ker).card = 2 := Finset.card_pair hzsub_ne1.symm
    have huniv : ({1, zsub} : Finset π.ker) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hpair, ← Nat.card_eq_fintype_card, hker2])
    have hmem : (⟨x, hx⟩ : π.ker) ∈ ({1, zsub} : Finset π.ker) := by rw [huniv]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · left; exact congrArg Subtype.val h
    · right; exact congrArg Subtype.val h
  have hz_cent : ∀ g : J, z * g = g * z := by
    intro g
    have hconj : g * z * g⁻¹ ∈ π.ker := by
      change π (g * z * g⁻¹) = 1
      rw [map_mul, map_mul, map_inv, show π z = 1 from hz_mem, mul_one, mul_inv_cancel]
    rcases hker_eq _ hconj with h1 | hz'
    · exfalso
      have : z = 1 := by
        calc z = g⁻¹ * (g * z * g⁻¹) * g := by group
          _ = g⁻¹ * 1 * g := by rw [h1]
          _ = 1 := by group
      exact hz_ne1 this
    · calc z * g = (g * z * g⁻¹) * g := by rw [hz']
        _ = g * z := by group
  have hker_of_eq : ∀ x y : J, π x = π y → x = y ∨ x = z * y := by
    intro x y hxy
    have hmem : x * y⁻¹ ∈ π.ker := by
      change π (x * y⁻¹) = 1; rw [map_mul, map_inv, hxy, mul_inv_cancel]
    rcases hker_eq _ hmem with h1 | hz'
    · left; exact eq_of_mul_inv_eq_one h1
    · right; calc x = (x * y⁻¹) * y := by group
        _ = z * y := by rw [hz']
  -- Cardinalities
  have hcard_Q : Nat.card (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 96 := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have h1 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    have h2' : Fintype.card (Multiplicative (ZMod 2)) = 2 :=
      (Fintype.card_congr Multiplicative.toAdd).trans (by decide)
    rw [h1, h2']
  have hcard_J : Nat.card J = 192 := by
    have h1 := Subgroup.card_mul_index π.ker
    rw [hker2, ← card_quotient_eq_index,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).toEquiv,
      hcard_Q] at h1
    omega
  have hcard_comap : ∀ H : Subgroup (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)),
      Nat.card (H.comap π) = 2 * Nat.card H := by
    intro H
    let πH : H.comap π →* H := (π.restrict (H.comap π)).codRestrict H (fun x => x.2)
    have hsurjH : Function.Surjective πH := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hπ_surj y
      exact ⟨⟨x, hy⟩, rfl⟩
    have hkerH : Nat.card πH.ker = 2 := by
      let eqv : πH.ker ≃ π.ker :=
        { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
          invFun := fun k => ⟨⟨k.1, by change π k.1 ∈ H; rw [show π k.1 = 1 from k.2]; exact one_mem H⟩,
            Subtype.ext k.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr eqv, hker2]
    have hm := Subgroup.card_mul_index πH.ker
    rw [hkerH, ← card_quotient_eq_index,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πH hsurjH).toEquiv] at hm
    omega
  -- Step 2: Analyze `B = π⁻¹(A₄ × 1 × 1)` and `U = π⁻¹(V₄ × 1 × 1)`.
  let HB : Subgroup (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
    (alternatingGroup (Fin 4)).prod
      ((⊥ : Subgroup (Multiplicative (ZMod 2))).prod (⊥ : Subgroup (Multiplicative (ZMod 2))))
  let B : Subgroup J := HB.comap π
  let HV4 : Subgroup (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
    V4Perm.prod
      ((⊥ : Subgroup (Multiplicative (ZMod 2))).prod (⊥ : Subgroup (Multiplicative (ZMod 2))))
  let UG : Subgroup J := HV4.comap π
  have hUG_le_B : UG ≤ B := fun g hg => ⟨V4Perm_le_alternating hg.1, hg.2.1, hg.2.2⟩
  let U : Subgroup B := UG.subgroupOf B
  have hHB_card : Nat.card HB = 12 := by
    have hbot : Nat.card (⊥ : Subgroup (Multiplicative (ZMod 2))) = 1 := Subgroup.card_bot
    rw [card_subgroup_prod, card_subgroup_prod, hbot]
    have hA4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [hA4]
  have hHV4_card : Nat.card HV4 = 4 := by
    have hbot : Nat.card (⊥ : Subgroup (Multiplicative (ZMod 2))) = 1 := Subgroup.card_bot
    rw [card_subgroup_prod, card_subgroup_prod, V4Perm_card, hbot]
  have hB_card : Nat.card B = 24 := by rw [hcard_comap HB, hHB_card]
  have hUG_card : Nat.card UG = 8 := by rw [hcard_comap HV4, hHV4_card]
  have hU_card : Nat.card U = 8 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hUG_le_B).toEquiv, hUG_card]
  have hU_idx : U.index = 3 := by
    have hm := Subgroup.card_mul_index U
    rw [hU_card, hB_card] at hm; omega
  haveI hU_norm : U.Normal := by
    haveI : V4Perm.Normal := V4Perm_normal
    haveI : HV4.Normal := inferInstance
    haveI : UG.Normal := comap_normal' π HV4
    exact Subgroup.normal_subgroupOf
  -- Any element of `J` whose image under `π` centralizes `HB` centralizes `B`!
  have hcent_B : ∀ g : J, (π g).1 = 1 → ∀ b ∈ B, g * b = b * g := by
    intro g hg1
    have hcomm_ker : ∀ b : B, g * b.1 * g⁻¹ * b.1⁻¹ ∈ π.ker := by
      intro b
      change π (g * b.1 * g⁻¹ * b.1⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]
      have hb2 : (π b.1).2.1 = 1 := b.2.2.1
      have hb3 : (π b.1).2.2 = 1 := b.2.2.2
      ext <;> simp [hg1]
    let φ : B →* π.ker :=
      { toFun := fun b => ⟨g * b.1 * g⁻¹ * b.1⁻¹, hcomm_ker b⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun b₁ b₂ => Subtype.ext (by
          change g * (b₁.1 * b₂.1) * g⁻¹ * (b₁.1 * b₂.1)⁻¹ =
            (g * b₁.1 * g⁻¹ * b₁.1⁻¹) * (g * b₂.1 * g⁻¹ * b₂.1⁻¹)
          have hc : (g * b₂.1 * g⁻¹ * b₂.1⁻¹) * b₁.1 = b₁.1 * (g * b₂.1 * g⁻¹ * b₂.1⁻¹) := by
            rcases hker_eq _ (hcomm_ker b₂) with h1 | hz'
            · rw [h1, one_mul, mul_one]
            · rw [hz']; exact hz_cent b₁.1
          calc g * (b₁.1 * b₂.1) * g⁻¹ * (b₁.1 * b₂.1)⁻¹
              = g * b₁.1 * g⁻¹ * (g * b₂.1 * g⁻¹ * b₂.1⁻¹) * b₁.1⁻¹ := by group
            _ = g * b₁.1 * g⁻¹ * b₁.1⁻¹ * (b₁.1 * (g * b₂.1 * g⁻¹ * b₂.1⁻¹)) * b₁.1⁻¹ := by group
            _ = g * b₁.1 * g⁻¹ * b₁.1⁻¹ * ((g * b₂.1 * g⁻¹ * b₂.1⁻¹) * b₁.1) * b₁.1⁻¹ := by rw [hc]
            _ = (g * b₁.1 * g⁻¹ * b₁.1⁻¹) * (g * b₂.1 * g⁻¹ * b₂.1⁻¹) := by group) }
    have hker_comm : ∀ x y : π.ker, x * y = y * x := fun x y => Subtype.ext (by
      rcases hker_eq x.1 x.2 with hx | hx <;> simp [hx, hz_cent])
    letI : CommGroup π.ker := mkCommGroup hker_comm
    have hdvd_B : Nat.card φ.range ∣ Nat.card (Abelianization B) :=
      card_range_dvd_card_abelianization φ
    have hdvd_2 : Nat.card φ.range ∣ 2 := by
      have h := Subgroup.card_subgroup_dvd_card φ.range
      rwa [hker2] at h
    have hcard1 : Nat.card φ.range = 1 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hdvd_2 with h1 | h2'
      · exact h1
      · exfalso
        rw [h2'] at hdvd_B
        rcases hB_odd with ⟨k, hk⟩
        rw [hk] at hdvd_B
        omega
    haveI : Subsingleton φ.range := Finite.card_le_one_iff_subsingleton.mp (by omega)
    intro b hb
    have h1 : (⟨φ ⟨b, hb⟩, ⟨⟨b, hb⟩, rfl⟩⟩ : φ.range) = 1 := Subsingleton.elim _ _
    have h2' : g * b * g⁻¹ * b⁻¹ = 1 := congrArg (fun x : φ.range => x.1.1) h1
    calc g * b = (g * b * g⁻¹ * b⁻¹) * (b * g) := by group
      _ = 1 * (b * g) := by rw [h2']
      _ = b * g := one_mul _
  -- Step 3: `U` is non-abelian, and pick `s` from `h83` and `c ∈ B` of order 3.
  obtain ⟨s, hs_pi, hs2_pow⟩ := h83
  have hs2 : s * s = 1 := by simpa [sq] using hs2_pow
  obtain ⟨c0, hc0_pi⟩ := hπ_surj (cycle3, 1, 1)
  have hc0_B : c0 ∈ B := by
    change π c0 ∈ HB; rw [hc0_pi]
    refine ⟨?_, rfl, rfl⟩
    show Equiv.Perm.sign cycle3 = 1; decide
  have hc0_3_ker : c0 ^ 3 ∈ π.ker := by
    change π (c0 ^ 3) = 1
    rw [map_pow, hc0_pi]
    ext x
    · fin_cases x <;> decide
    · rfl
    · rfl
  let c : J := if c0 ^ 3 = 1 then c0 else z * c0
  have hc_pi : π c = (cycle3, 1, 1) := by
    dsimp only [c]; split_ifs
    · exact hc0_pi
    · rw [map_mul, show π z = 1 from hz_mem, one_mul, hc0_pi]
  have hc_B : c ∈ B := by
    change π c ∈ HB; rw [hc_pi]
    refine ⟨?_, rfl, rfl⟩
    show Equiv.Perm.sign cycle3 = 1; decide
  have hc3 : c ^ 3 = 1 := by
    dsimp only [c]; split_ifs with h1
    · exact h1
    · rcases hker_eq _ hc0_3_ker with h1' | hz'
      · exact (h1 h1').elim
      · have hcomm : Commute z c0 := hz_cent c0
        calc (z * c0) ^ 3 = z ^ 3 * c0 ^ 3 := hcomm.mul_pow 3
          _ = (z * z * z) * z := by rw [hz', pow_succ, pow_succ, pow_one]
          _ = 1 := by rw [hz2, one_mul, hz2]
  have hsc : s * c = c ^ 2 * s := by
    have hpi : π (s * c * s⁻¹) = π (c ^ 2) := by
      rw [map_mul, map_mul, map_inv, map_pow, hs_pi, hc_pi]
      ext x
      · fin_cases x <;> decide
      · rfl
      · rfl
    rcases hker_of_eq _ _ hpi with h1 | hz'
    · calc s * c = (s * c * s⁻¹) * s := by group
        _ = c ^ 2 * s := by rw [h1]
    · exfalso
      have h3lhs : (s * c * s⁻¹) ^ 3 = 1 := by
        rw [conj_pow, hc3, mul_one, mul_inv_cancel]
      have h3rhs : (z * c ^ 2) ^ 3 = z := by
        have hcomm : Commute z (c ^ 2) := hz_cent (c ^ 2)
        have hc23 : (c ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hc3, one_pow]
        calc (z * c ^ 2) ^ 3 = z ^ 3 * (c ^ 2) ^ 3 := hcomm.mul_pow 3
          _ = z * z * z * 1 := by rw [hc23, pow_succ, pow_succ, pow_one]
          _ = z := by rw [hz2, one_mul, mul_one]
      rw [hz', h3rhs] at h3lhs
      exact hz_ne1 h3lhs
  -- Prove `U` is non-abelian using `exists_norm_hom_of_index_three`.
  have hU_not_comm : ¬ ∀ x y : U, x * y = y * x := by
    intro hUcomm
    letI : CommGroup U := mkCommGroup hUcomm
    let cB : B := ⟨c, hc_B⟩
    have hcB3 : cB ^ 3 = 1 := Subtype.ext hc3
    have hcBU : cB ∉ U := by
      intro hmem
      have h1 : (π c).1 ∈ V4Perm := hmem.1
      rw [hc_pi] at h1
      revert h1; decide
    let α : MulAut U :=
      { toFun := fun u => ⟨cB * u.1 * cB⁻¹, hU_norm.conj_mem _ u.2 cB⟩
        invFun := fun u => ⟨cB⁻¹ * u.1 * cB, by have := hU_norm.conj_mem _ u.2 cB⁻¹; simpa using this⟩
        left_inv := fun u => Subtype.ext (by group)
        right_inv := fun u => Subtype.ext (by group)
        map_mul' := fun u v => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
    have hα3 : α ^ 3 = 1 := by
      apply MulEquiv.ext; intro u; apply Subtype.ext
      simp only [pow_succ, pow_zero, one_mul, MulAut.mul_apply, MulAut.one_apply, α,
        MulEquiv.coe_mk, Equiv.coe_fn_mk]
      calc cB * (cB * (cB * u.1 * cB⁻¹) * cB⁻¹) * cB⁻¹ = (cB * cB * cB) * u.1 * (cB * cB * cB)⁻¹ := by group
        _ = cB ^ 3 * u.1 * (cB ^ 3)⁻¹ := by rw [pow_succ, pow_succ, pow_one]
        _ = u.1 := by rw [hcB3]; group
    obtain ⟨Ψ, hΨ⟩ := exists_norm_hom_of_index_three U hU_idx cB hcB3 hcBU (MonoidHom.id U) α hα3
      (fun _ => rfl)
    have hz_UG : z ∈ UG := by
      change π z ∈ HV4; rw [show π z = 1 from hz_mem]; exact one_mem HV4
    let zU : U := ⟨⟨z, hUG_le_B hz_UG⟩, hz_UG⟩
    have hαz : α zU = zU := by
      apply Subtype.ext; apply Subtype.ext
      change c * z * c⁻¹ = z
      rw [← hz_cent c]; group
    have hΨz : Ψ zU.1 = zU := by
      rw [hΨ zU, MonoidHom.id_apply, hαz, hαz]
      apply Subtype.ext; apply Subtype.ext
      change z * z * z = z
      rw [hz2, one_mul]
    have hΨz_ne1 : Ψ zU.1 ≠ 1 := by
      intro h1; exact hz_ne1 (congrArg (fun x : U => x.1.1) (hΨz.symm.trans h1))
    have hran_gt1 : 1 < Nat.card Ψ.range := by
      haveI : Nontrivial Ψ.range := ⟨⟨⟨Ψ zU.1, ⟨zU.1, rfl⟩⟩, 1, fun h => hΨz_ne1 (congrArg Subtype.val h)⟩⟩
      exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    have hran_dvd8 : Nat.card Ψ.range ∣ 8 := by
      rw [← hU_card]; exact Subgroup.card_subgroup_dvd_card Ψ.range
    have h2_dvd_ran : 2 ∣ Nat.card Ψ.range := by
      have hpos := Nat.card_pos (α := Ψ.range)
      have hle : Nat.card Ψ.range ≤ 8 := Nat.le_of_dvd (by decide) hran_dvd8
      have : Nat.card Ψ.range = 2 ∨ Nat.card Ψ.range = 4 ∨ Nat.card Ψ.range = 8 := by
        rcases hran_dvd8 with ⟨k, hk⟩
        have hk_le : k ≤ 8 := by nlinarith
        interval_cases k <;> omega
      rcases this with h | h | h <;> rw [h] <;> decide
    have h2_dvd_B : 2 ∣ Nat.card (Abelianization B) :=
      dvd_trans h2_dvd_ran (card_range_dvd_card_abelianization Ψ)
    rcases hB_odd with ⟨k, hk⟩
    rw [hk] at h2_dvd_B; omega
  -- Step 4: Every element of `UG \ π.ker` has square `z`, and elements in distinct cosets anti-commute.
  have hUG_sq : ∀ x ∈ UG, x ∉ π.ker → x * x = z := by
    -- Pick a lift `x0` of `(tau2, 1, 1)`. All three non-trivial cosets of `π.ker` in `UG` are conjugate by `c`.
    obtain ⟨x0, hx0_pi⟩ := hπ_surj (tau2, 1, 1)
    have hx0_UG : x0 ∈ UG := by change π x0 ∈ HV4; rw [hx0_pi]; exact ⟨Or.inr (Or.inl rfl), rfl, rfl⟩
    have hx0_sq_ker : x0 * x0 ∈ π.ker := by
      change π (x0 * x0) = 1; rw [map_mul, hx0_pi]
      ext x
      · fin_cases x <;> decide
      · rfl
      · rfl
    have hx0_sq : x0 * x0 = z := by
      rcases hker_eq _ hx0_sq_ker with h1 | hz'
      · exfalso
        -- If `x0 * x0 = 1`, then every element of `UG` has square `1`, so `UG` is abelian!
        have hall_sq1 : ∀ y ∈ UG, y * y = 1 := by
          intro y hy
          have hy2 : (π y).2.1 = 1 := hy.2.1
          have hy3 : (π y).2.2 = 1 := hy.2.2
          have hy1 : (π y).1 ∈ V4Perm := hy.1
          rcases hy1 with h | h | h | h
          · have hker : y ∈ π.ker := by change π y = 1; ext <;> simp [h, hy2, hy3]
            rcases hker_eq _ hker with rfl | rfl
            · simp
            · exact hz2
          · have hpi : π y = π x0 := by rw [hx0_pi]; ext <;> simp [h, hy2, hy3, tau2]
            rcases hker_of_eq _ _ hpi with rfl | rfl
            · exact h1
            · calc (z * x0) * (z * x0) = (z * z) * (x0 * x0) := by
                    rw [mul_assoc z x0 (z * x0), ← mul_assoc x0 z x0, ← hz_cent x0]; simp [mul_assoc]
                _ = 1 := by rw [hz2, h1, one_mul]
          · have hpi : π y = π (c * x0 * c⁻¹) := by
              rw [map_mul, map_mul, map_inv, hc_pi, hx0_pi]
              ext x
              · rw [h]; fin_cases x <;> decide
              · simp [hy2]
              · simp [hy3]
            rcases hker_of_eq _ _ hpi with rfl | rfl
            · calc (c * x0 * c⁻¹) * (c * x0 * c⁻¹) = c * (x0 * x0) * c⁻¹ := by group
                _ = 1 := by rw [h1]; group
            · calc (z * (c * x0 * c⁻¹)) * (z * (c * x0 * c⁻¹))
                  = (z * z) * (c * (x0 * x0) * c⁻¹) := by
                    rw [mul_assoc z _ (z * _), ← mul_assoc (c * x0 * c⁻¹) z _, ← hz_cent (c * x0 * c⁻¹)]
                    group
                _ = 1 := by rw [hz2, h1]; group
          · have hpi : π y = π (c ^ 2 * x0 * (c ^ 2)⁻¹) := by
              rw [map_mul, map_mul, map_inv, map_pow, hc_pi, hx0_pi]
              ext x
              · rw [h]; fin_cases x <;> decide
              · simp [hy2]
              · simp [hy3]
            rcases hker_of_eq _ _ hpi with rfl | rfl
            · calc (c ^ 2 * x0 * (c ^ 2)⁻¹) * (c ^ 2 * x0 * (c ^ 2)⁻¹) = c ^ 2 * (x0 * x0) * (c ^ 2)⁻¹ := by group
                _ = 1 := by rw [h1]; group
            · calc (z * (c ^ 2 * x0 * (c ^ 2)⁻¹)) * (z * (c ^ 2 * x0 * (c ^ 2)⁻¹))
                  = (z * z) * (c ^ 2 * (x0 * x0) * (c ^ 2)⁻¹) := by
                    rw [mul_assoc z _ (z * _), ← mul_assoc (c ^ 2 * x0 * (c ^ 2)⁻¹) z _,
                      ← hz_cent (c ^ 2 * x0 * (c ^ 2)⁻¹)]
                    group
                _ = 1 := by rw [hz2, h1]; group
        apply hU_not_comm
        intro a b
        apply Subtype.ext; apply Subtype.ext
        have ha : a.1.1 * a.1.1 = 1 := hall_sq1 a.1.1 a.2
        have hb : b.1.1 * b.1.1 = 1 := hall_sq1 b.1.1 b.2
        have hab : (a.1.1 * b.1.1) * (a.1.1 * b.1.1) = 1 := hall_sq1 _ (mul_mem a.2 b.2)
        calc a.1.1 * b.1.1 = a.1.1 * b.1.1 * ((a.1.1 * b.1.1) * (a.1.1 * b.1.1))⁻¹ *
              (b.1.1 * b.1.1) * (a.1.1 * a.1.1) := by rw [hab, hb, ha]; simp
          _ = b.1.1 * a.1.1 := by
              simp only [mul_inv_rev, mul_assoc]
              have h1 : b.1.1⁻¹ * (a.1.1⁻¹ * (b.1.1 * (b.1.1 * (a.1.1 * a.1.1)))) =
                  b.1.1⁻¹ * a.1.1⁻¹ * (b.1.1 * b.1.1) * (a.1.1 * a.1.1) := by simp [mul_assoc]
              have h2' : a.1.1 * b.1.1 * (b.1.1⁻¹ * a.1.1⁻¹ * (b.1.1⁻¹ * a.1.1⁻¹)) =
                  b.1.1⁻¹ * a.1.1⁻¹ := by group
              have ha_inv : a.1.1⁻¹ = a.1.1 := inv_eq_of_mul_eq_one_right ha
              have hb_inv : b.1.1⁻¹ = b.1.1 := inv_eq_of_mul_eq_one_right hb
              calc a.1.1 * (b.1.1 * (b.1.1⁻¹ * (a.1.1⁻¹ * (b.1.1⁻¹ * (a.1.1⁻¹ * (b.1.1 * (b.1.1 * (a.1.1 * a.1.1))))))))
                  = b.1.1⁻¹ * a.1.1⁻¹ * (b.1.1 * b.1.1) * (a.1.1 * a.1.1) := by group
                _ = b.1.1 * a.1.1 := by rw [hb, ha, hb_inv, ha_inv, mul_one, mul_one]
      · exact hz'
    intro x hx hxker
    have hx2 : (π x).2.1 = 1 := hx.2.1
    have hx3 : (π x).2.2 = 1 := hx.2.2
    rcases hx.1 with h | h | h | h
    · exfalso; apply hxker; change π x = 1; ext <;> simp [h, hx2, hx3]
    · have hpi : π x = π x0 := by rw [hx0_pi]; ext <;> simp [h, hx2, hx3, tau2]
      rcases hker_of_eq _ _ hpi with rfl | rfl
      · exact hx0_sq
      · calc (z * x0) * (z * x0) = (z * z) * (x0 * x0) := by
              rw [mul_assoc z x0 (z * x0), ← mul_assoc x0 z x0, ← hz_cent x0]; simp [mul_assoc]
          _ = z := by rw [hz2, hx0_sq, one_mul]
    · have hpi : π x = π (c * x0 * c⁻¹) := by
        rw [map_mul, map_mul, map_inv, hc_pi, hx0_pi]
        ext y
        · rw [h]; fin_cases y <;> decide
        · simp [hx2]
        · simp [hx3]
      rcases hker_of_eq _ _ hpi with rfl | rfl
      · calc (c * x0 * c⁻¹) * (c * x0 * c⁻¹) = c * (x0 * x0) * c⁻¹ := by group
          _ = c * z * c⁻¹ := by rw [hx0_sq]
          _ = z := by rw [← hz_cent c]; group
      · calc (z * (c * x0 * c⁻¹)) * (z * (c * x0 * c⁻¹))
            = (z * z) * (c * (x0 * x0) * c⁻¹) := by
              rw [mul_assoc z _ (z * _), ← mul_assoc (c * x0 * c⁻¹) z _, ← hz_cent (c * x0 * c⁻¹)]
              group
          _ = c * z * c⁻¹ := by rw [hz2, one_mul, hx0_sq]
          _ = z := by rw [← hz_cent c]; group
    · have hpi : π x = π (c ^ 2 * x0 * (c ^ 2)⁻¹) := by
        rw [map_mul, map_mul, map_inv, map_pow, hc_pi, hx0_pi]
        ext y
        · rw [h]; fin_cases y <;> decide
        · simp [hx2]
        · simp [hx3]
      rcases hker_of_eq _ _ hpi with rfl | rfl
      · calc (c ^ 2 * x0 * (c ^ 2)⁻¹) * (c ^ 2 * x0 * (c ^ 2)⁻¹) = c ^ 2 * (x0 * x0) * (c ^ 2)⁻¹ := by group
          _ = c ^ 2 * z * (c ^ 2)⁻¹ := by rw [hx0_sq]
          _ = z := by rw [← hz_cent (c ^ 2)]; group
      · calc (z * (c ^ 2 * x0 * (c ^ 2)⁻¹)) * (z * (c ^ 2 * x0 * (c ^ 2)⁻¹))
            = (z * z) * (c ^ 2 * (x0 * x0) * (c ^ 2)⁻¹) := by
              rw [mul_assoc z _ (z * _), ← mul_assoc (c ^ 2 * x0 * (c ^ 2)⁻¹) z _,
                ← hz_cent (c ^ 2 * x0 * (c ^ 2)⁻¹)]
              group
          _ = c ^ 2 * z * (c ^ 2)⁻¹ := by rw [hz2, one_mul, hx0_sq]
          _ = z := by rw [← hz_cent (c ^ 2)]; group
  -- Step 5: Construct `i, j ∈ UG` satisfying all `GL2Relations` with `z, c, s`.
  obtain ⟨i0, hi0_pi⟩ := hπ_surj (tau2, 1, 1)
  have hi0_UG : i0 ∈ UG := by change π i0 ∈ HV4; rw [hi0_pi]; exact ⟨Or.inr (Or.inl rfl), rfl, rfl⟩
  let j0 : J := c * i0 * c⁻¹
  have hj0_pi : π j0 = (Equiv.swap 0 2 * Equiv.swap 1 3, 1, 1) := by
    simp only [j0, map_mul, map_inv, hc_pi, hi0_pi]
    ext x
    · fin_cases x <;> decide
    · rfl
    · rfl
  have hj0_UG : j0 ∈ UG := by change π j0 ∈ HV4; rw [hj0_pi]; exact ⟨Or.inr (Or.inr (Or.inl rfl)), rfl, rfl⟩
  have hcj0_pi : π (c * j0 * c⁻¹) = π (i0 * j0) := by
    simp only [map_mul, map_inv, hc_pi, hi0_pi, hj0_pi]
    ext x
    · fin_cases x <;> decide
    · rfl
    · rfl
  let i : J := if c * j0 * c⁻¹ = i0 * j0 then i0 else z * i0
  let j : J := c * i * c⁻¹
  have hi_pi : π i = (tau2, 1, 1) := by
    dsimp only [i]; split_ifs
    · exact hi0_pi
    · rw [map_mul, show π z = 1 from hz_mem, one_mul, hi0_pi]
  have hj_pi : π j = (Equiv.swap 0 2 * Equiv.swap 1 3, 1, 1) := by
    simp only [j, map_mul, map_inv, hc_pi, hi_pi]
    ext x
    · fin_cases x <;> decide
    · rfl
    · rfl
  have hi_UG : i ∈ UG := by change π i ∈ HV4; rw [hi_pi]; exact ⟨Or.inr (Or.inl rfl), rfl, rfl⟩
  have hj_UG : j ∈ UG := by change π j ∈ HV4; rw [hj_pi]; exact ⟨Or.inr (Or.inr (Or.inl rfl)), rfl, rfl⟩
  have hi_notker : i ∉ π.ker := by
    intro h; have := congrArg Prod.fst (h.symm.trans hi_pi); revert this; decide
  have hj_notker : j ∉ π.ker := by
    intro h; have := congrArg Prod.fst (h.symm.trans hj_pi); revert this; decide
  have hij_notker : i * j ∉ π.ker := by
    intro h
    have h1 : π (i * j) = 1 := h
    rw [map_mul, hi_pi, hj_pi] at h1
    have := congrArg Prod.fst h1; revert this; decide
  have hi2 : i * i = z := hUG_sq i hi_UG hi_notker
  have hj2 : j * j = z := hUG_sq j hj_UG hj_notker
  have hij2 : (i * j) * (i * j) = z := hUG_sq (i * j) (mul_mem hi_UG hj_UG) hij_notker
  have hij : i * j = z * j * i := by
    have h1 : i * j * (i * j) * (j * i) = z * (j * i) := by rw [hij2]
    have h2' : i * j * (i * j) * (j * i) = i * j * i * (j * j) * i := by simp [mul_assoc]
    rw [h2', hj2] at h1
    have h3' : i * j * i * z * i = i * j * (i * i) * z := by
      rw [mul_assoc (i * j * i) z i, hz_cent i, ← mul_assoc (i * j * i) i z, mul_assoc (i * j) i i]
    rw [h3', hi2] at h1
    have h4 : i * j * z * z = i * j := by rw [mul_assoc, hz2, mul_one]
    rw [h4] at h1
    simpa [mul_assoc] using h1
  have hci : c * i = j * c := by
    calc c * i = (c * i * c⁻¹) * c := by group
      _ = j * c := rfl
  have hcj : c * j = i * j * c := by
    have hconj : c * j * c⁻¹ = i * j := by
      dsimp only [i, j]
      split_ifs with h
      · exact h
      · rcases hker_of_eq _ _ hcj0_pi with h1 | hz'
        · exact (h h1).elim
        · have hj' : c * (z * i0) * c⁻¹ = z * j0 := by
            calc c * (z * i0) * c⁻¹ = c * z * i0 * c⁻¹ := by simp [mul_assoc]
              _ = z * c * i0 * c⁻¹ := by rw [← hz_cent c]
              _ = z * j0 := by simp [j0, mul_assoc]
          rw [hj']
          calc c * (z * j0) * c⁻¹ = z * (c * j0 * c⁻¹) := by
                rw [← mul_assoc c z j0, ← hz_cent c]; simp [mul_assoc]
            _ = z * (z * (i0 * j0)) := by rw [hz']
            _ = i0 * j0 := by rw [← mul_assoc, hz2, one_mul]
            _ = (z * z) * (i0 * j0) := by rw [hz2, one_mul]
            _ = (z * i0) * (z * j0) := by
                rw [mul_assoc z i0 (z * j0), ← mul_assoc i0 z j0, ← hz_cent i0]; simp [mul_assoc]
    calc c * j = (c * j * c⁻¹) * c := by group
      _ = i * j * c := by rw [hconj]
  have hs_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs2
  have hc_inv : c⁻¹ = c ^ 2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', hc3]
  have hsi_conj : s * i * s⁻¹ = z * i := by
    have hpi : π (s * i * s⁻¹) = π i := by
      rw [map_mul, map_mul, map_inv, hs_pi, hi_pi]
      ext x
      · fin_cases x <;> decide
      · rfl
      · rfl
    rcases hker_of_eq _ _ hpi with h1 | hz'
    · exfalso
      have hsj_bad : s * j * s⁻¹ = i * j := by
        have hsc' : s * c * s⁻¹ = c ^ 2 := by rw [hsc]; group
        have hsc_inv : s * c⁻¹ * s⁻¹ = c := by
          rw [hc_inv, show s * c ^ 2 * s⁻¹ = (s * c * s⁻¹) ^ 2 by rw [conj_pow], hsc',
            ← pow_mul, show (2 * 2 : ℕ) = 3 + 1 by rfl, pow_add, hc3, one_mul, pow_one]
        calc s * j * s⁻¹ = (s * c * s⁻¹) * (s * i * s⁻¹) * (s * c⁻¹ * s⁻¹) := by
              simp only [j]; group
          _ = c ^ 2 * i * c := by rw [hsc', h1, hsc_inv]
          _ = c * (c * i * c⁻¹) * c⁻¹ := by
              rw [hc_inv, sq]
              have hc3' : c * c * c = 1 := by simpa [pow_succ, pow_zero, one_mul, mul_assoc] using hc3
              calc c * c * i * c = c * (c * i) * (1 * c) := by simp [mul_assoc]
                _ = c * (c * i) * ((c * c * c) * c) := by rw [hc3']
                _ = c * (c * i * (c * c)) * (c * c) := by simp [mul_assoc]
          _ = c * j * c⁻¹ := rfl
          _ = i * j := by rw [hcj]; group
      have hj_eq : j = z * j := by
        calc j = (s * s) * j * (s * s) := by rw [hs2, one_mul, mul_one]
          _ = s * (s * j * s⁻¹) * s⁻¹ := by rw [hs_inv]; group
          _ = s * (i * j) * s⁻¹ := by rw [hsj_bad]
          _ = (s * i * s⁻¹) * (s * j * s⁻¹) := by group
          _ = i * (i * j) := by rw [h1, hsj_bad]
          _ = z * j := by rw [← mul_assoc, hi2]
      have : z = 1 := by
        calc z = (z * j) * j⁻¹ := by group
          _ = j * j⁻¹ := by rw [← hj_eq]
          _ = 1 := mul_inv_cancel j
      exact hz_ne1 this
    · exact hz'
  have hsi : s * i = z * i * s := by
    calc s * i = (s * i * s⁻¹) * s := by group
      _ = z * i * s := by rw [hsi_conj]
  have hsj : s * j = z * i * j * s := by
    have hsc' : s * c * s⁻¹ = c ^ 2 := by rw [hsc]; group
    have hsc_inv : s * c⁻¹ * s⁻¹ = c := by
      rw [hc_inv, show s * c ^ 2 * s⁻¹ = (s * c * s⁻¹) ^ 2 by rw [conj_pow], hsc',
        ← pow_mul, show (2 * 2 : ℕ) = 3 + 1 by rfl, pow_add, hc3, one_mul, pow_one]
    have hsj_conj : s * j * s⁻¹ = z * i * j := by
      calc s * j * s⁻¹ = (s * c * s⁻¹) * (s * i * s⁻¹) * (s * c⁻¹ * s⁻¹) := by
            simp only [j]; group
        _ = c ^ 2 * (z * i) * c := by rw [hsc', hsi_conj, hsc_inv]
        _ = z * (c ^ 2 * i * c) := by
            rw [← mul_assoc (c ^ 2) z i, ← hz_cent (c ^ 2)]; simp [mul_assoc]
        _ = z * (c * (c * i * c⁻¹) * c⁻¹) := by
            congr 1
            rw [hc_inv, sq]
            have hc3' : c * c * c = 1 := by simpa [pow_succ, pow_zero, one_mul, mul_assoc] using hc3
            calc c * c * i * c = c * (c * i) * (1 * c) := by simp [mul_assoc]
              _ = c * (c * i) * ((c * c * c) * c) := by rw [hc3']
              _ = c * (c * i * (c * c)) * (c * c) := by simp [mul_assoc]
        _ = z * (c * j * c⁻¹) := rfl
        _ = z * (i * j) := by rw [hcj]; group
        _ = z * i * j := by simp [mul_assoc]
    calc s * j = (s * j * s⁻¹) * s := by group
      _ = z * i * j * s := by rw [hsj_conj]
  -- Build `φGL : GL2F3 →* J`
  let R : GL2Relations z i j c s :=
    { hz2 := hz2, hzi := hz_cent i, hzj := hz_cent j, hzc := hz_cent c, hzs := hz_cent s,
      hi2 := hi2, hj2 := hj2, hij := hij, hc3 := hc3, hci := hci, hcj := hcj,
      hs2 := hs2, hsc := hsc, hsi := hsi, hsj := hsj }
  let φGL : GL2F3 →* J := gl2HomOfRelations R
  have hφGL_pi : ∀ g : GL2F3, π (φGL g) = (gl2ToS4 g, 1, 1) := by
    intro g
    set t := gl2NFEquiv.symm g
    have hg : g = evalGL2 t := (gl2NFEquiv.apply_symm_apply g).symm
    have h1 : φGL g = evalNF z i j c s t := rfl
    have h2' : gl2ToS4 g = evalNF (1 : Equiv.Perm (Fin 4))
        (Equiv.swap 0 1 * Equiv.swap 2 3)
        (Equiv.swap 0 2 * Equiv.swap 1 3)
        cycle3
        (Equiv.swap 0 1) t := rfl
    rw [h1, h2']
    rcases t with ⟨a, b, d, e, f⟩
    simp only [evalNF, map_mul, map_pow, show π z = 1 from hz_mem, hi_pi, hj_pi, hc_pi, hs_pi]
    ext
    · simp [tau2, cycle3, swap01]
    · simp
    · simp
  -- Step 6: Extract `v` and `u` from `h3`, `h2`, `hInf` and prove all cross-relations.
  obtain ⟨v, f3, hv_pi, hv2_pow, hf3_A4, hf3_u, hf3v⟩ := h3
  have hv2 : v * v = 1 := by simpa [sq] using hv2_pow
  have hv_cent_B : ∀ b ∈ B, v * b = b * v := hcent_B v (by rw [hv_pi])
  obtain ⟨b3, hb3_pi⟩ := hπ_surj ((π f3).1, 1, 1)
  have hb3_B : b3 ∈ B := by change π b3 ∈ HB; rw [hb3_pi]; exact ⟨hf3_A4, rfl, rfl⟩
  have hc2_cases : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = c2Gen := by
    intro x
    have h01 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    rcases h01 (Multiplicative.toAdd x) with h0 | h1
    · left; exact Multiplicative.toAdd.injective h0
    · right; exact Multiplicative.toAdd.injective h1
  let u : J := if (π f3).2.2 = 1 then b3⁻¹ * f3 else b3⁻¹ * f3 * v
  have hu_pi : π u = (1, c2Gen, 1) := by
    dsimp only [u]; split_ifs with hv3
    · rw [map_mul, map_inv, hb3_pi]
      ext <;> simp [hf3_u, hv3]
    · rcases hc2_cases (π f3).2.2 with h1 | h2'
      · exact (hv3 h1).elim
      · rw [map_mul, map_mul, map_inv, hb3_pi, hv_pi]
        ext
        · simp
        · simp [hf3_u]
        · simp only [Prod.snd_mul, Prod.snd_inv, h2', inv_one, one_mul]; decide
  have hu_cent_B : ∀ b ∈ B, u * b = b * u := hcent_B u (by rw [hu_pi])
  have huv : u * v = v * u := by
    have hb3v : b3⁻¹ * v = v * b3⁻¹ := by
      have h := hv_cent_B b3 hb3_B
      calc b3⁻¹ * v = b3⁻¹ * (v * b3) * b3⁻¹ := by group
        _ = b3⁻¹ * (b3 * v) * b3⁻¹ := by rw [h]
        _ = v * b3⁻¹ := by group
    dsimp only [u]; split_ifs
    · calc b3⁻¹ * f3 * v = b3⁻¹ * (v * f3) := by rw [mul_assoc, hf3v]
        _ = (b3⁻¹ * v) * f3 := by rw [← mul_assoc]
        _ = (v * b3⁻¹) * f3 := by rw [hb3v]
        _ = v * (b3⁻¹ * f3) := by rw [mul_assoc]
    · calc b3⁻¹ * f3 * v * v = b3⁻¹ * (f3 * v) * v := by simp [mul_assoc]
        _ = b3⁻¹ * (v * f3) * v := by rw [hf3v]
        _ = (b3⁻¹ * v) * f3 * v := by simp [mul_assoc]
        _ = (v * b3⁻¹) * f3 * v := by rw [hb3v]
        _ = v * (b3⁻¹ * f3 * v) := by simp [mul_assoc]
  -- Prime 2: `u * u = z` and `s * u = u * s`.
  obtain ⟨i2, f2, hi2_pi, hi2_sq_pow, hf2_sq, hf2_sign, hf2i2⟩ := h2
  have hi2_sq : i2 * i2 = 1 := by simpa [sq] using hi2_sq_pow
  have hui : u * i = i * u := hu_cent_B i (hUG_le_B hi_UG)
  have hi2_eq : i2 = i * u ∨ i2 = z * (i * u) :=
    hker_of_eq i2 (i * u) (by rw [hi2_pi, map_mul, hi_pi, hu_pi]; ext <;> simp)
  have hu2 : u * u = z := by
    have hsq_iu : (i * u) * (i * u) = z * (u * u) := by
      calc (i * u) * (i * u) = i * (u * i) * u := by simp [mul_assoc]
        _ = i * (i * u) * u := by rw [hui]
        _ = (i * i) * (u * u) := by simp [mul_assoc]
        _ = z * (u * u) := by rw [hi2]
    have hzu2 : z * (u * u) = 1 := by
      rcases hi2_eq with rfl | rfl
      · rw [← hsq_iu]; exact hi2_sq
      · have hsq_ziu : (z * (i * u)) * (z * (i * u)) = z * (u * u) := by
          calc (z * (i * u)) * (z * (i * u)) = (z * z) * ((i * u) * (i * u)) := by
                rw [mul_assoc z (i * u) (z * (i * u)), ← mul_assoc (i * u) z (i * u),
                  ← hz_cent (i * u)]; simp [mul_assoc]
            _ = z * (u * u) := by rw [hz2, one_mul, hsq_iu]
        rw [← hsq_ziu]; exact hi2_sq
    calc u * u = (z * z) * (u * u) := by rw [hz2, one_mul]
      _ = z * (z * (u * u)) := by rw [mul_assoc]
      _ = z := by rw [hzu2, mul_one]
  have hsu : s * u = u * s := by
    obtain ⟨gS, hgS_pi⟩ := hπ_surj ((π f2).1, 1, 1)
    -- `gS⁻¹ * f2` has trivial `S₄`-component, hence lies in `⟨z, u, v⟩` and commutes with `i` and `u`.
    have hrem_1 : (π (gS⁻¹ * f2)).1 = 1 := by
      rw [map_mul, map_inv, hgS_pi]; simp
    have hrem_i : (gS⁻¹ * f2) * i = i * (gS⁻¹ * f2) := hcent_B _ hrem_1 i (hUG_le_B hi_UG)
    have hrem_u : (gS⁻¹ * f2) * u = u * (gS⁻¹ * f2) := by
      let w : J := (if (π f2).2.1 = 1 then 1 else u) * (if (π f2).2.2 = 1 then 1 else v)
      have hw_pi : π (gS⁻¹ * f2) = π w := by
        have h21 := hc2_cases (π f2).2.1
        have h22 := hc2_cases (π f2).2.2
        rcases h21 with h1 | h1 <;> rcases h22 with h2' | h2'
        · simp [w, h1, h2', map_mul, map_inv, hgS_pi]; ext <;> simp [h1, h2']
        · simp [w, h1, h2', show c2Gen ≠ 1 by decide, map_mul, map_inv, hgS_pi, hv_pi]
          ext <;> simp [h1, h2']
        · simp [w, h1, h2', show c2Gen ≠ 1 by decide, map_mul, map_inv, hgS_pi, hu_pi]
          ext <;> simp [h1, h2']
        · simp [w, h1, h2', show c2Gen ≠ 1 by decide, map_mul, map_inv, hgS_pi, hu_pi, hv_pi]
          ext <;> simp [h1, h2']
      have hw_u : w * u = u * w := by
        dsimp only [w]
        split_ifs
        · simp
        · simp [huv.symm]
        · simp
        · calc (u * v) * u = u * (v * u) := mul_assoc _ _ _
            _ = u * (u * v) := by rw [huv]
      rcases hker_of_eq _ _ hw_pi with h | h
      · rw [h]; exact hw_u
      · rw [h]
        calc z * w * u = z * (u * w) := by rw [mul_assoc, hw_u]
          _ = (z * u) * w := by rw [← mul_assoc]
          _ = (u * z) * w := by rw [hz_cent u]
          _ = u * (z * w) := by rw [mul_assoc]
    have hrem_i2 : (gS⁻¹ * f2) * i2 = i2 * (gS⁻¹ * f2) := by
      have hcomm_iu : (gS⁻¹ * f2) * (i * u) = (i * u) * (gS⁻¹ * f2) := by
        calc (gS⁻¹ * f2) * (i * u) = ((gS⁻¹ * f2) * i) * u := (mul_assoc _ _ _).symm
          _ = (i * (gS⁻¹ * f2)) * u := by rw [hrem_i]
          _ = i * ((gS⁻¹ * f2) * u) := mul_assoc _ _ _
          _ = i * (u * (gS⁻¹ * f2)) := by rw [hrem_u]
          _ = (i * u) * (gS⁻¹ * f2) := (mul_assoc _ _ _).symm
      rcases hi2_eq with rfl | rfl
      · exact hcomm_iu
      · calc (gS⁻¹ * f2) * (z * (i * u)) = ((gS⁻¹ * f2) * z) * (i * u) := (mul_assoc _ _ _).symm
          _ = (z * (gS⁻¹ * f2)) * (i * u) := by rw [← hz_cent]
          _ = z * ((gS⁻¹ * f2) * (i * u)) := mul_assoc _ _ _
          _ = z * ((i * u) * (gS⁻¹ * f2)) := by rw [hcomm_iu]
          _ = z * (i * u) * (gS⁻¹ * f2) := (mul_assoc _ _ _).symm
    have hgS_i2 : gS * i2 = i2 * gS := by
      have h1 : gS = f2 * (gS⁻¹ * f2)⁻¹ := by group
      have hrem_inv_i2 : (gS⁻¹ * f2)⁻¹ * i2 = i2 * (gS⁻¹ * f2)⁻¹ := by
        calc (gS⁻¹ * f2)⁻¹ * i2 = (gS⁻¹ * f2)⁻¹ * (i2 * (gS⁻¹ * f2)) * (gS⁻¹ * f2)⁻¹ := by group
          _ = (gS⁻¹ * f2)⁻¹ * ((gS⁻¹ * f2) * i2) * (gS⁻¹ * f2)⁻¹ := by rw [hrem_i2]
          _ = i2 * (gS⁻¹ * f2)⁻¹ := by group
      rw [h1]
      calc f2 * (gS⁻¹ * f2)⁻¹ * i2 = f2 * (i2 * (gS⁻¹ * f2)⁻¹) := by rw [mul_assoc, hrem_inv_i2]
        _ = (f2 * i2) * (gS⁻¹ * f2)⁻¹ := by rw [← mul_assoc]
        _ = (i2 * f2) * (gS⁻¹ * f2)⁻¹ := by rw [hf2i2]
        _ = i2 * (f2 * (gS⁻¹ * f2)⁻¹) := by rw [mul_assoc]
    have hgS_i : gS * i = i * gS := by
      have hpi : π (gS * gS) = π i := by
        rw [map_mul, hgS_pi, hi_pi]
        apply Prod.ext
        · change (π f2).1 * (π f2).1 = tau2
          rw [← sq]; exact hf2_sq
        · rfl
      rcases hker_of_eq _ _ hpi with h | h
      · rw [← h]; group
      · have hi_eq : i = z * (gS * gS) := by
          calc i = (z * z) * i := by rw [hz2, one_mul]
            _ = z * (z * i) := by rw [mul_assoc]
            _ = z * (gS * gS) := by rw [← h]
        rw [hi_eq]
        calc gS * (z * (gS * gS)) = (gS * z) * (gS * gS) := by rw [mul_assoc]
          _ = (z * gS) * (gS * gS) := by rw [← hz_cent gS]
          _ = z * (gS * gS) * gS := by group
    have hgS_u : gS * u = u * gS := by
      have h1 : gS * (i * u) = (i * u) * gS := by
        rcases hi2_eq with rfl | rfl
        · exact hgS_i2
        · have h2' : z * (gS * (i * u)) = z * ((i * u) * gS) := by
            calc z * (gS * (i * u)) = (z * gS) * (i * u) := by rw [mul_assoc]
              _ = (gS * z) * (i * u) := by rw [hz_cent gS]
              _ = gS * (z * (i * u)) := by rw [mul_assoc]
              _ = (z * (i * u)) * gS := hgS_i2
              _ = z * ((i * u) * gS) := by rw [mul_assoc]
          exact mul_left_cancel h2'
      have h2' : i * (gS * u) = i * (u * gS) := by
        calc i * (gS * u) = (i * gS) * u := by rw [mul_assoc]
          _ = (gS * i) * u := by rw [hgS_i]
          _ = gS * (i * u) := by rw [mul_assoc]
          _ = (i * u) * gS := h1
          _ = i * (u * gS) := by rw [mul_assoc]
      exact mul_left_cancel h2'
    have hsg_B : s * gS⁻¹ ∈ B := by
      change π (s * gS⁻¹) ∈ HB
      rw [map_mul, map_inv, hs_pi, hgS_pi]
      refine ⟨?_, by simp, by simp⟩
      change Equiv.Perm.sign (swap01 * (π f2).1⁻¹) = 1
      rw [map_mul, map_inv, hf2_sign, show Equiv.Perm.sign swap01 = -1 by decide]
      decide
    have hsg_u : (s * gS⁻¹) * u = u * (s * gS⁻¹) := (hu_cent_B _ hsg_B).symm
    calc s * u = ((s * gS⁻¹) * gS) * u := by group
      _ = (s * gS⁻¹) * (gS * u) := by rw [mul_assoc]
      _ = (s * gS⁻¹) * (u * gS) := by rw [hgS_u]
      _ = ((s * gS⁻¹) * u) * gS := by rw [← mul_assoc]
      _ = (u * (s * gS⁻¹)) * gS := by rw [hsg_u]
      _ = u * s := by group
  -- Place ∞: `s * v = z * v * s`.
  obtain ⟨cInf, hcInf_pi, hcInf2_pow⟩ := hInf
  have hcInf2 : cInf * cInf = 1 := by simpa [sq] using hcInf2_pow
  have hsv : s * v = z * v * s := by
    have hcomm_ker : s * v * s⁻¹ * v⁻¹ ∈ π.ker := by
      change π (s * v * s⁻¹ * v⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hs_pi, hv_pi]
      ext <;> simp
    rcases hker_eq _ hcomm_ker with h1 | hz'
    · exfalso
      have hsv_comm : s * v = v * s := by
        calc s * v = (s * v * s⁻¹ * v⁻¹) * (v * s) := by group
          _ = v * s := by rw [h1, one_mul]
      have hsuv_sq : (s * u * v) * (s * u * v) = z := by
        calc (s * u * v) * (s * u * v)
            = s * u * (v * s) * u * v := by simp [mul_assoc]
          _ = s * u * (s * v) * u * v := by rw [hsv_comm]
          _ = s * (u * s) * (v * u) * v := by simp [mul_assoc]
          _ = s * (s * u) * (u * v) * v := by rw [hsu, huv]
          _ = (s * s) * (u * u) * (v * v) := by simp [mul_assoc]
          _ = z := by rw [hs2, hu2, hv2, one_mul, mul_one]
      have hcInf_eq : cInf = s * u * v ∨ cInf = z * (s * u * v) :=
        hker_of_eq cInf (s * u * v) (by rw [hcInf_pi, map_mul, map_mul, hs_pi, hu_pi, hv_pi]; ext <;> simp)
      have hz_eq1 : z = 1 := by
        rcases hcInf_eq with rfl | rfl
        · rw [← hsuv_sq]; exact hcInf2
        · have : (z * (s * u * v)) * (z * (s * u * v)) = z := by
            calc (z * (s * u * v)) * (z * (s * u * v))
                = (z * z) * ((s * u * v) * (s * u * v)) := by
                  rw [mul_assoc z _ (z * _), ← mul_assoc (s * u * v) z _, ← hz_cent (s * u * v)]
                  simp [mul_assoc]
              _ = z := by rw [hz2, one_mul, hsuv_sq]
          rw [← this]; exact hcInf2
      exact hz_ne1 hz_eq1
    · calc s * v = (s * v * s⁻¹ * v⁻¹) * (v * s) := by group
        _ = z * v * s := by rw [hz', mul_assoc]
  -- Step 7: Build `φJ : TargetJ →* J`, show bijective, and restrict to `TargetJ_K`.
  have hu_comm_GL : ∀ g : GL2F3, u * φGL g = φGL g * u := by
    intro g
    set t := gl2NFEquiv.symm g
    change u * evalNF z i j c s t = evalNF z i j c s t * u
    have hpow : ∀ (x : J) (n : ℕ), u * x = x * u → u * x ^ n = x ^ n * u := by
      intro x n hux
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hux, ← mul_assoc]
    have huz : u * z = z * u := (hz_cent u).symm
    have huj : u * j = j * u := hu_cent_B j (hUG_le_B hj_UG)
    have huc : u * c = c * u := hu_cent_B c hc_B
    rcases t with ⟨a, b, d, e, f⟩
    simp only [evalNF]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      hpow z _ huz, mul_assoc (z ^ a.val) u _,
      hpow i _ hui, ← mul_assoc (z ^ a.val) (i ^ b.val) u, mul_assoc (z ^ a.val * i ^ b.val) u _,
      hpow j _ huj, ← mul_assoc (z ^ a.val * i ^ b.val) (j ^ d.val) u,
      mul_assoc (z ^ a.val * i ^ b.val * j ^ d.val) u _,
      hpow c _ huc, ← mul_assoc (z ^ a.val * i ^ b.val * j ^ d.val) (c ^ e.val) u,
      mul_assoc (z ^ a.val * i ^ b.val * j ^ d.val * c ^ e.val) u _,
      hpow s _ hsu.symm, ← mul_assoc]
  have hv_conj_GL : ∀ g : GL2F3, v * φGL g = φGL (alphaGL g) * v := by
    intro g
    set t := gl2NFEquiv.symm g
    have hg : g = evalGL2 t := (gl2NFEquiv.apply_symm_apply g).symm
    have hdet : (evalGL2 t).det = if t.2.2.2.2 = 0 then 1 else (-1 : (ZMod 3)ˣ) := by
      rcases t with ⟨a, b, d, e, f⟩
      fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
        (ext; decide)
    have hpow : ∀ (x : J) (n : ℕ), v * x = x * v → v * x ^ n = x ^ n * v := by
      intro x n hvx
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hvx, ← mul_assoc]
    have hvz : v * z = z * v := (hz_cent v).symm
    have hvi : v * i = i * v := hv_cent_B i (hUG_le_B hi_UG)
    have hvj : v * j = j * v := hv_cent_B j (hUG_le_B hj_UG)
    have hvc : v * c = c * v := hv_cent_B c hc_B
    have hvs : v * s = z * s * v := by
      calc v * s = (z * z) * (v * s) := by rw [hz2, one_mul]
        _ = z * (z * v * s) := by simp [mul_assoc]
        _ = z * (s * v) := by rw [hsv]
        _ = z * s * v := by simp [mul_assoc]
    have hB_part : ∀ (a b d : Fin 2) (e : Fin 3),
        v * (z ^ a.val * i ^ b.val * j ^ d.val * c ^ e.val) =
          (z ^ a.val * i ^ b.val * j ^ d.val * c ^ e.val) * v := by
      intro a b d e
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
        hpow z _ hvz, mul_assoc (z ^ a.val) v _,
        hpow i _ hvi, ← mul_assoc (z ^ a.val) (i ^ b.val) v, mul_assoc (z ^ a.val * i ^ b.val) v _,
        hpow j _ hvj, ← mul_assoc (z ^ a.val * i ^ b.val) (j ^ d.val) v,
        mul_assoc (z ^ a.val * i ^ b.val * j ^ d.val) v _,
        hpow c _ hvc, ← mul_assoc]
    have hφ_eval : φGL g = evalNF z i j c s t := rfl
    rcases t with ⟨a, b, d, e, f⟩
    fin_cases f
    · have halp : alphaGL g = g := by
        rw [hg]; simp only [alphaGL, hdet]; simp
      rw [halp, hφ_eval]
      simp only [evalNF, pow_zero, mul_one]
      exact hB_part a b d e
    · have halp : alphaGL g = negI_GL2 * g := by
        rw [hg]; simp only [alphaGL, hdet]
        have hf1 : ((1 : Fin 2) : Fin 2) ≠ 0 := by decide
        have hneg1 : (-1 : (ZMod 3)ˣ) ≠ 1 := by decide
        simp [hf1, hneg1]
      rw [halp, map_mul, show φGL negI_GL2 = z from gl2HomOfRelations_glZ R, hφ_eval]
      simp only [evalNF, pow_one]
      set X := z ^ a.val * i ^ b.val * j ^ d.val * c ^ e.val
      calc v * (X * s) = (v * X) * s := (mul_assoc _ _ _).symm
        _ = (X * v) * s := by rw [hB_part a b d e]
        _ = X * (v * s) := mul_assoc _ _ _
        _ = X * (z * s * v) := by rw [hvs]
        _ = (X * z) * s * v := by simp [mul_assoc]
        _ = (z * X) * s * v := by rw [← hz_cent X]
        _ = z * (X * s) * v := by simp [mul_assoc]
  let φJ : TargetJ →* J :=
    { toFun := fun x => φGL x.g * (if x.u then u else 1) * (if x.v then v else 1)
      map_one' := by change φGL 1 * 1 * 1 = 1; simp
      map_mul' := fun x y => by
        rcases x with ⟨g1, u1, v1⟩
        rcases y with ⟨g2, u2, v2⟩
        change φGL (g1 * (if v1 then alphaGL g2 else g2) * (if u1 && u2 then negI_GL2 else 1)) *
            (if xor u1 u2 then u else 1) * (if xor v1 v2 then v else 1) =
          (φGL g1 * (if u1 then u else 1) * (if v1 then v else 1)) *
            (φGL g2 * (if u2 then u else 1) * (if v2 then v else 1))
        set U1 : J := if u1 then u else 1
        set U2 : J := if u2 then u else 1
        set V1 : J := if v1 then v else 1
        set V2 : J := if v2 then v else 1
        set g2' : GL2F3 := if v1 then alphaGL g2 else g2
        have hV1g2 : V1 * φGL g2 = φGL g2' * V1 := by
          cases v1
          · simp [V1, g2']
          · simpa [V1, g2'] using hv_conj_GL g2
        have hV1U2 : V1 * U2 = U2 * V1 := by
          cases v1 <;> cases u2 <;> simp [V1, U2, huv]
        have hU1g2' : U1 * φGL g2' = φGL g2' * U1 := by
          cases u1
          · simp [U1]
          · exact hu_comm_GL g2'
        have hU12 : U1 * U2 = (if u1 && u2 then z else 1) * (if xor u1 u2 then u else 1) := by
          cases u1 <;> cases u2 <;> simp [U1, U2, hu2]
        have hV12 : V1 * V2 = if xor v1 v2 then v else 1 := by
          cases v1 <;> cases v2 <;> simp [V1, V2, hv2]
        have hzU : φGL (if u1 && u2 then negI_GL2 else 1) = if u1 && u2 then z else 1 := by
          have hneg : φGL negI_GL2 = z := gl2HomOfRelations_glZ R
          cases u1 <;> cases u2 <;> simp [hneg]
        rw [map_mul, map_mul, hzU]
        calc φGL g1 * φGL g2' * (if u1 && u2 then z else 1) * (if xor u1 u2 then u else 1) *
              (if xor v1 v2 then v else 1)
            = φGL g1 * φGL g2' * (U1 * U2) * (V1 * V2) := by rw [hU12, hV12]; simp [mul_assoc]
          _ = φGL g1 * (φGL g2' * U1) * U2 * V1 * V2 := by simp [mul_assoc]
          _ = φGL g1 * (U1 * φGL g2') * U2 * V1 * V2 := by rw [hU1g2']
          _ = φGL g1 * U1 * φGL g2' * (U2 * V1) * V2 := by simp [mul_assoc]
          _ = φGL g1 * U1 * φGL g2' * (V1 * U2) * V2 := by rw [hV1U2]
          _ = φGL g1 * U1 * (φGL g2' * V1) * U2 * V2 := by simp [mul_assoc]
          _ = φGL g1 * U1 * (V1 * φGL g2) * U2 * V2 := by rw [hV1g2]
          _ = φGL g1 * U1 * V1 * (φGL g2 * U2 * V2) := by simp [mul_assoc] }
  -- Show `φJ` is injective
  have hφJ_inj : Function.Injective φJ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨g, bu, bv⟩ h
    have hpi : π (φJ ⟨g, bu, bv⟩) = 1 := by rw [h, map_one]
    have hpi' : π (φJ ⟨g, bu, bv⟩) =
        (gl2ToS4 g, if bu then c2Gen else 1, if bv then c2Gen else 1) := by
      change π (φGL g * (if bu then u else 1) * (if bv then v else 1)) = _
      rw [map_mul, map_mul, hφGL_pi g]
      cases bu <;> cases bv <;> simp [hu_pi, hv_pi]
    rw [hpi'] at hpi
    have hbu : bu = false := by
      cases bu
      · rfl
      · exfalso
        have h' : c2Gen = 1 := congrArg (fun p => p.2.1) hpi
        revert h'; decide
    have hbv : bv = false := by
      cases bv
      · rfl
      · exfalso
        have h' : c2Gen = 1 := congrArg (fun p => p.2.2) hpi
        revert h'; decide
    subst hbu; subst hbv
    have h1 : gl2ToS4 g = 1 := congrArg Prod.fst hpi
    rcases gl2ToS4_eq_one_iff g h1 with rfl | rfl
    · rfl
    · exfalso
      have hneg : φGL negI_GL2 = z := gl2HomOfRelations_glZ R
      have hz1 : z = 1 := by
        simpa [φJ, hneg] using h
      exact hz_ne1 hz1
  have hφJ_bij : Function.Bijective φJ := by
    haveI : Fintype J := Fintype.ofFinite J
    refine (Fintype.bijective_iff_injective_and_card φJ).mpr ⟨hφJ_inj, ?_⟩
    rw [card_TargetJ, ← Nat.card_eq_fintype_card, hcard_J]
  let eJ : TargetJ ≃* J := MulEquiv.ofBijective φJ hφJ_bij
  -- Check parity compatibility to restrict `eJ` to `TargetJ_K ≃* comap π s4c2c2Parity.ker`.
  have hpar : ∀ x : TargetJ, s4c2c2Parity (π (eJ x)) = targetJParity x := by
    rintro ⟨g, bu, bv⟩
    change s4c2c2Parity (π (φGL g * (if bu then u else 1) * (if bv then v else 1))) = _
    rw [map_mul π, map_mul π, hφGL_pi g]
    have hdet := gl2ToS4_det_sign g
    cases bu <;> cases bv <;>
      simp [s4c2c2Parity, targetJParity, hu_pi, hv_pi, c2Gen, hdet]
  let eJK : TargetJ_K ≃* Subgroup.comap π s4c2c2Parity.ker :=
    { toFun := fun x => ⟨eJ x.1, by
        change s4c2c2Parity (π (eJ x.1)) = 1
        rw [hpar x.1]; exact x.2⟩
      invFun := fun y => ⟨eJ.symm y.1, by
        change targetJParity (eJ.symm y.1) = 1
        rw [← hpar (eJ.symm y.1), MulEquiv.apply_symm_apply]; exact y.2⟩
      left_inv := fun x => Subtype.ext (eJ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eJ.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul eJ x.1 y.1) }
  exact ⟨⟨eJ.symm⟩, ⟨eJK.symm.trans targetG96EquivTargetJK.symm⟩⟩

/-! ### Part 4: Final combined Galois group theorem for `Gal(K_ur/K)` -/

/-- **Combined conditional Galois group theorem for Yamamura's discriminant `-996` case.**

Combines:
- `yamamura996_degree` (`|G| = 288`),
- `yamamura996_group` (`Gal(E/K) ≃* TargetG96`),
- the coprime-degree direct product `Gal(K_ur/K) ≃* Gal(E/K) × C₃` (from `K_ur = E · H`, `E ∩ H = K`),
to conclude `Gal(K_ur/K) ≃* ((SL₂(𝔽₃) ⋊ Q₈) / ⟨(-I, -1)⟩) × C₃` of order 288. -/
theorem yamamura996_galois_group
    {G J : Type*} [Group G] [Finite G] [Group J] [Finite J]
    (N : Subgroup G) [N.Normal]
    (e : G ⧸ N ≃* Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 3))
    (hGRH : Nat.card N ≤ 8)
    (hClF : Nat.card (Abelianization
      (Subgroup.comap (e.toMonoidHom.comp (QuotientGroup.mk' N))
        ((⊥ : Subgroup (Equiv.Perm (Fin 4))).prod
          ((⊥ : Subgroup (Multiplicative (ZMod 2))).prod
            (⊤ : Subgroup (Multiplicative (ZMod 3))))))) = 6)
    (hClK1 : Nat.card (Abelianization
      (Subgroup.comap (e.toMonoidHom.comp (QuotientGroup.mk' N))
        ((alternatingGroup (Fin 4)).prod
          ((⊥ : Subgroup (Multiplicative (ZMod 2))).prod
            (⊥ : Subgroup (Multiplicative (ZMod 3))))))) ∣ 3)
    (π : J →* Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
    (hπ_surj : Function.Surjective π)
    (hker2 : Nat.card π.ker = 2)
    (hB_odd : Odd (Nat.card (Abelianization
      (Subgroup.comap π ((alternatingGroup (Fin 4)).prod
        ((⊥ : Subgroup (Multiplicative (ZMod 2))).prod
          (⊥ : Subgroup (Multiplicative (ZMod 2)))))))))
    (h83 : ∃ s : J, π s = (swap01, 1, 1) ∧ s ^ 2 = 1)
    (h3 : ∃ v f3 : J, π v = (1, 1, c2Gen) ∧ v ^ 2 = 1 ∧
      (π f3).1 ∈ alternatingGroup (Fin 4) ∧ (π f3).2.1 = c2Gen ∧ f3 * v = v * f3)
    (h2 : ∃ i2 f2 : J, π i2 = (tau2, c2Gen, 1) ∧ i2 ^ 2 = 1 ∧
      (π f2).1 ^ 2 = tau2 ∧ Equiv.Perm.sign (π f2).1 = -1 ∧ f2 * i2 = i2 * f2)
    (hInf : ∃ cInf : J, π cInf = (swap01, c2Gen, c2Gen) ∧ cInf ^ 2 = 1)
    (hSplit : Nonempty (G ≃* (Subgroup.comap π s4c2c2Parity.ker) × Multiplicative (ZMod 3))) :
    Nat.card N = 2 ∧ Nat.card G = 288 ∧ Nonempty (G ≃* TargetG288) := by
  have ⟨hN2, hG288⟩ := yamamura996_degree N e hGRH hClF hClK1
  have ⟨_, ⟨eG96⟩⟩ := yamamura996_group π hπ_surj hker2 hB_odd h83 h3 h2 hInf
  rcases hSplit with ⟨eSplit⟩
  refine ⟨hN2, hG288, ⟨eSplit.trans (MulEquiv.prodCongr eG96 (MulEquiv.refl _))⟩⟩

/-! ### Part 5: Derived series of `TargetJ_K`, `TargetG96`, and `TargetG288` (exact length 4) -/

section DerivedSeries

private lemma derivedSeries_map_equiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (n : ℕ) :
    (derivedSeries G₁ n).map e.toMonoidHom = derivedSeries G₂ n := by
  induction n with
  | zero =>
    simp only [derivedSeries_zero]
    ext y; simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
    exact ⟨e.symm y, e.apply_symm_apply y⟩
  | succ n ih =>
    rw [derivedSeries_succ, derivedSeries_succ, ← ih]
    exact Subgroup.map_commutator (derivedSeries G₁ n) (derivedSeries G₁ n) e.toMonoidHom

private lemma card_derivedSeries_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (n : ℕ) :
    Nat.card (derivedSeries G₁ n) = Nat.card (derivedSeries G₂ n) := by
  rw [← derivedSeries_map_equiv e n]
  exact Nat.card_congr ((derivedSeries G₁ n).equivMapOfInjective e.toMonoidHom e.injective).toEquiv

private lemma commutator_prod_bot {G₁ G₂ : Type*} [Group G₁] [CommGroup G₂]
    (H : Subgroup G₁) :
    ⁅H.prod (⊥ : Subgroup G₂), H.prod (⊥ : Subgroup G₂)⁆ = ⁅H, H⁆.prod (⊥ : Subgroup G₂) := by
  apply le_antisymm
  · rw [Subgroup.commutator_le]
    rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
    have hx2 : x₂ = 1 := hx₂
    have hy2 : y₂ = 1 := hy₂
    subst hx2; subst hy2
    exact ⟨Subgroup.commutator_mem_commutator hx₁ hy₁, by change (1 : G₂) * 1 * 1⁻¹ * 1⁻¹ = 1; simp⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hy1 : y = 1 := hy
    subst hy1
    let C : Subgroup G₁ := ⁅H, H⁆
    have hmem : (x, (1 : G₂)) ∈ C.map (MonoidHom.inl G₁ G₂) := ⟨x, hx, rfl⟩
    have hle : C.map (MonoidHom.inl G₁ G₂) ≤ ⁅H.prod (⊥ : Subgroup G₂), H.prod ⊥⁆ := by
      dsimp only [C]
      rw [Subgroup.map_commutator]
      refine Subgroup.commutator_mono ?_ ?_
      · rintro _ ⟨a, ha, rfl⟩; exact ⟨ha, rfl⟩
      · rintro _ ⟨a, ha, rfl⟩; exact ⟨ha, rfl⟩
    exact hle hmem

private lemma derivedSeries_prod_comm {G₁ G₂ : Type*} [Group G₁] [CommGroup G₂] (n : ℕ) :
    derivedSeries (G₁ × G₂) (n + 1) = (derivedSeries G₁ (n + 1)).prod (⊥ : Subgroup G₂) := by
  induction n with
  | zero =>
    rw [derivedSeries_succ, derivedSeries_zero, derivedSeries_succ, derivedSeries_zero]
    apply le_antisymm
    · rw [Subgroup.commutator_le]
      rintro ⟨x₁, x₂⟩ _ ⟨y₁, y₂⟩ _
      refine ⟨Subgroup.commutator_mem_commutator (mem_top x₁) (mem_top y₁), ?_⟩
      change x₂ * y₂ * x₂⁻¹ * y₂⁻¹ = 1
      rw [mul_comm x₂ y₂]; group
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hy1 : y = 1 := hy
      subst hy1
      let C : Subgroup G₁ := ⁅(⊤ : Subgroup G₁), ⊤⁆
      have hle : C.map (MonoidHom.inl G₁ G₂) ≤ ⁅(⊤ : Subgroup (G₁ × G₂)), ⊤⁆ := by
        dsimp only [C]
        rw [Subgroup.map_commutator]
        exact Subgroup.commutator_mono le_top le_top
      exact hle ⟨x, hx, rfl⟩
  | succ n ih =>
    rw [derivedSeries_succ, ih, commutator_prod_bot, ← derivedSeries_succ]

private lemma card_derivedSeries_prod_comm {G₁ G₂ : Type*} [Group G₁] [CommGroup G₂] (n : ℕ) :
    Nat.card (derivedSeries (G₁ × G₂) (n + 1)) = Nat.card (derivedSeries G₁ (n + 1)) := by
  rw [derivedSeries_prod_comm, card_subgroup_prod, Subgroup.card_bot, mul_one]

/-- The subgroup `D1 ≅ SL₂(𝔽₃)` of `TargetJ_K` (order 24). -/
private def jkD1 : Subgroup TargetJ_K where
  carrier := { x | x.1.u = false ∧ x.1.v = false }
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by
    rintro ⟨⟨g1, u1, v1⟩, h1⟩ ⟨⟨g2, u2, v2⟩, h2⟩ ⟨hu1, hv1⟩ ⟨hu2, hv2⟩
    subst hu1; subst hv1; subst hu2; subst hv2; exact ⟨rfl, rfl⟩
  inv_mem' := by
    rintro ⟨⟨g, u, v⟩, h⟩ ⟨hu, hv⟩
    subst hu; subst hv; exact ⟨rfl, rfl⟩

private lemma jkD1_det {x : TargetJ_K} (hx : x ∈ jkD1) : x.1.g.det = 1 := by
  have hp : targetJParity x.1 = 1 := x.2
  have hu : x.1.u = false := hx.1
  have hv : x.1.v = false := hx.2
  rcases det_eq_one_or_neg_one x.1.g with h1 | h1
  · exact h1
  · exfalso
    have h0 : Multiplicative.toAdd (targetJParity x.1) = 0 := by rw [hp]; rfl
    simp only [targetJParity, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, h1, hu, hv,
      show (-1 : (ZMod 3)ˣ) ≠ 1 by decide, ↓reduceIte, Bool.false_eq_true, add_zero] at h0
    revert h0; decide

/-- The subgroup `D2 ≅ Q₈` of `TargetJ_K` (order 8), consisting of elements in `SL₂(𝔽₃)` with `g^4 = 1`. -/
private lemma sl2_pow4_mul (A B : SL2F3) (hA : A ^ 4 = 1) (hB : B ^ 4 = 1) : (A * B) ^ 4 = 1 := by
  revert A B hA hB
  have : ∀ (a b c d a' b' c' d' : ZMod 3),
      a * d - b * c = 1 → a' * d' - b' * c' = 1 →
      (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ^ 4 = 1 →
      (!![a', b'; c', d'] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ^ 4 = 1 →
      ((!![a, b; c, d] : Matrix (Fin 2) (Fin 2) (ZMod 3)) * !![a', b'; c', d']) ^ 4 = 1 := by
    decide
  intro A B hA hB
  have hA' : A.1 ^ 4 = 1 := by simpa using congrArg Subtype.val hA
  have hB' : B.1 ^ 4 = 1 := by simpa using congrArg Subtype.val hB
  have hAB : (A.1 * B.1) ^ 4 = 1 := by
    have hA_eq : A.1 = !![A.1 0 0, A.1 0 1; A.1 1 0, A.1 1 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hB_eq : B.1 = !![B.1 0 0, B.1 0 1; B.1 1 0, B.1 1 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hdA : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 :=
      (Matrix.det_fin_two A.1).symm.trans A.2
    have hdB : B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0 = 1 :=
      (Matrix.det_fin_two B.1).symm.trans B.2
    rw [hA_eq] at hA'
    rw [hB_eq] at hB'
    rw [hA_eq, hB_eq]
    exact this _ _ _ _ _ _ _ _ hdA hdB hA' hB'
  exact Subtype.ext (by simpa using hAB)

private def jkD2 : Subgroup TargetJ_K where
  carrier := { x | x.1.u = false ∧ x.1.v = false ∧ x.1.g ^ 4 = 1 }
  one_mem' := ⟨rfl, rfl, one_pow 4⟩
  mul_mem' := by
    rintro ⟨⟨g1, u1, v1⟩, h1⟩ ⟨⟨g2, u2, v2⟩, h2⟩ ⟨hu1, hv1, hg1⟩ ⟨hu2, hv2, hg2⟩
    subst hu1; subst hv1; subst hu2; subst hv2
    refine ⟨rfl, rfl, ?_⟩
    have hd1 : g1.det = 1 := jkD1_det (x := ⟨⟨g1, false, false⟩, h1⟩) ⟨rfl, rfl⟩
    have hd2 : g2.det = 1 := jkD1_det (x := ⟨⟨g2, false, false⟩, h2⟩) ⟨rfl, rfl⟩
    let A : SL2F3 := ⟨g1.1, by simpa using congrArg Units.val hd1⟩
    let B : SL2F3 := ⟨g2.1, by simpa using congrArg Units.val hd2⟩
    have hA : A ^ 4 = 1 := Subtype.ext (congrArg Units.val hg1)
    have hB : B ^ 4 = 1 := Subtype.ext (congrArg Units.val hg2)
    have hAB := sl2_pow4_mul A B hA hB
    change (g1 * g2 * 1) ^ 4 = 1
    rw [mul_one]
    exact Units.ext (congrArg Subtype.val hAB)
  inv_mem' := by
    rintro ⟨⟨g, u, v⟩, h⟩ ⟨hu, hv, hg⟩
    subst hu; subst hv
    refine ⟨rfl, rfl, ?_⟩
    change (g⁻¹ * 1) ^ 4 = 1
    rw [mul_one, inv_pow, hg, inv_one]

/-- The central subgroup `D3 ≅ C₂` of `TargetJ_K` (order 2). -/
private def jkD3 : Subgroup TargetJ_K where
  carrier := { x | x.1.u = false ∧ x.1.v = false ∧ (x.1.g = 1 ∨ x.1.g = negI_GL2) }
  one_mem' := ⟨rfl, rfl, Or.inl rfl⟩
  mul_mem' := by
    rintro ⟨⟨g1, u1, v1⟩, h1⟩ ⟨⟨g2, u2, v2⟩, h2⟩ ⟨hu1, hv1, hg1⟩ ⟨hu2, hv2, hg2⟩
    subst hu1; subst hv1; subst hu2; subst hv2
    refine ⟨rfl, rfl, ?_⟩
    change g1 * g2 * 1 = 1 ∨ g1 * g2 * 1 = negI_GL2
    rw [mul_one]
    rcases hg1 with rfl | rfl <;> rcases hg2 with rfl | rfl
    · left; exact mul_one 1
    · right; exact one_mul negI_GL2
    · right; exact mul_one negI_GL2
    · left; exact negI_GL2_sq
  inv_mem' := by
    rintro ⟨⟨g, u, v⟩, h⟩ ⟨hu, hv, hg⟩
    subst hu; subst hv
    refine ⟨rfl, rfl, ?_⟩
    change g⁻¹ * 1 = 1 ∨ g⁻¹ * 1 = negI_GL2
    rw [mul_one]
    rcases hg with rfl | rfl
    · left; exact inv_one
    · right; exact inv_eq_of_mul_eq_one_right negI_GL2_sq

private lemma card_jkD1 : Nat.card jkD1 = 24 := by
  let e : jkD1 ≃ SL2F3 :=
    { toFun := fun x => ⟨x.1.1.g.1, by
        have hd := jkD1_det x.2; simpa using congrArg Units.val hd⟩
      invFun := fun A => ⟨⟨⟨slToGL A, false, false⟩, by
        have hdet : (slToGL A).det = 1 := by ext; exact A.2
        change targetJParity ⟨slToGL A, false, false⟩ = 1
        change Multiplicative.ofAdd _ = Multiplicative.ofAdd (0 : ZMod 2)
        congr 1; simp [hdet]⟩, ⟨rfl, rfl⟩⟩
      left_inv := fun ⟨⟨⟨g, u, v⟩, hp⟩, ⟨hu, hv⟩⟩ => by
        apply Subtype.ext; apply Subtype.ext; apply TargetJ.ext
        · ext i j; rfl
        · exact hu.symm
        · exact hv.symm
      right_inv := fun A => by ext i j; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, card_SL2F3]

private lemma card_jkD2 : Nat.card jkD2 = 8 := by
  let e : jkD2 ≃ { p : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 //
      p.1 * p.2.2.2 - p.2.1 * p.2.2.1 = 1 ∧
      (!![p.1, p.2.1; p.2.2.1, p.2.2.2] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ^ 4 = 1 } :=
    { toFun := fun x =>
        ⟨(x.1.1.g.1 0 0, x.1.1.g.1 0 1, x.1.1.g.1 1 0, x.1.1.g.1 1 1), by
          have hd := jkD1_det (x := x.1) ⟨x.2.1, x.2.2.1⟩
          have hdet : x.1.1.g.1.det = 1 := by simpa using congrArg Units.val hd
          have hmat : (!![x.1.1.g.1 0 0, x.1.1.g.1 0 1; x.1.1.g.1 1 0, x.1.1.g.1 1 1] :
              Matrix (Fin 2) (Fin 2) (ZMod 3)) = x.1.1.g.1 := by
            ext i j; fin_cases i <;> fin_cases j <;> rfl
          refine ⟨by rw [← Matrix.det_fin_two]; exact hdet,
            by rw [hmat]; simpa using congrArg Units.val x.2.2.2⟩⟩
      invFun := fun p =>
        let g : GL2F3 := Matrix.GeneralLinearGroup.mkOfDetNeZero
          !![p.1.1, p.1.2.1; p.1.2.2.1, p.1.2.2.2] (by rw [Matrix.det_fin_two]; simp [p.2.1])
        ⟨⟨⟨g, false, false⟩, by
          have hdet : g.det = 1 := by ext; simp [g, Matrix.det_fin_two, p.2.1]
          change Multiplicative.ofAdd _ = Multiplicative.ofAdd (0 : ZMod 2)
          congr 1; simp [hdet]⟩,
          ⟨rfl, rfl, Units.ext (by simpa [g] using p.2.2)⟩⟩
      left_inv := fun ⟨⟨⟨g, u, v⟩, hp⟩, ⟨hu, hv, hg⟩⟩ => by
        apply Subtype.ext; apply Subtype.ext; apply TargetJ.ext
        · ext i j; fin_cases i <;> fin_cases j <;> rfl
        · exact hu.symm
        · exact hv.symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

private lemma card_jkD3 : Nat.card jkD3 = 2 := by
  let zJK : TargetJ_K := ⟨⟨negI_GL2, false, false⟩, by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd (0 : ZMod 2); decide⟩
  let e : jkD3 ≃ Bool :=
    { toFun := fun x => x.1.1.g != 1
      invFun := fun b => if b then ⟨zJK, ⟨rfl, rfl, Or.inr rfl⟩⟩ else ⟨1, one_mem jkD3⟩
      left_inv := fun ⟨⟨⟨g, u, v⟩, hp⟩, ⟨hu, hv, hg⟩⟩ => by
        have hg' : g = 1 ∨ g = negI_GL2 := hg
        rcases hg' with hg' | hg'
        · have hc : (g != 1) = false := by rw [hg']; rfl
          change (if (g != 1) then _ else _) = _
          rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]
          apply Subtype.ext; apply Subtype.ext; apply TargetJ.ext
          · exact hg'.symm
          · exact hu.symm
          · exact hv.symm
        · have hc : (g != 1) = true := by rw [hg']; exact bne_iff_ne.mpr negI_GL2_ne_one
          change (if (g != 1) then _ else _) = _
          rw [hc]; simp only [↓reduceIte]
          apply Subtype.ext; apply Subtype.ext; apply TargetJ.ext
          · exact hg'.symm
          · exact hu.symm
          · exact hv.symm
      right_inv := fun b => by
        cases b
        · rfl
        · simp [zJK, negI_GL2_ne_one] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; rfl

private lemma derivedSeries_TargetJ_K :
    derivedSeries TargetJ_K 1 = jkD1 ∧
    derivedSeries TargetJ_K 2 = jkD2 ∧
    derivedSeries TargetJ_K 3 = jkD3 ∧
    derivedSeries TargetJ_K 4 = ⊥ := by
  -- Concrete elements in `TargetJ_K`: `z, i, j, c ∈ jkD1` and `t = (diagNegOne, false, true) ∈ TargetJ_K`.
  let zJK : TargetJ_K := ⟨⟨negI_GL2, false, false⟩, by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd (0 : ZMod 2); decide⟩
  let iJK : TargetJ_K := ⟨⟨glI, false, false⟩, by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd (0 : ZMod 2); decide⟩
  let jJK : TargetJ_K := ⟨⟨glJ, false, false⟩, by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd (0 : ZMod 2); decide⟩
  let cJK : TargetJ_K := ⟨⟨glC, false, false⟩, by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd (0 : ZMod 2); decide⟩
  let tJK : TargetJ_K := ⟨⟨diagNegOne, false, true⟩, by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd (0 : ZMod 2); decide⟩
  have hzD3 : zJK ∈ jkD3 := ⟨rfl, rfl, Or.inr rfl⟩
  have hiD2 : iJK ∈ jkD2 := ⟨rfl, rfl, by ext r c; fin_cases r <;> fin_cases c <;> decide⟩
  have hjD2 : jJK ∈ jkD2 := ⟨rfl, rfl, by ext r c; fin_cases r <;> fin_cases c <;> decide⟩
  have hcD1 : cJK ∈ jkD1 := ⟨rfl, rfl⟩
  have hD3_le_D2 : jkD3 ≤ jkD2 := by
    rintro x ⟨hu, hv, h1 | h2⟩
    · exact ⟨hu, hv, by rw [h1, one_pow]⟩
    · exact ⟨hu, hv, by rw [h2]; ext r c; fin_cases r <;> fin_cases c <;> decide⟩
  have hD2_le_D1 : jkD2 ≤ jkD1 := fun x hx => ⟨hx.1, hx.2.1⟩
  -- Step 1: `⁅jkD3, jkD3⁆ = ⊥` (since `|jkD3| = 2`, abelian)
  have hcomm3 : ⁅jkD3, jkD3⁆ = ⊥ := by
    rw [eq_bot_iff, Subgroup.commutator_le]
    rintro x hx y hy
    change x * y * x⁻¹ * y⁻¹ = 1
    have hxy : x * y = y * x := by
      haveI : IsCyclic jkD3 := isCyclic_of_prime_card card_jkD3
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := jkD3)
      obtain ⟨m, hm⟩ := hg ⟨x, hx⟩
      obtain ⟨n, hn⟩ := hg ⟨y, hy⟩
      have hsub : (⟨x, hx⟩ : jkD3) * ⟨y, hy⟩ = ⟨y, hy⟩ * ⟨x, hx⟩ := by
        rw [← hm, ← hn, ← zpow_add, add_comm, zpow_add]
      exact congrArg Subtype.val hsub
    rw [hxy]; group
  have hconj_jk : ∀ (g n : TargetJ_K), g ∈ jkD1 → n ∈ jkD1 →
      (g * n * g⁻¹).1.u = false ∧ (g * n * g⁻¹).1.v = false ∧
      (g * n * g⁻¹).1.g = g.1.g * n.1.g * g.1.g⁻¹ := by
    intro g n ⟨hgu, hgv⟩ ⟨hnu, hnv⟩
    refine ⟨?_, ?_, ?_⟩
    · change xor (xor g.1.u n.1.u) g.1.u = false; simp [hgu, hnu]
    · change xor (xor g.1.v n.1.v) g.1.v = false; simp [hgv, hnv]
    · change (TargetJ.mul (TargetJ.mul g.1 n.1) (TargetJ.inv g.1)).g = g.1.g * n.1.g * g.1.g⁻¹
      simp only [TargetJ.mul, TargetJ.inv, hgu, hgv, hnu, hnv, Bool.false_eq_true, ↓reduceIte,
        Bool.and_self, mul_one, Bool.xor_false]
  -- Step 2: `⁅jkD2, jkD2⁆ = jkD3`
  have hcomm2 : ⁅jkD2, jkD2⁆ = jkD3 := by
    let C2 : Subgroup TargetJ_K := ⁅jkD2, jkD2⁆
    have hle : C2 ≤ jkD3 := by
      haveI hnorm : (jkD3.subgroupOf jkD2).Normal := by
        refine ⟨fun n hn g => ?_⟩
        have ⟨hu, hv, hg⟩ := hconj_jk g.1 n.1 (hD2_le_D1 g.2) (hD2_le_D1 n.2)
        refine ⟨hu, hv, ?_⟩
        change (g.1 * n.1 * g.1⁻¹).1.g = 1 ∨ (g.1 * n.1 * g.1⁻¹).1.g = negI_GL2
        rw [hg]
        have hng : n.1.1.g = 1 ∨ n.1.1.g = negI_GL2 := hn.2.2
        rcases hng with h1 | h2
        · left; rw [h1, mul_one, mul_inv_cancel]
        · right; rw [h2, ← negI_GL2_comm, mul_assoc, mul_inv_cancel, mul_one]
      have hq4 : Nat.card (jkD2 ⧸ jkD3.subgroupOf jkD2) = 4 := by
        have hm := Subgroup.card_mul_index (jkD3.subgroupOf jkD2)
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hD3_le_D2).toEquiv,
          card_jkD3, card_jkD2, ← card_quotient_eq_index] at hm
        omega
      have hqcomm := mul_comm_of_card_eq_prime_sq (p := 2) (by decide) hq4
      rw [Subgroup.commutator_le]
      intro x hx y hy
      have hmk : (QuotientGroup.mk (⟨x, hx⟩ * ⟨y, hy⟩ * ⟨x, hx⟩⁻¹ * ⟨y, hy⟩⁻¹) :
          jkD2 ⧸ jkD3.subgroupOf jkD2) = 1 := by
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        rw [hqcomm (QuotientGroup.mk ⟨x, hx⟩) (QuotientGroup.mk ⟨y, hy⟩)]; group
      exact (QuotientGroup.eq_one_iff (N := jkD3.subgroupOf jkD2) _).mp hmk
    have hz_mem : zJK ∈ C2 := by
      have hmul : iJK * jJK = zJK * jJK * iJK := by
        apply Subtype.ext; apply TargetJ.ext
        · ext r c; fin_cases r <;> fin_cases c <;> decide
        · rfl
        · rfl
      have heq : iJK * jJK * iJK⁻¹ * jJK⁻¹ = zJK := by
        rw [hmul]; group
      rw [← heq]
      exact Subgroup.commutator_mem_commutator hiD2 hjD2
    have hgt1 : 1 < Nat.card C2 := by
      have hz1 : zJK ≠ 1 := fun h => negI_GL2_ne_one (congrArg (fun x : TargetJ_K => x.1.g) h)
      haveI : Nontrivial C2 := ⟨⟨⟨zJK, hz_mem⟩, 1, fun h => hz1 (congrArg Subtype.val h)⟩⟩
      exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    have hcard_eq : Nat.card C2 = Nat.card jkD3 := by
      have hle_c := Subgroup.card_le_of_le hle
      rw [card_jkD3] at hle_c ⊢; omega
    exact Subgroup.eq_of_le_of_card_ge hle hcard_eq.ge
  -- Step 3: `⁅jkD1, jkD1⁆ = jkD2`
  have hcomm1 : ⁅jkD1, jkD1⁆ = jkD2 := by
    let C1 : Subgroup TargetJ_K := ⁅jkD1, jkD1⁆
    have hle : C1 ≤ jkD2 := by
      haveI hnorm : (jkD2.subgroupOf jkD1).Normal := by
        refine ⟨fun n hn g => ?_⟩
        have ⟨hu, hv, hg⟩ := hconj_jk g.1 n.1 g.2 n.2
        refine ⟨hu, hv, ?_⟩
        change (g.1 * n.1 * g.1⁻¹).1.g ^ 4 = 1
        have hng : n.1.1.g ^ 4 = 1 := hn.2.2
        rw [hg, conj_pow, hng, mul_one, mul_inv_cancel]
      have hq3 : Nat.card (jkD1 ⧸ jkD2.subgroupOf jkD1) = 3 := by
        have hm := Subgroup.card_mul_index (jkD2.subgroupOf jkD1)
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hD2_le_D1).toEquiv,
          card_jkD2, card_jkD1, ← card_quotient_eq_index] at hm
        omega
      haveI : IsCyclic (jkD1 ⧸ jkD2.subgroupOf jkD1) := isCyclic_of_prime_card hq3
      have hqcomm : ∀ a b : jkD1 ⧸ jkD2.subgroupOf jkD1, a * b = b * a := by
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := jkD1 ⧸ jkD2.subgroupOf jkD1)
        intro a b; obtain ⟨m, rfl⟩ := hg a; obtain ⟨n, rfl⟩ := hg b
        rw [← zpow_add, add_comm, zpow_add]
      rw [Subgroup.commutator_le]
      intro x hx y hy
      have hmk : (QuotientGroup.mk (⟨x, hx⟩ * ⟨y, hy⟩ * ⟨x, hx⟩⁻¹ * ⟨y, hy⟩⁻¹) :
          jkD1 ⧸ jkD2.subgroupOf jkD1) = 1 := by
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        rw [hqcomm (QuotientGroup.mk ⟨x, hx⟩) (QuotientGroup.mk ⟨y, hy⟩)]; group
      exact (QuotientGroup.eq_one_iff (N := jkD2.subgroupOf jkD1) _).mp hmk
    -- Exhibit `iJK ∈ C1` and `iJK * jJK ∈ C1` (generating all 8 elements of `jkD2`).
    have hi_mem : iJK ∈ C1 := by
      have hmul : cJK * jJK = iJK * jJK * cJK := by
        apply Subtype.ext; apply TargetJ.ext
        · ext r c; fin_cases r <;> fin_cases c <;> decide
        · rfl
        · rfl
      have heq : cJK * jJK * cJK⁻¹ * jJK⁻¹ = iJK := by
        rw [hmul]; group
      rw [← heq]
      exact Subgroup.commutator_mem_commutator hcD1 (hD2_le_D1 hjD2)
    have hij_mem : iJK * jJK ∈ C1 := by
      have hmul : cJK * iJK = (iJK * jJK) * iJK * cJK := by
        apply Subtype.ext; apply TargetJ.ext
        · ext r c; fin_cases r <;> fin_cases c <;> decide
        · rfl
        · rfl
      have heq : cJK * iJK * cJK⁻¹ * iJK⁻¹ = iJK * jJK := by
        rw [hmul]; group
      rw [← heq]
      exact Subgroup.commutator_mem_commutator hcD1 (hD2_le_D1 hiD2)
    have hj_mem : jJK ∈ C1 := by
      have : jJK = iJK⁻¹ * (iJK * jJK) := by group
      rw [this]; exact mul_mem (inv_mem hi_mem) hij_mem
    have hz_mem : zJK ∈ C1 := by
      have heq : iJK * iJK = zJK := by
        apply Subtype.ext; apply TargetJ.ext
        · ext r c; fin_cases r <;> fin_cases c <;> decide
        · rfl
        · rfl
      rw [← heq]; exact mul_mem hi_mem hi_mem
    -- Show `|C1| = 8` by listing 5 distinct elements (since it divides 8!).
    have hgt4 : 4 < Nat.card C1 := by
      haveI : Fintype C1 := Fintype.ofFinite _
      let e1 : C1 := 1
      let e2 : C1 := ⟨zJK, hz_mem⟩
      let e3 : C1 := ⟨iJK, hi_mem⟩
      let e4 : C1 := ⟨jJK, hj_mem⟩
      let e5 : C1 := ⟨iJK * jJK, hij_mem⟩
      let S : Finset C1 := {e1, e2, e3, e4, e5}
      have hne : ∀ a b : C1, a.1.1.g ≠ b.1.1.g → a ≠ b :=
        fun a b hab h => hab (congrArg (fun x : C1 => x.1.1.g) h)
      have hS5 : S.card = 5 := by
        simp only [S]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton]
          exact hne _ _ (by intro h; have := congrArg (fun M : GL2F3 => M.1 0 0) h; dsimp only [e4, e5, iJK, jJK] at this; revert this; decide)
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne _ _ (by intro h; have := congrArg (fun M : GL2F3 => M.1 0 0) h; dsimp only [e3, e4, iJK, jJK] at this; revert this; decide),
            hne _ _ (by intro h; have := congrArg (fun M : GL2F3 => M.1 0 0) h; dsimp only [e3, e5, iJK, jJK] at this; revert this; decide)⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne _ _ (by intro h; have := congrArg (fun M : GL2F3 => M.1 0 0) h; dsimp only [e2, e3, zJK, iJK] at this; revert this; decide),
            hne _ _ (by intro h; have := congrArg (fun M : GL2F3 => M.1 0 1) h; dsimp only [e2, e4, zJK, jJK] at this; revert this; decide),
            hne _ _ (by intro h; have := congrArg (fun M : GL2F3 => M.1 0 0) h; dsimp only [e2, e5, zJK, iJK, jJK] at this; revert this; decide)⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne _ _ (by intro h; have := congrArg (fun M : GL2F3 => M.1 0 0) h; dsimp only [e1, e2, zJK] at this; revert this; decide),
            hne _ _ (by intro h; have := congrArg (fun M : GL2F3 => M.1 0 0) h; dsimp only [e1, e3, iJK] at this; revert this; decide),
            hne _ _ (by intro h; have := congrArg (fun M : GL2F3 => M.1 0 0) h; dsimp only [e1, e4, jJK] at this; revert this; decide),
            hne _ _ (by intro h; have := congrArg (fun M : GL2F3 => M.1 0 1) h; dsimp only [e1, e5, iJK, jJK] at this; revert this; decide)⟩
      have hle_univ := Finset.card_le_univ S
      rw [hS5, ← Nat.card_eq_fintype_card] at hle_univ; omega
    have hdvd8 : Nat.card C1 ∣ 8 := by
      have h := Subgroup.card_subgroup_dvd_card (C1.subgroupOf jkD2)
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, card_jkD2] at h
      exact h
    have hcard8 : Nat.card C1 = 8 := by
      rcases hdvd8 with ⟨k, hk⟩
      have hk_le : k ≤ 8 := by nlinarith
      interval_cases k <;> omega
    exact Subgroup.eq_of_le_of_card_ge hle (by rw [card_jkD2, hcard8])
  -- Step 4: `⁅⊤, ⊤⁆ = jkD1`
  have hcomm0 : ⁅(⊤ : Subgroup TargetJ_K), ⊤⁆ = jkD1 := by
    let C0 : Subgroup TargetJ_K := ⁅(⊤ : Subgroup TargetJ_K), ⊤⁆
    have hle : C0 ≤ jkD1 := by
      rw [Subgroup.commutator_le]
      rintro ⟨⟨g1, u1, v1⟩, h1⟩ _ ⟨⟨g2, u2, v2⟩, h2⟩ _
      change (TargetJ.mul (TargetJ.mul (TargetJ.mul ⟨g1, u1, v1⟩ ⟨g2, u2, v2⟩)
        (TargetJ.inv ⟨g1, u1, v1⟩)) (TargetJ.inv ⟨g2, u2, v2⟩)).u = false ∧
        (TargetJ.mul (TargetJ.mul (TargetJ.mul ⟨g1, u1, v1⟩ ⟨g2, u2, v2⟩)
          (TargetJ.inv ⟨g1, u1, v1⟩)) (TargetJ.inv ⟨g2, u2, v2⟩)).v = false
      constructor <;> (cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> rfl)
    have hD2_le : jkD2 ≤ C0 := by
      rw [← hcomm1]; exact Subgroup.commutator_mono le_top le_top
    have hc_mem : cJK ∈ C0 := by
      have hmul : tJK * cJK = cJK * cJK * tJK := by
        apply Subtype.ext; apply TargetJ.ext
        · ext r c; fin_cases r <;> fin_cases c <;> decide
        · rfl
        · rfl
      have heq : tJK * cJK * tJK⁻¹ * cJK⁻¹ = cJK := by
        rw [hmul]; group
      rw [← heq]
      exact Subgroup.commutator_mem_commutator (mem_top tJK) (mem_top cJK)
    have h8_dvd : 8 ∣ Nat.card C0 := by
      have h := Subgroup.card_subgroup_dvd_card (jkD2.subgroupOf C0)
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hD2_le).toEquiv, card_jkD2] at h
      exact h
    have h3_dvd : 3 ∣ Nat.card C0 := by
      have hord : orderOf (⟨cJK, hc_mem⟩ : C0) = 3 := by
        have h3 : (⟨cJK, hc_mem⟩ : C0) ^ 3 = 1 := by
          rw [pow_succ, pow_succ, pow_one]
          apply Subtype.ext; apply Subtype.ext; apply TargetJ.ext
          · change (TargetJ.mul (TargetJ.mul ⟨glC, false, false⟩ ⟨glC, false, false⟩)
              ⟨glC, false, false⟩).g = 1
            ext r c; fin_cases r <;> fin_cases c <;> decide
          · rfl
          · rfl
        have hne : (⟨cJK, hc_mem⟩ : C0) ≠ 1 := by
          intro h
          have h1 := congrArg (fun x : C0 => x.1.1.g.1 1 0) h
          dsimp only [cJK] at h1
          revert h1; decide
        exact orderOf_eq_prime h3 hne
      rw [← hord]; exact orderOf_dvd_natCard _
    have h24_dvd : 24 ∣ Nat.card C0 :=
      (by decide : Nat.Coprime 8 3).mul_dvd_of_dvd_of_dvd h8_dvd h3_dvd
    have hle24 : Nat.card C0 ≤ 24 := by
      rw [← card_jkD1]; exact Subgroup.card_le_of_le hle
    have hpos := Nat.card_pos (α := C0)
    have hcard24 : Nat.card C0 = 24 := by
      have := Nat.le_of_dvd hpos h24_dvd; omega
    exact Subgroup.eq_of_le_of_card_ge hle (by rw [card_jkD1, hcard24])
  -- Assemble `derivedSeries TargetJ_K 1..4`
  have h1 : derivedSeries TargetJ_K 1 = jkD1 := by
    rw [derivedSeries_succ, derivedSeries_zero]; exact hcomm0
  have h2 : derivedSeries TargetJ_K 2 = jkD2 := by
    rw [derivedSeries_succ, h1]; exact hcomm1
  have h3 : derivedSeries TargetJ_K 3 = jkD3 := by
    rw [derivedSeries_succ, h2]; exact hcomm2
  have h4 : derivedSeries TargetJ_K 4 = ⊥ := by
    rw [derivedSeries_succ, h3]; exact hcomm3
  exact ⟨h1, h2, h3, h4⟩

/-- The derived series of `TargetG288` has exact orders `288, 24, 8, 2, 1`,
showing that `Gal(K_ur/K)` has exact derived length `4` (Hilbert class field tower of length `4`). -/
theorem derivedSeries_card_TargetG288 :
    Nat.card (derivedSeries TargetG288 0) = 288 ∧
    Nat.card (derivedSeries TargetG288 1) = 24 ∧
    Nat.card (derivedSeries TargetG288 2) = 8 ∧
    Nat.card (derivedSeries TargetG288 3) = 2 ∧
    Nat.card (derivedSeries TargetG288 4) = 1 := by
  have ⟨h1, h2, h3, h4⟩ := derivedSeries_TargetJ_K
  have h0 : Nat.card (derivedSeries TargetG288 0) = 288 := by
    rw [derivedSeries_zero, Nat.card_congr (Subgroup.topEquiv (G := TargetG288)).toEquiv,
      card_TargetG288]
  have heq : ∀ n : ℕ, Nat.card (derivedSeries TargetG288 (n + 1)) =
      Nat.card (derivedSeries TargetJ_K (n + 1)) := fun n => by
    rw [card_derivedSeries_prod_comm (G₁ := TargetG96) (G₂ := Multiplicative (ZMod 3)) n,
      card_derivedSeries_of_mulEquiv targetG96EquivTargetJK (n + 1)]
  refine ⟨h0, ?_, ?_, ?_, ?_⟩
  · rw [heq 0, h1, card_jkD1]
  · rw [heq 1, h2, card_jkD2]
  · rw [heq 2, h3, card_jkD3]
  · rw [heq 3, h4, Subgroup.card_bot]

/-- Corollary: any group isomorphic to `TargetG288` has exact derived length `4`
(`G^(3) ≠ ⊥`, `G^(4) = ⊥`) and derived series orders `288, 24, 8, 2, 1`. -/
theorem yamamura996_derived_length_four {G : Type*} [Group G]
    (e : G ≃* TargetG288) :
    derivedSeries G 3 ≠ ⊥ ∧ derivedSeries G 4 = ⊥ ∧
    Nat.card (derivedSeries G 0) = 288 ∧
    Nat.card (derivedSeries G 1) = 24 ∧
    Nat.card (derivedSeries G 2) = 8 ∧
    Nat.card (derivedSeries G 3) = 2 ∧
    Nat.card (derivedSeries G 4) = 1 := by
  have ⟨h0, h1, h2, h3, h4⟩ := derivedSeries_card_TargetG288
  have hc0 : Nat.card (derivedSeries G 0) = 288 :=
    (card_derivedSeries_of_mulEquiv e 0).trans h0
  have hc1 : Nat.card (derivedSeries G 1) = 24 :=
    (card_derivedSeries_of_mulEquiv e 1).trans h1
  have hc2 : Nat.card (derivedSeries G 2) = 8 :=
    (card_derivedSeries_of_mulEquiv e 2).trans h2
  have hc3 : Nat.card (derivedSeries G 3) = 2 :=
    (card_derivedSeries_of_mulEquiv e 3).trans h3
  have hc4 : Nat.card (derivedSeries G 4) = 1 :=
    (card_derivedSeries_of_mulEquiv e 4).trans h4
  have hne3 : derivedSeries G 3 ≠ ⊥ := by
    intro hbot; rw [hbot, Subgroup.card_bot] at hc3; omega
  have heq4 : derivedSeries G 4 = ⊥ := by
    haveI : Finite (derivedSeries G 4) := Nat.finite_of_card_ne_zero (by omega)
    haveI : Subsingleton (derivedSeries G 4) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    rw [eq_bot_iff]
    intro x hx
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : derivedSeries G 4) 1)
  exact ⟨hne3, heq4, hc0, hc1, hc2, hc3, hc4⟩

end DerivedSeries

end Yamamura996
