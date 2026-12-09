import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Concrete target group models for Yamamura's discriminant -996 case

Defines:
- `TargetG96 := (SL₂(𝔽₃) ⋊ Q₈) ⧸ ⟨(-I, -1)⟩` (order 96),
- `TargetJ := (GL₂(𝔽₃) ∘_{C₂} C₄) ⋊_α C₂` (order 192),
- `TargetG288 := TargetG96 × C₃` (order 288),
and proves their exact cardinalities and the isomorphism `TargetG96 ≃* TargetJ_K`.
-/

namespace Yamamura996

open Subgroup

abbrev SL2F3 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
abbrev GL2F3 := Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)
abbrev Q8 := QuaternionGroup 2

/-- The diagonal matrix `diag(-1, 1)` in `GL₂(𝔽₃)`. -/
def diagNegOne : GL2F3 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(-1 : ZMod 3), 0; 0, 1] (by decide)

/-- `-I` in `GL₂(𝔽₃)`. -/
def negI_GL2 : GL2F3 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(-1 : ZMod 3), 0; 0, -1] (by decide)

/-- `-I` in `SL₂(𝔽₃)`. -/
def negI_SL2 : SL2F3 :=
  ⟨!![(-1 : ZMod 3), 0; 0, -1], by decide⟩

/-- Inclusion `SL₂(𝔽₃) →* GL₂(𝔽₃)`. -/
def slToGL : SL2F3 →* GL2F3 := Matrix.SpecialLinearGroup.toGL

lemma diagNegOne_sq : diagNegOne * diagNegOne = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma negI_GL2_sq : negI_GL2 * negI_GL2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma negI_SL2_sq : negI_SL2 * negI_SL2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma negI_GL2_comm (g : GL2F3) : negI_GL2 * g = g * negI_GL2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [negI_GL2, Matrix.mul_apply, Fin.sum_univ_two]

lemma negI_SL2_comm (A : SL2F3) : negI_SL2 * A = A * negI_SL2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [negI_SL2, Matrix.mul_apply, Fin.sum_univ_two]

lemma negI_SL2_ne_one : negI_SL2 ≠ 1 := by
  intro h; have := congrArg (fun M : SL2F3 => M.1 0 0) h; revert this; decide

lemma negI_GL2_ne_one : negI_GL2 ≠ 1 := by
  intro h; have := congrArg (fun M : GL2F3 => M.1 0 0) h; revert this; decide

lemma slToGL_negI : slToGL negI_SL2 = negI_GL2 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma diagNegOne_det : diagNegOne.det = (-1 : (ZMod 3)ˣ) := by
  ext; decide

lemma negI_GL2_det : negI_GL2.det = 1 := by
  ext; decide

/-- Conjugation by `diag(-1, 1)` on `SL₂(𝔽₃)`. -/
def conjDiag (A : SL2F3) : SL2F3 :=
  ⟨diagNegOne.1 * A.1 * diagNegOne.1, by
    rw [Matrix.det_mul, Matrix.det_mul, A.2]; decide⟩

lemma slToGL_conjDiag (A : SL2F3) :
    slToGL (conjDiag A) = diagNegOne * slToGL A * diagNegOne := by
  ext i j; rfl

lemma conjDiag_mul (A B : SL2F3) : conjDiag (A * B) = conjDiag A * conjDiag B := by
  ext i j
  have h : diagNegOne.1 * diagNegOne.1 = 1 := congrArg Units.val diagNegOne_sq
  simp only [conjDiag, Matrix.SpecialLinearGroup.coe_mul]
  calc (diagNegOne.1 * (A.1 * B.1) * diagNegOne.1) i j
      = (diagNegOne.1 * A.1 * (diagNegOne.1 * diagNegOne.1) * B.1 * diagNegOne.1) i j := by
        rw [h]; simp [Matrix.mul_assoc]
    _ = ((diagNegOne.1 * A.1 * diagNegOne.1) * (diagNegOne.1 * B.1 * diagNegOne.1)) i j := by
        simp [Matrix.mul_assoc]

lemma conjDiag_involutive (A : SL2F3) : conjDiag (conjDiag A) = A := by
  ext i j
  have h : diagNegOne.1 * diagNegOne.1 = 1 := congrArg Units.val diagNegOne_sq
  simp only [conjDiag]
  calc (diagNegOne.1 * (diagNegOne.1 * A.1 * diagNegOne.1) * diagNegOne.1) i j
      = ((diagNegOne.1 * diagNegOne.1) * A.1 * (diagNegOne.1 * diagNegOne.1)) i j := by
        simp [Matrix.mul_assoc]
    _ = A.1 i j := by rw [h]; simp

lemma conjDiag_negI : conjDiag negI_SL2 = negI_SL2 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- The order-2 automorphism of `SL₂(𝔽₃)` given by conjugation by `diag(-1, 1)`. -/
def conjDiagAut : MulAut SL2F3 where
  toFun := conjDiag
  invFun := conjDiag
  left_inv := conjDiag_involutive
  right_inv := conjDiag_involutive
  map_mul' := conjDiag_mul

lemma conjDiagAut_sq : conjDiagAut * conjDiagAut = 1 := by
  apply MulEquiv.ext
  intro A; exact conjDiag_involutive A

/-- Parity homomorphism `Q₈ → Bool` sending `a 1` (`i`) to `true` and `xa 0` (`j`) to `false`. -/
def q8Parity : Q8 → Bool
  | .a k => k.val % 2 == 1
  | .xa k => k.val % 2 == 1

lemma q8Parity_mul (x y : Q8) : q8Parity (x * y) = xor (q8Parity x) (q8Parity y) := by
  cases x with
  | a i =>
    cases y with
    | a j => fin_cases i <;> fin_cases j <;> decide
    | xa j => fin_cases i <;> fin_cases j <;> decide
  | xa i =>
    cases y with
    | a j => fin_cases i <;> fin_cases j <;> decide
    | xa j => fin_cases i <;> fin_cases j <;> decide

/-- The action of `Q₈` on `SL₂(𝔽₃)`: `i` acts by `conjDiagAut`, `j` acts trivially. -/
def q8Act : Q8 →* MulAut SL2F3 where
  toFun q := if q8Parity q then conjDiagAut else 1
  map_one' := rfl
  map_mul' x y := by
    rw [q8Parity_mul]
    cases q8Parity x <;> cases q8Parity y <;> simp [conjDiagAut_sq]

/-- The central diagonal element `(-I, -1)` in `SL₂(𝔽₃) ⋊ Q₈`. -/
def centralDiagElem : SL2F3 ⋊[q8Act] Q8 :=
  ⟨negI_SL2, QuaternionGroup.a 2⟩

lemma q8Act_negI (q : Q8) : q8Act q negI_SL2 = negI_SL2 := by
  change (if q8Parity q then conjDiagAut else 1) negI_SL2 = negI_SL2
  cases q8Parity q
  · rfl
  · exact conjDiag_negI

lemma centralDiagElem_comm (x : SL2F3 ⋊[q8Act] Q8) :
    centralDiagElem * x = x * centralDiagElem := by
  rcases x with ⟨A, q⟩
  apply SemidirectProduct.ext
  · simp only [centralDiagElem, SemidirectProduct.mul_left]
    have hq2 : q8Act (QuaternionGroup.a 2) = 1 := rfl
    rw [hq2, MulAut.one_apply, q8Act_negI, negI_SL2_comm]
  · simp only [centralDiagElem, SemidirectProduct.mul_right]
    cases q with
    | a k => fin_cases k <;> decide
    | xa k => fin_cases k <;> decide

lemma centralDiagElem_sq : centralDiagElem * centralDiagElem = 1 := by
  apply SemidirectProduct.ext
  · simp only [centralDiagElem, SemidirectProduct.mul_left, SemidirectProduct.one_left]
    have hq2 : q8Act (QuaternionGroup.a 2) = 1 := rfl
    rw [hq2, MulAut.one_apply, negI_SL2_sq]
  · simp only [centralDiagElem, SemidirectProduct.mul_right, SemidirectProduct.one_right]
    decide

lemma centralDiagElem_ne_one : centralDiagElem ≠ 1 := by
  intro h
  have := congrArg SemidirectProduct.left h
  exact negI_SL2_ne_one this

/-- The normal subgroup `⟨(-I, -1)⟩` of `SL₂(𝔽₃) ⋊ Q₈`. -/
def centralDiagSubgroup : Subgroup (SL2F3 ⋊[q8Act] Q8) :=
  Subgroup.zpowers centralDiagElem

instance : centralDiagSubgroup.Normal where
  conj_mem n hn g := by
    rcases hn with ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    have hc : Commute g centralDiagElem := (centralDiagElem_comm g).symm
    have hck : Commute g (centralDiagElem ^ k) := hc.zpow_right k
    rw [hck.eq, mul_inv_cancel_right]

/-- The candidate Galois group `Gal(E/K) ≅ (SL₂(𝔽₃) ⋊ Q₈) / ⟨(-I, -1)⟩` of order 96. -/
abbrev TargetG96 := (SL2F3 ⋊[q8Act] Q8) ⧸ centralDiagSubgroup

/-- The candidate maximal unramified Galois group `Gal(K_ur/K) ≅ TargetG96 × C₃` of order 288. -/
abbrev TargetG288 := TargetG96 × Multiplicative (ZMod 3)

/-! #### Explicit model `TargetJ` of `Gal(E/ℚ)` of order 192 -/

/-- The order-2 automorphism `g ↦ (det g) · g` of `GL₂(𝔽₃)`. -/
def alphaGL (g : GL2F3) : GL2F3 :=
  if g.det = 1 then g else negI_GL2 * g

lemma det_eq_one_or_neg_one (g : GL2F3) : g.det = 1 ∨ g.det = (-1 : (ZMod 3)ˣ) := by
  have : ∀ u : (ZMod 3)ˣ, u = 1 ∨ u = (-1 : (ZMod 3)ˣ) := by decide
  exact this g.det

lemma alphaGL_det (g : GL2F3) : (alphaGL g).det = g.det := by
  unfold alphaGL
  split_ifs
  · rfl
  · rw [map_mul, negI_GL2_det, one_mul]

lemma alphaGL_mul (g₁ g₂ : GL2F3) : alphaGL (g₁ * g₂) = alphaGL g₁ * alphaGL g₂ := by
  unfold alphaGL
  rcases det_eq_one_or_neg_one g₁ with h1 | h1 <;>
    rcases det_eq_one_or_neg_one g₂ with h2 | h2
  · simp [h1, h2]
  · have hne : (-1 : (ZMod 3)ˣ) ≠ 1 := by decide
    simp only [map_mul, h1, h2, one_mul, ↓reduceIte, hne]
    rw [← mul_assoc, negI_GL2_comm, mul_assoc]
  · have hne : (-1 : (ZMod 3)ˣ) ≠ 1 := by decide
    simp only [map_mul, h1, h2, mul_one, ↓reduceIte, hne]
    rw [mul_assoc]
  · have hne : (-1 : (ZMod 3)ˣ) ≠ 1 := by decide
    have hsq : (-1 : (ZMod 3)ˣ) * (-1 : (ZMod 3)ˣ) = 1 := by decide
    simp only [map_mul, h1, h2, hsq, ↓reduceIte, hne]
    rw [mul_assoc, ← mul_assoc g₁ negI_GL2 g₂, ← negI_GL2_comm g₁,
      ← mul_assoc, ← mul_assoc, negI_GL2_sq, one_mul]

lemma alphaGL_involutive (g : GL2F3) : alphaGL (alphaGL g) = g := by
  unfold alphaGL
  split_ifs with h1 h2
  · rfl
  · exfalso; rw [map_mul, negI_GL2_det, one_mul] at h2; exact h1 h2
  · rw [← mul_assoc, negI_GL2_sq, one_mul]

lemma alphaGL_negI : alphaGL negI_GL2 = negI_GL2 := by
  simp [alphaGL, negI_GL2_det]

lemma alphaGL_inv (g : GL2F3) : alphaGL g⁻¹ = (alphaGL g)⁻¹ := by
  have h := alphaGL_mul g g⁻¹
  rw [mul_inv_cancel] at h
  have h1 : alphaGL 1 = 1 := by simp [alphaGL]
  rw [h1] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- Concrete model of `Gal(E/ℚ) ≅ (GL₂(𝔽₃) ∘_{C₂} C₄) ⋊_α C₂` of order 192. -/
@[ext]
structure TargetJ where
  g : GL2F3
  u : Bool
  v : Bool
  deriving DecidableEq

def targetJEquivProd : TargetJ ≃ GL2F3 × Bool × Bool where
  toFun x := (x.g, x.u, x.v)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype TargetJ := Fintype.ofEquiv _ targetJEquivProd.symm

def TargetJ.mul (x y : TargetJ) : TargetJ :=
  ⟨x.g * (if x.v then alphaGL y.g else y.g) * (if x.u && y.u then negI_GL2 else 1),
   xor x.u y.u, xor x.v y.v⟩

def TargetJ.one : TargetJ := ⟨1, false, false⟩

def TargetJ.inv (x : TargetJ) : TargetJ :=
  ⟨(if x.v then alphaGL x.g⁻¹ else x.g⁻¹) * (if x.u then negI_GL2 else 1), x.u, x.v⟩

private lemma negI_shift (a b : GL2F3) : a * (negI_GL2 * b) = a * b * negI_GL2 := by
  rw [negI_GL2_comm, mul_assoc]

private lemma negI_shift2 (a b : GL2F3) : a * negI_GL2 * b = a * b * negI_GL2 := by
  rw [mul_assoc, negI_GL2_comm, ← mul_assoc]

lemma TargetJ.one_mul' (x : TargetJ) : TargetJ.mul TargetJ.one x = x := by
  apply TargetJ.ext <;> simp [TargetJ.mul, TargetJ.one]

lemma TargetJ.mul_one' (x : TargetJ) : TargetJ.mul x TargetJ.one = x := by
  apply TargetJ.ext
  · simp only [TargetJ.mul, TargetJ.one, Bool.and_false]
    cases x.v <;> simp [alphaGL]
  · simp [TargetJ.mul, TargetJ.one]
  · simp [TargetJ.mul, TargetJ.one]

set_option linter.unusedSimpArgs false in
lemma TargetJ.mul_assoc' (x y z : TargetJ) :
    TargetJ.mul (TargetJ.mul x y) z = TargetJ.mul x (TargetJ.mul y z) := by
  rcases x with ⟨g1, u1, v1⟩
  rcases y with ⟨g2, u2, v2⟩
  rcases z with ⟨g3, u3, v3⟩
  apply TargetJ.ext
  · simp only [TargetJ.mul]
    cases v1 <;> cases v2 <;> cases u1 <;> cases u2 <;> cases u3 <;>
      simp [alphaGL_mul, alphaGL_involutive, alphaGL_negI, negI_shift, negI_shift2, mul_assoc,
        negI_GL2_sq]
  · simp only [TargetJ.mul]; cases u1 <;> cases u2 <;> cases u3 <;> rfl
  · simp only [TargetJ.mul]; cases v1 <;> cases v2 <;> cases v3 <;> rfl

lemma TargetJ.inv_mul_cancel' (x : TargetJ) :
    TargetJ.mul (TargetJ.inv x) x = TargetJ.one := by
  rcases x with ⟨g, u, v⟩
  apply TargetJ.ext
  · simp only [TargetJ.mul, TargetJ.inv, TargetJ.one]
    cases v <;> cases u <;>
      simp [alphaGL_inv, negI_shift, mul_assoc, negI_GL2_sq]
  · simp only [TargetJ.mul, TargetJ.inv, TargetJ.one]; cases u <;> rfl
  · simp only [TargetJ.mul, TargetJ.inv, TargetJ.one]; cases v <;> rfl

instance : Group TargetJ where
  mul := TargetJ.mul
  one := TargetJ.one
  inv := TargetJ.inv
  one_mul := TargetJ.one_mul'
  mul_one := TargetJ.mul_one'
  mul_assoc := TargetJ.mul_assoc'
  inv_mul_cancel := TargetJ.inv_mul_cancel'

/-! #### Exact cardinalities -/

private def sl2EquivTuple : SL2F3 ≃ { p : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 //
    p.1 * p.2.2.2 - p.2.1 * p.2.2.1 = 1 } where
  toFun A := ⟨(A.1 0 0, A.1 0 1, A.1 1 0, A.1 1 1), by
    rw [← Matrix.det_fin_two]; exact A.2⟩
  invFun p := ⟨!![p.1.1, p.1.2.1; p.1.2.2.1, p.1.2.2.2], by
    rw [Matrix.det_fin_two]; exact p.2⟩
  left_inv A := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv _ := rfl

private def gl2EquivTuple : GL2F3 ≃ { p : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 //
    p.1 * p.2.2.2 - p.2.1 * p.2.2.1 ≠ 0 } where
  toFun g := ⟨(g.1 0 0, g.1 0 1, g.1 1 0, g.1 1 1), by
    simpa [Matrix.det_fin_two] using Units.ne_zero g.det⟩
  invFun p := Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![p.1.1, p.1.2.1; p.1.2.2.1, p.1.2.2.2] (by simpa [Matrix.det_fin_two] using p.2)
  left_inv g := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv _ := rfl

lemma card_SL2F3 : Fintype.card SL2F3 = 24 := by
  rw [Fintype.card_congr sl2EquivTuple]
  decide

lemma card_GL2F3 : Fintype.card GL2F3 = 48 := by
  rw [Fintype.card_congr gl2EquivTuple]
  decide

lemma card_Q8 : Fintype.card Q8 = 8 := by decide

lemma card_TargetJ : Fintype.card TargetJ = 192 := by
  rw [Fintype.card_congr targetJEquivProd, Fintype.card_prod, Fintype.card_prod,
    card_GL2F3, Fintype.card_bool]

lemma card_centralDiagSubgroup : Nat.card centralDiagSubgroup = 2 := by
  rw [centralDiagSubgroup, Nat.card_zpowers]
  exact orderOf_eq_prime (by rw [sq]; exact centralDiagElem_sq) centralDiagElem_ne_one

lemma card_TargetG96 : Nat.card TargetG96 = 96 := by
  have hmul := Subgroup.card_mul_index centralDiagSubgroup
  have hsd : Nat.card (SL2F3 ⋊[q8Act] Q8) = 192 := by
    let e : (SL2F3 ⋊[q8Act] Q8) ≃ SL2F3 × Q8 :=
      { toFun := fun x => (x.left, x.right)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      card_SL2F3, card_Q8]
  rw [hsd, card_centralDiagSubgroup] at hmul
  rw [← Subgroup.index_eq_card]
  omega

lemma card_TargetG288 : Nat.card TargetG288 = 288 := by
  rw [Nat.card_prod, card_TargetG96, Nat.card_eq_fintype_card]
  have h3 : Fintype.card (Multiplicative (ZMod 3)) = 3 := by decide
  rw [h3]

/-! #### Isomorphism `TargetG96 ≃* TargetJ_K` -/

/-- The parity homomorphism `TargetJ →* Multiplicative (ZMod 2)` cutting out `Gal(E/K)`. -/
def targetJParity : TargetJ →* Multiplicative (ZMod 2) where
  toFun x :=
    Multiplicative.ofAdd
      ((if x.g.det = 1 then (0 : ZMod 2) else 1) +
       (if x.u then 1 else 0) + (if x.v then 1 else 0))
  map_one' := by decide
  map_mul' x y := by
    rcases x with ⟨g1, u1, v1⟩
    rcases y with ⟨g2, u2, v2⟩
    rw [← ofAdd_add]
    congr 1
    have hdet : (TargetJ.mul ⟨g1, u1, v1⟩ ⟨g2, u2, v2⟩).g.det = g1.det * g2.det := by
      simp only [TargetJ.mul, map_mul]
      cases v1 <;> cases u1 <;> cases u2 <;> simp [alphaGL_det, negI_GL2_det]
    change (if (TargetJ.mul ⟨g1, u1, v1⟩ ⟨g2, u2, v2⟩).g.det = 1 then (0 : ZMod 2) else 1) +
      (if xor u1 u2 then 1 else 0) + (if xor v1 v2 then 1 else 0) = _
    rw [hdet]
    dsimp only
    rcases det_eq_one_or_neg_one g1 with h1 | h1 <;>
      rcases det_eq_one_or_neg_one g2 with h2 | h2 <;>
      (rw [h1, h2]; cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> rfl)

/-- The index-2 subgroup of `TargetJ` corresponding to `Gal(E/K)`. -/
def TargetJ_K : Subgroup TargetJ := targetJParity.ker

/-- Clean helper for `q8ToTargetJ`: image of `Q₈` inside `TargetJ`. -/
private def q8ToTargetJFun : Q8 → TargetJ
  | .a 0 => ⟨1, false, false⟩
  | .a 1 => ⟨diagNegOne, false, true⟩
  | .a 2 => ⟨negI_GL2, false, false⟩
  | .a 3 => ⟨negI_GL2 * diagNegOne, false, true⟩
  | .xa 0 => ⟨1, true, true⟩
  | .xa 1 => ⟨negI_GL2 * diagNegOne, true, false⟩
  | .xa 2 => ⟨negI_GL2, true, true⟩
  | .xa 3 => ⟨diagNegOne, true, false⟩

/-- Map `Q₈ →* TargetJ` sending `a 1 ↦ (diagNegOne, false, true)` and `xa 0 ↦ (1, true, true)`. -/
def q8ToTargetJ : Q8 →* TargetJ where
  toFun := q8ToTargetJFun
  map_one' := rfl
  map_mul' x y := by
    cases x with
    | a i =>
      cases y with
      | a j =>
        fin_cases i <;> fin_cases j <;>
          apply TargetJ.ext <;> first | (ext r c; fin_cases r <;> fin_cases c <;> decide) | decide
      | xa j =>
        fin_cases i <;> fin_cases j <;>
          apply TargetJ.ext <;> first | (ext r c; fin_cases r <;> fin_cases c <;> decide) | decide
    | xa i =>
      cases y with
      | a j =>
        fin_cases i <;> fin_cases j <;>
          apply TargetJ.ext <;> first | (ext r c; fin_cases r <;> fin_cases c <;> decide) | decide
      | xa j =>
        fin_cases i <;> fin_cases j <;>
          apply TargetJ.ext <;> first | (ext r c; fin_cases r <;> fin_cases c <;> decide) | decide

private lemma negI_conj (x : GL2F3) : negI_GL2 * x * negI_GL2 = x := by
  rw [negI_GL2_comm, mul_assoc, negI_GL2_sq, mul_one]

set_option linter.unusedSimpArgs false in
/-- Homomorphism `SL₂(𝔽₃) ⋊ Q₈ →* TargetJ`. -/
def semidirectToTargetJ : SL2F3 ⋊[q8Act] Q8 →* TargetJ :=
  SemidirectProduct.lift
    { toFun := fun A => ⟨slToGL A, false, false⟩
      map_one' := by
        apply TargetJ.ext
        · exact map_one slToGL
        · rfl
        · rfl
      map_mul' := fun A B => by
        apply TargetJ.ext
        · change slToGL (A * B) = slToGL A * slToGL B * 1
          rw [map_mul, mul_one]
        · rfl
        · rfl }
    q8ToTargetJ
    (by
      intro q
      apply MonoidHom.ext; intro A
      have hconj : ∀ (g : GL2F3) (u v : Bool),
          (⟨g, u, v⟩ : TargetJ) * ⟨slToGL A, false, false⟩ * (⟨g, u, v⟩ : TargetJ)⁻¹ =
            ⟨g * slToGL A * g⁻¹, false, false⟩ := by
        intro g u v
        have hdet : (slToGL A).det = 1 := by ext; exact A.2
        have halp : alphaGL (slToGL A) = slToGL A := by simp [alphaGL, hdet]
        apply TargetJ.ext
        · change (TargetJ.mul (TargetJ.mul ⟨g, u, v⟩ ⟨slToGL A, false, false⟩)
            (TargetJ.inv ⟨g, u, v⟩)).g = g * slToGL A * g⁻¹
          simp only [TargetJ.mul, TargetJ.inv]
          cases v <;> cases u <;>
            simp [halp, alphaGL_inv, alphaGL_mul, alphaGL_involutive, alphaGL_negI,
              negI_shift, negI_shift2, mul_assoc, negI_GL2_sq]
        · cases u <;> cases v <;> rfl
        · cases u <;> cases v <;> rfl
      have hDinv : diagNegOne⁻¹ = diagNegOne := inv_eq_of_mul_eq_one_right diagNegOne_sq
      have hNinv : negI_GL2⁻¹ = negI_GL2 := inv_eq_of_mul_eq_one_right negI_GL2_sq
      have hact_false : ∀ (q : Q8), q8Parity q = false → q8Act q A = A := by
        intro q hq; change (if q8Parity q then conjDiagAut else 1) A = A; rw [hq]; rfl
      have hact_true : ∀ (q : Q8), q8Parity q = true → q8Act q A = conjDiag A := by
        intro q hq; change (if q8Parity q then conjDiagAut else 1) A = conjDiag A; rw [hq]; rfl
      have hND : negI_GL2 * diagNegOne * slToGL A * (diagNegOne⁻¹ * negI_GL2⁻¹) =
          diagNegOne * slToGL A * diagNegOne := by
        rw [hDinv, hNinv]
        calc negI_GL2 * diagNegOne * slToGL A * (diagNegOne * negI_GL2)
            = negI_GL2 * (diagNegOne * slToGL A * diagNegOne) * negI_GL2 := by simp [mul_assoc]
          _ = diagNegOne * slToGL A * diagNegOne := negI_conj _
      change (⟨slToGL (q8Act q A), false, false⟩ : TargetJ) =
        q8ToTargetJ q * ⟨slToGL A, false, false⟩ * (q8ToTargetJ q)⁻¹
      cases q with
      | a k =>
        fin_cases k
        · rw [hact_false _ rfl]; simp [q8ToTargetJ, q8ToTargetJFun, hconj]
        · rw [hact_true _ rfl]; simp [q8ToTargetJ, q8ToTargetJFun, hconj, slToGL_conjDiag, hDinv]
        · rw [hact_false _ rfl]; simp [q8ToTargetJ, q8ToTargetJFun, hconj, hNinv, negI_conj]
        · rw [hact_true _ rfl]; simp [q8ToTargetJ, q8ToTargetJFun, hconj, slToGL_conjDiag, hND]
      | xa k =>
        fin_cases k
        · rw [hact_false _ rfl]; simp [q8ToTargetJ, q8ToTargetJFun, hconj]
        · rw [hact_true _ rfl]; simp [q8ToTargetJ, q8ToTargetJFun, hconj, slToGL_conjDiag, hND]
        · rw [hact_false _ rfl]; simp [q8ToTargetJ, q8ToTargetJFun, hconj, hNinv, negI_conj]
        · rw [hact_true _ rfl]; simp [q8ToTargetJ, q8ToTargetJFun, hconj, slToGL_conjDiag, hDinv])

private lemma semidirectToTargetJ_apply (A : SL2F3) (q : Q8) :
    semidirectToTargetJ ⟨A, q⟩ = ⟨slToGL A, false, false⟩ * q8ToTargetJ q := by
  have h : (⟨A, q⟩ : SL2F3 ⋊[q8Act] Q8) = SemidirectProduct.inl A * SemidirectProduct.inr q := by
    apply SemidirectProduct.ext <;> simp
  rw [h, map_mul, semidirectToTargetJ, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr]
  rfl

set_option linter.unusedSimpArgs false in
/-- The index-2 subgroup `TargetJ_K` of `TargetJ` is isomorphic to `TargetG96`. -/
noncomputable def targetG96EquivTargetJK : TargetG96 ≃* TargetJ_K := by
  let f : SL2F3 ⋊[q8Act] Q8 →* TargetJ_K :=
    semidirectToTargetJ.codRestrict TargetJ_K (by
      rintro ⟨A, q⟩
      change targetJParity (semidirectToTargetJ ⟨A, q⟩) = 1
      have hA : targetJParity ⟨slToGL A, false, false⟩ = 1 := by
        have hdet : (slToGL A).det = 1 := by ext; exact A.2
        change Multiplicative.ofAdd _ = Multiplicative.ofAdd (0 : ZMod 2)
        congr 1; simp [hdet]
      have hq : targetJParity (q8ToTargetJ q) = 1 := by
        cases q with
        | a k => fin_cases k <;> decide
        | xa k => fin_cases k <;> decide
      rw [semidirectToTargetJ_apply, map_mul, hA, hq, one_mul])
  have hker : centralDiagSubgroup = f.ker := by
    ext ⟨A, q⟩
    simp only [MonoidHom.mem_ker]
    constructor
    · rintro ⟨k, hk⟩
      have hval : semidirectToTargetJ centralDiagElem = 1 := by
        rw [centralDiagElem, semidirectToTargetJ_apply]
        change TargetJ.mul ⟨slToGL negI_SL2, false, false⟩ ⟨negI_GL2, false, false⟩ = TargetJ.one
        apply TargetJ.ext
        · change slToGL negI_SL2 * negI_GL2 * 1 = 1
          rw [slToGL_negI, mul_one, negI_GL2_sq]
        · rfl
        · rfl
      have : f centralDiagElem = 1 := Subtype.ext hval
      rw [← hk, map_zpow, this, one_zpow]
    · intro h
      have hval : ⟨slToGL A, false, false⟩ * q8ToTargetJ q = TargetJ.one := by
        rw [← semidirectToTargetJ_apply]; exact congrArg Subtype.val h
      have hu : (TargetJ.mul ⟨slToGL A, false, false⟩ (q8ToTargetJ q)).u = false :=
        congrArg TargetJ.u hval
      have hv : (TargetJ.mul ⟨slToGL A, false, false⟩ (q8ToTargetJ q)).v = false :=
        congrArg TargetJ.v hval
      have hg : (TargetJ.mul ⟨slToGL A, false, false⟩ (q8ToTargetJ q)).g = 1 :=
        congrArg TargetJ.g hval
      cases q with
      | a k =>
        fin_cases k
        · have hg' : slToGL A = 1 := by
            simpa [q8ToTargetJ, q8ToTargetJFun, TargetJ.mul] using hg
          have hA : A = 1 := by
            ext i j; exact congrArg (fun M : GL2F3 => M.1 i j) hg'
          subst hA; exact Subgroup.one_mem _
        · simp [q8ToTargetJ, q8ToTargetJFun, TargetJ.mul] at hv
        · have hg' : slToGL A * negI_GL2 = 1 := by
            simpa [q8ToTargetJ, q8ToTargetJFun, TargetJ.mul] using hg
          have hA : A = negI_SL2 := by
            have h1 : slToGL A = negI_GL2 := by
              calc slToGL A = slToGL A * negI_GL2 * negI_GL2 := by rw [mul_assoc, negI_GL2_sq, mul_one]
                _ = 1 * negI_GL2 := by rw [hg']
                _ = negI_GL2 := one_mul _
            ext i j; exact congrArg (fun M : GL2F3 => M.1 i j) h1
          subst hA; exact Subgroup.mem_zpowers centralDiagElem
        · simp [q8ToTargetJ, q8ToTargetJFun, TargetJ.mul] at hv
      | xa k =>
        fin_cases k <;>
          simp [q8ToTargetJ, q8ToTargetJFun, TargetJ.mul] at hu
  have hsurj : Function.Surjective f := by
    have hcard_K : Nat.card TargetJ_K = 96 := by
      have h1 := Subgroup.card_mul_index TargetJ_K
      have hJ : Nat.card TargetJ = 192 := by rw [Nat.card_eq_fintype_card, card_TargetJ]
      rw [hJ] at h1
      have hidx : TargetJ_K.index = 2 := by
        rw [TargetJ_K, Subgroup.index_ker]
        have hsurj_p : Function.Surjective targetJParity := by
          intro y
          have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          rcases hz (Multiplicative.toAdd y) with h0 | h1
          · refine ⟨1, ?_⟩
            rw [map_one]
            exact (Multiplicative.toAdd.injective h0).symm
          · refine ⟨⟨1, true, false⟩, ?_⟩
            have hy : y = Multiplicative.ofAdd (1 : ZMod 2) := Multiplicative.toAdd.injective h1
            rw [hy]
            decide
        rw [MonoidHom.range_eq_top.mpr hsurj_p,
          Nat.card_congr (Subgroup.topEquiv (G := Multiplicative (ZMod 2))).toEquiv,
          Nat.card_eq_fintype_card]
        exact (Fintype.card_congr Multiplicative.toAdd).trans (by decide)
      rw [hidx] at h1
      omega
    have hcard_ran : Nat.card f.range = 96 := by
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, ← hker]
      exact card_TargetG96
    have htop : f.range = ⊤ := Subgroup.eq_top_of_card_eq f.range (by rw [hcard_ran, hcard_K])
    exact MonoidHom.range_eq_top.mp htop
  exact (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hsurj)

end Yamamura996
