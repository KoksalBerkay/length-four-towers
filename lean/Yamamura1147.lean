import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Abelianization.Finite
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic
import Yamamura996Target
import Yamamura996Degree
import Yamamura996Group

/-!
# Maximality and Derived Length 4 for `K = ℚ(√(-1147))` (`d_K = -1147`)

This file formalizes the group-theoretic maximality theorem and derived-series
length-4 theorem for the imaginary quadratic field `K = ℚ(√(-1147))` (`-1147 = (-31) * 37`),
whose unramified tower reaches `E * H` of degree `288` over `ℚ` with
`Gal(E * H / K) ≅ GL₂(𝔽₃) × C₃` (order `144`, derived length `4`).

## Main results

* `Yamamura1147.card_TargetG144`: `|GL₂(𝔽₃) × C₃| = 144`.
* `Yamamura1147.derivedSeries_card_TargetG144`: the derived series of `GL₂(𝔽₃) × C₃`
  has orders `144, 24, 8, 2, 1` (derived length `4`).
* `Yamamura1147.yamamura1147_maximality`: if `G / N ≅ GL₂(𝔽₃) × C₃` with `|N| ≤ 22`,
  `|G_E^ab| = 3`, `|G_{K₁}^ab| = 3`, and `|G_{K₂}^ab| = 4`, then `|N| = 1` and
  `G ≃* GL₂(𝔽₃) × C₃`.
-/

namespace Yamamura1147

open Yamamura996

/-- The target Galois group `GL₂(𝔽₃) × C₃` of order `144` for `Gal(K_ur / K)` at `d_K = -1147`. -/
abbrev TargetG144 := GL2F3 × Multiplicative (ZMod 3)

theorem card_TargetG144 : Nat.card TargetG144 = 144 := by
  rw [Nat.card_prod, Nat.card_eq_fintype_card, card_GL2F3,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-! ### Part 1: Concrete normal subgroups `SL₂(𝔽₃)`, `Q₈`, `{±I}` of `GL₂(𝔽₃)` and derived series -/

/-- The subgroup `SL₂(𝔽₃) ≤ GL₂(𝔽₃)` (order 24). -/
def glSL2 : Subgroup GL2F3 where
  carrier := { g | g.det = 1 }
  one_mem' := map_one _
  mul_mem' := fun {a b} ha hb => by show (a * b).det = 1; rw [map_mul, ha, hb, mul_one]
  inv_mem' := fun {a} ha => by show (a⁻¹).det = 1; rw [map_inv, ha, inv_one]

/-- The subgroup `Q₈ ≤ GL₂(𝔽₃)` (order 8), consisting of elements in `SL₂(𝔽₃)` with `g^4 = 1`. -/
private lemma sl2_pow4_mul_1147 (A B : SL2F3) (hA : A ^ 4 = 1) (hB : B ^ 4 = 1) :
    (A * B) ^ 4 = 1 := by
  have : ∀ (a b c d a' b' c' d' : ZMod 3),
      a * d - b * c = 1 → a' * d' - b' * c' = 1 →
      (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ^ 4 = 1 →
      (!![a', b'; c', d'] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ^ 4 = 1 →
      ((!![a, b; c, d] : Matrix (Fin 2) (Fin 2) (ZMod 3)) * !![a', b'; c', d']) ^ 4 = 1 := by
    decide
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

def glQ8 : Subgroup GL2F3 where
  carrier := { g | g.det = 1 ∧ g ^ 4 = 1 }
  one_mem' := ⟨map_one _, one_pow 4⟩
  mul_mem' := by
    rintro g1 g2 ⟨hd1, h1⟩ ⟨hd2, h2⟩
    refine ⟨by rw [map_mul, hd1, hd2, mul_one], ?_⟩
    let A : SL2F3 := ⟨g1.1, by simpa using congrArg Units.val hd1⟩
    let B : SL2F3 := ⟨g2.1, by simpa using congrArg Units.val hd2⟩
    have hA : A ^ 4 = 1 := Subtype.ext (congrArg Units.val h1)
    have hB : B ^ 4 = 1 := Subtype.ext (congrArg Units.val h2)
    exact Units.ext (congrArg Subtype.val (sl2_pow4_mul_1147 A B hA hB))
  inv_mem' := by
    rintro g ⟨hd, h4⟩
    exact ⟨by rw [map_inv, hd, inv_one], by rw [inv_pow, h4, inv_one]⟩

/-- The central subgroup `{±I} ≤ GL₂(𝔽₃)` (order 2). -/
def glZ2 : Subgroup GL2F3 where
  carrier := { g | g = 1 ∨ g = negI_GL2 }
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro g1 g2 (rfl | rfl) (rfl | rfl)
    · exact Or.inl (mul_one 1)
    · exact Or.inr (one_mul negI_GL2)
    · exact Or.inr (mul_one negI_GL2)
    · exact Or.inl negI_GL2_sq
  inv_mem' := by
    rintro g (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right negI_GL2_sq)

lemma card_glSL2 : Nat.card glSL2 = 24 := by
  let e : glSL2 ≃ SL2F3 :=
    { toFun := fun g => ⟨g.1.1, by simpa using congrArg Units.val g.2⟩
      invFun := fun A => ⟨slToGL A, by ext; exact A.2⟩
      left_inv := fun ⟨g, _⟩ => by apply Subtype.ext; ext i j; rfl
      right_inv := fun A => by ext i j; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, card_SL2F3]

lemma card_glQ8 : Nat.card glQ8 = 8 := by
  let e : glQ8 ≃ { p : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 //
      p.1 * p.2.2.2 - p.2.1 * p.2.2.1 = 1 ∧
      (!![p.1, p.2.1; p.2.2.1, p.2.2.2] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ^ 4 = 1 } :=
    { toFun := fun x =>
        ⟨(x.1.1 0 0, x.1.1 0 1, x.1.1 1 0, x.1.1 1 1), by
          have hdet : x.1.1.det = 1 := by simpa using congrArg Units.val x.2.1
          have hmat : (!![x.1.1 0 0, x.1.1 0 1; x.1.1 1 0, x.1.1 1 1] :
              Matrix (Fin 2) (Fin 2) (ZMod 3)) = x.1.1 := by
            ext i j; fin_cases i <;> fin_cases j <;> rfl
          refine ⟨by rw [← Matrix.det_fin_two]; exact hdet,
            by rw [hmat]; simpa using congrArg Units.val x.2.2⟩⟩
      invFun := fun p =>
        let g : GL2F3 := Matrix.GeneralLinearGroup.mkOfDetNeZero
          !![p.1.1, p.1.2.1; p.1.2.2.1, p.1.2.2.2] (by rw [Matrix.det_fin_two]; simp [p.2.1])
        ⟨g, ⟨by ext; simp [g, Matrix.det_fin_two, p.2.1],
             Units.ext (by simpa [g] using p.2.2)⟩⟩
      left_inv := fun ⟨g, _⟩ => by
        apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

lemma card_glZ2 : Nat.card glZ2 = 2 := by
  let e : glZ2 ≃ Bool :=
    { toFun := fun x => x.1 != 1
      invFun := fun b => if b then ⟨negI_GL2, Or.inr rfl⟩ else ⟨1, Or.inl rfl⟩
      left_inv := fun ⟨g, hg⟩ => by
        rcases hg with rfl | rfl
        · rfl
        · have hc : (negI_GL2 != 1) = true := bne_iff_ne.mpr negI_GL2_ne_one
          change (if (negI_GL2 != 1) then _ else _) = _
          rw [hc]; rfl
      right_inv := fun b => by
        cases b
        · rfl
        · simp [negI_GL2_ne_one] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; rfl

private lemma derivedSeries_GL2F3 :
    derivedSeries GL2F3 1 = glSL2 ∧
    derivedSeries GL2F3 2 = glQ8 ∧
    derivedSeries GL2F3 3 = glZ2 ∧
    derivedSeries GL2F3 4 = ⊥ := by
  have hzZ2 : negI_GL2 ∈ glZ2 := Or.inr rfl
  have hiQ8 : glI ∈ glQ8 := ⟨by ext; decide, by ext r c; fin_cases r <;> fin_cases c <;> decide⟩
  have hjQ8 : glJ ∈ glQ8 := ⟨by ext; decide, by ext r c; fin_cases r <;> fin_cases c <;> decide⟩
  have hcSL : glC ∈ glSL2 := by ext; decide
  have hZ2_le_Q8 : glZ2 ≤ glQ8 := by
    rintro g (rfl | rfl)
    · exact one_mem glQ8
    · exact ⟨negI_GL2_det, by ext r c; fin_cases r <;> fin_cases c <;> decide⟩
  have hQ8_le_SL : glQ8 ≤ glSL2 := fun _ hg => hg.1
  -- Step 1: `[glZ2, glZ2] = ⊥`
  have hcomm3 : ⁅glZ2, glZ2⁆ = ⊥ := by
    rw [eq_bot_iff, Subgroup.commutator_le]
    rintro x (rfl | rfl) y (rfl | rfl)
    · change 1 * 1 * 1⁻¹ * 1⁻¹ = 1; group
    · change 1 * negI_GL2 * 1⁻¹ * negI_GL2⁻¹ = 1; group
    · change negI_GL2 * 1 * negI_GL2⁻¹ * 1⁻¹ = 1; group
    · change negI_GL2 * negI_GL2 * negI_GL2⁻¹ * negI_GL2⁻¹ = 1
      rw [negI_GL2_sq, one_mul, ← mul_inv_rev, negI_GL2_sq, inv_one]
  -- Step 2: `[glQ8, glQ8] = glZ2`
  have hcomm2 : ⁅glQ8, glQ8⁆ = glZ2 := by
    let C2 : Subgroup GL2F3 := ⁅glQ8, glQ8⁆
    have hle : C2 ≤ glZ2 := by
      haveI hnorm : (glZ2.subgroupOf glQ8).Normal := by
        refine ⟨fun n hn g => ?_⟩
        change g.1 * n.1 * g.1⁻¹ = 1 ∨ g.1 * n.1 * g.1⁻¹ = negI_GL2
        have hng : n.1 = 1 ∨ n.1 = negI_GL2 := hn
        rcases hng with h1 | h2
        · left; rw [h1, mul_one, mul_inv_cancel]
        · right; rw [h2, ← negI_GL2_comm, mul_assoc, mul_inv_cancel, mul_one]
      have hq4 : Nat.card (glQ8 ⧸ glZ2.subgroupOf glQ8) = 4 := by
        have hm := Subgroup.card_mul_index (glZ2.subgroupOf glQ8)
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ2_le_Q8).toEquiv,
          card_glZ2, card_glQ8, ← card_quotient_eq_index] at hm
        omega
      have hqcomm : ∀ a b : glQ8 ⧸ glZ2.subgroupOf glQ8, a * b = b * a :=
        mul_comm_of_card_eq_prime_sq (p := 2) (by decide) (by simpa using hq4)
      rw [Subgroup.commutator_le]
      intro x hx y hy
      have hmk : (QuotientGroup.mk (⟨x, hx⟩ * ⟨y, hy⟩ * ⟨x, hx⟩⁻¹ * ⟨y, hy⟩⁻¹) :
          glQ8 ⧸ glZ2.subgroupOf glQ8) = 1 := by
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        rw [hqcomm (QuotientGroup.mk ⟨x, hx⟩) (QuotientGroup.mk ⟨y, hy⟩)]; group
      exact (QuotientGroup.eq_one_iff (N := glZ2.subgroupOf glQ8) _).mp hmk
    have hz_mem : negI_GL2 ∈ C2 := by
      have hmul : glI * glJ = negI_GL2 * glJ * glI := by
        ext r c; fin_cases r <;> fin_cases c <;> decide
      have heq : glI * glJ * glI⁻¹ * glJ⁻¹ = negI_GL2 := by rw [hmul]; group
      rw [← heq]; exact Subgroup.commutator_mem_commutator hiQ8 hjQ8
    have hgt1 : 1 < Nat.card C2 := by
      haveI : Nontrivial C2 := ⟨⟨⟨negI_GL2, hz_mem⟩, 1,
        fun h => negI_GL2_ne_one (congrArg Subtype.val h)⟩⟩
      exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    have hcard_eq : Nat.card C2 = Nat.card glZ2 := by
      have hle_c := Subgroup.card_le_of_le hle
      rw [card_glZ2] at hle_c ⊢; omega
    exact Subgroup.eq_of_le_of_card_ge hle hcard_eq.ge
  -- Step 3: `[glSL2, glSL2] = glQ8`
  have hcomm1 : ⁅glSL2, glSL2⁆ = glQ8 := by
    let C1 : Subgroup GL2F3 := ⁅glSL2, glSL2⁆
    have hle : C1 ≤ glQ8 := by
      haveI hnorm : (glQ8.subgroupOf glSL2).Normal := by
        refine ⟨fun n hn g => ?_⟩
        have hng : n.1.det = 1 ∧ n.1 ^ 4 = 1 := hn
        refine ⟨by change (g.1 * n.1 * g.1⁻¹).det = 1; rw [map_mul, map_mul, map_inv, hng.1, mul_one, mul_inv_cancel], ?_⟩
        change (g.1 * n.1 * g.1⁻¹) ^ 4 = 1
        rw [conj_pow, hng.2, mul_one, mul_inv_cancel]
      have hq3 : Nat.card (glSL2 ⧸ glQ8.subgroupOf glSL2) = 3 := by
        have hm := Subgroup.card_mul_index (glQ8.subgroupOf glSL2)
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ8_le_SL).toEquiv,
          card_glQ8, card_glSL2, ← card_quotient_eq_index] at hm
        omega
      haveI : IsCyclic (glSL2 ⧸ glQ8.subgroupOf glSL2) := isCyclic_of_prime_card hq3
      have hqcomm : ∀ a b : glSL2 ⧸ glQ8.subgroupOf glSL2, a * b = b * a := by
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := glSL2 ⧸ glQ8.subgroupOf glSL2)
        intro a b; obtain ⟨m, rfl⟩ := hg a; obtain ⟨n, rfl⟩ := hg b
        rw [← zpow_add, add_comm, zpow_add]
      rw [Subgroup.commutator_le]
      intro x hx y hy
      have hmk : (QuotientGroup.mk (⟨x, hx⟩ * ⟨y, hy⟩ * ⟨x, hx⟩⁻¹ * ⟨y, hy⟩⁻¹) :
          glSL2 ⧸ glQ8.subgroupOf glSL2) = 1 := by
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        rw [hqcomm (QuotientGroup.mk ⟨x, hx⟩) (QuotientGroup.mk ⟨y, hy⟩)]; group
      have hmem : (⟨x, hx⟩ * ⟨y, hy⟩ * ⟨x, hx⟩⁻¹ * ⟨y, hy⟩⁻¹ : glSL2) ∈ glQ8.subgroupOf glSL2 :=
        (QuotientGroup.eq_one_iff _).mp hmk
      exact hmem
    have hi_mem : glI ∈ C1 := by
      have hmul : glC * glJ = glI * glJ * glC := by ext r c; fin_cases r <;> fin_cases c <;> decide
      have heq : glC * glJ * glC⁻¹ * glJ⁻¹ = glI := by rw [hmul]; group
      rw [← heq]; exact Subgroup.commutator_mem_commutator hcSL (hQ8_le_SL hjQ8)
    have hij_mem : glI * glJ ∈ C1 := by
      have hmul : glC * glI = (glI * glJ) * glI * glC := by ext r c; fin_cases r <;> fin_cases c <;> decide
      have heq : glC * glI * glC⁻¹ * glI⁻¹ = glI * glJ := by rw [hmul]; group
      rw [← heq]; exact Subgroup.commutator_mem_commutator hcSL (hQ8_le_SL hiQ8)
    have hj_mem : glJ ∈ C1 := by
      have : glJ = glI⁻¹ * (glI * glJ) := by group
      rw [this]; exact mul_mem (inv_mem hi_mem) hij_mem
    have hz_mem : negI_GL2 ∈ C1 := by
      have heq : glI * glI = negI_GL2 := by ext r c; fin_cases r <;> fin_cases c <;> decide
      rw [← heq]; exact mul_mem hi_mem hi_mem
    have hgt4 : 4 < Nat.card C1 := by
      haveI : Fintype C1 := Fintype.ofFinite _
      let e1 : C1 := 1
      let e2 : C1 := ⟨negI_GL2, hz_mem⟩
      let e3 : C1 := ⟨glI, hi_mem⟩
      let e4 : C1 := ⟨glJ, hj_mem⟩
      let e5 : C1 := ⟨glI * glJ, hij_mem⟩
      let S : Finset C1 := {e1, e2, e3, e4, e5}
      have hne : ∀ a b : C1, a.1 ≠ b.1 → a ≠ b := fun a b hab h => hab (congrArg Subtype.val h)
      have hS5 : S.card = 5 := by
        simp only [S]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton]
          exact hne _ _ (fun h => by have := congrArg (fun M : GL2F3 => M.1 0 0) h; change glJ.1 0 0 = (glI * glJ).1 0 0 at this; revert this; decide)
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne _ _ (fun h => by have := congrArg (fun M : GL2F3 => M.1 0 0) h; change glI.1 0 0 = glJ.1 0 0 at this; revert this; decide),
            hne _ _ (fun h => by have := congrArg (fun M : GL2F3 => M.1 0 0) h; change glI.1 0 0 = (glI * glJ).1 0 0 at this; revert this; decide)⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne _ _ (fun h => by have := congrArg (fun M : GL2F3 => M.1 0 0) h; change negI_GL2.1 0 0 = glI.1 0 0 at this; revert this; decide),
            hne _ _ (fun h => by have := congrArg (fun M : GL2F3 => M.1 0 1) h; change negI_GL2.1 0 1 = glJ.1 0 1 at this; revert this; decide),
            hne _ _ (fun h => by have := congrArg (fun M : GL2F3 => M.1 0 0) h; change negI_GL2.1 0 0 = (glI * glJ).1 0 0 at this; revert this; decide)⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne _ _ (fun h => by have := congrArg (fun M : GL2F3 => M.1 0 0) h; change (1 : GL2F3).1 0 0 = negI_GL2.1 0 0 at this; revert this; decide),
            hne _ _ (fun h => by have := congrArg (fun M : GL2F3 => M.1 0 0) h; change (1 : GL2F3).1 0 0 = glI.1 0 0 at this; revert this; decide),
            hne _ _ (fun h => by have := congrArg (fun M : GL2F3 => M.1 0 0) h; change (1 : GL2F3).1 0 0 = glJ.1 0 0 at this; revert this; decide),
            hne _ _ (fun h => by have := congrArg (fun M : GL2F3 => M.1 0 1) h; change (1 : GL2F3).1 0 1 = (glI * glJ).1 0 1 at this; revert this; decide)⟩
      have hle_univ := Finset.card_le_univ S
      rw [hS5, ← Nat.card_eq_fintype_card] at hle_univ; omega
    have hdvd8 : Nat.card C1 ∣ 8 := by
      have h := Subgroup.card_subgroup_dvd_card (C1.subgroupOf glQ8)
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, card_glQ8] at h
      exact h
    have hcard8 : Nat.card C1 = 8 := by
      rcases hdvd8 with ⟨k, hk⟩
      have hk_le : k ≤ 8 := by nlinarith
      interval_cases k <;> omega
    exact Subgroup.eq_of_le_of_card_ge hle (by rw [card_glQ8, hcard8])
  -- Step 4: `[⊤, ⊤] = glSL2`
  have hcomm0 : ⁅(⊤ : Subgroup GL2F3), ⊤⁆ = glSL2 := by
    let C0 : Subgroup GL2F3 := ⁅(⊤ : Subgroup GL2F3), ⊤⁆
    have hle : C0 ≤ glSL2 := by
      rw [Subgroup.commutator_le]
      intro x _ y _
      change (x * y * x⁻¹ * y⁻¹).det = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]
      calc x.det * y.det * x.det⁻¹ * y.det⁻¹
          = x.det * (y.det * x.det⁻¹) * y.det⁻¹ := by group
        _ = x.det * (x.det⁻¹ * y.det) * y.det⁻¹ := by rw [mul_comm y.det x.det⁻¹]
        _ = 1 := by group
    have hQ8_le_C0 : glQ8 ≤ C0 := by
      rw [← hcomm1]
      exact Subgroup.commutator_mono le_top le_top
    have hc_mem : glC ∈ C0 := by
      have hmul : glS * glC = glC * glC * glS := by ext r c; fin_cases r <;> fin_cases c <;> decide
      have heq : glS * glC * glS⁻¹ * glC⁻¹ = glC := by rw [hmul]; group
      rw [← heq]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top glS) (Subgroup.mem_top glC)
    have hgt8 : 8 < Nat.card C0 := by
      have h8 := Subgroup.card_le_of_le hQ8_le_C0
      rw [card_glQ8] at h8
      by_contra hle8
      have heq8 : Nat.card C0 = Nat.card glQ8 := by rw [card_glQ8]; omega
      have hC0_eq : glQ8 = C0 := Subgroup.eq_of_le_of_card_ge hQ8_le_C0 heq8.le
      have hcQ8 : glC ∈ glQ8 := hC0_eq.symm ▸ hc_mem
      have h4 : glC ^ 4 = 1 := hcQ8.2
      have h00 := congrArg (fun M : GL2F3 => M.1 1 0) h4
      revert h00; decide
    have hdvd24 : Nat.card C0 ∣ 24 := by
      have h := Subgroup.card_subgroup_dvd_card (C0.subgroupOf glSL2)
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, card_glSL2] at h
      exact h
    have h8dvd : 8 ∣ Nat.card C0 := by
      have h := Subgroup.card_subgroup_dvd_card (glQ8.subgroupOf C0)
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ8_le_C0).toEquiv, card_glQ8] at h
      exact h
    have hcard24 : Nat.card C0 = 24 := by
      rcases hdvd24 with ⟨k, hk⟩
      have hk_le : k ≤ 24 := by nlinarith
      interval_cases k <;> omega
    exact Subgroup.eq_of_le_of_card_ge hle (by rw [card_glSL2, hcard24])
  have h1 : derivedSeries GL2F3 1 = glSL2 := by
    rw [derivedSeries_succ, derivedSeries_zero]; exact hcomm0
  have h2 : derivedSeries GL2F3 2 = glQ8 := by
    rw [derivedSeries_succ, h1]; exact hcomm1
  have h3 : derivedSeries GL2F3 3 = glZ2 := by
    rw [derivedSeries_succ, h2]; exact hcomm2
  have h4 : derivedSeries GL2F3 4 = ⊥ := by
    rw [derivedSeries_succ, h3]; exact hcomm3
  exact ⟨h1, h2, h3, h4⟩

/-- The derived series of `TargetG144 = GL₂(𝔽₃) × C₃` has orders `144, 24, 8, 2, 1`,
proving derived length `4`. -/
theorem derivedSeries_card_TargetG144 :
    Nat.card (derivedSeries TargetG144 0) = 144 ∧
    Nat.card (derivedSeries TargetG144 1) = 24 ∧
    Nat.card (derivedSeries TargetG144 2) = 8 ∧
    Nat.card (derivedSeries TargetG144 3) = 2 ∧
    Nat.card (derivedSeries TargetG144 4) = 1 := by
  have hprod : ∀ n, derivedSeries TargetG144 n =
      (derivedSeries GL2F3 n).prod (derivedSeries (Multiplicative (ZMod 3)) n) := by
    intro n; induction n with
    | zero => simp [derivedSeries_zero, Subgroup.top_prod_top]
    | succ k ih =>
      rw [derivedSeries_succ, ih, derivedSeries_succ, derivedSeries_succ,
        Subgroup.commutator_prod_prod]
  have hc3 : ∀ k, derivedSeries (Multiplicative (ZMod 3)) (k + 1) = ⊥ := by
    intro k; induction k with
    | zero =>
      rw [derivedSeries_succ, derivedSeries_zero, eq_bot_iff, Subgroup.commutator_le]
      intro x _ y _; change x * y * x⁻¹ * y⁻¹ = 1; rw [mul_comm x y]; group
    | succ m ihm =>
      rw [derivedSeries_succ, ihm, Subgroup.commutator_bot_left]
  obtain ⟨h1, h2, h3, h4⟩ := derivedSeries_GL2F3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [derivedSeries_zero, Nat.card_congr Subgroup.topEquiv.toEquiv, card_TargetG144]
  · rw [hprod 1, h1, hc3 0, Nat.card_congr (Subgroup.prodEquiv glSL2 ⊥).toEquiv,
      Nat.card_prod, card_glSL2, Subgroup.card_bot, mul_one]
  · rw [hprod 2, h2, hc3 1, Nat.card_congr (Subgroup.prodEquiv glQ8 ⊥).toEquiv,
      Nat.card_prod, card_glQ8, Subgroup.card_bot, mul_one]
  · rw [hprod 3, h3, hc3 2, Nat.card_congr (Subgroup.prodEquiv glZ2 ⊥).toEquiv,
      Nat.card_prod, card_glZ2, Subgroup.card_bot, mul_one]
  · rw [hprod 4, h4, hc3 3, Nat.card_congr (Subgroup.prodEquiv ⊥ ⊥).toEquiv,
      Nat.card_prod, Subgroup.card_bot, Subgroup.card_bot]

/-! ### Part 2: Pure group-theoretic maximality for `d_K = -1147` -/

/-- Every nontrivial finite group of order at most `22` has nontrivial abelianization. -/
private lemma ab_nontrivial_of_card_le_22 {N : Type*} [Group N] [Finite N]
    (hgt : 1 < Nat.card N) (hle : Nat.card N ≤ 22) :
    1 < Nat.card (Abelianization N) := by
  -- Helper: if `N` has a proper normal subgroup `P` with `N ⧸ P` abelian, then `1 < |N^ab|`.
  have of_normal_ab : ∀ (P : Subgroup N) [P.Normal],
      1 < Nat.card (N ⧸ P) → (∀ a b : N ⧸ P, a * b = b * a) →
      1 < Nat.card (Abelianization N) := by
    intro P _ hq1 hqcomm
    letI : CommGroup (N ⧸ P) :=
      { (inferInstance : Group (N ⧸ P)) with mul_comm := hqcomm }
    have hdvd : Nat.card (QuotientGroup.mk' P).range ∣ Nat.card (Abelianization N) :=
      card_range_dvd_card_abelianization (QuotientGroup.mk' P)
    have hr : Nat.card (QuotientGroup.mk' P).range = Nat.card (N ⧸ P) := by
      rw [MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective P),
        Nat.card_congr Subgroup.topEquiv.toEquiv]
    rw [hr] at hdvd
    have hpos : 0 < Nat.card (Abelianization N) := Nat.card_pos
    have hle' := Nat.le_of_dvd hpos hdvd
    omega
  -- Helper: a prime-power group of order `p^k > 1` is solvable, so `1 < |N^ab|`.
  have of_prime_pow : ∀ (p : ℕ) [Fact (Nat.Prime p)], IsPGroup p N →
      1 < Nat.card (Abelianization N) := by
    intro p _ hP
    haveI : Group.IsNilpotent N := hP.isNilpotent
    haveI : IsSolvable N := inferInstance
    by_contra hle1
    have hpos : 0 < Nat.card (Abelianization N) := Nat.card_pos
    have hab1 : Nat.card (Abelianization N) = 1 := by omega
    have htop : (⊤ : Subgroup N) = ⁅(⊤ : Subgroup N), ⊤⁆ := by
      have hq1 : Nat.card (N ⧸ commutator N) = 1 := by
        simpa [Abelianization] using hab1
      have hidx : (commutator N).index = 1 := by
        rw [← card_quotient_eq_index]; exact hq1
      exact (Subgroup.index_eq_one.mp hidx).symm
    have hder : ∀ k, derivedSeries N k = ⊤ := by
      intro k; induction k with
      | zero => exact derivedSeries_zero N
      | succ m ih => rw [derivedSeries_succ, ih]; exact htop.symm
    obtain ⟨n, hn⟩ := IsSolvable.solvable (G := N)
    rw [hder n] at hn
    have hcard1 : Nat.card N = 1 := by
      rw [← Nat.card_congr Subgroup.topEquiv.toEquiv, hn, Subgroup.card_bot]
    omega
  -- Helper: if `|N| = p * q` with `p < q` primes, then `P_q ⊴ N` and `N / P_q` has order `p`.
  have of_pq : ∀ (p q : ℕ) [Fact (Nat.Prime p)] [Fact (Nat.Prime q)],
      p < q → Nat.card N = p * q → 1 < Nat.card (Abelianization N) := by
    intro p q hp hq hpq hcard
    haveI : Fintype N := Fintype.ofFinite N
    have hsylow_card : ∀ S : Sylow q N, Nat.card S.toSubgroup = q := by
      intro S
      have h := S.card_eq_multiplicity
      rw [hcard] at h
      have hndvd : ¬ q ∣ p := fun h' => by
        have := Nat.le_of_dvd hp.out.pos h'; omega
      have hfac : (p * q).factorization q = 1 := by
        rw [Nat.factorization_mul hp.out.ne_zero hq.out.ne_zero, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add, hq.out.factorization_self]
      simpa [hfac] using h
    have hnq_dvd : Nat.card (Sylow q N) ∣ p := by
      have h1 := Sylow.card_dvd_index (default : Sylow q N)
      have hidx : (default : Sylow q N).toSubgroup.index = p := by
        have hm := Subgroup.card_mul_index (default : Sylow q N).toSubgroup
        rw [hsylow_card, hcard] at hm
        exact Nat.eq_of_mul_eq_mul_left hq.out.pos (by linarith)
      rwa [hidx] at h1
    have hnq_mod : Nat.card (Sylow q N) ≡ 1 [MOD q] := card_sylow_modEq_one q N
    have hnq1 : Nat.card (Sylow q N) = 1 := by
      have hle_p : Nat.card (Sylow q N) ≤ p := Nat.le_of_dvd hp.out.pos hnq_dvd
      have hpos : 0 < Nat.card (Sylow q N) := Nat.card_pos
      rw [Nat.ModEq] at hnq_mod
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hq.out.one_lt] at hnq_mod
      exact hnq_mod
    haveI : Subsingleton (Sylow q N) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    let S : Sylow q N := default
    haveI : S.toSubgroup.Normal := Sylow.normal_of_subsingleton S
    have hq_card : Nat.card (N ⧸ S.toSubgroup) = p := by
      have hm := Subgroup.card_mul_index S.toSubgroup
      rw [hsylow_card S, hcard, ← card_quotient_eq_index] at hm
      exact Nat.eq_of_mul_eq_mul_left hq.out.pos (by linarith)
    haveI : IsCyclic (N ⧸ S.toSubgroup) := isCyclic_of_prime_card hq_card
    refine of_normal_ab S.toSubgroup (by rw [hq_card]; exact hp.out.one_lt) ?_
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := N ⧸ S.toSubgroup)
    intro a b; obtain ⟨m, rfl⟩ := hg a; obtain ⟨n, rfl⟩ := hg b
    rw [← zpow_add, add_comm, zpow_add]
  -- Case split on `Nat.card N ∈ {2..22}`
  generalize hk : Nat.card N = k at hgt hle
  interval_cases k
  · -- 2
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact of_prime_pow 2 (IsPGroup.of_card (show Nat.card N = 2 ^ 1 by omega))
  · -- 3
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact of_prime_pow 3 (IsPGroup.of_card (show Nat.card N = 3 ^ 1 by omega))
  · -- 4
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact of_prime_pow 2 (IsPGroup.of_card (show Nat.card N = 2 ^ 2 by omega))
  · -- 5
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact of_prime_pow 5 (IsPGroup.of_card (show Nat.card N = 5 ^ 1 by omega))
  · -- 6 = 2 * 3
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact of_pq 2 3 (by decide) hk
  · -- 7
    haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact of_prime_pow 7 (IsPGroup.of_card (show Nat.card N = 7 ^ 1 by omega))
  · -- 8
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact of_prime_pow 2 (IsPGroup.of_card (show Nat.card N = 2 ^ 3 by omega))
  · -- 9
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact of_prime_pow 3 (IsPGroup.of_card (show Nat.card N = 3 ^ 2 by omega))
  · -- 10 = 2 * 5
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact of_pq 2 5 (by decide) hk
  · -- 11
    haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact of_prime_pow 11 (IsPGroup.of_card (show Nat.card N = 11 ^ 1 by omega))
  · -- 12 = 4 * 3: either n_3 = 1 (normal P_3, quotient order 4 abelian) or n_3 = 4 (unique P_2, quotient order 3)
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    haveI : Fintype N := Fintype.ofFinite N
    haveI : DecidableEq N := Classical.decEq N
    have h3_card : ∀ S : Sylow 3 N, Nat.card S.toSubgroup = 3 := by
      intro S
      have h := S.card_eq_multiplicity
      rw [hk] at h
      have hf : (12 : ℕ).factorization 3 = 1 := by
        rw [show (12 : ℕ) = 2 ^ 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), smul_zero, zero_add,
          Nat.Prime.factorization_self (by decide)]
      simpa [hf] using h
    have h2_card : ∀ S : Sylow 2 N, Nat.card S.toSubgroup = 4 := by
      intro S
      have h := S.card_eq_multiplicity
      rw [hk] at h
      have hf : (12 : ℕ).factorization 2 = 2 := by
        rw [show (12 : ℕ) = 2 ^ 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
          Nat.Prime.factorization_self (by decide), smul_eq_mul, mul_one,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), add_zero]
      simpa [hf] using h
    have hn3_dvd : Nat.card (Sylow 3 N) ∣ 4 := by
      have h1 := Sylow.card_dvd_index (default : Sylow 3 N)
      have hidx : (default : Sylow 3 N).toSubgroup.index = 4 := by
        have hm := Subgroup.card_mul_index (default : Sylow 3 N).toSubgroup
        rw [h3_card, hk] at hm; omega
      rwa [hidx] at h1
    have hn3_mod : Nat.card (Sylow 3 N) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 N
    have hn3_cases : Nat.card (Sylow 3 N) = 1 ∨ Nat.card (Sylow 3 N) = 4 := by
      have hle4 : Nat.card (Sylow 3 N) ≤ 4 := Nat.le_of_dvd (by decide) hn3_dvd
      have hpos : 0 < Nat.card (Sylow 3 N) := Nat.card_pos
      rw [Nat.ModEq] at hn3_mod
      interval_cases h : Nat.card (Sylow 3 N) <;> simp_all
    rcases hn3_cases with hn3_1 | hn3_4
    · haveI : Subsingleton (Sylow 3 N) := Finite.card_le_one_iff_subsingleton.mp (by omega)
      let S : Sylow 3 N := default
      haveI : S.toSubgroup.Normal := Sylow.normal_of_subsingleton S
      have hq4 : Nat.card (N ⧸ S.toSubgroup) = 4 := by
        have hm := Subgroup.card_mul_index S.toSubgroup
        rw [h3_card S, hk, ← card_quotient_eq_index] at hm; omega
      exact of_normal_ab S.toSubgroup (by omega)
        (mul_comm_of_card_eq_prime_sq (p := 2) (by decide) (by simpa using hq4))
    · -- `n_3 = 4`: the 4 Sylow 3-subgroups contribute 8 elements of order 3, leaving ≤ 4 elements for Sylow 2-subgroups, so `n_2 = 1`.
      have hn2_1 : Nat.card (Sylow 2 N) = 1 := by
        classical
        by_contra hne1
        have hn2_pos : 0 < Nat.card (Sylow 2 N) := Nat.card_pos
        haveI : Nontrivial (Sylow 2 N) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨P1, P2, hPne⟩ := exists_pair_ne (Sylow 2 N)
        have hP12_gt4 : 4 < (P1.toSubgroup.carrier.toFinset ∪ P2.toSubgroup.carrier.toFinset).card := by
          have h1 : P1.toSubgroup.carrier.toFinset.card = 4 := by
            rw [Set.toFinset_card]
            exact (Nat.card_eq_fintype_card (α := P1.toSubgroup)).symm.trans (h2_card P1)
          have hnot : ¬ (P2.toSubgroup.carrier.toFinset ⊆ P1.toSubgroup.carrier.toFinset) := by
            intro hsub
            apply hPne; apply Sylow.ext; ext x
            have hle_sub : P2.toSubgroup ≤ P1.toSubgroup := fun y hy =>
              Set.mem_toFinset.mp (hsub (Set.mem_toFinset.mpr hy))
            have heq := Subgroup.eq_of_le_of_card_ge hle_sub (by rw [h2_card P1, h2_card P2])
            rw [heq]
          obtain ⟨x, hx2, hx1⟩ := Finset.not_subset.mp hnot
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_union_left (s₁ := P1.toSubgroup.carrier.toFinset)
              (s₂ := P2.toSubgroup.carrier.toFinset),
             fun heq => hx1 (heq ▸ Finset.mem_union_right _ hx2)⟩)
          omega
        haveI : Fintype (Sylow 3 N) := Fintype.ofFinite _
        let U3 : Finset N := Finset.univ.biUnion (fun S : Sylow 3 N =>
          S.toSubgroup.carrier.toFinset.erase 1)
        have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Sylow 3 N))
            (fun S : Sylow 3 N => S.toSubgroup.carrier.toFinset.erase 1) := by
          intro S1 _ S2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have hx_ne1 : x ≠ 1 := (Finset.mem_erase.mp hx1).1
          have hxS1 : x ∈ S1.toSubgroup := Set.mem_toFinset.mp (Finset.mem_erase.mp hx1).2
          have hxS2 : x ∈ S2.toSubgroup := Set.mem_toFinset.mp (Finset.mem_erase.mp hx2).2
          have hinf : Nat.card ↥(S1.toSubgroup ⊓ S2.toSubgroup) ∣ 3 := by
            have := Subgroup.card_subgroup_dvd_card ((S1.toSubgroup ⊓ S2.toSubgroup).subgroupOf S1.toSubgroup)
            rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv, h3_card S1] at this
            exact this
          have hgt1 : 1 < Nat.card ↥(S1.toSubgroup ⊓ S2.toSubgroup) := by
            haveI : Nontrivial ↥(S1.toSubgroup ⊓ S2.toSubgroup) :=
              ⟨⟨⟨x, hxS1, hxS2⟩, 1, fun h => hx_ne1 (congrArg Subtype.val h)⟩⟩
            exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
          have h3 : Nat.card ↥(S1.toSubgroup ⊓ S2.toSubgroup) = 3 := by
            rcases hinf with ⟨m, hm⟩; have : m ≤ 3 := by nlinarith
            interval_cases m <;> omega
          have hle1 : S1.toSubgroup ⊓ S2.toSubgroup = S1.toSubgroup :=
            Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h3, h3_card S1])
          have hle2 : S1.toSubgroup ⊓ S2.toSubgroup = S2.toSubgroup :=
            Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h3, h3_card S2])
          exact hne (Sylow.ext (hle1.symm.trans hle2))
        have hU3_card : U3.card = 8 := by
          rw [Finset.card_biUnion hdisj]
          have hsum : ∀ S ∈ (Finset.univ : Finset (Sylow 3 N)),
              (S.toSubgroup.carrier.toFinset.erase 1).card = 2 := by
            intro S _
            have h1mem : (1 : N) ∈ S.toSubgroup.carrier.toFinset :=
              Set.mem_toFinset.mpr (one_mem S.toSubgroup)
            rw [Finset.card_erase_of_mem h1mem, Set.toFinset_card]
            have h3S : Fintype.card S.toSubgroup = 3 :=
              (Nat.card_eq_fintype_card (α := S.toSubgroup)).symm.trans (h3_card S)
            have h3c : Fintype.card S.toSubgroup.carrier = 3 := h3S
            omega
          rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
          rw [← Nat.card_eq_fintype_card, hn3_4]
        have hdisj23 : Disjoint (P1.toSubgroup.carrier.toFinset ∪ P2.toSubgroup.carrier.toFinset) U3 := by
          rw [Finset.disjoint_left]
          intro x hx2 hx3
          obtain ⟨S, _, hxS⟩ := Finset.mem_biUnion.mp hx3
          have hx_ne1 : x ≠ 1 := (Finset.mem_erase.mp hxS).1
          have hord3 : orderOf x = 3 := by
            have hdvd : orderOf x ∣ 3 := by
              have h := orderOf_dvd_card (x := (⟨x, Set.mem_toFinset.mp (Finset.mem_erase.mp hxS).2⟩ : S.toSubgroup))
              rw [← Nat.card_eq_fintype_card, h3_card S, Subgroup.orderOf_mk] at h; exact h
            have hne1' : orderOf x ≠ 1 := fun h => hx_ne1 (orderOf_eq_one_iff.mp h)
            have hpos_x : 0 < orderOf x := orderOf_pos x
            rcases hdvd with ⟨m, hm⟩; have : m ≤ 3 := by nlinarith
            interval_cases m <;> omega
          have hord4 : orderOf x ∣ 4 := by
            rcases Finset.mem_union.mp hx2 with hxP | hxP
            · have h := orderOf_dvd_card (x := (⟨x, Set.mem_toFinset.mp hxP⟩ : P1.toSubgroup))
              rw [← Nat.card_eq_fintype_card, h2_card P1, Subgroup.orderOf_mk] at h; exact h
            · have h := orderOf_dvd_card (x := (⟨x, Set.mem_toFinset.mp hxP⟩ : P2.toSubgroup))
              rw [← Nat.card_eq_fintype_card, h2_card P2, Subgroup.orderOf_mk] at h; exact h
          rw [hord3] at hord4; revert hord4; decide
        have hle12 := Finset.card_le_univ ((P1.toSubgroup.carrier.toFinset ∪ P2.toSubgroup.carrier.toFinset) ∪ U3)
        rw [Finset.card_union_of_disjoint hdisj23, hU3_card, ← Nat.card_eq_fintype_card, hk] at hle12
        omega
      haveI : Subsingleton (Sylow 2 N) := Finite.card_le_one_iff_subsingleton.mp (by omega)
      let S : Sylow 2 N := default
      haveI : S.toSubgroup.Normal := Sylow.normal_of_subsingleton S
      have hq3 : Nat.card (N ⧸ S.toSubgroup) = 3 := by
        have hm := Subgroup.card_mul_index S.toSubgroup
        rw [h2_card S, hk, ← card_quotient_eq_index] at hm; omega
      haveI : IsCyclic (N ⧸ S.toSubgroup) := isCyclic_of_prime_card hq3
      refine of_normal_ab S.toSubgroup (by omega) ?_
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := N ⧸ S.toSubgroup)
      intro a b; obtain ⟨m, rfl⟩ := hg a; obtain ⟨n, rfl⟩ := hg b
      rw [← zpow_add, add_comm, zpow_add]
  · -- 13
    haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
    exact of_prime_pow 13 (IsPGroup.of_card (show Nat.card N = 13 ^ 1 by omega))
  · -- 14 = 2 * 7
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact of_pq 2 7 (by decide) hk
  · -- 15 = 3 * 5
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact of_pq 3 5 (by decide) hk
  · -- 16
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact of_prime_pow 2 (IsPGroup.of_card (show Nat.card N = 2 ^ 4 by omega))
  · -- 17
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    exact of_prime_pow 17 (IsPGroup.of_card (show Nat.card N = 17 ^ 1 by omega))
  · -- 18 = 2 * 9: Sylow 3-subgroup has index 2, hence normal!
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    haveI : Fintype N := Fintype.ofFinite N
    let S : Sylow 3 N := default
    have h9 : Nat.card S.toSubgroup = 9 := by
      have h := S.card_eq_multiplicity
      rw [hk] at h
      have hf : (18 : ℕ).factorization 3 = 2 := by
        rw [show (18 : ℕ) = 2 * 3 ^ 2 by decide, Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add,
          Nat.Prime.factorization_self (by decide), smul_eq_mul, mul_one]
      simpa [hf] using h
    have hidx2 : S.toSubgroup.index = 2 := by
      have hm := Subgroup.card_mul_index S.toSubgroup
      rw [h9, hk] at hm; omega
    haveI : S.toSubgroup.Normal := Subgroup.normal_of_index_eq_two hidx2
    have hq2 : Nat.card (N ⧸ S.toSubgroup) = 2 := by
      rw [card_quotient_eq_index, hidx2]
    haveI : IsCyclic (N ⧸ S.toSubgroup) := isCyclic_of_prime_card hq2
    refine of_normal_ab S.toSubgroup (by omega) ?_
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := N ⧸ S.toSubgroup)
    intro a b; obtain ⟨m, rfl⟩ := hg a; obtain ⟨n, rfl⟩ := hg b
    rw [← zpow_add, add_comm, zpow_add]
  · -- 19
    haveI : Fact (Nat.Prime 19) := ⟨by decide⟩
    exact of_prime_pow 19 (IsPGroup.of_card (show Nat.card N = 19 ^ 1 by omega))
  · -- 20 = 4 * 5: unique Sylow 5-subgroup, quotient order 4 abelian!
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    haveI : Fintype N := Fintype.ofFinite N
    have h5 : ∀ S : Sylow 5 N, Nat.card S.toSubgroup = 5 := by
      intro S
      have h := S.card_eq_multiplicity
      rw [hk] at h
      have hf : (20 : ℕ).factorization 5 = 1 := by
        rw [show (20 : ℕ) = 2 ^ 2 * 5 by decide, Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2), smul_zero, zero_add,
          Nat.Prime.factorization_self (by decide)]
      simpa [hf] using h
    have hn5_dvd : Nat.card (Sylow 5 N) ∣ 4 := by
      have h1 := Sylow.card_dvd_index (default : Sylow 5 N)
      have hidx : (default : Sylow 5 N).toSubgroup.index = 4 := by
        have hm := Subgroup.card_mul_index (default : Sylow 5 N).toSubgroup
        rw [h5, hk] at hm; omega
      rwa [hidx] at h1
    have hn5_mod : Nat.card (Sylow 5 N) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 N
    have hn5_1 : Nat.card (Sylow 5 N) = 1 := by
      have hle4 : Nat.card (Sylow 5 N) ≤ 4 := Nat.le_of_dvd (by decide) hn5_dvd
      have hpos : 0 < Nat.card (Sylow 5 N) := Nat.card_pos
      rw [Nat.ModEq] at hn5_mod
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide)] at hn5_mod
      exact hn5_mod
    haveI : Subsingleton (Sylow 5 N) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    let S : Sylow 5 N := default
    haveI : S.toSubgroup.Normal := Sylow.normal_of_subsingleton S
    have hq4 : Nat.card (N ⧸ S.toSubgroup) = 4 := by
      have hm := Subgroup.card_mul_index S.toSubgroup
      rw [h5 S, hk, ← card_quotient_eq_index] at hm; omega
    exact of_normal_ab S.toSubgroup (by omega)
      (mul_comm_of_card_eq_prime_sq (p := 2) (by decide) (by simpa using hq4))
  · -- 21 = 3 * 7
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact of_pq 3 7 (by decide) hk
  · -- 22 = 2 * 11
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact of_pq 2 11 (by decide) hk

/-- A finite `3`-group with cyclic abelianization of order `3` has order `3`. -/
private lemma card_three_of_ab_three {Q : Type*} [Group Q] [Finite Q]
    (h3 : IsPGroup 3 Q) (hab : Nat.card (Abelianization Q) ∣ 3) (hgt : 1 < Nat.card Q) :
    Nat.card Q = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hQ_cyclic : IsCyclic Q := by
    -- A finite `p`-group with cyclic abelianization is cyclic (Burnside basis / Frattini).
    have hcomm_ab : IsCyclic (Abelianization Q) := by
      rcases hab with ⟨m, hm⟩
      have hpos : 0 < Nat.card (Abelianization Q) := Nat.card_pos
      have hle : Nat.card (Abelianization Q) ≤ 3 := Nat.le_of_dvd (by decide) ⟨m, hm⟩
      interval_cases h : Nat.card (Abelianization Q)
      · haveI : Subsingleton (Abelianization Q) := Finite.card_le_one_iff_subsingleton.mp (by omega)
        exact isCyclic_of_subsingleton
      · omega
      · exact isCyclic_of_prime_card h
    -- If `Q` were non-abelian, quotienting by a maximal subgroup of `[Q, Q]` gives a finite `3`-group
    -- with central commutator of order 3 and cyclic quotient, hence abelian, contradiction.
    by_cases hcomm_bot : commutator Q = ⊥
    · -- `Q` is abelian, so `Q ≃* Abelianization Q` is cyclic!
      let e : Q ≃* Abelianization Q :=
        (QuotientGroup.quotientBot.symm).trans (QuotientGroup.quotientMulEquivOfEq hcomm_bot.symm)
      exact isCyclic_of_surjective e.symm e.symm.surjective
    · exfalso
      -- `[Q, Q]` is a nontrivial normal subgroup of the finite 3-group `Q`.
      -- By `IsPGroup`, `[Q, Q]` has a subgroup `M` normal in `Q` of index 3 in `[Q, Q]`!
      -- Even simpler: let `K = commutator Q` (nontrivial finite 3-group).
      -- `Q / K` is cyclic of order dividing 3, so `Q / K` is generated by one element `g K`.
      -- Wait: `Q` is nilpotent (`IsPGroup.isNilpotent`), so `K < Q` and if `Q / K` is cyclic,
      -- `Q / [K, Q]` has central `K / [K, Q]` and cyclic quotient `Q / K`, hence `Q / [K, Q]` is abelian!
      -- Thus `K = [Q, Q] ≤ [K, Q]`, contradicting nilpotency of `Q` (`K ≠ ⊥ → [K, Q] < K`)!
      haveI : Group.IsNilpotent Q := h3.isNilpotent
      -- Actually `Q ⧸ ⁅commutator Q, ⊤⁆` is abelian because `commutator Q / ⁅commutator Q, ⊤⁆` is central
      -- and the quotient by it is `Q / commutator Q = Abelianization Q` which is cyclic!
      let L : Subgroup Q := ⁅commutator Q, ⊤⁆
      haveI : L.Normal := Subgroup.commutator_normal (commutator Q) ⊤
      have hL_le : L ≤ commutator Q := Subgroup.commutator_le.mpr fun a ha b _ => by
        change a * b * a⁻¹ * b⁻¹ ∈ commutator Q
        have : a * b * a⁻¹ * b⁻¹ = a * (b * a⁻¹ * b⁻¹) := by group
        rw [this]; exact mul_mem ha (Subgroup.Normal.conj_mem inferInstance a⁻¹ (inv_mem ha) b)
      have hQ_ab : ∀ x y : Q ⧸ L, x * y = y * x := by
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Abelianization Q)
        obtain ⟨g0, rfl⟩ := QuotientGroup.mk_surjective (s := commutator Q) g
        intro x y
        obtain ⟨x0, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨y0, rfl⟩ := QuotientGroup.mk_surjective y
        obtain ⟨m, hm⟩ := hg (Abelianization.of x0)
        obtain ⟨n, hn⟩ := hg (Abelianization.of y0)
        have hm' : Abelianization.of g0 ^ m = Abelianization.of x0 := hm
        have hn' : Abelianization.of g0 ^ n = Abelianization.of y0 := hn
        have hxK : g0 ^ (-m) * x0 ∈ commutator Q := by
          rw [← QuotientGroup.eq_one_iff]
          change Abelianization.of (g0 ^ (-m) * x0) = 1
          rw [map_mul, map_zpow, ← hm', ← zpow_add, neg_add_cancel, zpow_zero]
        have hyK : g0 ^ (-n) * y0 ∈ commutator Q := by
          rw [← QuotientGroup.eq_one_iff]
          change Abelianization.of (g0 ^ (-n) * y0) = 1
          rw [map_mul, map_zpow, ← hn', ← zpow_add, neg_add_cancel, zpow_zero]
        have hcent : ∀ k ∈ commutator Q, ∀ q : Q,
            (QuotientGroup.mk k : Q ⧸ L) * QuotientGroup.mk q =
            QuotientGroup.mk q * QuotientGroup.mk k := by
          intro k hk q
          have hmem : k * q * k⁻¹ * q⁻¹ ∈ L := Subgroup.commutator_mem_commutator hk (Subgroup.mem_top q)
          have h1 : (QuotientGroup.mk (k * q * k⁻¹ * q⁻¹) : Q ⧸ L) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr hmem
          simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
          exact eq_of_mul_inv_eq_one (by simpa [mul_assoc] using h1)
        have hxeq : (QuotientGroup.mk x0 : Q ⧸ L) =
            QuotientGroup.mk (g0 ^ m) * QuotientGroup.mk (g0 ^ (-m) * x0) := by
          rw [← QuotientGroup.mk_mul, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
        have hyeq : (QuotientGroup.mk y0 : Q ⧸ L) =
            QuotientGroup.mk (g0 ^ n) * QuotientGroup.mk (g0 ^ (-n) * y0) := by
          rw [← QuotientGroup.mk_mul, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
        rw [hxeq, hyeq]
        have hc1 := hcent _ hxK (g0 ^ n)
        have hc2 := hcent _ hyK (g0 ^ m)
        have hc3 := hcent _ hxK (g0 ^ (-n) * y0)
        have hpow : (QuotientGroup.mk (g0 ^ m) : Q ⧸ L) * QuotientGroup.mk (g0 ^ n) =
            QuotientGroup.mk (g0 ^ n) * QuotientGroup.mk (g0 ^ m) := by
          rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← zpow_add, add_comm, zpow_add]
        calc (QuotientGroup.mk (g0 ^ m) : Q ⧸ L) * QuotientGroup.mk (g0 ^ (-m) * x0) *
              (QuotientGroup.mk (g0 ^ n) * QuotientGroup.mk (g0 ^ (-n) * y0))
            = QuotientGroup.mk (g0 ^ m) * (QuotientGroup.mk (g0 ^ (-m) * x0) * QuotientGroup.mk (g0 ^ n)) *
              QuotientGroup.mk (g0 ^ (-n) * y0) := by group
          _ = QuotientGroup.mk (g0 ^ m) * (QuotientGroup.mk (g0 ^ n) * QuotientGroup.mk (g0 ^ (-m) * x0)) *
              QuotientGroup.mk (g0 ^ (-n) * y0) := by rw [hc1]
          _ = (QuotientGroup.mk (g0 ^ m) * QuotientGroup.mk (g0 ^ n)) *
              (QuotientGroup.mk (g0 ^ (-m) * x0) * QuotientGroup.mk (g0 ^ (-n) * y0)) := by group
          _ = (QuotientGroup.mk (g0 ^ n) * QuotientGroup.mk (g0 ^ m)) *
              (QuotientGroup.mk (g0 ^ (-n) * y0) * QuotientGroup.mk (g0 ^ (-m) * x0)) := by rw [hpow, hc3]
          _ = QuotientGroup.mk (g0 ^ n) * (QuotientGroup.mk (g0 ^ m) * QuotientGroup.mk (g0 ^ (-n) * y0)) *
              QuotientGroup.mk (g0 ^ (-m) * x0) := by group
          _ = QuotientGroup.mk (g0 ^ n) * (QuotientGroup.mk (g0 ^ (-n) * y0) * QuotientGroup.mk (g0 ^ m)) *
              QuotientGroup.mk (g0 ^ (-m) * x0) := by rw [hc2]
          _ = QuotientGroup.mk (g0 ^ n) * QuotientGroup.mk (g0 ^ (-n) * y0) *
              (QuotientGroup.mk (g0 ^ m) * QuotientGroup.mk (g0 ^ (-m) * x0)) := by group
      have hK_le_L : commutator Q ≤ L := by
        rw [commutator_eq_closure, Subgroup.closure_le]
        rintro _ ⟨x, y, rfl⟩
        change x * y * x⁻¹ * y⁻¹ ∈ L
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
          QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv,
          hQ_ab (QuotientGroup.mk x) (QuotientGroup.mk y)]
        group
      have hKL : commutator Q = L := le_antisymm hK_le_L hL_le
      -- By nilpotency (`IsPGroup.isNilpotent`), `Subgroup.lowerCentralSeries` reaches `⊥` while `⁅commutator Q, ⊤⁆ = commutator Q`!
      have hlcs : ∀ k, Subgroup.lowerCentralSeries (⊤ : Subgroup Q) (k + 1) = commutator Q := by
        intro k; induction k with
        | zero =>
          rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]; rfl
        | succ m ih =>
          rw [Subgroup.lowerCentralSeries_succ, ih]; exact hKL.symm
      obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent Q)
      cases n with
      | zero =>
        rw [Subgroup.lowerCentralSeries_zero] at hn
        have h1 : Nat.card Q = 1 := by
          rw [← Nat.card_congr Subgroup.topEquiv.toEquiv, hn, Subgroup.card_bot]
        omega
      | succ m =>
        rw [hlcs m] at hn; exact hcomm_bot hn
  -- Since `Q` is cyclic (hence abelian), `Nat.card Q = Nat.card (Abelianization Q) ∣ 3`.
  have hQ_ab : ∀ x y : Q, x * y = y * x := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Q)
    intro x y; obtain ⟨m, rfl⟩ := hg x; obtain ⟨n, rfl⟩ := hg y
    rw [← zpow_add, add_comm, zpow_add]
  have hcomm_bot : commutator Q = ⊥ := by
    rw [eq_bot_iff, commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩; change x * y * x⁻¹ * y⁻¹ = 1; rw [hQ_ab x y]; group
  let e : Q ≃* Abelianization Q :=
    (QuotientGroup.quotientBot.symm).trans (QuotientGroup.quotientMulEquivOfEq hcomm_bot.symm)
  rw [Nat.card_congr e.toEquiv] at hgt ⊢
  have hle3 := Nat.le_of_dvd (by decide) hab
  rcases hab with ⟨m, hm⟩
  interval_cases h : Nat.card (Abelianization Q) <;> omega

/-- Explicit computable inverse of a `2×2` matrix over `ZMod 3` with nonzero determinant. -/
private def mat2Inv (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  let d := M 0 0 * M 1 1 - M 0 1 * M 1 0
  !![d * M 1 1, -d * M 0 1; -d * M 1 0, d * M 0 0]

private lemma mat2Inv_eq (g : GL2F3) : (g⁻¹).1 = mat2Inv g.1 := by
  have hmul : g.1 * mat2Inv g.1 = 1 := by
    have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 ≠ 0 := by
      rw [← Matrix.det_fin_two]; exact g.det.ne_zero
    have hcheck : ∀ a b c d : ZMod 3, a * d - b * c ≠ 0 →
        (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) (ZMod 3)) * mat2Inv !![a, b; c, d] = 1 := by
      decide
    have hmat : g.1 = !![g.1 0 0, g.1 0 1; g.1 1 0, g.1 1 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hmat]; exact hcheck _ _ _ _ hd
  have h2 : (g⁻¹).1 * (g.1 * mat2Inv g.1) = (g⁻¹).1 * 1 := congrArg ((g⁻¹).1 * ·) hmul
  rw [← Matrix.mul_assoc, show (g⁻¹).1 * g.1 = 1 by
    simp, Matrix.one_mul, Matrix.mul_one] at h2
  exact h2.symm

private def isQ8nBool (Y : Matrix (Fin 2) (Fin 2) (ZMod 3)) : Bool :=
  decide (Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0 = 1) && decide (Y ^ 4 = 1) &&
  decide (Y ≠ 1) && decide (Y ≠ !![2, 0; 0, 2])

private abbrev isQ8nMat (Y : Matrix (Fin 2) (Fin 2) (ZMod 3)) : Prop :=
  Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0 = 1 ∧ Y ^ 4 = 1 ∧ Y ≠ 1 ∧ Y ≠ !![2, 0; 0, 2]

private lemma isQ8nMat_of_bool {Y : Matrix (Fin 2) (Fin 2) (ZMod 3)} (h : isQ8nBool Y = true) :
    isQ8nMat Y := by
  simp only [isQ8nBool, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- Every normal subgroup `K ⊴ GL₂(𝔽₃)` with `48 / |K| ∉ {24, 48}` contains `glQ8`. -/
private lemma glQ8_le_of_normal_index_not_24_48 (K : Subgroup GL2F3) [K.Normal]
    (h24 : K.index ≠ 24) (h48 : K.index ≠ 48) : glQ8 ≤ K := by
  have hm := Subgroup.card_mul_index K
  rw [Nat.card_eq_fintype_card (α := GL2F3), card_GL2F3] at hm
  -- Helper: if `glI ∈ K`, then `glQ8 ≤ K`.
  have hQ8_of_glI : glI ∈ K → glQ8 ≤ K := by
    intro hiK
    have hjK : glJ ∈ K := by
      have hconj : glC * glI * glC⁻¹ = glJ := by
        have : glC * glI = glJ * glC := by ext r c; fin_cases r <;> fin_cases c <;> decide
        rw [this]; group
      rw [← hconj]; exact Subgroup.Normal.conj_mem ‹K.Normal› glI hiK glC
    have hijK : glI * glJ ∈ K := mul_mem hiK hjK
    have hzK : negI_GL2 ∈ K := by
      have : glI * glI = negI_GL2 := by ext r c; fin_cases r <;> fin_cases c <;> decide
      rw [← this]; exact mul_mem hiK hiK
    -- Count 5 distinct elements in `glQ8 ⊓ K` (which divides 8, hence equals 8).
    have hgt4 : 4 < Nat.card ↥(glQ8 ⊓ K) := by
      haveI : Fintype ↥(glQ8 ⊓ K) := Fintype.ofFinite _
      have hiQ8 : glI ∈ glQ8 := ⟨by ext; decide, by ext r c; fin_cases r <;> fin_cases c <;> decide⟩
      have hjQ8 : glJ ∈ glQ8 := ⟨by ext; decide, by ext r c; fin_cases r <;> fin_cases c <;> decide⟩
      have hzQ8 : negI_GL2 ∈ glQ8 := ⟨negI_GL2_det, by ext r c; fin_cases r <;> fin_cases c <;> decide⟩
      let e1 : ↥(glQ8 ⊓ K) := 1
      let e2 : ↥(glQ8 ⊓ K) := ⟨negI_GL2, hzQ8, hzK⟩
      let e3 : ↥(glQ8 ⊓ K) := ⟨glI, hiQ8, hiK⟩
      let e4 : ↥(glQ8 ⊓ K) := ⟨glJ, hjQ8, hjK⟩
      let e5 : ↥(glQ8 ⊓ K) := ⟨glI * glJ, mul_mem hiQ8 hjQ8, hijK⟩
      let S : Finset ↥(glQ8 ⊓ K) := {e1, e2, e3, e4, e5}
      have hne : ∀ a b : ↥(glQ8 ⊓ K), a.1 ≠ b.1 → a ≠ b :=
        fun a b hab h => hab (congrArg Subtype.val h)
      have hS5 : S.card = 5 := by
        simp only [S]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton]
          exact hne _ _ (fun h => by have := congrArg (fun M : GL2F3 => M.1 0 0) h; change glJ.1 0 0 = (glI * glJ).1 0 0 at this; revert this; decide)
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne _ _ (fun h => by have := congrArg (fun M : GL2F3 => M.1 0 0) h; change glI.1 0 0 = glJ.1 0 0 at this; revert this; decide),
            hne _ _ (fun h => by have := congrArg (fun M : GL2F3 => M.1 0 0) h; change glI.1 0 0 = (glI * glJ).1 0 0 at this; revert this; decide)⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne _ _ (fun h => by have := congrArg (fun M : GL2F3 => M.1 0 0) h; change negI_GL2.1 0 0 = glI.1 0 0 at this; revert this; decide),
            hne _ _ (fun h => by have := congrArg (fun M : GL2F3 => M.1 0 1) h; change negI_GL2.1 0 1 = glJ.1 0 1 at this; revert this; decide),
            hne _ _ (fun h => by have := congrArg (fun M : GL2F3 => M.1 0 0) h; change negI_GL2.1 0 0 = (glI * glJ).1 0 0 at this; revert this; decide)⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne _ _ (fun h => by have := congrArg (fun M : GL2F3 => M.1 0 0) h; change (1 : GL2F3).1 0 0 = negI_GL2.1 0 0 at this; revert this; decide),
            hne _ _ (fun h => by have := congrArg (fun M : GL2F3 => M.1 0 0) h; change (1 : GL2F3).1 0 0 = glI.1 0 0 at this; revert this; decide),
            hne _ _ (fun h => by have := congrArg (fun M : GL2F3 => M.1 0 0) h; change (1 : GL2F3).1 0 0 = glJ.1 0 0 at this; revert this; decide),
            hne _ _ (fun h => by have := congrArg (fun M : GL2F3 => M.1 0 1) h; change (1 : GL2F3).1 0 1 = (glI * glJ).1 0 1 at this; revert this; decide)⟩
      have hle_univ := Finset.card_le_univ S
      rw [hS5, ← Nat.card_eq_fintype_card] at hle_univ; omega
    have hdvd8 : Nat.card ↥(glQ8 ⊓ K) ∣ 8 := by
      have h := Subgroup.card_subgroup_dvd_card ((glQ8 ⊓ K).subgroupOf glQ8)
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv, card_glQ8] at h
      exact h
    have hcard8 : Nat.card ↥(glQ8 ⊓ K) = 8 := by
      rcases hdvd8 with ⟨k, hk⟩; have : k ≤ 8 := by nlinarith
      interval_cases k <;> omega
    have heq : glQ8 ⊓ K = glQ8 :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [card_glQ8, hcard8])
    rw [← heq]; exact inf_le_right
  -- Helper: any element `x ∈ K` with `x ∈ glQ8 \ glZ2` implies `glI ∈ K`.
  have hglI_of_Q8_nontriv : ∀ x ∈ K, x ∈ glQ8 → x ≠ 1 → x ≠ negI_GL2 → glI ∈ K := by
    intro x hxK hxQ hx1 hxn
    -- Check by `decide` that one of `1, glC, glC^2, glS, glS*glC, glS*glC^2` conjugates `x` to `glI`!
    have hconj_dec : ∀ a b c d : ZMod 3,
        a * d - b * c = 1 →
        (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ^ 4 = 1 →
        !![a, b; c, d] ≠ 1 →
        !![a, b; c, d] ≠ !![2, 0; 0, 2] →
        let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![a, b; c, d]
        let I0 : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![0, 1; 2, 0]
        let C0 : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 0; 1, 1]
        let S0 : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![2, 0; 0, 1]
        M = I0 ∨ C0 * M = I0 * C0 ∨ (C0 * C0) * M = I0 * (C0 * C0) ∨
        S0 * M = I0 * S0 ∨ (S0 * C0) * M = I0 * (S0 * C0) ∨
        (S0 * C0 * C0) * M = I0 * (S0 * C0 * C0) := by
      decide
    have hmat : x.1 = !![x.1 0 0, x.1 0 1; x.1 1 0, x.1 1 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hdet : x.1 0 0 * x.1 1 1 - x.1 0 1 * x.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; simpa using congrArg Units.val hxQ.1
    have h4 : (!![x.1 0 0, x.1 0 1; x.1 1 0, x.1 1 1] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ^ 4 = 1 := by
      rw [← hmat]; simpa using congrArg Units.val hxQ.2
    have hne1 : !![x.1 0 0, x.1 0 1; x.1 1 0, x.1 1 1] ≠ (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
      rw [← hmat]; exact fun h => hx1 (Units.ext h)
    have hne2 : !![x.1 0 0, x.1 0 1; x.1 1 0, x.1 1 1] ≠ !![2, 0; 0, 2] := by
      rw [← hmat]; exact fun h => hxn (Units.ext h)
    have hdisj := hconj_dec _ _ _ _ hdet h4 hne1 hne2
    have hconj_mem : ∀ g : GL2F3, g.1 * x.1 = glI.1 * g.1 → glI ∈ K := by
      intro g hg
      have hge : g * x * g⁻¹ = glI := by
        have : g * x = glI * g := Units.ext hg
        rw [this]; group
      rw [← hge]; exact Subgroup.Normal.conj_mem ‹K.Normal› x hxK g
    rcases hdisj with h | h | h | h | h | h
    · have : x = glI := Units.ext (hmat.trans h); exact this ▸ hxK
    · exact hconj_mem glC (by rw [hmat]; exact h)
    · exact hconj_mem (glC * glC) (by simp only [Units.val_mul]; rw [hmat]; exact h)
    · exact hconj_mem glS (by rw [hmat]; exact h)
    · exact hconj_mem (glS * glC) (by simp only [Units.val_mul]; rw [hmat]; exact h)
    · exact hconj_mem (glS * glC * glC) (by simp only [Units.val_mul]; rw [hmat]; exact h)
  -- Show `K ≤ glZ2` if `glI ∉ K`, contradicting `K.index ∉ {24, 48}`.
  by_cases hiK : glI ∈ K
  · exact hQ8_of_glI hiK
  · exfalso
    have hK_le_Z2 : K ≤ glZ2 := by
      intro x hxK
      by_contra hxZ
      have hx1 : x ≠ 1 := fun h => hxZ (Or.inl h)
      have hxn : x ≠ negI_GL2 := fun h => hxZ (Or.inr h)
      -- By `decide`, one of `x, x^2, [glI, x], [glJ, x], [glC, x], [glS, x]` lies in `glQ8 \ glZ2`.
      have hstep : ∀ a b c d : ZMod 3,
          a * d - b * c ≠ 0 →
          !![a, b; c, d] ≠ (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) →
          !![a, b; c, d] ≠ !![2, 0; 0, 2] →
          let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![a, b; c, d]
          let comm (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
            A * M * mat2Inv A * mat2Inv M
          isQ8nBool M = true ∨ isQ8nBool (M * M) = true ∨
          isQ8nBool (comm !![0, 1; 2, 0]) = true ∨ isQ8nBool (comm !![2, 1; 1, 1]) = true ∨
          isQ8nBool (comm !![1, 0; 1, 1]) = true ∨ isQ8nBool (comm !![2, 0; 0, 1]) = true := by
        decide
      have hmat : x.1 = !![x.1 0 0, x.1 0 1; x.1 1 0, x.1 1 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      have hdet : x.1 0 0 * x.1 1 1 - x.1 0 1 * x.1 1 0 ≠ 0 := by
        rw [← Matrix.det_fin_two]; exact x.det.ne_zero
      have hne1 : !![x.1 0 0, x.1 0 1; x.1 1 0, x.1 1 1] ≠ (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
        rw [← hmat]; exact fun h => hx1 (Units.ext h)
      have hne2 : !![x.1 0 0, x.1 0 1; x.1 1 0, x.1 1 1] ≠ !![2, 0; 0, 2] := by
        rw [← hmat]; exact fun h => hxn (Units.ext h)
      have hres := hstep _ _ _ _ hdet hne1 hne2
      have hkill : ∀ y ∈ K, isQ8nMat y.1 → False := by
        intro y hyK ⟨hyd, hy4, hy1, hyn⟩
        apply hiK
        refine hglI_of_Q8_nontriv y hyK ⟨?_, Units.ext (by simpa using hy4)⟩
          (fun h => hy1 (congrArg Units.val h)) (fun h => hyn (congrArg Units.val h))
        ext; change y.1.det = 1; rw [Matrix.det_fin_two]; exact hyd
      have hcommK : ∀ a : GL2F3, a * x * a⁻¹ * x⁻¹ ∈ K := fun a =>
        mul_mem (Subgroup.Normal.conj_mem ‹K.Normal› x hxK a) (inv_mem hxK)
      have hcommVal : ∀ a : GL2F3,
          (a * x * a⁻¹ * x⁻¹).1 = a.1 * x.1 * mat2Inv a.1 * mat2Inv x.1 := by
        intro a; simp only [Units.val_mul, mat2Inv_eq]
      rcases hres with h | h | h | h | h | h
      · exact hkill x hxK (by rw [hmat]; exact isQ8nMat_of_bool h)
      · exact hkill (x * x) (mul_mem hxK hxK) (by rw [Units.val_mul, hmat]; exact isQ8nMat_of_bool h)
      · exact hkill (glI * x * glI⁻¹ * x⁻¹) (hcommK glI) (by rw [hcommVal, hmat]; exact isQ8nMat_of_bool h)
      · exact hkill (glJ * x * glJ⁻¹ * x⁻¹) (hcommK glJ) (by rw [hcommVal, hmat]; exact isQ8nMat_of_bool h)
      · exact hkill (glC * x * glC⁻¹ * x⁻¹) (hcommK glC) (by rw [hcommVal, hmat]; exact isQ8nMat_of_bool h)
      · exact hkill (glS * x * glS⁻¹ * x⁻¹) (hcommK glS) (by rw [hcommVal, hmat]; exact isQ8nMat_of_bool h)
    have hle2 := Subgroup.card_le_of_le hK_le_Z2
    rw [card_glZ2] at hle2
    have hpos : 0 < Nat.card K := Nat.card_pos
    interval_cases h : Nat.card K <;> omega

/-- 4-line commutator proof of `H₂(Q₈, ℤ) = 0`: if `A ≤ Z(U)` and `U / A ≃* glQ8`,
then `|commutator U| ≤ 2`. -/
private lemma card_commutator_le_two_of_central_Q8 {U : Type*} [Group U] [Finite U]
    (A : Subgroup U) [A.Normal] (hA_cent : ∀ a ∈ A, ∀ u : U, a * u = u * a)
    (eQ8 : (U ⧸ A) ≃* glQ8) :
    Nat.card (commutator U) ≤ 2 := by
  have hiQ8 : glI ∈ glQ8 := ⟨by ext; decide, by ext r c; fin_cases r <;> fin_cases c <;> decide⟩
  have hjQ8 : glJ ∈ glQ8 := ⟨by ext; decide, by ext r c; fin_cases r <;> fin_cases c <;> decide⟩
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (eQ8.symm ⟨glI, hiQ8⟩)
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (eQ8.symm ⟨glJ, hjQ8⟩)
  have hx_eq : eQ8 (QuotientGroup.mk x) = ⟨glI, hiQ8⟩ := by rw [hx, MulEquiv.apply_symm_apply]
  have hy_eq : eQ8 (QuotientGroup.mk y) = ⟨glJ, hjQ8⟩ := by rw [hy, MulEquiv.apply_symm_apply]
  -- In `glQ8`, `glI^2 = glJ^2 = [glI, glJ] = negI_GL2`.
  have hrel1 : x ^ 2 * (y ^ 2)⁻¹ ∈ A := by
    rw [← QuotientGroup.eq_one_iff, ← eQ8.map_eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_inv,
      map_mul, map_pow, map_inv, hx_eq, hy_eq]
    apply Subtype.ext; apply Units.ext
    have h1 : glI ^ 2 = negI_GL2 := by ext r c; fin_cases r <;> fin_cases c <;> decide
    have h2 : glJ ^ 2 = negI_GL2 := by ext r c; fin_cases r <;> fin_cases c <;> decide
    change (glI ^ 2 * (glJ ^ 2)⁻¹).1 = 1
    rw [h1, h2, mul_inv_cancel]; rfl
  have hrel2 : x * y * x⁻¹ * y⁻¹ * (x ^ 2)⁻¹ ∈ A := by
    rw [← QuotientGroup.eq_one_iff, ← eQ8.map_eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_inv,
      map_mul, map_pow, map_inv, hx_eq, hy_eq]
    apply Subtype.ext; apply Units.ext
    have h1 : glI ^ 2 = negI_GL2 := by ext r c; fin_cases r <;> fin_cases c <;> decide
    have h2 : glI * glJ = negI_GL2 * glJ * glI := by ext r c; fin_cases r <;> fin_cases c <;> decide
    have h3 : glI * glJ * glI⁻¹ * glJ⁻¹ = negI_GL2 := by rw [h2]; group
    change (glI * glJ * glI⁻¹ * glJ⁻¹ * (glI ^ 2)⁻¹).1 = 1
    rw [h1, h3, mul_inv_cancel]; rfl
  let c : U := x * y * x⁻¹ * y⁻¹
  -- `c` commutes with `x` and `y` (since `c = x^2 * a` and `c = y^2 * b` with `a, b ∈ A ≤ Z(U)`).
  have hcx : c * x = x * c := by
    have ha : c * (x ^ 2)⁻¹ ∈ A := hrel2
    have hca := hA_cent _ ha x
    calc c * x = (c * (x ^ 2)⁻¹) * x ^ 2 * x := by group
      _ = (c * (x ^ 2)⁻¹) * x * x ^ 2 := by group
      _ = x * (c * (x ^ 2)⁻¹) * x ^ 2 := by rw [hca]
      _ = x * c := by group
  have hcy : c * y = y * c := by
    have hb : c * (y ^ 2)⁻¹ ∈ A := by
      have : c * (y ^ 2)⁻¹ = (c * (x ^ 2)⁻¹) * (x ^ 2 * (y ^ 2)⁻¹) := by group
      rw [this]; exact mul_mem hrel2 hrel1
    have hcb := hA_cent _ hb y
    calc c * y = (c * (y ^ 2)⁻¹) * y ^ 2 * y := by group
      _ = (c * (y ^ 2)⁻¹) * y * y ^ 2 := by group
      _ = y * (c * (y ^ 2)⁻¹) * y ^ 2 := by rw [hcb]
      _ = y * c := by group
  -- `c ^ 2 = 1` (since `x^2 = y^2 * d` commutes with `y`, and `c` commutes with `x`).
  have hc2 : c ^ 2 = 1 := by
    have hx2y : x ^ 2 * y = y * x ^ 2 := by
      have hd := hA_cent _ hrel1 y
      calc x ^ 2 * y = (x ^ 2 * (y ^ 2)⁻¹) * y ^ 2 * y := by group
        _ = (x ^ 2 * (y ^ 2)⁻¹) * y * y ^ 2 := by group
        _ = y * (x ^ 2 * (y ^ 2)⁻¹) * y ^ 2 := by rw [hd]
        _ = y * x ^ 2 := by group
    have hxy : x * y = c * y * x := by dsimp only [c]; group
    have hx2y' : x ^ 2 * y = c ^ 2 * y * x ^ 2 := by
      calc x ^ 2 * y = x * (x * y) := by rw [sq, mul_assoc]
        _ = x * (c * y * x) := by rw [hxy]
        _ = (x * c) * y * x := by group
        _ = (c * x) * y * x := by rw [← hcx]
        _ = c * (x * y) * x := by group
        _ = c * (c * y * x) * x := by rw [hxy]
        _ = (c * c) * y * (x * x) := by group
        _ = c ^ 2 * y * x ^ 2 := by rw [← sq c, ← sq x]
    have h1 : c ^ 2 * (y * x ^ 2) = 1 * (y * x ^ 2) := by
      calc c ^ 2 * (y * x ^ 2) = c ^ 2 * y * x ^ 2 := by group
        _ = x ^ 2 * y := hx2y'.symm
        _ = y * x ^ 2 := hx2y
        _ = 1 * (y * x ^ 2) := (one_mul _).symm
    exact mul_right_cancel h1
  -- Show `commutator U ≤ {1, c}` by proving `U ⧸ {1, c}` is abelian!
  let C : Subgroup U :=
    { carrier := { u | u = 1 ∨ u = c }
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro u v (rfl | rfl) (rfl | rfl)
        · exact Or.inl (mul_one 1)
        · exact Or.inr (one_mul c)
        · exact Or.inr (mul_one c)
        · exact Or.inl (by simpa [sq] using hc2)
      inv_mem' := by
        rintro u (rfl | rfl)
        · exact Or.inl inv_one
        · exact Or.inr (inv_eq_of_mul_eq_one_right (by simpa [sq] using hc2)) }
  -- Every element of `U` is in `⟨x, y, A⟩` (since `glQ8` is generated by `glI, glJ`).
  have hgen : ∀ u : U, ∃ (k l : ℤ) (a : U), a ∈ A ∧ u = x ^ k * y ^ l * a := by
    intro u
    have hq8 : ∀ g : glQ8, ∃ k l : Fin 4,
        g.1 = glI ^ (k : ℕ) * glJ ^ (l : ℕ) := by
      intro ⟨g, hg⟩
      have hdec : ∀ a b c d : ZMod 3,
          a * d - b * c = 1 →
          (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ^ 4 = 1 →
          ∃ k l : Fin 4,
            (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) (ZMod 3)) =
            (!![0, 1; 2, 0] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ^ (k : ℕ) *
            (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ^ (l : ℕ) := by
        decide
      have hmat : g.1 = !![g.1 0 0, g.1 0 1; g.1 1 0, g.1 1 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
        rw [← Matrix.det_fin_two]; simpa using congrArg Units.val hg.1
      have h4 : (!![g.1 0 0, g.1 0 1; g.1 1 0, g.1 1 1] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ^ 4 = 1 := by
        rw [← hmat]; simpa using congrArg Units.val hg.2
      obtain ⟨k, l, hkl⟩ := hdec _ _ _ _ hdet h4
      exact ⟨k, l, Units.ext (by rw [hmat]; simpa [glI, glJ] using hkl)⟩
    obtain ⟨k, l, hkl⟩ := hq8 (eQ8 (QuotientGroup.mk u))
    refine ⟨(k : ℕ), (l : ℕ), (x ^ (k : ℕ) * y ^ (l : ℕ))⁻¹ * u, ?_, by group⟩
    rw [← QuotientGroup.eq_one_iff, ← eQ8.map_eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow,
      map_mul, map_inv, map_pow, hx_eq, hy_eq]
    apply Subtype.ext; apply Units.ext
    change ((glI ^ (k : ℕ) * glJ ^ (l : ℕ))⁻¹ * (eQ8 (QuotientGroup.mk u)).1).1 = 1
    rw [hkl, inv_mul_cancel]; rfl
  -- Hence `c` is central in `U`, so `C` is normal in `U`.
  have hc_cent : ∀ u : U, c * u = u * c := by
    intro u
    obtain ⟨k, l, a, ha, rfl⟩ := hgen u
    have hca := (hA_cent a ha c).symm
    have hcxz : c * x ^ k = x ^ k * c := Commute.zpow_right hcx k
    have hcyz : c * y ^ l = y ^ l * c := Commute.zpow_right hcy l
    calc c * (x ^ k * y ^ l * a) = (c * x ^ k) * y ^ l * a := by group
      _ = x ^ k * (c * y ^ l) * a := by rw [hcxz]; group
      _ = x ^ k * y ^ l * (c * a) := by rw [hcyz]; group
      _ = x ^ k * y ^ l * (a * c) := by rw [hca]
      _ = x ^ k * y ^ l * a * c := by group
  haveI : C.Normal := ⟨fun n hn g => by
    rcases hn with rfl | rfl
    · exact Or.inl (by group)
    · exact Or.inr (by rw [← hc_cent g]; group)⟩
  -- `U ⧸ C` is abelian (since `x, y` commute mod `C` and `A` is central).
  have hq_ab : ∀ u v : U ⧸ C, u * v = v * u := by
    have hxyC : (QuotientGroup.mk x : U ⧸ C) * QuotientGroup.mk y =
        QuotientGroup.mk y * QuotientGroup.mk x := by
      have h1 : (QuotientGroup.mk c : U ⧸ C) = 1 := (QuotientGroup.eq_one_iff _).mpr (Or.inr rfl)
      dsimp only [c] at h1
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
      exact eq_of_mul_inv_eq_one (by simpa [mul_assoc] using h1)
    intro u v
    obtain ⟨u0, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨v0, rfl⟩ := QuotientGroup.mk_surjective v
    obtain ⟨k1, l1, a1, ha1, rfl⟩ := hgen u0
    obtain ⟨k2, l2, a2, ha2, rfl⟩ := hgen v0
    have hA_mk : ∀ a ∈ A, ∀ w : U,
        (QuotientGroup.mk a : U ⧸ C) * QuotientGroup.mk w =
        QuotientGroup.mk w * QuotientGroup.mk a := fun a ha w => by
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hA_cent a ha w]
    have hxy_pow : ∀ (m n : ℤ),
        (QuotientGroup.mk (x ^ m) : U ⧸ C) * QuotientGroup.mk (y ^ n) =
        QuotientGroup.mk (y ^ n) * QuotientGroup.mk (x ^ m) := fun m n => by
      simp only [QuotientGroup.mk_zpow]
      exact (Commute.zpow_left hxyC m).zpow_right n
    have hxx_pow : ∀ (m n : ℤ),
        (QuotientGroup.mk (x ^ m) : U ⧸ C) * QuotientGroup.mk (x ^ n) =
        QuotientGroup.mk (x ^ n) * QuotientGroup.mk (x ^ m) := fun m n => by
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← zpow_add, add_comm, zpow_add]
    have hyy_pow : ∀ (m n : ℤ),
        (QuotientGroup.mk (y ^ m) : U ⧸ C) * QuotientGroup.mk (y ^ n) =
        QuotientGroup.mk (y ^ n) * QuotientGroup.mk (y ^ m) := fun m n => by
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← zpow_add, add_comm, zpow_add]
    simp only [QuotientGroup.mk_mul]
    calc (QuotientGroup.mk (x ^ k1) : U ⧸ C) * QuotientGroup.mk (y ^ l1) * QuotientGroup.mk a1 *
          (QuotientGroup.mk (x ^ k2) * QuotientGroup.mk (y ^ l2) * QuotientGroup.mk a2)
        = QuotientGroup.mk (x ^ k1) * QuotientGroup.mk (y ^ l1) *
          (QuotientGroup.mk a1 * QuotientGroup.mk (x ^ k2 * y ^ l2 * a2)) := by
            simp only [QuotientGroup.mk_mul]; group
      _ = QuotientGroup.mk (x ^ k1) * QuotientGroup.mk (y ^ l1) *
          (QuotientGroup.mk (x ^ k2 * y ^ l2 * a2) * QuotientGroup.mk a1) := by
            rw [hA_mk a1 ha1]
      _ = QuotientGroup.mk (x ^ k1) * (QuotientGroup.mk (y ^ l1) * QuotientGroup.mk (x ^ k2)) *
          QuotientGroup.mk (y ^ l2) * QuotientGroup.mk a2 * QuotientGroup.mk a1 := by
            simp only [QuotientGroup.mk_mul]; group
      _ = (QuotientGroup.mk (x ^ k1) * QuotientGroup.mk (x ^ k2)) *
          (QuotientGroup.mk (y ^ l1) * QuotientGroup.mk (y ^ l2)) *
          QuotientGroup.mk a2 * QuotientGroup.mk a1 := by
            rw [← hxy_pow k2 l1]; group
      _ = (QuotientGroup.mk (x ^ k2) * QuotientGroup.mk (x ^ k1)) *
          (QuotientGroup.mk (y ^ l2) * QuotientGroup.mk (y ^ l1)) *
          QuotientGroup.mk a2 * QuotientGroup.mk a1 := by
            rw [hxx_pow k1 k2, hyy_pow l1 l2]
      _ = QuotientGroup.mk (x ^ k2) * (QuotientGroup.mk (x ^ k1) * QuotientGroup.mk (y ^ l2)) *
          QuotientGroup.mk (y ^ l1) * QuotientGroup.mk a2 * QuotientGroup.mk a1 := by group
      _ = QuotientGroup.mk (x ^ k2) * QuotientGroup.mk (y ^ l2) *
          (QuotientGroup.mk (x ^ k1 * y ^ l1) * QuotientGroup.mk a2) * QuotientGroup.mk a1 := by
            rw [hxy_pow k1 l2]; simp only [QuotientGroup.mk_mul]; group
      _ = QuotientGroup.mk (x ^ k2) * QuotientGroup.mk (y ^ l2) *
          (QuotientGroup.mk a2 * QuotientGroup.mk (x ^ k1 * y ^ l1)) * QuotientGroup.mk a1 := by
            rw [← hA_mk a2 ha2]
      _ = QuotientGroup.mk (x ^ k2) * QuotientGroup.mk (y ^ l2) * QuotientGroup.mk a2 *
          (QuotientGroup.mk (x ^ k1) * QuotientGroup.mk (y ^ l1) * QuotientGroup.mk a1) := by
            simp only [QuotientGroup.mk_mul]; group
  have hcomm_le : commutator U ≤ C := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨u, v, rfl⟩
    change u * v * u⁻¹ * v⁻¹ ∈ C
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv,
      hq_ab (QuotientGroup.mk u) (QuotientGroup.mk v)]
    group
  have hC_le2 : Nat.card C ≤ 2 := by
    let g : Bool → C := fun b => if b then ⟨c, Or.inr rfl⟩ else ⟨1, Or.inl rfl⟩
    have hsurj : Function.Surjective g := fun ⟨u, hu⟩ => by
      rcases hu with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    have hle := Nat.card_le_card_of_surjective g hsurj
    simpa [Nat.card_eq_fintype_card] using hle
  exact (Subgroup.card_le_of_le hcomm_le).trans hC_le2

/-- If `A` is a finite abelian `2`-group of order `4` or `16` with a fixed-point-free automorphism
`σ` of order `3`, then any homomorphism `ρ : GL₂(𝔽₃) →* MulAut A` whose image commutes with `σ`
kills `glQ8`. -/
private lemma glQ8_le_ker_of_comm_fpf_C3 {A : Type*} [CommGroup A] [Finite A]
    (hcardA : Nat.card A = 4 ∨ Nat.card A = 16)
    (σ : MulAut A) (hσ3 : σ ^ 3 = 1) (hfpf : ∀ a : A, σ a = a → a = 1)
    (ρ : GL2F3 →* MulAut A) (hcomm : ∀ g : GL2F3, ρ g * σ = σ * ρ g) :
    glQ8 ≤ ρ.ker := by
  classical
  haveI : Fintype A := Fintype.ofFinite A
  -- Show `ρ.ker.index ≠ 24` and `ρ.ker.index ≠ 48`, then apply `glQ8_le_of_normal_index_not_24_48`.
  -- Let `C_σ = { φ : MulAut A | φ * σ = σ * φ }`. Notice `ρ.range ≤ C_σ`, so `ρ.ker.index = |ρ.range| ∣ |C_σ|`.
  let Cσ : Subgroup (MulAut A) :=
    { carrier := { φ | φ * σ = σ * φ }
      one_mem' := by simp
      mul_mem' := fun h1 h2 => by
        show _ * _ * σ = σ * (_ * _)
        rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
      inv_mem' := fun {φ} h1 => by
        show φ⁻¹ * σ = σ * φ⁻¹
        have : σ * φ = φ * σ := h1.symm
        calc φ⁻¹ * σ = φ⁻¹ * (σ * φ) * φ⁻¹ := by group
          _ = φ⁻¹ * (φ * σ) * φ⁻¹ := by rw [this]
          _ = σ * φ⁻¹ := by group }
  have hrange_le : ρ.range ≤ Cσ := by
    rintro _ ⟨g, rfl⟩; exact hcomm g
  have hidx_eq : ρ.ker.index = Nat.card ρ.range := by
    rw [← card_quotient_eq_index]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange ρ).toEquiv
  have hidx_dvd : ρ.ker.index ∣ Nat.card Cσ := by
    rw [hidx_eq]
    have h := Subgroup.card_subgroup_dvd_card (ρ.range.subgroupOf Cσ)
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hrange_le).toEquiv] at h
  -- Helper: any `σ`-invariant subgroup `H ≤ A` has `|H| % 3 = 1`.
  have hmod3 : ∀ (H : Subgroup A), (∀ a ∈ H, σ a ∈ H) → Nat.card H % 3 = 1 := by
    intro H hH
    haveI : Fintype H := Fintype.ofFinite H
    -- Partition `H \ {1}` into free orbits of `σ` of size 3!
    let S : Finset H := Finset.univ.erase 1
    have hact : ∀ x ∈ S, (⟨σ x.1, hH x.1 x.2⟩ : H) ∈ S := by
      intro x hx
      rw [Finset.mem_erase] at hx ⊢
      refine ⟨fun h => hx.1 (Subtype.ext ?_), Finset.mem_univ _⟩
      have h1 : σ x.1 = 1 := congrArg Subtype.val h
      exact σ.injective (h1.trans (map_one σ).symm)
    -- Count `S.card` via orbits of `ZMod 3`? Simpler: `3 ∣ S.card` by `Finset.card_eq_sum_card_fiberwise`
    -- or directly: for each `x ∈ S`, `{x, σ x, σ² x}` has size 3 and two orbits are equal or disjoint!
    let orb : H → Finset H := fun x =>
      {x, ⟨σ x.1, hH x.1 x.2⟩, ⟨(σ ^ 2) x.1, by
        simpa [sq] using hH (σ x.1) (hH x.1 x.2)⟩}
    have horb3 : ∀ x ∈ S, (orb x).card = 3 := by
      intro x hx
      have hx1 : x.1 ≠ 1 := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
      have hne1 : x ≠ ⟨σ x.1, hH x.1 x.2⟩ := fun h =>
        hx1 (hfpf x.1 (congrArg Subtype.val h).symm)
      have hne2 : x ≠ ⟨(σ ^ 2) x.1, by simpa [sq] using hH (σ x.1) (hH x.1 x.2)⟩ := by
        intro h
        have h2 : σ (σ x.1) = x.1 := by simpa [sq] using (congrArg Subtype.val h).symm
        have h3 : σ x.1 = x.1 := by
          have := congrArg σ h2
          have hσ3x : σ (σ (σ x.1)) = x.1 := by
            have := congrArg (fun f : MulAut A => f x.1) hσ3
            simpa [pow_succ, pow_zero] using this
          rw [hσ3x] at this; exact this.symm
        exact hx1 (hfpf x.1 h3)
      have hne3 : (⟨σ x.1, hH x.1 x.2⟩ : H) ≠ ⟨(σ ^ 2) x.1, by simpa [sq] using hH (σ x.1) (hH x.1 x.2)⟩ := by
        intro h
        have h2 : σ (σ x.1) = σ x.1 := by simpa [sq] using (congrArg Subtype.val h).symm
        exact hx1 (hfpf x.1 (σ.injective h2))
      dsimp only [orb]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne3]
      · simp [hne1, hne2]
    have horb_eq_or_disj : ∀ x ∈ S, ∀ y ∈ S, orb x = orb y ∨ Disjoint (orb x) (orb y) := by
      intro x _ y _
      by_cases hdisj : Disjoint (orb x) (orb y)
      · exact Or.inr hdisj
      · left
        rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨z, hzx, hzy⟩ := hdisj
        have hstep : ∀ u : H, orb ⟨σ u.1, hH u.1 u.2⟩ = orb u := by
          intro u; ext w
          have h3u : (σ ^ 2) (σ u.1) = u.1 := by
            have := congrArg (fun f : MulAut A => f u.1) hσ3
            simpa [pow_succ, pow_zero] using this
          simp only [orb, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
          constructor
          · rintro (h | h | h)
            · right; left; exact h
            · right; right; simpa [sq] using h
            · left; simpa [h3u] using h
          · rintro (h | h | h)
            · right; right; simpa [h3u] using h
            · left; exact h
            · right; left; simpa [sq] using h
        have horb_mem : ∀ u : H, z ∈ orb u → orb z = orb u := by
          intro u hzu
          simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hzu
          rcases hzu with rfl | rfl | rfl
          · rfl
          · exact hstep u
          · have h2 : (⟨(σ ^ 2) u.1, by simpa [sq] using hH (σ u.1) (hH u.1 u.2)⟩ : H) =
                ⟨σ (σ u.1), hH (σ u.1) (hH u.1 u.2)⟩ := by
              apply Subtype.ext; simp [sq]
            rw [h2, hstep ⟨σ u.1, hH u.1 u.2⟩, hstep u]
        exact (horb_mem x hzx).symm.trans (horb_mem y hzy)
    have h3dvd : 3 ∣ S.card := by
      let O : Finset (Finset H) := S.image orb
      have hbi : O.biUnion id = S := by
        ext x; simp only [O, Finset.mem_biUnion, Finset.mem_image, id_eq]
        constructor
        · rintro ⟨_, ⟨y, hyS, rfl⟩, hxy⟩
          simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hxy
          rcases hxy with rfl | rfl | rfl
          · exact hyS
          · exact hact y hyS
          · have : (⟨(σ ^ 2) y.1, by simpa [sq] using hH (σ y.1) (hH y.1 y.2)⟩ : H) =
                ⟨σ (σ y.1), hH (σ y.1) (hH y.1 y.2)⟩ := by apply Subtype.ext; simp [sq]
            rw [this]; exact hact _ (hact y hyS)
        · intro hxS
          exact ⟨orb x, ⟨x, hxS, rfl⟩, by simp [orb]⟩
      have hpd : Set.PairwiseDisjoint (O : Set (Finset H)) id := by
        intro A hA B hB hne
        obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hB
        rcases horb_eq_or_disj x hxS y hyS with heq | hdisj
        · exact absurd heq hne
        · exact hdisj
      rw [← hbi, Finset.card_biUnion hpd]
      have hsum : ∀ o ∈ O, (id o).card = 3 := by
        intro o ho; obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp ho; exact horb3 x hxS
      rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul]
      exact dvd_mul_left 3 O.card
    have hcardH : Nat.card H = S.card + 1 := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      have h1 := Finset.card_erase_add_one (Finset.mem_univ (1 : H))
      change S.card + 1 = Finset.univ.card at h1
      omega
    omega
  -- Now split on `|A| = 4` vs `|A| = 16`.
  rcases hcardA with h4 | h16
  · -- `|A| = 4`: `|Cσ| ≤ |Aut(A)| ≤ 6 < 24`, so `ρ.ker.index ∉ {24, 48}`.
    have hle6 : Nat.card Cσ ≤ 6 := by
      -- Map `φ ∈ Cσ` to its restriction on `A \ {1}` (a permutation of 3 elements, so `≤ 3! = 6`).
      let f : Cσ → Equiv.Perm { a : A // a ≠ 1 } := fun φ =>
        { toFun := fun ⟨a, ha⟩ => ⟨φ.1 a, fun h => ha (φ.1.injective (h.trans (map_one φ.1).symm))⟩
          invFun := fun ⟨a, ha⟩ => ⟨φ.1.symm a, fun h => ha (φ.1.symm.injective (h.trans (map_one φ.1.symm).symm))⟩
          left_inv := fun ⟨a, _⟩ => by apply Subtype.ext; simp
          right_inv := fun ⟨a, _⟩ => by apply Subtype.ext; simp }
      have hinj : Function.Injective f := by
        intro φ1 φ2 h
        apply Subtype.ext; ext a
        by_cases ha : a = 1
        · subst ha; simp
        · exact congrArg Subtype.val (Equiv.congr_fun h ⟨a, ha⟩)
      have hle := Nat.card_le_card_of_injective f hinj
      have h3 : Fintype.card { a : A // a ≠ 1 } = 3 := by
        have hcomp := Fintype.card_subtype_compl (fun a : A => a = 1)
        have h1 : Fintype.card { a : A // a = 1 } = 1 := by
          haveI : Unique { a : A // a = 1 } := ⟨⟨⟨1, rfl⟩⟩, fun ⟨a, ha⟩ => Subtype.ext ha⟩
          exact Fintype.card_unique
        have hA4 : Fintype.card A = 4 := by rwa [← Nat.card_eq_fintype_card]
        change Fintype.card { a : A // a ≠ 1 } = Fintype.card A - Fintype.card { a : A // a = 1 } at hcomp
        omega
      rw [Nat.card_eq_fintype_card (α := Equiv.Perm { a : A // a ≠ 1 }), Fintype.card_perm, h3] at hle
      exact hle.trans (by decide)
    have hidx_le : ρ.ker.index ≤ 6 := (Nat.le_of_dvd Nat.card_pos hidx_dvd).trans hle6
    exact glQ8_le_of_normal_index_not_24_48 ρ.ker (by omega) (by omega)
  · -- `|A| = 16`: check whether `∀ a : A, a ^ 2 = 1` (`C₂⁴`) or `∃ a : A, a ^ 2 ≠ 1` (`C₄²`).
    -- First, note `a * σ a * σ² a = 1` for every `a ∈ A` (since `σ` fixes it, hence it equals `1`).
    have hnorm1 : ∀ a : A, a * σ a * (σ ^ 2) a = 1 := by
      intro a; apply hfpf
      have h3 : (σ ^ 3) a = a := by
        have := congrArg (fun f : MulAut A => f a) hσ3; simpa using this
      simp only [map_mul]
      have h2 : σ ((σ ^ 2) a) = a := by
        have := congrArg (fun f : MulAut A => f a) hσ3; simpa [pow_succ', pow_zero] using this
      rw [h2]; simp only [sq, MulAut.mul_apply]; ac_rfl
    by_cases hexp2 : ∀ a : A, a ^ 2 = 1
    · -- Case `C₂⁴`: pick `x₁ ≠ 1`, `V₁ = {1, x₁, σ x₁, σ² x₁}`, pick `x₂ ∉ V₁`.
      -- Every `φ ∈ Cσ` is uniquely determined by `(φ x₁, φ x₂)` with `φ x₁ ≠ 1` and `φ x₂ ∉ {1, φ x₁, σ(φ x₁), σ²(φ x₁)}`.
      -- Moreover, every such pair `(y₁, y₂)` defines a unique `φ ∈ Cσ`!
      -- Hence `|Cσ| = 15 * 12 = 180`, and `24 ∤ 180`, `48 ∤ 180`!
      haveI : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨x1, hx1⟩ := exists_ne (1 : A)
      let spanσ (y : A) : Subgroup A :=
        { carrier := { a | a = 1 ∨ a = y ∨ a = σ y ∨ a = (σ ^ 2) y }
          one_mem' := Or.inl rfl
          mul_mem' := by
            have hny := hnorm1 y
            have hy2 : y * y = 1 := by simpa [sq] using hexp2 y
            have hsy2 : σ y * σ y = 1 := by simpa [sq] using hexp2 (σ y)
            have hs2y2 : (σ ^ 2) y * (σ ^ 2) y = 1 := by
              have h := hexp2 ((σ ^ 2) y); rwa [sq] at h
            have h12 : y * σ y = (σ ^ 2) y := by
              calc y * σ y = y * σ y * ((σ ^ 2) y * (σ ^ 2) y) := by rw [hs2y2, mul_one]
                _ = (y * σ y * (σ ^ 2) y) * (σ ^ 2) y := by group
                _ = (σ ^ 2) y := by rw [hny, one_mul]
            have h13 : y * (σ ^ 2) y = σ y := by
              calc y * (σ ^ 2) y = (y * (σ ^ 2) y * σ y) * σ y := by rw [mul_assoc, hsy2, mul_one]
                _ = (y * σ y * (σ ^ 2) y) * σ y := by ac_rfl
                _ = σ y := by rw [hny, one_mul]
            have h23 : σ y * (σ ^ 2) y = y := by
              calc σ y * (σ ^ 2) y = y * (y * σ y * (σ ^ 2) y) := by rw [← mul_assoc, ← mul_assoc, hy2, one_mul]
                _ = y := by rw [hny, mul_one]
            rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl)
            · exact Or.inl (mul_one 1)
            · exact Or.inr (Or.inl (one_mul _))
            · exact Or.inr (Or.inr (Or.inl (one_mul _)))
            · exact Or.inr (Or.inr (Or.inr (one_mul _)))
            · exact Or.inr (Or.inl (mul_one _))
            · exact Or.inl hy2
            · exact Or.inr (Or.inr (Or.inr h12))
            · exact Or.inr (Or.inr (Or.inl h13))
            · exact Or.inr (Or.inr (Or.inl (mul_one _)))
            · exact Or.inr (Or.inr (Or.inr (by rw [mul_comm, h12])))
            · exact Or.inl hsy2
            · exact Or.inr (Or.inl h23)
            · exact Or.inr (Or.inr (Or.inr (mul_one _)))
            · exact Or.inr (Or.inr (Or.inl (by rw [mul_comm, h13])))
            · exact Or.inr (Or.inl (by rw [mul_comm, h23]))
            · exact Or.inl hs2y2
          inv_mem' := fun {a} ha => by
            have : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by simpa [sq] using hexp2 a)
            rwa [this] }
      have hcard_span : ∀ y : A, y ≠ 1 → Nat.card (spanσ y) = 4 := by
        intro y hy
        have hne1 : y ≠ σ y := fun h => hy (hfpf y h.symm)
        have hne2 : y ≠ (σ ^ 2) y := fun h => by
          have h2 : σ (σ y) = y := by simpa [sq] using h.symm
          have h3 : σ y = y := by
            have := congrArg σ h2
            have hσ3y : σ (σ (σ y)) = y := by
              have := congrArg (fun f : MulAut A => f y) hσ3
              simpa [pow_succ, pow_zero] using this
            rw [hσ3y] at this; exact this.symm
          exact hy (hfpf y h3)
        have hne3 : σ y ≠ (σ ^ 2) y := fun h => by
          have h2 : σ (σ y) = σ y := by simpa [sq] using h.symm
          exact hy (hfpf y (σ.injective h2))
        have hsy1 : σ y ≠ 1 := fun h => hy (σ.injective (h.trans (map_one σ).symm))
        have hs2y1 : (σ ^ 2) y ≠ 1 := fun h => hy ((σ ^ 2).injective (h.trans (map_one (σ ^ 2)).symm))
        let S : Finset A := {1, y, σ y, (σ ^ 2) y}
        have hS4 : S.card = 4 := by
          dsimp only [S]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hne3]
          · simp [hne1, hne2]
          · simp [hy.symm, hsy1.symm, hs2y1.symm]
        have heq : (spanσ y).carrier.toFinset = S := by
          ext a; simp [spanσ, S]
        have hc : Nat.card (spanσ y) = (spanσ y).carrier.toFinset.card := by
          rw [Set.toFinset_card (spanσ y).carrier, Nat.card_eq_fintype_card]
          exact Fintype.card_congr (Equiv.refl _)
        rw [hc, heq, hS4]
      -- Pick `x2 ∉ spanσ x1`
      have hex2 : ∃ x2 : A, x2 ∉ spanσ x1 := by
        by_contra hall; push Not at hall
        have htop : spanσ x1 = ⊤ := eq_top_iff.mpr fun a _ => hall a
        have h16' : Nat.card (spanσ x1) = 16 := by
          rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, h16]
        have := hcard_span x1 hx1; omega
      obtain ⟨x2, hx2⟩ := hex2
      -- Every `a ∈ A` is uniquely `v1 * v2` with `v1 ∈ spanσ x1, v2 ∈ spanσ x2`!
      have hdisj12 : spanσ x1 ⊓ spanσ x2 = ⊥ := by
        have hinv : ∀ a ∈ spanσ x1 ⊓ spanσ x2, σ a ∈ spanσ x1 ⊓ spanσ x2 := by
          have hinv1 : ∀ y : A, ∀ a ∈ spanσ y, σ a ∈ spanσ y := by
            intro y a ha
            have h3 : (σ ^ 3) y = y := by
              have := congrArg (fun f : MulAut A => f y) hσ3; simpa using this
            rcases ha with rfl | rfl | rfl | rfl
            · exact Or.inl (map_one σ)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (by simp [sq])))
            · exact Or.inr (Or.inl (by simpa [pow_succ, pow_zero] using h3))
          intro a ⟨h1, h2⟩; exact ⟨hinv1 x1 a h1, hinv1 x2 a h2⟩
        have hm := hmod3 (spanσ x1 ⊓ spanσ x2) hinv
        have hle4 := Subgroup.card_le_of_le (inf_le_left : spanσ x1 ⊓ spanσ x2 ≤ spanσ x1)
        rw [hcard_span x1 hx1] at hle4
        have hne4 : Nat.card ↥(spanσ x1 ⊓ spanσ x2) ≠ 4 := by
          intro h4'
          have heq : spanσ x1 ⊓ spanσ x2 = spanσ x2 :=
            Subgroup.eq_of_le_of_card_ge inf_le_right (by
              rw [hcard_span x2 (fun h => hx2 (h ▸ one_mem (spanσ x1))), h4'])
          have hx2_in : x2 ∈ spanσ x1 ⊓ spanσ x2 := by rw [heq]; exact Or.inr (Or.inl rfl)
          exact hx2 hx2_in.1
        have hpos : 0 < Nat.card ↥(spanσ x1 ⊓ spanσ x2) := Nat.card_pos
        have h1 : Nat.card ↥(spanσ x1 ⊓ spanσ x2) = 1 := by omega
        exact Subgroup.eq_bot_of_card_eq _ h1
      -- Construct the bijection `Cσ ≃ { p : A × A // p.1 ≠ 1 ∧ p.2 ∉ spanσ p.1 }` (size `15 * 12 = 180`).
      let P := { p : A × A // p.1 ≠ 1 ∧ p.2 ∉ spanσ p.1 }
      -- First, `spanσ x1 × spanσ x2 ≃* A`!
      let mul12 : (spanσ x1 × spanσ x2) →* A :=
        { toFun := fun p => p.1.1 * p.2.1
          map_one' := mul_one 1
          map_mul' := fun p q => by
            change (p.1.1 * q.1.1) * (p.2.1 * q.2.1) = (p.1.1 * p.2.1) * (q.1.1 * q.2.1)
            ac_rfl }
      have hmul12_inj : Function.Injective mul12 := by
        rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
        rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hker
        have hab : a * b = 1 := hker
        have ha_eq : a = b := by
          have hb2 : b * b = 1 := by simpa [sq] using hexp2 b
          calc a = a * (b * b) := by rw [hb2, mul_one]
            _ = (a * b) * b := by group
            _ = b := by rw [hab, one_mul]
        have hmem : a ∈ spanσ x1 ⊓ spanσ x2 := ⟨ha, ha_eq ▸ hb⟩
        rw [hdisj12, Subgroup.mem_bot] at hmem
        subst hmem
        exact Prod.ext (Subtype.ext rfl) (Subtype.ext ha_eq.symm)
      have hmul12_bij : Function.Bijective mul12 := by
        have hcard_eq : Nat.card (spanσ x1 × spanσ x2) = Nat.card A := by
          rw [Nat.card_prod, hcard_span x1 hx1,
            hcard_span x2 (fun h => hx2 (h ▸ one_mem (spanσ x1))), h16]
        haveI : Fintype (spanσ x1 × spanσ x2) := Fintype.ofFinite _
        have hfc : Fintype.card (spanσ x1 × spanσ x2) = Fintype.card A := by
          simpa [Nat.card_eq_fintype_card] using hcard_eq
        exact ⟨hmul12_inj, (Fintype.bijective_iff_injective_and_card mul12).mpr ⟨hmul12_inj, hfc⟩ |>.2⟩
      let e12 : (spanσ x1 × spanσ x2) ≃* A := MulEquiv.ofBijective mul12 hmul12_bij
      -- Define `toP : Cσ → P` and `ofP : P → Cσ`
      let toP : Cσ → P := fun φ =>
        ⟨(φ.1 x1, φ.1 x2),
          fun h => hx1 (φ.1.injective (h.trans (map_one φ.1).symm)),
          fun h => by
            have hφσ : ∀ a : A, φ.1 (σ a) = σ (φ.1 a) := fun a =>
              congrArg (fun f : MulAut A => f a) φ.2
            have hφσ2 : ∀ a : A, φ.1 ((σ ^ 2) a) = (σ ^ 2) (φ.1 a) := fun a => by
              simp only [sq, MulAut.mul_apply, hφσ]
            rcases h with h | h | h | h
            · exact hx2 (φ.1.injective (h.trans (map_one φ.1).symm) ▸ one_mem (spanσ x1))
            · exact hx2 (φ.1.injective h ▸ Or.inr (Or.inl rfl))
            · exact hx2 (φ.1.injective (h.trans (hφσ x1).symm) ▸ Or.inr (Or.inr (Or.inl rfl)))
            · exact hx2 (φ.1.injective (h.trans (hφσ2 x1).symm) ▸ Or.inr (Or.inr (Or.inr rfl)))⟩
      -- Every `y1 ≠ 1` and `y2 ∉ spanσ y1` defines a unique `φ ∈ Cσ` with `φ x1 = y1, φ x2 = y2`.
      -- Specifically, `spanσ x1 ≃* spanσ y1` sending `x1 ↦ y1, σ x1 ↦ σ y1, σ² x1 ↦ σ² y1`!
      have hspanHom : ∀ (x y : A), x ≠ 1 → y ≠ 1 →
          ∃ f : spanσ x →* spanσ y, f ⟨x, Or.inr (Or.inl rfl)⟩ = ⟨y, Or.inr (Or.inl rfl)⟩ ∧
            (∀ a : spanσ x, (f ⟨σ a.1, by
              have h3 : (σ ^ 3) x = x := by
                have := congrArg (fun g : MulAut A => g x) hσ3; simpa using this
              rcases a.2 with h | h | h | h
              · exact Or.inl (by rw [h, map_one])
              · exact Or.inr (Or.inr (Or.inl (by rw [h])))
              · exact Or.inr (Or.inr (Or.inr (by rw [h]; simp [sq])))
              · exact Or.inr (Or.inl (by rw [h]; simpa [pow_succ, pow_zero] using h3))⟩).1 = σ (f a).1) := by
        intro x y hx hy
        have hne1 : x ≠ σ x := fun h => hx (hfpf x h.symm)
        have hne2 : x ≠ (σ ^ 2) x := fun h => by
          have h2 : σ (σ x) = x := by simpa [sq] using h.symm
          have h3 : σ x = x := by
            have := congrArg σ h2
            have hσ3x : σ (σ (σ x)) = x := by
              have := congrArg (fun g : MulAut A => g x) hσ3; simpa [pow_succ, pow_zero] using this
            rw [hσ3x] at this; exact this.symm
          exact hx (hfpf x h3)
        have hne3 : σ x ≠ (σ ^ 2) x := fun h => by
          have h2 : σ (σ x) = σ x := by simpa [sq] using h.symm
          exact hx (hfpf x (σ.injective h2))
        have hsx1 : σ x ≠ 1 := fun h => hx (σ.injective (h.trans (map_one σ).symm))
        have hs2x1 : (σ ^ 2) x ≠ 1 := fun h => hx ((σ ^ 2).injective (h.trans (map_one (σ ^ 2)).symm))
        let toFunA : A → A := fun a =>
          if a = 1 then 1 else if a = x then y else if a = σ x then σ y else (σ ^ 2) y
        have htoA1 : toFunA 1 = 1 := by simp [toFunA]
        have htoAx : toFunA x = y := by simp [toFunA, hx]
        have htoAsx : toFunA (σ x) = σ y := by simp [toFunA, hsx1, hne1.symm]
        have htoAs2x : toFunA ((σ ^ 2) x) = (σ ^ 2) y := by simp [toFunA, hs2x1, hne2.symm, hne3.symm]
        have htoAmem : ∀ a : A, toFunA a ∈ spanσ y := fun a => by
          dsimp only [toFunA]; split_ifs
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        have hmul_x : ∀ z : A, z * z = 1 := fun z => by simpa [sq] using hexp2 z
        have h12 : ∀ z : A, z * σ z = (σ ^ 2) z := fun z => by
          calc z * σ z = z * σ z * ((σ ^ 2) z * (σ ^ 2) z) := by rw [hmul_x, mul_one]
            _ = (z * σ z * (σ ^ 2) z) * (σ ^ 2) z := by group
            _ = (σ ^ 2) z := by rw [hnorm1 z, one_mul]
        have h13 : ∀ z : A, z * (σ ^ 2) z = σ z := fun z => by
          calc z * (σ ^ 2) z = (z * (σ ^ 2) z * σ z) * σ z := by rw [mul_assoc, hmul_x, mul_one]
            _ = (z * σ z * (σ ^ 2) z) * σ z := by ac_rfl
            _ = σ z := by rw [hnorm1 z, one_mul]
        have h23 : ∀ z : A, σ z * (σ ^ 2) z = z := fun z => by
          calc σ z * (σ ^ 2) z = z * (z * σ z * (σ ^ 2) z) := by rw [← mul_assoc, ← mul_assoc, hmul_x, one_mul]
            _ = z := by rw [hnorm1 z, mul_one]
        refine ⟨{ toFun := fun a => ⟨toFunA a.1, htoAmem a.1⟩
                  map_one' := Subtype.ext htoA1
                  map_mul' := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
                    apply Subtype.ext
                    change toFunA (a * b) = toFunA a * toFunA b
                    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;> rw [ha, hb]
                    · simp [htoA1]
                    · simp [htoA1, htoAx]
                    · simp [htoA1, htoAsx]
                    · simp [htoA1, htoAs2x]
                    · simp [htoA1, htoAx]
                    · rw [hmul_x, htoA1, htoAx, hmul_x]
                    · rw [h12, htoAs2x, htoAx, htoAsx, h12]
                    · rw [h13, htoAsx, htoAx, htoAs2x, h13]
                    · simp [htoA1, htoAsx]
                    · rw [mul_comm (σ x) x, h12, htoAs2x, htoAsx, htoAx, mul_comm (σ y) y, h12]
                    · rw [hmul_x, htoA1, htoAsx, hmul_x]
                    · rw [h23, htoAx, htoAsx, htoAs2x, h23]
                    · simp [htoA1, htoAs2x]
                    · rw [mul_comm ((σ ^ 2) x) x, h13, htoAsx, htoAs2x, htoAx, mul_comm ((σ ^ 2) y) y, h13]
                    · rw [mul_comm ((σ ^ 2) x) (σ x), h23, htoAx, htoAs2x, htoAsx, mul_comm ((σ ^ 2) y) (σ y), h23]
                    · rw [hmul_x, htoA1, htoAs2x, hmul_x] },
          Subtype.ext htoAx, fun ⟨a, ha⟩ => by
            have h3 : ∀ z : A, σ ((σ ^ 2) z) = z := fun z => by
              have := congrArg (fun g : MulAut A => g z) hσ3; simpa [pow_succ, pow_zero] using this
            change toFunA (σ a) = σ (toFunA a)
            rcases ha with rfl | rfl | rfl | rfl
            · rw [map_one, htoA1, map_one]
            · rw [htoAx, htoAsx]
            · rw [show σ (σ x) = (σ ^ 2) x by simp [sq], htoAs2x, htoAsx]; simp [sq]
            · rw [h3 x, htoAx, htoAs2x, h3 y]⟩
      have htoP_bij : Function.Bijective toP := by
        constructor
        · -- Injective: `φ ∈ Cσ` is uniquely determined by `(φ x1, φ x2)`
          intro φ1 φ2 h
          have h1 : φ1.1 x1 = φ2.1 x1 := congrArg (fun p : P => p.1.1) h
          have h2 : φ1.1 x2 = φ2.1 x2 := congrArg (fun p : P => p.1.2) h
          have hφσ : ∀ (φ : Cσ) (a : A), φ.1 (σ a) = σ (φ.1 a) := fun φ a =>
            congrArg (fun f : MulAut A => f a) φ.2
          have hφσ2 : ∀ (φ : Cσ) (a : A), φ.1 ((σ ^ 2) a) = (σ ^ 2) (φ.1 a) := fun φ a => by
            simp only [sq, MulAut.mul_apply, hφσ]
          apply Subtype.ext; ext a
          obtain ⟨⟨⟨v1, hv1⟩, ⟨v2, hv2⟩⟩, rfl⟩ := e12.surjective a
          change φ1.1 (v1 * v2) = φ2.1 (v1 * v2)
          rw [map_mul, map_mul]
          congr 1
          · rcases hv1 with rfl | rfl | rfl | rfl
            · simp
            · exact h1
            · rw [hφσ, hφσ, h1]
            · rw [hφσ2, hφσ2, h1]
          · rcases hv2 with rfl | rfl | rfl | rfl
            · simp
            · exact h2
            · rw [hφσ, hφσ, h2]
            · rw [hφσ2, hφσ2, h2]
        · -- Surjective: build `φ ∈ Cσ` from any `(y1, y2) ∈ P`
          rintro ⟨⟨y1, y2⟩, hy1, hy2⟩
          have hy2_ne1 : y2 ≠ 1 := fun h => hy2 (h ▸ one_mem (spanσ y1))
          obtain ⟨f1, hf1x, hf1σ⟩ := hspanHom x1 y1 hx1 hy1
          obtain ⟨f2, hf2x, hf2σ⟩ := hspanHom x2 y2 (fun h => hx2 (h ▸ one_mem (spanσ x1))) hy2_ne1
          let ψ : (spanσ x1 × spanσ x2) →* A :=
            { toFun := fun p => (f1 p.1).1 * (f2 p.2).1
              map_one' := by simp
              map_mul' := fun p q => by simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]; ac_rfl }
          let φ0 : A →* A := ψ.comp e12.symm.toMonoidHom
          -- Show `φ0` is injective (hence bijective, a `MulAut A`)
          have hdisj_y : spanσ y1 ⊓ spanσ y2 = ⊥ := by
            have hinv : ∀ a ∈ spanσ y1 ⊓ spanσ y2, σ a ∈ spanσ y1 ⊓ spanσ y2 := by
              have hinv1 : ∀ y : A, ∀ a ∈ spanσ y, σ a ∈ spanσ y := by
                intro y a ha
                have h3 : (σ ^ 3) y = y := by
                  have := congrArg (fun g : MulAut A => g y) hσ3; simpa using this
                rcases ha with rfl | rfl | rfl | rfl
                · exact Or.inl (map_one σ)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr (by simp [sq])))
                · exact Or.inr (Or.inl (by simpa [pow_succ, pow_zero] using h3))
              intro a ⟨h1, h2⟩; exact ⟨hinv1 y1 a h1, hinv1 y2 a h2⟩
            have hm := hmod3 (spanσ y1 ⊓ spanσ y2) hinv
            have hle4 := Subgroup.card_le_of_le (inf_le_left : spanσ y1 ⊓ spanσ y2 ≤ spanσ y1)
            rw [hcard_span y1 hy1] at hle4
            have hne4 : Nat.card ↥(spanσ y1 ⊓ spanσ y2) ≠ 4 := by
              intro h4'
              have heq : spanσ y1 ⊓ spanσ y2 = spanσ y2 :=
                Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hcard_span y2 hy2_ne1, h4'])
              exact hy2 ((inf_le_left : spanσ y1 ⊓ spanσ y2 ≤ spanσ y1) (heq.symm ▸ Or.inr (Or.inl rfl)))
            have hpos : 0 < Nat.card ↥(spanσ y1 ⊓ spanσ y2) := Nat.card_pos
            exact Subgroup.eq_bot_of_card_eq _ (by omega)
          have hψ_inj : Function.Injective ψ := by
            rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
            rintro ⟨v1, v2⟩ hker
            have h12 : (f1 v1).1 * (f2 v2).1 = 1 := hker
            have heq : (f1 v1).1 = (f2 v2).1 := by
              have hb2 : (f2 v2).1 * (f2 v2).1 = 1 := by simpa [sq] using hexp2 (f2 v2).1
              calc (f1 v1).1 = (f1 v1).1 * ((f2 v2).1 * (f2 v2).1) := by rw [hb2, mul_one]
                _ = ((f1 v1).1 * (f2 v2).1) * (f2 v2).1 := by group
                _ = (f2 v2).1 := by rw [h12, one_mul]
            have hmem : (f1 v1).1 ∈ spanσ y1 ⊓ spanσ y2 := ⟨(f1 v1).2, heq ▸ (f2 v2).2⟩
            rw [hdisj_y, Subgroup.mem_bot] at hmem
            have hf1_eq1 : (f1 v1).1 = 1 := hmem
            have hf2_eq1 : (f2 v2).1 = 1 := heq.symm.trans hmem
            -- `f1` and `f2` are injective (checked on the 4 elements of `spanσ x1`, `spanσ x2`)
            have hf_inj : ∀ (x y : A) (hx : x ≠ 1) (hy : y ≠ 1) (f : spanσ x →* spanσ y),
                f ⟨x, Or.inr (Or.inl rfl)⟩ = ⟨y, Or.inr (Or.inl rfl)⟩ →
                (∀ (a : spanσ x) (hsa : σ a.1 ∈ spanσ x), (f ⟨σ a.1, hsa⟩).1 = σ (f a).1) →
                ∀ v : spanσ x, (f v).1 = 1 → v = 1 := by
              intro x y hx hy f hfx hfσ ⟨v, hv⟩ hv1
              rcases hv with rfl | rfl | rfl | rfl
              · rfl
              · exact absurd (by simpa [hfx] using hv1) hy
              · have := hfσ ⟨x, Or.inr (Or.inl rfl)⟩ (Or.inr (Or.inr (Or.inl rfl)))
                rw [hv1, hfx] at this
                exact absurd (σ.injective (this.symm.trans (map_one σ).symm)) hy
              · have h1 := hfσ ⟨σ x, Or.inr (Or.inr (Or.inl rfl))⟩
                  (by show σ (σ x) ∈ spanσ x; exact Or.inr (Or.inr (Or.inr (by simp [sq]))))
                have h2 := hfσ ⟨x, Or.inr (Or.inl rfl)⟩ (Or.inr (Or.inr (Or.inl rfl)))
                have hsq : (⟨(σ ^ 2) x, Or.inr (Or.inr (Or.inr rfl))⟩ : spanσ x) =
                    ⟨σ (σ x), Or.inr (Or.inr (Or.inr (by simp [sq])))⟩ := by apply Subtype.ext; simp [sq]
                rw [hsq] at hv1
                rw [hv1, h2, hfx] at h1
                exact absurd (σ.injective (σ.injective (h1.symm.trans (map_one σ).symm) |>.trans (map_one σ).symm)) hy
            exact Prod.ext (hf_inj x1 y1 hx1 hy1 f1 hf1x (fun a _ => hf1σ a) v1 hf1_eq1)
              (hf_inj x2 y2 (fun h => hx2 (h ▸ one_mem (spanσ x1))) hy2_ne1 f2 hf2x (fun a _ => hf2σ a) v2 hf2_eq1)
          have hφ0_inj : Function.Injective φ0 := hψ_inj.comp e12.symm.injective
          let φ : MulAut A := MulEquiv.ofBijective φ0 (Finite.injective_iff_bijective.mp hφ0_inj)
          have hφ_comm : φ * σ = σ * φ := by
            ext a
            obtain ⟨⟨v1, v2⟩, rfl⟩ := e12.surjective a
            have hinv1 : ∀ y : A, ∀ b ∈ spanσ y, σ b ∈ spanσ y := by
              intro y b hb
              have h3 : (σ ^ 3) y = y := by
                have := congrArg (fun g : MulAut A => g y) hσ3; simpa using this
              rcases hb with rfl | rfl | rfl | rfl
              · exact Or.inl (map_one σ)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (by simp [sq])))
              · exact Or.inr (Or.inl (by simpa [pow_succ, pow_zero] using h3))
            have hσe : σ (e12 (v1, v2)) = e12 (⟨σ v1.1, hinv1 x1 v1.1 v1.2⟩, ⟨σ v2.1, hinv1 x2 v2.1 v2.2⟩) := by
              change σ (v1.1 * v2.1) = σ v1.1 * σ v2.1; exact map_mul σ _ _
            have hφ_eval : ∀ p : spanσ x1 × spanσ x2, φ (e12 p) = (f1 p.1).1 * (f2 p.2).1 := fun p => by
              change ψ (e12.symm (e12 p)) = _; rw [e12.symm_apply_apply]; rfl
            change φ (σ (e12 (v1, v2))) = σ (φ (e12 (v1, v2)))
            rw [hσe, hφ_eval, hφ_eval, hf1σ v1, hf2σ v2, map_mul]
          have hφ_eval : ∀ p : spanσ x1 × spanσ x2, φ (e12 p) = (f1 p.1).1 * (f2 p.2).1 := fun p => by
            change ψ (e12.symm (e12 p)) = _; rw [e12.symm_apply_apply]; rfl
          refine ⟨⟨φ, hφ_comm⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
          · have hx1e : x1 = e12 (⟨x1, Or.inr (Or.inl rfl)⟩, 1) := (mul_one x1).symm
            change φ x1 = y1
            rw [hx1e, hφ_eval, hf1x, map_one]; simp
          · have hx2e : x2 = e12 (1, ⟨x2, Or.inr (Or.inl rfl)⟩) := (one_mul x2).symm
            change φ x2 = y2
            rw [hx2e, hφ_eval, hf2x, map_one]; simp
      have hcardP : Nat.card P = 180 := by
        rw [Nat.card_eq_fintype_card]
        have heq : Fintype.card P =
            ∑ y1 ∈ (Finset.univ.erase (1 : A)), (Finset.univ.filter (fun y2 : A => y2 ∉ spanσ y1)).card := by
          rw [Fintype.card_subtype]
          let emb : (Σ _ : A, A) ↪ A × A :=
            ⟨fun s => (s.1, s.2), fun s1 s2 h => by
              cases s1; cases s2; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩
          have : (Finset.univ.filter (fun p : A × A => p.1 ≠ 1 ∧ p.2 ∉ spanσ p.1)) =
              ((Finset.univ.erase (1 : A)).sigma (fun y1 => Finset.univ.filter (fun y2 : A => y2 ∉ spanσ y1))).map emb := by
            ext ⟨y1, y2⟩; simp [emb, Finset.mem_sigma]
          rw [this, Finset.card_map, Finset.card_sigma]
        rw [heq]
        have h12 : ∀ y1 ∈ (Finset.univ.erase (1 : A)),
            (Finset.univ.filter (fun y2 : A => y2 ∉ spanσ y1)).card = 12 := by
          intro y1 hy1
          have hy1_ne : y1 ≠ 1 := (Finset.mem_erase.mp hy1).1
          have hc4 := hcard_span y1 hy1_ne
          have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset A))
            (p := fun y2 : A => y2 ∈ spanσ y1)
          have hmem4 : (Finset.univ.filter (fun y2 : A => y2 ∈ spanσ y1)).card = 4 := by
            have h4f : (spanσ y1).carrier.toFinset.card = 4 := by
              rw [Set.toFinset_card (spanσ y1).carrier, ← hc4, Nat.card_eq_fintype_card]
              exact Fintype.card_congr (Equiv.refl _)
            have : Finset.univ.filter (fun y2 : A => y2 ∈ spanσ y1) = (spanσ y1).carrier.toFinset := by
              ext y; simp
            rw [this, h4f]
          have h16f : (Finset.univ : Finset A).card = 16 := by
            rw [Finset.card_univ, ← Nat.card_eq_fintype_card, h16]
          omega
        rw [Finset.sum_congr rfl h12, Finset.sum_const, smul_eq_mul,
          Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ,
          ← Nat.card_eq_fintype_card, h16]
      have hcardCσ : Nat.card Cσ = 180 := (Nat.card_congr (Equiv.ofBijective toP htoP_bij)).trans hcardP
      rw [hcardCσ] at hidx_dvd
      have h24 : ρ.ker.index ≠ 24 := fun h => by rw [h] at hidx_dvd; revert hidx_dvd; decide
      have h48 : ρ.ker.index ≠ 48 := fun h => by rw [h] at hidx_dvd; revert hidx_dvd; decide
      exact glQ8_le_of_normal_index_not_24_48 ρ.ker h24 h48
    · -- Case `C₄²`: `∃ x₁ : A, x₁ ^ 2 ≠ 1`. Let `W = { a : A | a ^ 2 = 1 }`.
      -- Then `|W| = 4`, `A` is generated by `x₁` and `σ x₁`, so `φ ∈ Cσ` is uniquely determined by `φ x₁ ∈ A \ W`,
      -- giving `|Cσ| ≤ 12 < 24`!
      push Not at hexp2
      obtain ⟨x1, hx1⟩ := hexp2
      let W : Subgroup A :=
        { carrier := { a | a ^ 2 = 1 }
          one_mem' := one_pow 2
          mul_mem' := fun ha hb => by show (_ * _) ^ 2 = 1; rw [mul_pow, ha, hb, mul_one]
          inv_mem' := fun ha => by show _⁻¹ ^ 2 = 1; rw [inv_pow, ha, inv_one] }
      have hW_inv : ∀ a ∈ W, σ a ∈ W := fun a ha => by
        show (σ a) ^ 2 = 1; rw [← map_pow, ha, map_one]
      have hW_mod3 := hmod3 W hW_inv
      have hW_dvd : Nat.card W ∣ 16 := by
        have := Subgroup.card_subgroup_dvd_card W; rwa [h16] at this
      have hW_ne1 : Nat.card W ≠ 1 := by
        haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
        have h2dvd : 2 ∣ Nat.card A := by rw [h16]; decide
        obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card 2
          (by rwa [← Nat.card_eq_fintype_card] : 2 ∣ Fintype.card A)
        have hwW : w ∈ W := by show w ^ 2 = 1; rw [← hw, pow_orderOf_eq_one]
        have hw1 : w ≠ 1 := fun h => by rw [h, orderOf_one] at hw; omega
        haveI : Nontrivial W := ⟨⟨⟨w, hwW⟩, 1, fun h => hw1 (congrArg Subtype.val h)⟩⟩
        have := Finite.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial W)
        omega
      have hW_ne16 : Nat.card W ≠ 16 := by
        intro h16W
        have htop : W = ⊤ := Subgroup.eq_top_of_card_eq W (by rw [h16W, h16])
        have hx1W : x1 ∈ W := by rw [htop]; exact Subgroup.mem_top x1
        exact hx1 hx1W
      have hW4 : Nat.card W = 4 := by
        have hposW : 0 < Nat.card W := Nat.card_pos
        rcases hW_dvd with ⟨k, hk⟩; have : k ≤ 16 := by nlinarith
        interval_cases k <;> omega
      -- Show `A` is generated by `{x1, σ x1}` (so `φ ∈ Cσ` is uniquely determined by `φ x1 ∉ W`).
      let H : Subgroup A := Subgroup.closure {x1, σ x1}
      have hH_top : H = ⊤ := by
        -- `x1 ^ 2` and `(σ x1) ^ 2 = σ (x1 ^ 2)` are distinct non-identity elements of `W ∩ H`, so `|W ∩ H| ≥ 3`, hence `W ≤ H`.
        have hx1_sq_mem : x1 ^ 2 ∈ W := by
          -- Every element of `A` has `a^4 = 1`? Check: `a^2 ∈ W` because `|A / W| = 4` and `A / W` has a fpf `C₃`-action,
          -- so `A / W` has exponent 2 (`a^2 ∈ W` for all `a ∈ A`)!
          have hq4 : Nat.card (A ⧸ W) = 4 := by
            have hm := Subgroup.card_mul_index W
            rw [hW4, h16, ← card_quotient_eq_index] at hm; omega
          -- `σ` induces a fpf automorphism of order 3 on `A ⧸ W` (order 4), so all 3 non-identity elements have the same order, hence order 2!
          have hq_exp2 : ∀ q : A ⧸ W, q ^ 2 = 1 := by
            intro q
            by_cases hq1 : q = 1
            · rw [hq1, one_pow]
            · -- If `q^2 ≠ 1`, then `q` has order 4, so `A ⧸ W` is cyclic of order 4, which has only 1 element of order 2,
              -- fixed by `σ`, impossible!
              have hord_dvd : orderOf q ∣ 4 := by
                have := orderOf_dvd_card (x := q); rwa [← Nat.card_eq_fintype_card, hq4] at this
              have hne4 : orderOf q ≠ 4 := by
                intro hord4
                -- `q^2` is the unique element of order 2 in `A ⧸ W`, so `σ` fixes `q^2`, hence `q^2 = 1`!
                let σQ : MulAut (A ⧸ W) :=
                  { toFun := QuotientGroup.map W W σ.toMonoidHom (fun a ha => hW_inv a ha)
                    invFun := QuotientGroup.map W W σ.symm.toMonoidHom (fun a ha => by
                      show (σ.symm a) ^ 2 = 1
                      apply σ.injective; rw [map_pow, MulEquiv.apply_symm_apply, ha, map_one])
                    left_inv := fun z => by
                      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective z
                      change QuotientGroup.mk (σ.symm (σ a)) = QuotientGroup.mk a; simp
                    right_inv := fun z => by
                      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective z
                      change QuotientGroup.mk (σ (σ.symm a)) = QuotientGroup.mk a; simp
                    map_mul' := map_mul _ }
                have hσQ_ord : orderOf (σQ (q ^ 2)) = 2 := by
                  rw [MulEquiv.orderOf_eq, orderOf_pow' q (by decide), hord4]; decide
                have hq2_ord : orderOf (q ^ 2) = 2 := by
                  rw [orderOf_pow' q (by decide), hord4]; decide
                -- In a cyclic group of order 4 (`⟨q⟩`), `q^2` is the unique element of order 2!
                have hgen_q : ∀ z : A ⧸ W, z = 1 ∨ z = q ∨ z = q ^ 2 ∨ z = q ^ 3 := by
                  intro z
                  have hcyc : Subgroup.zpowers q = ⊤ :=
                    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord4, hq4])
                  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hcyc.symm ▸ Subgroup.mem_top z)
                  have hk : q ^ k = q ^ (k % (4 : ℤ)) := by
                    have h := zpow_mod_orderOf q k
                    rw [hord4] at h; exact h.symm
                  rw [hk]
                  have hge : 0 ≤ k % (4 : ℤ) := Int.emod_nonneg k (by decide)
                  have hlt : k % (4 : ℤ) < 4 := Int.emod_lt_of_pos k (by decide)
                  interval_cases m : k % (4 : ℤ)
                  · left; simp
                  · right; left; simp
                  · right; right; left; norm_cast
                  · right; right; right; norm_cast
                have hfix : σQ (q ^ 2) = q ^ 2 := by
                  rcases hgen_q (σQ (q ^ 2)) with h | h | h | h
                  · rw [h, orderOf_one] at hσQ_ord; omega
                  · rw [h, hord4] at hσQ_ord; omega
                  · exact h
                  · have : orderOf (q ^ 3) = 4 := by
                      rw [orderOf_pow' q (by decide), hord4]; decide
                    rw [h, this] at hσQ_ord; omega
                -- Lift `q^2` to `a ∈ A`: `σ a * a⁻¹ ∈ W`, so `a * σ a * σ² a = 1` gives `a^3 ∈ W`, hence `a ∈ W`, so `q^2 = 1`!
                obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (q ^ 2)
                have hσa : (QuotientGroup.mk (σ a) : A ⧸ W) = QuotientGroup.mk a := by
                  have : σQ (QuotientGroup.mk a) = QuotientGroup.mk a := by rw [ha]; exact hfix
                  exact this
                have h3a : (QuotientGroup.mk a : A ⧸ W) ^ 3 = 1 := by
                  have h1 : (QuotientGroup.mk (a * σ a * (σ ^ 2) a) : A ⧸ W) = 1 := by
                    rw [hnorm1 a]; rfl
                  have hσ2a : (QuotientGroup.mk ((σ ^ 2) a) : A ⧸ W) = QuotientGroup.mk a := by
                    have : σQ (QuotientGroup.mk (σ a)) = σQ (QuotientGroup.mk a) := congrArg σQ hσa
                    simpa [sq, σQ] using this.trans hσa
                  simp only [QuotientGroup.mk_mul, hσa, hσ2a] at h1
                  simpa [pow_succ, pow_zero, mul_assoc] using h1
                rw [ha] at h3a
                have hq4_eq : (q ^ 2) ^ 2 = 1 := by
                  rw [← pow_mul, show 2 * 2 = 4 from rfl, ← hord4, pow_orderOf_eq_one]
                have hq2_1 : q ^ 2 = 1 := by
                  calc q ^ 2 = (q ^ 2) ^ 3 * ((q ^ 2) ^ 2)⁻¹ := by group
                    _ = 1 := by rw [h3a, hq4_eq]; simp
                rw [hq2_1, orderOf_one] at hq2_ord; omega
              have hne1 : orderOf q ≠ 1 := fun h => hq1 (orderOf_eq_one_iff.mp h)
              have hpos_q : 0 < orderOf q := orderOf_pos q
              rcases hord_dvd with ⟨m, hm⟩; have : m ≤ 4 := by nlinarith
              have hord2 : orderOf q = 2 := by interval_cases m <;> omega
              rw [← hord2, pow_orderOf_eq_one]
          have := hq_exp2 (QuotientGroup.mk x1)
          rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at this
          exact this
        have hx1H : x1 ∈ H := Subgroup.subset_closure (by simp)
        have hsx1H : σ x1 ∈ H := Subgroup.subset_closure (by simp)
        have hW_le_H : W ≤ H := by
          have h1 : x1 ^ 2 ∈ W ⊓ H := ⟨hx1_sq_mem, pow_mem hx1H 2⟩
          have h2 : (σ x1) ^ 2 ∈ W ⊓ H := ⟨by rw [← map_pow]; exact hW_inv _ hx1_sq_mem, pow_mem hsx1H 2⟩
          have hne : x1 ^ 2 ≠ (σ x1) ^ 2 := fun h => by
            rw [← map_pow] at h; exact hx1 (hfpf (x1 ^ 2) h.symm)
          have hsne1 : (σ x1) ^ 2 ≠ 1 := fun h => by
            rw [← map_pow] at h; exact hx1 (σ.injective (h.trans (map_one σ).symm))
          have hgt2 : 2 < Nat.card ↥(W ⊓ H) := by
            haveI : Fintype ↥(W ⊓ H) := Fintype.ofFinite _
            let S : Finset ↥(W ⊓ H) := {1, ⟨x1 ^ 2, h1⟩, ⟨(σ x1) ^ 2, h2⟩}
            have hS3 : S.card = 3 := by
              dsimp only [S]
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [Subtype.ext_iff, hne]
              · simp [Subtype.ext_iff, hx1.symm, hsne1.symm]
            have := Finset.card_le_univ S; rw [hS3, ← Nat.card_eq_fintype_card] at this; omega
          have hdvd4 : Nat.card ↥(W ⊓ H) ∣ 4 := by
            have h := Subgroup.card_subgroup_dvd_card ((W ⊓ H).subgroupOf W)
            rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv, hW4] at h; exact h
          have hcard4 : Nat.card ↥(W ⊓ H) = 4 := by
            rcases hdvd4 with ⟨k, hk⟩; have : k ≤ 4 := by nlinarith
            interval_cases k <;> omega
          have heq : W ⊓ H = W := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hW4, hcard4])
          rw [← heq]; exact inf_le_right
        -- Now `W ≤ H`, and `x1, σ x1` have distinct non-trivial cosets in `A ⧸ W` (order 4), so `H = ⊤`!
        have hx1_notW : x1 ∉ W := hx1
        have hsx1_notW : σ x1 ∉ W := fun h => hx1 (σ.injective (by
          show σ (x1 ^ 2) = σ 1; rw [map_pow, map_one]; exact h))
        have hcos_ne : (QuotientGroup.mk x1 : A ⧸ W) ≠ QuotientGroup.mk (σ x1) := by
          intro h
          have hmem : x1⁻¹ * σ x1 ∈ W := QuotientGroup.eq.mp h
          have hsq : (x1⁻¹ * σ x1) ^ 2 = 1 := hmem
          rw [mul_pow, inv_pow, ← map_pow] at hsq
          have heq : σ (x1 ^ 2) = x1 ^ 2 := by
            calc σ (x1 ^ 2) = x1 ^ 2 * ((x1 ^ 2)⁻¹ * σ (x1 ^ 2)) := by group
              _ = x1 ^ 2 := by rw [hsq, mul_one]
          exact hx1 (hfpf (x1 ^ 2) heq)
        have hH_gt8 : 8 < Nat.card H := by
          -- `H ⧸ W.subgroupOf H` has at least 3 distinct elements (`1, x1, σ x1`), and its order divides 4, hence = 4!
          haveI : (W.subgroupOf H).Normal := Subgroup.normal_subgroupOf
          have hgt2 : 2 < Nat.card (H ⧸ W.subgroupOf H) := by
            haveI : Fintype (H ⧸ W.subgroupOf H) := Fintype.ofFinite _
            let e1 : H ⧸ W.subgroupOf H := 1
            let e2 : H ⧸ W.subgroupOf H := QuotientGroup.mk ⟨x1, hx1H⟩
            let e3 : H ⧸ W.subgroupOf H := QuotientGroup.mk ⟨σ x1, hsx1H⟩
            let S : Finset (H ⧸ W.subgroupOf H) := {e1, e2, e3}
            have hne12 : e1 ≠ e2 := fun h => hx1_notW ((QuotientGroup.eq_one_iff (N := W.subgroupOf H) ⟨x1, hx1H⟩).mp h.symm)
            have hne13 : e1 ≠ e3 := fun h => hsx1_notW ((QuotientGroup.eq_one_iff (N := W.subgroupOf H) ⟨σ x1, hsx1H⟩).mp h.symm)
            have hne23 : e2 ≠ e3 := fun h => by
              have hmem : (⟨x1, hx1H⟩ : H)⁻¹ * ⟨σ x1, hsx1H⟩ ∈ W.subgroupOf H := QuotientGroup.eq.mp h
              exact hcos_ne (QuotientGroup.eq.mpr hmem)
            have hS3 : S.card = 3 := by
              dsimp only [S]
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hne23]
              · simp [hne12, hne13]
            have := Finset.card_le_univ S; rw [hS3, ← Nat.card_eq_fintype_card] at this; omega
          have hm := Subgroup.card_mul_index (W.subgroupOf H)
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hW_le_H).toEquiv, hW4,
            ← card_quotient_eq_index] at hm
          omega
        have hdvd16 : Nat.card H ∣ 16 := by
          have := Subgroup.card_subgroup_dvd_card H; rwa [h16] at this
        have hcard16 : Nat.card H = 16 := by
          rcases hdvd16 with ⟨k, hk⟩; have : k ≤ 16 := by nlinarith
          interval_cases k <;> omega
        exact Subgroup.eq_top_of_card_eq H (by rw [hcard16, h16])
      -- Hence `φ ↦ φ x1` injects `Cσ` into `{ a : A // a ∉ W }` (size `16 - 4 = 12`).
      let f : Cσ → { a : A // a ∉ W } := fun φ =>
        ⟨φ.1 x1, fun h => hx1 (φ.1.injective (by rw [map_pow, map_one]; exact h))⟩
      have hinj : Function.Injective f := by
        intro φ1 φ2 h
        have hx1_eq : φ1.1 x1 = φ2.1 x1 := congrArg Subtype.val h
        have hsx1_eq : φ1.1 (σ x1) = φ2.1 (σ x1) := by
          have h1 := congrArg (fun g : MulAut A => g x1) φ1.2
          have h2 := congrArg (fun g : MulAut A => g x1) φ2.2
          exact h1.trans ((congrArg σ hx1_eq).trans h2.symm)
        have heq_on_H : ∀ a ∈ H, φ1.1 a = φ2.1 a := by
          intro a ha
          refine Subgroup.closure_induction ?_ (by simp) (fun x y _ _ hx hy => by simp [hx, hy])
            (fun x _ hx => by simp [hx]) ha
          rintro y (rfl | rfl)
          · exact hx1_eq
          · exact hsx1_eq
        apply Subtype.ext; ext a
        exact heq_on_H a (hH_top.symm ▸ Subgroup.mem_top a)
      have hle12 : Nat.card Cσ ≤ 12 := by
        have hle := Nat.card_le_card_of_injective f hinj
        have h12 : Nat.card { a : A // a ∉ W } = 12 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
          have hW4' : Fintype.card { a : A // a ∈ W } = 4 := by rwa [← Nat.card_eq_fintype_card]
          have h16' : Fintype.card A = 16 := by rwa [← Nat.card_eq_fintype_card]
          omega
        omega
      have hidx_le : ρ.ker.index ≤ 12 := (Nat.le_of_dvd Nat.card_pos hidx_dvd).trans hle12
      exact glQ8_le_of_normal_index_not_24_48 ρ.ker (by omega) (by omega)

set_option maxHeartbeats 1200000 in
/-- **Main maximality theorem for `d_K = -1147`**:
If `G / N ≃* GL₂(𝔽₃) × C₃` with `|N| ≤ 22`, `|G_E^ab| = 3`, `|G_{K₁}^ab| = 3`, and
`|G_{K₂}^ab| = 4`, then `|N| = 1` and `G ≃* GL₂(𝔽₃) × C₃`. -/
theorem yamamura1147_maximality {G : Type*} [Group G] [Finite G]
    (π : G →* TargetG144) (hπ : Function.Surjective π)
    (hN_le : Nat.card π.ker ≤ 22)
    (hGE : Nat.card (Abelianization (Subgroup.comap π ((⊥ : Subgroup GL2F3).prod ⊤))) = 3)
    (hGK1 : Nat.card (Abelianization (Subgroup.comap π (glSL2.prod ⊥))) = 3)
    (hGK2 : Nat.card (Abelianization (Subgroup.comap π (glQ8.prod ⊥))) = 4) :
    Nat.card π.ker = 1 ∧ Nonempty (G ≃* TargetG144) := by
  suffices hN1 : Nat.card π.ker = 1 by
    refine ⟨hN1, ⟨MulEquiv.ofBijective π ⟨?_, hπ⟩⟩⟩
    rw [← MonoidHom.ker_eq_bot_iff]
    exact Subgroup.eq_bot_of_card_eq π.ker hN1
  by_contra hN_ne1
  classical
  have hN_pos : 0 < Nat.card π.ker := Nat.card_pos
  have hN_gt1 : 1 < Nat.card π.ker := by omega
  -- Step 1: `A = N^ab` is nontrivial with `1 < |A| ≤ 22`.
  let N := π.ker
  have hA_gt1 : 1 < Nat.card (Abelianization N) := ab_nontrivial_of_card_le_22 hN_gt1 hN_le
  -- Quotient `G` by `K0 = map N.subtype (commutator N)` (normal in `G`, since `commutator N` is characteristic in `N ⊴ G`).
  let K0 : Subgroup G := (commutator N).map N.subtype
  have hK0_le_N : K0 ≤ N := by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  haveI : K0.Normal := by
    refine ⟨fun k hk g => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hk
    have hconjN : g * x.1 * g⁻¹ ∈ N := Subgroup.Normal.conj_mem inferInstance x.1 x.2 g
    refine ⟨⟨g * x.1 * g⁻¹, hconjN⟩, ?_, rfl⟩
    -- Conjugation by `g` is an automorphism of `N`, so it preserves `commutator N`.
    let conjG : N ≃* N :=
      { toFun := fun n => ⟨g * n.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance n.1 n.2 g⟩
        invFun := fun n => ⟨g⁻¹ * n.1 * g, by
          have := Subgroup.Normal.conj_mem inferInstance n.1 n.2 g⁻¹; simpa using this⟩
        left_inv := fun ⟨n, _⟩ => by apply Subtype.ext; group
        right_inv := fun ⟨n, _⟩ => by apply Subtype.ext; group
        map_mul' := fun ⟨a, _⟩ ⟨b, _⟩ => by
          apply Subtype.ext
          change g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹)
          group }
    have : conjG x ∈ (commutator N).map conjG.toMonoidHom := ⟨x, hx, rfl⟩
    have hle_comm : (commutator N).map conjG.toMonoidHom ≤ commutator N := by
      rw [Subgroup.map_le_iff_le_comap, commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, map_commutatorElement]
      exact Subgroup.subset_closure ⟨conjG a, conjG b, rfl⟩
    exact hle_comm this
  -- Pass to `G' = G ⧸ K0` with normal abelian subgroup `A = N ⧸ K0` (isomorphic to `Abelianization N`).
  let G' := G ⧸ K0
  let π' : G' →* TargetG144 := QuotientGroup.lift K0 π (fun g hg => hK0_le_N hg)
  have hπ' : Function.Surjective π' := fun t => by
    obtain ⟨g, rfl⟩ := hπ t; exact ⟨QuotientGroup.mk g, rfl⟩
  let A := π'.ker
  have hA_ab : ∀ a b : A, a * b = b * a := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨a0, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b0, rfl⟩ := QuotientGroup.mk_surjective b
    have ha0 : a0 ∈ N := ha
    have hb0 : b0 ∈ N := hb
    apply Subtype.ext
    change (QuotientGroup.mk (a0 * b0) : G') = QuotientGroup.mk (b0 * a0)
    rw [QuotientGroup.eq]
    have hcomm : (a0 * b0)⁻¹ * (b0 * a0) = b0⁻¹ * a0⁻¹ * b0 * a0 := by group
    rw [hcomm]
    refine ⟨⟨b0⁻¹ * a0⁻¹ * b0 * a0, mul_mem (mul_mem (mul_mem (inv_mem hb0) (inv_mem ha0)) hb0) ha0⟩, ?_, rfl⟩
    have h1 : (⟨b0⁻¹ * a0⁻¹ * b0 * a0, mul_mem (mul_mem (mul_mem (inv_mem hb0) (inv_mem ha0)) hb0) ha0⟩ : N) =
        (⟨b0⁻¹, inv_mem hb0⟩ : N) * (⟨a0⁻¹, inv_mem ha0⟩ : N) * (⟨b0⁻¹, inv_mem hb0⟩ : N)⁻¹ * (⟨a0⁻¹, inv_mem ha0⟩ : N)⁻¹ := by
      apply Subtype.ext
      change b0⁻¹ * a0⁻¹ * b0 * a0 = b0⁻¹ * a0⁻¹ * (b0⁻¹)⁻¹ * (a0⁻¹)⁻¹
      group
    rw [h1, ← commutatorElement_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  letI : CommGroup A := { (inferInstance : Group A) with mul_comm := hA_ab }
  -- `|A| = |Abelianization N|`, so `1 < |A| ≤ 22`.
  have hA_card_eq : Nat.card A = Nat.card (Abelianization N) := by
    let f : N →* A :=
      { toFun := fun n => ⟨QuotientGroup.mk n.1, n.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hf_surj : Function.Surjective f := by
      rintro ⟨a, ha⟩
      obtain ⟨a0, rfl⟩ := QuotientGroup.mk_surjective a
      exact ⟨⟨a0, ha⟩, rfl⟩
    have hf_ker : f.ker = commutator N := by
      ext x; simp only [MonoidHom.mem_ker, Subtype.ext_iff, f, MonoidHom.coe_mk, OneHom.coe_mk]
      change (QuotientGroup.mk x.1 : G') = 1 ↔ x ∈ commutator N
      rw [QuotientGroup.eq_one_iff]
      constructor
      · rintro ⟨y, hy, hyx⟩
        have : y = x := Subtype.ext hyx; rwa [← this]
      · intro hx; exact ⟨x, hx, rfl⟩
    have heq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
    rw [← heq]
    exact Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hf_ker).toEquiv
  have hA_gt1' : 1 < Nat.card A := by rwa [hA_card_eq]
  have hA_le22 : Nat.card A ≤ 22 := by
    rw [hA_card_eq]
    exact (Subgroup.card_quotient_dvd_card (commutator N) |> Nat.le_of_dvd Nat.card_pos).trans hN_le
  -- Abelianization bounds transfer to `G'`!
  have hab_dvd_of_quot : ∀ (H : Subgroup TargetG144),
      Nat.card (Abelianization (Subgroup.comap π' H)) ∣
      Nat.card (Abelianization (Subgroup.comap π H)) := by
    intro H
    let q : Subgroup.comap π H →* Subgroup.comap π' H :=
      { toFun := fun x => ⟨QuotientGroup.mk x.1, x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hq_surj : Function.Surjective q := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨⟨x, hy⟩, rfl⟩
    let qab : Subgroup.comap π H →* Abelianization (Subgroup.comap π' H) :=
      Abelianization.of.comp q
    have hqab_surj : Function.Surjective qab := fun z => by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective (s := commutator _) z
      obtain ⟨x, rfl⟩ := hq_surj y
      exact ⟨x, rfl⟩
    have hr := card_range_dvd_card_abelianization qab
    rw [MonoidHom.range_eq_top.mpr hqab_surj, Nat.card_congr Subgroup.topEquiv.toEquiv] at hr
    exact hr
  have hGE' : Nat.card (Abelianization (Subgroup.comap π' ((⊥ : Subgroup GL2F3).prod ⊤))) ∣ 3 := by
    have h := hab_dvd_of_quot ((⊥ : Subgroup GL2F3).prod ⊤); rwa [hGE] at h
  have hGK1' : Nat.card (Abelianization (Subgroup.comap π' (glSL2.prod ⊥))) ∣ 3 := by
    have h := hab_dvd_of_quot (glSL2.prod ⊥); rwa [hGK1] at h
  have hGK2' : Nat.card (Abelianization (Subgroup.comap π' (glQ8.prod ⊥))) ∣ 4 := by
    have h := hab_dvd_of_quot (glQ8.prod ⊥); rwa [hGK2] at h
  -- Helper: conjugation action of `TargetG144` on the normal abelian subgroup `A = π'.ker`.
  let act : TargetG144 →* MulAut A :=
    { toFun := fun t =>
        let g := (hπ' t).choose
        { toFun := fun a => ⟨g * a.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance a.1 a.2 g⟩
          invFun := fun a => ⟨g⁻¹ * a.1 * g, by
            have := Subgroup.Normal.conj_mem inferInstance a.1 a.2 g⁻¹; rwa [inv_inv] at this⟩
          left_inv := fun ⟨a, _⟩ => by apply Subtype.ext; change g⁻¹ * (g * a * g⁻¹) * g = a; group
          right_inv := fun ⟨a, _⟩ => by apply Subtype.ext; change g * (g⁻¹ * a * g) * g⁻¹ = a; group
          map_mul' := fun ⟨a, _⟩ ⟨b, _⟩ => by
            apply Subtype.ext; change g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹); group }
      map_one' := by
        ext a
        have hg : (hπ' 1).choose ∈ A := (hπ' 1).choose_spec
        change (hπ' 1).choose * a.1 * (hπ' 1).choose⁻¹ = a.1
        have hcomm : (hπ' 1).choose * a.1 = a.1 * (hπ' 1).choose :=
          congrArg Subtype.val (hA_ab ⟨_, hg⟩ a)
        calc (hπ' 1).choose * a.1 * (hπ' 1).choose⁻¹
            = a.1 * (hπ' 1).choose * (hπ' 1).choose⁻¹ := by rw [hcomm]
          _ = a.1 := by group
      map_mul' := fun t1 t2 => by
        ext a
        let g1 := (hπ' t1).choose
        let g2 := (hπ' t2).choose
        let g12 := (hπ' (t1 * t2)).choose
        have hg1 : π' g1 = t1 := (hπ' t1).choose_spec
        have hg2 : π' g2 = t2 := (hπ' t2).choose_spec
        have hg12 : π' g12 = t1 * t2 := (hπ' (t1 * t2)).choose_spec
        have hdiff : g12⁻¹ * (g1 * g2) ∈ A := by
          change π' (g12⁻¹ * (g1 * g2)) = 1
          rw [map_mul, map_inv, map_mul, hg1, hg2, hg12, inv_mul_cancel]
        change g12 * a.1 * g12⁻¹ = g1 * (g2 * a.1 * g2⁻¹) * g1⁻¹
        have hcomm : (g12⁻¹ * (g1 * g2)) * a.1 = a.1 * (g12⁻¹ * (g1 * g2)) :=
          congrArg Subtype.val (hA_ab ⟨_, hdiff⟩ a)
        calc g12 * a.1 * g12⁻¹
            = g12 * ((g12⁻¹ * (g1 * g2)) * a.1 * (g12⁻¹ * (g1 * g2))⁻¹) * g12⁻¹ := by
                rw [hcomm]; group
          _ = g1 * (g2 * a.1 * g2⁻¹) * g1⁻¹ := by group }
  have hact_eq : ∀ (g : G') (a : A), (act (π' g) a).1 = g * a.1 * g⁻¹ := by
    intro g a
    let g0 := (hπ' (π' g)).choose
    have hg0 : π' g0 = π' g := (hπ' (π' g)).choose_spec
    have hdiff : g0⁻¹ * g ∈ A := by
      change π' (g0⁻¹ * g) = 1
      rw [map_mul, map_inv, hg0, inv_mul_cancel]
    have hcomm : (g0⁻¹ * g) * a.1 = a.1 * (g0⁻¹ * g) := congrArg Subtype.val (hA_ab ⟨_, hdiff⟩ a)
    change g0 * a.1 * g0⁻¹ = g * a.1 * g⁻¹
    calc g0 * a.1 * g0⁻¹ = g0 * ((g0⁻¹ * g) * a.1 * (g0⁻¹ * g)⁻¹) * g0⁻¹ := by rw [hcomm]; group
      _ = g * a.1 * g⁻¹ := by group
  -- Pick a prime `p ∣ |A|`!
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card A ≠ 1)
  haveI : Fact (Nat.Prime p) := ⟨hp_prime⟩
  -- Decompose `A` into its `p`-part `A_p` and `p'`-part `O_{p'}(A)` (characteristic in `A`, hence normal in `G'`).
  -- Let `A_p = { a ∈ A | ∃ k, a ^ (p^k) = 1 }` and `O = { a ∈ A | p ∤ orderOf a }`.
  -- Actually, even simpler: take the `p`-Sylow subgroup `Ap` of `A` and its complement `O` (the subgroup of elements of order coprime to `p`)!
  let O : Subgroup G' :=
    { carrier := { x | ∃ hx : x ∈ A, Nat.Coprime (orderOf (⟨x, hx⟩ : A)) p }
      one_mem' := ⟨one_mem A, by simp⟩
      mul_mem' := by
        rintro x y ⟨hx, hcx⟩ ⟨hy, hcy⟩
        refine ⟨mul_mem hx hy, ?_⟩
        have hdvd : orderOf (⟨x * y, mul_mem hx hy⟩ : A) ∣ orderOf (⟨x, hx⟩ : A) * orderOf (⟨y, hy⟩ : A) := by
          rw [orderOf_dvd_iff_pow_eq_one]
          have hxy : (⟨x * y, mul_mem hx hy⟩ : A) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
          rw [hxy, mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, one_mul,
            mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
        exact (hcx.mul_left hcy).coprime_dvd_left hdvd
      inv_mem' := by
        rintro x ⟨hx, hcx⟩
        refine ⟨inv_mem hx, ?_⟩
        have : orderOf (⟨x⁻¹, inv_mem hx⟩ : A) = orderOf (⟨x, hx⟩ : A) := by
          change orderOf (⟨x, hx⟩ : A)⁻¹ = _; exact orderOf_inv _
        rwa [this] }
  have hO_le_A : O ≤ A := fun _ hx => hx.1
  haveI : O.Normal :=
    { conj_mem := fun x hxO g => by
        rcases hxO with ⟨hx, hcx⟩
        have hgx : g * x * g⁻¹ ∈ A := (inferInstance : A.Normal).conj_mem x hx g
        refine ⟨hgx, ?_⟩
        have heq : (⟨g * x * g⁻¹, hgx⟩ : A) = act (π' g) ⟨x, hx⟩ := Subtype.ext (hact_eq g ⟨x, hx⟩).symm
        rw [heq, MulEquiv.orderOf_eq]; exact hcx }
  -- Pass to `G'' = G' ⧸ O`: its kernel `Ap = π''.ker` is a nontrivial abelian `p`-group with `|Ap| ∣ |A| ≤ 22`!
  let G'' := G' ⧸ O
  let π'' : G'' →* TargetG144 := QuotientGroup.lift O π' (fun g hg => hO_le_A hg)
  have hπ'' : Function.Surjective π'' := fun t => by
    obtain ⟨g, rfl⟩ := hπ' t; exact ⟨QuotientGroup.mk g, rfl⟩
  let Ap := π''.ker
  have hAp_ab : ∀ a b : Ap, a * b = b * a := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨a0, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b0, rfl⟩ := QuotientGroup.mk_surjective b
    apply Subtype.ext
    change (QuotientGroup.mk (a0 * b0) : G'') = QuotientGroup.mk (b0 * a0)
    have hcomm : a0 * b0 = b0 * a0 := congrArg Subtype.val (hA_ab ⟨a0, ha⟩ ⟨b0, hb⟩)
    rw [hcomm]
  letI : CommGroup Ap := { (inferInstance : Group Ap) with mul_comm := hAp_ab }
  have hAp_pgrp : IsPGroup p Ap := by
    rw [IsPGroup.iff_orderOf]
    rintro ⟨a, ha⟩
    obtain ⟨a0, rfl⟩ := QuotientGroup.mk_surjective a
    -- Write `orderOf ⟨a0, ha⟩ = p^k * m` with `Coprime m p`; then `a0^(p^k) ∈ O`, so `(mk a0)^(p^k) = 1`!
    let d := orderOf (⟨a0, ha⟩ : A)
    have hd_pos : 0 < d := orderOf_pos _
    let k := d.factorization p
    let m := d / p ^ k
    have hpk_dvd : p ^ k ∣ d := Nat.ordProj_dvd d p
    have hdm : p ^ k * m = d := Nat.mul_div_cancel' hpk_dvd
    have hm_cop : Nat.Coprime m p := by
      have hndvd : ¬ p ∣ m := by
        intro hpm
        have : p ^ (k + 1) ∣ d := by
          rcases hpm with ⟨r, hr⟩
          exact ⟨r, by rw [pow_succ, ← hdm, hr]; ring⟩
        have hle := Nat.Prime.pow_dvd_iff_le_factorization hp_prime hd_pos.ne' |>.mp this
        omega
      exact (hp_prime.coprime_iff_not_dvd.mpr hndvd).symm
    have hpow_mem : a0 ^ (p ^ k) ∈ O := by
      refine ⟨pow_mem ha (p ^ k), ?_⟩
      have hord_dvd : orderOf (⟨a0 ^ (p ^ k), pow_mem ha (p ^ k)⟩ : A) ∣ m := by
        rw [orderOf_dvd_iff_pow_eq_one]
        apply Subtype.ext
        rw [Subgroup.coe_pow, OneMemClass.coe_one, ← pow_mul, hdm]
        exact congrArg Subtype.val (pow_orderOf_eq_one (x := (⟨a0, ha⟩ : A)))
      exact hm_cop.coprime_dvd_left hord_dvd
    have hmk_pow : (⟨QuotientGroup.mk a0, ha⟩ : Ap) ^ (p ^ k) = 1 := by
      apply Subtype.ext; change (QuotientGroup.mk (a0 ^ (p ^ k)) : G'') = 1
      exact (QuotientGroup.eq_one_iff _).mpr hpow_mem
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp_prime).mp (orderOf_dvd_of_pow_eq_one hmk_pow)
    exact ⟨j, hj⟩
  have hAp_dvd_A : Nat.card Ap ∣ Nat.card A := by
    let q : A →* Ap := { toFun := fun a => ⟨QuotientGroup.mk a.1, a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have hq_surj : Function.Surjective q := by
      rintro ⟨x, hx⟩; obtain ⟨a0, rfl⟩ := QuotientGroup.mk_surjective x; exact ⟨⟨a0, hx⟩, rfl⟩
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q hq_surj).toEquiv]
    exact Subgroup.card_quotient_dvd_card q.ker
  have hAp_gt1 : 1 < Nat.card Ap := by
    haveI : Fintype A := Fintype.ofFinite A
    obtain ⟨a0, ha0⟩ := exists_prime_orderOf_dvd_card p
      (by rwa [← Nat.card_eq_fintype_card] : p ∣ Fintype.card A)
    have hnotO : a0.1 ∉ O := by
      rintro ⟨_, hcop⟩
      have : orderOf a0 = p := ha0
      rw [this] at hcop
      exact hp_prime.ne_one (by simpa [Nat.gcd_self] using hcop.gcd_eq_one)
    have hne1 : (⟨QuotientGroup.mk a0.1, a0.2⟩ : Ap) ≠ 1 := fun h =>
      hnotO ((QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val h))
    haveI : Nontrivial Ap := ⟨⟨⟨QuotientGroup.mk a0.1, a0.2⟩, 1, hne1⟩⟩
    exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hAp_le22 : Nat.card Ap ≤ 22 := (Nat.le_of_dvd Nat.card_pos hAp_dvd_A).trans hA_le22
  -- Transfer abelianization bounds to `G''`
  have hab_dvd_of_quot2 : ∀ (H : Subgroup TargetG144),
      Nat.card (Abelianization (Subgroup.comap π'' H)) ∣
      Nat.card (Abelianization (Subgroup.comap π' H)) := by
    intro H
    let q : Subgroup.comap π' H →* Subgroup.comap π'' H :=
      { toFun := fun x => ⟨QuotientGroup.mk x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have hq_surj : Function.Surjective q := by
      rintro ⟨y, hy⟩; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y; exact ⟨⟨x, hy⟩, rfl⟩
    let qab : Subgroup.comap π' H →* Abelianization (Subgroup.comap π'' H) :=
      Abelianization.of.comp q
    have hqab_surj : Function.Surjective qab := fun z => by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective (s := commutator _) z
      obtain ⟨x, rfl⟩ := hq_surj y
      exact ⟨x, rfl⟩
    have hr := card_range_dvd_card_abelianization qab
    rw [MonoidHom.range_eq_top.mpr hqab_surj, Nat.card_congr Subgroup.topEquiv.toEquiv] at hr
    exact hr
  have hGE'' : Nat.card (Abelianization (Subgroup.comap π'' ((⊥ : Subgroup GL2F3).prod ⊤))) ∣ 3 :=
    (hab_dvd_of_quot2 _).trans hGE'
  have hGK1'' : Nat.card (Abelianization (Subgroup.comap π'' (glSL2.prod ⊥))) ∣ 3 :=
    (hab_dvd_of_quot2 _).trans hGK1'
  have hGK2'' : Nat.card (Abelianization (Subgroup.comap π'' (glQ8.prod ⊥))) ∣ 4 :=
    (hab_dvd_of_quot2 _).trans hGK2'
  -- Conjugation action of `TargetG144` on `Ap`:
  let act2 : TargetG144 →* MulAut Ap :=
    { toFun := fun t =>
        let g := (hπ'' t).choose
        { toFun := fun a => ⟨g * a.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance a.1 a.2 g⟩
          invFun := fun a => ⟨g⁻¹ * a.1 * g, by
            have := Subgroup.Normal.conj_mem inferInstance a.1 a.2 g⁻¹; rwa [inv_inv] at this⟩
          left_inv := fun ⟨a, _⟩ => by apply Subtype.ext; change g⁻¹ * (g * a * g⁻¹) * g = a; group
          right_inv := fun ⟨a, _⟩ => by apply Subtype.ext; change g * (g⁻¹ * a * g) * g⁻¹ = a; group
          map_mul' := fun ⟨a, _⟩ ⟨b, _⟩ => by
            apply Subtype.ext; change g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹); group }
      map_one' := by
        ext a
        have hg : (hπ'' 1).choose ∈ Ap := (hπ'' 1).choose_spec
        change (hπ'' 1).choose * a.1 * (hπ'' 1).choose⁻¹ = a.1
        have hcomm : (hπ'' 1).choose * a.1 = a.1 * (hπ'' 1).choose :=
          congrArg Subtype.val (hAp_ab ⟨_, hg⟩ a)
        calc (hπ'' 1).choose * a.1 * (hπ'' 1).choose⁻¹
            = a.1 * (hπ'' 1).choose * (hπ'' 1).choose⁻¹ := by rw [hcomm]
          _ = a.1 := by group
      map_mul' := fun t1 t2 => by
        ext a
        let g1 := (hπ'' t1).choose
        let g2 := (hπ'' t2).choose
        let g12 := (hπ'' (t1 * t2)).choose
        have hg1 : π'' g1 = t1 := (hπ'' t1).choose_spec
        have hg2 : π'' g2 = t2 := (hπ'' t2).choose_spec
        have hg12 : π'' g12 = t1 * t2 := (hπ'' (t1 * t2)).choose_spec
        have hdiff : g12⁻¹ * (g1 * g2) ∈ Ap := by
          change π'' (g12⁻¹ * (g1 * g2)) = 1
          rw [map_mul, map_inv, map_mul, hg1, hg2, hg12, inv_mul_cancel]
        change g12 * a.1 * g12⁻¹ = g1 * (g2 * a.1 * g2⁻¹) * g1⁻¹
        have hcomm : (g12⁻¹ * (g1 * g2)) * a.1 = a.1 * (g12⁻¹ * (g1 * g2)) :=
          congrArg Subtype.val (hAp_ab ⟨_, hdiff⟩ a)
        calc g12 * a.1 * g12⁻¹
            = g12 * ((g12⁻¹ * (g1 * g2)) * a.1 * (g12⁻¹ * (g1 * g2))⁻¹) * g12⁻¹ := by
                rw [hcomm]; group
          _ = g1 * (g2 * a.1 * g2⁻¹) * g1⁻¹ := by group }
  have hact2_eq : ∀ (g : G'') (a : Ap), (act2 (π'' g) a).1 = g * a.1 * g⁻¹ := by
    intro g a
    let g0 := (hπ'' (π'' g)).choose
    have hg0 : π'' g0 = π'' g := (hπ'' (π'' g)).choose_spec
    have hdiff : g0⁻¹ * g ∈ Ap := by
      change π'' (g0⁻¹ * g) = 1
      rw [map_mul, map_inv, hg0, inv_mul_cancel]
    have hcomm : (g0⁻¹ * g) * a.1 = a.1 * (g0⁻¹ * g) := congrArg Subtype.val (hAp_ab ⟨_, hdiff⟩ a)
    change g0 * a.1 * g0⁻¹ = g * a.1 * g⁻¹
    calc g0 * a.1 * g0⁻¹ = g0 * ((g0⁻¹ * g) * a.1 * (g0⁻¹ * g)⁻¹) * g0⁻¹ := by rw [hcomm]; group
      _ = g * a.1 * g⁻¹ := by group
  -- Now split on `p`: `p = 3`, `p = 2`, or `p ≥ 5`!
  have hp_le22 : p ≤ 22 := (Nat.le_of_dvd Nat.card_pos hp_dvd).trans hA_le22
  by_cases hp3 : p = 3
  · -- Case `p = 3`: `G_E''` is a finite `3`-group of order `3 * |Ap| > 3` with `|(G_E'')^ab| ∣ 3`, contradiction!
    subst hp3
    let GE'' := Subgroup.comap π'' ((⊥ : Subgroup GL2F3).prod ⊤)
    have hGE_card : Nat.card GE'' = 3 * Nat.card Ap := by
      let res : GE'' →* ((⊥ : Subgroup GL2F3).prod (⊤ : Subgroup (Multiplicative (ZMod 3)))) :=
        { toFun := fun x => ⟨π'' x.1, x.2⟩
          map_one' := Subtype.ext (map_one π'')
          map_mul' := fun x y => Subtype.ext (map_mul π'' x.1 y.1) }
      have hres_surj : Function.Surjective res := by
        rintro ⟨t, ht⟩; obtain ⟨g, rfl⟩ := hπ'' t; exact ⟨⟨g, ht⟩, rfl⟩
      have hker_card : Nat.card res.ker = Nat.card Ap := by
        let e : res.ker ≃ Ap :=
          { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
            invFun := fun a => ⟨⟨a.1, by show π'' a.1 ∈ (⊥ : Subgroup GL2F3).prod ⊤; rw [a.2]; exact one_mem _⟩, Subtype.ext a.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Nat.card_congr e
      have hbot_top : Nat.card ↥((⊥ : Subgroup GL2F3).prod (⊤ : Subgroup (Multiplicative (ZMod 3)))) = 3 := by
        rw [Nat.card_congr (Subgroup.prodEquiv ⊥ ⊤).toEquiv, Nat.card_prod,
          Subgroup.card_bot, one_mul, Nat.card_congr Subgroup.topEquiv.toEquiv,
          Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
      have hm := Subgroup.card_mul_index res.ker
      rw [hker_card, ← card_quotient_eq_index,
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective res hres_surj).toEquiv,
        hbot_top] at hm
      omega
    have hGE_3grp : IsPGroup 3 GE'' := by
      obtain ⟨k, hk⟩ := hAp_pgrp.exists_card_eq
      exact IsPGroup.of_card (by rw [hGE_card, hk, ← pow_succ'])
    have h3eq := card_three_of_ab_three hGE_3grp hGE'' (by omega)
    omega
  · by_cases hp2 : p = 2
    · -- Case `p = 2`: `|Ap| ∈ {2, 4, 8, 16}`; the central `C₃` acts fixed-point-freely on `Ap`
      -- (from `|G_E''^ab| ∣ 3`), forcing `|Ap| ∈ {4, 16}`; then `glQ8` acts trivially on `Ap`,
      -- and `card_commutator_le_two_of_central_Q8` forces `|G_{K₂}''^ab| ≥ 4 * |Ap| ≥ 16 > 4`!
      subst hp2
      let σ : MulAut Ap := act2 (1, Multiplicative.ofAdd (1 : ZMod 3))
      have hσ3 : σ ^ 3 = 1 := by
        dsimp only [σ]; rw [← map_pow]
        have : ((1 : GL2F3), Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1 := by
          ext
          · simp
          · change Multiplicative.ofAdd ((3 : ℕ) • (1 : ZMod 3)) = Multiplicative.ofAdd 0
            rfl
        rw [this, map_one]
      -- Show `σ` has no nontrivial fixed points on `Ap` (from `|G_E''^ab| ∣ 3`):
      -- Any `a ∈ Ap` with `σ a = a` maps non-trivially into `G_E''^ab` via the norm map `u c^k ↦ u * σ(u) * σ²(u)`!
      let GE'' := Subgroup.comap π'' ((⊥ : Subgroup GL2F3).prod ⊤)
      have hGE_card : Nat.card GE'' = 3 * Nat.card Ap := by
        let res : GE'' →* ((⊥ : Subgroup GL2F3).prod (⊤ : Subgroup (Multiplicative (ZMod 3)))) :=
          { toFun := fun x => ⟨π'' x.1, x.2⟩
            map_one' := Subtype.ext (map_one π'')
            map_mul' := fun x y => Subtype.ext (map_mul π'' x.1 y.1) }
        have hres_surj : Function.Surjective res := by
          rintro ⟨t, ht⟩; obtain ⟨g, rfl⟩ := hπ'' t; exact ⟨⟨g, ht⟩, rfl⟩
        have hker_card : Nat.card res.ker = Nat.card Ap :=
          Nat.card_congr
            { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
              invFun := fun a => ⟨⟨a.1, by show π'' a.1 ∈ (⊥ : Subgroup GL2F3).prod ⊤; rw [a.2]; exact one_mem _⟩, Subtype.ext a.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have hbot_top : Nat.card ↥((⊥ : Subgroup GL2F3).prod (⊤ : Subgroup (Multiplicative (ZMod 3)))) = 3 := by
          rw [Nat.card_congr (Subgroup.prodEquiv ⊥ ⊤).toEquiv, Nat.card_prod,
            Subgroup.card_bot, one_mul, Nat.card_congr Subgroup.topEquiv.toEquiv,
            Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
        have hm := Subgroup.card_mul_index res.ker
        rw [hker_card, ← card_quotient_eq_index,
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective res hres_surj).toEquiv,
          hbot_top] at hm
        omega
      -- Pick `c ∈ GE''` of order 3 lifting `(1, ofAdd 1)` (exists since `3 ∣ |GE''|`).
      haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
      haveI : Fintype GE'' := Fintype.ofFinite GE''
      obtain ⟨c0, hc0_ord⟩ := exists_prime_orderOf_dvd_card 3
        (by rw [← Nat.card_eq_fintype_card, hGE_card]; exact dvd_mul_right 3 _ : 3 ∣ Fintype.card GE'')
      have hc0_notAp : c0.1 ∉ Ap := by
        intro hcAp
        have h2 : IsPGroup 2 Ap := hAp_pgrp
        obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp h2) ⟨c0.1, hcAp⟩
        have hord_eq : orderOf (⟨c0.1, hcAp⟩ : Ap) = 3 := by
          rw [Subgroup.orderOf_mk, ← Subgroup.orderOf_mk (H := GE'') c0]; exact hc0_ord
        rw [hord_eq] at hk
        have : 3 ∣ 2 ^ k := ⟨1, by omega⟩
        exact absurd (Nat.Prime.dvd_of_dvd_pow (by decide) this) (by decide)
      -- Let `c = c0` or `c0^2` so that `π'' c.1 = (1, ofAdd 1)`.
      have hc_ex : ∃ c : GE'', orderOf c = 3 ∧ π'' c.1 = (1, Multiplicative.ofAdd (1 : ZMod 3)) := by
        have h1 : (π'' c0.1).1 = 1 := c0.2.1
        have h2 : (π'' c0.1).2 ≠ Multiplicative.ofAdd (0 : ZMod 3) := fun h =>
          hc0_notAp (Prod.ext h1 h)
        rcases eq_or_ne (π'' c0.1).2 (Multiplicative.ofAdd (1 : ZMod 3)) with h1' | hne1
        · exact ⟨c0, hc0_ord, Prod.ext h1 h1'⟩
        · have h2' : (π'' c0.1).2 = Multiplicative.ofAdd (2 : ZMod 3) := by
            have : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by
              intro z; fin_cases z
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            rcases this (Multiplicative.toAdd (π'' c0.1).2) with hz | hz | hz
            · exact absurd (by simpa using congrArg Multiplicative.ofAdd hz) h2
            · exact absurd (by simpa using congrArg Multiplicative.ofAdd hz) hne1
            · simpa using congrArg Multiplicative.ofAdd hz
          refine ⟨c0 ^ 2, ?_, ?_⟩
          · rw [orderOf_pow' c0 (by decide), hc0_ord]; decide
          · apply Prod.ext
            · simp [h1]
            · rw [Subgroup.coe_pow, map_pow, Prod.pow_snd, h2']
              change Multiplicative.ofAdd ((2 : ℕ) • (2 : ZMod 3)) = Multiplicative.ofAdd 1
              rfl
      obtain ⟨c, hc_ord, hc_π⟩ := hc_ex
      -- Define the norm homomorphism `Ψ : GE'' →* Ap` sending `a * c^k ↦ a * σ(a) * σ²(a)`.
      have hdecomp : ∀ x : GE'', ∃ (a : Ap) (k : Fin 3), x.1 = a.1 * c.1 ^ (k : ℕ) := by
        intro x
        have h1 : (π'' x.1).1 = 1 := x.2.1
        let k : Fin 3 := ⟨(Multiplicative.toAdd (π'' x.1).2).val, ZMod.val_lt _⟩
        refine ⟨⟨x.1 * (c.1 ^ (k : ℕ))⁻¹, ?_⟩, k, by group⟩
        change π'' (x.1 * (c.1 ^ (k : ℕ))⁻¹) = 1
        rw [map_mul, map_inv, map_pow, hc_π]
        apply Prod.ext
        · simp [h1]
        · change (π'' x.1).2 * ((Multiplicative.ofAdd (1 : ZMod 3)) ^ (k : ℕ))⁻¹ = 1
          have hck : (Multiplicative.ofAdd (1 : ZMod 3)) ^ (k : ℕ) = (π'' x.1).2 := by
            change Multiplicative.ofAdd ((k : ℕ) • (1 : ZMod 3)) = _
            have : ((k : ℕ) • (1 : ZMod 3)) = Multiplicative.toAdd (π'' x.1).2 := by
              simp [k]
            rw [this, ofAdd_toAdd]
          rw [hck, mul_inv_cancel]
      have hfpf : ∀ a : Ap, σ a = a → a = 1 := by
        intro a ha
        -- Define `Ψ : GE'' →* Ap` by `x ↦ (a_x) * σ(a_x) * σ²(a_x)` where `x = a_x * c^k`.
        -- Notice `c * b * c⁻¹ = σ b` for all `b : Ap`!
        have hc_act : ∀ b : Ap, c.1 * b.1 * c.1⁻¹ = (σ b).1 := fun b => by
          rw [← hact2_eq c.1 b, hc_π]
        have hNσ : ∀ b : Ap, σ (b * σ b * (σ ^ 2) b) = b * σ b * (σ ^ 2) b := fun b => by
          have h3 : (σ ^ 3) b = b := by
            have := congrArg (fun f : MulAut Ap => f b) hσ3; simpa using this
          simp only [map_mul]
          have h2 : σ ((σ ^ 2) b) = b := by simpa [pow_succ, pow_zero] using h3
          rw [h2]; simp only [sq, MulAut.mul_apply]; ac_rfl
        have hNσ_shift : ∀ (k : ℕ) (b : Ap),
            (σ ^ k) b * σ ((σ ^ k) b) * (σ ^ 2) ((σ ^ k) b) = b * σ b * (σ ^ 2) b := by
          intro k b; induction k with
          | zero => simp
          | succ m ih =>
            have : (σ ^ (m + 1)) b = σ ((σ ^ m) b) := by simp [pow_succ']
            rw [this]
            have hstep : ∀ y : Ap, σ y * σ (σ y) * (σ ^ 2) (σ y) = y * σ y * (σ ^ 2) y := fun y => by
              have h := hNσ y; simp only [map_mul] at h
              rwa [show (σ ^ 2) (σ y) = σ ((σ ^ 2) y) by simp [sq]]
            rw [hstep, ih]
        let Ψ : GE'' →* Ap :=
          { toFun := fun x =>
              let a_x := (hdecomp x).choose
              a_x * σ a_x * (σ ^ 2) a_x
            map_one' := by
              have h1 := (hdecomp 1).choose_spec
              obtain ⟨k, hk⟩ := h1
              have hck : π'' (c.1 ^ (k : ℕ)) = 1 := by
                have : (1 : G'') = (hdecomp 1).choose.1 * c.1 ^ (k : ℕ) := hk
                have := congrArg π'' this
                rw [map_one, map_mul, (hdecomp 1).choose.2, one_mul] at this
                exact this.symm
              have hk0 : (k : ℕ) = 0 := by
                rw [map_pow, hc_π] at hck
                have h2 := congrArg Prod.snd hck
                change Multiplicative.ofAdd ((k : ℕ) • (1 : ZMod 3)) = Multiplicative.ofAdd 0 at h2
                have h3 : ((k : ℕ) • (1 : ZMod 3)) = 0 := Multiplicative.ofAdd.injective h2
                fin_cases k
                · rfl
                · simp at h3
                · have h20 : (2 : ZMod 3) = 0 := by simpa using h3
                  have hval : (2 : ZMod 3).val = 0 := congrArg ZMod.val h20
                  change 2 = 0 at hval
                  cases hval
              rw [hk0, pow_zero, mul_one] at hk
              have ha1 : (hdecomp 1).choose = 1 := Subtype.ext hk.symm
              rw [ha1]; simp
            map_mul' := fun x y => by
              obtain ⟨k1, hk1⟩ := (hdecomp x).choose_spec
              obtain ⟨k2, hk2⟩ := (hdecomp y).choose_spec
              obtain ⟨k3, hk3⟩ := (hdecomp (x * y)).choose_spec
              let a1 := (hdecomp x).choose
              let a2 := (hdecomp y).choose
              let a3 := (hdecomp (x * y)).choose
              have hconj_pow : ∀ (m : ℕ) (b : Ap), c.1 ^ m * b.1 = ((σ ^ m) b).1 * c.1 ^ m := by
                intro m b; induction m with
                | zero => simp
                | succ n ih =>
                  have h1 : c.1 * ((σ ^ n) b).1 = (σ ((σ ^ n) b)).1 * c.1 := by
                    have := hc_act ((σ ^ n) b); calc c.1 * ((σ ^ n) b).1 = (c.1 * ((σ ^ n) b).1 * c.1⁻¹) * c.1 := by group
                      _ = (σ ((σ ^ n) b)).1 * c.1 := by rw [this]
                  calc c.1 ^ (n + 1) * b.1 = c.1 * (c.1 ^ n * b.1) := by rw [pow_succ']; group
                    _ = c.1 * (((σ ^ n) b).1 * c.1 ^ n) := by rw [ih]
                    _ = (c.1 * ((σ ^ n) b).1) * c.1 ^ n := by group
                    _ = (σ ((σ ^ n) b)).1 * (c.1 * c.1 ^ n) := by rw [h1]; group
                    _ = ((σ ^ (n + 1)) b).1 * c.1 ^ (n + 1) := by simp [pow_succ']
              have hprod : (x * y).1 = (a1 * (σ ^ (k1 : ℕ)) a2).1 * c.1 ^ ((k1 : ℕ) + (k2 : ℕ)) := by
                change x.1 * y.1 = _
                rw [hk1, hk2, pow_add]
                calc a1.1 * c.1 ^ (k1 : ℕ) * (a2.1 * c.1 ^ (k2 : ℕ))
                    = a1.1 * (c.1 ^ (k1 : ℕ) * a2.1) * c.1 ^ (k2 : ℕ) := by group
                  _ = a1.1 * (((σ ^ (k1 : ℕ)) a2).1 * c.1 ^ (k1 : ℕ)) * c.1 ^ (k2 : ℕ) := by rw [hconj_pow]
                  _ = (a1 * (σ ^ (k1 : ℕ)) a2).1 * (c.1 ^ (k1 : ℕ) * c.1 ^ (k2 : ℕ)) := by simp [mul_assoc]
              have hc3 : c.1 ^ 3 = 1 := by
                have := pow_orderOf_eq_one (x := c); rw [hc_ord] at this; exact congrArg Subtype.val this
              have hck_eq : c.1 ^ ((k1 : ℕ) + (k2 : ℕ)) = c.1 ^ (k3 : ℕ) := by
                have hπ_eq : π'' (c.1 ^ ((k1 : ℕ) + (k2 : ℕ))) = π'' (c.1 ^ (k3 : ℕ)) := by
                  have h1 := congrArg π'' (hprod.symm.trans hk3)
                  rw [map_mul, map_mul, (a1 * (σ ^ (k1 : ℕ)) a2).2, a3.2, one_mul, one_mul] at h1
                  exact h1
                rw [map_pow, map_pow, hc_π] at hπ_eq
                have h2 := congrArg Prod.snd hπ_eq
                change Multiplicative.ofAdd (((k1 : ℕ) + (k2 : ℕ)) • (1 : ZMod 3)) =
                  Multiplicative.ofAdd ((k3 : ℕ) • (1 : ZMod 3)) at h2
                have h3 : (((k1 : ℕ) + (k2 : ℕ) : ℕ) : ZMod 3) = ((k3 : ℕ) : ZMod 3) := by
                  simpa [Nat.cast_add] using Multiplicative.ofAdd.injective h2
                have hmod : ((k1 : ℕ) + (k2 : ℕ)) % 3 = (k3 : ℕ) := by
                  have := congrArg ZMod.val h3
                  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt k3.2] at this
                  exact this
                have hpow_mod : c.1 ^ ((k1 : ℕ) + (k2 : ℕ)) = c.1 ^ (((k1 : ℕ) + (k2 : ℕ)) % 3) := by
                  conv_lhs => rw [← Nat.div_add_mod ((k1 : ℕ) + (k2 : ℕ)) 3]
                  rw [pow_add, pow_mul, hc3, one_pow, one_mul]
                rw [hpow_mod, hmod]
              have ha3_eq : a3 = a1 * (σ ^ (k1 : ℕ)) a2 := by
                apply Subtype.ext
                exact mul_right_cancel (hk3.symm.trans (hprod.trans (by rw [hck_eq])))
              dsimp only [a1, a2, a3] at ha3_eq ⊢
              rw [ha3_eq, map_mul, map_mul]
              have hsh := hNσ_shift (k1 : ℕ) a2
              calc a1 * (σ ^ (k1 : ℕ)) a2 * (σ a1 * σ ((σ ^ (k1 : ℕ)) a2)) *
                    ((σ ^ 2) a1 * (σ ^ 2) ((σ ^ (k1 : ℕ)) a2))
                  = (a1 * σ a1 * (σ ^ 2) a1) *
                    ((σ ^ (k1 : ℕ)) a2 * σ ((σ ^ (k1 : ℕ)) a2) * (σ ^ 2) ((σ ^ (k1 : ℕ)) a2)) := by ac_rfl
                _ = (a1 * σ a1 * (σ ^ 2) a1) * (a2 * σ a2 * (σ ^ 2) a2) := by rw [hsh] }
        -- `Ψ` factors through `Abelianization GE''`, so `|Ψ.range| ∣ |Abelianization GE''| ∣ 3`,
        -- while `|Ψ.range| ∣ |Ap|` (a power of 2), hence `|Ψ.range| = 1`, so `Ψ(a) = 1`!
        let liftΨ := Abelianization.lift Ψ
        have hrange_dvd3 : Nat.card Ψ.range ∣ 3 := by
          have h1 : Nat.card liftΨ.range ∣ Nat.card (Abelianization GE'') := by
            rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange liftΨ).toEquiv]
            exact Subgroup.card_quotient_dvd_card liftΨ.ker
          have hreq : liftΨ.range = Ψ.range := by
            ext y; simp only [MonoidHom.mem_range]
            constructor
            · rintro ⟨z, rfl⟩; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
              exact ⟨x, rfl⟩
            · rintro ⟨x, rfl⟩; exact ⟨Abelianization.of x, rfl⟩
          rw [← hreq]; exact h1.trans hGE''
        have hrange_dvd2 : Nat.card Ψ.range ∣ Nat.card Ap := Subgroup.card_subgroup_dvd_card Ψ.range
        obtain ⟨k, hk⟩ := hAp_pgrp.exists_card_eq
        have hcop : Nat.Coprime (Nat.card Ap) 3 := by
          rw [hk]; exact Nat.Coprime.pow_left k (by decide)
        have hrange1 : Nat.card Ψ.range = 1 :=
          Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hrange_dvd2 hrange_dvd3)
        -- Evaluate `Ψ` at `⟨a.1, ...⟩ ∈ GE''`: `Ψ(a) = a * σ a * σ² a = a ^ 3`!
        have haGE : a.1 ∈ GE'' := by
          show π'' a.1 ∈ (⊥ : Subgroup GL2F3).prod ⊤; rw [a.2]; exact one_mem _
        have hΨa : Ψ ⟨a.1, haGE⟩ = a ^ 3 := by
          obtain ⟨k, hk⟩ := (hdecomp ⟨a.1, haGE⟩).choose_spec
          have hck : π'' (c.1 ^ (k : ℕ)) = 1 := by
            have := congrArg π'' hk
            rw [a.2, map_mul, (hdecomp ⟨a.1, haGE⟩).choose.2, one_mul] at this
            exact this.symm
          have hk0 : (k : ℕ) = 0 := by
            rw [map_pow, hc_π] at hck
            have h2 := congrArg Prod.snd hck
            change Multiplicative.ofAdd ((k : ℕ) • (1 : ZMod 3)) = Multiplicative.ofAdd 0 at h2
            have h3 : ((k : ℕ) • (1 : ZMod 3)) = 0 := Multiplicative.ofAdd.injective h2
            fin_cases k
            · rfl
            · simp at h3
            · have h20 : (2 : ZMod 3) = 0 := by simpa using h3
              have hval : (2 : ZMod 3).val = 0 := congrArg ZMod.val h20
              change 2 = 0 at hval
              cases hval
          rw [hk0, pow_zero, mul_one] at hk
          have ha_eq : (hdecomp ⟨a.1, haGE⟩).choose = a := Subtype.ext hk.symm
          change (hdecomp ⟨a.1, haGE⟩).choose * σ (hdecomp ⟨a.1, haGE⟩).choose *
            (σ ^ 2) (hdecomp ⟨a.1, haGE⟩).choose = a ^ 3
          rw [ha_eq, ha, show (σ ^ 2) a = a by simp [sq, ha], pow_succ, pow_succ, pow_one]
        have ha3_eq1 : a ^ 3 = 1 := by
          rw [← hΨa]
          have hmem : Ψ ⟨a.1, haGE⟩ ∈ Ψ.range := ⟨⟨a.1, haGE⟩, rfl⟩
          have hbot : Ψ.range = ⊥ := Subgroup.eq_bot_of_card_eq _ hrange1
          rwa [hbot, Subgroup.mem_bot] at hmem
        -- Since `a` has `2`-power order and `a ^ 3 = 1`, `a = 1`!
        have hord_dvd3 : orderOf a ∣ 3 := orderOf_dvd_of_pow_eq_one ha3_eq1
        have hord_dvd2 : orderOf a ∣ Nat.card Ap := by
          haveI : Fintype Ap := Fintype.ofFinite Ap
          rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
        have hord1 : orderOf a = 1 :=
          Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hord_dvd2 hord_dvd3)
        exact orderOf_eq_one_iff.mp hord1
      -- Now `|Ap| ∈ {4, 16}` (since `|Ap| = 2^k` with `1 < 2^k ≤ 22` and `|Ap| % 3 = 1`!).
      have hAp_4_or_16 : Nat.card Ap = 4 ∨ Nat.card Ap = 16 := by
        obtain ⟨k, hk⟩ := hAp_pgrp.exists_card_eq
        -- `2^k ∈ {2, 4, 8, 16}`; rule out `2` (unique non-id element would be fixed by `σ`) and `8` (`8 % 3 = 2`).
        have hk_le : k ≤ 4 := by
          by_contra h; push Not at h
          have : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h
          omega
        interval_cases k
        · omega
        · -- `|Ap| = 2`: unique non-identity element is fixed by `σ`, contradiction!
          exfalso
          haveI : Nontrivial Ap := Finite.one_lt_card_iff_nontrivial.mp (by omega)
          obtain ⟨a, ha1⟩ := exists_ne (1 : Ap)
          have hσa1 : σ a ≠ 1 := fun h => ha1 (σ.injective (h.trans (map_one σ).symm))
          have hfix : σ a = a := by
            by_contra hne
            haveI : Fintype Ap := Fintype.ofFinite Ap
            let S : Finset Ap := {1, a, σ a}
            have hS3 : S.card = 3 := by
              dsimp only [S]
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [Ne.symm hne]
              · simp [ha1.symm, hσa1.symm]
            have := Finset.card_le_univ S; rw [hS3, ← Nat.card_eq_fintype_card, hk] at this; omega
          exact ha1 (hfpf a hfix)
        · left; omega
        · -- `|Ap| = 8`: `σ` has order 3 and no fixed points on `Ap \ {1}` (7 elements), impossible since `3 ∤ 7`!
          exfalso
          haveI : Fintype Ap := Fintype.ofFinite Ap
          haveI : DecidableEq Ap := Classical.decEq Ap
          let S : Finset Ap := Finset.univ.erase 1
          let orb : Ap → Finset Ap := fun x => {x, σ x, (σ ^ 2) x}
          have horb3 : ∀ x ∈ S, (orb x).card = 3 := by
            intro x hx
            have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
            have hne1 : x ≠ σ x := fun h => hx1 (hfpf x h.symm)
            have hne2 : x ≠ (σ ^ 2) x := fun h => by
              have h2 : σ (σ x) = x := by simpa [sq] using h.symm
              have h3 : σ x = x := by
                have := congrArg σ h2
                have hσ3x : σ (σ (σ x)) = x := by
                  have := congrArg (fun f : MulAut Ap => f x) hσ3; simpa [pow_succ, pow_zero] using this
                rw [hσ3x] at this; exact this.symm
              exact hx1 (hfpf x h3)
            have hne3 : σ x ≠ (σ ^ 2) x := fun h => by
              have h2 : σ (σ x) = σ x := by simpa [sq] using h.symm
              exact hx1 (hfpf x (σ.injective h2))
            dsimp only [orb]
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hne3]
            · simp [hne1, hne2]
          have horb_eq_or_disj : ∀ x ∈ S, ∀ y ∈ S, orb x = orb y ∨ Disjoint (orb x) (orb y) := by
            intro x _ y _
            by_cases hdisj : Disjoint (orb x) (orb y)
            · exact Or.inr hdisj
            · left
              rw [Finset.not_disjoint_iff] at hdisj
              obtain ⟨z, hzx, hzy⟩ := hdisj
              have hstep : ∀ u : Ap, orb (σ u) = orb u := by
                intro u; ext w
                have h3u : (σ ^ 3) u = u := by
                  have := congrArg (fun f : MulAut Ap => f u) hσ3; simpa using this
                simp only [orb, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro (rfl | rfl | rfl)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr (by simp [sq]))
                  · exact Or.inl (by simpa [pow_succ, pow_zero] using h3u)
                · rintro (rfl | rfl | rfl)
                  · exact Or.inr (Or.inr (by simpa [pow_succ, pow_zero] using h3u.symm))
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl (by simp [sq]))
              have horb_mem : ∀ u : Ap, z ∈ orb u → orb z = orb u := by
                intro u hzu
                simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hzu
                rcases hzu with rfl | rfl | rfl
                · rfl
                · exact hstep u
                · simp only [sq, MulAut.mul_apply]; rw [hstep (σ u), hstep u]
              exact (horb_mem x hzx).symm.trans (horb_mem y hzy)
          let O : Finset (Finset Ap) := S.image orb
          have hbi : O.biUnion id = S := by
            ext x; simp only [O, Finset.mem_biUnion, Finset.mem_image, id_eq]
            constructor
            · rintro ⟨_, ⟨y, hyS, rfl⟩, hxy⟩
              have hy1 : y ≠ 1 := (Finset.mem_erase.mp hyS).1
              simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hxy
              rcases hxy with rfl | rfl | rfl
              · exact hyS
              · exact Finset.mem_erase.mpr ⟨fun h => hy1 (σ.injective (h.trans (map_one σ).symm)), Finset.mem_univ _⟩
              · exact Finset.mem_erase.mpr ⟨fun h => hy1 ((σ ^ 2).injective (h.trans (map_one (σ ^ 2)).symm)), Finset.mem_univ _⟩
            · intro hxS; exact ⟨orb x, ⟨x, hxS, rfl⟩, by simp [orb]⟩
          have hpd : Set.PairwiseDisjoint (O : Set (Finset Ap)) id := by
            intro X hX Y hY hne
            obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hX
            obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hY
            rcases horb_eq_or_disj x hxS y hyS with heq | hdisj
            · exact absurd heq hne
            · exact hdisj
          have h7 : S.card = 7 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ,
              ← Nat.card_eq_fintype_card, hk]; decide
          have h3dvd7 : 3 ∣ 7 := by
            rw [← h7, ← hbi, Finset.card_biUnion hpd]
            have hsum : ∀ o ∈ O, (id o).card = 3 := fun o ho => by
              obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp ho; exact horb3 x hxS
            rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul]
            exact dvd_mul_left 3 O.card
          revert h3dvd7; decide
        · right; omega
      -- Now apply `glQ8_le_ker_of_comm_fpf_C3` to `ρ(g) = act2 (g, 1)`!
      let ρ : GL2F3 →* MulAut Ap := act2.comp (MonoidHom.inl GL2F3 (Multiplicative (ZMod 3)))
      have hρ_comm : ∀ g : GL2F3, ρ g * σ = σ * ρ g := fun g => by
        dsimp only [ρ, σ, MonoidHom.comp_apply, MonoidHom.inl_apply]
        rw [← map_mul, ← map_mul]; congr 1
        ext <;> simp
      have hQ8_triv : glQ8 ≤ ρ.ker :=
        glQ8_le_ker_of_comm_fpf_C3 hAp_4_or_16 σ hσ3 hfpf ρ hρ_comm
      -- Therefore `Ap` is central in `U = comap π'' (glQ8 × ⊥)` and `U / Ap ≃* glQ8`!
      let U := Subgroup.comap π'' (glQ8.prod ⊥)
      let ApU : Subgroup U := Ap.subgroupOf U
      haveI : ApU.Normal := Subgroup.normal_subgroupOf
      have hAp_le_U : Ap ≤ U := fun a ha => by
        show π'' a ∈ glQ8.prod ⊥; rw [ha]; exact one_mem _
      have hApU_cent : ∀ a ∈ ApU, ∀ u : U, a * u = u * a := by
        intro a ha u
        apply Subtype.ext
        have hact1 : act2 (π'' u.1) ⟨a.1, ha⟩ = ⟨a.1, ha⟩ := by
          have hu_eq : π'' u.1 = ((π'' u.1).1, 1) := Prod.ext rfl u.2.2
          rw [hu_eq]
          have hmem : (π'' u.1).1 ∈ ρ.ker := hQ8_triv u.2.1
          change ρ (π'' u.1).1 ⟨a.1, ha⟩ = ⟨a.1, ha⟩
          rw [hmem]; rfl
        have hconj := (hact2_eq u.1 ⟨a.1, ha⟩).symm.trans (congrArg Subtype.val hact1)
        calc a.1 * u.1 = (u.1 * a.1 * u.1⁻¹) * u.1 := by rw [hconj]
          _ = u.1 * a.1 := by group
      let resU : U →* glQ8 :=
        { toFun := fun u => ⟨(π'' u.1).1, u.2.1⟩
          map_one' := Subtype.ext (congrArg Prod.fst (map_one π''))
          map_mul' := fun x y => Subtype.ext (congrArg Prod.fst (map_mul π'' x.1 y.1)) }
      have hresU_surj : Function.Surjective resU := by
        rintro ⟨g, hg⟩
        obtain ⟨u, hu⟩ := hπ'' (g, 1)
        exact ⟨⟨u, by show π'' u ∈ glQ8.prod ⊥; rw [hu]; exact ⟨hg, rfl⟩⟩,
          Subtype.ext (by show (π'' u).1 = g; rw [hu])⟩
      have hresU_ker : resU.ker = ApU := by
        ext ⟨u, hu⟩
        simp only [MonoidHom.mem_ker, Subtype.ext_iff, resU, MonoidHom.coe_mk, OneHom.coe_mk]
        change (π'' u).1 = 1 ↔ π'' u = 1
        exact ⟨fun h => Prod.ext h hu.2, fun h => congrArg Prod.fst h⟩
      let eQ8 : (U ⧸ ApU) ≃* glQ8 :=
        (QuotientGroup.quotientMulEquivOfEq hresU_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective resU hresU_surj)
      have hcommU_le2 : Nat.card (commutator U) ≤ 2 :=
        card_commutator_le_two_of_central_Q8 ApU hApU_cent eQ8
      have hU_card : Nat.card U = 8 * Nat.card Ap := by
        have hm := Subgroup.card_mul_index ApU
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAp_le_U).toEquiv,
          ← card_quotient_eq_index, Nat.card_congr eQ8.toEquiv, card_glQ8] at hm
        omega
      have hUab_mul := Subgroup.card_mul_index (commutator U)
      rw [← card_quotient_eq_index, hU_card] at hUab_mul
      have hUab_le4 : Nat.card (Abelianization U) ≤ 4 := Nat.le_of_dvd (by decide) hGK2''
      have hAp_ge4 : 4 ≤ Nat.card Ap := by rcases hAp_4_or_16 with h | h <;> omega
      have hUab_eq : Nat.card (U ⧸ commutator U) = Nat.card (Abelianization U) := rfl
      rw [hUab_eq] at hUab_mul
      nlinarith
    · -- Case `p ≥ 5`: since `|Ap| ≤ 22` is a `p`-power, `|Ap| = p` (`Ap ≃* C_p`), so `Aut(Ap)` is abelian,
      -- `glSL2 = [GL₂(𝔽₃), GL₂(𝔽₃)]` acts trivially on `Ap`, and Schur–Zassenhaus on `G_{K₁}''`
      -- produces a `C_p`-quotient of `G_{K₁}''`, contradicting `|G_{K₁}''^ab| ∣ 3`!
      have hp_ge5 : 5 ≤ p := by
        have := hp_prime.two_le
        by_contra h
        interval_cases p <;> first | exact hp2 rfl | exact hp3 rfl | exact absurd hp_prime (by decide)
      have hAp_p : Nat.card Ap = p := by
        obtain ⟨k, hk⟩ := hAp_pgrp.exists_card_eq
        have hk1 : k = 1 := by
          by_contra hne
          have hk2 : 2 ≤ k := by
            rcases k with _ | _ | _
            · rw [pow_zero] at hk; omega
            · exact absurd rfl hne
            · omega
          have : 5 ^ 2 ≤ p ^ k := (Nat.pow_le_pow_left hp_ge5 2).trans (Nat.pow_le_pow_right (by omega) hk2)
          omega
        rw [hk, hk1, pow_one]
      haveI : IsCyclic Ap := isCyclic_of_prime_card hAp_p
      -- `Aut(Ap)` is abelian!
      have haut_ab : ∀ φ ψ : MulAut Ap, φ * ψ = ψ * φ := by
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Ap)
        intro φ ψ
        obtain ⟨m, hm⟩ := hg (φ g)
        obtain ⟨n, hn⟩ := hg (ψ g)
        dsimp only at hm hn
        apply MulEquiv.ext
        intro x
        obtain ⟨k, rfl⟩ := hg x
        change φ (ψ (g ^ k)) = ψ (φ (g ^ k))
        calc φ (ψ (g ^ k)) = φ ((ψ g) ^ k) := by rw [map_zpow]
          _ = φ ((g ^ n) ^ k) := by rw [← hn]
          _ = φ (g ^ (n * k)) := by rw [← zpow_mul]
          _ = (φ g) ^ (n * k) := by rw [map_zpow]
          _ = (g ^ m) ^ (n * k) := by rw [← hm]
          _ = g ^ (m * (n * k)) := by rw [← zpow_mul]
          _ = g ^ (n * (m * k)) := by congr 1; ring
          _ = (g ^ n) ^ (m * k) := by rw [zpow_mul]
          _ = (ψ g) ^ (m * k) := by rw [hn]
          _ = ψ (g ^ (m * k)) := by rw [← map_zpow]
          _ = ψ ((g ^ m) ^ k) := by rw [zpow_mul]
          _ = ψ ((φ g) ^ k) := by rw [hm]
          _ = ψ (φ (g ^ k)) := by rw [← map_zpow]
      -- Hence `ρ(g) = act2 (g, 1)` kills `glSL2 = derivedSeries GL2F3 1`!
      let ρ : GL2F3 →* MulAut Ap := act2.comp (MonoidHom.inl GL2F3 (Multiplicative (ZMod 3)))
      have hSL_triv : glSL2 ≤ ρ.ker := by
        rw [← derivedSeries_GL2F3.1, derivedSeries_succ, derivedSeries_zero, Subgroup.commutator_le]
        intro x _ y _
        change ρ (x * y * x⁻¹ * y⁻¹) = 1
        simp only [map_mul, map_inv]
        rw [haut_ab (ρ x) (ρ y), mul_assoc (ρ y), mul_inv_cancel, mul_one, mul_inv_cancel]
      -- Therefore `Ap` is central in `GK1'' = comap π'' (glSL2 × ⊥)` with `GK1'' / Ap ≃* glSL2` (order 24, coprime to `p`)!
      let GK1'' := Subgroup.comap π'' (glSL2.prod ⊥)
      let Ap1 : Subgroup GK1'' := Ap.subgroupOf GK1''
      haveI : Ap1.Normal := Subgroup.normal_subgroupOf
      have hAp_le_K1 : Ap ≤ GK1'' := fun a ha => by
        show π'' a ∈ glSL2.prod ⊥; rw [ha]; exact one_mem _
      have hAp1_cent : ∀ a ∈ Ap1, ∀ u : GK1'', a * u = u * a := by
        intro a ha u
        apply Subtype.ext
        have hact1 : act2 (π'' u.1) ⟨a.1, ha⟩ = ⟨a.1, ha⟩ := by
          have hu_eq : π'' u.1 = ((π'' u.1).1, 1) := Prod.ext rfl u.2.2
          rw [hu_eq]
          have hmem : (π'' u.1).1 ∈ ρ.ker := hSL_triv u.2.1
          change ρ (π'' u.1).1 ⟨a.1, ha⟩ = ⟨a.1, ha⟩
          rw [hmem]; rfl
        have hconj := (hact2_eq u.1 ⟨a.1, ha⟩).symm.trans (congrArg Subtype.val hact1)
        calc a.1 * u.1 = (u.1 * a.1 * u.1⁻¹) * u.1 := by rw [hconj]
          _ = u.1 * a.1 := by group
      have hAp1_card : Nat.card Ap1 = p := by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAp_le_K1).toEquiv, hAp_p]
      have hAp1_idx : Ap1.index = 24 := by
        let res1 : GK1'' →* glSL2 :=
          { toFun := fun u => ⟨(π'' u.1).1, u.2.1⟩
            map_one' := Subtype.ext (congrArg Prod.fst (map_one π''))
            map_mul' := fun x y => Subtype.ext (congrArg Prod.fst (map_mul π'' x.1 y.1)) }
        have hsurj : Function.Surjective res1 := by
          rintro ⟨g, hg⟩; obtain ⟨u, hu⟩ := hπ'' (g, 1)
          exact ⟨⟨u, by show π'' u ∈ glSL2.prod ⊥; rw [hu]; exact ⟨hg, rfl⟩⟩,
            Subtype.ext (by show (π'' u).1 = g; rw [hu])⟩
        have hker : res1.ker = Ap1 := by
          ext ⟨u, hu⟩
          simp only [MonoidHom.mem_ker, Subtype.ext_iff, res1,
            MonoidHom.coe_mk, OneHom.coe_mk]
          change (π'' u).1 = 1 ↔ π'' u = 1
          exact ⟨fun h => Prod.ext h hu.2, fun h => congrArg Prod.fst h⟩
        rw [← card_quotient_eq_index, ← hker,
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective res1 hsurj).toEquiv, card_glSL2]
      have hcop24 : Nat.Coprime (Nat.card Ap1) Ap1.index := by
        rw [hAp1_card, hAp1_idx]
        have hndvd : ¬ p ∣ 24 := by
          intro hd
          have hle : p ≤ 24 := Nat.le_of_dvd (by decide) hd
          interval_cases p <;> first | exact absurd hp_prime (by decide) | omega
        exact hp_prime.coprime_iff_not_dvd.mpr hndvd
      -- By Schur–Zassenhaus, `Ap1` has a complement `H` in `GK1''`; since `Ap1` is central, `H ⊴ GK1''` with `GK1'' / H ≃* Ap1 ≃* C_p`!
      haveI : Fintype Ap1 := Fintype.ofFinite Ap1
      obtain ⟨H, hH⟩ := Subgroup.exists_right_complement'_of_coprime (by
        rwa [Nat.card_eq_fintype_card] at hcop24)
      haveI : H.Normal := by
        refine ⟨fun h hh g => ?_⟩
        obtain ⟨⟨a, h'⟩, hah'⟩ := hH.2 g
        have hg_eq : g = a.1 * h'.1 := hah'.symm
        rw [hg_eq]
        have : a.1 * h'.1 * h * (a.1 * h'.1)⁻¹ = h'.1 * h * h'.1⁻¹ := by
          calc a.1 * h'.1 * h * (a.1 * h'.1)⁻¹
              = a.1 * (h'.1 * h * h'.1⁻¹) * a.1⁻¹ := by
                rw [mul_inv_rev]; simp only [mul_assoc]
            _ = (h'.1 * h * h'.1⁻¹) * a.1 * a.1⁻¹ := by rw [hAp1_cent a.1 a.2]
            _ = h'.1 * h * h'.1⁻¹ := by rw [mul_assoc, mul_inv_cancel, mul_one]
        rw [this]; exact mul_mem (mul_mem h'.2 hh) (inv_mem h'.2)
      -- `GK1'' ⧸ H` has order `p`, hence is cyclic (abelian), so `p ∣ |Abelianization GK1''| ∣ 3`, contradiction!
      have hq_card : Nat.card (GK1'' ⧸ H) = p := by
        have hmul_card : Nat.card GK1'' = Nat.card Ap1 * Nat.card H := by
          rw [← Nat.card_prod]
          exact Nat.card_congr (Equiv.ofBijective _ hH).symm
        have hm1 := Subgroup.card_mul_index H
        have hm2 := Subgroup.card_mul_index Ap1
        rw [hAp1_card, hAp1_idx] at hm2
        rw [hAp1_card] at hmul_card
        rw [← card_quotient_eq_index] at hm1
        have hcard_H : Nat.card H = 24 := by nlinarith
        rw [hcard_H] at hm1
        nlinarith
      haveI : IsCyclic (GK1'' ⧸ H) := isCyclic_of_prime_card hq_card
      have hq_comm : ∀ a b : GK1'' ⧸ H, a * b = b * a := by
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := GK1'' ⧸ H)
        intro a b; obtain ⟨m, rfl⟩ := hg a; obtain ⟨n, rfl⟩ := hg b
        rw [← zpow_add, add_comm, zpow_add]
      letI : CommGroup (GK1'' ⧸ H) := { (inferInstance : Group (GK1'' ⧸ H)) with mul_comm := hq_comm }
      let lift := Abelianization.lift (QuotientGroup.mk' H)
      have hsurj : Function.Surjective lift := fun q => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H q
        exact ⟨Abelianization.of x, rfl⟩
      have hp_dvd_ab : p ∣ Nat.card (Abelianization GK1'') := by
        rw [← hq_card, ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective lift hsurj).toEquiv]
        exact Subgroup.card_quotient_dvd_card lift.ker
      have hp_dvd3 : p ∣ 3 := hp_dvd_ab.trans hGK1''
      have hle3 := Nat.le_of_dvd (by decide) hp_dvd3
      omega

/-- Combined derived-length-4 corollary for `d_K = -1147`: any group `G` satisfying the
hypotheses of `yamamura1147_maximality` has derived series orders `144, 24, 8, 2, 1`. -/
theorem yamamura1147_derived_length_four {G : Type*} [Group G] [Finite G]
    (π : G →* TargetG144) (hπ : Function.Surjective π)
    (hN_le : Nat.card π.ker ≤ 22)
    (hGE : Nat.card (Abelianization (Subgroup.comap π ((⊥ : Subgroup GL2F3).prod ⊤))) = 3)
    (hGK1 : Nat.card (Abelianization (Subgroup.comap π (glSL2.prod ⊥))) = 3)
    (hGK2 : Nat.card (Abelianization (Subgroup.comap π (glQ8.prod ⊥))) = 4) :
    Nat.card (derivedSeries G 0) = 144 ∧
    Nat.card (derivedSeries G 1) = 24 ∧
    Nat.card (derivedSeries G 2) = 8 ∧
    Nat.card (derivedSeries G 3) = 2 ∧
    Nat.card (derivedSeries G 4) = 1 := by
  obtain ⟨_, ⟨e⟩⟩ := yamamura1147_maximality π hπ hN_le hGE hGK1 hGK2
  have hcard : ∀ n, Nat.card (derivedSeries G n) = Nat.card (derivedSeries TargetG144 n) := fun n => by
    have hmap : (derivedSeries G n).map e.toMonoidHom = derivedSeries TargetG144 n := by
      induction n with
      | zero =>
        rw [derivedSeries_zero, derivedSeries_zero]
        ext y; simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
        obtain ⟨x, rfl⟩ := e.surjective y; exact ⟨x, rfl⟩
      | succ k ih =>
        rw [derivedSeries_succ, derivedSeries_succ, ← ih, Subgroup.map_commutator]
    rw [← hmap]
    exact (Nat.card_congr (Equiv.ofBijective
      (fun x : derivedSeries G n => (⟨e x.1, ⟨x.1, x.2, rfl⟩⟩ : (derivedSeries G n).map e.toMonoidHom))
      ⟨fun x y h => Subtype.ext (e.injective (congrArg Subtype.val h)),
       fun ⟨y, x, hx, hy⟩ => ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩))
  simp only [hcard]
  exact derivedSeries_card_TargetG144

end Yamamura1147
