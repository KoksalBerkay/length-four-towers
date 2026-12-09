import Mathlib.GroupTheory.Solvable
import Yamamura996Target
import Yamamura996Group
import Yamamura1147

/-!
# Supporting group theory for the `-996` and `-1147` towers

Group-theoretic steps of the paper that are not covered by the main maximality and
Galois-group theorems:

* `cap996`, `cap1147`: the GRH degree caps `[K_ur : ℚ] < 2400` and `< 6336`, with the
  index-`288` subfield, give `|N| ≤ 8` and `|N'| ≤ 21`.
* `derivedSeries_ne_bot_of_surjective` and the two `no_surjection_*` theorems: a group whose
  third derived subgroup is trivial has no surjection onto `T₉₆ × C₃` or `GL₂(𝔽₃) × C₃`.
  This is the group theory behind the unconditional lower bound "tower length ≥ 4".
* `twEmb`, `twEmb_range`, `twistedEquivGL2`: inside `T_J`, the subgroup
  `{(g, e, e) : det g = (-1)^e}` of the diagonal group `T'₉₆` is isomorphic to `GL₂(𝔽₃)`.
* `s3GL`, `s3J`, `s3J_conj_glI`, `s3J_coreFree`: the subgroup `S₃ = {[[a,0],[b,1]]}` of
  `GL₂(𝔽₃) ≤ T'₉₆ ≤ T_J` contains no nontrivial normal subgroup of `T_J`; the single
  conjugator `glI` (which lies in `T'₉₆`) already moves every nontrivial element out of `S₃`.
-/

namespace YamamuraSupport

open Yamamura996
open scoped commutatorElement

/-! ### Degree caps -/

theorem cap996 (n : ℕ) (h : 288 * n < 2400) : n ≤ 8 := by omega

theorem cap1147 (n : ℕ) (h : 288 * n < 6336) : n ≤ 21 := by omega

/-! ### Derived length along surjections -/

theorem derivedSeries_ne_bot_of_surjective {Γ G : Type*} [Group Γ] [Group G]
    (f : Γ →* G) (hf : Function.Surjective f) (k : ℕ) (h : derivedSeries G k ≠ ⊥) :
    derivedSeries Γ k ≠ ⊥ := by
  intro hΓ
  apply h
  rw [← map_derivedSeries_eq hf k, hΓ, Subgroup.map_bot]

/-- A group of derived length at most `3` has no surjection onto `T₉₆ × C₃`. -/
theorem no_surjection_TargetG288 {Γ : Type*} [Group Γ] (hΓ : derivedSeries Γ 3 = ⊥)
    (f : Γ →* TargetG288) : ¬ Function.Surjective f := by
  intro hf
  have h3 : derivedSeries TargetG288 3 ≠ ⊥ := by
    intro hbot
    have hc := derivedSeries_card_TargetG288.2.2.2.1
    rw [hbot, Subgroup.card_bot] at hc
    omega
  exact derivedSeries_ne_bot_of_surjective f hf 3 h3 hΓ

/-- A group of derived length at most `3` has no surjection onto `GL₂(𝔽₃) × C₃`. -/
theorem no_surjection_TargetG144 {Γ : Type*} [Group Γ] (hΓ : derivedSeries Γ 3 = ⊥)
    (f : Γ →* Yamamura1147.TargetG144) : ¬ Function.Surjective f := by
  intro hf
  have h3 : derivedSeries Yamamura1147.TargetG144 3 ≠ ⊥ := by
    intro hbot
    have hc := Yamamura1147.derivedSeries_card_TargetG144.2.2.2.1
    rw [hbot, Subgroup.card_bot] at hc
    omega
  exact derivedSeries_ne_bot_of_surjective f hf 3 h3 hΓ

/-! ### The twisted copy of `GL₂(𝔽₃)` inside `T'₉₆ ≤ T_J` -/

/-- `true` exactly when `det g = -1`. -/
def twFlag (g : GL2F3) : Bool := decide (g.det ≠ 1)

private lemma neg_one_ne_one : (-1 : (ZMod 3)ˣ) ≠ 1 := by decide
private lemma neg_one_sq : (-1 : (ZMod 3)ˣ) * (-1 : (ZMod 3)ˣ) = 1 := by decide

lemma twFlag_of_det_one {g : GL2F3} (h : g.det = 1) : twFlag g = false := by
  simp [twFlag, h]

lemma twFlag_of_det_neg {g : GL2F3} (h : g.det = (-1 : (ZMod 3)ˣ)) : twFlag g = true := by
  simp [twFlag, h, neg_one_ne_one]

lemma alphaGL_of_det_one {g : GL2F3} (h : g.det = 1) : alphaGL g = g := by
  simp [alphaGL, h]

lemma alphaGL_of_det_neg {g : GL2F3} (h : g.det = (-1 : (ZMod 3)ˣ)) :
    alphaGL g = negI_GL2 * g := by
  simp [alphaGL, h, neg_one_ne_one]

lemma TargetJ.mul_mk (g₁ g₂ : GL2F3) (u₁ v₁ u₂ v₂ : Bool) :
    (⟨g₁, u₁, v₁⟩ : TargetJ) * ⟨g₂, u₂, v₂⟩ =
      ⟨g₁ * (if v₁ then alphaGL g₂ else g₂) * (if u₁ && u₂ then negI_GL2 else 1),
        xor u₁ u₂, xor v₁ v₂⟩ := rfl

/-- `g ↦ (g, e(g), e(g))` with `(-1)^{e(g)} = det g`. -/
def twEmb : GL2F3 →* TargetJ where
  toFun g := ⟨g, twFlag g, twFlag g⟩
  map_one' := by
    show (⟨1, twFlag 1, twFlag 1⟩ : TargetJ) = ⟨1, false, false⟩
    rw [twFlag_of_det_one (by simp)]
  map_mul' g h := by
    rw [TargetJ.mul_mk]
    rcases det_eq_one_or_neg_one g with hg | hg <;>
      rcases det_eq_one_or_neg_one h with hh | hh
    · have hgh : (g * h).det = 1 := by rw [map_mul, hg, hh, one_mul]
      rw [twFlag_of_det_one hgh, twFlag_of_det_one hg, twFlag_of_det_one hh]
      simp
    · have hgh : (g * h).det = (-1 : (ZMod 3)ˣ) := by rw [map_mul, hg, hh, one_mul]
      rw [twFlag_of_det_neg hgh, twFlag_of_det_one hg, twFlag_of_det_neg hh]
      simp
    · have hgh : (g * h).det = (-1 : (ZMod 3)ˣ) := by rw [map_mul, hg, hh, mul_one]
      rw [twFlag_of_det_neg hgh, twFlag_of_det_neg hg, twFlag_of_det_one hh,
        alphaGL_of_det_one hh]
      simp
    · have hgh : (g * h).det = 1 := by rw [map_mul, hg, hh, neg_one_sq]
      rw [twFlag_of_det_one hgh, twFlag_of_det_neg hg, twFlag_of_det_neg hh,
        alphaGL_of_det_neg hh]
      simp only [ite_true, Bool.and_self, Bool.xor_self]
      congr 1
      rw [mul_assoc, mul_assoc, ← negI_GL2_comm h, ← mul_assoc negI_GL2 negI_GL2, negI_GL2_sq,
        one_mul]

lemma twEmb_injective : Function.Injective twEmb := by
  intro g h hgh
  have := congrArg TargetJ.g hgh
  exact this

/-- The image of `twEmb` is `{(g, e, e) : det g = (-1)^e}`. -/
theorem twEmb_range (x : TargetJ) :
    x ∈ twEmb.range ↔ x.u = x.v ∧ (x.g.det = 1 ↔ x.u = false) := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨rfl, ?_⟩
    show g.det = 1 ↔ twFlag g = false
    rcases det_eq_one_or_neg_one g with hg | hg
    · simp [twFlag_of_det_one hg, hg]
    · simp [twFlag_of_det_neg hg, hg, neg_one_ne_one]
  · rintro ⟨huv, hdet⟩
    refine ⟨x.g, ?_⟩
    rcases x with ⟨g, u, v⟩
    simp only at huv hdet
    subst huv
    show (⟨g, twFlag g, twFlag g⟩ : TargetJ) = ⟨g, u, u⟩
    rcases det_eq_one_or_neg_one g with hg | hg
    · rw [twFlag_of_det_one hg, (hdet.mp hg).symm]
    · rw [twFlag_of_det_neg hg]
      cases u
      · exact absurd (hdet.mpr rfl) (by rw [hg]; exact neg_one_ne_one)
      · rfl

/-- The twisted subgroup is isomorphic to `GL₂(𝔽₃)`. -/
noncomputable def twistedEquivGL2 : GL2F3 ≃* twEmb.range :=
  MonoidHom.ofInjective twEmb_injective

/-! ### The subgroup `S₃ = {[[a, 0], [b, 1]]}` is core-free -/

/-- `GL₂(𝔽₃) → T_J`, `g ↦ (g, 0, 0)`. -/
def glToJ : GL2F3 →* TargetJ where
  toFun g := ⟨g, false, false⟩
  map_one' := rfl
  map_mul' g h := by rw [TargetJ.mul_mk]; simp

/-- Lower-triangular matrices `[[a, 0], [b, 1]]`: the subgroup `⟨c, s⟩ ≅ S₃` of the paper. -/
def s3GL : Subgroup GL2F3 where
  carrier := {g | g.1 0 1 = 0 ∧ g.1 1 1 = 1}
  one_mem' := by simp
  mul_mem' := by
    rintro g h ⟨hg1, hg2⟩ ⟨hh1, hh2⟩
    refine ⟨?_, ?_⟩
    · simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hg1, hh1]
    · simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hh1, hg2, hh2]
  inv_mem' := by
    rintro g ⟨hg1, hg2⟩
    have hdet : g.1 0 0 ≠ 0 := by
      intro h0
      have hd := g.det.ne_zero
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h0, hg1] at hd
      simp at hd
    have hmul : (g * g⁻¹).1 = 1 := by rw [mul_inv_cancel]; rfl
    have e01 := congrFun (congrFun hmul 0) 1
    have e11 := congrFun (congrFun hmul 1) 1
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hg1, hg2, zero_mul, add_zero,
      one_mul, Matrix.one_apply] at e01 e11
    simp at e01 e11
    show (g⁻¹).1 0 1 = 0 ∧ (g⁻¹).1 1 1 = 1
    rw [Matrix.coe_units_inv]
    have hq : (g.1)⁻¹ 0 1 = 0 := e01.resolve_left hdet
    refine ⟨hq, ?_⟩
    rw [hq, mul_zero, zero_add] at e11
    exact e11

def s3J : Subgroup TargetJ := s3GL.map glToJ

/-- `i = [[0, 1], [2, 0]]`. -/
def glIinv : GL2F3 := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0 : ZMod 3), 2; 1, 0] (by decide)

lemma glI_inv : (Yamamura996.glI)⁻¹ = glIinv := by
  rw [inv_eq_iff_mul_eq_one]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma conj_key : ∀ a b : ZMod 3,
    (!![(0 : ZMod 3), 1; 2, 0] * !![a, 0; b, 1] * !![(0 : ZMod 3), 2; 1, 0]) 0 1 = 0 →
    (!![(0 : ZMod 3), 1; 2, 0] * !![a, 0; b, 1] * !![(0 : ZMod 3), 2; 1, 0]) 1 1 = 1 →
    b = 0 ∧ a = 1 := by
  intro a b
  simp only [Matrix.mul_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  revert a b
  decide

/-- Conjugation by `i` moves every nontrivial element of `S₃` out of `S₃`. -/
theorem s3GL_conj_glI (g : GL2F3) (hg : g ∈ s3GL)
    (hc : Yamamura996.glI * g * (Yamamura996.glI)⁻¹ ∈ s3GL) : g = 1 := by
  obtain ⟨hg1, hg2⟩ := hg
  obtain ⟨hc1, hc2⟩ := hc
  rw [glI_inv] at hc1 hc2
  have hgm : g.1 = !![g.1 0 0, 0; g.1 1 0, 1] := by
    conv_lhs => rw [Matrix.eta_fin_two g.1]
    rw [hg1, hg2]
  have hI : (Yamamura996.glI).1 = !![(0 : ZMod 3), 1; 2, 0] := rfl
  have hIi : glIinv.1 = !![(0 : ZMod 3), 2; 1, 0] := rfl
  rw [Units.val_mul, Units.val_mul, hI, hIi, hgm] at hc1 hc2
  obtain ⟨hb, ha⟩ := conj_key _ _ hc1 hc2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha, hb, hg1, hg2]

theorem s3J_conj_glI (x : TargetJ) (hx : x ∈ s3J)
    (hc : glToJ Yamamura996.glI * x * (glToJ Yamamura996.glI)⁻¹ ∈ s3J) : x = 1 := by
  obtain ⟨g, hg, rfl⟩ := hx
  have hinj : Function.Injective glToJ := fun a b h => congrArg TargetJ.g h
  rw [← map_inv, ← map_mul, ← map_mul] at hc
  obtain ⟨h', hh', hEq⟩ := hc
  have := hinj hEq
  subst this
  rw [s3GL_conj_glI g hg hh', map_one]

/-- `glToJ glI` lies in the diagonal subgroup `T'₉₆ = {(g, e, e)}`. -/
lemma glToJ_glI_diag : (glToJ Yamamura996.glI).u = (glToJ Yamamura996.glI).v := rfl

/-- A subgroup of `S₃` that is stable under conjugation by `i` is trivial. -/
theorem s3J_eq_bot_of_conj (N : Subgroup TargetJ) (hN : N ≤ s3J)
    (hconj : ∀ x ∈ N, glToJ Yamamura996.glI * x * (glToJ Yamamura996.glI)⁻¹ ∈ N) : N = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  exact s3J_conj_glI x (hN hx) (hN (hconj x hx))

/-- `S₃` contains no nontrivial normal subgroup of `T_J`. -/
theorem s3J_coreFree (N : Subgroup TargetJ) [N.Normal] (hN : N ≤ s3J) : N = ⊥ :=
  s3J_eq_bot_of_conj N hN fun x hx => Subgroup.Normal.conj_mem inferInstance x hx _

/-- The generators `c = [[1,0],[1,1]]` and `s = [[2,0],[0,1]]` lie in `S₃`. -/
lemma glC_mem_s3GL : Yamamura996.glC ∈ s3GL := ⟨rfl, rfl⟩

def glS : GL2F3 := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(2 : ZMod 3), 0; 0, 1] (by decide)

lemma glS_mem_s3GL : glS ∈ s3GL := ⟨rfl, rfl⟩

lemma closure_cs_le_s3GL : Subgroup.closure {Yamamura996.glC, glS} ≤ s3GL := by
  rw [Subgroup.closure_le]
  rintro x (rfl | rfl)
  · exact glC_mem_s3GL
  · exact glS_mem_s3GL

/-- `S₃` avoids the central involution `-I`. -/
lemma negI_not_mem_s3GL : negI_GL2 ∉ s3GL := by
  rintro ⟨-, h⟩
  exact absurd h (by decide)

/-- `|S₃| = 6`. -/
theorem card_s3GL : Nat.card s3GL = 6 := by
  let e : s3GL ≃ {p : ZMod 3 × ZMod 3 // p.1 ≠ 0} :=
    { toFun := fun g => ⟨(g.1.1 0 0, g.1.1 1 0), by
        intro h0
        have hd := g.1.det.ne_zero
        rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, g.2.1] at hd
        simp only at h0
        simp [h0] at hd⟩
      invFun := fun p => ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![p.1.1, 0; p.1.2, 1]
        (by simpa [Matrix.det_fin_two] using p.2), rfl, rfl⟩
      left_inv := fun g => by
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j
        · rfl
        · exact g.2.1.symm
        · rfl
        · exact g.2.2.symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-! ### The diagonal subgroup `T'₉₆ = {(g, e, e)}` -/

def diagJ : Subgroup TargetJ where
  carrier := {x | x.u = x.v}
  one_mem' := rfl
  mul_mem' := by
    rintro ⟨g₁, u₁, v₁⟩ ⟨g₂, u₂, v₂⟩ h₁ h₂
    simp only [Set.mem_setOf_eq] at h₁ h₂ ⊢
    show xor u₁ u₂ = xor v₁ v₂
    rw [h₁, h₂]
  inv_mem' := by
    rintro ⟨g, u, v⟩ h
    exact h

lemma glToJ_glI_mem_diagJ : glToJ Yamamura996.glI ∈ diagJ := rfl

lemma s3J_le_diagJ : s3J ≤ diagJ := by
  rintro _ ⟨g, -, rfl⟩
  rfl

lemma twEmb_range_le_diagJ : twEmb.range ≤ diagJ := by
  rintro _ ⟨g, rfl⟩
  rfl

theorem card_diagJ : Nat.card diagJ = 96 := by
  let e : diagJ ≃ GL2F3 × Bool :=
    { toFun := fun x => (x.1.g, x.1.u)
      invFun := fun p => ⟨⟨p.1, p.2, p.2⟩, rfl⟩
      left_inv := fun x => by
        obtain ⟨⟨g, u, v⟩, h⟩ := x
        change u = v at h
        subst h
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, card_GL2F3,
    Nat.card_eq_fintype_card, Fintype.card_bool]

/-- `S₃` contains no nontrivial normal subgroup of `T'₉₆` (the case `d_K = -1147`). -/
theorem s3J_coreFree_diagJ (N : Subgroup diagJ) [N.Normal]
    (hN : N.map diagJ.subtype ≤ s3J) : N = ⊥ := by
  let a : diagJ := ⟨glToJ Yamamura996.glI, glToJ_glI_mem_diagJ⟩
  have hconj : ∀ x ∈ N.map diagJ.subtype,
      glToJ Yamamura996.glI * x * (glToJ Yamamura996.glI)⁻¹ ∈ N.map diagJ.subtype := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx
    have hmem : a * y * a⁻¹ ∈ N := Subgroup.Normal.conj_mem inferInstance y hy a
    have himg : diagJ.subtype (a * y * a⁻¹) = glToJ Yamamura996.glI * x *
        (glToJ Yamamura996.glI)⁻¹ := by
      rw [map_mul, map_mul, map_inv, hyx]
      rfl
    exact Subgroup.mem_map.mpr ⟨_, hmem, himg⟩
  have h := s3J_eq_bot_of_conj (N.map diagJ.subtype) hN hconj
  rw [eq_bot_iff]
  intro y hy
  have : diagJ.subtype y ∈ N.map diagJ.subtype := Subgroup.mem_map.mpr ⟨y, hy, rfl⟩
  rw [h, Subgroup.mem_bot] at this
  rw [Subgroup.mem_bot]
  exact Subtype.ext this

/-! ### A general criterion for derived length at least `4` -/

lemma comm_comm_mem_derivedSeries_two {G : Type*} [Group G] (x₁ y₁ x₂ y₂ : G) :
    ⁅⁅x₁, y₁⁆, ⁅x₂, y₂⁆⁆ ∈ derivedSeries G 2 := by
  rw [derivedSeries_succ, derivedSeries_succ, derivedSeries_zero]
  exact Subgroup.commutator_mem_commutator
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top x₁) (Subgroup.mem_top y₁))
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top x₂) (Subgroup.mem_top y₂))

private lemma prod_comm_comm {A : Type*} [CommGroup A] (x₁ y₁ x₂ y₂ : Equiv.Perm (Fin 4)) :
    (⁅⁅x₁, y₁⁆, ⁅x₂, y₂⁆⁆, (1 : A)) =
      ⁅⁅((x₁, 1) : Equiv.Perm (Fin 4) × A), ((y₁, 1) : Equiv.Perm (Fin 4) × A)⁆,
        ⁅((x₂, 1) : Equiv.Perm (Fin 4) × A), ((y₂, 1) : Equiv.Perm (Fin 4) × A)⁆⁆ := by
  simp only [commutatorElement_def, Prod.mk_mul_mk, Prod.inv_mk, mul_one, inv_one]

set_option maxRecDepth 8000 in
/-- `V₄ × 1` lies in the second derived subgroup of `S₄ × A`. -/
theorem V4_prod_le_derivedSeries_two (A : Type*) [CommGroup A] :
    V4Perm.prod (⊥ : Subgroup A) ≤ derivedSeries (Equiv.Perm (Fin 4) × A) 2 := by
  rintro ⟨v, a⟩ ⟨hv, ha⟩
  have ha1 : a = 1 := ha
  subst ha1
  rcases hv with rfl | rfl | rfl | rfl
  · exact one_mem _
  · have h : ((Equiv.swap (0 : Fin 4) 1) * (Equiv.swap (2 : Fin 4) 3)) =
        ⁅⁅(Equiv.swap (2 : Fin 4) 3), (Equiv.swap (1 : Fin 4) 2)⁆,
          ⁅(Equiv.swap (1 : Fin 4) 2), (Equiv.swap (0 : Fin 4) 1) * (Equiv.swap (0 : Fin 4) 2)⁆⁆ := by
      ext x; fin_cases x <;> decide
    rw [h, prod_comm_comm]
    exact comm_comm_mem_derivedSeries_two _ _ _ _
  · have h : ((Equiv.swap (0 : Fin 4) 2) * (Equiv.swap (1 : Fin 4) 3)) =
        ⁅⁅(Equiv.swap (2 : Fin 4) 3), (Equiv.swap (1 : Fin 4) 2)⁆,
          ⁅(Equiv.swap (1 : Fin 4) 2) * (Equiv.swap (2 : Fin 4) 3),
            (Equiv.swap (0 : Fin 4) 1) * (Equiv.swap (0 : Fin 4) 2) * (Equiv.swap (0 : Fin 4) 3)⁆⁆ := by
      ext x; fin_cases x <;> decide
    rw [h, prod_comm_comm]
    exact comm_comm_mem_derivedSeries_two _ _ _ _
  · have h : ((Equiv.swap (0 : Fin 4) 3) * (Equiv.swap (1 : Fin 4) 2)) =
        ⁅⁅(Equiv.swap (2 : Fin 4) 3), (Equiv.swap (1 : Fin 4) 2)⁆,
          ⁅(Equiv.swap (1 : Fin 4) 2), (Equiv.swap (0 : Fin 4) 1)⁆⁆ := by
      ext x; fin_cases x <;> decide
    rw [h, prod_comm_comm]
    exact comm_comm_mem_derivedSeries_two _ _ _ _

/-- **Criterion.** Let `Γ` be a finite group with a normal subgroup of order `2` and quotient
`S₄ × A`, `A` abelian. If the preimage `B` of `A₄ × 1` has abelianization of odd order, then
`Γ` has derived length at least `4`. -/
theorem criterion_derived_length {Γ A : Type*} [Group Γ] [Finite Γ] [CommGroup A]
    (ψ : Γ →* Equiv.Perm (Fin 4) × A) (hψ : Function.Surjective ψ) (hker2 : Nat.card ψ.ker = 2)
    (hB_odd : Odd (Nat.card (Abelianization
      (Subgroup.comap ψ ((alternatingGroup (Fin 4)).prod (⊥ : Subgroup A)))))) :
    derivedSeries Γ 3 ≠ ⊥ := by
  classical
  -- The kernel is `{1, z}` with `z` central of order `2`.
  have hnt_ker : Nontrivial ψ.ker := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨zsub, hzsub_ne1⟩ := exists_ne (1 : ψ.ker)
  let z : Γ := zsub.1
  have hz_mem : z ∈ ψ.ker := zsub.2
  have hz_ne1 : z ≠ 1 := fun h => hzsub_ne1 (Subtype.ext h)
  have hz_ord : orderOf zsub = 2 := by
    have hdvd : orderOf zsub ∣ Nat.card ψ.ker := orderOf_dvd_natCard zsub
    rw [hker2] at hdvd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hdvd with h1 | h2'
    · exact (hzsub_ne1 (orderOf_eq_one_iff.mp h1)).elim
    · exact h2'
  have hz2 : z * z = 1 := by
    have h := pow_orderOf_eq_one zsub
    rw [hz_ord, sq] at h
    exact congrArg Subtype.val h
  have hker_eq : ∀ x ∈ ψ.ker, x = 1 ∨ x = z := by
    intro x hx
    haveI : Fintype ψ.ker := Fintype.ofFinite _
    have hpair : ({1, zsub} : Finset ψ.ker).card = 2 := Finset.card_pair hzsub_ne1.symm
    have huniv : ({1, zsub} : Finset ψ.ker) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hpair, ← Nat.card_eq_fintype_card, hker2])
    have hmem : (⟨x, hx⟩ : ψ.ker) ∈ ({1, zsub} : Finset ψ.ker) := by
      rw [huniv]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · left; exact congrArg Subtype.val h
    · right; exact congrArg Subtype.val h
  have hz_cent : ∀ g : Γ, z * g = g * z := by
    intro g
    have hconj : g * z * g⁻¹ ∈ ψ.ker := by
      change ψ (g * z * g⁻¹) = 1
      rw [map_mul, map_mul, map_inv, show ψ z = 1 from hz_mem, mul_one, mul_inv_cancel]
    rcases hker_eq _ hconj with h1 | hz'
    · exfalso
      have : z = 1 := by
        calc z = g⁻¹ * (g * z * g⁻¹) * g := by group
          _ = g⁻¹ * 1 * g := by rw [h1]
          _ = 1 := by group
      exact hz_ne1 this
    · calc z * g = (g * z * g⁻¹) * g := by rw [hz']
        _ = g * z := by group
  have hker_of_eq : ∀ x y : Γ, ψ x = ψ y → x = y ∨ x = z * y := by
    intro x y hxy
    have hmem : x * y⁻¹ ∈ ψ.ker := by
      change ψ (x * y⁻¹) = 1; rw [map_mul, map_inv, hxy, mul_inv_cancel]
    rcases hker_eq _ hmem with h1 | hz'
    · left; exact eq_of_mul_inv_eq_one h1
    · right; calc x = (x * y⁻¹) * y := by group
        _ = z * y := by rw [hz']
  have hcard_comap : ∀ H : Subgroup (Equiv.Perm (Fin 4) × A),
      Nat.card (H.comap ψ) = 2 * Nat.card H := by
    intro H
    let ψH : H.comap ψ →* H := (ψ.restrict (H.comap ψ)).codRestrict H (fun x => x.2)
    have hsurjH : Function.Surjective ψH := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hψ y
      exact ⟨⟨x, hy⟩, rfl⟩
    have hkerH : Nat.card ψH.ker = 2 := by
      let eqv : ψH.ker ≃ ψ.ker :=
        { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
          invFun := fun k => ⟨⟨k.1, by
            change ψ k.1 ∈ H; rw [show ψ k.1 = 1 from k.2]; exact one_mem H⟩, Subtype.ext k.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr eqv, hker2]
    have hm := Subgroup.card_mul_index ψH.ker
    rw [hkerH, ← card_quotient_eq_index,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψH hsurjH).toEquiv] at hm
    omega
  -- `B = ψ⁻¹(A₄ × 1)` and its index-`3` normal subgroup `U = ψ⁻¹(V₄ × 1)`.
  let HB : Subgroup (Equiv.Perm (Fin 4) × A) := (alternatingGroup (Fin 4)).prod ⊥
  let B : Subgroup Γ := HB.comap ψ
  let HV4 : Subgroup (Equiv.Perm (Fin 4) × A) := V4Perm.prod ⊥
  let UG : Subgroup Γ := HV4.comap ψ
  have hUG_le_B : UG ≤ B := fun g hg => ⟨V4Perm_le_alternating hg.1, hg.2⟩
  let U : Subgroup B := UG.subgroupOf B
  have hHB_card : Nat.card HB = 12 := by
    rw [card_subgroup_prod, Subgroup.card_bot]
    have hA4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [hA4]
  have hHV4_card : Nat.card HV4 = 4 := by
    rw [card_subgroup_prod, V4Perm_card, Subgroup.card_bot]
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
    haveI : UG.Normal := comap_normal' ψ HV4
    exact Subgroup.normal_subgroupOf
  -- An element `c ∈ B` of order `3`.
  obtain ⟨c0, hc0_pi⟩ := hψ (cycle3, 1)
  have hcyc3 : cycle3 ^ 3 = 1 := by decide
  have hcyc_sign : Equiv.Perm.sign cycle3 = 1 := by decide
  have hc0_3_ker : c0 ^ 3 ∈ ψ.ker := by
    change ψ (c0 ^ 3) = 1
    rw [map_pow, hc0_pi, Prod.pow_mk, hcyc3, one_pow]; rfl
  let c : Γ := if c0 ^ 3 = 1 then c0 else z * c0
  have hc_pi : ψ c = (cycle3, 1) := by
    dsimp only [c]; split_ifs
    · exact hc0_pi
    · rw [map_mul, show ψ z = 1 from hz_mem, one_mul, hc0_pi]
  have hc_B : c ∈ B := by
    change ψ c ∈ HB; rw [hc_pi]
    exact ⟨hcyc_sign, rfl⟩
  have hc3 : c ^ 3 = 1 := by
    dsimp only [c]; split_ifs with h1
    · exact h1
    · rcases hker_eq _ hc0_3_ker with h1' | hz'
      · exact (h1 h1').elim
      · have hcomm : Commute z c0 := hz_cent c0
        calc (z * c0) ^ 3 = z ^ 3 * c0 ^ 3 := hcomm.mul_pow 3
          _ = (z * z * z) * z := by rw [hz', pow_succ, pow_succ, pow_one]
          _ = 1 := by rw [hz2, one_mul, hz2]
  -- `U` is non-abelian, by the index-`3` norm map.
  have hU_not_comm : ¬ ∀ x y : U, x * y = y * x := by
    intro hUcomm
    letI : CommGroup U := mkCommGroup hUcomm
    let cB : B := ⟨c, hc_B⟩
    have hcB3 : cB ^ 3 = 1 := Subtype.ext hc3
    have hcBU : cB ∉ U := by
      intro hmem
      have h1 : (ψ c).1 ∈ V4Perm := hmem.1
      rw [hc_pi] at h1
      change cycle3 ∈ V4Perm at h1
      exact absurd h1 (by decide)
    let α : MulAut U :=
      { toFun := fun u => ⟨cB * u.1 * cB⁻¹, hU_norm.conj_mem _ u.2 cB⟩
        invFun := fun u => ⟨cB⁻¹ * u.1 * cB, by
          have := hU_norm.conj_mem _ u.2 cB⁻¹; simpa using this⟩
        left_inv := fun u => Subtype.ext (by group)
        right_inv := fun u => Subtype.ext (by group)
        map_mul' := fun u v => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
    have hα3 : α ^ 3 = 1 := by
      apply MulEquiv.ext; intro u; apply Subtype.ext
      simp only [pow_succ, pow_zero, one_mul, MulAut.mul_apply, MulAut.one_apply, α,
        MulEquiv.coe_mk, Equiv.coe_fn_mk]
      calc cB * (cB * (cB * u.1 * cB⁻¹) * cB⁻¹) * cB⁻¹
          = (cB * cB * cB) * u.1 * (cB * cB * cB)⁻¹ := by group
        _ = cB ^ 3 * u.1 * (cB ^ 3)⁻¹ := by rw [pow_succ, pow_succ, pow_one]
        _ = u.1 := by rw [hcB3]; group
    obtain ⟨Ψ, hΨ⟩ := exists_norm_hom_of_index_three U hU_idx cB hcB3 hcBU (MonoidHom.id U) α hα3
      (fun _ => rfl)
    have hz_UG : z ∈ UG := by
      change ψ z ∈ HV4; rw [show ψ z = 1 from hz_mem]; exact one_mem HV4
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
      haveI : Nontrivial Ψ.range :=
        ⟨⟨⟨Ψ zU.1, ⟨zU.1, rfl⟩⟩, 1, fun h => hΨz_ne1 (congrArg Subtype.val h)⟩⟩
      exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    have hran_dvd8 : Nat.card Ψ.range ∣ 8 := by
      rw [← hU_card]; exact Subgroup.card_subgroup_dvd_card Ψ.range
    have h2_dvd_ran : 2 ∣ Nat.card Ψ.range := by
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
  -- If `Γ⁽³⁾ = 1`, then `Γ''` is abelian and `U = Γ'' · ⟨z⟩` would be abelian.
  intro h3
  apply hU_not_comm
  have hcomm2 : ∀ x ∈ derivedSeries Γ 2, ∀ y ∈ derivedSeries Γ 2, x * y = y * x := by
    intro x hx y hy
    have hm : ⁅x, y⁆ ∈ derivedSeries Γ 3 := by
      rw [derivedSeries_succ]; exact Subgroup.commutator_mem_commutator hx hy
    rw [h3, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hm
    exact hm
  have hlift : ∀ u ∈ UG, ∃ g ∈ derivedSeries Γ 2, u = g ∨ u = z * g := by
    intro u hu
    have hmem : ψ u ∈ (derivedSeries Γ 2).map ψ := by
      rw [map_derivedSeries_eq hψ 2]; exact V4_prod_le_derivedSeries_two A hu
    obtain ⟨g, hg, hgu⟩ := hmem
    exact ⟨g, hg, hker_of_eq u g hgu.symm⟩
  intro x y
  apply Subtype.ext; apply Subtype.ext
  obtain ⟨gx, hgx, hx⟩ := hlift x.1.1 x.2
  obtain ⟨gy, hgy, hy⟩ := hlift y.1.1 y.2
  have hc : Commute gx gy := hcomm2 gx hgx gy hgy
  have hcz : ∀ g : Γ, Commute z g := hz_cent
  show x.1.1 * y.1.1 = y.1.1 * x.1.1
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
  · exact hc.eq
  · exact (Commute.mul_right (hcz gx).symm hc).eq
  · exact (Commute.mul_left (hcz gy) hc).eq
  · exact (Commute.mul_left ((Commute.refl z).mul_right (hcz gy))
      (Commute.mul_right (hcz gx).symm hc)).eq

/-- Field-theoretic form: a group of derived length at most `3` (such as `Gal(K₃/K)`) has no
quotient satisfying the hypotheses of the criterion. -/
theorem no_surjection_of_criterion {Δ Γ A : Type*} [Group Δ] [Group Γ] [Finite Γ] [CommGroup A]
    (hΔ : derivedSeries Δ 3 = ⊥) (f : Δ →* Γ)
    (ψ : Γ →* Equiv.Perm (Fin 4) × A) (hψ : Function.Surjective ψ) (hker2 : Nat.card ψ.ker = 2)
    (hB_odd : Odd (Nat.card (Abelianization
      (Subgroup.comap ψ ((alternatingGroup (Fin 4)).prod (⊥ : Subgroup A)))))) :
    ¬ Function.Surjective f := fun hf =>
  derivedSeries_ne_bot_of_surjective f hf 3
    (criterion_derived_length ψ hψ hker2 hB_odd) hΔ

end YamamuraSupport
