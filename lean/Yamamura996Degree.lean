import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Abelianization.Finite
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Group-theoretic degree theorem for Yamamura's discriminant -996 case

Proves that if `G` is a finite group with normal subgroup `N` such that:
- `G ⧸ N ≃* S₄ × C₂ × C₃`,
- `Nat.card N ≤ 8` (Dedekind GRH cap from Yamamura II),
- `Nat.card (Abelianization G_F) = 6` (certified `Cl(F) ≅ C₆`),
- `Nat.card (Abelianization G_K1) ∣ 3` (certified `Cl(K₁) ≅ C₃`),
then `Nat.card N = 2` and `Nat.card G = 288` (giving `[K_ur : ℚ] = 576`).
-/

namespace Yamamura996

open Subgroup

/-! ### Reusable group-theoretic lemmas -/

lemma abelianization_of_surj {G : Type*} [Group G] :
    Function.Surjective (Abelianization.of : G → Abelianization G) :=
  QuotientGroup.mk_surjective

lemma mk_eq_one_iff {G : Type*} [Group G] {N : Subgroup G} [N.Normal] (x : G) :
    (QuotientGroup.mk x : G ⧸ N) = 1 ↔ x ∈ N := by
  rw [← QuotientGroup.mk_one, QuotientGroup.eq]
  simp

lemma card_quotient_eq_index {G : Type*} [Group G] (H : Subgroup G) :
    Nat.card (G ⧸ H) = H.index :=
  (Subgroup.index_eq_card H).symm

lemma pow_natCard_eq_one {G : Type*} [Group G] [Finite G] (a : G) :
    a ^ Nat.card G = 1 := by
  haveI : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact pow_card_eq_one

@[implicit_reducible]
def mkCommGroup {G : Type*} [Group G] (hcomm : ∀ x y : G, x * y = y * x) : CommGroup G :=
  { ‹Group G› with mul_comm := hcomm }

lemma card_abelianization_of_comm {G : Type*} [Group G] [Finite G]
    (hcomm : ∀ x y : G, x * y = y * x) : Nat.card (Abelianization G) = Nat.card G := by
  have hbot : commutator G = ⊥ := by
    rw [commutator_eq_closure, eq_bot_iff, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    change x * y * x⁻¹ * y⁻¹ = 1
    rw [hcomm x y]; group
  have hm := Subgroup.card_mul_index (commutator G)
  have h1 : Nat.card (commutator G) = 1 := by rw [hbot]; exact Subgroup.card_bot
  rw [h1, one_mul, ← card_quotient_eq_index] at hm
  exact hm

lemma card_subgroup_prod {G H : Type*} [Group G] [Group H] (A : Subgroup G) (B : Subgroup H) :
    Nat.card (A.prod B) = Nat.card A * Nat.card B := by
  let eqv : (A.prod B) ≃ A × B :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr eqv, Nat.card_prod]

lemma map_subtype_normal_of_char {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    (H : Subgroup N) [H.Characteristic] : (H.map N.subtype).Normal := by
  constructor
  rintro _ ⟨n, hn, rfl⟩ g
  let φ : MulAut N :=
    { toFun := fun x => ⟨g * x.1 * g⁻¹, ‹N.Normal›.conj_mem _ x.2 g⟩
      invFun := fun x => ⟨g⁻¹ * x.1 * g, by have := ‹N.Normal›.conj_mem _ x.2 g⁻¹; simpa using this⟩
      left_inv := fun x => Subtype.ext (by group)
      right_inv := fun x => Subtype.ext (by group)
      map_mul' := fun x y => Subtype.ext (by
        simp only [Subgroup.coe_mul]; group) }
  have hmem : φ n ∈ H := by
    have hcomap : H.comap φ.symm.toMonoidHom = H := ‹H.Characteristic›.fixed φ.symm
    have h1 : φ n ∈ H.comap φ.symm.toMonoidHom := by
      change φ.symm (φ n) ∈ H
      rw [MulEquiv.symm_apply_apply]; exact hn
    rwa [hcomap] at h1
  exact ⟨φ n, hmem, rfl⟩

lemma comap_normal' {G H : Type*} [Group G] [Group H] (f : G →* H) (K : Subgroup H) [K.Normal] :
    (K.comap f).Normal :=
  ⟨fun n hn g => by
    change f (g * n * g⁻¹) ∈ K
    rw [map_mul, map_mul, map_inv]
    exact ‹K.Normal›.conj_mem _ hn (f g)⟩

/-- The normal Klein four subgroup `V₄` of `S₄`. -/
def V4Perm : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := { σ | σ = 1 ∨ σ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
    σ = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ σ = Equiv.swap 0 3 * Equiv.swap 1 2 }
  one_mem' := Or.inl rfl
  mul_mem' := by intro a b ha hb; revert a b ha hb; decide
  inv_mem' := by intro a ha; revert a ha; decide

instance : DecidablePred (· ∈ V4Perm) := fun σ => by
  change Decidable (σ = 1 ∨ σ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
    σ = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ σ = Equiv.swap 0 3 * Equiv.swap 1 2)
  infer_instance

lemma V4Perm_le_alternating : V4Perm ≤ alternatingGroup (Fin 4) := by
  intro σ hσ; change Equiv.Perm.sign σ = 1; revert σ hσ; decide

lemma V4Perm_normal : V4Perm.Normal :=
  ⟨by intro n hn g; revert n g hn; decide⟩

lemma V4Perm_card : Nat.card V4Perm = 4 := by
  let S : Finset (Equiv.Perm (Fin 4)) :=
    {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
      Equiv.swap 0 3 * Equiv.swap 1 2}
  have hScard : S.card = 4 := by decide
  let eqv : V4Perm ≃ { x // x ∈ S } :=
    { toFun := fun x => ⟨x.1, by
        have hx := x.2
        change x.1 = 1 ∨ x.1 = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
          x.1 = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ x.1 = Equiv.swap 0 3 * Equiv.swap 1 2 at hx
        simpa [S] using hx⟩
      invFun := fun x => ⟨x.1, by
        have hx := x.2
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        exact hx⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe, hScard]

lemma V4Perm_sq (σ : Equiv.Perm (Fin 4)) (hσ : σ ∈ V4Perm) : σ ^ 2 = 1 := by
  revert σ hσ; decide

lemma alternatingGroup_le_commutator_S4 :
    alternatingGroup (Fin 4) ≤ commutator (Equiv.Perm (Fin 4)) := by
  have h3 : ∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c →
      Equiv.swap a b * Equiv.swap b c ∈ commutator (Equiv.Perm (Fin 4)) := by
    intro a b c hab hbc hac
    have : Equiv.swap a b * Equiv.swap b c =
        Equiv.swap a b * Equiv.swap a c * (Equiv.swap a b)⁻¹ * (Equiv.swap a c)⁻¹ := by
      revert a b c hab hbc hac; decide
    rw [this]
    exact Subgroup.commutator_mem_commutator (mem_top _) (mem_top _)
  have hc012 := h3 0 1 2 (by decide) (by decide) (by decide)
  have hc021 := h3 0 2 1 (by decide) (by decide) (by decide)
  have hc013 := h3 0 1 3 (by decide) (by decide) (by decide)
  have hc031 := h3 0 3 1 (by decide) (by decide) (by decide)
  have hc023 := h3 0 2 3 (by decide) (by decide) (by decide)
  have hc032 := h3 0 3 2 (by decide) (by decide) (by decide)
  have hc123 := h3 1 2 3 (by decide) (by decide) (by decide)
  have hc132 := h3 1 3 2 (by decide) (by decide) (by decide)
  have hv1 : Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 ∈ commutator (Equiv.Perm (Fin 4)) := by
    have : Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 =
        (Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap 1 2 * Equiv.swap 2 3) := by decide
    rw [this]; exact mul_mem hc012 hc123
  have hv2 : Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 ∈ commutator (Equiv.Perm (Fin 4)) := by
    have : Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 =
        (Equiv.swap 0 2 * Equiv.swap 2 1) * (Equiv.swap 2 1 * Equiv.swap 1 3) := by decide
    have h213 : Equiv.swap (2 : Fin 4) 1 * Equiv.swap 1 3 ∈ commutator (Equiv.Perm (Fin 4)) :=
      h3 2 1 3 (by decide) (by decide) (by decide)
    rw [this]; exact mul_mem hc021 h213
  have hv3 : Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2 ∈ commutator (Equiv.Perm (Fin 4)) := by
    have : Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2 =
        (Equiv.swap 0 3 * Equiv.swap 3 1) * (Equiv.swap 3 1 * Equiv.swap 1 2) := by decide
    have h312 : Equiv.swap (3 : Fin 4) 1 * Equiv.swap 1 2 ∈ commutator (Equiv.Perm (Fin 4)) :=
      h3 3 1 2 (by decide) (by decide) (by decide)
    rw [this]; exact mul_mem hc031 h312
  intro s hs
  have hlist : s = 1 ∨ s = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
      s = Equiv.swap 0 2 * Equiv.swap 2 1 ∨ s = Equiv.swap 0 1 * Equiv.swap 1 3 ∨
      s = Equiv.swap 0 3 * Equiv.swap 3 1 ∨ s = Equiv.swap 0 2 * Equiv.swap 2 3 ∨
      s = Equiv.swap 0 3 * Equiv.swap 3 2 ∨ s = Equiv.swap 1 2 * Equiv.swap 2 3 ∨
      s = Equiv.swap 1 3 * Equiv.swap 3 2 ∨ s = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
      s = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ s = Equiv.swap 0 3 * Equiv.swap 1 2 := by
    have hsign : Equiv.Perm.sign s = 1 := hs
    fin_cases s <;> revert hsign <;> decide
  rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_mem _
  · exact hc012
  · exact hc021
  · exact hc013
  · exact hc031
  · exact hc023
  · exact hc032
  · exact hc123
  · exact hc132
  · exact hv1
  · exact hv2
  · exact hv3

lemma exists_prime_orderOf_dvd_natCard {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (hdvd : p ∣ Nat.card G) : ∃ g : G, orderOf g = p := by
  haveI : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hdvd
  exact exists_prime_orderOf_dvd_card p hdvd

lemma normal_of_le_center {G : Type*} [Group G] {A : Subgroup G} (hA : A ≤ center G) :
    A.Normal :=
  ⟨fun n hn g => by
    have hc : g * n = n * g := Subgroup.mem_center_iff.mp (hA hn) g
    rw [hc, mul_inv_cancel_right]; exact hn⟩

/-- For any homomorphism `f : G →* A` to a commutative group `A`,
`Nat.card f.range` divides `Nat.card (Abelianization G)`. -/
lemma card_range_dvd_card_abelianization {G A : Type*} [Group G] [CommGroup A] [Finite G]
    (f : G →* A) : Nat.card f.range ∣ Nat.card (Abelianization G) := by
  let g : Abelianization G →* A := Abelianization.lift f
  have hran : g.range = f.range := by
    ext y
    simp only [MonoidHom.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨u, rfl⟩ := abelianization_of_surj x
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨Abelianization.of u, rfl⟩
  rw [← hran, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange g).toEquiv]
  have h := Subgroup.card_mul_index g.ker
  rw [card_quotient_eq_index]
  exact ⟨Nat.card g.ker, by linarith⟩

/-- If `G ⧸ Z(G)` is cyclic, then `G` is commutative. -/
lemma mul_comm_of_quotient_center_cyclic {G : Type*} [Group G]
    (hcyc : IsCyclic (G ⧸ center G)) : ∀ x y : G, x * y = y * x := by
  obtain ⟨g₀, hg₀⟩ := hcyc.exists_generator
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g₀
  intro x y
  obtain ⟨m, hm⟩ := hg₀ (QuotientGroup.mk x)
  obtain ⟨n, hn⟩ := hg₀ (QuotientGroup.mk y)
  have hm' : (QuotientGroup.mk (g ^ m) : G ⧸ center G) = QuotientGroup.mk x := by
    simpa [QuotientGroup.mk_zpow] using hm
  have hn' : (QuotientGroup.mk (g ^ n) : G ⧸ center G) = QuotientGroup.mk y := by
    simpa [QuotientGroup.mk_zpow] using hn
  have hzx : (g ^ m)⁻¹ * x ∈ center G := QuotientGroup.eq.mp hm'
  have hzy : (g ^ n)⁻¹ * y ∈ center G := QuotientGroup.eq.mp hn'
  have hx : x = g ^ m * ((g ^ m)⁻¹ * x) := by group
  have hy : y = g ^ n * ((g ^ n)⁻¹ * y) := by group
  rw [Subgroup.mem_center_iff] at hzx hzy
  rw [hx, hy]
  calc g ^ m * ((g ^ m)⁻¹ * x) * (g ^ n * ((g ^ n)⁻¹ * y))
      = g ^ m * (g ^ n * ((g ^ m)⁻¹ * x)) * ((g ^ n)⁻¹ * y) := by
        have hc : g ^ n * ((g ^ m)⁻¹ * x) = ((g ^ m)⁻¹ * x) * g ^ n := hzx (g ^ n)
        rw [hc]; group
    _ = g ^ n * g ^ m * ((g ^ m)⁻¹ * x) * ((g ^ n)⁻¹ * y) := by
        rw [← mul_assoc (g ^ m), ← zpow_add, add_comm m n, zpow_add]
    _ = g ^ n * ((g ^ n)⁻¹ * y) * (g ^ m * ((g ^ m)⁻¹ * x)) := by
        have hc : (g ^ m * ((g ^ m)⁻¹ * x)) * ((g ^ n)⁻¹ * y) =
            ((g ^ n)⁻¹ * y) * (g ^ m * ((g ^ m)⁻¹ * x)) := hzy (g ^ m * ((g ^ m)⁻¹ * x))
        calc g ^ n * g ^ m * ((g ^ m)⁻¹ * x) * ((g ^ n)⁻¹ * y)
            = g ^ n * ((g ^ m * ((g ^ m)⁻¹ * x)) * ((g ^ n)⁻¹ * y)) := by group
          _ = g ^ n * (((g ^ n)⁻¹ * y) * (g ^ m * ((g ^ m)⁻¹ * x))) := by rw [hc]
          _ = g ^ n * ((g ^ n)⁻¹ * y) * (g ^ m * ((g ^ m)⁻¹ * x)) := by group

/-- A finite group of order `p^2` (for prime `p`) is commutative. -/
lemma mul_comm_of_card_eq_prime_sq {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : Nat.Prime p) (hcard : Nat.card G = p ^ 2) : ∀ x y : G, x * y = y * x := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p G := IsPGroup.of_card (n := 2) hcard
  have hnt : Nontrivial (center G) := by
    haveI : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
      have := hp.one_lt; rw [hcard]; nlinarith)
    exact hpg.center_nontrivial
  have hzdvd : Nat.card (center G) ∣ p ^ 2 := by
    rw [← hcard]; exact Subgroup.card_subgroup_dvd_card (center G)
  have hzgt1 : 1 < Nat.card (center G) := Finite.one_lt_card_iff_nontrivial.mpr hnt
  have hcases : Nat.card (center G) = p ∨ Nat.card (center G) = p ^ 2 := by
    rw [Nat.dvd_prime_pow hp] at hzdvd
    rcases hzdvd with ⟨k, hk, hkeq⟩
    have : k = 1 ∨ k = 2 := by
      have : k ≠ 0 := by intro h0; rw [h0, pow_zero] at hkeq; omega
      omega
    rcases this with rfl | rfl
    · left; simpa using hkeq
    · right; exact hkeq
  rcases hcases with hzp | hzp2
  · have hq : Nat.card (G ⧸ center G) = p := by
      have hm := Subgroup.card_mul_index (center G)
      rw [hcard, hzp, ← card_quotient_eq_index] at hm
      have hp0 : 0 < p := hp.pos
      nlinarith
    haveI : IsCyclic (G ⧸ center G) := isCyclic_of_prime_card hq
    exact mul_comm_of_quotient_center_cyclic inferInstance
  · have htop : center G = ⊤ := Subgroup.eq_top_of_card_eq (center G) (by rw [hzp2, hcard])
    intro x y
    have hx : x ∈ center G := by rw [htop]; trivial
    exact (Subgroup.mem_center_iff.mp hx y).symm

/-- Any finite group of order 15 is commutative. -/
lemma mul_comm_of_card_eq_fifteen {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 15) : ∀ x y : G, x * y = y * x := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcard5 : ∀ P : Sylow 5 G, Nat.card P.toSubgroup = 5 := by
    intro P
    have h := P.card_eq_multiplicity
    rw [hcard] at h
    have hf : Nat.factorization 15 5 = 1 := by
      rw [show (15 : ℕ) = 3 * 5 by rfl, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.Prime.factorization_self (by decide),
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 3)]
    simpa [hf] using h
  have hcard3 : ∀ P : Sylow 3 G, Nat.card P.toSubgroup = 3 := by
    intro P
    have h := P.card_eq_multiplicity
    rw [hcard] at h
    have hf : Nat.factorization 15 3 = 1 := by
      rw [show (15 : ℕ) = 3 * 5 by rfl, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.Prime.factorization_self (by decide),
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 5)]
    simpa [hf] using h
  let P5 : Sylow 5 G := default
  let P3 : Sylow 3 G := default
  have hc5 : Nat.card P5.toSubgroup = 5 := hcard5 P5
  have hc3 : Nat.card P3.toSubgroup = 3 := hcard3 P3
  have h5_sub : Nat.card (Sylow 5 G) = 1 := by
    have hdvd : Nat.card (Sylow 5 G) ∣ 3 := by
      have h := Sylow.card_dvd_index P5
      have hm := Subgroup.card_mul_index P5.toSubgroup
      rw [hcard, hc5] at hm
      have hidx : P5.toSubgroup.index = 3 := by omega
      rwa [hidx] at h
    have hmod : Nat.card (Sylow 5 G) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 G
    have hle : Nat.card (Sylow 5 G) ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < Nat.card (Sylow 5 G) := Nat.card_pos
    change Nat.card (Sylow 5 G) % 5 = 1 % 5 at hmod
    omega
  have h3_sub : Nat.card (Sylow 3 G) = 1 := by
    have hdvd : Nat.card (Sylow 3 G) ∣ 5 := by
      have h := Sylow.card_dvd_index P3
      have hm := Subgroup.card_mul_index P3.toSubgroup
      rw [hcard, hc3] at hm
      have hidx : P3.toSubgroup.index = 5 := by omega
      rwa [hidx] at h
    have hmod : Nat.card (Sylow 3 G) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 G
    have hpos : 0 < Nat.card (Sylow 3 G) := Nat.card_pos
    change Nat.card (Sylow 3 G) % 3 = 1 % 3 at hmod
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd with h | h <;> omega
  haveI : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  haveI : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  haveI hN5 : P5.toSubgroup.Normal := Sylow.normal_of_subsingleton P5
  haveI hN3 : P3.toSubgroup.Normal := Sylow.normal_of_subsingleton P3
  -- Disjointness since gcd(5, 3) = 1
  have hdisj : ∀ x : G, x ∈ P5.toSubgroup → x ∈ P3.toSubgroup → x = 1 := by
    intro x hx5 hx3
    have h5 : orderOf x ∣ 5 := by
      have h5' := orderOf_dvd_natCard (⟨x, hx5⟩ : P5.toSubgroup)
      rw [← Subgroup.orderOf_coe, hc5] at h5'; exact h5'
    have h3 : orderOf x ∣ 3 := by
      have h3' := orderOf_dvd_natCard (⟨x, hx3⟩ : P3.toSubgroup)
      rw [← Subgroup.orderOf_coe, hc3] at h3'; exact h3'
    have h1 : orderOf x ∣ 1 := Nat.dvd_gcd h5 h3
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1)
  have hcomm53 : ∀ a ∈ P5.toSubgroup, ∀ b ∈ P3.toSubgroup, a * b = b * a := by
    intro a ha b hb
    have h1 : a * b * a⁻¹ * b⁻¹ ∈ P5.toSubgroup := by
      have : b * a⁻¹ * b⁻¹ ∈ P5.toSubgroup := hN5.conj_mem _ (inv_mem ha) b
      simpa [mul_assoc] using mul_mem ha this
    have h2 : a * b * a⁻¹ * b⁻¹ ∈ P3.toSubgroup := by
      have : a * b * a⁻¹ ∈ P3.toSubgroup := hN3.conj_mem _ hb a
      exact mul_mem this (inv_mem hb)
    have htriv : a * b * a⁻¹ * b⁻¹ = 1 := hdisj _ h1 h2
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
      _ = 1 * (b * a) := by rw [htriv]
      _ = b * a := one_mul _
  -- Product map P5 × P3 → G is injective, hence surjective by cardinality (5 * 3 = 15)
  let prodMap : P5.toSubgroup × P3.toSubgroup → G := fun p => p.1.1 * p.2.1
  have hinj : Function.Injective prodMap := by
    rintro ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩ ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩⟩ h
    change a1 * b1 = a2 * b2 at h
    have heq : a2⁻¹ * a1 = b2 * b1⁻¹ := by
      calc a2⁻¹ * a1 = a2⁻¹ * (a1 * b1) * b1⁻¹ := by group
        _ = a2⁻¹ * (a2 * b2) * b1⁻¹ := by rw [h]
        _ = b2 * b1⁻¹ := by group
    have h1 : a2⁻¹ * a1 = 1 :=
      hdisj _ (mul_mem (inv_mem ha2) ha1) (by rw [heq]; exact mul_mem hb2 (inv_mem hb1))
    have ha : a1 = a2 := by
      calc a1 = a2 * (a2⁻¹ * a1) := by group
        _ = a2 * 1 := by rw [h1]
        _ = a2 := mul_one _
    have hb : b1 = b2 := by
      rw [ha] at h; exact mul_left_cancel h
    ext <;> [exact ha; exact hb]
  have hsurj : Function.Surjective prodMap := by
    apply Finite.injective_iff_surjective_of_equiv
      (Fintype.equivOfCardEq (by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, hc5, hc3, hcard])) |>.mp
    -- Actually simpler: Finite.surjective_of_injective via card
    exact hinj
  haveI : IsCyclic P5.toSubgroup := isCyclic_of_prime_card hc5
  haveI : IsCyclic P3.toSubgroup := isCyclic_of_prime_card hc3
  have hP5c : ∀ a ∈ P5.toSubgroup, ∀ b ∈ P5.toSubgroup, a * b = b * a := by
    intro a ha b hb
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := P5.toSubgroup)
    obtain ⟨m, hm⟩ := hg ⟨a, ha⟩
    obtain ⟨n, hn⟩ := hg ⟨b, hb⟩
    have hc : (⟨a, ha⟩ : P5.toSubgroup) * ⟨b, hb⟩ = ⟨b, hb⟩ * ⟨a, ha⟩ := by
      rw [← hm, ← hn, ← zpow_add, add_comm, zpow_add]
    exact congrArg Subtype.val hc
  have hP3c : ∀ a ∈ P3.toSubgroup, ∀ b ∈ P3.toSubgroup, a * b = b * a := by
    intro a ha b hb
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := P3.toSubgroup)
    obtain ⟨m, hm⟩ := hg ⟨a, ha⟩
    obtain ⟨n, hn⟩ := hg ⟨b, hb⟩
    have hc : (⟨a, ha⟩ : P3.toSubgroup) * ⟨b, hb⟩ = ⟨b, hb⟩ * ⟨a, ha⟩ := by
      rw [← hm, ← hn, ← zpow_add, add_comm, zpow_add]
    exact congrArg Subtype.val hc
  intro x y
  obtain ⟨⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩, rfl⟩ := hsurj x
  obtain ⟨⟨⟨a2, ha2⟩, ⟨b2, hb2⟩⟩, rfl⟩ := hsurj y
  change a1 * b1 * (a2 * b2) = a2 * b2 * (a1 * b1)
  calc a1 * b1 * (a2 * b2)
      = a1 * (b1 * a2) * b2 := by group
    _ = a1 * (a2 * b1) * b2 := by rw [← hcomm53 a2 ha2 b1 hb1]
    _ = (a1 * a2) * (b1 * b2) := by group
    _ = (a2 * a1) * (b2 * b1) := by rw [hP5c a1 ha1 a2 ha2, hP3c b1 hb1 b2 hb2]
    _ = a2 * (a1 * b2) * b1 := by group
    _ = a2 * (b2 * a1) * b1 := by rw [hcomm53 a1 ha1 b2 hb2]
    _ = a2 * b2 * (a1 * b1) := by group

/-- Reusable norm-map obstruction: if `U ◁ J` has index 3 with complement `c` (`c^3 = 1, c ∉ U`),
`M` is a commutative group, `φ : U →* M` is equivariant for an order-3 automorphism `α` of `M`,
then `J` admits a homomorphism `Ψ : J →* M` with `Ψ u = φ u * α (φ u) * α (α (φ u))` on `U`. -/
lemma exists_norm_hom_of_index_three {J M : Type*} [Group J] [CommGroup M]
    (U : Subgroup J) [U.Normal] (hidx : U.index = 3)
    (c : J) (hc3 : c ^ 3 = 1) (hcU : c ∉ U)
    (φ : U →* M) (α : MulAut M) (hα3 : α ^ 3 = 1)
    (heq : ∀ u : U, φ ⟨c * u.1 * c⁻¹, Subgroup.Normal.conj_mem ‹_› u.1 u.2 c⟩ = α (φ u)) :
    ∃ Ψ : J →* M, ∀ u : U, Ψ u.1 = φ u * α (φ u) * α (α (φ u)) := by
  have hcos : ∀ x : J, ∃ k : Fin 3, x * (c ^ k.val)⁻¹ ∈ U := by
    intro x
    have hc_ord : orderOf (QuotientGroup.mk c : J ⧸ U) = 3 := by
      apply orderOf_eq_prime
      · rw [← QuotientGroup.mk_pow, hc3, QuotientGroup.mk_one]
      · intro h
        rw [QuotientGroup.eq_one_iff] at h
        exact hcU h
    have hq3 : Nat.card (J ⧸ U) = 3 := by rw [card_quotient_eq_index, hidx]
    haveI : Finite (J ⧸ U) := Nat.finite_of_card_ne_zero (by omega)
    have htop : Subgroup.zpowers (QuotientGroup.mk c : J ⧸ U) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hc_ord, hq3])
    have hx : (QuotientGroup.mk x : J ⧸ U) ∈ Subgroup.zpowers (QuotientGroup.mk c : J ⧸ U) := by
      rw [htop]; trivial
    rcases hx with ⟨m, hm⟩
    let k : Fin 3 := ⟨(m % 3).toNat, by omega⟩
    refine ⟨k, ?_⟩
    have hm3 : (QuotientGroup.mk c : J ⧸ U) ^ m = (QuotientGroup.mk c : J ⧸ U) ^ (k.val : ℤ) := by
      have hdiv : (3 : ℤ) ∣ m - k.val := by
        have h1 : 0 ≤ m % 3 := Int.emod_nonneg m (by norm_num)
        have hk : (k.val : ℤ) = m % 3 := Int.toNat_of_nonneg h1
        rw [hk]
        exact ⟨m / 3, by linarith [Int.mul_ediv_add_emod m 3]⟩
      rcases hdiv with ⟨q, hq⟩
      have hmq : m = k.val + 3 * q := by linarith
      rw [hmq, zpow_add, zpow_mul, zpow_natCast, show (QuotientGroup.mk c : J ⧸ U) ^ (3 : ℤ) = 1 by
        rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, ← QuotientGroup.mk_pow, hc3,
          QuotientGroup.mk_one], one_zpow, mul_one]
    have hmk : (QuotientGroup.mk (c ^ k.val) : J ⧸ U) = QuotientGroup.mk x := by
      have h1 : (QuotientGroup.mk (c ^ k.val) : J ⧸ U) = (QuotientGroup.mk c : J ⧸ U) ^ (k.val : ℤ) := by
        rw [zpow_natCast, QuotientGroup.mk_pow]
      rw [h1, ← hm3]; exact hm
    have h1 : (QuotientGroup.mk (x * (c ^ k.val)⁻¹) : J ⧸ U) = 1 := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← hmk, mul_inv_cancel]
    exact (mk_eq_one_iff _).mp h1
  let N : U →* M :=
    { toFun := fun u => φ u * α (φ u) * α (α (φ u))
      map_one' := by simp
      map_mul' := fun u v => by simp only [map_mul]; ac_rfl }
  have hα_apply3 : ∀ m : M, α (α (α m)) = m := by
    intro m
    have := congrArg (fun f : MulAut M => f m) hα3
    simpa [pow_succ, MulAut.mul_apply] using this
  have hN_conj : ∀ u : U, N ⟨c * u.1 * c⁻¹, Subgroup.Normal.conj_mem ‹_› u.1 u.2 c⟩ = N u := by
    intro u
    simp only [N, MonoidHom.coe_mk, OneHom.coe_mk, heq, hα_apply3]
    ac_rfl
  have hN_conj_pow : ∀ (k : ℕ) (u : U),
      N ⟨c ^ k * u.1 * (c ^ k)⁻¹, Subgroup.Normal.conj_mem ‹_› u.1 u.2 (c ^ k)⟩ = N u := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      have h1 : c ^ (k + 1) * u.1 * (c ^ (k + 1))⁻¹ =
          c * (c ^ k * u.1 * (c ^ k)⁻¹) * c⁻¹ := by
        rw [pow_succ', mul_inv_rev]; group
      have h2 := hN_conj ⟨c ^ k * u.1 * (c ^ k)⁻¹, Subgroup.Normal.conj_mem ‹_› u.1 u.2 (c ^ k)⟩
      rw [ih] at h2
      convert h2 using 2
      exact Subtype.ext h1
  have huniq : ∀ (u₁ u₂ : U) (k₁ k₂ : Fin 3),
      u₁.1 * c ^ k₁.val = u₂.1 * c ^ k₂.val → u₁ = u₂ ∧ k₁ = k₂ := by
    intro u₁ u₂ k₁ k₂ h
    have hck : c ^ k₁.val * (c ^ k₂.val)⁻¹ ∈ U := by
      have : c ^ k₁.val * (c ^ k₂.val)⁻¹ = u₁.1⁻¹ * u₂.1 := by
        calc c ^ k₁.val * (c ^ k₂.val)⁻¹ = u₁.1⁻¹ * (u₁.1 * c ^ k₁.val) * (c ^ k₂.val)⁻¹ := by group
          _ = u₁.1⁻¹ * (u₂.1 * c ^ k₂.val) * (c ^ k₂.val)⁻¹ := by rw [h]
          _ = u₁.1⁻¹ * u₂.1 := by group
      rw [this]; exact mul_mem (inv_mem u₁.2) u₂.2
    have hk : k₁ = k₂ := by
      have hc2 : c ^ 2 ∉ U := by
        intro h2
        have : c ∈ U := by
          have : c = (c ^ 2)⁻¹ * c ^ 3 := by group
          rw [this, hc3, mul_one]; exact inv_mem h2
        exact hcU this
      have hc_inv : c⁻¹ ∉ U := by intro hi; exact hcU (by simpa using inv_mem hi)
      have hc2_inv : (c ^ 2)⁻¹ ∉ U := by intro hi; exact hc2 (by simpa using inv_mem hi)
      fin_cases k₁ <;> fin_cases k₂ <;> simp at hck ⊢
      · exact (hcU hck).elim
      · exact (hc2 hck).elim
      · exact (hcU hck).elim
      · have h' : c * (c ^ 2)⁻¹ = c⁻¹ := by group
        have hck' : c * (c ^ 2)⁻¹ ∈ U := hck
        rw [h'] at hck'; exact (hc_inv hck').elim
      · exact (hc2 hck).elim
      · have h' : c ^ 2 * c⁻¹ = c := by group
        have hck' : c ^ 2 * c⁻¹ ∈ U := hck
        rw [h'] at hck'; exact (hcU hck').elim
    subst hk
    have hu : u₁ = u₂ := Subtype.ext (mul_right_cancel h)
    exact ⟨hu, rfl⟩
  let Ψfun : J → M := fun x =>
    let k := (hcos x).choose
    N ⟨x * (c ^ k.val)⁻¹, (hcos x).choose_spec⟩
  have hΨ_eq : ∀ (u : U) (k : Fin 3), Ψfun (u.1 * c ^ k.val) = N u := by
    intro u k
    simp only [Ψfun]
    set k' := (hcos (u.1 * c ^ k.val)).choose
    set hu' := (hcos (u.1 * c ^ k.val)).choose_spec
    have heq' : (u.1 * c ^ k.val * (c ^ k'.val)⁻¹) * c ^ k'.val = u.1 * c ^ k.val := by group
    have hpair := huniq ⟨_, hu'⟩ u k' k heq'
    rw [hpair.1]
  refine ⟨{ toFun := Ψfun, map_one' := ?_, map_mul' := ?_ }, ?_⟩
  · have h := hΨ_eq 1 ⟨0, by decide⟩
    simpa using h
  · intro x y
    obtain ⟨kx, hux⟩ := hcos x
    obtain ⟨ky, huy⟩ := hcos y
    set ux : U := ⟨x * (c ^ kx.val)⁻¹, hux⟩
    set uy : U := ⟨y * (c ^ ky.val)⁻¹, huy⟩
    have hx : x = ux.1 * c ^ kx.val := by simp [ux]
    have hy : y = uy.1 * c ^ ky.val := by simp [uy]
    rw [hx, hy, hΨ_eq ux kx, hΨ_eq uy ky]
    set uy' : U := ⟨c ^ kx.val * uy.1 * (c ^ kx.val)⁻¹,
      Subgroup.Normal.conj_mem ‹_› uy.1 uy.2 (c ^ kx.val)⟩
    let kxy : Fin 3 := ⟨(kx.val + ky.val) % 3, Nat.mod_lt _ (by decide)⟩
    have hc_pow_eq : c ^ (kx.val + ky.val) = c ^ kxy.val := by
      have hdiv : kx.val + ky.val = 3 * ((kx.val + ky.val) / 3) + kxy.val :=
        (Nat.div_add_mod (kx.val + ky.val) 3).symm
      rw [hdiv, pow_add, pow_mul, hc3, one_pow, one_mul]
    have hprod : ux.1 * c ^ kx.val * (uy.1 * c ^ ky.val) = (ux * uy').1 * c ^ kxy.val := by
      rw [← hc_pow_eq, pow_add]
      change ux.1 * c ^ kx.val * (uy.1 * c ^ ky.val) =
        ux.1 * (c ^ kx.val * uy.1 * (c ^ kx.val)⁻¹) * (c ^ kx.val * c ^ ky.val)
      group
    rw [hprod, hΨ_eq (ux * uy') kxy, map_mul, hN_conj_pow]
  · intro u
    have h := hΨ_eq u ⟨0, by decide⟩
    simpa [N] using h

/-- If `U` is a finite group with `A ≤ center U`, `Nat.card (U ⧸ A) = 4`, and `∀ x : U, x ^ 2 ∈ A`,
then `commutator U ≤ A` and `Nat.card (commutator U) ≤ 2`. -/
lemma card_commutator_le_two_of_central_v4 {U : Type*} [Group U] [Finite U]
    (A : Subgroup U) (hA : A ≤ center U) (hQ : Nat.card (U ⧸ A) = 4)
    (hsq : ∀ x : U, x ^ 2 ∈ A) :
    commutator U ≤ A ∧ Nat.card (commutator U) ≤ 2 := by
  classical
  haveI : A.Normal := normal_of_le_center hA
  have hQ_comm : ∀ q₁ q₂ : U ⧸ A, q₁ * q₂ = q₂ * q₁ :=
    mul_comm_of_card_eq_prime_sq (p := 2) (by decide) (by simpa using hQ)
  have hcomm_le : commutator U ≤ A := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    show x * y * x⁻¹ * y⁻¹ ∈ A
    rw [← mk_eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [hQ_comm (QuotientGroup.mk x) (QuotientGroup.mk y)]
    group
  refine ⟨hcomm_le, ?_⟩
  have hnt : Nontrivial (U ⧸ A) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨q₁, hq₁⟩ := exists_ne (1 : U ⧸ A)
  have hex2 : ∃ q₂ : U ⧸ A, q₂ ≠ 1 ∧ q₂ ≠ q₁ := by
    by_contra hall
    push Not at hall
    haveI : Fintype (U ⧸ A) := Fintype.ofFinite _
    have hsub : (Finset.univ : Finset (U ⧸ A)) ⊆ {1, q₁} := by
      intro q _
      by_cases h1 : q = 1
      · simp [h1]
      · simp [hall q h1]
    have hle := Finset.card_le_card hsub
    have hc2 : ({1, q₁} : Finset (U ⧸ A)).card ≤ 2 := Finset.card_le_two
    have hc4 : (Finset.univ : Finset (U ⧸ A)).card = 4 := by
      simpa [← Nat.card_eq_fintype_card] using hQ
    omega
  obtain ⟨q₂, hq₂, hq₂₁⟩ := hex2
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective q₂
  have hq₁_sq : q₁ * q₁ = 1 := by
    rw [← hx, ← QuotientGroup.mk_mul, ← sq, QuotientGroup.eq_one_iff]; exact hsq x
  have hq₂_sq : q₂ * q₂ = 1 := by
    rw [← hy, ← QuotientGroup.mk_mul, ← sq, QuotientGroup.eq_one_iff]; exact hsq y
  have hq₁₂_ne1 : q₁ * q₂ ≠ 1 := by
    intro h
    have : q₂ = q₁ := by
      calc q₂ = 1 * q₂ := (one_mul _).symm
        _ = (q₁ * q₁) * q₂ := by rw [hq₁_sq]
        _ = q₁ * (q₁ * q₂) := mul_assoc _ _ _
        _ = q₁ * 1 := by rw [h]
        _ = q₁ := mul_one _
    exact hq₂₁ this
  have hq₁₂_ne_q₁ : q₁ * q₂ ≠ q₁ := by
    intro h; exact hq₂ (mul_left_cancel (a := q₁) (by rw [mul_one]; exact h))
  have hq₁₂_ne_q₂ : q₁ * q₂ ≠ q₂ := by
    intro h; exact hq₁ (mul_right_cancel (b := q₂) (by rw [one_mul]; exact h))
  have hcover : ∀ u : U, ∃ a ∈ A, u = a ∨ u = x * a ∨ u = y * a ∨ u = x * y * a := by
    intro u
    haveI : Fintype (U ⧸ A) := Fintype.ofFinite _
    let S : Finset (U ⧸ A) := {1, q₁, q₂, q₁ * q₂}
    have hScard : S.card = 4 := by
      simp only [S]
      rw [Finset.card_insert_of_notMem (by simp [hq₁.symm, hq₂.symm, hq₁₂_ne1.symm]),
        Finset.card_insert_of_notMem (by simp [hq₂₁.symm, hq₁₂_ne_q₁.symm]),
        Finset.card_insert_of_notMem (by simp [hq₁₂_ne_q₂.symm]),
        Finset.card_singleton]
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by
      rw [hScard, ← Nat.card_eq_fintype_card, hQ])
    have hmem : QuotientGroup.mk u ∈ S := by rw [hSuniv]; exact Finset.mem_univ _
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact ⟨u, (mk_eq_one_iff _).mp h, Or.inl rfl⟩
    · rw [← hx] at h
      have ha : x⁻¹ * u ∈ A := QuotientGroup.eq.mp h.symm
      exact ⟨x⁻¹ * u, ha, Or.inr (Or.inl (by group))⟩
    · rw [← hy] at h
      have ha : y⁻¹ * u ∈ A := QuotientGroup.eq.mp h.symm
      exact ⟨y⁻¹ * u, ha, Or.inr (Or.inr (Or.inl (by group)))⟩
    · rw [← hx, ← hy, ← QuotientGroup.mk_mul] at h
      have ha : (x * y)⁻¹ * u ∈ A := QuotientGroup.eq.mp h.symm
      exact ⟨(x * y)⁻¹ * u, ha, Or.inr (Or.inr (Or.inr (by group)))⟩
  set c : U := x * y * x⁻¹ * y⁻¹
  have hcA : c ∈ A := hcomm_le (Subgroup.commutator_mem_commutator (mem_top x) (mem_top y))
  have hcZ : ∀ g : U, g * c = c * g := fun g => Subgroup.mem_center_iff.mp (hA hcA) g
  have hxy_eq : x * y = c * (y * x) := by simp only [c]; group
  have hc_sq : c * c = 1 := by
    have hx2Z : x ^ 2 * y = y * x ^ 2 := (Subgroup.mem_center_iff.mp (hA (hsq x)) y).symm
    have h1 : x * (x * y) = c * c * (y * x * x) := by
      calc x * (x * y) = x * (c * (y * x)) := by rw [hxy_eq]
        _ = c * (x * y) * x := by
          have : x * c = c * x := hcZ x
          calc x * (c * (y * x)) = (x * c) * (y * x) := by group
            _ = (c * x) * (y * x) := by rw [this]
            _ = c * (x * y) * x := by group
        _ = c * (c * (y * x)) * x := by rw [hxy_eq]
        _ = c * c * (y * x * x) := by group
    have h2 : x * (x * y) = y * x * x := by
      calc x * (x * y) = x ^ 2 * y := by rw [sq, mul_assoc]
        _ = y * x ^ 2 := hx2Z
        _ = y * x * x := by rw [sq, mul_assoc]
    rw [h2] at h1
    exact mul_right_cancel (b := y * x * x) (by rw [one_mul]; exact h1.symm)
  have hle : commutator U ≤ Subgroup.zpowers c := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨u, v, rfl⟩
    change u * v * u⁻¹ * v⁻¹ ∈ Subgroup.zpowers c
    have hcomm_a : ∀ (g h a b : U), a ∈ A → b ∈ A →
        (g * a) * (h * b) * (g * a)⁻¹ * (h * b)⁻¹ = g * h * g⁻¹ * h⁻¹ := by
      intro g h a b ha hb
      have haZ : ∀ z : U, z * a = a * z := fun z => Subgroup.mem_center_iff.mp (hA ha) z
      have hbZ : ∀ z : U, z * b = b * z := fun z => Subgroup.mem_center_iff.mp (hA hb) z
      simp only [mul_inv_rev]
      calc g * a * (h * b) * (a⁻¹ * g⁻¹) * (b⁻¹ * h⁻¹)
          = g * (a * h) * b * a⁻¹ * g⁻¹ * b⁻¹ * h⁻¹ := by group
        _ = g * (h * a) * b * a⁻¹ * g⁻¹ * b⁻¹ * h⁻¹ := by rw [← haZ h]
        _ = g * h * (a * b) * a⁻¹ * g⁻¹ * b⁻¹ * h⁻¹ := by group
        _ = g * h * (b * a) * a⁻¹ * g⁻¹ * b⁻¹ * h⁻¹ := by rw [← haZ b]
        _ = g * h * (b * g⁻¹) * b⁻¹ * h⁻¹ := by group
        _ = g * h * (g⁻¹ * b) * b⁻¹ * h⁻¹ := by rw [← hbZ g⁻¹]
        _ = g * h * g⁻¹ * h⁻¹ := by group
    have hcomm_c : x * y * x⁻¹ * y⁻¹ ∈ Subgroup.zpowers c := Subgroup.mem_zpowers c
    have hcomm_yx : y * x * y⁻¹ * x⁻¹ ∈ Subgroup.zpowers c := by
      have : y * x * y⁻¹ * x⁻¹ = c⁻¹ := by simp [c]; group
      rw [this]; exact inv_mem hcomm_c
    have hcomm_xy_x : (x * y) * x * (x * y)⁻¹ * x⁻¹ ∈ Subgroup.zpowers c := by
      have : (x * y) * x * (x * y)⁻¹ * x⁻¹ = c⁻¹ := by
        calc x * y * x * (x * y)⁻¹ * x⁻¹ = x * (y * x * y⁻¹ * x⁻¹) * x⁻¹ := by group
          _ = x * c⁻¹ * x⁻¹ := by
            have : y * x * y⁻¹ * x⁻¹ = c⁻¹ := by simp [c]; group
            rw [this]
          _ = c⁻¹ := by
            have hc' : x * c⁻¹ = c⁻¹ * x := Subgroup.mem_center_iff.mp (hA (inv_mem hcA)) x
            rw [hc']; group
      rw [this]; exact inv_mem hcomm_c
    have hcomm_xy_y : (x * y) * y * (x * y)⁻¹ * y⁻¹ ∈ Subgroup.zpowers c := by
      have : (x * y) * y * (x * y)⁻¹ * y⁻¹ = c := by
        simp only [mul_inv_rev]
        calc x * y * y * (y⁻¹ * x⁻¹) * y⁻¹ = x * y * x⁻¹ * y⁻¹ := by group
          _ = c := rfl
      rw [this]; exact hcomm_c
    have hcomm_x_xy : x * (x * y) * x⁻¹ * (x * y)⁻¹ ∈ Subgroup.zpowers c := by
      have : x * (x * y) * x⁻¹ * (x * y)⁻¹ = ((x * y) * x * (x * y)⁻¹ * x⁻¹)⁻¹ := by
        simp [mul_inv_rev, mul_assoc]
      rw [this]; exact inv_mem hcomm_xy_x
    have hcomm_y_xy : y * (x * y) * y⁻¹ * (x * y)⁻¹ ∈ Subgroup.zpowers c := by
      have : y * (x * y) * y⁻¹ * (x * y)⁻¹ = ((x * y) * y * (x * y)⁻¹ * y⁻¹)⁻¹ := by
        simp [mul_inv_rev, mul_assoc]
      rw [this]; exact inv_mem hcomm_xy_y
    obtain ⟨a, ha, hu⟩ := hcover u
    obtain ⟨b, hb, hv⟩ := hcover v
    rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv <;> rw [hu, hv]
    · have h0 := hcomm_a 1 1 a b ha hb; simp only [one_mul, inv_one] at h0; rw [h0]; exact one_mem _
    · have h0 := hcomm_a 1 x a b ha hb; simp only [one_mul, inv_one, mul_one, mul_inv_cancel] at h0; rw [h0]; exact one_mem _
    · have h0 := hcomm_a 1 y a b ha hb; simp only [one_mul, inv_one, mul_one, mul_inv_cancel] at h0; rw [h0]; exact one_mem _
    · have h0 := hcomm_a 1 (x * y) a b ha hb; simp only [one_mul, inv_one, mul_one, mul_inv_cancel] at h0; rw [h0]; exact one_mem _
    · have h0 := hcomm_a x 1 a b ha hb; simp only [one_mul, inv_one, mul_one, mul_inv_cancel] at h0; rw [h0]; exact one_mem _
    · rw [hcomm_a x x a b ha hb]; simp [mul_assoc]
    · rw [hcomm_a x y a b ha hb]; exact hcomm_c
    · rw [hcomm_a x (x * y) a b ha hb]; exact hcomm_x_xy
    · have h0 := hcomm_a y 1 a b ha hb; simp only [one_mul, inv_one, mul_one, mul_inv_cancel] at h0; rw [h0]; exact one_mem _
    · rw [hcomm_a y x a b ha hb]; exact hcomm_yx
    · rw [hcomm_a y y a b ha hb]; simp [mul_assoc]
    · rw [hcomm_a y (x * y) a b ha hb]; exact hcomm_y_xy
    · have h0 := hcomm_a (x * y) 1 a b ha hb; simp only [one_mul, inv_one, mul_one, mul_inv_cancel] at h0; rw [h0]; exact one_mem _
    · rw [hcomm_a (x * y) x a b ha hb]; exact hcomm_xy_x
    · rw [hcomm_a (x * y) y a b ha hb]; exact hcomm_xy_y
    · rw [hcomm_a (x * y) (x * y) a b ha hb]; simp [mul_assoc]
  have hord : Nat.card (Subgroup.zpowers c) ≤ 2 := by
    rw [Nat.card_zpowers]
    exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one (by rw [sq]; exact hc_sq))
  exact le_trans (Subgroup.card_le_of_le hle) hord

/-- If `N` is a finite group with `Nat.card N ∣ 8` and `Nat.card (Abelianization N) = 2`,
then `Nat.card N = 2`. -/
lemma card_eq_two_of_card_dvd_eight_and_ab_eq_two {N : Type*} [Group N] [Finite N]
    (hdvd : Nat.card N ∣ 8) (hab : Nat.card (Abelianization N) = 2) :
    Nat.card N = 2 := by
  have hpos : 0 < Nat.card N := Nat.card_pos
  have hcases : Nat.card N = 1 ∨ Nat.card N = 2 ∨ Nat.card N = 4 ∨ Nat.card N = 8 := by
    have hle : Nat.card N ≤ 8 := Nat.le_of_dvd (by decide) hdvd
    rcases hdvd with ⟨k, hk⟩
    have : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 := by
      have hkpos : 0 < k := by nlinarith
      have hkle : k ≤ 8 := by nlinarith
      interval_cases k <;> omega
    rcases this with rfl | rfl | rfl | rfl <;> omega
  rcases hcases with h1 | h2 | h4 | h8
  · have hcomm : ∀ x y : N, x * y = y * x := by
      haveI : Subsingleton N := Finite.card_le_one_iff_subsingleton.mp (by omega)
      intro x y; exact Subsingleton.elim _ _
    have hbi := card_abelianization_of_comm hcomm
    omega
  · exact h2
  · have hcomm := mul_comm_of_card_eq_prime_sq (p := 2) (by decide) h4
    have hbi := card_abelianization_of_comm hcomm
    omega
  · by_cases hcomm : ∀ x y : N, x * y = y * x
    · have hbi := card_abelianization_of_comm hcomm
      omega
    · haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
      have hpg : IsPGroup 2 N := IsPGroup.of_card (n := 3) h8
      haveI : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      have hzgt1 : 1 < Nat.card (center N) :=
        Finite.one_lt_card_iff_nontrivial.mpr hpg.center_nontrivial
      have hzdvd : Nat.card (center N) ∣ 8 := by
        rw [← h8]; exact Subgroup.card_subgroup_dvd_card (center N)
      have hzne8 : Nat.card (center N) ≠ 8 := by
        intro h
        have htop : center N = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [h, h8])
        exact hcomm (fun x y => (Subgroup.mem_center_iff.mp (by rw [htop]; trivial : x ∈ center N) y).symm)
      have hzne4 : Nat.card (center N) ≠ 4 := by
        intro h
        have hq : Nat.card (N ⧸ center N) = 2 := by
          have hm := Subgroup.card_mul_index (center N)
          rw [h, h8, ← card_quotient_eq_index] at hm; omega
        haveI : IsCyclic (N ⧸ center N) := isCyclic_of_prime_card hq
        exact hcomm (mul_comm_of_quotient_center_cyclic inferInstance)
      have hz2 : Nat.card (center N) = 2 := by
        have hle : Nat.card (center N) ≤ 8 := Nat.le_of_dvd (by decide) hzdvd
        rcases hzdvd with ⟨k, hk⟩
        have hkle : k ≤ 8 := by nlinarith
        interval_cases k <;> omega
      have hq4 : Nat.card (N ⧸ center N) = 4 := by
        have hm := Subgroup.card_mul_index (center N)
        rw [hz2, h8, ← card_quotient_eq_index] at hm; omega
      have hqcomm : ∀ x y : N ⧸ center N, x * y = y * x :=
        mul_comm_of_card_eq_prime_sq (p := 2) (by decide) hq4
      letI : CommGroup (N ⧸ center N) := mkCommGroup hqcomm
      have hdvd4 := card_range_dvd_card_abelianization (QuotientGroup.mk' (center N))
      rw [MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective (center N)),
        Nat.card_congr (Subgroup.topEquiv (G := N ⧸ center N)).toEquiv, hq4, hab] at hdvd4
      omega

/-- On a finite commutative group `A` with `Nat.card A ∣ 8` and an order-3 automorphism `σ`:
`A` splits as `Fix × KerN`, `Nat.card KerN % 3 = 1`, and if `Nat.card Fix = 2`, then either
`Nat.card A = 2` or (`Nat.card A = 8` and every `S₄`-action commuting with `σ` is trivial). -/
lemma central_c3_action_on_abelian_2group {A : Type*} [CommGroup A] [Finite A]
    (hA8 : Nat.card A ∣ 8) (σ : MulAut A) (hσ3 : σ ^ 3 = 1)
    (hFix2 : Nat.card { a : A // σ a = a } = 2) :
    Nat.card A = 2 ∨
      (Nat.card A = 8 ∧
        ∀ ρ : Equiv.Perm (Fin 4) →* MulAut A,
          (∀ g, ρ g * σ = σ * ρ g) → ∀ g a, ρ g a = a) := by
  classical
  have hpow8 : ∀ a : A, a ^ 8 = 1 := by
    intro a
    have h1 : a ^ Nat.card A = 1 := pow_natCard_eq_one a
    rcases hA8 with ⟨k, hk⟩
    rw [hk, pow_mul, h1, one_pow]
  have hpow9 : ∀ a : A, (a ^ 3) ^ 3 = a := by
    intro a
    rw [← pow_mul]; change a ^ (8 + 1) = a
    rw [pow_add, hpow8, one_mul, pow_one]
  have hσ_apply3 : ∀ a : A, σ (σ (σ a)) = a := by
    intro a
    have := congrArg (fun f : MulAut A => f a) hσ3
    simpa [pow_succ, MulAut.mul_apply] using this
  let normA : A →* A :=
    { toFun := fun a => a * σ a * σ (σ a)
      map_one' := by simp
      map_mul' := fun a b => by simp only [map_mul]; ac_rfl }
  have hnorm_fix : ∀ a : A, σ (normA a) = normA a := by
    intro a; simp only [normA, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, hσ_apply3]; ac_rfl
  have hnorm_of_fix : ∀ a : A, σ a = a → normA a = a ^ 3 := by
    intro a ha; simp [normA, ha, pow_succ]
  let Fix : Subgroup A :=
    { carrier := { a | σ a = a }
      mul_mem' := fun ha hb => by change σ (_ * _) = _; rw [map_mul, ha, hb]
      one_mem' := by change σ 1 = 1; exact map_one σ
      inv_mem' := fun ha => by change σ _⁻¹ = _⁻¹; rw [map_inv, ha] }
  let KerN : Subgroup A := normA.ker
  let splitEquiv : A ≃ Fix × KerN :=
    { toFun := fun a =>
        (⟨(normA a) ^ 3, by change σ ((normA a) ^ 3) = (normA a) ^ 3; rw [map_pow, hnorm_fix]⟩,
         ⟨a * ((normA a) ^ 3)⁻¹, by
            change normA (a * ((normA a) ^ 3)⁻¹) = 1
            rw [map_mul, map_inv, map_pow, hnorm_of_fix (normA a) (hnorm_fix a), hpow9,
              mul_inv_cancel]⟩)
      invFun := fun p => p.1.1 * p.2.1
      left_inv := fun a => by simp
      right_inv := fun p => by
        rcases p with ⟨⟨f, hf⟩, ⟨k, hk⟩⟩
        have hnf : normA f = f ^ 3 := hnorm_of_fix f hf
        have hnk : normA k = 1 := hk
        have hprod : (normA (f * k)) ^ 3 = f := by
          rw [map_mul, hnf, hnk, mul_one, hpow9]
        apply Prod.ext
        · exact Subtype.ext hprod
        · apply Subtype.ext
          change f * k * ((normA (f * k)) ^ 3)⁻¹ = k
          rw [hprod, mul_comm f k, mul_inv_cancel_right] }
  have hcard_split : Nat.card A = Nat.card Fix * Nat.card KerN := by
    rw [Nat.card_congr splitEquiv, Nat.card_prod]
  have hFix_card : Nat.card Fix = 2 := hFix2
  rw [hFix_card] at hcard_split
  have hker_fix : ∀ k ∈ KerN, σ k = k → k = 1 := by
    intro k hk hsk
    have h1 : k ^ 3 = 1 := by rw [← hnorm_of_fix k hsk]; exact hk
    have h2 := hpow9 k
    rw [h1, one_pow] at h2
    exact h2.symm
  have hker_mod3 : Nat.card KerN % 3 = 1 := by
    haveI : Fintype KerN := Fintype.ofFinite _
    have hσ_ker : ∀ k : KerN, σ k.1 ∈ KerN := by
      intro k
      change normA (σ k.1) = 1
      have : normA (σ k.1) = normA k.1 := by
        simp only [normA, MonoidHom.coe_mk, OneHom.coe_mk, hσ_apply3]; ac_rfl
      rw [this]; exact k.2
    let fσ : KerN → KerN := fun k => ⟨σ k.1, hσ_ker k⟩
    have hfσ3 : ∀ k : KerN, fσ (fσ (fσ k)) = k := fun k => Subtype.ext (hσ_apply3 k.1)
    have hfσ_ne : ∀ k : KerN, k ≠ 1 → fσ k ≠ k := by
      intro k hk h
      exact hk (Subtype.ext (hker_fix k.1 k.2 (congrArg Subtype.val h)))
    let S : Finset KerN := Finset.univ.erase 1
    have hScard : Nat.card KerN = S.card + 1 := by
      have h1 : S.card = Fintype.card KerN - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have h2 : 0 < Fintype.card KerN := Fintype.card_pos
      rw [Nat.card_eq_fintype_card]; omega
    have horb3 : ∀ T : Finset KerN,
        (∀ x ∈ T, x ≠ 1) → (∀ x ∈ T, fσ x ∈ T) → 3 ∣ T.card := by
      intro T
      induction T using Finset.strongInduction with
      | H T ih =>
        intro hne hcl
        by_cases hemp : T = ∅
        · simp [hemp]
        · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          let O : Finset KerN := {x, fσ x, fσ (fσ x)}
          have hx1 : fσ x ≠ x := hfσ_ne x (hne x hx)
          have hx2 : fσ (fσ x) ≠ x := by
            intro h
            have h1 : fσ x = x := by
              have h' := congrArg fσ h
              rw [hfσ3] at h'
              exact h'.symm
            exact hx1 h1
          have hx12 : fσ (fσ x) ≠ fσ x := by
            intro h
            have h1 : fσ x = x := by
              have h' := congrArg (fun z => fσ (fσ z)) h
              simpa [hfσ3] using h'
            exact hx1 h1
          have hOcard : O.card = 3 := by
            simp only [O]
            rw [Finset.card_insert_of_notMem (by simp [hx1.symm, hx2.symm]),
              Finset.card_insert_of_notMem (by simp [hx12.symm]),
              Finset.card_singleton]
          have hOsub : O ⊆ T := by
            intro y hy
            simp only [O, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact hx
            · exact hcl x hx
            · exact hcl (fσ x) (hcl x hx)
          have hss : T \ O ⊂ T := Finset.sdiff_ssubset hOsub ⟨x, by simp [O]⟩
          have hdvd_rem : 3 ∣ (T \ O).card := by
            apply ih (T \ O) hss
            · intro y hy; exact hne y (Finset.mem_sdiff.mp hy).1
            · intro y hy
              rw [Finset.mem_sdiff] at hy ⊢
              refine ⟨hcl y hy.1, ?_⟩
              intro hfy
              apply hy.2
              simp only [O, Finset.mem_insert, Finset.mem_singleton] at hfy ⊢
              rcases hfy with h | h | h
              · right; right; rw [← hfσ3 y, h]
              · left
                have h' := congrArg (fun z => fσ (fσ z)) h
                simpa [hfσ3] using h'
              · right; left
                have h' := congrArg (fun z => fσ (fσ z)) h
                simpa [hfσ3] using h'
          have hsum : T.card = (T \ O).card + O.card :=
            (Finset.card_sdiff_add_card_eq_card hOsub).symm
          rw [hsum, hOcard]
          exact dvd_add hdvd_rem (dvd_refl 3)
    have h3S : 3 ∣ S.card := horb3 S
      (fun x hx => (Finset.mem_erase.mp hx).1)
      (fun x hx => Finset.mem_erase.mpr ⟨by
        intro h1
        have hfx : σ x.1 = 1 := congrArg Subtype.val h1
        have hx1 : x = 1 := Subtype.ext (by
          have : σ (σ (σ x.1)) = 1 := by rw [hfx, map_one, map_one]
          rwa [hσ_apply3] at this)
        exact (Finset.mem_erase.mp hx).1 hx1, Finset.mem_univ _⟩)
    omega
  have hKcases : Nat.card KerN = 1 ∨ Nat.card KerN = 4 := by
    have hle : Nat.card A ≤ 8 := Nat.le_of_dvd (by decide) hA8
    omega
  rcases hKcases with hK1 | hK4
  · left; omega
  · right
    refine ⟨by omega, ?_⟩
    intro ρ hcomm
    have hswap : ∀ s : Equiv.Perm (Fin 4), s.IsSwap → ∀ a : A, ρ s a = a := by
      intro s hs
      have hs2 : s * s = 1 := by
        rcases hs with ⟨i, j, _, rfl⟩
        exact Equiv.swap_mul_self i j
      have hρ2 : ∀ a : A, ρ s (ρ s a) = a := by
        intro a
        have := congrArg (fun f : MulAut A => f a) (show ρ s * ρ s = 1 by rw [← map_mul, hs2, map_one])
        simpa [MulAut.mul_apply] using this
      have hρ_comm : ∀ a : A, ρ s (σ a) = σ (ρ s a) := fun a =>
        congrArg (fun f : MulAut A => f a) (hcomm s)
      have hρ_fix : ∀ f ∈ Fix, ρ s f = f := by
        intro f hf
        have hρf : ρ s f ∈ Fix := by
          change σ (ρ s f) = ρ s f; rw [← hρ_comm, hf]
        by_cases hf1 : f = 1
        · simp [hf1]
        · by_contra hne
          haveI : Fintype Fix := Fintype.ofFinite _
          have h1ne : (⟨f, hf⟩ : Fix) ≠ 1 := fun h => hf1 (congrArg Subtype.val h)
          have h2ne : (⟨ρ s f, hρf⟩ : Fix) ≠ 1 := by
            intro h
            have h0 : ρ s f = 1 := congrArg Subtype.val h
            exact hf1 ((ρ s).injective (by rw [h0, map_one]))
          have h12 : (⟨ρ s f, hρf⟩ : Fix) ≠ ⟨f, hf⟩ := fun h => hne (congrArg Subtype.val h)
          have hsub : ({1, ⟨f, hf⟩, ⟨ρ s f, hρf⟩} : Finset Fix).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [h1ne.symm, h2ne.symm]),
              Finset.card_insert_of_notMem (by simp [h12.symm]),
              Finset.card_singleton]
          have hle : ({1, ⟨f, hf⟩, ⟨ρ s f, hρf⟩} : Finset Fix).card ≤ Fintype.card Fix :=
            Finset.card_le_univ _
          rw [← Nat.card_eq_fintype_card, hFix_card] at hle
          omega
      have hρ_ker : ∀ k ∈ KerN, ρ s k = k := by
        have hntK : Nontrivial KerN := Finite.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨x, hx1⟩ := exists_ne (1 : KerN)
        have hσx_mem : σ x.1 ∈ KerN := by
          change normA (σ x.1) = 1
          have : normA (σ x.1) = normA x.1 := by
            simp only [normA, MonoidHom.coe_mk, OneHom.coe_mk, hσ_apply3]; ac_rfl
          rw [this]; exact x.2
        have hσ2x_mem : σ (σ x.1) ∈ KerN := by
          change normA (σ (σ x.1)) = 1
          have : normA (σ (σ x.1)) = normA x.1 := by
            simp only [normA, MonoidHom.coe_mk, OneHom.coe_mk, hσ_apply3]; ac_rfl
          rw [this]; exact x.2
        have hx1' : x.1 ≠ 1 := fun h => hx1 (Subtype.ext h)
        have hσx_ne : σ x.1 ≠ x.1 := fun h => hx1' (hker_fix x.1 x.2 h)
        have hσ2x_ne : σ (σ x.1) ≠ x.1 := fun h =>
          hσx_ne (by have h' := congrArg σ h; rw [hσ_apply3] at h'; exact h'.symm)
        have hσ2x_ne' : σ (σ x.1) ≠ σ x.1 := fun h =>
          hσx_ne (σ.injective h)
        have hσx_ne1 : σ x.1 ≠ 1 := fun h => hx1' (σ.injective (by rw [h, map_one]))
        have hσ2x_ne1 : σ (σ x.1) ≠ 1 := fun h => hσx_ne1 (σ.injective (by rw [h, map_one]))
        have hKcover : ∀ k ∈ KerN, k = 1 ∨ k = x.1 ∨ k = σ x.1 ∨ k = σ (σ x.1) := by
          intro k hk
          haveI : Fintype KerN := Fintype.ofFinite _
          let O : Finset KerN := {1, x, ⟨σ x.1, hσx_mem⟩, ⟨σ (σ x.1), hσ2x_mem⟩}
          have hOcard : O.card = 4 := by
            simp only [O]
            have h1x : (1 : KerN) ≠ x := hx1.symm
            have h1sx : (1 : KerN) ≠ ⟨σ x.1, hσx_mem⟩ := fun h => hσx_ne1 (congrArg Subtype.val h).symm
            have h1s2x : (1 : KerN) ≠ ⟨σ (σ x.1), hσ2x_mem⟩ := fun h => hσ2x_ne1 (congrArg Subtype.val h).symm
            have hxsx : x ≠ ⟨σ x.1, hσx_mem⟩ := fun h => hσx_ne (congrArg Subtype.val h).symm
            have hxs2x : x ≠ ⟨σ (σ x.1), hσ2x_mem⟩ := fun h => hσ2x_ne (congrArg Subtype.val h).symm
            have hsxs2x : (⟨σ x.1, hσx_mem⟩ : KerN) ≠ ⟨σ (σ x.1), hσ2x_mem⟩ := fun h =>
              hσ2x_ne' (congrArg Subtype.val h).symm
            rw [Finset.card_insert_of_notMem (by simp [h1x, h1sx, h1s2x]),
              Finset.card_insert_of_notMem (by simp [hxsx, hxs2x]),
              Finset.card_insert_of_notMem (by simp [hsxs2x]),
              Finset.card_singleton]
          have hOuniv : O = Finset.univ := Finset.eq_univ_of_card O (by
            rw [hOcard, ← Nat.card_eq_fintype_card, hK4])
          have hmem : (⟨k, hk⟩ : KerN) ∈ O := by rw [hOuniv]; exact Finset.mem_univ _
          simp only [O, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h | h
          · left; exact congrArg Subtype.val h
          · right; left; exact congrArg Subtype.val h
          · right; right; left; exact congrArg Subtype.val h
          · right; right; right; exact congrArg Subtype.val h
        have hρx_mem : ρ s x.1 ∈ KerN := by
          change normA (ρ s x.1) = 1
          have : normA (ρ s x.1) = ρ s (normA x.1) := by
            simp only [normA, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, hρ_comm]
          rw [this, x.2, map_one]
        have hρx_ne1 : ρ s x.1 ≠ 1 := fun h => hx1' ((ρ s).injective (by rw [h, map_one]))
        have hρx_eq : ρ s x.1 = x.1 := by
          rcases hKcover (ρ s x.1) hρx_mem with h | h | h | h
          · exact (hρx_ne1 h).elim
          · exact h
          · exfalso
            have h2 := hρ2 x.1
            rw [h, hρ_comm, h] at h2
            exact hσ2x_ne h2
          · exfalso
            have h2 := hρ2 x.1
            rw [h, hρ_comm, hρ_comm, h, hσ_apply3] at h2
            exact hσx_ne h2
        intro k hk
        rcases hKcover k hk with rfl | rfl | rfl | rfl
        · exact map_one _
        · exact hρx_eq
        · rw [hρ_comm, hρx_eq]
        · rw [hρ_comm, hρ_comm, hρx_eq]
      intro a
      have ha : a = (splitEquiv a).1.1 * (splitEquiv a).2.1 := (splitEquiv.left_inv a).symm
      rw [ha, map_mul, hρ_fix _ (splitEquiv a).1.2, hρ_ker _ (splitEquiv a).2.2]
    intro g
    have hker : ρ.ker = ⊤ := by
      rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
      intro s hs
      change ρ s = 1
      apply MulEquiv.ext
      exact hswap s hs
    have hg : g ∈ ρ.ker := by rw [hker]; trivial
    intro a
    exact congrArg (fun f : MulAut A => f a) hg

/-! ### Main Degree Theorem -/

set_option maxHeartbeats 800000 in
/-- Group-theoretic degree theorem for Yamamura's discriminant `-996` case.
Given `G = Gal(K_ur/K)` with normal subgroup `N = Gal(K_ur/L₀)` and
`G ⧸ N ≃* S₄ × C₂ × C₃`:
- `hGRH`: `|N| ≤ 8` (Dedekind GRH cap from Yamamura II),
- `hClF`: `|Abelianization G_F| = 6` (certified `Cl(F) ≅ C₆`),
- `hClK1`: `|Abelianization G_K1| ∣ 3` (certified `Cl(K₁) ≅ C₃`),
then `|N| = 2` and `|G| = 288` (hence `[K_ur : ℚ] = 576`). -/
theorem yamamura996_degree {G : Type*} [Group G] [Finite G]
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
            (⊥ : Subgroup (Multiplicative (ZMod 3))))))) ∣ 3) :
    Nat.card N = 2 ∧ Nat.card G = 288 := by
  classical
  let q : G →* Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 3) :=
    e.toMonoidHom.comp (QuotientGroup.mk' N)
  have hq_surj : Function.Surjective q := e.surjective.comp (QuotientGroup.mk'_surjective N)
  have hq_ker : q.ker = N := by
    ext x
    change q x = 1 ↔ x ∈ N
    simp [q]
  have hq_mem_N : ∀ x ∈ N, q x = 1 := fun x hx => by rw [← hq_ker] at hx; exact hx
  have hcard_Q : Nat.card (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) = 144 := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
    have h1 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    have h2 : Fintype.card (Multiplicative (ZMod 2)) = 2 :=
      (Fintype.card_congr Multiplicative.toAdd).trans (by decide)
    have h3 : Fintype.card (Multiplicative (ZMod 3)) = 3 :=
      (Fintype.card_congr Multiplicative.toAdd).trans (by decide)
    rw [h1, h2, h3]
  have hcard_G : Nat.card G = Nat.card N * 144 := by
    have hm := Subgroup.card_mul_index N
    rw [← card_quotient_eq_index, Nat.card_congr e.toEquiv, hcard_Q] at hm
    omega
  have hcard_comap : ∀ H : Subgroup (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 3)),
      Nat.card (H.comap q) = Nat.card N * Nat.card H := by
    intro H
    let qH : H.comap q →* H := (q.comp (H.comap q).subtype).codRestrict H (fun x => x.2)
    have hsurj : Function.Surjective qH := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hq_surj y
      exact ⟨⟨x, hy⟩, rfl⟩
    have hker_card : Nat.card qH.ker = Nat.card N := by
      let eqv : qH.ker ≃ N :=
        { toFun := fun x => ⟨x.1.1, by
            rw [← hq_ker]; exact congrArg Subtype.val x.2⟩
          invFun := fun n => ⟨⟨n.1, by
            change q n.1 ∈ H
            rw [hq_mem_N n.1 n.2]; exact one_mem H⟩, Subtype.ext (hq_mem_N n.1 n.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Nat.card_congr eqv
    have hm := Subgroup.card_mul_index qH.ker
    rw [hker_card, ← card_quotient_eq_index,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective qH hsurj).toEquiv] at hm
    exact hm.symm
  let HF : Subgroup (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) :=
    (⊥ : Subgroup (Equiv.Perm (Fin 4))).prod
      ((⊥ : Subgroup (Multiplicative (ZMod 2))).prod
        (⊤ : Subgroup (Multiplicative (ZMod 3))))
  let HK1 : Subgroup (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) :=
    (alternatingGroup (Fin 4)).prod
      ((⊥ : Subgroup (Multiplicative (ZMod 2))).prod
        (⊥ : Subgroup (Multiplicative (ZMod 3))))
  let GF : Subgroup G := HF.comap q
  let GK1 : Subgroup G := HK1.comap q
  have hHF_card : Nat.card HF = 3 := by
    simp only [HF, card_subgroup_prod, Subgroup.card_bot, one_mul]
    rw [Nat.card_congr (Subgroup.topEquiv (G := Multiplicative (ZMod 3))).toEquiv,
      Nat.card_eq_fintype_card]
    exact (Fintype.card_congr Multiplicative.toAdd).trans (by decide)
  have hHK1_card : Nat.card HK1 = 12 := by
    simp only [HK1, card_subgroup_prod, Subgroup.card_bot, mul_one]
    rw [Nat.card_eq_fintype_card]
    have : Fintype.card (alternatingGroup (Fin 4)) = 12 := by decide
    exact this
  have hGF_card : Nat.card GF = Nat.card N * 3 := by rw [hcard_comap HF, hHF_card]
  have hGK1_card : Nat.card GK1 = Nat.card N * 12 := by rw [hcard_comap HK1, hHK1_card]
  suffices hN2 : Nat.card N = 2 by exact ⟨hN2, by rw [hcard_G, hN2]⟩
  have hN_pos : 0 < Nat.card N := Nat.card_pos
  have hN_ne1 : Nat.card N ≠ 1 := by
    intro h1
    have hGF3 : Nat.card GF = 3 := by rw [hGF_card, h1, one_mul]
    haveI : IsCyclic GF := isCyclic_of_prime_card hGF3
    have hcomm : ∀ x y : GF, x * y = y * x := by
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := GF)
      intro x y; obtain ⟨m, rfl⟩ := hg x; obtain ⟨n, rfl⟩ := hg y
      rw [← zpow_add, add_comm, zpow_add]
    have hbi := card_abelianization_of_comm hcomm
    change Nat.card (Abelianization GF) = 6 at hClF
    omega
  have hN_ne3 : Nat.card N ≠ 3 := by
    intro h3
    have hGF9 : Nat.card GF = 9 := by rw [hGF_card, h3]
    have hcomm := mul_comm_of_card_eq_prime_sq (p := 3) (by decide) hGF9
    have hbi := card_abelianization_of_comm hcomm
    change Nat.card (Abelianization GF) = 6 at hClF
    omega
  have hN_ne5 : Nat.card N ≠ 5 := by
    intro h5
    have hGF15 : Nat.card GF = 15 := by rw [hGF_card, h5]
    have hcomm := mul_comm_of_card_eq_fifteen hGF15
    have hbi := card_abelianization_of_comm hcomm
    change Nat.card (Abelianization GF) = 6 at hClF
    omega
  -- Rule out |N| = 6
  have hN_ne6 : Nat.card N ≠ 6 := by
    intro h6
    haveI : Fintype N := Fintype.ofFinite N
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hP3_card : ∀ P : Sylow 3 N, Nat.card P.toSubgroup = 3 := by
      intro P
      have h := P.card_eq_multiplicity
      rw [h6] at h
      have hf : Nat.factorization 6 3 = 1 := by
        rw [show (6 : ℕ) = 2 * 3 by rfl, Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply, Nat.Prime.factorization_self (by decide),
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
      simpa [hf] using h
    let P3s : Sylow 3 N := default
    have hsylow3_uniq : Nat.card (Sylow 3 N) = 1 := by
      have hdvd := Sylow.card_dvd_index P3s
      have hm := Subgroup.card_mul_index P3s.toSubgroup
      rw [h6, hP3_card] at hm
      have hidx : P3s.toSubgroup.index = 2 := by omega
      rw [hidx] at hdvd
      have hmod : Nat.card (Sylow 3 N) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 N
      have hle : Nat.card (Sylow 3 N) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      have hpos : 0 < Nat.card (Sylow 3 N) := Nat.card_pos
      change Nat.card (Sylow 3 N) % 3 = 1 % 3 at hmod
      omega
    let P3 : Subgroup N := P3s.toSubgroup
    have hP3_c : Nat.card P3 = 3 := hP3_card P3s
    haveI : Subsingleton (Sylow 3 N) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    haveI hP3_char : P3.Characteristic := Sylow.characteristic_of_subsingleton P3s
    let P3G : Subgroup G := P3.map N.subtype
    haveI : P3G.Normal := map_subtype_normal_of_char P3
    have hN_le_GK1 : N ≤ GK1 := by
      intro x hx; change q x ∈ HK1; rw [hq_mem_N x hx]; exact one_mem HK1
    have hN_le_GF : N ≤ GF := by
      intro x hx; change q x ∈ HF; rw [hq_mem_N x hx]; exact one_mem HF
    by_cases hNcomm : ∀ x y : N, x * y = y * x
    · haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
      letI : CommGroup N := mkCommGroup hNcomm
      haveI : Subsingleton (Sylow 2 N) := ⟨fun P Q => by
        obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq N P Q
        exact (Sylow.smul_eq_iff_mem_normalizer.mpr (by intro n; simp)).symm⟩
      let Q2s : Sylow 2 N := default
      have hQ2_c : Nat.card Q2s.toSubgroup = 2 := by
        have h := Q2s.card_eq_multiplicity
        rw [h6] at h
        have hf : Nat.factorization 6 2 = 1 := by
          rw [show (6 : ℕ) = 2 * 3 by rfl, Nat.factorization_mul (by decide) (by decide),
            Finsupp.add_apply, Nat.Prime.factorization_self (by decide),
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
        simpa [hf] using h
      let Q2 : Subgroup N := Q2s.toSubgroup
      haveI hQ2_char : Q2.Characteristic := Sylow.characteristic_of_subsingleton Q2s
      let Q2G : Subgroup G := Q2.map N.subtype
      haveI : Q2G.Normal := map_subtype_normal_of_char Q2
      let Q2F : Subgroup GF := Q2G.subgroupOf GF
      haveI : Q2F.Normal := Subgroup.normal_subgroupOf
      have hQ2F_card : Nat.card Q2F = 2 := by
        have hQ2G_le : Q2G ≤ GF := fun x hx => by
          rcases hx with ⟨n, _, rfl⟩; exact hN_le_GF n.2
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ2G_le).toEquiv,
          Nat.card_congr (Q2.equivMapOfInjective N.subtype N.subtype_injective).symm.toEquiv,
          hQ2_c]
      have hquot9 : Nat.card (GF ⧸ Q2F) = 9 := by
        have hm := Subgroup.card_mul_index Q2F
        rw [hQ2F_card, hGF_card, h6, ← card_quotient_eq_index] at hm; omega
      have hqcomm := mul_comm_of_card_eq_prime_sq (p := 3) (by decide) hquot9
      letI : CommGroup (GF ⧸ Q2F) := mkCommGroup hqcomm
      have hdvd9 := card_range_dvd_card_abelianization (QuotientGroup.mk' Q2F)
      rw [MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective Q2F),
        Nat.card_congr (Subgroup.topEquiv (G := GF ⧸ Q2F)).toEquiv, hquot9] at hdvd9
      change Nat.card (Abelianization GF) = 6 at hClF
      rw [hClF] at hdvd9
      omega
    · let conjHom : GK1 →* MulAut P3G :=
        { toFun := fun g =>
            { toFun := fun x => ⟨g.1 * x.1 * g.1⁻¹, ‹P3G.Normal›.conj_mem _ x.2 g.1⟩
              invFun := fun x => ⟨g.1⁻¹ * x.1 * g.1, by
                have := ‹P3G.Normal›.conj_mem _ x.2 g.1⁻¹; simpa using this⟩
              left_inv := fun x => Subtype.ext (by group)
              right_inv := fun x => Subtype.ext (by group)
              map_mul' := fun x y => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
          map_one' := by ext x; simp
          map_mul' := fun g₁ g₂ => by ext x; simp [mul_assoc] }
      have hP3G_card : Nat.card P3G = 3 := by
        rw [Nat.card_congr (P3.equivMapOfInjective N.subtype N.subtype_injective).symm.toEquiv,
          hP3_c]
      have hAut2 : Nat.card (MulAut P3G) = 2 := by
        haveI : IsCyclic P3G := isCyclic_of_prime_card hP3G_card
        obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := P3G)
        have hgen_ord : orderOf gen = 3 := by
          rw [← Nat.card_zpowers, show Subgroup.zpowers gen = ⊤ by
            ext x; simp [hgen],
            Nat.card_congr (Subgroup.topEquiv (G := P3G)).toEquiv, hP3G_card]
        have hgen_ne1 : gen ≠ 1 := by intro h; rw [h, orderOf_one] at hgen_ord; omega
        have hgen2_ne1 : gen ^ 2 ≠ 1 := by
          intro h; have := orderOf_dvd_of_pow_eq_one h; rw [hgen_ord] at this; omega
        have h3 : gen ^ 3 = 1 := by rw [← hgen_ord]; exact pow_orderOf_eq_one gen
        have hcov : ∀ y : P3G, y = 1 ∨ y = gen ∨ y = gen ^ 2 := by
          intro y
          obtain ⟨k, rfl⟩ := hgen y
          have hk : gen ^ k = gen ^ (k % 3).toNat := by
            set r := (k % 3).toNat
            have h0 : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
            have hdiv : (3 : ℤ) ∣ k - r := by
              rw [Int.toNat_of_nonneg h0]; exact ⟨k / 3, by linarith [Int.mul_ediv_add_emod k 3]⟩
            rcases hdiv with ⟨q, hq⟩
            calc gen ^ k = gen ^ ((r : ℤ) + 3 * q) := by
                  rw [show k = (r : ℤ) + 3 * q by linarith]
              _ = gen ^ (r : ℤ) * (gen ^ (3 : ℤ)) ^ q := by
                  rw [zpow_add, zpow_mul]
              _ = gen ^ r := by
                  rw [show gen ^ (3 : ℤ) = 1 by exact_mod_cast h3, one_zpow, mul_one, zpow_natCast]
          dsimp only
          rw [hk]
          have hlt : (k % 3).toNat < 3 := by omega
          interval_cases (k % 3).toNat <;> simp
        let invAut : MulAut P3G :=
          { toFun := fun x => x⁻¹
            invFun := fun x => x⁻¹
            left_inv := inv_inv
            right_inv := inv_inv
            map_mul' := fun x y => by
              have hc : x * y = y * x := by
                rcases hcov x with rfl | rfl | rfl <;> rcases hcov y with rfl | rfl | rfl <;> group
              rw [hc, mul_inv_rev] }
        have hinv_ne1 : invAut ≠ 1 := by
          intro h
          have h1 : gen⁻¹ = gen := congrArg (fun f : MulAut P3G => f gen) h
          have h2 : gen ^ 2 = 1 := by
            calc gen ^ 2 = gen⁻¹ * gen := by rw [sq, h1]
              _ = 1 := inv_mul_cancel gen
          exact hgen2_ne1 h2
        have hall : ∀ f : MulAut P3G, f = 1 ∨ f = invAut := by
          intro f
          have hf_ne1 : f gen ≠ 1 := fun h => hgen_ne1 (f.injective (by rw [h, map_one]))
          rcases hcov (f gen) with h | h | h
          · exact (hf_ne1 h).elim
          · left
            apply MulEquiv.ext; intro y
            rcases hcov y with rfl | rfl | rfl <;> simp [h]
          · right
            apply MulEquiv.ext; intro y
            have hinv_gen : gen⁻¹ = gen ^ 2 := by
              apply inv_eq_of_mul_eq_one_right
              rw [← pow_succ', h3]
            rcases hcov y with rfl | rfl | rfl
            · simp [invAut]
            · simp [invAut, h, hinv_gen]
            · simp only [map_pow, h, invAut, MulEquiv.coe_mk, Equiv.coe_fn_mk]
              have h4 : (gen ^ 2) ^ 2 = gen := by
                rw [← pow_mul]; change gen ^ (3 + 1) = gen; rw [pow_add, h3, one_mul, pow_one]
              rw [h4, hinv_gen, h4]
        haveI : Fintype (MulAut P3G) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        have hS : (Finset.univ : Finset (MulAut P3G)) = {1, invAut} := by
          ext f; simp [hall f]
        rw [← Finset.card_univ, hS, Finset.card_pair hinv_ne1.symm]
      have hAut_comm : ∀ f₁ f₂ : MulAut P3G, f₁ * f₂ = f₂ * f₁ := by
        haveI : IsCyclic (MulAut P3G) := isCyclic_of_prime_card hAut2
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := MulAut P3G)
        intro x y; obtain ⟨m, rfl⟩ := hg x; obtain ⟨n, rfl⟩ := hg y
        rw [← zpow_add, add_comm, zpow_add]
      letI : CommGroup (MulAut P3G) := mkCommGroup hAut_comm
      have hnt : conjHom.range ≠ ⊥ := by
        intro hbot
        apply hNcomm
        have hP3Z : P3 ≤ center N := by
          intro x hx
          rw [Subgroup.mem_center_iff]
          intro y
          have hy : conjHom ⟨y.1, hN_le_GK1 y.2⟩ = 1 := by
            have hmem : conjHom ⟨y.1, hN_le_GK1 y.2⟩ ∈ conjHom.range := ⟨_, rfl⟩
            rw [hbot] at hmem; exact hmem
          have hact := congrArg (fun f : MulAut P3G => (f ⟨x.1, ⟨x, hx, rfl⟩⟩).1) hy
          simp only [conjHom, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk,
            MulAut.one_apply] at hact
          apply Subtype.ext
          calc y.1 * x.1 = (y.1 * x.1 * y.1⁻¹) * y.1 := by group
            _ = x.1 * y.1 := by rw [hact]
        have hidx2 : Nat.card (N ⧸ P3) = 2 := by
          have hm := Subgroup.card_mul_index P3
          rw [hP3_c, h6, ← card_quotient_eq_index] at hm; omega
        haveI : IsCyclic (N ⧸ P3) := isCyclic_of_prime_card hidx2
        obtain ⟨q0, hq0⟩ := IsCyclic.exists_generator (α := N ⧸ P3)
        obtain ⟨g0, rfl⟩ := QuotientGroup.mk_surjective q0
        intro a b
        obtain ⟨ma, hma⟩ := hq0 (QuotientGroup.mk a)
        obtain ⟨mb, hmb⟩ := hq0 (QuotientGroup.mk b)
        have hma' : (QuotientGroup.mk (g0 ^ ma) : N ⧸ P3) = QuotientGroup.mk a := by
          simpa [QuotientGroup.mk_zpow] using hma
        have hmb' : (QuotientGroup.mk (g0 ^ mb) : N ⧸ P3) = QuotientGroup.mk b := by
          simpa [QuotientGroup.mk_zpow] using hmb
        have hza : (g0 ^ ma)⁻¹ * a ∈ center N := hP3Z (QuotientGroup.eq.mp hma')
        have hzb : (g0 ^ mb)⁻¹ * b ∈ center N := hP3Z (QuotientGroup.eq.mp hmb')
        have ha : a = g0 ^ ma * ((g0 ^ ma)⁻¹ * a) := by group
        have hb : b = g0 ^ mb * ((g0 ^ mb)⁻¹ * b) := by group
        rw [Subgroup.mem_center_iff] at hza hzb
        rw [ha, hb]
        calc g0 ^ ma * ((g0 ^ ma)⁻¹ * a) * (g0 ^ mb * ((g0 ^ mb)⁻¹ * b))
            = g0 ^ ma * (g0 ^ mb * ((g0 ^ ma)⁻¹ * a)) * ((g0 ^ mb)⁻¹ * b) := by
              have hc : g0 ^ mb * ((g0 ^ ma)⁻¹ * a) = ((g0 ^ ma)⁻¹ * a) * g0 ^ mb := hza (g0 ^ mb)
              rw [hc]; group
          _ = g0 ^ mb * g0 ^ ma * ((g0 ^ ma)⁻¹ * a) * ((g0 ^ mb)⁻¹ * b) := by
              rw [← mul_assoc (g0 ^ ma), ← zpow_add, add_comm ma mb, zpow_add]
          _ = g0 ^ mb * ((g0 ^ mb)⁻¹ * b) * (g0 ^ ma * ((g0 ^ ma)⁻¹ * a)) := by
              have hc : (g0 ^ ma * ((g0 ^ ma)⁻¹ * a)) * ((g0 ^ mb)⁻¹ * b) =
                  ((g0 ^ mb)⁻¹ * b) * (g0 ^ ma * ((g0 ^ ma)⁻¹ * a)) := hzb _
              calc g0 ^ mb * g0 ^ ma * ((g0 ^ ma)⁻¹ * a) * ((g0 ^ mb)⁻¹ * b)
                  = g0 ^ mb * ((g0 ^ ma * ((g0 ^ ma)⁻¹ * a)) * ((g0 ^ mb)⁻¹ * b)) := by group
                _ = g0 ^ mb * (((g0 ^ mb)⁻¹ * b) * (g0 ^ ma * ((g0 ^ ma)⁻¹ * a))) := by rw [hc]
                _ = g0 ^ mb * ((g0 ^ mb)⁻¹ * b) * (g0 ^ ma * ((g0 ^ ma)⁻¹ * a)) := by group
      have hran2 : Nat.card conjHom.range = 2 := by
        have hdvd := Subgroup.card_subgroup_dvd_card conjHom.range
        rw [hAut2] at hdvd
        have hgt1 : 1 < Nat.card conjHom.range := by
          have hex : ∃ y ∈ conjHom.range, y ≠ 1 := by
            by_contra hall
            push Not at hall
            exact hnt (eq_bot_iff.mpr hall)
          obtain ⟨y, hy, hy1⟩ := hex
          haveI : Nontrivial conjHom.range := ⟨⟨⟨y, hy⟩, 1, fun h => hy1 (congrArg Subtype.val h)⟩⟩
          exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
        have hle : Nat.card conjHom.range ≤ 2 := Nat.le_of_dvd (by decide) hdvd
        omega
      have hdvd2 := card_range_dvd_card_abelianization conjHom
      rw [hran2] at hdvd2
      change Nat.card (Abelianization GK1) ∣ 3 at hClK1
      have h23 : 2 ∣ 3 := dvd_trans hdvd2 hClK1
      omega
  -- Rule out |N| = 7
  have hN_ne7 : Nat.card N ≠ 7 := by
    intro h7
    haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
    haveI : IsCyclic N := isCyclic_of_prime_card h7
    let conjG : G →* MulAut N :=
      { toFun := fun g =>
          { toFun := fun x => ⟨g * x.1 * g⁻¹, ‹N.Normal›.conj_mem _ x.2 g⟩
            invFun := fun x => ⟨g⁻¹ * x.1 * g, by have := ‹N.Normal›.conj_mem _ x.2 g⁻¹; simpa using this⟩
            left_inv := fun x => Subtype.ext (by group)
            right_inv := fun x => Subtype.ext (by group)
            map_mul' := fun x y => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
        map_one' := by ext x; simp
        map_mul' := fun g₁ g₂ => by ext x; simp [mul_assoc] }
    have hAut_comm : ∀ f₁ f₂ : MulAut N, f₁ * f₂ = f₂ * f₁ := by
      obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := N)
      intro f₁ f₂
      obtain ⟨k₁, hk₁⟩ := hgen (f₁ gen)
      obtain ⟨k₂, hk₂⟩ := hgen (f₂ gen)
      apply MulEquiv.ext; intro x
      obtain ⟨m, rfl⟩ := hgen x
      simp only [MulAut.mul_apply, map_zpow, ← hk₁, ← hk₂]
      rw [← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
      congr 1; ring
    have hGK1_cent : ∀ g ∈ GK1, ∀ n ∈ N, g * n = n * g := by
      letI : CommGroup (MulAut N) := mkCommGroup hAut_comm
      have hN_ker : N ≤ conjG.ker := by
        intro n hn
        apply MulEquiv.ext; intro x
        apply Subtype.ext
        obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := N)
        obtain ⟨m, hm⟩ := hgen ⟨n, hn⟩
        obtain ⟨k, hk⟩ := hgen x
        have hc : (⟨n, hn⟩ : N) * x = x * ⟨n, hn⟩ := by
          rw [← hm, ← hk, ← zpow_add, add_comm, zpow_add]
        have hc' : n * x.1 = x.1 * n := congrArg Subtype.val hc
        simp [conjG, hc']
      have hA4_comm : alternatingGroup (Fin 4) ≤ commutator (Equiv.Perm (Fin 4)) :=
        alternatingGroup_le_commutator_S4
      have hGK1_le : GK1 ≤ N ⊔ commutator G := by
        intro g hg
        have hqg : q g ∈ commutator (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) := by
          have h1 : (q g).1 ∈ commutator (Equiv.Perm (Fin 4)) := hA4_comm hg.1
          have h2 : (q g).2.1 = 1 := hg.2.1
          have h3 : (q g).2.2 = 1 := hg.2.2
          have hmap : MonoidHom.inl (Equiv.Perm (Fin 4))
              (Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) (q g).1 = q g := by
            ext <;> simp [h2, h3]
          rw [← hmap]
          have hle_c : (commutator (Equiv.Perm (Fin 4))).map
              (MonoidHom.inl (Equiv.Perm (Fin 4)) (Multiplicative (ZMod 2) × Multiplicative (ZMod 3))) ≤
              commutator (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) := by
            rw [Subgroup.map_le_iff_le_comap, commutator_eq_closure, Subgroup.closure_le]
            rintro _ ⟨x, y, rfl⟩
            change MonoidHom.inl (Equiv.Perm (Fin 4))
              (Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) (x * y * x⁻¹ * y⁻¹) ∈
              commutator (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 3))
            rw [map_mul, map_mul, map_mul, map_inv, map_inv]
            exact Subgroup.commutator_mem_commutator (mem_top _) (mem_top _)
          exact hle_c (Subgroup.mem_map_of_mem _ h1)
        have hsurj_comm : commutator (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) ≤
            (commutator G).map q := by
          rw [commutator_eq_closure, Subgroup.closure_le]
          rintro _ ⟨x, y, rfl⟩
          obtain ⟨gx, rfl⟩ := hq_surj x
          obtain ⟨gy, rfl⟩ := hq_surj y
          exact ⟨gx * gy * gx⁻¹ * gy⁻¹, Subgroup.commutator_mem_commutator (mem_top _) (mem_top _),
            by simp [commutatorElement_def]⟩
        rcases hsurj_comm hqg with ⟨c, hc, hqc⟩
        have hgc : g * c⁻¹ ∈ N := by
          rw [← hq_ker]; change q (g * c⁻¹) = 1; rw [map_mul, map_inv, hqc, mul_inv_cancel]
        have : g = (g * c⁻¹) * c := by group
        rw [this]
        exact mul_mem (Subgroup.mem_sup_left hgc) (Subgroup.mem_sup_right hc)
      intro g hg n hn
      have hcomm_ker : commutator G ≤ conjG.ker := by
        rw [commutator_eq_closure, Subgroup.closure_le]
        rintro _ ⟨x, y, rfl⟩
        change conjG (x * y * x⁻¹ * y⁻¹) = 1
        simp only [map_mul, map_inv]
        rw [hAut_comm (conjG x) (conjG y)]; group
      have hg_ker : g ∈ conjG.ker := (sup_le hN_ker hcomm_ker) (hGK1_le hg)
      have hact := congrArg (fun f : MulAut N => (f ⟨n, hn⟩).1) hg_ker
      simp only [conjG, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk,
        MulAut.one_apply] at hact
      calc g * n = (g * n * g⁻¹) * g := by group
        _ = n * g := by rw [hact]
    let HV4 : Subgroup (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) :=
      V4Perm.prod ((⊥ : Subgroup (Multiplicative (ZMod 2))).prod (⊥ : Subgroup (Multiplicative (ZMod 3))))
    let UG : Subgroup G := HV4.comap q
    have hUG_le_GK1 : UG ≤ GK1 := by
      intro g hg
      exact ⟨V4Perm_le_alternating hg.1, hg.2.1, hg.2.2⟩
    let U : Subgroup GK1 := UG.subgroupOf GK1
    have hHV4_card : Nat.card HV4 = 4 := by
      rw [card_subgroup_prod, card_subgroup_prod, V4Perm_card, Subgroup.card_bot, Subgroup.card_bot]
    have hU_card : Nat.card U = 28 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hUG_le_GK1).toEquiv,
        hcard_comap HV4, h7, hHV4_card]
    have hU_idx : U.index = 3 := by
      have hm := Subgroup.card_mul_index U
      rw [hU_card, hGK1_card, h7] at hm; omega
    haveI hU_norm : U.Normal := by
      haveI : V4Perm.Normal := V4Perm_normal
      haveI : HV4.Normal := inferInstance
      haveI : UG.Normal := comap_normal' q HV4
      exact Subgroup.normal_subgroupOf
    have hN_le_UG : N ≤ UG := by
      intro x hx; change q x ∈ HV4; rw [hq_mem_N x hx]; exact one_mem HV4
    let NU : Subgroup U := (N.subgroupOf GK1).subgroupOf U
    have hNU_card : Nat.card NU = 7 := by
      let eqv : NU ≃ N :=
        { toFun := fun x => ⟨x.1.1.1, x.2⟩
          invFun := fun n => ⟨⟨⟨n.1, hUG_le_GK1 (hN_le_UG n.2)⟩, hN_le_UG n.2⟩, n.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr eqv, h7]
    have hNU_cent : NU ≤ center U := by
      intro x hx; rw [Subgroup.mem_center_iff]; intro y
      apply Subtype.ext; apply Subtype.ext
      change y.1.1 * x.1.1 = x.1.1 * y.1.1
      exact hGK1_cent y.1.1 y.1.2 x.1.1 hx
    have hUN_card : Nat.card (U ⧸ NU) = 4 := by
      haveI : NU.Normal := normal_of_le_center hNU_cent
      have hm := Subgroup.card_mul_index NU
      rw [hNU_card, hU_card, ← card_quotient_eq_index] at hm; omega
    have hU_sq : ∀ x : U, x ^ 2 ∈ NU := by
      intro x
      change x.1.1 ^ 2 ∈ N
      rw [← hq_ker]; change q (x.1.1 ^ 2) = 1; rw [map_pow]
      have h1 : (q x.1.1).1 ^ 2 = 1 := V4Perm_sq _ x.2.1
      have h2 : (q x.1.1).2.1 = 1 := x.2.2.1
      have h3 : (q x.1.1).2.2 = 1 := x.2.2.2
      ext <;> simp [h1, h2, h3]
    have ⟨hcomm_le_NU, hcomm_le2⟩ := card_commutator_le_two_of_central_v4 NU hNU_cent hUN_card hU_sq
    have hcomm_dvd7 : Nat.card (commutator U) ∣ 7 := by
      have h1 := Subgroup.card_subgroup_dvd_card ((commutator U).subgroupOf NU)
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hcomm_le_NU).toEquiv, hNU_card] at h1
      exact h1
    have hcomm_eq1 : Nat.card (commutator U) = 1 := by
      have hpos := Nat.card_pos (α := commutator U)
      rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hcomm_dvd7 with h | h <;> omega
    have hU_comm : ∀ x y : U, x * y = y * x := by
      intro x y
      have hmem : x * y * x⁻¹ * y⁻¹ ∈ commutator U :=
        Subgroup.commutator_mem_commutator (mem_top x) (mem_top y)
      haveI : Subsingleton (commutator U) := Finite.card_le_one_iff_subsingleton.mp (by omega)
      have h1 : (⟨x * y * x⁻¹ * y⁻¹, hmem⟩ : commutator U) = 1 := Subsingleton.elim _ _
      have h1' : x * y * x⁻¹ * y⁻¹ = 1 := congrArg Subtype.val h1
      calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
        _ = 1 * (y * x) := by rw [h1']
        _ = y * x := one_mul _
    letI : CommGroup U := mkCommGroup hU_comm
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨c, hc_ord⟩ := exists_prime_orderOf_dvd_natCard 3
      (by rw [hGK1_card, h7]; decide : 3 ∣ Nat.card GK1)
    have hc3 : c ^ 3 = 1 := by rw [← hc_ord]; exact pow_orderOf_eq_one c
    have hcU : c ∉ U := by
      intro hmem
      have hdvd : orderOf (⟨c, hmem⟩ : U) ∣ 28 := by rw [← hU_card]; exact orderOf_dvd_natCard _
      have hord : orderOf (⟨c, hmem⟩ : U) = 3 := by
        rw [← Subgroup.orderOf_coe (H := U) ⟨c, hmem⟩]; exact hc_ord
      rw [hord] at hdvd; omega
    let α : MulAut U :=
      { toFun := fun u => ⟨c * u.1 * c⁻¹, hU_norm.conj_mem _ u.2 c⟩
        invFun := fun u => ⟨c⁻¹ * u.1 * c, by have := hU_norm.conj_mem _ u.2 c⁻¹; simpa using this⟩
        left_inv := fun u => Subtype.ext (by group)
        right_inv := fun u => Subtype.ext (by group)
        map_mul' := fun u v => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
    have hα3 : α ^ 3 = 1 := by
      apply MulEquiv.ext; intro u; apply Subtype.ext
      simp only [pow_succ, pow_zero, one_mul, MulAut.mul_apply, MulAut.one_apply, α,
        MulEquiv.coe_mk, Equiv.coe_fn_mk]
      calc c * (c * (c * u.1 * c⁻¹) * c⁻¹) * c⁻¹ = (c * c * c) * u.1 * (c * c * c)⁻¹ := by group
        _ = c ^ 3 * u.1 * (c ^ 3)⁻¹ := by rw [pow_succ, pow_succ, pow_one]
        _ = u.1 := by rw [hc3]; group
    obtain ⟨Ψ, hΨ⟩ := exists_norm_hom_of_index_three U hU_idx c hc3 hcU (MonoidHom.id U) α hα3
      (fun _ => rfl)
    have hntNU : Nontrivial NU := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, ha1⟩ := exists_ne (1 : NU)
    have hαa : α a.1 = a.1 := by
      apply Subtype.ext; apply Subtype.ext
      have hc := hGK1_cent c.1 c.2 a.1.1.1 a.2
      change c.1 * a.1.1.1 * c.1⁻¹ = a.1.1.1
      rw [hc]; group
    have hΨa : Ψ a.1.1 = a.1 ^ 3 := by
      rw [hΨ a.1, MonoidHom.id_apply, hαa, hαa, pow_succ, pow_succ, pow_one]
    have ha_ord : orderOf a = 7 := by
      have hdvd : orderOf a ∣ 7 := by rw [← hNU_card]; exact orderOf_dvd_natCard a
      rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hdvd with h1 | h7'
      · exact (ha1 (orderOf_eq_one_iff.mp h1)).elim
      · exact h7'
    have hΨa_ord : orderOf (Ψ a.1.1) = 7 := by
      have hcoe : orderOf (a.1 ^ 3) = orderOf (a ^ 3) := by
        have h1 : (a ^ 3).1 = a.1 ^ 3 := rfl
        rw [← h1, Subgroup.orderOf_coe]
      rw [hΨa, hcoe, orderOf_pow, ha_ord]
      decide
    have h7_dvd_ran : 7 ∣ Nat.card Ψ.range := by
      have hcoe : orderOf (⟨Ψ a.1.1, ⟨a.1.1, rfl⟩⟩ : Ψ.range) = orderOf (Ψ a.1.1) :=
        (Subgroup.orderOf_coe _).symm
      rw [← hΨa_ord, ← hcoe]
      exact orderOf_dvd_natCard _
    have h7_dvd_3 : 7 ∣ 3 := dvd_trans h7_dvd_ran (dvd_trans (card_range_dvd_card_abelianization Ψ) hClK1)
    omega
  -- Now |N| ∈ {2, 4, 8}, so |N| ∣ 8!
  have hN_dvd8 : Nat.card N ∣ 8 := by
    have : Nat.card N = 2 ∨ Nat.card N = 4 ∨ Nat.card N = 8 := by omega
    rcases this with h | h | h <;> rw [h] <;> decide
  suffices hA2 : Nat.card (Abelianization N) = 2 from
    card_eq_two_of_card_dvd_eight_and_ab_eq_two hN_dvd8 hA2
  have hA_dvd8 : Nat.card (Abelianization N) ∣ 8 :=
    dvd_trans (by
      have hm := Subgroup.card_mul_index (commutator N)
      rw [← card_quotient_eq_index] at hm
      have : Nat.card (Abelianization N) = Nat.card (N ⧸ commutator N) := rfl
      rw [this]; exact ⟨Nat.card (commutator N), by linarith⟩) hN_dvd8
  let conjN : G → (N →* N) := fun g =>
    { toFun := fun n => ⟨g * n.1 * g⁻¹, ‹N.Normal›.conj_mem _ n.2 g⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by
        change g * (x.1 * y.1) * g⁻¹ = (g * x.1 * g⁻¹) * (g * y.1 * g⁻¹); group) }
  let conjA : G →* MulAut (Abelianization N) :=
    { toFun := fun g =>
        { toFun := Abelianization.map (conjN g)
          invFun := Abelianization.map (conjN g⁻¹)
          left_inv := fun x => by
            obtain ⟨n, rfl⟩ := abelianization_of_surj x
            simp only [Abelianization.map_of, conjN, MonoidHom.coe_mk, OneHom.coe_mk]
            congr 1; exact Subtype.ext (by group)
          right_inv := fun x => by
            obtain ⟨n, rfl⟩ := abelianization_of_surj x
            simp only [Abelianization.map_of, conjN, MonoidHom.coe_mk, OneHom.coe_mk]
            congr 1; exact Subtype.ext (by group)
          map_mul' := map_mul _ }
      map_one' := by
        apply MulEquiv.ext; intro x
        obtain ⟨n, rfl⟩ := abelianization_of_surj x
        simp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, Abelianization.map_of, conjN, MonoidHom.coe_mk,
          OneHom.coe_mk, MulAut.one_apply]
        congr 1; exact Subtype.ext (by group)
      map_mul' := fun g₁ g₂ => by
        apply MulEquiv.ext; intro x
        obtain ⟨n, rfl⟩ := abelianization_of_surj x
        simp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, MulAut.mul_apply, Abelianization.map_of, conjN,
          MonoidHom.coe_mk, OneHom.coe_mk]
        congr 1; exact Subtype.ext (by group) }
  have hconjA_N : N ≤ conjA.ker := by
    intro n hn
    apply MulEquiv.ext; intro x
    obtain ⟨m, rfl⟩ := abelianization_of_surj x
    change Abelianization.of (conjN n m) = Abelianization.of m
    have : conjN n m = ⟨n, hn⟩ * m * (⟨n, hn⟩ : N)⁻¹ := Subtype.ext rfl
    rw [this, map_mul, map_mul, map_inv, mul_comm (Abelianization.of (⟨n, hn⟩ : N)),
      mul_assoc, mul_inv_cancel, mul_one]
  have hN_le_GF : N ≤ GF := by
    intro x hx; change q x ∈ HF; rw [hq_mem_N x hx]; exact one_mem HF
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨σF, hσF_ord⟩ := exists_prime_orderOf_dvd_natCard 3
    (by rw [hGF_card]; exact dvd_mul_left 3 _ : 3 ∣ Nat.card GF)
  have hσF3 : σF ^ 3 = 1 := by rw [← hσF_ord]; exact pow_orderOf_eq_one σF
  have hσF_notN : σF.1 ∉ N := by
    intro hn
    have h1 : orderOf (⟨σF.1, hn⟩ : N) ∣ 8 := dvd_trans (orderOf_dvd_natCard _) hN_dvd8
    have h2 : orderOf (⟨σF.1, hn⟩ : N) = 3 := by
      have hcoe1 : orderOf σF.1 = orderOf (⟨σF.1, hn⟩ : N) := Subgroup.orderOf_coe ⟨σF.1, hn⟩
      have hcoe2 : orderOf σF.1 = orderOf σF := Subgroup.orderOf_coe σF
      rw [← hcoe1, hcoe2, hσF_ord]
    rw [h2] at h1; omega
  let σA : MulAut (Abelianization N) := conjA σF.1
  have hσA3 : σA ^ 3 = 1 := by
    rw [← map_pow, show σF.1 ^ 3 = 1 from congrArg Subtype.val hσF3, map_one]
  let FixA := { a : Abelianization N // σA a = a }
  have hFix2 : Nat.card FixA = 2 := by
    let NF : Subgroup GF := N.subgroupOf GF
    haveI : NF.Normal := Subgroup.normal_subgroupOf
    have hNF_card : Nat.card NF = Nat.card N :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hN_le_GF).toEquiv
    have hNF_idx : NF.index = 3 := by
      have hm := Subgroup.card_mul_index NF
      rw [hNF_card, hGF_card] at hm
      have hpos : 0 < Nat.card N := Nat.card_pos
      nlinarith
    let φNF : NF →* Abelianization N :=
      Abelianization.of.comp (Subgroup.subgroupOfEquivOfLe hN_le_GF).toMonoidHom
    obtain ⟨ΨF, hΨF⟩ := exists_norm_hom_of_index_three NF hNF_idx σF hσF3 hσF_notN φNF σA hσA3
      (fun u => rfl)
    have hFix_le_ran : Nat.card FixA ≤ Nat.card ΨF.range := by
      have hpow8 : ∀ a : Abelianization N, a ^ 8 = 1 := by
        intro a; rcases hA_dvd8 with ⟨k, hk⟩
        rw [hk, pow_mul, pow_natCard_eq_one, one_pow]
      have hpow9 : ∀ a : Abelianization N, (a ^ 3) ^ 3 = a := by
        intro a; rw [← pow_mul]; change a ^ (8 + 1) = a; rw [pow_add, hpow8, one_mul, pow_one]
      let inj : FixA → ΨF.range := fun a =>
        ⟨a.1, by
          obtain ⟨n, hn⟩ := abelianization_of_surj (a.1 ^ 3)
          refine ⟨⟨n.1, hN_le_GF n.2⟩, ?_⟩
          have h1 := hΨF ⟨⟨n.1, hN_le_GF n.2⟩, n.2⟩
          have hφn : φNF ⟨⟨n.1, hN_le_GF n.2⟩, n.2⟩ = a.1 ^ 3 := hn
          rw [hφn, map_pow, map_pow, a.2, a.2] at h1
          rw [h1, ← pow_add, ← pow_add, show 3 + 3 + 3 = 3 * 3 by decide, pow_mul, hpow9]⟩
      have hinj : Function.Injective inj := fun x y h =>
        Subtype.ext (congrArg (fun p : ΨF.range => p.1) h)
      exact Nat.card_le_card_of_injective inj hinj
    have hran_dvd8 : Nat.card ΨF.range ∣ 8 :=
      dvd_trans (Subgroup.card_subgroup_dvd_card ΨF.range) hA_dvd8
    have hran_dvd6 : Nat.card ΨF.range ∣ 6 := by
      have := card_range_dvd_card_abelianization ΨF
      change Nat.card (Abelianization GF) = 6 at hClF
      rwa [hClF] at this
    have hran_le2 : Nat.card ΨF.range ≤ 2 := by
      have hgcd : Nat.card ΨF.range ∣ 2 := Nat.dvd_gcd hran_dvd8 hran_dvd6
      exact Nat.le_of_dvd (by decide) hgcd
    have hFix_ge2 : 2 ≤ Nat.card FixA := by
      change Nat.card (Abelianization GF) = 6 at hClF
      haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
      haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
      let P3 : Sylow 3 (Abelianization GF) := default
      have hP3_c : Nat.card P3.toSubgroup = 3 := by
        have h := P3.card_eq_multiplicity
        rw [hClF] at h
        have hf : Nat.factorization 6 3 = 1 := by
          rw [show (6 : ℕ) = 2 * 3 by rfl, Nat.factorization_mul (by decide) (by decide),
            Finsupp.add_apply, Nat.Prime.factorization_self (by decide),
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
        simpa [hf] using h
      have hQ2_c : Nat.card (Abelianization GF ⧸ P3.toSubgroup) = 2 := by
        have hm := Subgroup.card_mul_index P3.toSubgroup
        rw [hP3_c, hClF, ← card_quotient_eq_index] at hm; omega
      let χ : GF →* Abelianization GF ⧸ P3.toSubgroup :=
        (QuotientGroup.mk' P3.toSubgroup).comp Abelianization.of
      have hχ_surj : Function.Surjective χ :=
        (QuotientGroup.mk'_surjective _).comp abelianization_of_surj
      have hχ_σ : χ σF = 1 := by
        have h1 : (χ σF) ^ 3 = 1 := by rw [← map_pow, hσF3, map_one]
        have h2 : (χ σF) ^ 2 = 1 := by rw [← hQ2_c]; exact pow_natCard_eq_one _
        calc χ σF = (χ σF) ^ 3 * ((χ σF) ^ 2)⁻¹ := by group
          _ = 1 * 1⁻¹ := by rw [h1, h2]
          _ = 1 := by simp
      have hχ_NF_nt : ∃ n : NF, χ n.1 ≠ 1 := by
        by_contra hall
        push Not at hall
        have hnt : Nontrivial (Abelianization GF ⧸ P3.toSubgroup) :=
          Finite.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨y, hy1⟩ := exists_ne (1 : Abelianization GF ⧸ P3.toSubgroup)
        obtain ⟨g, rfl⟩ := hχ_surj y
        have hord : orderOf (QuotientGroup.mk σF : GF ⧸ NF) = 3 :=
          orderOf_eq_prime (by rw [← QuotientGroup.mk_pow, hσF3, QuotientGroup.mk_one])
            (fun h => hσF_notN ((mk_eq_one_iff σF).mp h))
        have htop : Subgroup.zpowers (QuotientGroup.mk σF : GF ⧸ NF) = ⊤ :=
          Subgroup.eq_top_of_card_eq _ (by
            rw [Nat.card_zpowers, hord, card_quotient_eq_index, hNF_idx])
        have hg : (QuotientGroup.mk g : GF ⧸ NF) ∈ Subgroup.zpowers (QuotientGroup.mk σF : GF ⧸ NF) := by
          rw [htop]; trivial
        rcases hg with ⟨k, hk⟩
        have hk' : (QuotientGroup.mk (σF ^ k) : GF ⧸ NF) = QuotientGroup.mk g := by
          simpa [QuotientGroup.mk_zpow] using hk
        have hmem : (σF ^ k)⁻¹ * g ∈ NF := QuotientGroup.eq.mp hk'
        have h0 := hall ⟨_, hmem⟩
        rw [map_mul, map_inv, map_zpow, hχ_σ, one_zpow, inv_one, one_mul] at h0
        exact hy1 h0
      obtain ⟨n, hn⟩ := hχ_NF_nt
      let inclNF : N →* GF :=
        { toFun := fun m => ⟨m.1, hN_le_GF m.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      let χA : Abelianization N →* Abelianization GF ⧸ P3.toSubgroup :=
        Abelianization.lift (χ.comp inclNF)
      have hχA_inv : ∀ a : Abelianization N, χA (σA a) = χA a := by
        intro a
        obtain ⟨m, rfl⟩ := abelianization_of_surj a
        change χ (σF * ⟨m.1, hN_le_GF m.2⟩ * σF⁻¹) = χ ⟨m.1, hN_le_GF m.2⟩
        rw [map_mul, map_mul, map_inv, hχ_σ, one_mul, inv_one, mul_one]
      let a₀ : Abelianization N := Abelianization.of ⟨n.1.1, n.2⟩
      have hχA_a₀ : χA a₀ ≠ 1 := by
        simpa [χA, a₀, inclNF, Abelianization.lift_apply_of] using hn
      let b₀ : Abelianization N := a₀ * σA a₀ * σA (σA a₀)
      have hb₀_fix : σA b₀ = b₀ := by
        have h3 : σA (σA (σA a₀)) = a₀ := by
          have := congrArg (fun f : MulAut (Abelianization N) => f a₀) hσA3
          simpa [pow_succ, MulAut.mul_apply] using this
        simp only [b₀, map_mul, h3]; ac_rfl
      have hb₀_ne1 : b₀ ≠ 1 := by
        intro h1
        have h2 : χA b₀ = 1 := by rw [h1, map_one]
        simp only [b₀, map_mul, hχA_inv] at h2
        have hsq : (χA a₀) ^ 2 = 1 := by rw [← hQ2_c]; exact pow_natCard_eq_one _
        have : χA a₀ = 1 := by
          calc χA a₀ = (χA a₀ * χA a₀ * χA a₀) * ((χA a₀) ^ 2)⁻¹ := by group
            _ = 1 * 1⁻¹ := by rw [h2, hsq]
            _ = 1 := by simp
        exact hχA_a₀ this
      haveI : Nontrivial FixA := ⟨⟨⟨b₀, hb₀_fix⟩, ⟨1, map_one σA⟩, fun h => hb₀_ne1 (congrArg Subtype.val h)⟩⟩
      exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    omega
  rcases central_c3_action_on_abelian_2group hA_dvd8 σA hσA3 hFix2 with hA2 | ⟨hA8, hS4triv⟩
  · exact hA2
  · exfalso
    have hN8 : Nat.card N = 8 := by
      have hle : Nat.card N ≤ 8 := hGRH
      have hge : 8 ≤ Nat.card N := by
        have hm := Subgroup.card_mul_index (commutator N)
        rw [← card_quotient_eq_index] at hm
        have : Nat.card (N ⧸ commutator N) = 8 := hA8
        have hpos : 0 < Nat.card (commutator N) := Nat.card_pos
        nlinarith
      omega
    have hcommN_triv : commutator N = ⊥ := by
      have hm := Subgroup.card_mul_index (commutator N)
      rw [← card_quotient_eq_index, hN8] at hm
      have hq8 : Nat.card (N ⧸ commutator N) = 8 := hA8
      rw [hq8] at hm
      have h1 : Nat.card (commutator N) = 1 := by omega
      exact Subgroup.eq_bot_of_card_eq _ h1
    have hN_comm : ∀ x y : N, x * y = y * x := by
      intro x y
      have hmem : x * y * x⁻¹ * y⁻¹ ∈ commutator N :=
        Subgroup.commutator_mem_commutator (mem_top x) (mem_top y)
      rw [hcommN_triv, Subgroup.mem_bot] at hmem
      calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
        _ = 1 * (y * x) := by rw [hmem]
        _ = y * x := one_mul _
    letI : CommGroup N := mkCommGroup hN_comm
    let liftQ : (G ⧸ N) →* MulAut (Abelianization N) :=
      QuotientGroup.lift N conjA hconjA_N
    let ρAll : (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) →*
        MulAut (Abelianization N) :=
      liftQ.comp e.symm.toMonoidHom
    let ρ : Equiv.Perm (Fin 4) →* MulAut (Abelianization N) :=
      ρAll.comp (MonoidHom.inl _ _)
    have hρAll_q : ∀ g : G, ρAll (q g) = conjA g := by
      intro g; simp [ρAll, liftQ, q]
    have hρ_comm : ∀ s : Equiv.Perm (Fin 4), ρ s * σA = σA * ρ s := by
      intro s
      have hqσ : q σF.1 = (1, 1, (q σF.1).2.2) := by
        have h1 : (q σF.1).1 = 1 := σF.2.1
        have h2 : (q σF.1).2.1 = 1 := σF.2.2.1
        ext <;> simp [h1, h2]
      have hσ_eq : σA = ρAll (q σF.1) := (hρAll_q σF.1).symm
      rw [hσ_eq]
      change ρAll (s, 1, 1) * ρAll (q σF.1) = ρAll (q σF.1) * ρAll (s, 1, 1)
      rw [← map_mul, ← map_mul, hqσ]
      congr 1; ext <;> simp
    have hρ_triv : ∀ s a, ρ s a = a := hS4triv ρ hρ_comm
    have hGK1_cent : ∀ g ∈ GK1, ∀ n ∈ N, g * n = n * g := by
      intro g hg n hn
      have hqg : q g = ((q g).1, 1, 1) := by
        have h2 : (q g).2.1 = 1 := hg.2.1
        have h3 : (q g).2.2 = 1 := hg.2.2
        ext <;> simp [h2, h3]
      have hact : conjA g (Abelianization.of ⟨n, hn⟩) = Abelianization.of ⟨n, hn⟩ := by
        rw [← hρAll_q g, hqg]
        exact hρ_triv (q g).1 _
      have hinj : Function.Injective (Abelianization.of : N → Abelianization N) := by
        intro x y hxy
        have hker : x * y⁻¹ ∈ (Abelianization.of : N →* Abelianization N).ker := by
          change Abelianization.of (x * y⁻¹) = 1
          rw [map_mul, map_inv, hxy, mul_inv_cancel]
        rw [Abelianization.ker_of, hcommN_triv] at hker
        exact eq_of_mul_inv_eq_one hker
      have hsub : (⟨g * n * g⁻¹, ‹N.Normal›.conj_mem _ hn g⟩ : N) = ⟨n, hn⟩ :=
        hinj (by simpa [conjA, conjN] using hact)
      have hval : g * n * g⁻¹ = n := congrArg Subtype.val hsub
      calc g * n = (g * n * g⁻¹) * g := by group
        _ = n * g := by rw [hval]
    let HV4 : Subgroup (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) :=
      V4Perm.prod ((⊥ : Subgroup (Multiplicative (ZMod 2))).prod (⊥ : Subgroup (Multiplicative (ZMod 3))))
    let UG : Subgroup G := HV4.comap q
    have hUG_le_GK1 : UG ≤ GK1 := by
      intro g hg
      exact ⟨V4Perm_le_alternating hg.1, hg.2.1, hg.2.2⟩
    let U : Subgroup GK1 := UG.subgroupOf GK1
    have hHV4_card : Nat.card HV4 = 4 := by
      rw [card_subgroup_prod, card_subgroup_prod, V4Perm_card, Subgroup.card_bot, Subgroup.card_bot]
    have hU_card : Nat.card U = 32 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hUG_le_GK1).toEquiv,
        hcard_comap HV4, hN8, hHV4_card]
    have hU_idx : U.index = 3 := by
      have hm := Subgroup.card_mul_index U
      rw [hU_card, hGK1_card, hN8] at hm; omega
    haveI hU_norm : U.Normal := by
      haveI : V4Perm.Normal := V4Perm_normal
      haveI : HV4.Normal := inferInstance
      haveI : UG.Normal := comap_normal' q HV4
      exact Subgroup.normal_subgroupOf
    have hN_le_UG : N ≤ UG := by
      intro x hx; change q x ∈ HV4; rw [hq_mem_N x hx]; exact one_mem HV4
    let NU : Subgroup U := (N.subgroupOf GK1).subgroupOf U
    have hNU_card : Nat.card NU = 8 := by
      let eqv : NU ≃ N :=
        { toFun := fun x => ⟨x.1.1.1, x.2⟩
          invFun := fun n => ⟨⟨⟨n.1, hUG_le_GK1 (hN_le_UG n.2)⟩, hN_le_UG n.2⟩, n.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr eqv, hN8]
    have hNU_cent : NU ≤ center U := by
      intro x hx; rw [Subgroup.mem_center_iff]; intro y
      apply Subtype.ext; apply Subtype.ext
      change y.1.1 * x.1.1 = x.1.1 * y.1.1
      exact hGK1_cent y.1.1 y.1.2 x.1.1 hx
    have hUN_card : Nat.card (U ⧸ NU) = 4 := by
      haveI : NU.Normal := normal_of_le_center hNU_cent
      have hm := Subgroup.card_mul_index NU
      rw [hNU_card, hU_card, ← card_quotient_eq_index] at hm; omega
    have hU_sq : ∀ x : U, x ^ 2 ∈ NU := by
      intro x
      change x.1.1 ^ 2 ∈ N
      rw [← hq_ker]; change q (x.1.1 ^ 2) = 1; rw [map_pow]
      have h1 : (q x.1.1).1 ^ 2 = 1 := V4Perm_sq _ x.2.1
      have h2 : (q x.1.1).2.1 = 1 := x.2.2.1
      have h3 : (q x.1.1).2.2 = 1 := x.2.2.2
      ext <;> simp [h1, h2, h3]
    have ⟨hcomm_le_NU, hcomm_le2⟩ := card_commutator_le_two_of_central_v4 NU hNU_cent hUN_card hU_sq
    obtain ⟨c, hc_ord⟩ := exists_prime_orderOf_dvd_natCard 3
      (by rw [hGK1_card, hN8]; decide : 3 ∣ Nat.card GK1)
    have hc3 : c ^ 3 = 1 := by rw [← hc_ord]; exact pow_orderOf_eq_one c
    have hcU : c ∉ U := by
      intro hmem
      have hdvd : orderOf (⟨c, hmem⟩ : U) ∣ 32 := by rw [← hU_card]; exact orderOf_dvd_natCard _
      have hord : orderOf (⟨c, hmem⟩ : U) = 3 := by
        rw [← Subgroup.orderOf_coe (H := U) ⟨c, hmem⟩]; exact hc_ord
      rw [hord] at hdvd; omega
    let conjU : U →* U :=
      { toFun := fun u => ⟨c * u.1 * c⁻¹, hU_norm.conj_mem _ u.2 c⟩
        map_one' := Subtype.ext (by change c * 1 * c⁻¹ = 1; simp)
        map_mul' := fun x y => Subtype.ext (by
          change c * (x.1 * y.1) * c⁻¹ = (c * x.1 * c⁻¹) * (c * y.1 * c⁻¹); group) }
    let conjU_inv : U →* U :=
      { toFun := fun u => ⟨c⁻¹ * u.1 * c, by have := hU_norm.conj_mem _ u.2 c⁻¹; simpa using this⟩
        map_one' := Subtype.ext (by change c⁻¹ * 1 * c = 1; simp)
        map_mul' := fun x y => Subtype.ext (by
          change c⁻¹ * (x.1 * y.1) * c = (c⁻¹ * x.1 * c) * (c⁻¹ * y.1 * c); group) }
    let αU : MulAut (Abelianization U) :=
      { toFun := Abelianization.map conjU
        invFun := Abelianization.map conjU_inv
        left_inv := fun x => by
          obtain ⟨u, rfl⟩ := abelianization_of_surj x
          simp only [Abelianization.map_of, conjU, conjU_inv, MonoidHom.coe_mk, OneHom.coe_mk]
          congr 1; exact Subtype.ext (by group)
        right_inv := fun x => by
          obtain ⟨u, rfl⟩ := abelianization_of_surj x
          simp only [Abelianization.map_of, conjU, conjU_inv, MonoidHom.coe_mk, OneHom.coe_mk]
          congr 1; exact Subtype.ext (by group)
        map_mul' := map_mul _ }
    have hαU3 : αU ^ 3 = 1 := by
      apply MulEquiv.ext; intro x
      obtain ⟨u, rfl⟩ := abelianization_of_surj x
      simp only [pow_succ, pow_zero, one_mul, MulAut.mul_apply, MulAut.one_apply, αU,
        MulEquiv.coe_mk, Equiv.coe_fn_mk, Abelianization.map_of, conjU, MonoidHom.coe_mk,
        OneHom.coe_mk]
      congr 1; apply Subtype.ext
      calc c * (c * (c * u.1 * c⁻¹) * c⁻¹) * c⁻¹ = (c * c * c) * u.1 * (c * c * c)⁻¹ := by group
        _ = c ^ 3 * u.1 * (c ^ 3)⁻¹ := by rw [pow_succ, pow_succ, pow_one]
        _ = u.1 := by rw [hc3]; group
    obtain ⟨Ψ, hΨ⟩ := exists_norm_hom_of_index_three U hU_idx c hc3 hcU Abelianization.of αU hαU3
      (fun u => rfl)
    have hex_a : ∃ a : U, a ∈ NU ∧ a ∉ commutator U := by
      by_contra hall
      push Not at hall
      have hle : NU ≤ commutator U := hall
      have := Subgroup.card_le_of_le hle
      omega
    obtain ⟨a, haNU, ha_notcomm⟩ := hex_a
    have hαUa : αU (Abelianization.of a) = Abelianization.of a := by
      simp only [αU, MulEquiv.coe_mk, Equiv.coe_fn_mk, Abelianization.map_of, conjU,
        MonoidHom.coe_mk, OneHom.coe_mk]
      congr 1; apply Subtype.ext; apply Subtype.ext
      have hc := hGK1_cent c.1 c.2 a.1.1 haNU
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [hc]; group
    have hΨa : Ψ a.1 = (Abelianization.of a) ^ 3 := by
      rw [hΨ a, hαUa, hαUa, pow_succ, pow_succ, pow_one]
    have hΨa_ne1 : Ψ a.1 ≠ 1 := by
      intro h1
      rw [hΨa] at h1
      have h32 : Nat.card (Abelianization U) ∣ 32 := by
        have hm := Subgroup.card_mul_index (commutator U)
        rw [← card_quotient_eq_index, hU_card] at hm
        change Nat.card (commutator U) * Nat.card (Abelianization U) = 32 at hm
        exact ⟨Nat.card (commutator U), by rw [mul_comm]; exact hm.symm⟩
      have hpow32 : (Abelianization.of a) ^ 32 = 1 := by
        rcases h32 with ⟨k, hk⟩
        rw [hk, pow_mul, pow_natCard_eq_one, one_pow]
      have hord_dvd1 : orderOf (Abelianization.of a) ∣ 1 := by
        have hd3 := orderOf_dvd_of_pow_eq_one h1
        have hd32 := orderOf_dvd_of_pow_eq_one hpow32
        exact Nat.dvd_gcd hd3 hd32
      have ha1 : Abelianization.of a = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord_dvd1)
      exact ha_notcomm ((mk_eq_one_iff _).mp ha1)
    have hran_dvd32 : Nat.card Ψ.range ∣ 32 := by
      have h1 : Nat.card (Abelianization U) ∣ 32 := by
        have hm := Subgroup.card_mul_index (commutator U)
        rw [← card_quotient_eq_index, hU_card] at hm
        change Nat.card (commutator U) * Nat.card (Abelianization U) = 32 at hm
        exact ⟨Nat.card (commutator U), by rw [mul_comm]; exact hm.symm⟩
      exact dvd_trans (Subgroup.card_subgroup_dvd_card Ψ.range) h1
    have hran_dvd3 : Nat.card Ψ.range ∣ 3 :=
      dvd_trans (card_range_dvd_card_abelianization Ψ) hClK1
    have hran_gt1 : 1 < Nat.card Ψ.range := by
      haveI : Nontrivial Ψ.range := ⟨⟨⟨Ψ a.1, ⟨a.1, rfl⟩⟩, 1, fun h => hΨa_ne1 (congrArg Subtype.val h)⟩⟩
      exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    have h1 : Nat.card Ψ.range ∣ 1 := Nat.dvd_gcd hran_dvd32 hran_dvd3
    have h1' := Nat.dvd_one.mp h1
    omega

end Yamamura996
