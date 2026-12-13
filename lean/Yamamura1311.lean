import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Yamamura1147

/-!
# Maximality and derived length 4 for `ℚ(√-1311)` and `ℚ(√-1364)`

For `d_K ∈ {-1311, -1364}` the field `K = ℚ(√d_K)` has `Cl(K) ≅ C₁₄ × C₂`, and the unramified
extension `E · H` of `K` has Galois group `T₉₆ × C₇` over `K`, where `T₉₆ = SmallGroup(96,191)`
is the group `TargetG96` of the `d_K = -996` formalization. This file proves:

* `maximality_of_T96_C7`: an abstract maximality theorem. If `π : G ↠ T × C₇` with
  `|T| = 96`, `|T'| = 24`, `T'' ≅ Q₈`, `|ker π| ≤ 29`, `|G_E^ab| ∣ 7` and `|G_{K₁}^ab| ∣ 3`,
  where `G_E = π⁻¹(1 × C₇)` and `G_{K₁} = π⁻¹(T' × 1)`, then `π` is injective.
* `yamamura1311_maximality`: the case `T = TargetG96`.
* `derivedSeries_card_TargetG672`: the derived series of `TargetG96 × C₇` has orders
  `672, 24, 8, 2, 1` (derived length exactly `4`).

The number-theoretic inputs (the GRH degree caps `|N| ≤ 17` resp. `|N| ≤ 29`, `Cl(E) ≅ C₇`,
`Cl(K₁) ≅ C₃`, and the identification `Gal(EH/K) ≅ T₉₆ × C₇`) are hypotheses.
-/

universe u v

namespace Yamamura1311

open Yamamura996 Yamamura1147

/-! ### Part 1: Generic group theory -/

/-- `|π⁻¹(H)| = |H| · |ker π|` for a surjective homomorphism `π` out of a finite group. -/
lemma card_comap_of_surjective {G T : Type*} [Group G] [Group T] [Finite G]
    (π : G →* T) (hπ : Function.Surjective π) (H : Subgroup T) :
    Nat.card (H.comap π) = Nat.card H * Nat.card π.ker := by
  let res : H.comap π →* H :=
    { toFun := fun x => ⟨π x.1, x.2⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun x y => Subtype.ext (map_mul π x.1 y.1) }
  have hres_surj : Function.Surjective res := by
    rintro ⟨t, ht⟩; obtain ⟨g, rfl⟩ := hπ t; exact ⟨⟨g, ht⟩, rfl⟩
  have hker : Nat.card res.ker = Nat.card π.ker :=
    Nat.card_congr
      { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
        invFun := fun a => ⟨⟨a.1, by show π a.1 ∈ H; rw [a.2]; exact one_mem _⟩, Subtype.ext a.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hm := Subgroup.card_mul_index res.ker
  rw [hker, ← card_quotient_eq_index,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective res hres_surj).toEquiv] at hm
  rw [← hm, mul_comm]

/-- If `H ≤ K` and `|K| = n · |H|`, then `[K : H] = n`. -/
lemma index_subgroupOf_of_card {G : Type*} [Group G] {H K : Subgroup G} [Finite K] (hle : H ≤ K)
    (n : ℕ) (hcard : Nat.card K = n * Nat.card H) : (H.subgroupOf K).index = n := by
  have hm := Subgroup.card_mul_index (H.subgroupOf K)
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, hcard] at hm
  have hpos : 0 < Nat.card H := by
    haveI : Finite H := Finite.of_injective _ (Subgroup.inclusion_injective hle)
    exact Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left hpos (by rw [hm, mul_comm])

/-- Abelianization orders can only drop along a factorization `π = π' ∘ q` with `q` surjective. -/
lemma card_ab_comap_dvd_of_factor {G G' T : Type*} [Group G] [Group G'] [Group T] [Finite G]
    (π : G →* T) (q : G →* G') (hq : Function.Surjective q) (π' : G' →* T)
    (hcomp : ∀ g, π' (q g) = π g) (H : Subgroup T) :
    Nat.card (Abelianization (H.comap π')) ∣ Nat.card (Abelianization (H.comap π)) := by
  let r : H.comap π →* H.comap π' :=
    { toFun := fun x => ⟨q x.1, show π' (q x.1) ∈ H by rw [hcomp]; exact x.2⟩
      map_one' := Subtype.ext (map_one q)
      map_mul' := fun x y => Subtype.ext (map_mul q x.1 y.1) }
  have hr_surj : Function.Surjective r := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hq y
    exact ⟨⟨x, show π x ∈ H by rw [← hcomp]; exact hy⟩, rfl⟩
  let rab : H.comap π →* Abelianization (H.comap π') := Abelianization.of.comp r
  have hrab_surj : Function.Surjective rab := fun z => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective (s := commutator _) z
    obtain ⟨x, rfl⟩ := hr_surj y
    exact ⟨x, rfl⟩
  have h := card_range_dvd_card_abelianization rab
  rw [MonoidHom.range_eq_top.mpr hrab_surj, Nat.card_congr Subgroup.topEquiv.toEquiv] at h
  exact h

/-- A homomorphism to a commutative group that is nontrivial at `x` forces `1 < |N^ab|`. -/
lemma one_lt_card_ab_of_hom {N M : Type*} [Group N] [Finite N] [CommGroup M]
    (f : N →* M) (x : N) (hx : f x ≠ 1) : 1 < Nat.card (Abelianization N) := by
  have h := card_range_dvd_card_abelianization f
  have hpos : 0 < Nat.card (Abelianization N) := Nat.card_pos
  haveI : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  haveI : Nontrivial f.range := ⟨⟨⟨f x, x, rfl⟩, 1, fun h => hx (congrArg Subtype.val h)⟩⟩
  have hr : 1 < Nat.card f.range := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  exact lt_of_lt_of_le hr (Nat.le_of_dvd hpos h)

/-- A nontrivial abelian quotient forces `1 < |N^ab|`. -/
lemma one_lt_card_ab_of_normal {N : Type*} [Group N] [Finite N] (P : Subgroup N) [P.Normal]
    (hq : 1 < Nat.card (N ⧸ P)) (hcomm : ∀ a b : N ⧸ P, a * b = b * a) :
    1 < Nat.card (Abelianization N) := by
  letI : CommGroup (N ⧸ P) := { (inferInstance : Group (N ⧸ P)) with mul_comm := hcomm }
  haveI : Nontrivial (N ⧸ P) := Finite.one_lt_card_iff_nontrivial.mp hq
  obtain ⟨y, hy⟩ := exists_ne (1 : N ⧸ P)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  exact one_lt_card_ab_of_hom (QuotientGroup.mk' P) x hy

/-- A nontrivial finite `p`-group has nontrivial abelianization. -/
lemma one_lt_card_ab_of_pgroup {N : Type*} [Group N] [Finite N] (p : ℕ) [Fact p.Prime]
    (hP : IsPGroup p N) (hgt : 1 < Nat.card N) : 1 < Nat.card (Abelianization N) := by
  haveI : Group.IsNilpotent N := hP.isNilpotent
  by_contra hle1
  have hpos : 0 < Nat.card (Abelianization N) := Nat.card_pos
  have hab1 : Nat.card (Abelianization N) = 1 := by omega
  have htop : (⊤ : Subgroup N) = ⁅(⊤ : Subgroup N), ⊤⁆ := by
    have hidx : (commutator N).index = 1 := by
      rw [← card_quotient_eq_index]; exact hab1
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

/-- A finite `p`-group whose abelianization has order dividing `p` has order `p` (if nontrivial). -/
lemma card_eq_prime_of_ab_dvd_prime {Q : Type*} [Group Q] [Finite Q] (p : ℕ) [hp : Fact p.Prime]
    (hP : IsPGroup p Q) (hab : Nat.card (Abelianization Q) ∣ p) (hgt : 1 < Nat.card Q) :
    Nat.card Q = p := by
  have hQ_cyclic : IsCyclic Q := by
    -- A finite `p`-group with cyclic abelianization is cyclic (Burnside basis / Frattini).
    have hcomm_ab : IsCyclic (Abelianization Q) := by
      rcases (Nat.dvd_prime hp.out).mp hab with h | h
      · haveI : Subsingleton (Abelianization Q) := Finite.card_le_one_iff_subsingleton.mp (by omega)
        exact isCyclic_of_subsingleton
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
      haveI : Group.IsNilpotent Q := hP.isNilpotent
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
  rcases (Nat.dvd_prime hp.out).mp hab with h | h <;> omega

/-- Conjugation action of `T` on an abelian kernel of `π : G ↠ T`. -/
lemma exists_conj_action {G T : Type*} [Group G] [Group T] (π : G →* T)
    (hπ : Function.Surjective π) (hA_ab : ∀ a b : π.ker, a * b = b * a) :
    ∃ act : T →* MulAut π.ker, ∀ (g : G) (a : π.ker), (act (π g) a).1 = g * a.1 * g⁻¹ := by
  let A := π.ker
  let act : T →* MulAut A :=
    { toFun := fun t =>
        let g := (hπ t).choose
        { toFun := fun a => ⟨g * a.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance a.1 a.2 g⟩
          invFun := fun a => ⟨g⁻¹ * a.1 * g, by
            have := Subgroup.Normal.conj_mem inferInstance a.1 a.2 g⁻¹; rwa [inv_inv] at this⟩
          left_inv := fun ⟨a, _⟩ => by apply Subtype.ext; change g⁻¹ * (g * a * g⁻¹) * g = a; group
          right_inv := fun ⟨a, _⟩ => by apply Subtype.ext; change g * (g⁻¹ * a * g) * g⁻¹ = a; group
          map_mul' := fun ⟨a, _⟩ ⟨b, _⟩ => by
            apply Subtype.ext; change g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹); group }
      map_one' := by
        ext a
        have hg : (hπ 1).choose ∈ A := (hπ 1).choose_spec
        change (hπ 1).choose * a.1 * (hπ 1).choose⁻¹ = a.1
        have hcomm : (hπ 1).choose * a.1 = a.1 * (hπ 1).choose :=
          congrArg Subtype.val (hA_ab ⟨_, hg⟩ a)
        calc (hπ 1).choose * a.1 * (hπ 1).choose⁻¹
            = a.1 * (hπ 1).choose * (hπ 1).choose⁻¹ := by rw [hcomm]
          _ = a.1 := by group
      map_mul' := fun t1 t2 => by
        ext a
        let g1 := (hπ t1).choose
        let g2 := (hπ t2).choose
        let g12 := (hπ (t1 * t2)).choose
        have hg1 : π g1 = t1 := (hπ t1).choose_spec
        have hg2 : π g2 = t2 := (hπ t2).choose_spec
        have hg12 : π g12 = t1 * t2 := (hπ (t1 * t2)).choose_spec
        have hdiff : g12⁻¹ * (g1 * g2) ∈ A := by
          change π (g12⁻¹ * (g1 * g2)) = 1
          rw [map_mul, map_inv, map_mul, hg1, hg2, hg12, inv_mul_cancel]
        change g12 * a.1 * g12⁻¹ = g1 * (g2 * a.1 * g2⁻¹) * g1⁻¹
        have hcomm : (g12⁻¹ * (g1 * g2)) * a.1 = a.1 * (g12⁻¹ * (g1 * g2)) :=
          congrArg Subtype.val (hA_ab ⟨_, hdiff⟩ a)
        calc g12 * a.1 * g12⁻¹
            = g12 * ((g12⁻¹ * (g1 * g2)) * a.1 * (g12⁻¹ * (g1 * g2))⁻¹) * g12⁻¹ := by
                rw [hcomm]; group
          _ = g1 * (g2 * a.1 * g2⁻¹) * g1⁻¹ := by group }
  refine ⟨act, fun g a => ?_⟩
  let g0 := (hπ (π g)).choose
  have hg0 : π g0 = π g := (hπ (π g)).choose_spec
  have hdiff : g0⁻¹ * g ∈ A := by
    change π (g0⁻¹ * g) = 1
    rw [map_mul, map_inv, hg0, inv_mul_cancel]
  have hcomm : (g0⁻¹ * g) * a.1 = a.1 * (g0⁻¹ * g) := congrArg Subtype.val (hA_ab ⟨_, hdiff⟩ a)
  change g0 * a.1 * g0⁻¹ = g * a.1 * g⁻¹
  calc g0 * a.1 * g0⁻¹ = g0 * ((g0⁻¹ * g) * a.1 * (g0⁻¹ * g)⁻¹) * g0⁻¹ := by rw [hcomm]; group
    _ = g * a.1 * g⁻¹ := by group

/-- **Transfer evaluated at a central element.** If `a ∈ U` is central in `J`, `φ : U → A`
lands in an abelian group whose order is prime to `[J : U]` and to `r`, and `|J^ab| ∣ r`,
then `φ a = 1`. (The transfer `J → A` sends `a` to `φ(a)^[J:U]`.) -/
lemma transfer_central_eq_one {J : Type*} [Group J] [Finite J] (U : Subgroup J)
    {A : Type*} [CommGroup A] [Finite A] (φ : U →* A) (r : ℕ)
    (hab : Nat.card (Abelianization J) ∣ r) (hr : Nat.Coprime (Nat.card A) r)
    (hidx : Nat.Coprime (Nat.card A) U.index)
    (a : J) (haU : a ∈ U) (hacent : ∀ x : J, x * a = a * x) : φ ⟨a, haU⟩ = 1 := by
  classical
  have key : ∀ (k : ℕ) (g₀ : J), g₀⁻¹ * a ^ k * g₀ ∈ U → g₀⁻¹ * a ^ k * g₀ = a ^ k := by
    intro k g₀ _
    have hc : Commute g₀ (a ^ k) := (Commute.pow_right (hacent g₀) k)
    rw [mul_assoc, ← hc.eq, ← mul_assoc, inv_mul_cancel, one_mul]
  have h1 := MonoidHom.transfer_eq_pow φ a key
  have hran := card_range_dvd_card_abelianization φ.transfer
  have hran2 : Nat.card φ.transfer.range ∣ Nat.card A := Subgroup.card_subgroup_dvd_card _
  have hran1 : Nat.card φ.transfer.range = 1 :=
    Nat.eq_one_of_dvd_one (by rw [← hr.gcd_eq_one]; exact Nat.dvd_gcd hran2 (hran.trans hab))
  have hΨ : φ.transfer a = 1 := by
    haveI : Subsingleton φ.transfer.range := Finite.card_le_one_iff_subsingleton.mp hran1.le
    exact congrArg Subtype.val (Subsingleton.elim (⟨φ.transfer a, a, rfl⟩ : φ.transfer.range) 1)
  rw [h1] at hΨ
  have hpow : φ ⟨a, haU⟩ ^ U.index = 1 := by
    have : (⟨a, haU⟩ : U) ^ U.index = ⟨a ^ U.index, MonoidHom.transfer_eq_pow_aux a key⟩ :=
      Subtype.ext (by simp)
    rw [← map_pow, this]; exact hΨ
  have hcard : φ ⟨a, haU⟩ ^ Nat.card A = 1 := pow_natCard_eq_one _
  have hord : orderOf (φ ⟨a, haU⟩) ∣ 1 := by
    rw [← hidx.gcd_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hcard) (orderOf_dvd_of_pow_eq_one hpow)
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord)

/-- **Reduction to an abelian `p`-group kernel.** If `π : G ↠ T` has a kernel `N` with
nontrivial abelianization, then some quotient `G''` of `G` still maps onto `T`, with kernel a
nontrivial abelian `p`-group of order at most `|N|`, and with abelianizations of preimages of
subgroups of `T` no larger than in `G`. -/
theorem reduce_to_abelian_pgroup {G : Type u} {T : Type v} [Group G] [Group T] [Finite G]
    (π : G →* T) (hπ : Function.Surjective π)
    (hA : 1 < Nat.card (Abelianization π.ker))
    (h : ∀ (G'' : Type u) [Group G''] [Finite G''] (π'' : G'' →* T), Function.Surjective π'' →
      ∀ (p : ℕ) [Fact p.Prime], (∀ a b : π''.ker, a * b = b * a) → IsPGroup p π''.ker →
      1 < Nat.card π''.ker → Nat.card π''.ker ≤ Nat.card π.ker →
      (∀ H : Subgroup T, Nat.card (Abelianization (H.comap π'')) ∣
        Nat.card (Abelianization (H.comap π))) → False) : False := by
  classical
  let N := π.ker
  -- Quotient `G` by `K0 = [N, N]` (characteristic in `N ⊴ G`, hence normal in `G`).
  let K0 : Subgroup G := (commutator N).map N.subtype
  have hK0_le_N : K0 ≤ N := by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  haveI : K0.Normal := by
    refine ⟨fun k hk g => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hk
    have hconjN : g * x.1 * g⁻¹ ∈ N := Subgroup.Normal.conj_mem inferInstance x.1 x.2 g
    refine ⟨⟨g * x.1 * g⁻¹, hconjN⟩, ?_, rfl⟩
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
  let G' := G ⧸ K0
  let π' : G' →* T := QuotientGroup.lift K0 π (fun g hg => hK0_le_N hg)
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
  have hA_le : Nat.card A ≤ Nat.card N := by
    rw [hA_card_eq]
    exact Subgroup.card_quotient_dvd_card (commutator N) |> Nat.le_of_dvd Nat.card_pos
  obtain ⟨act, hact_eq⟩ := exists_conj_action π' hπ' hA_ab
  -- Pick a prime `p ∣ |A|` and kill the `p'`-part `O` of `A` (characteristic, so normal).
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by rw [hA_card_eq]; exact hA.ne' : Nat.card A ≠ 1)
  haveI : Fact (Nat.Prime p) := ⟨hp_prime⟩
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
  let G'' := G' ⧸ O
  let π'' : G'' →* T := QuotientGroup.lift O π' (fun g hg => hO_le_A hg)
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
  have hAp_pgrp : IsPGroup p Ap := by
    rw [IsPGroup.iff_orderOf]
    rintro ⟨a, ha⟩
    obtain ⟨a0, rfl⟩ := QuotientGroup.mk_surjective a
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
  refine h G'' π'' hπ'' p hAp_ab hAp_pgrp hAp_gt1
    ((Nat.le_of_dvd Nat.card_pos hAp_dvd_A).trans hA_le) (fun H => ?_)
  exact (card_ab_comap_dvd_of_factor π' (QuotientGroup.mk' O) (QuotientGroup.mk'_surjective O)
    π'' (fun _ => rfl) H).trans
    (card_ab_comap_dvd_of_factor π (QuotientGroup.mk' K0) (QuotientGroup.mk'_surjective K0)
      π' (fun _ => rfl) H)

/-- If `|N| = p * q` with primes `p < q`, then `N` has a nontrivial abelian quotient. -/
lemma one_lt_card_ab_of_pq {N : Type*} [Group N] [Finite N] (p q : ℕ) [hp : Fact p.Prime]
    [hq : Fact q.Prime] (hpq : p < q) (hcard : Nat.card N = p * q) :
    1 < Nat.card (Abelianization N) := by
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
  refine one_lt_card_ab_of_normal S.toSubgroup (by rw [hq_card]; exact hp.out.one_lt) ?_
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := N ⧸ S.toSubgroup)
  intro a b; obtain ⟨m, rfl⟩ := hg a; obtain ⟨n, rfl⟩ := hg b
  rw [← zpow_add, add_comm, zpow_add]

/-- Every nontrivial finite group of order at most `29` has nontrivial abelianization
(i.e. is not perfect; the smallest nontrivial perfect group has order `60`). -/
lemma ab_nontrivial_of_card_le_29 {N : Type*} [Group N] [Finite N]
    (hgt : 1 < Nat.card N) (hle : Nat.card N ≤ 29) :
    1 < Nat.card (Abelianization N) := by
  by_cases h22 : Nat.card N ≤ 22
  · exact ab_nontrivial_of_card_le_22 hgt h22
  generalize hk : Nat.card N = k at hgt hle h22
  interval_cases k
  · -- 23
    haveI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
    exact one_lt_card_ab_of_pgroup 23 (IsPGroup.of_card (show Nat.card N = 23 ^ 1 by omega)) (by omega)
  · -- 24: `n₂ ∈ {1, 3}`; if `n₂ = 3`, conjugation on the Sylow `2`-subgroups maps onto `A₃` or `S₃`.
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have h2_card : ∀ S : Sylow 2 N, Nat.card S.toSubgroup = 8 := by
      intro S
      have h := S.card_eq_multiplicity
      rw [hk] at h
      have hf : (24 : ℕ).factorization 2 = 3 := by
        rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
          Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
          Nat.Prime.factorization_self (by norm_num), smul_eq_mul, mul_one,
          Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3), add_zero]
      simpa [hf] using h
    have hn2_dvd : Nat.card (Sylow 2 N) ∣ 3 := by
      have h1 := Sylow.card_dvd_index (default : Sylow 2 N)
      have hidx : (default : Sylow 2 N).toSubgroup.index = 3 := by
        have hm := Subgroup.card_mul_index (default : Sylow 2 N).toSubgroup
        rw [h2_card, hk] at hm; omega
      rwa [hidx] at h1
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hn2_dvd with hn1 | hn3
    · haveI : Subsingleton (Sylow 2 N) := Finite.card_le_one_iff_subsingleton.mp (by omega)
      let S : Sylow 2 N := default
      haveI : S.toSubgroup.Normal := Sylow.normal_of_subsingleton S
      have hq3 : Nat.card (N ⧸ S.toSubgroup) = 3 := by
        have hm := Subgroup.card_mul_index S.toSubgroup
        rw [h2_card S, hk, ← card_quotient_eq_index] at hm; omega
      haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      haveI : IsCyclic (N ⧸ S.toSubgroup) := isCyclic_of_prime_card hq3
      refine one_lt_card_ab_of_normal S.toSubgroup (by omega) ?_
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := N ⧸ S.toSubgroup)
      intro a b; obtain ⟨m, rfl⟩ := hg a; obtain ⟨n, rfl⟩ := hg b
      rw [← zpow_add, add_comm, zpow_add]
    · classical
      haveI : Fintype (Sylow 2 N) := Fintype.ofFinite _
      let φ : N →* Equiv.Perm (Sylow 2 N) := MulAction.toPermHom N (Sylow 2 N)
      have hcard3 : Fintype.card (Sylow 2 N) = 3 := by rw [← Nat.card_eq_fintype_card]; exact hn3
      haveI : Nontrivial (Sylow 2 N) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨P1, P2, hP⟩ := exists_pair_ne (Sylow 2 N)
      obtain ⟨x, hx⟩ := MulAction.exists_smul_eq N P1 P2
      by_cases hsign : Equiv.Perm.sign (φ x) = 1
      · -- `φ x` is an even permutation moving `P1`; if every `φ y` is even, use `A₃ ≅ C₃`.
        by_cases hall : ∀ y : N, Equiv.Perm.sign (φ y) = 1
        · have hmem : ∀ y, φ y ∈ alternatingGroup (Sylow 2 N) := fun y =>
            Equiv.Perm.mem_alternatingGroup.mpr (hall y)
          let φ' : N →* alternatingGroup (Sylow 2 N) := φ.codRestrict _ hmem
          have halt : Nat.card (alternatingGroup (Sylow 2 N)) = 3 := by
            have h := two_mul_card_alternatingGroup (α := Sylow 2 N)
            rw [Fintype.card_perm, hcard3] at h
            norm_num [Nat.factorial] at h
            rw [← Nat.card_eq_fintype_card] at h
            change Nat.card { x : Equiv.Perm (Sylow 2 N) // Equiv.Perm.sign x = 1 } = 3
            omega
          haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
          haveI : IsCyclic (alternatingGroup (Sylow 2 N)) := isCyclic_of_prime_card halt
          letI : CommGroup (alternatingGroup (Sylow 2 N)) := IsCyclic.commGroup
          refine one_lt_card_ab_of_hom φ' x ?_
          intro h1
          have h2 : (φ' x : Equiv.Perm (Sylow 2 N)) P1 = P1 := by rw [h1]; rfl
          have h3 : (φ' x : Equiv.Perm (Sylow 2 N)) P1 = P2 := hx
          exact hP (h2.symm.trans h3)
        · push Not at hall
          obtain ⟨y, hy⟩ := hall
          exact one_lt_card_ab_of_hom (Equiv.Perm.sign.comp φ) y hy
      · exact one_lt_card_ab_of_hom (Equiv.Perm.sign.comp φ) x hsign
  · -- 25
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact one_lt_card_ab_of_pgroup 5 (IsPGroup.of_card (show Nat.card N = 5 ^ 2 by omega)) (by omega)
  · -- 26 = 2 * 13
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    exact one_lt_card_ab_of_pq 2 13 (by norm_num) hk
  · -- 27
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    exact one_lt_card_ab_of_pgroup 3 (IsPGroup.of_card (show Nat.card N = 3 ^ 3 by omega)) (by omega)
  · -- 28 = 4 * 7: the Sylow `7`-subgroup is normal with quotient of order `4`.
    haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have h7_card : ∀ S : Sylow 7 N, Nat.card S.toSubgroup = 7 := by
      intro S
      have h := S.card_eq_multiplicity
      rw [hk] at h
      have hf : (28 : ℕ).factorization 7 = 1 := by
        rw [show (28 : ℕ) = 2 ^ 2 * 7 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
          Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
          Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 7 ∣ 2), smul_zero, zero_add,
          Nat.Prime.factorization_self (by norm_num)]
      simpa [hf] using h
    have hn7_dvd : Nat.card (Sylow 7 N) ∣ 4 := by
      have h1 := Sylow.card_dvd_index (default : Sylow 7 N)
      have hidx : (default : Sylow 7 N).toSubgroup.index = 4 := by
        have hm := Subgroup.card_mul_index (default : Sylow 7 N).toSubgroup
        rw [h7_card, hk] at hm; omega
      rwa [hidx] at h1
    have hn7_mod : Nat.card (Sylow 7 N) ≡ 1 [MOD 7] := card_sylow_modEq_one 7 N
    have hn7_1 : Nat.card (Sylow 7 N) = 1 := by
      have hle4 : Nat.card (Sylow 7 N) ≤ 4 := Nat.le_of_dvd (by norm_num) hn7_dvd
      have hpos : 0 < Nat.card (Sylow 7 N) := Nat.card_pos
      rw [Nat.ModEq] at hn7_mod
      interval_cases h : Nat.card (Sylow 7 N) <;> simp_all
    haveI : Subsingleton (Sylow 7 N) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    let S : Sylow 7 N := default
    haveI : S.toSubgroup.Normal := Sylow.normal_of_subsingleton S
    have hq4 : Nat.card (N ⧸ S.toSubgroup) = 4 := by
      have hm := Subgroup.card_mul_index S.toSubgroup
      rw [h7_card S, hk, ← card_quotient_eq_index] at hm; omega
    exact one_lt_card_ab_of_normal S.toSubgroup (by omega)
      (mul_comm_of_card_eq_prime_sq (p := 2) (by decide) (by simpa using hq4))
  · -- 29
    haveI : Fact (Nat.Prime 29) := ⟨by norm_num⟩
    exact one_lt_card_ab_of_pgroup 29 (IsPGroup.of_card (show Nat.card N = 29 ^ 1 by omega)) (by omega)

/-! ### Part 2: `T₉₆'' ≅ Q₈` -/

/-- The second derived subgroup `jkD2 ≤ TargetJ_K` is the quaternion group `glQ8 ≤ GL₂(𝔽₃)`. -/
noncomputable def jkD2EquivGlQ8 : jkD2 ≃* glQ8 :=
  MulEquiv.ofBijective (M := jkD2) (N := glQ8) (F := jkD2 →* glQ8)
    { toFun := fun x => ⟨x.1.1.g, jkD1_det (x := x.1) ⟨x.2.1, x.2.2.1⟩, x.2.2.2⟩
      map_one' := rfl
      map_mul' := fun x y => by
        obtain ⟨⟨⟨g1, u1, v1⟩, h1⟩, hu1, hv1, _⟩ := x
        obtain ⟨⟨⟨g2, u2, v2⟩, h2⟩, hu2, hv2, _⟩ := y
        dsimp only at hu1 hv1 hu2 hv2
        subst hu1 hv1 hu2 hv2
        apply Subtype.ext
        change g1 * g2 * 1 = g1 * g2
        exact mul_one _ }
    ⟨fun x y hxy => by
        obtain ⟨⟨⟨g1, u1, v1⟩, h1⟩, hu1, hv1, _⟩ := x
        obtain ⟨⟨⟨g2, u2, v2⟩, h2⟩, hu2, hv2, _⟩ := y
        dsimp only at hu1 hv1 hu2 hv2
        subst hu1 hv1 hu2 hv2
        have hg : g1 = g2 := congrArg Subtype.val hxy
        subst hg
        rfl,
     fun q => by
        obtain ⟨g, hdet, h4⟩ := q
        have hK : (⟨g, false, false⟩ : TargetJ) ∈ TargetJ_K := by
          show targetJParity ⟨g, false, false⟩ = 1
          simp [targetJParity, hdet]
        exact ⟨⟨⟨⟨g, false, false⟩, hK⟩, rfl, rfl, h4⟩, rfl⟩⟩

/-- `TargetG96'' ≅ Q₈`. -/
noncomputable def derivedSeriesTwoTargetG96EquivGlQ8 : derivedSeries TargetG96 2 ≃* glQ8 :=
  ((derivedSeries TargetG96 2).equivMapOfInjective targetG96EquivTargetJK.toMonoidHom
      targetG96EquivTargetJK.injective).trans
    ((MulEquiv.subgroupCongr (derivedSeries_map_equiv targetG96EquivTargetJK 2)).trans
      ((MulEquiv.subgroupCongr derivedSeries_TargetJ_K.2.1).trans jkD2EquivGlQ8))

lemma card_derivedSeries_one_TargetG96 : Nat.card (derivedSeries TargetG96 1) = 24 := by
  rw [card_derivedSeries_of_mulEquiv targetG96EquivTargetJK 1, derivedSeries_TargetJ_K.1, card_jkD1]

/-! ### Part 3: Maximality for `T × C₇` -/

set_option maxHeartbeats 1600000 in
/-- **Abstract maximality theorem.** Let `T` be a group of order `96` with `|T'| = 24` and
`T'' ≅ Q₈`. Let `π : G ↠ T × C₇` with `|ker π| ≤ 29`, such that `G_E = π⁻¹(1 × C₇)` has
abelianization of order dividing `7` and `G_{K₁} = π⁻¹(T' × 1)` has abelianization of order
dividing `3`. Then `π` is injective.

Proof sketch: otherwise pass to a quotient whose kernel `A` is a nontrivial abelian `p`-group.
If `p = 7`, `G_E` is a `7`-group of order `≥ 49` with cyclic abelianization: impossible. If
`p ≠ 7`, transfer shows that `C₇` acts on `A` without fixed points, so `|A| ≡ 1 (mod 7)`, so
`|A| ∈ {8, 29}`. If `|A| = 29`, `Aut(A)` is abelian, `A` is central in `G_{K₁}` and transfer
to `A` contradicts `|G_{K₁}^ab| ∣ 3`. If `|A| = 8`, the centralizer of the order-`7`
automorphism is `⟨σ⟩`, so `T` acts trivially, `A` is central, the preimage `U` of `T''` is a
central extension of `Q₈` with `|U'| ≤ 2`, and transfer `G_{K₁} → U^ab` is nontrivial on `A`. -/
theorem maximality_of_T96_C7 {T : Type*} [Group T] [Finite T]
    (hT : Nat.card T = 96) (hD : Nat.card (derivedSeries T 1) = 24)
    (eQ : derivedSeries T 2 ≃* glQ8)
    {G : Type*} [Group G] [Finite G]
    (π : G →* T × Multiplicative (ZMod 7)) (hπ : Function.Surjective π)
    (hN_le : Nat.card π.ker ≤ 29)
    (hGE : Nat.card (Abelianization (Subgroup.comap π ((⊥ : Subgroup T).prod ⊤))) ∣ 7)
    (hGK1 : Nat.card (Abelianization (Subgroup.comap π ((derivedSeries T 1).prod ⊥))) ∣ 3) :
    π.ker = ⊥ := by
  by_contra hne
  have hN_gt1 : 1 < Nat.card π.ker := (Subgroup.one_lt_card_iff_ne_bot π.ker).mpr hne
  refine reduce_to_abelian_pgroup π hπ (ab_nontrivial_of_card_le_29 hN_gt1 hN_le) ?_
  intro G'' _ _ π'' hπ'' p _ hAp_ab hAp_pgrp hAp_gt1 hAp_le hdvd
  classical
  let Ap := π''.ker
  letI : CommGroup Ap := { (inferInstance : Group Ap) with mul_comm := hAp_ab }
  obtain ⟨act, hact⟩ := exists_conj_action π'' hπ'' hAp_ab
  have hAp_le29 : Nat.card Ap ≤ 29 := hAp_le.trans hN_le
  have hAp_gt1' : 1 < Nat.card Ap := hAp_gt1
  have hGE'' := (hdvd ((⊥ : Subgroup T).prod ⊤)).trans hGE
  have hGK1'' := (hdvd ((derivedSeries T 1).prod ⊥)).trans hGK1
  have hC7 : Nat.card (Multiplicative (ZMod 7)) = 7 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  let GE := Subgroup.comap π'' ((⊥ : Subgroup T).prod ⊤)
  have hAp_le_GE : Ap ≤ GE := fun x hx => by
    show π'' x ∈ (⊥ : Subgroup T).prod ⊤
    rw [show π'' x = 1 from hx]; exact one_mem _
  have hGE_card : Nat.card GE = 7 * Nat.card Ap := by
    rw [card_comap_of_surjective π'' hπ'', card_subgroup_prod, Subgroup.card_bot, one_mul,
      Subgroup.card_top, hC7]
  by_cases hp7 : p = 7
  · -- `G_E''` is a `7`-group of order `7 |Ap| ≥ 49` with cyclic abelianization: impossible.
    subst hp7
    have hGE_7 : IsPGroup 7 GE := by
      obtain ⟨k, hk⟩ := hAp_pgrp.exists_card_eq
      exact IsPGroup.of_card (by rw [hGE_card, hk, ← pow_succ'])
    have := card_eq_prime_of_ab_dvd_prime 7 hGE_7 hGE'' (by rw [hGE_card]; omega)
    rw [hGE_card] at this
    omega
  -- From now on `p ≠ 7`.
  have hcop7 : Nat.Coprime (Nat.card Ap) 7 := by
    obtain ⟨k, hk⟩ := hAp_pgrp.exists_card_eq
    rw [hk]
    exact Nat.Coprime.pow_left k ((Nat.coprime_primes (Fact.out) (by norm_num)).mpr hp7)
  let σ : MulAut Ap := act (1, Multiplicative.ofAdd (1 : ZMod 7))
  have hσ_pow : ∀ k : ℕ, act (1, Multiplicative.ofAdd (k : ZMod 7)) = σ ^ k := by
    intro k
    rw [← map_pow]
    congr 1
    ext
    · simp
    · simp [← ofAdd_nsmul]
  have hσ7 : σ ^ 7 = 1 := by
    rw [← hσ_pow 7]
    have : ((7 : ℕ) : ZMod 7) = 0 := rfl
    rw [this, ofAdd_zero]
    exact map_one act
  have hfix_pow : ∀ (g : MulAut Ap) (b : Ap) (n : ℕ), g b = b → (g ^ n) b = b := by
    intro g b n hb
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, MulAut.mul_apply, hb, ih]
  have hσ_mod : ∀ k, σ ^ k = σ ^ (k % 7) := fun k => by
    conv_lhs => rw [← Nat.div_add_mod k 7, pow_add, pow_mul, hσ7, one_pow, one_mul]
  have hσ_gen : ∀ (m : ℕ) (b : Ap), 0 < m → m < 7 → (σ ^ m) b = b → σ b = b := by
    intro m b h0 h7 hb
    have h := hfix_pow (σ ^ m) b (m ^ 5) hb
    rw [← pow_mul, hσ_mod, show m * m ^ 5 % 7 = 1 by interval_cases m <;> norm_num, pow_one] at h
    exact h
  -- Elements of `Ap` fixed by `σ` are central in `G_E''`.
  have hfix_cent : ∀ a : Ap, σ a = a → ∀ x : GE, x.1 * a.1 = a.1 * x.1 := by
    intro a ha x
    have hx1 : (π'' x.1).1 = 1 := Subgroup.mem_bot.mp x.2.1
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (π'' x.1).2 = Multiplicative.ofAdd (k : ZMod 7) :=
      ⟨(Multiplicative.toAdd (π'' x.1).2).val, by rw [ZMod.natCast_zmod_val, ofAdd_toAdd]⟩
    have hπx : π'' x.1 = (1, Multiplicative.ofAdd (k : ZMod 7)) := Prod.ext hx1 hk
    have h := hact x.1 a
    rw [hπx, hσ_pow, hfix_pow σ a k ha] at h
    calc x.1 * a.1 = (x.1 * a.1 * x.1⁻¹) * x.1 := by group
      _ = a.1 * x.1 := by rw [← h]
  -- `σ` is fixed-point-free (transfer `G_E'' → Ap`, using `|G_E''^ab| ∣ 7`).
  have hfpf : ∀ a : Ap, σ a = a → a = 1 := by
    intro a ha
    let U := Ap.subgroupOf GE
    let φ : U →* Ap :=
      { toFun := fun u => ⟨u.1.1, u.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have hidx : U.index = 7 := index_subgroupOf_of_card hAp_le_GE 7 hGE_card
    have h := transfer_central_eq_one U φ 7 hGE'' hcop7 (by rw [hidx]; exact hcop7)
      ⟨a.1, hAp_le_GE a.2⟩ a.2 (fun x => Subtype.ext (hfix_cent a ha x))
    exact Subtype.ext (congrArg Subtype.val h)
  -- Hence `|Ap| ≡ 1 (mod 7)`.
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let H7 : Subgroup (MulAut Ap) := Subgroup.zpowers σ
  have hH7 : IsPGroup 7 H7 := by
    rcases (Nat.dvd_prime (by norm_num)).mp (orderOf_dvd_of_pow_eq_one hσ7) with h | h
    · exact IsPGroup.of_card (n := 0) (by rw [Nat.card_zpowers, h, pow_zero])
    · exact IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, h, pow_one])
  have hmod := hH7.card_modEq_card_fixedPoints Ap
  have hfixpts : Nat.card (MulAction.fixedPoints H7 Ap) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => ?_⟩, ⟨⟨1, fun h => smul_one h⟩⟩⟩
    have hx : x.1 = 1 := hfpf x.1 (x.2 ⟨σ, Subgroup.mem_zpowers σ⟩)
    have hy : y.1 = 1 := hfpf y.1 (y.2 ⟨σ, Subgroup.mem_zpowers σ⟩)
    exact Subtype.ext (hx.trans hy.symm)
  have hmod' : Nat.card Ap % 7 = 1 := by
    have := hmod; rw [hfixpts] at this; exact this
  have hcases : (Nat.card Ap = 8 ∧ p = 2) ∨ (Nat.card Ap = 29 ∧ p = 29) := by
    obtain ⟨k, hk⟩ := hAp_pgrp.exists_card_eq
    have hpd : ∀ q, q.Prime → q ∣ Nat.card Ap → q = p := fun q hq hqd => by
      rw [hk] at hqd; exact (Nat.prime_dvd_prime_iff_eq hq Fact.out).mp (hq.dvd_of_dvd_pow hqd)
    have h1 := hAp_gt1
    have h2 := hAp_le29
    obtain ⟨n, hn⟩ : ∃ n, Nat.card Ap = n := ⟨_, rfl⟩
    rw [hn] at hmod' hpd h1 h2 ⊢
    interval_cases n <;> try omega
    · exact Or.inl ⟨rfl, (hpd 2 (by norm_num) (by norm_num)).symm⟩
    · have h3 := hpd 3 (by norm_num) (by norm_num)
      have h5 := hpd 5 (by norm_num) (by norm_num)
      omega
    · have h3 := hpd 2 (by norm_num) (by norm_num)
      have h5 := hpd 11 (by norm_num) (by norm_num)
      omega
    · exact Or.inr ⟨rfl, (hpd 29 (by norm_num) (by norm_num)).symm⟩
  rcases hcases with ⟨hcard8, rfl⟩ | ⟨hcard29, rfl⟩
  · -- `|Ap| = 8`: `T` acts trivially on `Ap`.
    have hT_triv : ∀ t : T, act (t, 1) = 1 := by
      intro t
      let τ := act (t, 1)
      have hτσ : Commute τ σ := by
        show act (t, 1) * act (1, Multiplicative.ofAdd 1) = act (1, Multiplicative.ofAdd 1) * act (t, 1)
        rw [← map_mul, ← map_mul]
        congr 1
        ext <;> simp
      haveI : Nontrivial Ap := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨a0, ha0⟩ := exists_ne (1 : Ap)
      have hne : ∀ i j : ℕ, i < j → j < 7 → (σ ^ i) a0 ≠ (σ ^ j) a0 := by
        intro i j hij hj heq
        have hb1 : (σ ^ i) a0 ≠ 1 := fun h => ha0 ((σ ^ i).map_eq_one_iff.mp h)
        have hfixb : (σ ^ (j - i)) ((σ ^ i) a0) = (σ ^ i) a0 := by
          rw [← MulAut.mul_apply, pow_sub_mul_pow σ hij.le]; exact heq.symm
        exact hb1 (hfpf _ (hσ_gen (j - i) _ (by omega) (by omega) hfixb))
      let f : Option (Fin 7) → Ap := fun o => match o with
        | none => 1
        | some j => (σ ^ (j : ℕ)) a0
      have hf_inj : Function.Injective f := by
        intro o1 o2 h
        match o1, o2 with
        | none, none => rfl
        | none, some j => exact absurd h.symm (fun h' => ha0 ((σ ^ (j : ℕ)).map_eq_one_iff.mp h'))
        | some i, none => exact absurd h (fun h' => ha0 ((σ ^ (i : ℕ)).map_eq_one_iff.mp h'))
        | some i, some j =>
          by_contra hij
          have hij' : (i : ℕ) ≠ j := fun h' => hij (congrArg some (Fin.ext h'))
          rcases lt_or_gt_of_ne hij' with hlt | hlt
          · exact hne i j hlt j.2 h
          · exact hne j i hlt i.2 h.symm
      have hf_bij : Function.Bijective f := hf_inj.bijective_of_nat_card_le (by
        rw [hcard8, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin])
      have hsurj : ∀ b : Ap, b ≠ 1 → ∃ j : ℕ, (σ ^ j) a0 = b := by
        intro b hb
        obtain ⟨o, ho⟩ := hf_bij.2 b
        match o, ho with
        | none, ho => exact absurd ho.symm hb
        | some j, ho => exact ⟨j, ho⟩
      obtain ⟨k, hk⟩ := hsurj (τ a0) (fun h => ha0 (τ.map_eq_one_iff.mp h))
      have hτ_eq : τ = σ ^ k := by
        apply MulEquiv.ext; intro b
        by_cases hb : b = 1
        · rw [hb, map_one, map_one]
        · obtain ⟨j, rfl⟩ := hsurj b hb
          calc τ ((σ ^ j) a0) = (τ * σ ^ j) a0 := rfl
            _ = (σ ^ j * τ) a0 := by rw [(hτσ.pow_right j).eq]
            _ = (σ ^ j) ((σ ^ k) a0) := by rw [MulAut.mul_apply, ← hk]
            _ = (σ ^ (j + k)) a0 := by rw [pow_add]; rfl
            _ = (σ ^ k) ((σ ^ j) a0) := by rw [add_comm, pow_add]; rfl
      have hτ7 : τ ^ 7 = 1 := by rw [hτ_eq, ← pow_mul, mul_comm, pow_mul, hσ7, one_pow]
      have hτ96 : τ ^ 96 = 1 := by
        show act (t, 1) ^ 96 = 1
        rw [← map_pow]
        have : ((t, 1) : T × Multiplicative (ZMod 7)) ^ 96 = 1 := by
          ext
          · simp only [Prod.pow_fst, Prod.fst_one]; rw [← hT]; exact pow_natCard_eq_one t
          · simp
        rw [this, map_one]
      have hord : orderOf τ ∣ 1 := by
        have := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hτ7) (orderOf_dvd_of_pow_eq_one hτ96)
        simpa using this
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord)
    -- So `Ap` is central in `π''⁻¹(T × 1)`.
    have hcentT : ∀ x : G'', (π'' x).2 = 1 → ∀ a : Ap, x * a.1 = a.1 * x := by
      intro x hx a
      have h := hact x a
      have hπx : π'' x = ((π'' x).1, 1) := Prod.ext rfl hx
      rw [hπx, hT_triv] at h
      change a.1 = x * a.1 * x⁻¹ at h
      calc x * a.1 = (x * a.1 * x⁻¹) * x := by group
        _ = a.1 * x := by rw [← h]
    let Q := derivedSeries T 2
    have hQ8 : Nat.card Q = 8 := by rw [Nat.card_congr eQ.toEquiv, card_glQ8]
    have hQD : Q ≤ derivedSeries T 1 := by
      show ⁅derivedSeries T 1, derivedSeries T 1⁆ ≤ derivedSeries T 1
      exact Subgroup.commutator_le_left _ _
    let U' := Subgroup.comap π'' (Q.prod ⊥)
    let J := Subgroup.comap π'' ((derivedSeries T 1).prod ⊥)
    have hU'J : U' ≤ J := fun x hx => ⟨hQD hx.1, hx.2⟩
    have hAp_le_U' : Ap ≤ U' := fun x hx => by
      show π'' x ∈ Q.prod ⊥
      rw [show π'' x = 1 from hx]; exact one_mem _
    have hU'_card : Nat.card U' = 8 * 8 := by
      rw [card_comap_of_surjective π'' hπ'', card_subgroup_prod, Subgroup.card_bot, mul_one, hQ8,
        hcard8]
    have hJ_card : Nat.card J = 3 * Nat.card U' := by
      rw [card_comap_of_surjective π'' hπ'', card_subgroup_prod, Subgroup.card_bot, mul_one, hD,
        hU'_card, hcard8]
    -- `U' / Ap ≅ Q₈` with `Ap` central, so `|[U', U']| ≤ 2`.
    let A' : Subgroup U' := Ap.subgroupOf U'
    haveI : A'.Normal := Subgroup.Normal.subgroupOf inferInstance U'
    have hA'_cent : ∀ a ∈ A', ∀ u : U', a * u = u * a := by
      intro a ha u
      apply Subtype.ext
      exact (hcentT u.1 (Subgroup.mem_bot.mp u.2.2) ⟨a.1, ha⟩).symm
    let res : U' →* Q :=
      { toFun := fun x => ⟨(π'' x.1).1, x.2.1⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun x y => Subtype.ext (by simp) }
    have hres_surj : Function.Surjective res := by
      rintro ⟨q, hq⟩
      obtain ⟨g, hg⟩ := hπ'' (q, 1)
      refine ⟨⟨g, ?_⟩, Subtype.ext ?_⟩
      · show π'' g ∈ Q.prod ⊥
        rw [hg]; exact ⟨hq, one_mem _⟩
      · show (π'' g).1 = q
        rw [hg]
    have hres_ker : A' = res.ker := by
      ext x
      constructor
      · intro hx
        apply Subtype.ext
        show (π'' x.1).1 = 1
        rw [show π'' x.1 = 1 from hx]; rfl
      · intro hx
        have h1 : (π'' x.1).1 = 1 := congrArg Subtype.val hx
        have h2 : (π'' x.1).2 = 1 := Subgroup.mem_bot.mp x.2.2
        show π'' x.1 = 1
        exact Prod.ext h1 h2
    let eQ8 : (U' ⧸ A') ≃* glQ8 :=
      (QuotientGroup.quotientMulEquivOfEq hres_ker).trans
        ((QuotientGroup.quotientKerEquivOfSurjective res hres_surj).trans eQ)
    have hcomm2 : Nat.card (commutator U') ≤ 2 := card_commutator_le_two_of_central_Q8 A' hA'_cent eQ8
    obtain ⟨a, ha⟩ : ∃ a : Ap, (⟨a.1, hAp_le_U' a.2⟩ : U') ∉ commutator U' := by
      by_contra hall
      push Not at hall
      have hinj : Function.Injective
          (fun a : Ap => (⟨⟨a.1, hAp_le_U' a.2⟩, hall a⟩ : commutator U')) := by
        intro a b h; exact Subtype.ext (congrArg (fun z : commutator U' => z.1.1) h)
      have := Nat.card_le_card_of_injective _ hinj
      omega
    -- Transfer `G_{K₁}'' → U'^ab` is nontrivial on the central element `a`.
    let U := U'.subgroupOf J
    let φ : U →* Abelianization U' :=
      Abelianization.of.comp (Subgroup.subgroupOfEquivOfLe hU'J).toMonoidHom
    have hidx : U.index = 3 := index_subgroupOf_of_card hU'J 3 hJ_card
    have hab64 : Nat.card (Abelianization U') ∣ 64 := by
      have := Subgroup.card_quotient_dvd_card (commutator U')
      rw [hU'_card] at this; exact this
    have hcop : Nat.Coprime (Nat.card (Abelianization U')) 3 :=
      Nat.Coprime.coprime_dvd_left hab64 (by norm_num)
    have h := transfer_central_eq_one U φ 3 hGK1'' hcop (by rw [hidx]; exact hcop)
      ⟨a.1, hU'J (hAp_le_U' a.2)⟩ (hAp_le_U' a.2)
      (fun x => Subtype.ext (hcentT x.1 (Subgroup.mem_bot.mp x.2.2) a))
    have h' : Abelianization.of (⟨a.1, hAp_le_U' a.2⟩ : U') = 1 := h
    exact ha ((mk_eq_one_iff _).mp h')
  · -- `|Ap| = 29`: `Aut(Ap)` is abelian, so `T'` acts trivially and `Ap` is central in `G_{K₁}''`.
    haveI : IsCyclic Ap := isCyclic_of_prime_card hcard29
    have hAut_comm : ∀ f g : MulAut Ap, f * g = g * f := by
      intro f g
      apply MulEquiv.ext; intro x
      obtain ⟨m, hm⟩ := MonoidHom.map_cyclic f.toMonoidHom
      obtain ⟨n, hn⟩ := MonoidHom.map_cyclic g.toMonoidHom
      have hf : ∀ y, f y = y ^ m := fun y => hm y
      have hg : ∀ y, g y = y ^ n := fun y => hn y
      calc (f * g) x = f (g x) := rfl
        _ = (x ^ n) ^ m := by rw [hf, hg]
        _ = (x ^ m) ^ n := by rw [← zpow_mul, ← zpow_mul, mul_comm]
        _ = g (f x) := by rw [hf, hg]
        _ = (g * f) x := rfl
    letI : CommGroup (MulAut Ap) := { (inferInstance : Group (MulAut Ap)) with mul_comm := hAut_comm }
    have hD_triv : ∀ t ∈ derivedSeries T 1, act (t, 1) = 1 := by
      intro t ht
      rw [derivedSeries_one] at ht
      exact Abelianization.commutator_subset_ker (act.comp (MonoidHom.inl T (Multiplicative (ZMod 7)))) ht
    let J := Subgroup.comap π'' ((derivedSeries T 1).prod ⊥)
    have hAp_le_J : Ap ≤ J := fun x hx => by
      show π'' x ∈ (derivedSeries T 1).prod ⊥
      rw [show π'' x = 1 from hx]; exact one_mem _
    have hJ_card : Nat.card J = 24 * Nat.card Ap := by
      rw [card_comap_of_surjective π'' hπ'', card_subgroup_prod, Subgroup.card_bot, mul_one, hD]
    have hcentJ : ∀ (x : J) (a : Ap), x.1 * a.1 = a.1 * x.1 := by
      intro x a
      have hx : π'' x.1 = ((π'' x.1).1, 1) := Prod.ext rfl (Subgroup.mem_bot.mp x.2.2)
      have h := hact x.1 a
      rw [hx, hD_triv _ x.2.1] at h
      change a.1 = x.1 * a.1 * x.1⁻¹ at h
      calc x.1 * a.1 = (x.1 * a.1 * x.1⁻¹) * x.1 := by group
        _ = a.1 * x.1 := by rw [← h]
    haveI : Nontrivial Ap := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, ha⟩ := exists_ne (1 : Ap)
    let U := Ap.subgroupOf J
    let φ : U →* Ap :=
      { toFun := fun u => ⟨u.1.1, u.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have hidx : U.index = 24 := index_subgroupOf_of_card hAp_le_J 24 hJ_card
    have h := transfer_central_eq_one U φ 3 hGK1'' (by rw [hcard29]; norm_num)
      (by rw [hidx, hcard29]; norm_num) ⟨a.1, hAp_le_J a.2⟩ a.2
      (fun x => Subtype.ext (hcentJ x a))
    exact ha (Subtype.ext (congrArg Subtype.val h))

/-! ### Part 4: The target `T₉₆ × C₇` for `d_K ∈ {-1311, -1364}` -/

/-- The model `T₉₆ × C₇` of `Gal(E · H / K)` for `d_K = -1311, -1364`. -/
abbrev TargetG672 := TargetG96 × Multiplicative (ZMod 7)

lemma card_TargetG672 : Nat.card TargetG672 = 672 := by
  rw [Nat.card_prod, card_TargetG96, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
    ZMod.card]

/-- GRH degree cap for `d_K = -1311`: `[K_ur : ℚ] < 24192 = 18 · 1344` gives `|N| ≤ 17`. -/
theorem cap1311 (n : ℕ) (h : 1344 * n < 24192) : n ≤ 17 := by omega

/-- GRH degree cap for `d_K = -1364`: `[K_ur : ℚ] < 40320 = 30 · 1344` gives `|N| ≤ 29`. -/
theorem cap1364 (n : ℕ) (h : 1344 * n < 40320) : n ≤ 29 := by omega

/-- **Main maximality theorem for `d_K = -1311` and `d_K = -1364`**: if
`G / N ≃* T₉₆ × C₇` with `|N| ≤ 29`, `|G_E^ab| = 7` and `|G_{K₁}^ab| = 3`, then `|N| = 1`
and `G ≃* T₉₆ × C₇`. -/
theorem yamamura1311_maximality {G : Type*} [Group G] [Finite G]
    (π : G →* TargetG672) (hπ : Function.Surjective π)
    (hN_le : Nat.card π.ker ≤ 29)
    (hGE : Nat.card (Abelianization (Subgroup.comap π ((⊥ : Subgroup TargetG96).prod ⊤))) = 7)
    (hGK1 : Nat.card (Abelianization
      (Subgroup.comap π ((derivedSeries TargetG96 1).prod ⊥))) = 3) :
    Nat.card π.ker = 1 ∧ Nonempty (G ≃* TargetG672) := by
  haveI : Finite TargetG96 := Nat.finite_of_card_ne_zero (by rw [card_TargetG96]; norm_num)
  have hker := maximality_of_T96_C7 card_TargetG96 card_derivedSeries_one_TargetG96
    derivedSeriesTwoTargetG96EquivGlQ8 π hπ hN_le (dvd_of_eq hGE) (dvd_of_eq hGK1)
  exact ⟨by rw [hker, Subgroup.card_bot],
    ⟨MulEquiv.ofBijective π ⟨(MonoidHom.ker_eq_bot_iff π).mp hker, hπ⟩⟩⟩

/-- The derived series of `TargetG672` has exact orders `672, 24, 8, 2, 1`. -/
theorem derivedSeries_card_TargetG672 :
    Nat.card (derivedSeries TargetG672 0) = 672 ∧
    Nat.card (derivedSeries TargetG672 1) = 24 ∧
    Nat.card (derivedSeries TargetG672 2) = 8 ∧
    Nat.card (derivedSeries TargetG672 3) = 2 ∧
    Nat.card (derivedSeries TargetG672 4) = 1 := by
  have ⟨h1, h2, h3, h4⟩ := derivedSeries_TargetJ_K
  have h0 : Nat.card (derivedSeries TargetG672 0) = 672 := by
    rw [derivedSeries_zero, Nat.card_congr (Subgroup.topEquiv (G := TargetG672)).toEquiv,
      card_TargetG672]
  have heq : ∀ n : ℕ, Nat.card (derivedSeries TargetG672 (n + 1)) =
      Nat.card (derivedSeries TargetJ_K (n + 1)) := fun n => by
    rw [card_derivedSeries_prod_comm (G₁ := TargetG96) (G₂ := Multiplicative (ZMod 7)) n,
      card_derivedSeries_of_mulEquiv targetG96EquivTargetJK (n + 1)]
  refine ⟨h0, ?_, ?_, ?_, ?_⟩
  · rw [heq 0, h1, card_jkD1]
  · rw [heq 1, h2, card_jkD2]
  · rw [heq 2, h3, card_jkD3]
  · rw [heq 3, h4, Subgroup.card_bot]

/-- Any group isomorphic to `TargetG672` has exact derived length `4`
(`G^(3) ≠ ⊥`, `G^(4) = ⊥`) and derived series orders `672, 24, 8, 2, 1`. -/
theorem yamamura1311_derived_length_four {G : Type*} [Group G]
    (e : G ≃* TargetG672) :
    derivedSeries G 3 ≠ ⊥ ∧ derivedSeries G 4 = ⊥ ∧
    Nat.card (derivedSeries G 0) = 672 ∧
    Nat.card (derivedSeries G 1) = 24 ∧
    Nat.card (derivedSeries G 2) = 8 ∧
    Nat.card (derivedSeries G 3) = 2 ∧
    Nat.card (derivedSeries G 4) = 1 := by
  have ⟨h0, h1, h2, h3, h4⟩ := derivedSeries_card_TargetG672
  have hc0 : Nat.card (derivedSeries G 0) = 672 :=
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

/-- A group of derived length at most `3` has no surjection onto `T₉₆ × C₇`
(unconditional lower bound "tower length ≥ 4" for `d_K = -1311, -1364`). -/
theorem no_surjection_TargetG672 {Γ : Type*} [Group Γ] (hΓ : derivedSeries Γ 3 = ⊥)
    (f : Γ →* TargetG672) : ¬ Function.Surjective f := by
  intro hf
  have h3 : derivedSeries TargetG672 3 ≠ ⊥ := by
    intro hbot
    have hc := derivedSeries_card_TargetG672.2.2.2.1
    rw [hbot, Subgroup.card_bot] at hc
    omega
  apply h3
  rw [← map_derivedSeries_eq hf 3, hΓ, Subgroup.map_bot]

end Yamamura1311
