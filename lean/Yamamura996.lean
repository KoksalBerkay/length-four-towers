import Yamamura996Target
import Yamamura996Degree
import Yamamura996Group

/-!
# Yamamura's discriminant `-996` maximal unramified extension

Umbrella module re-exporting:
- `Yamamura996Target`: concrete models `TargetJ` (order 192),
  `TargetG96 := (SL₂(𝔽₃) ⋊ Q₈) / ⟨(-I, -1)⟩` (order 96),
  `TargetG288 := TargetG96 × C₃` (order 288), and `TargetG96 ≃* TargetJ_K`.
- `Yamamura996Degree`: `yamamura996_degree`, proving `|N| = 2` and `|G| = 288`
  from `|N| ≤ 8` (Dedekind GRH cap), `|Cl(F)| = 6`, and `|Cl(K₁)| ∣ 3`.
- `Yamamura996Group`: `yamamura996_group` and `yamamura996_galois_group`,
  identifying `Gal(E/ℚ) ≃* TargetJ`, `Gal(E/K) ≃* TargetG96`, and
  `Gal(K_ur/K) ≃* TargetG288` from local inertia/Frobenius/conjugation data
  at `83, 3, 2, ∞`.
-/
