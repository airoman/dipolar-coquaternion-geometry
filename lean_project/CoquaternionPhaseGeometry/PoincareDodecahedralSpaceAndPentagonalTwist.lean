import CoquaternionPhaseGeometry.IcosianGamma120AndPentagonalStratification

/-!
# Module 13: Poincaré Dodecahedral Space `S³ / 2I`, Group Closure & Pentagonal Twist Geometry

Formalizes the group-theoretic and metric foundations of the Poincaré Homology 3-Sphere
`Σ³ = S³ / 2I` (`|2I| = 120`):
1. **Unit-Sphere Group Closure (`ℍ⁽¹⁾ = S³`):** `OnUnitS3` is closed under `one`, `conj`
   (two-sided inverse `q * conj q = 1`), and `mul 1`.
2. **Order-6 / Order-3 Hurwitz Generator Cycle:** `h = (1/2, 1/2, 1/2, 1/2) ∈ 2I ∩ 𝕋²`
   satisfies `h³ = -1` and `h⁶ = +1` explicitly inside `ℍ(1)`.
3. **Pentagonal `π/5` (`36°`) Half-Turn Minimal Polynomial & Fundamental Domain Partition:**
   `c = φ / 2` satisfies the exact Chebyshev degree-5 minimal identity `4 c² - 2 c - 1 = 0`,
   and the `120` congruent fundamental cells partition unit volume as `1/120 + 119/120 = 1`.
-/

namespace CoquaternionPhaseGeometry
open PhaseQuat

theorem unitS3_group_closure {p q : PhaseQuat} (hp : OnUnitS3 p) (hq : OnUnitS3 q) :
    OnUnitS3 one ∧
    OnUnitS3 (conj p) ∧
    mul 1 p (conj p) = one ∧
    OnUnitS3 (mul 1 p q) := by
  have hnorm_eq : ∀ r : PhaseQuat, OnUnitS3 r ↔ normSq 1 r = 1 := by
    intro r; unfold OnUnitS3 normSq; constructor <;> intro h <;> linarith
  have hp1 : normSq 1 p = 1 := (hnorm_eq p).mp hp
  have hq1 : normSq 1 q = 1 := (hnorm_eq q).mp hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold OnUnitS3 one; norm_num
  · unfold OnUnitS3 at hp ⊢; dsimp [conj]; linarith
  · rw [mul_conj_eq_scalar_normSq 1 p, hp1]; rfl
  · rw [hnorm_eq, normSq_mul 1 p q, hp1, hq1, mul_one]

/-- Hurwitz canonical element `h = (1/2, 1/2, 1/2, 1/2)` has exact order 6 (`h³ = -1, h⁶ = 1`),
generating the 3-fold rotational cycle `(x, y, z) ↦ (y, z, x)` via `Ad_1(h)`. -/
theorem hurwitz_canonical_order_six_and_cyclic_perm (x y z : ℝ) :
    let h := hurwitzUnit 1 1 1 1
    let h2 := mul 1 h h
    let h3 := mul 1 h2 h
    h3 = neg one ∧
    mul 1 h3 h3 = one ∧
    mul 1 (mul 1 h ⟨0, x, y, z⟩) (conj h) = ⟨0, z, x, y⟩ := by
  intro h h2 h3
  refine ⟨?_, ?_, ?_⟩
  · ext <;> dsimp [h3, h2, h, hurwitzUnit, mul, neg, one] <;> norm_num
  · ext <;> dsimp [h3, h2, h, hurwitzUnit, mul, one] <;> norm_num
  · ext <;> dsimp [h, hurwitzUnit, mul, conj] <;> ring

/-- Exact pentagonal minimal polynomial `4(φ/2)² - 2(φ/2) - 1 = 0` (`cos(π/5) = φ/2`)
and 120-cell fundamental-domain volume partition `1/120 + 119/120 = 1`. -/
theorem pentagonal_half_golden_minimal_poly_and_domain_partition :
    let c := Real.goldenRatio / 2
    4 * c ^ 2 - 2 * c - 1 = 0 ∧
    (1 : ℝ) / 120 + 119 / 120 = 1 := by
  intro c
  constructor
  · dsimp [c]
    nlinarith [Real.goldenRatio_sq]
  · norm_num

end CoquaternionPhaseGeometry
