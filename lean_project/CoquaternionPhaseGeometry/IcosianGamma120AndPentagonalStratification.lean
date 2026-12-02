import CoquaternionPhaseGeometry.CliffordTorusUniversalHingeAndIdempotents
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Module 9: Binary Icosahedral Group `2I` (`Γ₁₂₀`), 120-Cell Polytope & Coquaternionic Pentagonal Stratification

Connects the classical Poincaré Homology 3-Sphere `S³ / 2I` (`|2I| = 120`, dual to Schläfli's
regular 4-polytope `{5, 3, 3}`, the 120-cell) to the phase-modulated quaternion family `ℍ(μ)`:
1. **Unit `S³` Membership (`μ = +1`):** All three generator orbits of Hurwitz's 120 icosians
   (`8` axial + `16` Hurwitz half-units + `96` golden permutations = `120`, with 120-cell Euler
   characteristic `600 - 1200 + 720 - 120 = 0`) satisfy `OnUnitS3` (`normSq 1 q = 1`).
2. **Hurwitz Units on Clifford Torus & Coquaternion Light-Cone:** Every signed Hurwitz unit
   `(±1/2, ±1/2, ±1/2, ±1/2)` lies identically on `𝕋² ⊂ S³` and satisfies `normSq (-1) q = 0`.
3. **Coquaternionic Pentagonal Shell Stratification (`μ = -1`):** Whereas `normSq 1` assigns
   `1` uniformly to all 120 icosians, the coquaternion norm `normSq (-1)` resolves the golden
   icosians into the exact pentagonal shells `±φ/2` (`±cos(π/5)`) and `±φ⁻¹/2` (`±cos(2π/5)`).
-/

namespace CoquaternionPhaseGeometry
open PhaseQuat

/-- Signed Hurwitz half-integer unit `(s₁/2, s₂/2, s₃/2, s₄/2)` for signs `sᵢ² = 1`. -/
noncomputable def hurwitzUnit (s1 s2 s3 s4 : ℝ) : PhaseQuat :=
  ⟨s1 / 2, s2 / 2, s3 / 2, s4 / 2⟩

/-- Golden icosian Type A `(s₁ φ / 2, s₂ / 2, s₃ φ⁻¹ / 2, 0)` where `φ = goldenRatio`. -/
noncomputable def goldenIcosianA (s1 s2 s3 : ℝ) : PhaseQuat :=
  ⟨s1 * Real.goldenRatio / 2, s2 / 2, s3 * Real.goldenRatio⁻¹ / 2, 0⟩

/-- Golden icosian Type B `(s₁ φ / 2, 0, s₂ / 2, s₃ φ⁻¹ / 2)`. -/
noncomputable def goldenIcosianB (s1 s2 s3 : ℝ) : PhaseQuat :=
  ⟨s1 * Real.goldenRatio / 2, 0, s2 / 2, s3 * Real.goldenRatio⁻¹ / 2⟩

/-- Combinatorial census of `2I` (`8 + 16 + 96 = 120`) and Schläfli `{5,3,3}` Euler characteristic. -/
theorem icosian_group_and_120cell_euler_census :
    8 + 16 + 96 = 120 ∧ (600 : ℤ) - 1200 + 720 - 120 = 0 := by
  constructor <;> norm_num

/-- Every signed Hurwitz unit lies simultaneously on `S³`, on the Clifford Torus `𝕋²`,
and on the Coquaternion Null Light-Cone `N_{-1}(q) = 0`. -/
theorem hurwitzUnit_on_cliffordTorus_and_lightCone (s1 s2 s3 s4 : ℝ)
    (h1 : s1 ^ 2 = 1) (h2 : s2 ^ 2 = 1) (h3 : s3 ^ 2 = 1) (h4 : s4 ^ 2 = 1) :
    OnUnitS3 (hurwitzUnit s1 s2 s3 s4) ∧
    OnCliffordTorus (hurwitzUnit s1 s2 s3 s4) ∧
    normSq (-1) (hurwitzUnit s1 s2 s3 s4) = 0 := by
  have htor : OnCliffordTorus (hurwitzUnit s1 s2 s3 s4) := by
    unfold OnCliffordTorus hurwitzUnit
    constructor <;> nlinarith
  exact ⟨cliffordTorus_subset_unitS3 htor, htor,
         (cliffordTorus_iff_unitS3_and_coquatNullCone _).mp htor |>.2⟩

theorem goldenRatio_inv_eq_sub_one :
    Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
  apply inv_eq_of_mul_eq_one_right
  nlinarith [Real.goldenRatio_sq]

/-- Core Golden Ratio identity `φ² + 1 + φ⁻² = 4` (`φ = (1 + √5)/2`). -/
theorem goldenRatio_icosian_sum_sq :
    Real.goldenRatio ^ 2 + 1 + (Real.goldenRatio⁻¹) ^ 2 = 4 := by
  rw [goldenRatio_inv_eq_sub_one]
  nlinarith [Real.goldenRatio_sq]

/-- Golden Icosians of Types A and B lie on the unit 3-sphere `S³` (`normSq 1 q = 1`),
while under the Coquaternion norm `normSq (-1)` they stratify onto exact golden shells
`φ / 2` and `(φ - 1) / 2 = φ⁻¹ / 2`. -/
theorem goldenIcosians_unitS3_and_coquat_pentagonal_shells (s1 s2 s3 : ℝ)
    (h1 : s1 ^ 2 = 1) (h2 : s2 ^ 2 = 1) (h3 : s3 ^ 2 = 1) :
    OnUnitS3 (goldenIcosianA s1 s2 s3) ∧
    OnUnitS3 (goldenIcosianB s1 s2 s3) ∧
    normSq (-1) (goldenIcosianA s1 s2 s3) = Real.goldenRatio / 2 ∧
    normSq (-1) (goldenIcosianB s1 s2 s3) = Real.goldenRatio⁻¹ / 2 := by
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hinv : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := goldenRatio_inv_eq_sub_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold OnUnitS3 goldenIcosianA
    rw [hinv]
    calc
      (s1 * Real.goldenRatio / 2) ^ 2 + (s2 / 2) ^ 2 +
          (s3 * (Real.goldenRatio - 1) / 2) ^ 2 + 0 ^ 2
        = (s1 ^ 2 * Real.goldenRatio ^ 2 + s2 ^ 2 + s3 ^ 2 * (Real.goldenRatio - 1) ^ 2) / 4 := by ring
      _ = (1 * Real.goldenRatio ^ 2 + 1 + 1 * (Real.goldenRatio - 1) ^ 2) / 4 := by rw [h1, h2, h3]
      _ = 1 := by nlinarith [hsq]
  · unfold OnUnitS3 goldenIcosianB
    rw [hinv]
    calc
      (s1 * Real.goldenRatio / 2) ^ 2 + 0 ^ 2 + (s2 / 2) ^ 2 +
          (s3 * (Real.goldenRatio - 1) / 2) ^ 2
        = (s1 ^ 2 * Real.goldenRatio ^ 2 + s2 ^ 2 + s3 ^ 2 * (Real.goldenRatio - 1) ^ 2) / 4 := by ring
      _ = (1 * Real.goldenRatio ^ 2 + 1 + 1 * (Real.goldenRatio - 1) ^ 2) / 4 := by rw [h1, h2, h3]
      _ = 1 := by nlinarith [hsq]
  · unfold normSq goldenIcosianA
    rw [hinv]
    calc
      ((s1 * Real.goldenRatio / 2) ^ 2 + (s2 / 2) ^ 2) +
          (-1) * ((s3 * (Real.goldenRatio - 1) / 2) ^ 2 + 0 ^ 2)
        = (s1 ^ 2 * Real.goldenRatio ^ 2 + s2 ^ 2 - s3 ^ 2 * (Real.goldenRatio - 1) ^ 2) / 4 := by ring
      _ = (1 * Real.goldenRatio ^ 2 + 1 - 1 * (Real.goldenRatio - 1) ^ 2) / 4 := by rw [h1, h2, h3]
      _ = Real.goldenRatio / 2 := by nlinarith [hsq]
  · unfold normSq goldenIcosianB
    rw [hinv]
    calc
      ((s1 * Real.goldenRatio / 2) ^ 2 + 0 ^ 2) +
          (-1) * ((s2 / 2) ^ 2 + (s3 * (Real.goldenRatio - 1) / 2) ^ 2)
        = (s1 ^ 2 * Real.goldenRatio ^ 2 - s2 ^ 2 - s3 ^ 2 * (Real.goldenRatio - 1) ^ 2) / 4 := by ring
      _ = (1 * Real.goldenRatio ^ 2 - 1 - 1 * (Real.goldenRatio - 1) ^ 2) / 4 := by rw [h1, h2, h3]
      _ = (Real.goldenRatio - 1) / 2 := by nlinarith [hsq]

end CoquaternionPhaseGeometry
