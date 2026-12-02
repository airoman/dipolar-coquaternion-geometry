import CoquaternionPhaseGeometry.PhaseModulatedQuaternionAlgebra

/-!
# Module 6: Dynamic Phase Gearshift (`k` Controlled by `i`-Phase) & Light-Cone Regularizer

1. **Dynamic Complex-Phasor Regime Switching (`controlModulus`):**
   Given any non-zero control phasor `z = u + i v ∈ ℂ \ {0}`, the algebraic modulus
   `μ_ctrl(u, v) = (u² - v²) / (u² + v²) ∈ [-1, 1]` (`= cos 2α` for `z = r e^{iα}`)
   switches `k² = -μ_ctrl(u, v)` continuously without discrete branches:
   - Pure real (`v = 0, u ≠ 0`): `μ = +1 ⟹ k² = -1` (Hamilton `S³` compact confinement)
   - Balanced `45°` (`|u| = |v| ≠ 0`): `μ = 0 ⟹ k² = 0` (Galilean / Horocyclic zero-Jerk glide)
   - Pure imaginary (`u = 0, v ≠ 0`): `μ = -1 ⟹ k² = +1` (Coquaternion `AdS₃` hyperbolic boost)
2. **Branchless Dipolar Light-Cone Regularizer (`dipolarPhaseQuatInv`):**
   Resolves the entire 3D Null Light-Cone `N_μ(q) = 0` in `ℍ(μ)` via
   `inv_{μ,ε}(q) = (N_μ(q) / (N_μ(q)² + ε²)) · conj(q)` (`0 NaN`, sharp bound `1/(2ε)`,
   exact Tikhonov light-cone conservation).
-/

namespace CoquaternionPhaseGeometry
open PhaseQuat

/-- Rational phase-control modulus `μ_ctrl(u, v) = (u² - v²) / (u² + v²)`. -/
noncomputable def controlModulus (u v : ℝ) : ℝ :=
  (u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2)

theorem controlModulus_bounds (u v : ℝ) :
    -1 ≤ controlModulus u v ∧ controlModulus u v ≤ 1 := by
  unfold controlModulus
  by_cases h0 : u ^ 2 + v ^ 2 = 0
  · rw [h0, div_zero]
    constructor <;> norm_num
  · have hpos : 0 < u ^ 2 + v ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    constructor
    · rw [le_div_iff₀ hpos]
      nlinarith [sq_nonneg u, sq_nonneg v]
    · rw [div_le_iff₀ hpos]
      nlinarith [sq_nonneg u, sq_nonneg v]

/-- Continuous 3-regime gearshift of `k² = -μ_ctrl(u, v)` driven by `(u, v)`. -/
theorem dynamic_phase_gearshift_regimes (u v : ℝ) :
    (u ≠ 0 → controlModulus u 0 = 1 ∧
      mul (controlModulus u 0) unitK unitK = neg one) ∧
    (u ≠ 0 → controlModulus u u = 0 ∧
      mul (controlModulus u u) unitK unitK = zero) ∧
    (v ≠ 0 → controlModulus 0 v = -1 ∧
      mul (controlModulus 0 v) unitK unitK = one) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hu
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
    have hm : controlModulus u 0 = 1 := by unfold controlModulus; field_simp [hu2]; ring
    refine ⟨hm, ?_⟩
    rw [hm]; ext <;> simp [mul, unitK, neg, one]
  · intro hu
    have hm : controlModulus u u = 0 := by unfold controlModulus; simp
    refine ⟨hm, ?_⟩
    rw [hm]; ext <;> simp [mul, unitK, zero]
  · intro hv
    have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
    have hm : controlModulus 0 v = -1 := by unfold controlModulus; field_simp [hv2]; ring
    refine ⟨hm, ?_⟩
    rw [hm]; ext <;> simp [mul, unitK, one]

/-- Scalar dipolar regularizer factor on the quadratic norm `N_μ(q)`. -/
noncomputable def dipolarLightConeScale (μ ε : ℝ) (q : PhaseQuat) : ℝ :=
  normSq μ q / (normSq μ q ^ 2 + ε ^ 2)

/-- Branchless dipolar inverse on `ℍ(μ)` safe across the entire 3D Light-Cone `N_μ(q) = 0`. -/
noncomputable def dipolarPhaseQuatInv (μ ε : ℝ) (q : PhaseQuat) : PhaseQuat :=
  smul (dipolarLightConeScale μ ε q) (conj q)

/-- Exact vanishing on the 3D Null Light-Cone `N_μ(q) = 0` (`0 NaN`). -/
theorem dipolarPhaseQuatInv_eq_zero_on_lightCone (μ ε : ℝ) {q : PhaseQuat}
    (hnull : normSq μ q = 0) :
    dipolarPhaseQuatInv μ ε q = zero := by
  ext <;> simp [dipolarPhaseQuatInv, dipolarLightConeScale, smul, conj, zero, hnull]

/-- Sharp amplitude bound `|dipolarLightConeScale μ ε q| ≤ 1 / (2ε)` for all `ε > 0`. -/
theorem dipolarLightConeScale_abs_le (μ ε : ℝ) (hε : ε > 0) (q : PhaseQuat) :
    |dipolarLightConeScale μ ε q| ≤ 1 / (2 * ε) := by
  unfold dipolarLightConeScale
  set n := normSq μ q
  have hden : 0 < n ^ 2 + ε ^ 2 := by positivity
  rw [abs_div, abs_of_pos hden, div_le_div_iff₀ hden (by positivity)]
  have hsq1 : (|n| - ε) ^ 2 ≥ 0 := sq_nonneg (|n| - ε)
  have habs2 : |n| ^ 2 = n ^ 2 := sq_abs n
  nlinarith

/-- Exact Tikhonov Light-Cone Spectral Conservation in `ℍ(μ)`:
`q *_μ inv_{μ,ε}(q) + (ε² / (N_μ(q)² + ε²)) · 1 = 1`. -/
theorem dipolarPhaseQuatInv_tikhonov_conservation (μ ε : ℝ) (hε : ε > 0) (q : PhaseQuat) :
    add (mul μ q (dipolarPhaseQuatInv μ ε q))
        (scalar (ε ^ 2 / (normSq μ q ^ 2 + ε ^ 2))) = one := by
  have hden : normSq μ q ^ 2 + ε ^ 2 ≠ 0 := (by positivity : 0 < normSq μ q ^ 2 + ε ^ 2).ne'
  ext <;> dsimp [dipolarPhaseQuatInv, dipolarLightConeScale, add, mul, smul, conj, scalar, one]
  · have hn : q.w * (normSq μ q / (normSq μ q ^ 2 + ε ^ 2) * q.w) -
        q.x * (normSq μ q / (normSq μ q ^ 2 + ε ^ 2) * -q.x) -
        μ * (q.y * (normSq μ q / (normSq μ q ^ 2 + ε ^ 2) * -q.y) +
             q.z * (normSq μ q / (normSq μ q ^ 2 + ε ^ 2) * -q.z)) =
        (normSq μ q / (normSq μ q ^ 2 + ε ^ 2)) * ((q.w ^ 2 + q.x ^ 2) + μ * (q.y ^ 2 + q.z ^ 2)) := by
      ring
    rw [hn]
    change (normSq μ q / (normSq μ q ^ 2 + ε ^ 2)) * normSq μ q +
        ε ^ 2 / (normSq μ q ^ 2 + ε ^ 2) = 1
    field_simp [hden]
  · ring
  · ring
  · ring

end CoquaternionPhaseGeometry
