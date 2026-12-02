import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Module 14: Angular Fisher–Rao Boundary Regularization & Non-Markovian Memory Lyapunov Law

1. **Exact Cancellation of the Simplex Boundary Singularity `1 / (φ(1 - φ))`:**
   On the open interval `φ ∈ (0, 1)`, the Fisher–Rao / Shahshahani kinetic denominator
   `4 φ (1 - φ)` blows up at both endpoints `φ → 0⁺` and `φ → 1⁻`. Under the smooth
   trigonometric lift `φ(θ) = cos²(θ / 2)`:
   - `4 φ(θ) (1 - φ(θ)) = sin² θ` (`= 4 cos²(θ/2) sin²(θ/2)`),
   - `dφ/dθ = -(1/2) sin θ`, so `(dφ/dθ)² = (1/4) sin² θ = φ(θ)(1 - φ(θ))`,
   canceling the singular weight `(dφ/dt)² / (4 φ(1 - φ))` identically into the smooth,
   globally nonsingular flat kinetic energy `(1/4) (dθ/dt)²` across all `θ ∈ ℝ`!
2. **Non-Markovian Exponential-Memory Lyapunov Dissipation:**
   For the coupled phase-memory system `θ' = -g - γ m`, `m' = θ' - λ m` (`γ > 0, λ ≥ 0`),
   the quadratic memory augmentation `V' = g · θ' + γ m · m'` satisfies the exact identity
   `V' = -(θ')² - γ λ m² ≤ 0`, guaranteeing monotonic energy dissipation without Markovian memory loss.
-/

namespace CoquaternionPhaseGeometry

noncomputable def fisherLift (θ : ℝ) : ℝ :=
  Real.cos (θ / 2) ^ 2

theorem fisherLift_mem_unit_interval (θ : ℝ) :
    0 ≤ fisherLift θ ∧ fisherLift θ ≤ 1 := by
  unfold fisherLift
  exact ⟨sq_nonneg _, by
    have h := Real.cos_sq_add_sin_sq (θ / 2)
    nlinarith [sq_nonneg (Real.sin (θ / 2))]⟩

/-- Exact algebraic factorization `4 φ(θ)(1 - φ(θ)) = sin² θ`. -/
theorem four_fisherLift_mul_one_sub_eq_sin_sq (θ : ℝ) :
    4 * fisherLift θ * (1 - fisherLift θ) = Real.sin θ ^ 2 := by
  unfold fisherLift
  have hcs : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (θ / 2)
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h; linarith
  rw [hsin]
  nlinarith [hcs]

/-- Exact `HasDerivAt` of `φ(θ) = cos²(θ/2)` proving `φ'(θ) = -(1/2) sin θ` and
`(φ'(θ))² = φ(θ)(1 - φ(θ))` for all `θ ∈ ℝ` (canceling the Fisher–Rao denominator everywhere). -/
theorem hasDerivAt_fisherLift_and_metric_cancellation (θ : ℝ) :
    HasDerivAt fisherLift (-(1 / 2) * Real.sin θ) θ ∧
    (-(1 / 2) * Real.sin θ) ^ 2 = fisherLift θ * (1 - fisherLift θ) := by
  have hhalf : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) θ := by
    simpa using (hasDerivAt_id θ).div_const (2 : ℝ)
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (s / 2))
      (-Real.sin (θ / 2) * (1 / 2)) θ := by
    have hc := (Real.hasDerivAt_cos (θ / 2)).comp θ hhalf
    have hfun : Real.cos ∘ (fun s : ℝ => s / 2) = fun s => Real.cos (s / 2) := rfl
    rw [hfun] at hc
    exact hc
  have hsq : HasDerivAt fisherLift
      (2 * Real.cos (θ / 2) ^ (2 - 1) * (-Real.sin (θ / 2) * (1 / 2))) θ :=
    hcos.pow 2
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h; linarith
  refine ⟨?_, ?_⟩
  · convert hsq using 1
    rw [hsin]; ring
  · have h4 := four_fisherLift_mul_one_sub_eq_sin_sq θ
    linarith

/-- Exact Non-Markovian Memory Lyapunov Dissipation Law:
When `vel = -gradH - γ * mem` and `dmem = vel - l * mem`, the total power
`gradH * vel + γ * mem * dmem` equals `-vel² - γ * l * mem² ≤ 0`. -/
theorem memory_lyapunov_dissipation_identity (gradH γ l mem : ℝ)
    (hγ : 0 ≤ γ) (hl : 0 ≤ l) :
    let vel := -gradH - γ * mem
    let dmem := vel - l * mem
    gradH * vel + γ * mem * dmem = -(vel ^ 2) - γ * l * mem ^ 2 ∧
    gradH * vel + γ * mem * dmem ≤ 0 := by
  intro vel dmem
  have hid : gradH * vel + γ * mem * dmem = -(vel ^ 2) - γ * l * mem ^ 2 := by
    dsimp [vel, dmem]; ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have h1 : 0 ≤ vel ^ 2 := sq_nonneg vel
  have h2 : 0 ≤ γ * l * mem ^ 2 := by positivity
  linarith

end CoquaternionPhaseGeometry
