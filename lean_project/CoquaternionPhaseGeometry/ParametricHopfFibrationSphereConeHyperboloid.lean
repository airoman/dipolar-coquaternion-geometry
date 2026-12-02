import CoquaternionPhaseGeometry.PhaseModulatedQuaternionAlgebra

/-!
# Module 10: Parametric Hopf Fibration `π_μ : ℍ(μ) → ℝ³` (Sphere ↔ Cylinder ↔ Hyperboloid)

Defines the unified quadratic Hopf projection `π_μ(q) = (q *_μ i *_μ conj q)` into the
3-dimensional imaginary subspace `(x, y, z)` for arbitrary `μ ∈ ℝ`:
- Explicit coordinates:
  `h₁(μ, q) = (w² + x²) - μ(y² + z²)`
  `h₂(q)    = 2(w z + x y)`
  `h₃(q)    = 2(x z - w y)`
- **Universal Parametric Hopf Identity (`∀ μ : ℝ`):**
  `h₁(μ, q)² + μ (h₂(q)² + h₃(q)²) = (normSq μ q)²`!
  - `μ = +1` (`ℍ`): `h₁² + h₂² + h₃² = N₁(q)²` (classical Hopf map `S³ → S²`)
  - `μ =  0` (`ℍ₀`): `h₁² = N₀(q)²` (planar/cylindrical degeneration `S¹ × ℝ² → {+1} × ℝ²`)
  - `μ = -1` (`ℍ̃`): `h₁² - (h₂² + h₃²) = N_{-1}(q)²` (split-Hopf map `AdS₃ → H²` onto hyperboloids!)
- **Exact `U(1)` Gauge Fiber Invariance:** Right-multiplying `q` by any phase rotor
  `r(α) = cos α + i sin α` leaves `π_μ(q)` strictly invariant for all `μ ∈ ℝ`.
-/

namespace CoquaternionPhaseGeometry
open PhaseQuat

def hopf1 (μ : ℝ) (q : PhaseQuat) : ℝ :=
  (q.w ^ 2 + q.x ^ 2) - μ * (q.y ^ 2 + q.z ^ 2)

def hopf2 (q : PhaseQuat) : ℝ :=
  2 * (q.w * q.z + q.x * q.y)

def hopf3 (q : PhaseQuat) : ℝ :=
  2 * (q.x * q.z - q.w * q.y)

/-- Adjoint realization: `q *_μ i *_μ conj(q) = (0, h₁(μ,q), μ h₃(q), -μ h₂(q))` up to basis ordering.
Specifically, `(q *_μ i *_μ conj q).x = hopf1 μ q`. -/
theorem conj_unitI_x_eq_hopf1 (μ : ℝ) (q : PhaseQuat) :
    (mul μ (mul μ q unitI) (conj q)).w = 0 ∧
    (mul μ (mul μ q unitI) (conj q)).x = hopf1 μ q ∧
    (mul μ (mul μ q unitI) (conj q)).y = hopf2 q ∧
    (mul μ (mul μ q unitI) (conj q)).z = hopf3 q := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (dsimp [mul, unitI, conj, hopf1, hopf2, hopf3]; ring)

/-- Universal Parametric Hopf Quadratic Law across `ℍ`, `ℍ₀`, and `ℍ̃`:
`h₁(μ, q)² + μ (h₂(q)² + h₃(q)²) = N_μ(q)²` for all `μ : ℝ`. -/
theorem parametric_hopf_quadratic_identity (μ : ℝ) (q : PhaseQuat) :
    hopf1 μ q ^ 2 + μ * (hopf2 q ^ 2 + hopf3 q ^ 2) = normSq μ q ^ 2 := by
  dsimp [hopf1, hopf2, hopf3, normSq]
  ring

/-- On the Clifford Torus `𝕋² ⊂ S³`, the classical Hopf coordinate `hopf1 1 q` vanishes
(the equator `h₁ = 0` of `S²`), while the coquaternionic Hopf coordinate `hopf1 (-1) q` equals `1`. -/
theorem hopf1_on_cliffordTorus {q : PhaseQuat}
    (hq : q.w ^ 2 + q.x ^ 2 = 1 / 2 ∧ q.y ^ 2 + q.z ^ 2 = 1 / 2) :
    hopf1 1 q = 0 ∧ hopf1 (-1) q = 1 := by
  unfold hopf1
  rw [hq.1, hq.2]
  constructor <;> ring

/-- Exact `S¹` Phase-Fiber Gauge Invariance: right multiplication by `r(α) = cos α + i sin α`
preserves all three Hopf coordinates `(hopf1 μ, hopf2, hopf3)` for every `μ ∈ ℝ`. -/
theorem hopf_right_phase_invariance (μ α : ℝ) (q : PhaseQuat) :
    let r : PhaseQuat := ⟨Real.cos α, Real.sin α, 0, 0⟩
    hopf1 μ (mul μ q r) = hopf1 μ q ∧
    hopf2 (mul μ q r) = hopf2 q ∧
    hopf3 (mul μ q r) = hopf3 q := by
  intro r
  have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  refine ⟨?_, ?_, ?_⟩
  · calc
      hopf1 μ (mul μ q r)
        = (q.w ^ 2 + q.x ^ 2) * (Real.cos α ^ 2 + Real.sin α ^ 2) -
          μ * ((q.y ^ 2 + q.z ^ 2) * (Real.cos α ^ 2 + Real.sin α ^ 2)) := by
          dsimp [r, hopf1, mul]; ring
      _ = hopf1 μ q := by rw [hcs]; dsimp [hopf1]; ring
  · calc
      hopf2 (mul μ q r)
        = 2 * (q.w * q.z + q.x * q.y) * (Real.cos α ^ 2 + Real.sin α ^ 2) := by
          dsimp [r, hopf2, mul]; ring
      _ = hopf2 q := by rw [hcs]; dsimp [hopf2]; ring
  · calc
      hopf3 (mul μ q r)
        = 2 * (q.x * q.z - q.w * q.y) * (Real.cos α ^ 2 + Real.sin α ^ 2) := by
          dsimp [r, hopf3, mul]; ring
      _ = hopf3 q := by rw [hcs]; dsimp [hopf3]; ring

end CoquaternionPhaseGeometry
