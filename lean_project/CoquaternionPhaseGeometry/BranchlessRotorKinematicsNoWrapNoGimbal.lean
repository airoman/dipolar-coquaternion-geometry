import CoquaternionPhaseGeometry.DynamicPhaseGearshiftAndLightConeRegularizer

/-!
# Module 11: Branchless Rotor Kinematics — Elimination of `±180°` Wrap Jumps, Gimbal Lock & `SLERP` Poles

Formalizes the mathematical resolution of the three classical kinematic singularities:
1. **`±180°` (`±π`) Angle-Wrap & `q ↔ -q` Hemisphere Jumps:**
   The sandwich action `adjointAction μ q v = q *_μ v *_μ conj(q)` satisfies
   `adjointAction μ (-q) v = adjointAction μ q v` identically (`(-1)² = +1`), eliminating
   the `if (dot(q₀, q₁) < 0) q₁ = -q₁` branch, and maps `q = unitI` (`180°` half-turn)
   smoothly to `(0, x, -y, -z)` without `atan2` branch cuts.
2. **Exact Generalized Isometry & Pure-Vector Preservation (`∀ μ : ℝ`):**
   If `v.w = 0`, then `(adjointAction μ q v).w = 0` and
   `normSq μ (adjointAction μ q v) = (normSq μ q)² * normSq μ v`
   (unifying `SO(3)` at `μ = 1`, `SE(2)` shear/rotation at `μ = 0`, and `SO⁺(1,2)` Lorentz transformations at `μ = -1`).
3. **Branchless `sqrt`-Free Dipolar Chordal Transport (`dipolarRotorAction`):**
   Linearly interpolating `q(t) = (1-t)q₀ + t q₁` in `ℝ⁴` and applying
   `R_{μ,ε}(q, v) = (N_μ(q) / (N_μ(q)² + ε²)) · (q *_μ v *_μ conj q)` uses **only `+`, `-`, `*`, `/`**
   (zero `sqrt`, zero `sin/acos`, zero `if`), preserves `w = 0`, reproduces exact `SO(3)`
   isometry as `ε → 0`, and vanishes safely (`0 NaN`) even at the exact antipodal midpoint `q₀ + q₁ = 0`.
4. **Branchless Stumpff Curvature-Crossing Polynomial (`stumpffStep2`):**
   `(1 - κ t² / 2) + t (1 - κ t² / 6) v` is polynomial in `κ`, crossing `κ > 0 ↔ κ = 0 ↔ κ < 0`
   without conditional branches and matching `1 + t v` identically at `κ = 0`.
-/

namespace CoquaternionPhaseGeometry
open PhaseQuat

/-- Quadratic sandwich operator `Ad_μ(q)(v) = q *_μ v *_μ conj(q)`. -/
def adjointAction (μ : ℝ) (q v : PhaseQuat) : PhaseQuat :=
  mul μ (mul μ q v) (conj q)

/-- Exact `ℤ₂` double-cover sign invariance: `-q` induces the identical 3D action as `q`,
eliminating hemisphere sign-flip conditionals (`if dot < 0`). -/
theorem adjointAction_neg_eq (μ : ℝ) (q v : PhaseQuat) :
    adjointAction μ (neg q) v = adjointAction μ q v := by
  ext <;> dsimp [adjointAction, mul, neg, conj] <;> ring

/-- Pure imaginary 3-vectors (`v.w = 0`) are preserved into pure 3-vectors for all `μ ∈ ℝ`. -/
theorem adjointAction_preserves_pure (μ : ℝ) (q v : PhaseQuat) (hv : v.w = 0) :
    (adjointAction μ q v).w = 0 := by
  dsimp [adjointAction, mul, conj]
  rw [hv]
  ring

/-- Universal Isometry Scaling Law: `N_μ(q v q̄) = N_μ(q)² · N_μ(v)` for all `μ : ℝ`.
When `N_μ(q) = ±1`, `adjointAction μ q` is an exact `N_μ`-isometry! -/
theorem adjointAction_normSq (μ : ℝ) (q v : PhaseQuat) :
    normSq μ (adjointAction μ q v) = (normSq μ q) ^ 2 * normSq μ v := by
  unfold adjointAction
  rw [normSq_mul, normSq_mul]
  have hc : normSq μ (conj q) = normSq μ q := by
    dsimp [normSq, conj]; ring
  rw [hc]
  ring

/-- Smooth `180°` (`θ = π`) half-turn via `q = unitI`: maps `(0, x, y, z)` polynomially to
`(0, x, -y, -z)` with zero `atan2` wrap reset. -/
theorem halfTurn_180_smooth_polynomial (x y z : ℝ) :
    adjointAction 1 unitI ⟨0, x, y, z⟩ = ⟨0, x, -y, -z⟩ := by
  ext <;> dsimp [adjointAction, mul, unitI, conj] <;> ring

/-- Linear chordal path `q(t) = (1 - t) q₀ + t q₁` in `ℝ⁴` (zero conditionals). -/
def chordalPath (q0 q1 : PhaseQuat) (t : ℝ) : PhaseQuat :=
  add (smul (1 - t) q0) (smul t q1)

theorem chordalPath_endpoints (q0 q1 : PhaseQuat) :
    chordalPath q0 q1 0 = q0 ∧ chordalPath q0 q1 1 = q1 := by
  constructor <;> (ext <;> dsimp [chordalPath, add, smul] <;> ring)

/-- Branchless, `sqrt`-free dipolar rational rotor operator safe across all of `ℝ⁴`
(including the antipodal collision `q = 0` and the entire 3D coquaternion light cone `N_μ = 0`). -/
noncomputable def dipolarRotorAction (μ ε : ℝ) (q v : PhaseQuat) : PhaseQuat :=
  smul (dipolarLightConeScale μ ε q) (adjointAction μ q v)

theorem dipolarRotorAction_preserves_pure_and_safe_on_lightCone
    (μ ε : ℝ) (q v : PhaseQuat) (hv : v.w = 0) :
    (dipolarRotorAction μ ε q v).w = 0 ∧
    (normSq μ q = 0 → dipolarRotorAction μ ε q v = zero) := by
  constructor
  · dsimp [dipolarRotorAction, smul]
    rw [adjointAction_preserves_pure μ q v hv, mul_zero]
  · intro hnull
    ext <;> simp [dipolarRotorAction, dipolarLightConeScale, smul, zero, hnull]

/-- Branchless 2nd-order Stumpff exponential step smooth across `κ > 0`, `κ = 0`, and `κ < 0`. -/
noncomputable def stumpffStep2 (κ t : ℝ) (v : PhaseQuat) : PhaseQuat :=
  add (scalar (1 - κ * t ^ 2 / 2)) (smul (t * (1 - κ * t ^ 2 / 6)) v)

theorem stumpffStep2_zero_curvature_exact (t x y z : ℝ) :
    stumpffStep2 0 t ⟨0, x, y, z⟩ = ⟨1, t * x, t * y, t * z⟩ := by
  ext <;> dsimp [stumpffStep2, add, scalar, smul] <;> ring

end CoquaternionPhaseGeometry
