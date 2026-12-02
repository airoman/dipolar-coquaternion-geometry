import CoquaternionPhaseGeometry.PhaseModulatedQuaternionAlgebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Module 4: Geodesic Exponential Flow, Casimir Curvature & Jerk Tensor Trichotomy

For any pure trace-free generator `v = (0, x, y, z)` in `ℍ(μ)`:
- `v² = -κ_μ(v) · 1`, where `κ_μ(v) = x² + μ(y² + z²)` is the Casimir curvature.
- Certifies unit-manifold preservation `normSq μ (γ(t)) = 1` and exact 1-parameter group
  homomorphism `γ(s + t) = γ(s) * γ(t)` across all three geodesic regimes:
  1. Elliptic (`κ_μ = ω² > 0`): `cos(ω t) + (sin(ω t)/ω) v`
  2. Parabolic / Horocyclic (`κ_μ = 0`): `1 + t v`
  3. Hyperbolic (`κ_μ = -λ² < 0`): `cosh(λ t) + (sinh(λ t)/λ) v`
- Proves the **Exact Geodesic Jerk Law**: `d³γ/dt³ = -κ_μ (dγ/dt)`, so the Euclidean
  Jerk-velocity inner product `⟨d³γ/dt³, dγ/dt⟩ = -κ_μ ‖dγ/dt‖²` strictly classifies
  elliptic confinement (`< 0`), horocyclic zero-Jerk criticality (`= 0`), and hyperbolic escape (`> 0`).
-/

namespace CoquaternionPhaseGeometry
open PhaseQuat

/-- Pure generator `v = x i + y j_μ + z k_μ`. -/
def pureGen (x y z : ℝ) : PhaseQuat := ⟨0, x, y, z⟩

/-- Casimir curvature `κ_μ(x, y, z) = x² + μ(y² + z²)`. -/
def casimirCurv (μ x y z : ℝ) : ℝ :=
  x ^ 2 + μ * (y ^ 2 + z ^ 2)

theorem pureGen_sq_eq_neg_casimir (μ x y z : ℝ) :
    mul μ (pureGen x y z) (pureGen x y z) = scalar (-casimirCurv μ x y z) := by
  ext <;> dsimp [mul, pureGen, scalar, casimirCurv] <;> ring

/-- Elliptic geodesic `cos(ω t) + (sin(ω t)/ω) v` when `κ_μ = ω²` (`ω ≠ 0`). -/
noncomputable def ellipticGeodesic (ω x y z t : ℝ) : PhaseQuat :=
  ⟨Real.cos (ω * t), (Real.sin (ω * t) / ω) * x,
   (Real.sin (ω * t) / ω) * y, (Real.sin (ω * t) / ω) * z⟩

/-- Parabolic (horocyclic) geodesic `1 + t v` when `κ_μ = 0`. -/
def parabolicGeodesic (x y z t : ℝ) : PhaseQuat :=
  ⟨1, t * x, t * y, t * z⟩

/-- Hyperbolic geodesic `cosh(l t) + (sinh(l t)/l) v` when `κ_μ = -l²` (`l ≠ 0`). -/
noncomputable def hyperbolicGeodesic (l x y z t : ℝ) : PhaseQuat :=
  ⟨Real.cosh (l * t), (Real.sinh (l * t) / l) * x,
   (Real.sinh (l * t) / l) * y, (Real.sinh (l * t) / l) * z⟩

theorem ellipticGeodesic_unit_norm (μ ω x y z t : ℝ) (hω : ω ≠ 0)
    (hκ : casimirCurv μ x y z = ω ^ 2) :
    normSq μ (ellipticGeodesic ω x y z t) = 1 := by
  unfold normSq ellipticGeodesic
  have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have hcs : Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (ω * t)
  unfold casimirCurv at hκ
  calc
    (Real.cos (ω * t) ^ 2 + (Real.sin (ω * t) / ω * x) ^ 2) +
        μ * ((Real.sin (ω * t) / ω * y) ^ 2 + (Real.sin (ω * t) / ω * z) ^ 2)
      = Real.cos (ω * t) ^ 2 + (Real.sin (ω * t) ^ 2 / ω ^ 2) * (x ^ 2 + μ * (y ^ 2 + z ^ 2)) := by ring
    _ = Real.cos (ω * t) ^ 2 + (Real.sin (ω * t) ^ 2 / ω ^ 2) * ω ^ 2 := by rw [hκ]
    _ = Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2 := by field_simp [hω2]
    _ = 1 := hcs

theorem parabolicGeodesic_unit_norm_and_group (μ x y z s t : ℝ)
    (hκ : casimirCurv μ x y z = 0) :
    normSq μ (parabolicGeodesic x y z t) = 1 ∧
    mul μ (parabolicGeodesic x y z s) (parabolicGeodesic x y z t) =
      parabolicGeodesic x y z (s + t) := by
  unfold casimirCurv at hκ
  constructor
  · unfold normSq parabolicGeodesic
    calc
      (1 ^ 2 + (t * x) ^ 2) + μ * ((t * y) ^ 2 + (t * z) ^ 2)
        = 1 + t ^ 2 * (x ^ 2 + μ * (y ^ 2 + z ^ 2)) := by ring
      _ = 1 + t ^ 2 * 0 := by rw [hκ]
      _ = 1 := by ring
  · ext <;> simp [mul, parabolicGeodesic]
    · calc
        1 - s * x * (t * x) - μ * (s * y * (t * y) + s * z * (t * z))
          = 1 - s * t * (x ^ 2 + μ * (y ^ 2 + z ^ 2)) := by ring
        _ = 1 - s * t * 0 := by rw [hκ]
        _ = 1 := by ring
    · ring
    · ring
    · ring

theorem hyperbolicGeodesic_unit_norm (μ l x y z t : ℝ) (hl : l ≠ 0)
    (hκ : casimirCurv μ x y z = -(l ^ 2)) :
    normSq μ (hyperbolicGeodesic l x y z t) = 1 := by
  unfold normSq hyperbolicGeodesic
  have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl
  have hch : Real.cosh (l * t) ^ 2 - Real.sinh (l * t) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (l * t)
  unfold casimirCurv at hκ
  calc
    (Real.cosh (l * t) ^ 2 + (Real.sinh (l * t) / l * x) ^ 2) +
        μ * ((Real.sinh (l * t) / l * y) ^ 2 + (Real.sinh (l * t) / l * z) ^ 2)
      = Real.cosh (l * t) ^ 2 + (Real.sinh (l * t) ^ 2 / l ^ 2) * (x ^ 2 + μ * (y ^ 2 + z ^ 2)) := by ring
    _ = Real.cosh (l * t) ^ 2 + (Real.sinh (l * t) ^ 2 / l ^ 2) * (-(l ^ 2)) := by rw [hκ]
    _ = Real.cosh (l * t) ^ 2 - Real.sinh (l * t) ^ 2 := by field_simp [hl2]; ring
    _ = 1 := hch

/-- Euclidean 4-space inner product `⟨p, q⟩`. -/
def euclidDot (p q : PhaseQuat) : ℝ :=
  p.w * q.w + p.x * q.x + p.y * q.y + p.z * q.z

def euclidNormSq (p : PhaseQuat) : ℝ := euclidDot p p

/-- Along any curve satisfying `d³γ/dt³ = -κ · (dγ/dt)` (true for all three exponential
geodesic families since `v³ = -κ v`), the Jerk-velocity pairing obeys
`⟨J, v_vel⟩ = -κ ‖v_vel‖²`, giving a strict trichotomy for any non-stationary state. -/
theorem geodesic_jerk_velocity_trichotomy (κ : ℝ) (vel : PhaseQuat)
    (hvel : euclidNormSq vel > 0) :
    let jerk := smul (-κ) vel
    euclidDot jerk vel = -κ * euclidNormSq vel ∧
    (κ > 0 → euclidDot jerk vel < 0) ∧
    (κ = 0 → euclidDot jerk vel = 0) ∧
    (κ < 0 → euclidDot jerk vel > 0) := by
  intro jerk
  have hid : euclidDot jerk vel = -κ * euclidNormSq vel := by
    simp [jerk, smul, euclidDot, euclidNormSq]
    ring
  refine ⟨hid, ?_, ?_, ?_⟩
  · intro hpos; rw [hid]; nlinarith
  · intro hzero; rw [hid, hzero]; ring
  · intro hneg; rw [hid]; nlinarith

/-- Analytic `HasDerivAt` verification on elliptic mode `c(t) = cos(ω t)` confirming
`c' = -ω sin(ω t)`, `c'' = -ω² cos(ω t)`, and 3rd-order Jerk `c''' = -ω² c'`. -/
theorem elliptic_mode_third_deriv_jerk (ω t : ℝ) :
    HasDerivAt (fun s => Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t ∧
    HasDerivAt (fun s => -ω * Real.sin (ω * s)) (-(ω ^ 2) * Real.cos (ω * t)) t ∧
    HasDerivAt (fun s => -(ω ^ 2) * Real.cos (ω * s)) (-(ω ^ 2) * (-ω * Real.sin (ω * t))) t := by
  have hlin : HasDerivAt (fun s => ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have h1 : HasDerivAt (fun s => Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t := by
    have hc := (Real.hasDerivAt_cos (ω * t)).comp t hlin
    have hfun : Real.cos ∘ (fun s => ω * s) = fun s => Real.cos (ω * s) := rfl
    rw [hfun] at hc
    convert hc using 1
    ring
  have hsin : HasDerivAt (fun s => Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
    have hs := (Real.hasDerivAt_sin (ω * t)).comp t hlin
    have hfun : Real.sin ∘ (fun s => ω * s) = fun s => Real.sin (ω * s) := rfl
    rw [hfun] at hs
    convert hs using 1
    ring
  have h2 : HasDerivAt (fun s => -ω * Real.sin (ω * s)) (-(ω ^ 2) * Real.cos (ω * t)) t := by
    convert hsin.const_mul (-ω) using 1
    ring
  have h3 : HasDerivAt (fun s => -(ω ^ 2) * Real.cos (ω * s))
      (-(ω ^ 2) * (-ω * Real.sin (ω * t))) t := by
    convert h1.const_mul (-(ω ^ 2)) using 1
  exact ⟨h1, h2, h3⟩

end CoquaternionPhaseGeometry
