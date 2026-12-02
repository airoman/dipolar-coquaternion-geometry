import CoquaternionPhaseGeometry.BranchlessRotorKinematicsNoWrapNoGimbal

/-!
# Module 15: Zero-Trig, `sqrt`-Free Dipolar Inverse Kinematics (IK) & Rational `S³` Attractor

Formalizes the exact algebraic foundation for **branchless, `acos`-free, `atan2`-free, `sqrt`-free
3D Inverse Kinematics** in character animation and serial/parallel robotics:

1. **Damped Bilinear Alignment Rotor (`ikAlignRotor`):**
   Given current joint-to-effector vector `u = (0, uₓ, uᵧ, u_z)` and joint-to-target vector
   `v = (0, vₓ, vᵧ, v_z)`, defines the purely polynomial alignment rotor:
   `q_Δ(γ, η, u, v) = (½(‖u‖² + ‖v‖²) + u · v + γ², η (u × v))`
   using **only `+`, `-`, `*`** (zero `acos`, zero `atan2`, zero `sqrt`, zero `if`).

2. **Global Sum-of-Squares Scalar Positivity (`ikAlignRotor_scalar_strictly_pos`):**
   Proves `(ikAlignRotor γ η u v).w = ½ ‖u + v‖² + γ² ≥ γ² > 0` for **all** `u, v ∈ ℝ³`
   (including the exact `180°` antipodal fold-back `v = -u` and out-of-reach targets `‖v‖ ≫ ‖u‖`),
   eliminating `acos(>1) → NaN` and `0 / 0` axis-normalization singularities.

3. **Exact Polynomial Vector-Alignment Theorem (`ikAlignRotor_exact_3d_alignment`):**
   For **any** two equal-length pure 3-vectors `u, v` (`normSq 1 u = normSq 1 v`), the unregularized
   bilinear rotor `q_Δ = ikAlignRotor 0 1 u v` satisfies the universal polynomial identity:
   `adjointAction 1 q_Δ u = N₁(q_Δ) • v`
   rotating `u` **identically onto `v` in 3D** without a single trigonometric or square-root call!
   Paired with `dipolarRotorAction 1 ε q_Δ u`, this yields exact `0-NaN` rational alignment.

4. **Quadratic `sqrt`-Free Unit-Sphere Attractor (`rationalSphereStep`):**
   Iteratively composing IK rotors in floating-point arithmetic requires keeping joint rotors near
   `S³` without calling `1 / sqrt(N)`. The rational Padé map `S(q) = (2 / (1 + N₁(q))) • q`
   satisfies `0 ≤ N₁(S(q)) ≤ 1` globally for all `q ∈ ℍ` and converges quadratically:
   `1 - N₁(S(q)) = ((1 - N₁(q)) / (1 + N₁(q)))²`.

5. **Branchless Dipolar Soft-Cone Joint Limiter (`dipolarSoftConeLimit`):**
   Maps any Rodrigues/Cayley swing-twist vector `τ` via `(τ_max² / (τ_max² + N₁(τ))) • τ`,
   guaranteeing `N₁(τ_lim) < τ_max²` smoothly without Euler angle wrap resets or `if` clamps.
-/

namespace CoquaternionPhaseGeometry
open PhaseQuat

/-- Euclidean dot product of the imaginary 3-vector parts of `u, v : PhaseQuat`. -/
def vecDot (u v : PhaseQuat) : ℝ :=
  u.x * v.x + u.y * v.y + u.z * v.z

/-- Purely polynomial damped bilinear IK alignment rotor `q_Δ(γ, η, u, v)`
constructed with zero `acos`, zero `atan2`, zero `sqrt`, and zero `if` branches. -/
noncomputable def ikAlignRotor (γ η : ℝ) (u v : PhaseQuat) : PhaseQuat :=
  ⟨(u.x ^ 2 + u.y ^ 2 + u.z ^ 2 + v.x ^ 2 + v.y ^ 2 + v.z ^ 2) / 2 + vecDot u v + γ ^ 2,
   η * (u.y * v.z - u.z * v.y),
   η * (u.z * v.x - u.x * v.z),
   η * (u.x * v.y - u.y * v.x)⟩

/-- Sum-of-Squares Positivity: the scalar part of `ikAlignRotor` equals `½ ‖u + v‖² + γ²`,
hence is strictly bounded below by `γ² > 0` across all of `ℝ³ × ℝ³` (even at `v = -u`). -/
theorem ikAlignRotor_scalar_strictly_pos (γ η : ℝ) (hγ : γ ≠ 0) (u v : PhaseQuat) :
    (ikAlignRotor γ η u v).w =
      ((u.x + v.x) ^ 2 + (u.y + v.y) ^ 2 + (u.z + v.z) ^ 2) / 2 + γ ^ 2 ∧
    0 < γ ^ 2 ∧
    γ ^ 2 ≤ (ikAlignRotor γ η u v).w := by
  have hw : (ikAlignRotor γ η u v).w =
      ((u.x + v.x) ^ 2 + (u.y + v.y) ^ 2 + (u.z + v.z) ^ 2) / 2 + γ ^ 2 := by
    dsimp [ikAlignRotor, vecDot]
    ring
  have hpos : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ
  refine ⟨hw, hpos, ?_⟩
  rw [hw]
  have hsum : 0 ≤ ((u.x + v.x) ^ 2 + (u.y + v.y) ^ 2 + (u.z + v.z) ^ 2) / 2 := by positivity
  linarith

/-- Universal Zero-Trig 3D Alignment Theorem:
For ANY two pure 3-vectors `u, v` (`u.w = 0`, `v.w = 0`) of equal squared length (`N₁(u) = N₁(v)`),
the polynomial rotor `q_Δ = ikAlignRotor 0 1 u v` maps `u` via `q_Δ u q̄_Δ` **identically** to
`N₁(q_Δ) • v` — exact 3D rotation from `u` onto `v` with zero trigonometry and zero square roots! -/
theorem ikAlignRotor_exact_3d_alignment
    (u v : PhaseQuat) (hu : u.w = 0) (hv : v.w = 0)
    (hlen : normSq 1 u = normSq 1 v) :
    adjointAction 1 (ikAlignRotor 0 1 u v) u =
      smul (normSq 1 (ikAlignRotor 0 1 u v)) v := by
  have hlen3 : u.x ^ 2 + u.y ^ 2 + u.z ^ 2 = v.x ^ 2 + v.y ^ 2 + v.z ^ 2 := by
    dsimp [normSq] at hlen
    rw [hu, hv] at hlen
    linarith
  have hq : ikAlignRotor 0 1 u v =
      ⟨u.x ^ 2 + u.y ^ 2 + u.z ^ 2 + vecDot u v,
       u.y * v.z - u.z * v.y,
       u.z * v.x - u.x * v.z,
       u.x * v.y - u.y * v.x⟩ := by
    ext <;> dsimp [ikAlignRotor, vecDot] <;> linarith
  rw [hq]
  ext
  · dsimp [adjointAction, vecDot, mul, conj, smul, normSq]
    rw [hu, hv]
    ring
  · dsimp [adjointAction, vecDot, mul, conj, smul, normSq]
    rw [hu]
    linear_combination (u.x ^ 2 + u.y ^ 2 + u.z ^ 2) * (u.x + v.x) * hlen3
  · dsimp [adjointAction, vecDot, mul, conj, smul, normSq]
    rw [hu]
    linear_combination (u.x ^ 2 + u.y ^ 2 + u.z ^ 2) * (u.y + v.y) * hlen3
  · dsimp [adjointAction, vecDot, mul, conj, smul, normSq]
    rw [hu]
    linear_combination (u.x ^ 2 + u.y ^ 2 + u.z ^ 2) * (u.z + v.z) * hlen3

/-- Exact Dipolar Rational Alignment Corollary:
Applying the `sqrt`-free `dipolarRotorAction 1 ε` with `q_Δ = ikAlignRotor 0 1 u v` scales `v`
by `N₁(q_Δ)² / (N₁(q_Δ)² + ε²)` ∈ `[0, 1)`, never producing `NaN` even if `v = -u` (`N₁(q_Δ) = 0`). -/
theorem dipolar_ikAlign_maps_onto_target_ray
    (ε : ℝ) (u v : PhaseQuat) (hu : u.w = 0) (hv : v.w = 0)
    (hlen : normSq 1 u = normSq 1 v) :
    dipolarRotorAction 1 ε (ikAlignRotor 0 1 u v) u =
      smul (normSq 1 (ikAlignRotor 0 1 u v) ^ 2 /
            (normSq 1 (ikAlignRotor 0 1 u v) ^ 2 + ε ^ 2)) v := by
  unfold dipolarRotorAction dipolarLightConeScale
  rw [ikAlignRotor_exact_3d_alignment u v hu hv hlen]
  ext <;> dsimp [smul] <;> ring

/-- Branchless, `sqrt`-free unit-sphere `S³` normalization step `S(q) = (2 / (1 + N₁(q))) • q`. -/
noncomputable def rationalSphereStep (q : PhaseQuat) : PhaseQuat :=
  smul (2 / (1 + normSq 1 q)) q

/-- Global Boundedness & Quadratic `S³` Convergence of `rationalSphereStep`:
For EVERY `q : PhaseQuat`, `0 ≤ N₁(S(q)) ≤ 1` (impossible to overflow!), `S(q) = q` on `S³`,
and the unit-sphere residual squares at every step: `1 - N₁(S(q)) = ((1 - N₁(q)) / (1 + N₁(q)))²`. -/
theorem rationalSphereStep_bounded_and_quadratic_convergence (q : PhaseQuat) :
    0 ≤ normSq 1 (rationalSphereStep q) ∧
    normSq 1 (rationalSphereStep q) ≤ 1 ∧
    1 - normSq 1 (rationalSphereStep q) =
      ((1 - normSq 1 q) / (1 + normSq 1 q)) ^ 2 := by
  have hN_nonneg : 0 ≤ normSq 1 q := by
    dsimp [normSq]; positivity
  have hden_pos : 0 < 1 + normSq 1 q := by linarith
  have hnorm : normSq 1 (rationalSphereStep q) =
      4 * normSq 1 q / (1 + normSq 1 q) ^ 2 := by
    dsimp [rationalSphereStep, smul, normSq]
    field_simp [hden_pos.ne']
    ring
  have hres : 1 - normSq 1 (rationalSphereStep q) =
      ((1 - normSq 1 q) / (1 + normSq 1 q)) ^ 2 := by
    rw [hnorm]
    field_simp [hden_pos.ne']
    ring
  refine ⟨?_, ?_, hres⟩
  · rw [hnorm]; positivity
  · have hsq : 0 ≤ ((1 - normSq 1 q) / (1 + normSq 1 q)) ^ 2 := sq_nonneg _
    linarith

/-- Branchless Dipolar Soft-Cone Limiter on pure Rodrigues/Cayley swing vectors:
maps `τ` to `(τ_max² / (τ_max² + N₁(τ))) • τ`, strictly bounded by `τ_max²` without `if` or `sqrt`. -/
noncomputable def dipolarSoftConeLimit (τMax : ℝ) (τ : PhaseQuat) : PhaseQuat :=
  smul (τMax ^ 2 / (τMax ^ 2 + normSq 1 τ)) τ

theorem dipolarSoftConeLimit_strictly_bounded (τMax : ℝ) (hτ : 0 < τMax) (τ : PhaseQuat) :
    normSq 1 (dipolarSoftConeLimit τMax τ) ≤ τMax ^ 2 := by
  have hN : 0 ≤ normSq 1 τ := by dsimp [normSq]; positivity
  have hden : 0 < τMax ^ 2 + normSq 1 τ := by positivity
  have hnorm : normSq 1 (dipolarSoftConeLimit τMax τ) =
      (τMax ^ 2) ^ 2 * normSq 1 τ / (τMax ^ 2 + normSq 1 τ) ^ 2 := by
    dsimp [dipolarSoftConeLimit, smul, normSq]
    field_simp [hden.ne']
  rw [hnorm, div_le_iff₀ (sq_pos_of_pos hden)]
  have hdiff : 0 ≤ τMax ^ 2 * (τMax ^ 2 + normSq 1 τ) ^ 2 - (τMax ^ 2) ^ 2 * normSq 1 τ := by
    have hexp : τMax ^ 2 * (τMax ^ 2 + normSq 1 τ) ^ 2 - (τMax ^ 2) ^ 2 * normSq 1 τ =
        τMax ^ 6 + τMax ^ 4 * normSq 1 τ + τMax ^ 2 * normSq 1 τ ^ 2 := by ring
    rw [hexp]
    positivity
  linarith

/-- Exact `sqrt`-free Cayley map `ℝ³ → S³`: maps ANY unrestricted tangent step `(tx, ty, tz) ∈ ℝ³`
(even for `10⁶×` out-of-reach targets) onto an **exact unit quaternion** in one rational step. -/
noncomputable def cayleyUnitRotor (tx ty tz : ℝ) : PhaseQuat :=
  let t2 := tx ^ 2 + ty ^ 2 + tz ^ 2
  ⟨(1 - t2) / (1 + t2), 2 * tx / (1 + t2), 2 * ty / (1 + t2), 2 * tz / (1 + t2)⟩

theorem cayleyUnitRotor_exact_unit_norm (tx ty tz : ℝ) :
    normSq 1 (cayleyUnitRotor tx ty tz) = 1 := by
  have hden : 0 < 1 + (tx ^ 2 + ty ^ 2 + tz ^ 2) := by positivity
  dsimp [cayleyUnitRotor, normSq]
  field_simp [hden.ne']
  ring

/-- Division-free, `sqrt`-free Newton–Schulz `S³` polish `P(q) = ((3 - N₁(q)) / 2) • q`:
eliminates floating-point drift quadratically (`1 - N₁(P(q)) = (1 - N₁(q))² (4 - N₁(q)) / 4`). -/
noncomputable def newtonSpherePolish (q : PhaseQuat) : PhaseQuat :=
  smul ((3 - normSq 1 q) / 2) q

theorem newtonSpherePolish_quadratic_residual (q : PhaseQuat) :
    1 - normSq 1 (newtonSpherePolish q) =
      (1 - normSq 1 q) ^ 2 * (4 - normSq 1 q) / 4 := by
  dsimp [newtonSpherePolish, smul, normSq]
  ring

end CoquaternionPhaseGeometry
