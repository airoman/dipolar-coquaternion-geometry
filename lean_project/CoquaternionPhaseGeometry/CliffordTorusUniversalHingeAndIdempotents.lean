import CoquaternionPhaseGeometry.PhaseModulatedQuaternionAlgebra

/-!
# Module 2: Universal Clifford Torus Hinge & Steered Coquaternionic Idempotents

1. **Universal Clifford Torus Hinge Theorem:**
   On the unit 3-sphere `S³`, a state `q = (w, x, y, z)` satisfies
   `normSq (cos θ) q = cos²(θ/2) = φ(θ)` (at any non-trivial phase `sin(θ/2) ≠ 0`)
   **if and only if** `q` lies on the Clifford Torus `𝕋² = {w²+x² = 1/2 ∧ y²+z² = 1/2}`.
   At `θ = π` (`ℍ̃`), `𝕋²` coincides identically with the unit Coquaternion Light-Cone.
2. **S¹-Steered Dipolar Idempotent Horizon in `ℍ̃` (`μ = -1`):**
   Every angle `α ∈ ℝ` defines an involutive axis `u(α) = cos α · j + sin α · k` with
   `u(α)² = 1` and orthogonal idempotents `e±(α) = (1 ± u(α))/2` steered by `exp(i α/2)`.
-/

namespace CoquaternionPhaseGeometry
open PhaseQuat

/-- Unit 3-sphere `S³ ⊂ ℝ⁴`. -/
def OnUnitS3 (q : PhaseQuat) : Prop :=
  q.w ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2 = 1

/-- Flat Clifford Torus `𝕋² ⊂ S³`. -/
def OnCliffordTorus (q : PhaseQuat) : Prop :=
  q.w ^ 2 + q.x ^ 2 = 1 / 2 ∧ q.y ^ 2 + q.z ^ 2 = 1 / 2

theorem cliffordTorus_subset_unitS3 {q : PhaseQuat} (hq : OnCliffordTorus q) :
    OnUnitS3 q := by
  unfold OnUnitS3
  linarith [hq.1, hq.2]

/-- Forward Hinge Law: On `𝕋²`, `N_{cos θ}(q) = cos²(θ/2)` for all `θ ∈ ℝ`. -/
theorem normSq_on_cliffordTorus_eq_halfAngleCosSq (θ : ℝ) {q : PhaseQuat}
    (hq : OnCliffordTorus q) :
    normSq (phaseModulus θ) q = halfAngleCosSq θ := by
  rw [phaseModulus_eq_two_halfAngleCosSq_sub_one]
  unfold normSq
  rw [hq.1, hq.2]
  ring

/-- Bidirectional Characterization: On `S³`, `N_{cos θ}(q) = cos²(θ/2)` (whenever `sin(θ/2) ≠ 0`)
holds if and only if `q` lies on the Clifford Torus `𝕋²`. -/
theorem unitS3_normSq_eq_halfAngleCosSq_iff_cliffordTorus (θ : ℝ)
    (hsin : Real.sin (θ / 2) ≠ 0) {q : PhaseQuat} (hs3 : OnUnitS3 q) :
    normSq (phaseModulus θ) q = halfAngleCosSq θ ↔ OnCliffordTorus q := by
  constructor
  · intro hnorm
    rw [phaseModulus_eq_two_halfAngleCosSq_sub_one] at hnorm
    unfold normSq halfAngleCosSq at hnorm
    unfold OnUnitS3 at hs3
    have htrig : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (θ / 2)
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hsin
    have hyz_eq : Real.sin (θ / 2) ^ 2 * (2 * (q.y ^ 2 + q.z ^ 2) - 1) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hyz_eq with h0 | hyz
    · exact False.elim (hsin_sq h0)
    · refine ⟨?_, ?_⟩ <;> linarith
  · exact normSq_on_cliffordTorus_eq_halfAngleCosSq θ

/-- Coquaternion Light-Cone Equivalence (`μ = -1`, `θ = π`):
`𝕋² ⊂ S³` is the exact intersection of `S³` with the Coquaternion Null Cone `N_{-1}(q) = 0`. -/
theorem cliffordTorus_iff_unitS3_and_coquatNullCone (q : PhaseQuat) :
    OnCliffordTorus q ↔ (OnUnitS3 q ∧ normSq (-1) q = 0) := by
  unfold OnCliffordTorus OnUnitS3 normSq
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩ <;> linarith
  · rintro ⟨hs3, hnull⟩
    refine ⟨?_, ?_⟩ <;> linarith

/-- Steered hyperbolic unit generator `u(α) = cos α · j + sin α · k` in `ℍ̃`. -/
noncomputable def steeredAxis (α : ℝ) : PhaseQuat :=
  ⟨0, 0, Real.cos α, Real.sin α⟩

noncomputable def steeredIdemPos (α : ℝ) : PhaseQuat :=
  ⟨1 / 2, 0, Real.cos α / 2, Real.sin α / 2⟩

noncomputable def steeredIdemNeg (α : ℝ) : PhaseQuat :=
  ⟨1 / 2, 0, -Real.cos α / 2, -Real.sin α / 2⟩

/-- Full S¹ family of orthogonal dipolar idempotents in `ℍ̃` (`μ = -1`). -/
theorem steered_coquat_idempotent_family (α : ℝ) :
    mul (-1) (steeredAxis α) (steeredAxis α) = one ∧
    mul (-1) (steeredIdemPos α) (steeredIdemPos α) = steeredIdemPos α ∧
    mul (-1) (steeredIdemNeg α) (steeredIdemNeg α) = steeredIdemNeg α ∧
    mul (-1) (steeredIdemPos α) (steeredIdemNeg α) = zero ∧
    add (steeredIdemPos α) (steeredIdemNeg α) = one := by
  have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext <;> dsimp [mul, steeredAxis, one] <;> linarith
  · ext <;> dsimp [mul, steeredIdemPos] <;> linarith
  · ext <;> dsimp [mul, steeredIdemNeg] <;> linarith
  · ext <;> dsimp [mul, steeredIdemPos, steeredIdemNeg, zero] <;> linarith
  · ext <;> dsimp [add, steeredIdemPos, steeredIdemNeg, one] <;> ring

/-- Elliptic phase rotor `r(α/2) = cos(α/2) + i sin(α/2)` steers `j` into `u(α)` via conjugation. -/
theorem elliptic_rotor_steers_hyperbolic_axis (α : ℝ) :
    let r : PhaseQuat := ⟨Real.cos (α / 2), Real.sin (α / 2), 0, 0⟩
    mul (-1) r (mul (-1) unitJ (conj r)) = steeredAxis α := by
  intro r
  have hc : Real.cos α = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := by
    have h := Real.cos_two_mul (α / 2)
    have h2 : 2 * (α / 2) = α := by ring
    rw [h2] at h
    have hcs := Real.cos_sq_add_sin_sq (α / 2)
    linarith
  have hs : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    have h := Real.sin_two_mul (α / 2)
    have h2 : 2 * (α / 2) = α := by ring
    rw [h2] at h
    linarith
  ext <;> dsimp [r, mul, unitJ, conj, steeredAxis] <;> linarith

end CoquaternionPhaseGeometry
