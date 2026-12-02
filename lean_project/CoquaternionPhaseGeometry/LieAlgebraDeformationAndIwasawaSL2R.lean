import CoquaternionPhaseGeometry.PhaseModulatedQuaternionAlgebra
import Mathlib.Data.Complex.Basic

/-!
# Module 5: Lie Algebra Deformation `𝔤_μ` (`𝔰𝔲(2) ↔ 𝔰𝔢(2) ↔ 𝔰𝔩(2,ℝ)`) & Möbius `SL(2,ℝ)` Action

1. **Jacobi Identity & Deformed Lie Structure Constants (`∀ μ : ℝ`):**
   With commutator `[A, B]_μ = A * B - B * A` and generators `E₁ = i/2, E₂ = j_μ/2, E₃ = k_μ/2`:
   - `[E₁, E₂]_μ = E₃`, `[E₃, E₁]_μ = E₂`, and `[E₂, E₃]_μ = μ E₁ = (2φ - 1) E₁`,
     smoothly interpolating `𝔰𝔲(2)` (`μ = +1`), `𝔰𝔢(2)` (`μ = 0`, Inönü–Wigner contraction),
     and `𝔰𝔩(2,ℝ) ≅ 𝔰𝔭(2,ℝ)` (`μ = -1`).
2. **Iwasawa Horocyclic Nilpotency & Upper-Half-Plane Möbius Isometry (`μ = -1`):**
   - `(i + k)² = 0` in `ℍ̃` (exact parabolic horocycle generator).
   - Every real matrix with `a d - b c = 1` preserves the Poincaré Upper Half-Plane `Im(τ) > 0`.
-/

namespace CoquaternionPhaseGeometry
open PhaseQuat

/-- Associator commutator `[A, B]_μ = A *_μ B - B *_μ A`. -/
def lieBracket (μ : ℝ) (a b : PhaseQuat) : PhaseQuat :=
  sub (mul μ a b) (mul μ b a)

theorem lieBracket_skew (μ : ℝ) (a b : PhaseQuat) :
    lieBracket μ a b = neg (lieBracket μ b a) := by
  ext <;> simp [lieBracket, sub, neg, mul] <;> ring

theorem lieBracket_jacobi (μ : ℝ) (a b c : PhaseQuat) :
    add (add (lieBracket μ (lieBracket μ a b) c)
             (lieBracket μ (lieBracket μ b c) a))
        (lieBracket μ (lieBracket μ c a) b) = zero := by
  ext <;> simp [lieBracket, add, sub, mul, zero] <;> ring

noncomputable def genE1 : PhaseQuat := smul (1 / 2) unitI
noncomputable def genE2 : PhaseQuat := smul (1 / 2) unitJ
noncomputable def genE3 : PhaseQuat := smul (1 / 2) unitK

/-- Unified Lie Bracket Deformation Law: `[E₁, E₂] = E₃`, `[E₃, E₁] = E₂`, `[E₂, E₃] = μ E₁`. -/
theorem deformed_lie_structure_constants (μ : ℝ) :
    lieBracket μ genE1 genE2 = genE3 ∧
    lieBracket μ genE3 genE1 = genE2 ∧
    lieBracket μ genE2 genE3 = smul μ genE1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext <;> simp [lieBracket, genE1, genE2, genE3, smul, sub, mul, unitI, unitJ, unitK] <;> ring)

/-- Iwasawa parabolic horocycle generator `N = i + k` is strictly nilpotent (`N² = 0`) in `ℍ̃`. -/
theorem coquat_iwasawa_horocycle_nilpotent :
    let nGen := add unitI unitK
    mul (-1) nGen nGen = zero ∧ nGen ≠ zero := by
  intro nGen
  constructor
  · ext <;> simp [nGen, add, mul, unitI, unitK, zero]
  · intro h
    have hx := congrArg PhaseQuat.x h
    simp [nGen, add, unitI, unitK, zero] at hx

/-- Fractional-linear Möbius action `(a τ + b) / (c τ + d)` imaginary-part identity
and strict preservation of the Poincaré Upper Half-Plane `Im(τ) > 0` for `a d - b c = 1`. -/
theorem moebius_uhp_im_identity (a b c d : ℝ) (τ : ℂ)
    (hden : (c : ℂ) * τ + (d : ℂ) ≠ 0) :
    (((a : ℂ) * τ + (b : ℂ)) / ((c : ℂ) * τ + (d : ℂ))).im =
      ((a * d - b * c) * τ.im) / Complex.normSq ((c : ℂ) * τ + (d : ℂ)) := by
  have hnorm_ne : Complex.normSq ((c : ℂ) * τ + (d : ℂ)) ≠ 0 :=
    (Complex.normSq_pos.mpr hden).ne'
  rw [Complex.div_im]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  field_simp [hnorm_ne]
  ring

theorem moebius_preserves_upper_half_plane (a b c d : ℝ) (τ : ℂ)
    (hdet : a * d - b * c = 1) (him : τ.im > 0) :
    (c : ℂ) * τ + (d : ℂ) ≠ 0 ∧
    (((a : ℂ) * τ + (b : ℂ)) / ((c : ℂ) * τ + (d : ℂ))).im > 0 := by
  have hden : (c : ℂ) * τ + (d : ℂ) ≠ 0 := by
    intro hzero
    have him0 := congrArg Complex.im hzero
    simp at him0
    rcases him0 with hc0 | htim0
    · subst hc0
      have hre0 := congrArg Complex.re hzero
      simp at hre0
      subst hre0
      linarith
    · linarith
  refine ⟨hden, ?_⟩
  rw [moebius_uhp_im_identity a b c d τ hden, hdet, one_mul]
  exact div_pos him (Complex.normSq_pos.mpr hden)

end CoquaternionPhaseGeometry
