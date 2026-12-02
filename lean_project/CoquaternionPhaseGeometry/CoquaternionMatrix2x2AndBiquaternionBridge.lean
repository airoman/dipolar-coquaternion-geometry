import CoquaternionPhaseGeometry.PhaseModulatedQuaternionAlgebra
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Module 3: Bijective `ℍ̃ ≅ Mat₂(ℝ)` Isomorphism & Universal Embedding into `Mat₂(ℂ)`

1. **Coquaternion Matrix Isomorphism (`μ = -1`):**
   `toRealMat2 : PhaseQuat → Matrix (Fin 2) (Fin 2) ℝ` is a bijective ring homomorphism
   with `det (toRealMat2 q) = normSq (-1) q`, identifying unit coquaternions with `SL(2, ℝ) = Sp(2, ℝ)`.
2. **Universal Biquaternion / Pauli Embedding (`∀ μ : ℝ`):**
   `toComplexMat2 μ : PhaseQuat → Matrix (Fin 2) (Fin 2) ℂ` embeds `ℍ(μ)` injectively
   into `Mat₂(ℂ) ≅ ℂ ⊗ ℍ ≅ Cℓ₃,₀(ℝ)` (Vía C) for **every** `μ ∈ ℝ` (including `μ = 0`),
   satisfying `det (toComplexMat2 μ q) = (normSq μ q : ℂ)`.
-/

namespace CoquaternionPhaseGeometry
open PhaseQuat

/-- Explicit `2×2` real matrix representation of Split Coquaternions `ℍ̃` (`μ = -1`). -/
def toRealMat2 (q : PhaseQuat) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![q.w + q.y, q.x - q.z;
    -q.x - q.z, q.w - q.y]

/-- Explicit inverse map `Mat₂(ℝ) → ℍ̃`. -/
noncomputable def ofRealMat2 (M : Matrix (Fin 2) (Fin 2) ℝ) : PhaseQuat :=
  ⟨ (M 0 0 + M 1 1) / 2,
    (M 0 1 - M 1 0) / 2,
    (M 0 0 - M 1 1) / 2,
   -(M 0 1 + M 1 0) / 2 ⟩

theorem ofRealMat2_toRealMat2 (q : PhaseQuat) :
    ofRealMat2 (toRealMat2 q) = q := by
  ext <;> simp [ofRealMat2, toRealMat2] <;> ring

theorem toRealMat2_ofRealMat2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    toRealMat2 (ofRealMat2 M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toRealMat2, ofRealMat2] <;> ring

theorem toRealMat2_one :
    toRealMat2 one = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toRealMat2, one]

theorem toRealMat2_mul (p q : PhaseQuat) :
    toRealMat2 (mul (-1) p q) = toRealMat2 p * toRealMat2 q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toRealMat2, mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem det_toRealMat2_eq_coquat_normSq (q : PhaseQuat) :
    Matrix.det (toRealMat2 q) = normSq (-1) q := by
  rw [Matrix.det_fin_two]
  simp [toRealMat2, normSq]
  ring

/-- Universal `2×2` complex matrix embedding `ℍ(μ) ↪ Mat₂(ℂ) ≅ ℂ ⊗ ℍ` for all `μ : ℝ`. -/
def toComplexMat2 (μ : ℝ) (q : PhaseQuat) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(q.w : ℂ) + Complex.I * q.x, (q.y : ℂ) + Complex.I * q.z;
    -(μ : ℂ) * ((q.y : ℂ) - Complex.I * q.z), (q.w : ℂ) - Complex.I * q.x]

theorem toComplexMat2_injective (μ : ℝ) :
    Function.Injective (toComplexMat2 μ) := by
  intro p q hpq
  have h00 : (toComplexMat2 μ p) 0 0 = (toComplexMat2 μ q) 0 0 := by rw [hpq]
  have h01 : (toComplexMat2 μ p) 0 1 = (toComplexMat2 μ q) 0 1 := by rw [hpq]
  simp [toComplexMat2] at h00 h01
  have hw := congrArg Complex.re h00
  have hx := congrArg Complex.im h00
  have hy := congrArg Complex.re h01
  have hz := congrArg Complex.im h01
  simp at hw hx hy hz
  ext <;> assumption

theorem toComplexMat2_one (μ : ℝ) :
    toComplexMat2 μ one = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toComplexMat2, one]

theorem toComplexMat2_mul (μ : ℝ) (p q : PhaseQuat) :
    toComplexMat2 μ (mul μ p q) = toComplexMat2 μ p * toComplexMat2 μ q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toComplexMat2, mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    apply Complex.ext <;> simp <;> ring

theorem det_toComplexMat2_eq_normSq (μ : ℝ) (q : PhaseQuat) :
    Matrix.det (toComplexMat2 μ q) = (normSq μ q : ℂ) := by
  rw [Matrix.det_fin_two]
  dsimp [toComplexMat2, normSq]
  apply Complex.ext <;> simp [sq] <;> ring

end CoquaternionPhaseGeometry
