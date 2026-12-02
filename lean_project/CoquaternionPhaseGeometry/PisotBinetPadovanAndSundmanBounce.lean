import CoquaternionPhaseGeometry.CoquaternionMatrix2x2AndBiquaternionBridge
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Module 14: Pisot–Cassini–Padovan Matrix Recurrences & Singularity-Free Sundman Bounce

1. **Fibonacci–Cassini Hyperbolic Determinant Law in `Mat₂(ℝ) ≅ ℍ̃`:**
   For `Q = !![1, 1; 1, 0]`, `det(Qⁿ) = (-1)ⁿ`, encoding the exact discrete light-cone
   alternation `F_{n+1} F_{n-1} - F_n² = (-1)ⁿ`.
2. **Padovan / Plastic Cubic (`P(x) = x³ - x - 1`, `Δ = -23 < 0`):**
   Certifies strict sign change `P(13/10) < 0 < P(14/10)` enclosing the plastic constant
   `ρ ≈ 1.324718` and exact depressed cubic discriminant `-4(-1)³ - 27(-1)² = -23 < 0`
   (guaranteeing 1 real hyperbolic mode + 2 complex conjugate rotational modes).
3. **Singularity-Free Sundman Scale Bounce (`a(τ) = √(a₀² + v₀² τ²)`):**
   For any `a₀ > 0`, `a(τ) ≥ a₀ > 0` for all `τ ∈ ℝ` (zero `a → 0` blow-up), `a(-τ) = a(τ)`
   (exact time-reversal symmetry), and `a(τ)² - v₀² τ² = a₀²` (exact hyperbolic invariant).
-/

namespace CoquaternionPhaseGeometry

def fibMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1;
     1, 0]

theorem det_fibMatrix_pow (n : ℕ) :
    Matrix.det (fibMatrix ^ n) = (-1 : ℝ) ^ n := by
  rw [Matrix.det_pow, Matrix.det_fin_two]
  dsimp [fibMatrix]
  norm_num

/-- Plastic / Padovan polynomial `P(x) = x³ - x - 1`. -/
def plasticPoly (x : ℝ) : ℝ := x ^ 3 - x - 1

theorem plasticPoly_enclosure_and_negative_discriminant :
    plasticPoly (13 / 10) < 0 ∧
    0 < plasticPoly (14 / 10) ∧
    (-4 : ℤ) * (-1) ^ 3 - 27 * (-1) ^ 2 = -23 ∧
    (-23 : ℤ) < 0 := by
  unfold plasticPoly
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Regularized Sundman–Friedmann bounce scale `a(τ) = √(a₀² + v₀² τ²)`. -/
noncomputable def sundmanBounceScale (a0 v0 τ : ℝ) : ℝ :=
  Real.sqrt (a0 ^ 2 + v0 ^ 2 * τ ^ 2)

theorem sundmanBounce_strictly_pos_even_and_hyperbolic (a0 v0 τ : ℝ) (ha0 : 0 < a0) :
    a0 ≤ sundmanBounceScale a0 v0 τ ∧
    0 < sundmanBounceScale a0 v0 τ ∧
    sundmanBounceScale a0 v0 (-τ) = sundmanBounceScale a0 v0 τ ∧
    sundmanBounceScale a0 v0 τ ^ 2 - v0 ^ 2 * τ ^ 2 = a0 ^ 2 := by
  unfold sundmanBounceScale
  have hge : a0 ^ 2 ≤ a0 ^ 2 + v0 ^ 2 * τ ^ 2 := by
    have hv : 0 ≤ v0 ^ 2 * τ ^ 2 := by positivity
    linarith
  have hle : a0 ≤ Real.sqrt (a0 ^ 2 + v0 ^ 2 * τ ^ 2) := by
    calc
      a0 = Real.sqrt (a0 ^ 2) := (Real.sqrt_sq ha0.le).symm
      _ ≤ Real.sqrt (a0 ^ 2 + v0 ^ 2 * τ ^ 2) := Real.sqrt_le_sqrt hge
  have hsq : Real.sqrt (a0 ^ 2 + v0 ^ 2 * τ ^ 2) ^ 2 = a0 ^ 2 + v0 ^ 2 * τ ^ 2 :=
    Real.sq_sqrt (by positivity)
  refine ⟨hle, lt_of_lt_of_le ha0 hle, ?_, ?_⟩
  · congr 1; ring
  · linarith [hsq]

end CoquaternionPhaseGeometry
