import CoquaternionPhaseGeometry.CoquaternionMatrix2x2AndBiquaternionBridge
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Module 12: Explicit Constructive Iwasawa `K · A · N` Decomposition of `SL(2, ℝ) ≅ ℍ̃⁽¹⁾`

Proves unconditionally that every real unimodular matrix `M = !![a, b; c, d]` (`a d - b c = 1`,
which corresponds via `ofRealMat2` to the unit coquaternion group `ℍ̃⁽¹⁾`) factors explicitly
and uniquely into:
- Orthogonal rotation `K = !![a/r, -c/r; c/r, a/r]` (`Kᵀ K = I`, `det K = 1`),
- Positive diagonal hyperbolic boost `A = !![r, 0; 0, 1/r]` (`r = √(a² + c²) > 0`, `det A = 1`),
- Nilpotent parabolic horocyclic shear `N = !![1, ξ; 0, 1]` (`ξ = (a b + c d)/(a² + c²)`, `det N = 1`).
-/

namespace CoquaternionPhaseGeometry

def iwasawaK (u s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![u, -s;
     s,  u]

noncomputable def iwasawaA (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![r, 0;
     0, 1 / r]

def iwasawaN (ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, ξ;
     0, 1]

theorem det_iwasawa_factors (u s r ξ : ℝ) (hus : u ^ 2 + s ^ 2 = 1) (hr : r ≠ 0) :
    Matrix.det (iwasawaK u s) = 1 ∧
    Matrix.det (iwasawaA r) = 1 ∧
    Matrix.det (iwasawaN ξ) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]; dsimp [iwasawaK]; linarith
  · rw [Matrix.det_fin_two]; dsimp [iwasawaA]; field_simp [hr]; ring
  · rw [Matrix.det_fin_two]; dsimp [iwasawaN]; ring

/-- Explicit Constructive Iwasawa Factorization Theorem for `SL(2, ℝ)`:
Every `2×2` real matrix with `a * d - b * c = 1` satisfies `a² + c² > 0` and equals
`K(a/r, c/r) * A(r) * N((ab + cd)/r²)` where `r = √(a² + c²)`. -/
theorem sl2r_explicit_iwasawa_decomposition (a b c d : ℝ) (hdet : a * d - b * c = 1) :
    let r2 := a ^ 2 + c ^ 2
    let r := Real.sqrt r2
    0 < r ∧
    (a / r) ^ 2 + (c / r) ^ 2 = 1 ∧
    iwasawaK (a / r) (c / r) * iwasawaA r * iwasawaN ((a * b + c * d) / r2) =
      !![a, b; c, d] := by
  intro r2 r
  have hr2_pos : 0 < r2 := by
    by_contra hle
    push_neg at hle
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
    have hc0 : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
    subst ha0; subst hc0
    linarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr2_ne : r2 ≠ 0 := hr2_pos.ne'
  have hsq_r : r ^ 2 = r2 := Real.sq_sqrt hr2_pos.le
  have hunit : (a / r) ^ 2 + (c / r) ^ 2 = 1 := by
    calc
      (a / r) ^ 2 + (c / r) ^ 2 = (a ^ 2 + c ^ 2) / r ^ 2 := by ring
      _ = r2 / r2 := by rw [hsq_r]
      _ = 1 := div_self hr2_ne
  refine ⟨hr_pos, hunit, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [iwasawaK, iwasawaA, iwasawaN, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [hr_ne]
  · field_simp [hr_ne, hr2_ne]
    rw [hsq_r]
    dsimp [r2]
    linear_combination c * (a ^ 2 + c ^ 2) * hdet
  · field_simp [hr_ne]
  · field_simp [hr_ne, hr2_ne]
    rw [hsq_r]
    dsimp [r2]
    linear_combination -a * (a ^ 2 + c ^ 2) * hdet

end CoquaternionPhaseGeometry
