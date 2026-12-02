import CoquaternionPhaseGeometry.PhaseModulatedQuaternionAlgebra

/-!
# Module 7: Parametric 8D Cayley–Dickson Octonions `𝕆(μ₁, μ₂)` & Higher Clifford `S³ × S³ ⊂ S⁷`

Ascends to Vía C's 8-dimensional octonionic level by doubling `PhaseQuat` with two
independent phase moduli `(μ₁, μ₂)`:
- `(μ₁, μ₂) = (+1, +1)`: Compact Octonions `𝕆` (norm `(8,0)` on `S⁷`, holonomy `G₂ ⊂ SO(7)`)
- `(μ₁, μ₂) = (+1, -1)` or `(-1, ±1)`: Split-Octonions `𝕆̃` (signature `(4,4)`, `G_{2(2)} ⊂ SO(3,4)`)
Proves:
1. **Degen–Zorn 8-Square Norm Multiplicativity** `octNormSq μ₁ μ₂ (x * y) = octNormSq μ₁ μ₂ x * octNormSq μ₁ μ₂ y` for ALL `μ₁, μ₂ ∈ ℝ`.
2. **Exact Conjugate Alternativity** `x * conj(x) = (octNormSq x, 0)`.
3. **Genuine Non-Associativity Witness** when `μ₁ ≠ 0 ∧ μ₂ ≠ 0` (`(e₁ e₂) e₄ ≠ e₁ (e₂ e₄)`).
4. **6D Higher Clifford Manifold on `S⁷`:** In Split-Octonions `(μ₁ = 1, μ₂ = -1)`,
   `S⁷ ∩ {N_{1,-1} = 0}` is the balanced product `S³(1/√2) × S³(1/√2)`.
-/

namespace CoquaternionPhaseGeometry
open PhaseQuat

@[ext]
structure PhaseOct where
  a : PhaseQuat
  b : PhaseQuat

namespace PhaseOct

def zero : PhaseOct := ⟨PhaseQuat.zero, PhaseQuat.zero⟩
def one : PhaseOct := ⟨PhaseQuat.one, PhaseQuat.zero⟩

def conj (x : PhaseOct) : PhaseOct :=
  ⟨PhaseQuat.conj x.a, PhaseQuat.neg x.b⟩

/-- Parametric Cayley–Dickson multiplication `(a, b) * (c, d) = (ac - μ₂ d̄ b, da + b c̄)`. -/
def mul (μ₁ μ₂ : ℝ) (x y : PhaseOct) : PhaseOct :=
  ⟨ PhaseQuat.sub (PhaseQuat.mul μ₁ x.a y.a)
                  (PhaseQuat.smul μ₂ (PhaseQuat.mul μ₁ (PhaseQuat.conj y.b) x.b)),
    PhaseQuat.add (PhaseQuat.mul μ₁ y.b x.a)
                  (PhaseQuat.mul μ₁ x.b (PhaseQuat.conj y.a)) ⟩

/-- 8-dimensional quadratic norm `N_{μ₁,μ₂}(a, b) = N_{μ₁}(a) + μ₂ N_{μ₁}(b)`. -/
def normSq (μ₁ μ₂ : ℝ) (x : PhaseOct) : ℝ :=
  PhaseQuat.normSq μ₁ x.a + μ₂ * PhaseQuat.normSq μ₁ x.b

theorem mul_conj_eq_normSq (μ₁ μ₂ : ℝ) (x : PhaseOct) :
    mul μ₁ μ₂ x (conj x) = ⟨PhaseQuat.scalar (normSq μ₁ μ₂ x), PhaseQuat.zero⟩ := by
  ext <;> simp [mul, conj, normSq, PhaseQuat.sub, PhaseQuat.add, PhaseQuat.smul,
    PhaseQuat.mul, PhaseQuat.conj, PhaseQuat.neg, PhaseQuat.normSq,
    PhaseQuat.scalar, PhaseQuat.zero] <;> ring

/-- Universal 8D Degen–Zorn Norm Multiplicativity for ALL `μ₁, μ₂ : ℝ`. -/
theorem normSq_mul (μ₁ μ₂ : ℝ) (x y : PhaseOct) :
    normSq μ₁ μ₂ (mul μ₁ μ₂ x y) = normSq μ₁ μ₂ x * normSq μ₁ μ₂ y := by
  simp [normSq, mul, PhaseQuat.normSq, PhaseQuat.sub, PhaseQuat.add,
    PhaseQuat.smul, PhaseQuat.mul, PhaseQuat.conj]
  ring

/-- Canonical basis units `e₁ = (i, 0)`, `e₂ = (j, 0)`, `e₄ = (0, 1)`. -/
def e1 : PhaseOct := ⟨unitI, PhaseQuat.zero⟩
def e2 : PhaseOct := ⟨unitJ, PhaseQuat.zero⟩
def e4 : PhaseOct := ⟨PhaseQuat.zero, PhaseQuat.one⟩

/-- Explicit non-associativity `(e₁ e₂) e₄ ≠ e₁ (e₂ e₄)` (they are opposite signs `±(0, k)`!). -/
theorem octonion_nonassociative :
    ∀ μ₁ μ₂ : ℝ,
      mul μ₁ μ₂ (mul μ₁ μ₂ e1 e2) e4 ≠ mul μ₁ μ₂ e1 (mul μ₁ μ₂ e2 e4) := by
  intro μ₁ μ₂ h
  have hbz : (mul μ₁ μ₂ (mul μ₁ μ₂ e1 e2) e4).b.z =
             (mul μ₁ μ₂ e1 (mul μ₁ μ₂ e2 e4)).b.z := by rw [h]
  simp [mul, e1, e2, e4, PhaseQuat.sub, PhaseQuat.add, PhaseQuat.smul,
    PhaseQuat.mul, PhaseQuat.conj, unitI, unitJ, PhaseQuat.one, PhaseQuat.zero] at hbz
  linarith

/-- Higher 6D Clifford Product `S³(1/√2) × S³(1/√2) ⊂ S⁷` as the Split-Octonion Light-Cone! -/
def OnUnitS7 (x : PhaseOct) : Prop :=
  PhaseQuat.normSq 1 x.a + PhaseQuat.normSq 1 x.b = 1

theorem splitOctonion_lightCone_on_S7_iff_balanced_S3xS3 (x : PhaseOct) :
    (OnUnitS7 x ∧ normSq 1 (-1) x = 0) ↔
    (PhaseQuat.normSq 1 x.a = 1 / 2 ∧ PhaseQuat.normSq 1 x.b = 1 / 2) := by
  unfold OnUnitS7 normSq
  constructor
  · rintro ⟨hs7, hnull⟩
    constructor <;> linarith
  · rintro ⟨ha, hb⟩
    constructor <;> linarith

end PhaseOct
end CoquaternionPhaseGeometry
