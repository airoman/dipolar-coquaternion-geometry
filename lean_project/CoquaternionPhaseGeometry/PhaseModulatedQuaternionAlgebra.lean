import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Module 1: Phase-Modulated Quaternion Algebra `ℍ(μ)` Unifying `ℍ`, `ℍ₀`, and `ℍ̃`

Formalizes the 4-dimensional real associative algebra `PhaseQuat` parameterized by
`μ : ℝ` (with half-angle trigonometric parameterization `μ = cos θ = 2 cos²(θ/2) - 1`):
- `μ = +1` (`θ = 0`, `cos²(θ/2) = 1`): Hamilton Quaternions `ℍ` (`i² = j² = k² = -1`, `S³`)
- `μ =  0` (`θ = π/2`, `cos²(θ/2) = 1/2`): Semi-Quaternions `ℍ₀` (`i² = -1, j² = k² = 0`, `SE(2)`)
- `μ = -1` (`θ = π`, `cos²(θ/2) = 0`): Split Coquaternions `ℍ̃` (`i² = -1, j² = k² = +1`, `AdS₃ ≅ SL(2,ℝ)`)
-/

namespace CoquaternionPhaseGeometry

@[ext]
structure PhaseQuat where
  w : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

namespace PhaseQuat

def zero : PhaseQuat := ⟨0, 0, 0, 0⟩
def one : PhaseQuat := ⟨1, 0, 0, 0⟩
def unitI : PhaseQuat := ⟨0, 1, 0, 0⟩
def unitJ : PhaseQuat := ⟨0, 0, 1, 0⟩
def unitK : PhaseQuat := ⟨0, 0, 0, 1⟩

def scalar (r : ℝ) : PhaseQuat := ⟨r, 0, 0, 0⟩

def add (p q : PhaseQuat) : PhaseQuat :=
  ⟨p.w + q.w, p.x + q.x, p.y + q.y, p.z + q.z⟩

def sub (p q : PhaseQuat) : PhaseQuat :=
  ⟨p.w - q.w, p.x - q.x, p.y - q.y, p.z - q.z⟩

def neg (p : PhaseQuat) : PhaseQuat :=
  ⟨-p.w, -p.x, -p.y, -p.z⟩

def smul (c : ℝ) (p : PhaseQuat) : PhaseQuat :=
  ⟨c * p.w, c * p.x, c * p.y, c * p.z⟩

def conj (p : PhaseQuat) : PhaseQuat :=
  ⟨p.w, -p.x, -p.y, -p.z⟩

/-- Phase-modulated associative multiplication with modulus `μ : ℝ`. -/
def mul (μ : ℝ) (p q : PhaseQuat) : PhaseQuat :=
  ⟨ p.w * q.w - p.x * q.x - μ * (p.y * q.y + p.z * q.z),
    p.w * q.x + p.x * q.w + μ * (p.y * q.z - p.z * q.y),
    p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x,
    p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w ⟩

/-- Phase-modulated quadratic norm `N_μ(q) = (w² + x²) + μ(y² + z²)`. -/
def normSq (μ : ℝ) (p : PhaseQuat) : ℝ :=
  (p.w ^ 2 + p.x ^ 2) + μ * (p.y ^ 2 + p.z ^ 2)

/-- Half-angle squared-cosine weight `cos²(θ/2) ∈ [0, 1]`. -/
noncomputable def halfAngleCosSq (θ : ℝ) : ℝ :=
  Real.cos (θ / 2) ^ 2

/-- Structure modulus `μ(θ) = cos θ = 2 cos²(θ/2) - 1 ∈ [-1, 1]`. -/
noncomputable def phaseModulus (θ : ℝ) : ℝ :=
  Real.cos θ

theorem phaseModulus_eq_two_halfAngleCosSq_sub_one (θ : ℝ) :
    phaseModulus θ = 2 * halfAngleCosSq θ - 1 := by
  unfold phaseModulus halfAngleCosSq
  have h := Real.cos_two_mul (θ / 2)
  have h2 : 2 * (θ / 2) = θ := by ring
  rw [h2] at h
  linarith

theorem mul_assoc_all (μ : ℝ) (a b c : PhaseQuat) :
    mul μ (mul μ a b) c = mul μ a (mul μ b c) := by
  ext <;> simp [mul] <;> ring

theorem one_mul_all (μ : ℝ) (q : PhaseQuat) :
    mul μ one q = q := by
  ext <;> simp [mul, one]

theorem mul_one_all (μ : ℝ) (q : PhaseQuat) :
    mul μ q one = q := by
  ext <;> simp [mul, one]

theorem left_distrib_all (μ : ℝ) (a b c : PhaseQuat) :
    mul μ a (add b c) = add (mul μ a b) (mul μ a c) := by
  ext <;> simp [mul, add] <;> ring

theorem right_distrib_all (μ : ℝ) (a b c : PhaseQuat) :
    mul μ (add a b) c = add (mul μ a c) (mul μ b c) := by
  ext <;> simp [mul, add] <;> ring

theorem conj_anti_mul (μ : ℝ) (a b : PhaseQuat) :
    conj (mul μ a b) = mul μ (conj b) (conj a) := by
  ext <;> simp [conj, mul] <;> ring

theorem mul_conj_eq_scalar_normSq (μ : ℝ) (q : PhaseQuat) :
    mul μ q (conj q) = scalar (normSq μ q) := by
  ext <;> simp [mul, conj, scalar, normSq] <;> ring

theorem conj_mul_eq_scalar_normSq (μ : ℝ) (q : PhaseQuat) :
    mul μ (conj q) q = scalar (normSq μ q) := by
  ext <;> simp [mul, conj, scalar, normSq] <;> ring

/-- Universal Brahmagupta–Lagrange–Cockle norm multiplicativity for all `μ : ℝ`. -/
theorem normSq_mul (μ : ℝ) (p q : PhaseQuat) :
    normSq μ (mul μ p q) = normSq μ p * normSq μ q := by
  simp [normSq, mul]
  ring

/-- Generator laws: `i² = -1`, `i * j = k`, `j * i = -k`, and `j² = k² = -μ`. -/
theorem generator_laws (μ : ℝ) :
    mul μ unitI unitI = neg one ∧
    mul μ unitI unitJ = unitK ∧
    mul μ unitJ unitI = neg unitK ∧
    mul μ unitJ unitJ = scalar (-μ) ∧
    mul μ unitK unitK = scalar (-μ) ∧
    mul μ unitJ unitK = smul μ unitI := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext <;> simp [mul, unitI, unitJ, unitK, one, neg, scalar, smul])

/-- Three canonical specializations at `θ = 0` (`ℍ`), `θ = π/2` (`ℍ₀`), and `θ = π` (`ℍ̃`),
plus nilpotent ideal `(y j + z k)² = 0` at the critical boundary `μ = 0`. -/
theorem three_regime_unification (y z : ℝ) :
    phaseModulus 0 = 1 ∧
    phaseModulus (Real.pi / 2) = 0 ∧
    phaseModulus Real.pi = -1 ∧
    mul 0 ⟨0, 0, y, z⟩ ⟨0, 0, y, z⟩ = zero := by
  refine ⟨Real.cos_zero, Real.cos_pi_div_two, Real.cos_pi, ?_⟩
  ext <;> simp [mul, zero]

end PhaseQuat
end CoquaternionPhaseGeometry
