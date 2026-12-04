# Dipolar Coquaternion Geometry (`dipolar-coquaternion-geometry`)

[![Lean 4 CI](https://github.com/airoman/dipolar-coquaternion-geometry/actions/workflows/lean_ci.yml/badge.svg)](.github/workflows/lean_ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24741396.svg)](https://doi.org/10.5281/zenodo.24741396)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean_4-v4.36.0_Mathlib4-success)](#5-formal-verification-in-lean-4-all-16-modules-0-sorry)
[![Shaders](https://img.shields.io/badge/GPU_Shaders-GLSL_%7C_HLSL_%7C_WGSL_%7C_CUDA-00b4d8)](#4-production-gpu-shaders--interactive-application-demos)
[![Series](https://img.shields.io/badge/Series-Dipolar_Geometry-blueviolet)](#6-dipolar-geometry-series)

### *Phase-Modulated Hypercomplex Algebras $`\mathbb{H}(\mu)`$, Zero-Trig `sqrt`-Free 3D Inverse Kinematics & Skeletal Skinning, Zero-`NaN` Light-Cone Shaders, Adaptive-Curvature Geometric AI, and Information Geometry — Machine-Verified in Lean 4*

**Formal Verification:** Lean 4 v4.36.0 + Mathlib4 (`16` thematic modules + root umbrella = `17` `.lean` files, `1,436` Lean LOC, `4,860` Lake jobs, `0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`, zero generated numerical tables)  
**Papers:** [English Markdown](papers/COQUATERNION_PHASE_GEOMETRY.md) · [English PDF](papers/COQUATERNION_PHASE_GEOMETRY.pdf) · [LaTeX (.tex)](papers/COQUATERNION_PHASE_GEOMETRY.tex) · [TeXLive Source Bundle (.tar.gz)](papers/coquaternion_phase_geometry_source.tar.gz) · [Español Markdown](papers/GEOMETRIA_COQUATERNIONICA_MODULADA_POR_FASE_ES.md) · [PDF Español](papers/GEOMETRIA_COQUATERNIONICA_MODULADA_POR_FASE_ES.pdf) · [Industry IK & Skinning Comparison & Benchmarks](docs/INDUSTRY_IK_AND_SKINNING_COMPARISON.md)  
**Interactive Browser Labs:** [1. 3D Skeletal Bones & Skinning](demo/01_skeletal_bones_ik_and_skinning.html) · [2. Zero-Trig 3D Inverse Kinematics Studio](demo/03_branchless_3d_inverse_kinematics_studio.html) · [3. Light-Cone Shader & AI Optimizer](demo/02_physics_ai_shader_and_manifold_lab.html) · [4. 3D Hopf & Clifford Hinge Explorer](demo/coquaternion_phase_explorer.html)

---

## 1. Practical Advantages Across 3D Graphics, Videogames, Robotics, Physics, AI & Visualization

Standard computational pipelines treat elliptic rotations ($`\mathbb{H}`$), planar rigid motions ($`\mathbb{H}_0`$), and hyperbolic/Lorentz boosts ($`\widetilde{\mathbb{H}}`$) as disconnected codebases riddled with angle-wrap resets, normalization square roots, and conditional guards. By coupling the continuous phase-modulated algebra $`\mathbb{H}(\mu)`$ ($`\mu = \cos\vartheta \in [-1, 1]`$) with dipolar Tikhonov regularization, this library delivers concrete, measurable improvements across six domains:

| Domain | Classical Failure Mode | Contribution in `dipolar-coquaternion-geometry` |
| :--- | :--- | :--- |
| **Videogames, 3D Animation & Skeletal Bones** | While Hamilton's unit quaternions $`\mathbb{H}`$ already avoid Euler $`\pm 90^\circ`$ gimbal lock via $`\mathrm{Ad}(-q)=\mathrm{Ad}(q)`$, standard engines still incur `SLERP` $`\sin\Omega = 0`$ (`0/0`) poles, `if (dot < 0)` branches, `1/sqrt` SFU calls, and **LBS "candy-wrapper" collapse** at $`180^\circ`$ twist. | **Branchless, `sqrt`-free rational rotor & skinning** $`R_{1,\varepsilon}(q, v) = \frac{N_1(q)}{N_1(q)^2+\varepsilon^2}(q v \bar{q})`$: uses **only `+`, `-`, `*`, `/`** (**0 `sqrt`**, **0 `if`**, **0 `atan2`**), preserves `100.00%` twist cross-section (`1.33×` iso-functional 4-bone skinning speedup vs. `if+sqrt` NLERP, **Module 10**). |
| **Robotics, 3D Inverse Kinematics (IK) & Drone Control** | Angle-based CCD/Jacobian IK suffers `acos(>1) -> NaN`, `atan2` $`\pm 180^\circ`$ "broken angle" wrap whips, $`180^\circ`$ collinear `cross == 0` freeze, and out-of-reach Jacobian oscillation. | **Zero-trig, `sqrt`-free Dipolar IK** $`q_\Delta = (\frac{1}{2}\Vert u+v\Vert ^2+\gamma^2,\; \eta u\times v)`$ ($`q_\Delta u \bar{q}_\Delta = N_1(q_\Delta)v`$), quadratic `S³` attractor $`\frac{2}{1+N_1}q`$, and Stumpff step (**Modules 1, 4, 10, 15**). |
| **GPU Shaders & SIMD Compute** (GLSL / HLSL / WGSL / CUDA) | Warp/wavefront divergence from `if` guards and `NaN`/`Inf` pixel fireflies when denominators vanish on antipodal midpoints ($`q=0`$) or null cones ($`N_{-1}(q)=0`$). | **100% ALU branchless** headers across 4 shader backends; certified `0 NaN` across the entire 3D Light-Cone $`w^2+x^2 = y^2+z^2`$ with sharp ceiling $`\le \frac{1}{2\varepsilon}`$ and exact Tikhonov conservation (**Module 6**). |
| **Physics, Relativistic Optics & Symplectic Simulation** | Disjoint formalisms for $`SU(2)`$ spinors, $`Sp(2,\mathbb{R})`$ squeezed-light / ABCD optical cavities, Lorentz boosts, and singular $`a \to 0`$ scale evolutions. | Bijective $`\widetilde{\mathbb{H}} \cong \mathrm{Mat}_2(\mathbb{R})`$, constructive global **Iwasawa $`K \cdot A \cdot N`$** factorization of $`SL(2,\mathbb{R})`$, 3rd-order Jerk orbital trichotomy $`\langle\gamma''',\gamma'\rangle = -\kappa_\mu\Vert \gamma'\Vert ^2`$, and smooth Sundman bounce $`a(\tau) \ge a_0 > 0`$ (**Modules 3–5, 11, 13**). |
| **Geometric AI, Deep Learning & Optimization** | Fixed-curvature Riemannian optimizers either stall on flat saddle plateaus (Euclidean/spherical) or overshoot narrow basins (hyperbolic); simplex boundaries $`1/(\phi(1-\phi))`$ blow up at $`\{0,1\}`$. | **Dynamic Phase Gearshift** $`\mu_{\mathrm{ctrl}}(u,v) = \frac{u^2-v^2}{u^2+v^2} \in [-1,1]`$ shifts $`k^2 = -\mu_{\mathrm{ctrl}}`$ smoothly from hyperbolic saddle-escape ($`\mu=-1`$) to spherical lock ($`\mu=+1`$), plus exact Fisher–Rao boundary cancellation $`4\phi(1-\phi)=\sin^2\theta`$ and memory Lyapunov stability (**Modules 6, 14**). |
| **Information Geometry & High-D Visualization** | Flat Euclidean embeddings distort periodic/hierarchical structures; in $`\mathbb{H}`$, all 120 icosians have uniform norm $`N_1 = 1`$, hiding internal shell hierarchy. | Proves $`\mathbb{T}^2 \subset S^3`$ is the **unique invariant hinge** of $`\mathbb{H}(\mu)`$, generalizes Hopf $`h_1^2 + \mu(h_2^2+h_3^2)=N_\mu^2`$, ascends to 8D octonions ($`S^3\times S^3 \subset S^7`$), and resolves $`2I`$ (`120-cell`) into exact golden shells $`\{0, \pm\varphi^{-1}/2, \pm\varphi/2, \pm 1\}`$ (**Modules 2, 7–9, 12**). |

> [!NOTE]
> **Classical Foundations vs. Formal & Engineering Synthesis Certified Here:**
> - **Classical Foundations:** Builds upon Hamilton's quaternions $`\mathbb{H}`$ (1844, which already eliminate Euler gimbal lock via the classical double cover $`\mathrm{Ad}(-q)=\mathrm{Ad}(q)`$), Cockle's coquaternions $`\widetilde{\mathbb{H}}`$ (1849), Inönü–Wigner Lie contractions (1953), parameterized Cayley–Dickson algebras, Iwasawa's $`SL(2,\mathbb{R})`$ decomposition, Hurwitz's 120 binary icosahedral units $`2I \subset S^3`$ (Poincaré 1904 / Coxeter 1973), and the classical Cauchy resolvent / rank-1 Tikhonov pseudoinverse $`s_\varepsilon(x) = \frac{x}{x^2+\varepsilon^2} = \Re\bigl(\frac{1}{x+i\varepsilon}\bigr)`$ (Tikhonov 1943).
> - **Synthesis & Applied Contributions Certified Here:** (1) Packaging Cauchy–Tikhonov regularization inside $`\mathbb{H}(\mu)`$ to yield zero-trig, branchless, `sqrt`-free 3D IK & skinning operators ($`q_\Delta`$, $`R_{\mu,\varepsilon}(q,v)`$) and a bounded 3D Light-Cone inverse $`\mathrm{inv}_{\mu,\varepsilon}(q)`$ (`0 NaN` across $`N_{-1}(q)=0`$); (2) the bidirectional characterization of the Clifford Torus $`\mathbb{T}^2 \subset S^3`$ as the unique invariant hinge $`N_{\cos\vartheta}(q) = \cos^2(\vartheta/2)`$ across $`\mathbb{H}(\mu)`$ and its coquaternionic pentagonal stratification of $`2I`$; (3) the complex-phasor curvature gearshift $`\mu_{\mathrm{ctrl}}(u,v)`$ and 3rd-order Jerk geodesic classifier; and (4) a complete 16-module Lean 4 + Mathlib4 formalization (`0 sorry`, standard axioms only) paired with GLSL/HLSL/WGSL/CUDA kernels and 15-trial `steady_clock` C++17/OpenMP benchmarks (`1.91×` vs. transcendental SLERP at DRAM parity with `sqrt`-NLERP, `1.31×` vs. Melax CCD in 3D IK, and `1.33×` iso-functional 4-bone skinning speedup on AMD Ryzen 7 7700X, 16 threads, GCC 15.2).

---

## 2. Live HD Animations (100% Reproducible via Pure Python + FFmpeg)

### 2.1 Videogames, Robotics & 3D Bones: Eliminating `±180°` Euler Whip & LBS "Candy-Wrapper" Collapse
> **Telemetry:** Left: 3-bone robotic/character arm sweeping $`164^\circ \to 196^\circ`$ across the $`\pm 180^\circ`$ cut—naïve Euler `atan2` interpolation whips $`328^\circ`$ backwards (red), while the branchless Dipolar Rotor tracks the direct arc linearly with `0 if` and `0 sqrt` (green). Right: $`178^\circ`$ forearm mesh twist—Linear Blend Skinning collapses at the midpoint (red), while Dipolar Rotor Skinning preserves volume identically (green).
<p align="center">
  <img src="figures/animations/02_skeletal_bones_and_skinning_no_180_flip.gif" width="100%" alt="3D Skeletal Bones and Skinning No 180 Flip Animation"/>
</p>

### 2.2 5-Joint 3D Spatial Inverse Kinematics (IK): Eliminating "Broken Angle" Wraps & `acos` Singularities
> **Telemetry:** 5-link 3D robotic/character arm tracking a spatial target weaving across the rear $`\pm 180^\circ`$ seam. Classical `atan2`/`acos` IK suffers repeated angular wrap snaps (red oscilloscope spikes), whereas the zero-trig, `sqrt`-free Dipolar Rotor IK (`Module 15`) tracks smoothly using **only `+`, `-`, `*`, `/`** (flat emerald line).
<p align="center">
  <img src="figures/animations/05_dipolar_3d_ik_vs_broken_angles.gif" width="100%" alt="5-Joint 3D Inverse Kinematics Zero-Trig Dipolar Rotor vs Broken Angles"/>
</p>

### 2.3 Continuous Deformation $`\mathbb{H}(\mu)`$: Sphere $`S^3`$ $`\leftrightarrow`$ Cylinder $`SE(2)`$ $`\leftrightarrow`$ Hyperboloid $`\mathrm{AdS}_3`$ Around $`\mathbb{T}^2`$
> **Telemetry:** Sweeping $`\vartheta: 0^\circ \to 90^\circ \to 180^\circ`$ deforms $`j_\mu^2 = k_\mu^2 = -\cos\vartheta`$ from compact $`S^3`$ (cyan) through planar $`SE(2)`$ (purple) to hyperbolic $`\mathrm{AdS}_3`$ (coral), while the gold Clifford Torus $`\mathbb{T}^2`$ remains the invariant geometric hinge satisfying $`N_{\cos\vartheta}(\mathbb{T}^2) = \cos^2(\vartheta/2)`$.
<p align="center">
  <img src="figures/animations/01_clifford_hinge_deformation.gif" width="100%" alt="Clifford Hinge Continuous Deformation Animation"/>
</p>

### 2.4 Physics & GPU Shaders: Relativistic Coquaternion Light-Cone Stress Test (`0 NaN`)
> **Telemetry:** Left: Naïve coquaternion inverse $`q^{-1} = \bar{q}/N_{-1}(q)`$ explodes into magenta `NaN`/`Inf` fault bands along the 3D light cone $`w^2+x^2 = y^2+z^2`$. Right: Branchless Dipolar inverse $`\mathrm{inv}_{-1,\varepsilon}(q)`$ stays smooth and strictly bounded by $`1/(2\varepsilon)`$ everywhere.
<p align="center">
  <img src="figures/animations/03_lorentz_lightcone_zero_nan_shader.gif" width="100%" alt="Lorentz Coquaternion Light-Cone Zero NaN Shader Animation"/>
</p>

### 2.5 Geometric AI & Optimization: Escaping Saddle Plateaus via Dynamic Phase Gearshift $`\mu_{\mathrm{ctrl}}(u,v)`$
> **Telemetry:** Standard fixed-curvature gradient descent stalls on the non-convex saddle plateau (red), whereas the Phase-Gearshift optimizer shifts $`\mu_{\mathrm{ctrl}}(u,v) \to -1`$ ($`k^2 = +1`$, hyperbolic boost) to cross the flat saddle rapidly and shifts toward $`\mu_{\mathrm{ctrl}} > 0`$ (spherical damping) into the global minimum (green).
<p align="center">
  <img src="figures/animations/04_ai_phase_gearshift_optimizer.gif" width="100%" alt="Geometric AI Phase Gearshift Optimizer Animation"/>
</p>

---

## 3. Core Mathematical Unification

For $`q = (w, x, y, z) = w + x i + y j_\mu + z k_\mu \in \mathbb{H}(\mu)`$ with $`\mu = \cos\vartheta = 2\cos^2(\vartheta/2) - 1 \in [-1, 1]`$:

$$i^2 = -1, \qquad i j_\mu = -j_\mu i = k_\mu, \qquad j_\mu^2 = k_\mu^2 = -\mu, \qquad N_\mu(q) = (w^2 + x^2) + \mu(y^2 + z^2),$$

satisfying exact associativity, universal norm multiplicativity $`N_\mu(pq) = N_\mu(p)N_\mu(q)`$, injective embedding into $`\mathrm{Mat}_2(\mathbb{C})`$, parametric Hopf fibration $`h_1(\mu,q)^2 + \mu(h_2(q)^2 + h_3(q)^2) = N_\mu(q)^2`$, and 8D Cayley–Dickson octonionic composition $`N_{\mu_1,\mu_2}(xy) = N_{\mu_1,\mu_2}(x)N_{\mu_1,\mu_2}(y)`$.

![Figure 1: Phase-Modulated Algebra H(mu) Around the Invariant Clifford Torus](figures/fig1_phase_modulated_clifford_hinge.svg)

![Figure 2: Branchless Rotor vs. 180-Degree Wrap Reset and 2I Coquaternionic Shells](figures/fig2_branchless_rotor_and_icosian_shells.svg)

---

## 4. Production GPU Shaders & Interactive Application Demos

| Asset | Backend / Stack | Ready-to-Use Capabilities |
| :--- | :--- | :--- |
| [`dipolar_coquaternion_kinematics.glsl`](shaders/dipolar_coquaternion_kinematics.glsl) | **GLSL** (Vulkan / OpenGL / WebGL2 / Godot) | `dipolarRotorTransform`, `dipolarSkinning2Bone`, `dipolarInv`, `dipolarPhaseGearshift`, `dipolarStumpffStep` |
| [`dipolar_coquaternion_kinematics.hlsl`](shaders/dipolar_coquaternion_kinematics.hlsl) | **HLSL** (DirectX 12 / Unreal 5 / Unity) | `DipolarRotorTransform`, `DipolarSkinning2Bone`, `DipolarInv`, `DipolarParametricHopf` |
| [`dipolar_coquaternion_kinematics.wgsl`](shaders/dipolar_coquaternion_kinematics.wgsl) | **WGSL** (WebGPU) | Branchless `sqrt`-free 3D bone skinning & coquaternion light-cone transforms |
| [`dipolar_coquaternion_kinematics.cuh`](shaders/dipolar_coquaternion_kinematics.cuh) | **CUDA / HIP / C++17** | Header-only `__host__ __device__` robotics, physics & geometric AI kernels |
| [`01_skeletal_bones_ik_and_skinning.html`](demo/01_skeletal_bones_ik_and_skinning.html) | **HTML5 Interactive Lab** (0 deps) | Live 3-bone robotic arm crossing $`\pm 180^\circ`$ + shaded 3D $`180^\circ`$ forearm mesh twist (LBS vs. Dipolar Skinning) |
| [`03_branchless_3d_inverse_kinematics_studio.html`](demo/03_branchless_3d_inverse_kinematics_studio.html) | **HTML5 Interactive Lab** (0 deps) | 5-joint 3D Spatial IK Studio (`0 acos`, `0 atan2`, `0 sqrt`, `0 if`) vs. classical broken-angle wraps + live oscilloscope |
| [`bench_100k_skeletons.cpp`](benchmarks/bench_100k_skeletons.cpp) | **CPU C++17 + dGPU/iGPU Vulkan** | CPU (Ryzen 7 7700X, 16T): **1.91×** vs. SLERP (`806 M/s`), **1.31×** 3D IK vs. Melax (`1,063 M/s`, `0 NaN`), **1.33×** 4-bone skinning (`791 M/s`). Vulkan `1.4` GPU (`RTX 5060 Ti` dGPU `16.78M×64` + `AMD Radeon` iGPU `4.19M×16`, `25` paired trials): **SIMT parity (`1.00×–1.13×` dGPU / `0.96×` iGPU)** vs. predicated simple `if` (`CSEL`, adding $`C^\infty`$ smoothness & Tikhonov unity); **`1.82×` dGPU (`305.71 Gblend/s`) / `1.98×` iGPU** vs. SFU SLERP; **`3.04×–3.23×` dGPU / `2.24×–2.59×` iGPU** vs. multi-regime SFU light-cone guards |
| [`02_physics_ai_shader_and_manifold_lab.html`](demo/02_physics_ai_shader_and_manifold_lab.html) | **HTML5 Interactive Lab** (0 deps) | Live Coquaternion Light-Cone `NaN` vs. Dipolar shader + Non-convex AI Phase-Gearshift optimizer |
| [`coquaternion_phase_explorer.html`](demo/coquaternion_phase_explorer.html) | **HTML5 Interactive Lab** (0 deps) | Real-time 3D $`\vartheta \in [0^\circ, 180^\circ]`$ Hopf surface & Clifford Torus hinge explorer |

---

## 5. Formal Verification in Lean 4 (All 16 Modules, `0 sorry`)

| # | Module (`lean_project/CoquaternionPhaseGeometry/`) | Core Machine-Verified Theorems |
| :-: | :--- | :--- |
| **1** | `PhaseModulatedQuaternionAlgebra.lean` | Associativity, generator laws $`j_\mu^2 = k_\mu^2 = -\mu`$, and 4-square norm multiplicativity $`N_\mu(pq) = N_\mu(p)N_\mu(q)`$ |
| **2** | `CliffordTorusUniversalHingeAndIdempotents.lean` | $`N_{\cos\vartheta}(q) = \cos^2(\vartheta/2) \iff q \in \mathbb{T}^2`$, $`\mathbb{T}^2 = S^3 \cap \{N_{-1}=0\}`$, & $`S^1`$-steered idempotents |
| **3** | `CoquaternionMatrix2x2AndBiquaternionBridge.lean` | Bijective $`\widetilde{\mathbb{H}} \cong \mathrm{Mat}_2(\mathbb{R})`$ & universal injective embedding $`\mathbb{H}(\mu) \hookrightarrow \mathrm{Mat}_2(\mathbb{C})`$ |
| **4** | `GeodesicExponentialCasimirAndJerkTrichotomy.lean` | Elliptic, parabolic, and hyperbolic unit geodesics & Jerk trichotomy $`\langle \gamma''', \gamma' \rangle = -\kappa_\mu \Vert \gamma'\Vert ^2`$ |
| **5** | `LieAlgebraDeformationAndIwasawaSL2R.lean` | Jacobi identity, $`[E_2, E_3]_\mu = \mu E_1`$, nilpotent horocycle $`(i+k)^2 = 0`$, & Möbius UHP invariance |
| **6** | `DynamicPhaseGearshiftAndLightConeRegularizer.lean` | Continuous control modulus $`\mu_{\mathrm{ctrl}}(u,v) = (u^2-v^2)/(u^2+v^2)`$ & Tikhonov Light-Cone inverse |
| **7** | `OctonionicCayleyDicksonAndHigherCliffordS7.lean` | 8D Cayley–Dickson $`\mathbb{O}(\mu_1,\mu_2)`$, Degen–Zorn norm multiplicativity & $`S^3 \times S^3 \subset S^7`$ Light-Cone |
| **8** | `IcosianGamma120AndPentagonalStratification.lean` | Binary icosahedral $`2I`$ (`120-cell`), Hurwitz units on $`\mathbb{T}^2`$, & golden shells $`\pm\varphi/2, \pm\varphi^{-1}/2`$ |
| **9** | `ParametricHopfFibrationSphereConeHyperboloid.lean` | Parametric Hopf law $`h_1^2 + \mu(h_2^2 + h_3^2) = N_\mu(q)^2`$ & exact $`U(1)`$ fiber gauge invariance |
| **10** | `BranchlessRotorKinematicsNoWrapNoGimbal.lean` | $`\mathrm{Ad}_\mu(-q,v) = \mathrm{Ad}_\mu(q,v)`$, `sqrt`-free chordal dipolar rotor, smooth $`180^\circ`$ turn & Stumpff step |
| **11** | `IwasawaKANDecompositionSL2R.lean` | Constructive global Iwasawa factorization $`M = K \cdot A \cdot N`$ for all $`M \in SL(2,\mathbb{R})`$ |
| **12** | `PoincareDodecahedralSpaceAndPentagonalTwist.lean` | $`S^3`$ group closure, order-6 Hurwitz cycle $`h^3 = -1`$, & pentagonal polynomial $`4(\varphi/2)^2 - 2(\varphi/2) - 1 = 0`$ |
| **13** | `PisotBinetPadovanAndSundmanBounce.lean` | Fibonacci–Cassini $`\det(Q^n) = (-1)^n`$, Padovan cubic $`\Delta = -23 < 0`$, & Sundman bounce $`a(\tau) \ge a_0 > 0`$ |
| **14** | `AngularFisherMetricAndMemoryLyapunov.lean` | Exact Fisher–Rao boundary cancellation $`4\phi(1-\phi) = \sin^2\theta`$ & non-Markovian memory Lyapunov law |
| **15** | `DipolarInverseKinematicsZeroTrig.lean` | Zero-trig 3D IK $`q_\Delta u \bar{q}_\Delta = N_1(q_\Delta)v`$, **exact $`180^\circ`$ antipodal `iff` equatorial classification & canonical `SO(3)` vanishing obstruction**, & **`2^K` double-exponential `S³` contraction (`∀ K : ℕ`)** |
| **16** | `CoquaternionPhaseSynthesis.lean` | Unified 16-module synthesis theorem & `#print axioms` verification |

```bash
# 1. Verify all 16 Lean 4 modules (4,860 Lake jobs, 0 sorry)
cd lean_project && lake build

# 2. Run zero-dependency Python verifier & regenerate SVGs / HD animations
cd ..
python3 scripts/verify_coquaternion_phase_geometry.py
python3 scripts/generate_coquaternion_visuals.py
python3 scripts/generate_coquaternion_animations.py
```

---

## 6. Core Geometric, Kinematic & GPU Series (`0 sorry` in Lean 4)

- **[`dipolar-geometry`](https://github.com/airoman/dipolar-geometry)** *(Umbrella Monograph, Focused 3D/6DoF Kinematics Paper & Kernels)* — Inductive $`2^k`$-D Cayley–Dickson tower, variational uniqueness & $`k=2\to 3\to 4`$ phase-transition classification, universal $`2^{k+1}`$-D Clifford Hinges, IEEE-754 precision rules, and CPU/Vulkan GPU benchmarks (**10 Lean 4 modules**; full hardware protocol in [`BENCHMARK_PROTOCOL.md`](https://github.com/airoman/dipolar-geometry/blob/main/docs/BENCHMARK_PROTOCOL.md) and focused kinematics paper [`ZERO_TRIG_3D_6DOF_DIPOLAR_KINEMATICS.pdf`](https://github.com/airoman/dipolar-geometry/blob/main/papers/ZERO_TRIG_3D_6DOF_DIPOLAR_KINEMATICS.pdf)).
- **[`dipolar-octonion-geometry`](https://github.com/airoman/dipolar-octonion-geometry)** — Direct 8D lifting of this library to $`\mathbb{O}(\mu_1,\mu_2)`$, compact planetary 6DoF `SE(3)` bi-rotors on $`S^3\times S^3 \subset S^7`$ (`2.47×` CPU, `1.45×` dGPU / `1.41×` iGPU Vulkan), $`O(8)`$ $`E_8`$ Quantization (`5.24×` CPU, `11.95×` dGPU / `21.30×` iGPU Vulkan), and 16D Sedenion Shield (`16` Lean 4 modules).
- **[`dipolar-gpu-shaders`](https://github.com/airoman/dipolar-gpu-shaders)** — Branchless GLSL / HLSL / WGSL / CUDA / Unity Compute library, WebGL2 playground, and cross-vendor `RTX 5060 Ti` dGPU + `AMD Radeon` iGPU Vulkan `1.4` compute benchmark.
- **[`dipolar-singularity-resolution`](https://github.com/airoman/dipolar-singularity-resolution)** (DOI [`10.5281/zenodo.24639842`](https://doi.org/10.5281/zenodo.24639842)) — 1D–2D analytic regularization foundations (`16` Lean 4 modules).

<details>
<summary><b>Standalone Pure-Mathematics Formalization Appendices in Lean 4</b></summary>

- [`dipolar-past-future-algebra`](https://github.com/airoman/dipolar-past-future-algebra) (DOI [`10.5281/zenodo.24639811`](https://doi.org/10.5281/zenodo.24639811), `12` modules) · [`riemann-dipolar-geometry`](https://github.com/airoman/riemann-dipolar-geometry) (DOI [`10.5281/zenodo.24556170`](https://doi.org/10.5281/zenodo.24556170), `42` modules) · [`double-slit-phase-geometry`](https://github.com/airoman/double-slit-phase-geometry) (DOI [`10.5281/zenodo.24639898`](https://doi.org/10.5281/zenodo.24639898), `9` Hilbert/phase modules).
</details>
