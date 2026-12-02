# Industry Comparison: How Modern Engines Patch IK & Skinning vs. Dipolar Rotor Algebra

This technical note documents **how contemporary 3D game engines and robotics libraries handle Inverse Kinematics (IK) and Skeletal Skinning singularities today**, what already exists in commercial engines (Unreal Engine 5, Unity, Godot 4, GLM, Havok, Pinocchio, MoveIt), and what is genuinely new in `dipolar-coquaternion-geometry`.

All numerical torture benchmarks below can be reproduced in 1 second via:
```bash
python3 scripts/benchmark_ik_and_skinning_comparison.py
```

---

## 1. Does This Mathematics Already Exist in Commercial Game Engines?

| Mathematical Component | Status in Commercial Engines (UE5 / Unity / Godot / Havok) | Status in `dipolar-coquaternion-geometry` |
| :--- | :--- | :--- |
| **Standard Quaternions $`\mathbb{H}`$ ($`\mu = +1`$)** & **`NLERP`** (`normalize(lerp(q0, q1, t))`) | **Yes (Standard).** Used everywhere (`FQuat::FastLerp`, `Quaternion.Lerp`). Still requires `if (dot < 0)` + hardware `inverseSqrt`, and divides by `0` (`NaN`) at unaligned antipodal midpoints $`q_0 + q_1 = 0`$. | Replaced by **rational `sqrt`-free Dipolar Sandwich** $`R_{1,\varepsilon}(q,v) = \frac{N_1(q)}{N_1(q)^2+\varepsilon^2}(qv\bar{q})`$: uses `0 sqrt` and returns `0` (`0 NaN`) even at $`q = 0`$. |
| **Dual Quaternion Skinning (`DQS`, Kavan et al. 2007/2008)** | **Yes (Optional in UE5 / Blender / Maya).** Eliminates LBS candy-wrapper pinch via $`\mathbb{H} + \epsilon\mathbb{H}`$ ($`\epsilon^2=0`$), **but** requires `if (dot < 0)` + `inverseSqrt` per vertex and introduces notorious **joint-bulging artifacts** requiring secondary bulge-correction passes. | **New Alternative:** 4-bone Dipolar Rotor Skinning (`dipolarSkinning4Bone`) preserves 100% twist cross-section with **`0 sqrt`, `0 if` warp divergence, and zero joint-bulging** on pure twist. |
| **Melax Shortest-Arc Quaternion (`FromToRotation` / `FindBetween`)** | **Yes (Game Programming Gems 1, 2000).** Computes `w = sqrt(|u|²|v|²) + u·v`. Requires **2–3 `sqrt` calls** + **2–3 `if` branches** to patch the $`180^\circ`$ antiparallel pole (`w -> 0`) and target-reached pole (`v == 0`), with **no automatic out-of-reach damping**. | **New (`Module 15`):** Replaces $`\sqrt{\Vert u\Vert ^2\Vert v\Vert ^2}`$ with $`\frac{1}{2}(\Vert u\Vert ^2+\Vert v\Vert ^2)+\gamma^2`$, yielding $`w = \frac{1}{2}\Vert u+v\Vert ^2+\gamma^2 \ge \gamma^2 > 0`$ globally (`0 sqrt`, `0 if`), exact 3D alignment on equal lengths, and automatic out-of-reach damping! |
| **FABRIK (Aristidou & Lasenby 2011)** | **Yes (UE5 `AnimNode_Fabrik`, Godot `FABRIK`).** Point-projection loop requiring `2 * N_bones` `sqrt` calls per pass; lacks native bone twist and must call `FromToRotation` + `atan2`/cone branches afterward to reconstruct 3D orientations. | **New (`Module 15`):** Operates directly on 3D rotors in $`S^3`$ via exact rational Cayley steps $`C(\tau) \in S^3`$ (`max |1 - N_1(q)| = 4.44e-16` with `0 sqrt`!) + soft-cone limits (`dipolarSoftConeLimit`). |
| **Jacobian Damped Least Squares (`DLS`, Nakamura 1986 / Buss 2004)** | **Yes (UE5 Full-Body IK, ROS MoveIt, Pinocchio, Drake).** Applies Tikhonov damping $`J^T(JJ^T + \lambda^2 I)^{-1}\Delta x`$ to **dense matrices**, requiring $`O(m^3)`$ Cholesky/SVD per frame—prohibitive inside per-instance GPU crowd shaders. | **New:** Embeds Tikhonov regularization **directly inside the scalar 4D hypercomplex algebra** ($`O(1)`$ registers per joint, zero matrices, massively parallel on GPU warps). |
| **Split Coquaternions $`\widetilde{\mathbb{H}}`$ ($`\mu = -1`$) & Continuous $`\mathbb{H}(\mu)`$** | **No (Absent from UE5, Unity, Godot, Jolt, PhysX).** Commercial engines hardcode $`\mu = +1`$ ($`\mathbb{H}`$) and cannot represent $`SL(2,\mathbb{R})`$ Lorentz boosts, area-preserving symplectic squeeze-stretch, or dynamic curvature switching in the same rotor type. | **New (`Modules 1–9, 11`):** Unified associative product $`q_1 \cdot_\mu q_2`$ across $`\mu \in [-1, 1]`$ with certified Light-Cone inverse $`\mathrm{inv}_{\mu,\varepsilon}(q)`$ (`0 NaN` on $`N_{-1}(q)=0`$). |

---

## 2. Anatomy of How Current Engines "Patch" IK Broken Angles (and Why Patches Leak)

### 2.1 Patch A: Spherical / Euler CCD (`atan2` + `acos` + `clamp`)
Legacy and lightweight IK solvers compute spherical angles per bone:
1. `theta = acos(clamp(dot(u, v) / (len(u)*len(v)), -1.0, 1.0))` — without `clamp`, floating-point rounding (`1.0000001`) immediately injects `NaN` into the skeleton.
2. `yaw = atan2(z, x)` — discontinuous by $`2\pi`$ across the negative $`X`$-axis ($`\pm 180^\circ`$ seam). Crossing $`+179^\circ \to -179^\circ`$ produces a $`- 358^\circ`$ angular error spike ("elbow/shoulder whip").

### 2.2 Patch B: Melax Shortest-Arc Quaternion (`FQuat::FindBetweenVectors`)
To escape `acos` and `atan2`, Unreal Engine, Unity, and GLM use Stan Melax's shortest-arc formula:
```cpp
// Standard Engine Implementation (2-3 sqrts + 3 conditional branches):
float norm_uv = sqrt(dot(u, u) * dot(v, v));   // SFU sqrt #1
if (norm_uv < 1e-8f) return quat(1, 0, 0, 0);  // Branch #1: target reached (v == 0) -> 0/0 guard!
float w = norm_uv + dot(u, v);
vec3 axis;
if (w < 1e-6f * norm_uv) {                     // Branch #2: 180° collinear fold-back patch!
    w = 0.0f;
    axis = abs(u.x) > abs(u.z) ? vec3(-u.y, u.x, 0) : vec3(0, -u.z, u.y); // Branch #3!
} else {
    axis = cross(u, v);
}
return normalize(quat(w, axis));               // SFU rsqrt #2
```
**Three remaining bottlenecks on GPU SIMD / massive crowds:**
1. **SFU Pipeline Bottleneck:** Every joint iteration executes `2–3` hardware `sqrt`/`rsqrt` Special Function Unit instructions (which have `4x–8x` lower throughput than FMA ALU pipes on modern NVIDIA/AMD GPUs).
2. **Warp Divergence:** Threads hitting the `180°` fold-back or `v == 0` guard diverge across 32/64-wide GPU warps.
3. **Out-of-Reach Jitter:** When the target is unreachable ($`\|v\| \gg \|u\|`$), `norm_uv` scales linearly with $`\|v\|`$ just like `cross(u, v)`, applying unattenuated full-strength angular steps that make multi-joint chains oscillate around collinearity.

### 2.3 Our Solution: Arithmetic-Mean Dipolar Bilinear Rotor + Exact Cayley `S³` Step (`Module 15`)
Replacing the geometric mean $`\sqrt{\|u\|^2\|v\|^2}`$ (`sqrt`) with the **regularized arithmetic mean** $`\frac{1}{2}(\|u\|^2 + \|v\|^2) + \gamma^2`$ transforms all three problems simultaneously:

$$w_\Delta = \frac{1}{2}\bigl(\|u\|^2 + \|v\|^2\bigr) + u \cdot v + \gamma^2 = \frac{1}{2}\|u + v\|^2 + \gamma^2 \ge \gamma^2 > 0, \qquad \tau = \frac{\eta\,(u \times v) + \vec{n}_{\mathrm{sym}}(u,v)}{w_\Delta}$$

followed by the **exact `sqrt`-free rational Cayley map** $`C : \mathbb{R}^3 \to S^3`$ and division-free Newton polish:

$$C(\tau) = \left(\frac{1 - \|\tau\|^2}{1 + \|\tau\|^2},\; \frac{2\tau}{1 + \|\tau\|^2}\right) \in S^3, \qquad P(q) = \frac{3 - N_1(q)}{2}\,q.$$

1. **Exact on Reachable Spheres (`ikAlignRotor_exact_3d_alignment`):** Whenever $`\|u\| = \|v\|`$, $`\frac{1}{2}(\|u\|^2+\|v\|^2) = \sqrt{\|u\|^2\|v\|^2}`$ holds *identically*, so no accuracy is lost!
2. **Automatic Scalar Levenberg–Marquardt Damping Out-of-Reach:** When $`\|v\| \gg \|u\|`$, $`w_\Delta \sim \frac{1}{2}\|v\|^2`$ grows quadratically while $`\|u \times v\| \le \|u\|\|v\|`$ grows linearly, automatically scaling $`\|\tau\| \sim \frac{2\eta\|u\|}{\|v\|} \to 0`$ without building or inverting any Jacobian matrix!
3. **Machine-Epsilon Unit Norm (`4.44e-16`) with Zero `sqrt`:** Across 5,000 adversarial 3D IK compositions (`benchmark_ik_and_skinning_comparison.py`), `max |1 - N_1(q)| = 4.44e-16` with **`0` `sqrt` calls, `0` trig calls, `0` branches, and `0` `NaN`s**.

---

## 3. Reproducible Instruction & Torture Benchmark Summary

### 3.1 Per-Joint IK Step Hardware Instruction Cost

| IK Method | `ADD`/`MUL` (FMA ALU) | `DIV` | `SQRT`/`RSQRT` (SFU) | `TRIG` (`atan2`/`acos`) | `if` Branches | Out-of-Reach Auto-Damping & `0 NaN`? |
| :--- | :-: | :-: | :-: | :-: | :-: | :--- |
| **Euler / Spherical CCD** | ~28 | 4 | 2 | 4 | 3+ | **No** (whips $`\pm 180^\circ`$, `acos` `NaN`) |
| **Melax Quat CCD** (UE5 / Unity) | ~36 | 1 | 3 | 0 | 3 | **Partial** (`if`-patched, jitters far) |
| **FABRIK** (+ Quat Recon) | ~42 | 2 | 4 | 0 | 2+ | **Partial** (no native bone twist) |
| **Jacobian DLS** ($`6\times 6`$ Cholesky) | ~420 | 12 | 6 | 0 | 6+ | **Yes**, but heavy $`O(m^3)`$ matrix solve |
| **Dipolar Cayley-Rotor IK (Ours)** | **46** | **2** | **0** | **0** | **0** | **Yes (`4.44e-16` unit norm, `0 NaN`)** |

### 3.2 Forearm Twist Midpoint (`w0 = 0.5, w1 = 0.5`) Cross-Section Preservation

| Twist Angle / Case | Matrix LBS | Unguarded `NLERP` | Guarded `DQS` / `NLERP` | Dipolar Rotor Skinning (Ours) |
| :--- | :-: | :-: | :-: | :-: |
| **`45°` Twist** | `92.39%` | `100.00%` (`1 sqrt`) | `100.00%` (`if` + `sqrt`) | **`100.00%` (`0 sqrt`, `0 if`)** |
| **`90°` Twist** | `70.71%` | `100.00%` (`1 sqrt`) | `100.00%` (`if` + `sqrt`) | **`100.00%` (`0 sqrt`, `0 if`)** |
| **`135°` Twist** | `38.27%` | `100.00%` (`1 sqrt`) | `100.00%` (`if` + `sqrt`) | **`100.00%` (`0 sqrt`, `0 if`)** |
| **`179°` Twist** | `0.87%` (collapsed) | `100.00%` (`1 sqrt`) | `100.00%` (`if` + `sqrt`) | **`100.00%` (`0 sqrt`, `0 if`)** |
| **`180°` Twist** | `0.00%` (singular!) | `100.00%` (`1 sqrt`) | `100.00%` (`if` + `sqrt`) | **`100.00%` (`0 sqrt`, `0 if`)** |
| **Unaligned Antipodal `q1 = -q0`** | `100.00%` | **`NaN` (`0/0` crash!)** | `100.00%` (`if` + `sqrt`) | **`0.00%` Safe (`0 NaN` even unguarded!)** |
