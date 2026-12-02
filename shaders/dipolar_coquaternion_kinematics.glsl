// ============================================================================
// dipolar_coquaternion_kinematics.glsl
// Production Branchless Rotor, Skeletal Skinning, Lorentz Boost & Phase-Gearshift
// Primitives for GLSL 450 / Vulkan / OpenGL / WebGL2 / Godot
//
// Backed by 15 Lean 4 + Mathlib4 Modules (`dipolar-coquaternion-geometry`, 0 sorry)
// License: Apache-2.0
// ============================================================================
//
// Core Advantages over Euler Angles, Matrix Lerp, and Standard Quaternion SLERP:
//   1. ZERO `if` / ternary branches -> 0 SIMD warp divergence on 32/64-wide GPUs.
//   2. ZERO `sqrt` / `inversesqrt` / `acos` / `sin` / `atan2` in chordal transport!
//      Uses pure rational arithmetic (+, -, *, /) via N_mu(q v conj(q)) = N_mu(q)^2 N_mu(v).
//   3. ZERO +-180 deg wrap resets & ZERO +-90 deg Euler gimbal lock.
//   4. Automatic double-cover sign invariance: R(-q, v) == R(q, v) (no `if (dot < 0)`!).
//   5. Safe across antipodal midpoints (q = 0) AND the entire 3D Coquaternion Light-Cone
//      N_{-1}(q) = (w^2 + x^2) - (y^2 + z^2) == 0 (`0 NaN`, `0 Inf`, sharp ceiling 1/(2*eps)).
// ============================================================================

#ifndef DIPOLAR_COQUATERNION_KINEMATICS_GLSL
#define DIPOLAR_COQUATERNION_KINEMATICS_GLSL

// Representation: vec4 q = (w, x, y, z) = w + x*i + y*j_mu + z*k_mu
// Structure modulus mu in [-1, 1]:
//   mu = +1.0 -> Hamilton Quaternions H     (3D rotations SO(3), skeletal bones, cameras)
//   mu =  0.0 -> Semi-Quaternions H_0       (2D planar rigid motion / shear SE(2))
//   mu = -1.0 -> Split Coquaternions H_tilde (2+1D Lorentz boosts SO+(1,2), squeezing, AdS_3)

vec4 dipolarConj(vec4 q) {
    return vec4(q.x, -q.yzw);
}

// Associative multiplication in H(mu): q1 *_mu q2
vec4 dipolarMul(float mu, vec4 p, vec4 q) {
    return vec4(
        p.x * q.x - p.y * q.y - mu * (p.z * q.z + p.w * q.w),
        p.x * q.y + p.y * q.x + mu * (p.z * q.w - p.w * q.z),
        p.x * q.z - p.y * q.w + p.z * q.x + p.w * q.y,
        p.x * q.w + p.y * q.z - p.z * q.y + p.w * q.x
    );
}

// Quadratic norm N_mu(q) = (w^2 + x^2) + mu * (y^2 + z^2)
float dipolarNormSq(float mu, vec4 q) {
    return (q.x * q.x + q.y * q.y) + mu * (q.z * q.z + q.w * q.w);
}

// Branchless Tikhonov Light-Cone inverse inv_{mu, eps}(q) (Lean Module 6)
// Safe on the entire 3D Null Light-Cone N_mu(q) == 0; |scale| <= 1 / (2 * eps)
vec4 dipolarInv(float mu, float eps, vec4 q) {
    float n = dipolarNormSq(mu, q);
    float scale = n / (n * n + eps * eps);
    return scale * dipolarConj(q);
}

// Branchless, sqrt-free rational sandwich action R_{mu, eps}(q, v) (Lean Module 10)
// Maps pure 3-vector v = (x, y, z) -> rotated/boosted 3-vector with 0 branches & 0 sqrt!
vec3 dipolarRotorTransform(float mu, float eps, vec4 q, vec3 v) {
    float n = dipolarNormSq(mu, q);
    float scale = n / (n * n + eps * eps);
    vec4 pureV = vec4(0.0, v);
    vec4 prod = dipolarMul(mu, dipolarMul(mu, q, pureV), dipolarConj(q));
    return scale * prod.yzw;
}

// Sign-aligned chordal skeletal bone blend without `if` branches or `sqrt`!
// Eliminates both LBS "candy-wrapper" volume collapse at 180 deg twist AND SLERP 0/0 poles.
vec3 dipolarSkinning2Bone(
    vec4 q0, vec3 trans0,
    vec4 q1, vec3 trans1,
    float weight1,
    vec3 restPos,
    float eps
) {
    // Smooth branchless hemisphere alignment via sign(dot): 1.0 if >=0 else -1.0 (ALU instruction)
    float s = step(0.0, dot(q0, q1)) * 2.0 - 1.0;
    vec4 qBlend = mix(q0, s * q1, weight1);
    vec3 tBlend = mix(trans0, trans1, weight1);
    return dipolarRotorTransform(1.0, eps, qBlend, restPos) + tBlend;
}

// Production glTF / Engine 4-Bone Volume-Preserving Dipolar Skinning (0 branches, 0 sqrt, 0 NaN!)
vec3 dipolarSkinning4Bone(
    vec4 q0, vec3 t0, vec4 q1, vec3 t1,
    vec4 q2, vec3 t2, vec4 q3, vec3 t3,
    vec4 weights, vec3 restPos, float eps
) {
    float s1 = step(0.0, dot(q0, q1)) * 2.0 - 1.0;
    float s2 = step(0.0, dot(q0, q2)) * 2.0 - 1.0;
    float s3 = step(0.0, dot(q0, q3)) * 2.0 - 1.0;
    vec4 qBlend = weights.x * q0 + (weights.y * s1) * q1 + (weights.z * s2) * q2 + (weights.w * s3) * q3;
    vec3 tBlend = weights.x * t0 + weights.y * t1 + weights.z * t2 + weights.w * t3;
    return dipolarRotorTransform(1.0, eps, qBlend, restPos) + tBlend;
}

// Exact rational Cayley unit rotor R^3 -> S^3 (N_1 == 1 identically, 0 sqrt!) + Newton polish
vec4 dipolarCayleyUnitRotor(vec3 tau) {
    float t2 = dot(tau, tau);
    float inv = 1.0 / (1.0 + t2);
    return vec4((1.0 - t2) * inv, (2.0 * inv) * tau);
}

vec4 dipolarNewtonSpherePolish(vec4 q) {
    return (0.5 * (3.0 - dot(q, q))) * q;
}

// Dynamic Phase Gearshift mu_ctrl(u, v) = (u^2 - v^2) / (u^2 + v^2 + eps^2) in [-1, 1] (Lean Module 6)
// Smoothly transitions generator k^2 = -mu_ctrl between:
//   - Hyperbolic boost exploration (u = 0 -> mu = -1, k^2 = +1)
//   - Horocyclic flat glide        (|u|=|v| -> mu = 0, k^2 = 0)
//   - Spherical fine convergence   (v = 0 -> mu = +1, k^2 = -1)
float dipolarPhaseGearshift(vec2 controlPhasor, float eps) {
    float u2 = controlPhasor.x * controlPhasor.x;
    float v2 = controlPhasor.y * controlPhasor.y;
    return (u2 - v2) / (u2 + v2 + eps * eps);
}

// Branchless 2nd-order Stumpff geodesic step exp_mu(dt * omegaVec) across kappa > 0, = 0, < 0
vec4 dipolarStumpffStep(float mu, vec3 omegaVec, float dt) {
    float kappa = omegaVec.x * omegaVec.x + mu * (omegaVec.y * omegaVec.y + omegaVec.z * omegaVec.z);
    float kt2 = kappa * dt * dt;
    float c0 = 1.0 - 0.5 * kt2;
    float c1 = dt * (1.0 - kt2 / 6.0);
    return vec4(c0, c1 * omegaVec);
}

// ============================================================================
// Zero-Trig, sqrt-Free 3D Inverse Kinematics (IK) Primitives (Lean Module 15)
// Eliminates acos(>1)->NaN, atan2 +-180 wrap flips, out-of-reach Jacobian jitter,
// and 180-deg collinear cross-product 0/0 singularities using ONLY +, -, *, /!
// ============================================================================

// Quadratic rational unit-sphere S^3 attractor: 0 <= N_1(S(q)) <= 1 globally, 0 sqrt!
vec4 dipolarRationalSphereStep(vec4 q) {
    float n = dot(q, q);
    return (2.0 / (1.0 + n)) * q;
}

// Damped bilinear IK alignment rotor rotating current vector u toward target vector v
// Scalar part == 0.5 * ||u + v||^2 + gamma^2 >= gamma^2 > 0 everywhere!
vec4 dipolarIKAlignStep(vec4 jointRotor, vec3 uCurr, vec3 vTarget, float gain, float gamma) {
    float u2 = dot(uCurr, uCurr);
    float v2 = dot(vTarget, vTarget);
    float uv = dot(uCurr, vTarget);
    vec3 sumUV = uCurr + vTarget;
    // Branchless symmetry-breaker active ONLY near exact 180-deg fold-back (u + v -> 0)
    float antiScale = (gamma * gamma) / (dot(sumUV, sumUV) + gamma * gamma);
    vec3 orthoNudge = antiScale * gamma * vec3(uCurr.y - uCurr.z, uCurr.z - uCurr.x, uCurr.x - uCurr.y);
    float w = 0.5 * (u2 + v2) + uv + gamma * gamma;
    vec3 omega = gain * cross(uCurr, vTarget) + orthoNudge;
    vec4 qDelta = dipolarRationalSphereStep(vec4(w, omega));
    return dipolarRationalSphereStep(dipolarMul(1.0, qDelta, jointRotor));
}

// Branchless soft-cone joint limit on local rotor q (no Euler wrap, no if, no sqrt!)
vec4 dipolarSoftConeClampRotor(vec4 qLocal, float tanHalfMax, float eps) {
    float s = step(0.0, qLocal.x) * 2.0 - 1.0;
    vec4 qPos = s * qLocal;
    vec3 tau = (qPos.x / (qPos.x * qPos.x + eps * eps)) * qPos.yzw;
    float tMax2 = tanHalfMax * tanHalfMax;
    vec3 tauLim = (tMax2 / (tMax2 + dot(tau, tau))) * tau;
    return dipolarRationalSphereStep(vec4(1.0, tauLim));
}

#endif // DIPOLAR_COQUATERNION_KINEMATICS_GLSL
