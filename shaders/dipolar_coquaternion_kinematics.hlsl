// ============================================================================
// dipolar_coquaternion_kinematics.hlsl
// Production Branchless Rotor, Skeletal Skinning, Lorentz Boost & Phase-Gearshift
// Primitives for HLSL / DirectX 12 / Unreal Engine 5 / Unity Compute
//
// Backed by 15 Lean 4 + Mathlib4 Modules (`dipolar-coquaternion-geometry`, 0 sorry)
// License: Apache-2.0
// ============================================================================

#ifndef DIPOLAR_COQUATERNION_KINEMATICS_HLSL
#define DIPOLAR_COQUATERNION_KINEMATICS_HLSL

float4 DipolarConj(float4 q) {
    return float4(q.x, -q.y, -q.z, -q.w);
}

// Associative multiplication in H(mu): q1 *_mu q2, where q = (w, x, y, z)
float4 DipolarMul(float mu, float4 p, float4 q) {
    return float4(
        p.x * q.x - p.y * q.y - mu * (p.z * q.z + p.w * q.w),
        p.x * q.y + p.y * q.x + mu * (p.z * q.w - p.w * q.z),
        p.x * q.z - p.y * q.w + p.z * q.x + p.w * q.y,
        p.x * q.w + p.y * q.z - p.z * q.y + p.w * q.x
    );
}

float DipolarNormSq(float mu, float4 q) {
    return (q.x * q.x + q.y * q.y) + mu * (q.z * q.z + q.w * q.w);
}

// Branchless Tikhonov Light-Cone inverse (0 NaN across 3D null cone N_mu == 0)
float4 DipolarInv(float mu, float eps, float4 q) {
    float n = DipolarNormSq(mu, q);
    float scale = n / (n * n + eps * eps);
    return scale * DipolarConj(q);
}

// Branchless, rsqrt-free rational rotor action R_{mu, eps}(q, v)
// Eliminates +-180 deg Euler wrap resets, +-90 deg gimbal lock, and SLERP sin(Omega)==0 poles
float3 DipolarRotorTransform(float mu, float eps, float4 q, float3 v) {
    float n = DipolarNormSq(mu, q);
    float scale = n / (n * n + eps * eps);
    float4 pureV = float4(0.0f, v.x, v.y, v.z);
    float4 prod = DipolarMul(mu, DipolarMul(mu, q, pureV), DipolarConj(q));
    return scale * prod.yzw;
}

// Volume-preserving branchless 2-bone skeletal skinning (prevents LBS candy-wrapper collapse)
float3 DipolarSkinning2Bone(
    float4 q0, float3 trans0,
    float4 q1, float3 trans1,
    float weight1,
    float3 restPos,
    float eps
) {
    float s = step(0.0f, dot(q0, q1)) * 2.0f - 1.0f;
    float4 qBlend = lerp(q0, s * q1, weight1);
    float3 tBlend = lerp(trans0, trans1, weight1);
    return DipolarRotorTransform(1.0f, eps, qBlend, restPos) + tBlend;
}

// Continuous complex-phasor regime gearshift mu_ctrl in [-1, 1]
float DipolarPhaseGearshift(float2 controlPhasor, float eps) {
    float u2 = controlPhasor.x * controlPhasor.x;
    float v2 = controlPhasor.y * controlPhasor.y;
    return (u2 - v2) / (u2 + v2 + eps * eps);
}

// Parametric Hopf projection pi_mu : H(mu) -> R^3 satisfying h1^2 + mu*(h2^2 + h3^2) == N_mu(q)^2
float3 DipolarParametricHopf(float mu, float4 q) {
    float h1 = (q.x * q.x + q.y * q.y) - mu * (q.z * q.z + q.w * q.w);
    float h2 = 2.0f * (q.x * q.w + q.y * q.z);
    float h3 = 2.0f * (q.y * q.w - q.x * q.z);
    return float3(h1, h2, h3);
}

// Zero-trig, rsqrt-free S^3 attractor & 3D Inverse Kinematics step (Lean Module 15)
float4 DipolarRationalSphereStep(float4 q) {
    float n = dot(q, q);
    return (2.0f / (1.0f + n)) * q;
}

float4 DipolarIKAlignStep(float4 jointRotor, float3 uCurr, float3 vTarget, float gain, float gamma) {
    float w = 0.5f * (dot(uCurr, uCurr) + dot(vTarget, vTarget)) + dot(uCurr, vTarget) + gamma * gamma;
    float3 sumUV = uCurr + vTarget;
    float anti = (gamma * gamma) / (dot(sumUV, sumUV) + gamma * gamma);
    float3 nudge = anti * gamma * float3(uCurr.y - uCurr.z, uCurr.z - uCurr.x, uCurr.x - uCurr.y);
    float3 omega = gain * cross(uCurr, vTarget) + nudge;
    float4 qDelta = DipolarRationalSphereStep(float4(w, omega));
    return DipolarRationalSphereStep(DipolarMul(1.0f, qDelta, jointRotor));
}

#endif // DIPOLAR_COQUATERNION_KINEMATICS_HLSL
