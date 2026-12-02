// ============================================================================
// dipolar_coquaternion_kinematics.cuh
// Header-Only CUDA / HIP / C++17 Primitives for Robotics, Physics & Geometric AI
// Backed by 15 Lean 4 + Mathlib4 Modules (`dipolar-coquaternion-geometry`, 0 sorry)
// ============================================================================

#pragma once
#include <cmath>

#ifdef __CUDACC__
#define DIPOLAR_HD __host__ __device__ __forceinline__
#else
#define DIPOLAR_HD inline
#endif

struct DipolarQuat4 {
    float w, x, y, z;
};

struct DipolarVec3 {
    float x, y, z;
};

DIPOLAR_HD DipolarQuat4 dipolar_conj(DipolarQuat4 q) {
    return {q.w, -q.x, -q.y, -q.z};
}

DIPOLAR_HD DipolarQuat4 dipolar_mul(float mu, DipolarQuat4 p, DipolarQuat4 q) {
    return {
        p.w * q.w - p.x * q.x - mu * (p.y * q.y + p.z * q.z),
        p.w * q.x + p.x * q.w + mu * (p.y * q.z - p.z * q.y),
        p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x,
        p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w
    };
}

DIPOLAR_HD float dipolar_norm_sq(float mu, DipolarQuat4 q) {
    return (q.w * q.w + q.x * q.x) + mu * (q.y * q.y + q.z * q.z);
}

// Branchless Tikhonov Light-Cone inverse (safe across entire 3D null cone N_mu == 0)
DIPOLAR_HD DipolarQuat4 dipolar_inv(float mu, float eps, DipolarQuat4 q) {
    float n = dipolar_norm_sq(mu, q);
    float s = n / (n * n + eps * eps);
    return {s * q.w, -s * q.x, -s * q.y, -s * q.z};
}

// Branchless, sqrt-free rational sandwich action R_{mu, eps}(q, v)
DIPOLAR_HD DipolarVec3 dipolar_rotor_transform(float mu, float eps, DipolarQuat4 q, DipolarVec3 v) {
    float n = dipolar_norm_sq(mu, q);
    float s = n / (n * n + eps * eps);
    DipolarQuat4 pv = {0.0f, v.x, v.y, v.z};
    DipolarQuat4 out = dipolar_mul(mu, dipolar_mul(mu, q, pv), dipolar_conj(q));
    return {s * out.x, s * out.y, s * out.z};
}

// Dynamic Phase Gearshift for Adaptive-Curvature Geometric AI Optimizers
DIPOLAR_HD float dipolar_phase_gearshift(float u, float v, float eps) {
    float u2 = u * u, v2 = v * v;
    return (u2 - v2) / (u2 + v2 + eps * eps);
}

// Zero-trig, sqrt-free S^3 attractor & 3D Inverse Kinematics step (Lean Module 15)
DIPOLAR_HD DipolarQuat4 dipolar_rational_sphere_step(DipolarQuat4 q) {
    float n = dipolar_norm_sq(1.0f, q);
    float s = 2.0f / (1.0f + n);
    return {s * q.w, s * q.x, s * q.y, s * q.z};
}

DIPOLAR_HD DipolarQuat4 dipolar_ik_align_step(
    DipolarQuat4 joint_rotor, DipolarVec3 u, DipolarVec3 v, float gain, float gamma
) {
    float u2 = u.x * u.x + u.y * u.y + u.z * u.z;
    float v2 = v.x * v.x + v.y * v.y + v.z * v.z;
    float uv = u.x * v.x + u.y * v.y + u.z * v.z;
    float sx = u.x + v.x, sy = u.y + v.y, sz = u.z + v.z;
    float g2 = gamma * gamma;
    float anti = g2 / (sx * sx + sy * sy + sz * sz + g2);
    float w = 0.5f * (u2 + v2) + uv + g2;
    float ox = gain * (u.y * v.z - u.z * v.y) + anti * gamma * (u.y - u.z);
    float oy = gain * (u.z * v.x - u.x * v.z) + anti * gamma * (u.z - u.x);
    float oz = gain * (u.x * v.y - u.y * v.x) + anti * gamma * (u.x - u.y);
    DipolarQuat4 q_delta = dipolar_rational_sphere_step({w, ox, oy, oz});
    return dipolar_rational_sphere_step(dipolar_mul(1.0f, q_delta, joint_rotor));
}
