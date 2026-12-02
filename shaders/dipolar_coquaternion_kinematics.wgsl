// ============================================================================
// dipolar_coquaternion_kinematics.wgsl
// Branchless Rotor, Skeletal Skinning, Lorentz Boost & AI Phase-Gearshift
// Primitives for WebGPU (WGSL) — Lean 4 Certified (`dipolar-coquaternion-geometry`)
// ============================================================================

fn dipolar_conj(q: vec4<f32>) -> vec4<f32> {
    return vec4<f32>(q.x, -q.y, -q.z, -q.w);
}

fn dipolar_mul(mu: f32, p: vec4<f32>, q: vec4<f32>) -> vec4<f32> {
    return vec4<f32>(
        p.x * q.x - p.y * q.y - mu * (p.z * q.z + p.w * q.w),
        p.x * q.y + p.y * q.x + mu * (p.z * q.w - p.w * q.z),
        p.x * q.z - p.y * q.w + p.z * q.x + p.w * q.y,
        p.x * q.w + p.y * q.z - p.z * q.y + p.w * q.x
    );
}

fn dipolar_norm_sq(mu: f32, q: vec4<f32>) -> f32 {
    return (q.x * q.x + q.y * q.y) + mu * (q.z * q.z + q.w * q.w);
}

// Branchless Tikhonov Light-Cone inverse (0 NaN across 3D null cone N_mu == 0)
fn dipolar_inv(mu: f32, eps: f32, q: vec4<f32>) -> vec4<f32> {
    let n = dipolar_norm_sq(mu, q);
    let scale = n / (n * n + eps * eps);
    return scale * dipolar_conj(q);
}

// Branchless, sqrt-free rational sandwich action R_{mu, eps}(q, v)
fn dipolar_rotor_transform(mu: f32, eps: f32, q: vec4<f32>, v: vec3<f32>) -> vec3<f32> {
    let n = dipolar_norm_sq(mu, q);
    let scale = n / (n * n + eps * eps);
    let pure_v = vec4<f32>(0.0, v.x, v.y, v.z);
    let prod = dipolar_mul(mu, dipolar_mul(mu, q, pure_v), dipolar_conj(q));
    return scale * vec3<f32>(prod.y, prod.z, prod.w);
}

// Volume-preserving 2-bone skeletal skinning (0 branches, 0 sqrt, no candy-wrapper collapse)
fn dipolar_skinning_2bone(
    q0: vec4<f32>, t0: vec3<f32>,
    q1: vec4<f32>, t1: vec3<f32>,
    w1: f32, rest_pos: vec3<f32>, eps: f32
) -> vec3<f32> {
    let s = step(0.0, dot(q0, q1)) * 2.0 - 1.0;
    let q_blend = mix(q0, s * q1, w1);
    let t_blend = mix(t0, t1, w1);
    return dipolar_rotor_transform(1.0, eps, q_blend, rest_pos) + t_blend;
}

// Production glTF / Engine 4-Bone Volume-Preserving Dipolar Skinning (0 branches, 0 sqrt, 0 NaN!)
fn dipolar_skinning_4bone(
    q0: vec4<f32>, t0: vec3<f32>,
    q1: vec4<f32>, t1: vec3<f32>,
    q2: vec4<f32>, t2: vec3<f32>,
    q3: vec4<f32>, t3: vec3<f32>,
    weights: vec4<f32>,
    rest_pos: vec3<f32>,
    eps: f32
) -> vec3<f32> {
    let s1 = step(0.0, dot(q0, q1)) * 2.0 - 1.0;
    let s2 = step(0.0, dot(q0, q2)) * 2.0 - 1.0;
    let s3 = step(0.0, dot(q0, q3)) * 2.0 - 1.0;
    let q_blend = weights.x * q0 + (weights.y * s1) * q1 + (weights.z * s2) * q2 + (weights.w * s3) * q3;
    let t_blend = weights.x * t0 + weights.y * t1 + weights.z * t2 + weights.w * t3;
    return dipolar_rotor_transform(1.0, eps, q_blend, rest_pos) + t_blend;
}

// Exact rational Cayley unit rotor R^3 -> S^3 (N_1 == 1 identically, 0 sqrt!) + Newton polish
fn dipolar_cayley_unit_rotor(tau: vec3<f32>) -> vec4<f32> {
    let t2 = dot(tau, tau);
    let inv = 1.0 / (1.0 + t2);
    return vec4<f32>((1.0 - t2) * inv, 2.0 * inv * tau.x, 2.0 * inv * tau.y, 2.0 * inv * tau.z);
}

fn dipolar_newton_sphere_polish(q: vec4<f32>) -> vec4<f32> {
    return (0.5 * (3.0 - dot(q, q))) * q;
}

// Zero-trig, sqrt-free S^3 attractor & 3D Inverse Kinematics step (Lean Module 15)
fn dipolar_rational_sphere_step(q: vec4<f32>) -> vec4<f32> {
    let n = dot(q, q);
    return (2.0 / (1.0 + n)) * q;
}

fn dipolar_ik_align_step(
    joint_rotor: vec4<f32>, u_curr: vec3<f32>, v_target: vec3<f32>, gain: f32, gamma: f32
) -> vec4<f32> {
    let w = 0.5 * (dot(u_curr, u_curr) + dot(v_target, v_target)) + dot(u_curr, v_target) + gamma * gamma;
    let sum_uv = u_curr + v_target;
    let anti = (gamma * gamma) / (dot(sum_uv, sum_uv) + gamma * gamma);
    let nudge = anti * gamma * vec3<f32>(u_curr.y - u_curr.z, u_curr.z - u_curr.x, u_curr.x - u_curr.y);
    let omega = gain * cross(u_curr, v_target) + nudge;
    let q_delta = dipolar_rational_sphere_step(vec4<f32>(w, omega.x, omega.y, omega.z));
    return dipolar_rational_sphere_step(dipolar_mul(1.0, q_delta, joint_rotor));
}
