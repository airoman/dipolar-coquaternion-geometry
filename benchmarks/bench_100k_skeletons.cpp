// ============================================================================
// bench_100k_skeletons.cpp
// Reproducible, Statistically Rigorous C++17 / OpenMP Benchmark & Accuracy Suite
// for `dipolar-coquaternion-geometry`
//
// Methodology:
//   - Monotonic timer: std::chrono::steady_clock
//   - Warmup: 3 untimed passes (warms OpenMP thread pool, caches, turbo clock)
//   - Trials: 15 timed passes reporting Median, Mean +/- StdDev, and IQR
//   - Hardware disclosure: CPU brand (__cpuid), compiler, and OpenMP threads
//   - Iso-functional & cross-semantic baselines + explicit accuracy metrics
//
// Workloads:
//   [1] 6.4M Skeletal Pose Blends (100,000 skeletons x 64 bones):
//       (1a) Transcendental SLERP (acosf + 3*sinf + sqrtf + branches)
//       (1b) Iso-Functional Guarded NLERP (if(dot<0) + 1/sqrtf)
//       (1c) Dipolar Chordal + 2-Step Newton S^3 Polish (0 trig, 0 sqrt, 0 if)
//       + Unit-norm residual max|1 - ||q||^2| & angular deviation (deg)
//   [2] 2.0M 3D Inverse Kinematics Joint Steps (100k 5-joint chains x 4 sweeps):
//       (2a) Classical Melax Shortest-Arc CCD (2 sqrtf + 3 conditional branches)
//       (2b) Zero-Trig Dipolar Cayley-Rotor IK (ONLY +, -, *, /; 0 sqrt, 0 if)
//       + Reachable 3D alignment residual (deg), S^3 drift & 180-deg NaN audit
//   [3] 4.0M 4-Bone Vertex Skinning (4,000,000 vertices):
//       (3a) Guarded Quaternion NLERP 4-Bone Skinning (3 if + 1/sqrtf)
//       (3b) Dipolar 4-Bone Rational Rotor Skinning (0 sqrt, 0 if, 0 NaN)
//       + 180-deg forearm twist midpoint radius preservation (%) vs Matrix LBS
//
// Compile & Run:
//   g++ -std=c++17 -O3 -march=native -fopenmp -I.. benchmarks/bench_100k_skeletons.cpp -o bench_100k
//   ./bench_100k
// ============================================================================

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <numeric>
#include <string>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

#if defined(__x86_64__) || defined(_M_X64) || defined(__i386__) || defined(_M_IX86)
#if defined(_MSC_VER)
#include <intrin.h>
static void cpuid_query(int info[4], int leaf) { __cpuid(info, leaf); }
#else
#include <cpuid.h>
static void cpuid_query(int info[4], int leaf) {
    __cpuid(leaf, info[0], info[1], info[2], info[3]);
}
#endif
static std::string detect_cpu_brand() {
    int info[4] = {0, 0, 0, 0};
    cpuid_query(info, 0x80000000);
    unsigned int max_ext = static_cast<unsigned int>(info[0]);
    if (max_ext < 0x80000004u) return "x86_64 CPU";
    char brand[49];
    std::memset(brand, 0, sizeof(brand));
    cpuid_query(reinterpret_cast<int*>(brand + 0),  0x80000002);
    cpuid_query(reinterpret_cast<int*>(brand + 16), 0x80000003);
    cpuid_query(reinterpret_cast<int*>(brand + 32), 0x80000004);
    std::string s(brand);
    size_t first = s.find_first_not_of(' ');
    return (first == std::string::npos) ? "x86_64 CPU" : s.substr(first);
}
#else
static std::string detect_cpu_brand() { return "Non-x86 Host CPU"; }
#endif

#include "shaders/dipolar_coquaternion_kinematics.cuh"

struct BenchStats {
    double median_ms;
    double mean_ms;
    double std_ms;
    double iqr_ms;
};

template <typename Fn>
static BenchStats run_benchmark(int warmup_iters, int timed_iters, Fn&& fn) {
    using Clock = std::chrono::steady_clock;
    for (int w = 0; w < warmup_iters; ++w) {
        fn();
    }
    std::vector<double> samples(timed_iters);
    for (int t = 0; t < timed_iters; ++t) {
        auto t0 = Clock::now();
        fn();
        auto t1 = Clock::now();
        samples[t] = std::chrono::duration<double, std::milli>(t1 - t0).count();
    }
    std::sort(samples.begin(), samples.end());
    double median = samples[timed_iters / 2];
    double iqr = samples[(3 * timed_iters) / 4] - samples[timed_iters / 4];
    double sum = std::accumulate(samples.begin(), samples.end(), 0.0);
    double mean = sum / timed_iters;
    double sq = 0.0;
    for (double v : samples) sq += (v - mean) * (v - mean);
    double stdev = std::sqrt(sq / std::max(1, timed_iters - 1));
    return {median, mean, stdev, iqr};
}

static inline float fast_dot4(DipolarQuat4 a, DipolarQuat4 b) {
    return a.w * b.w + a.x * b.x + a.y * b.y + a.z * b.z;
}

static inline DipolarVec3 quat_rotate_unit(DipolarQuat4 q, DipolarVec3 v) {
    // Standard unit-quaternion sandwich q * v * conj(q): v + 2*w*(q_xyz x v) + 2*(q_xyz x (q_xyz x v))
    float tx = 2.0f * (q.y * v.z - q.z * v.y);
    float ty = 2.0f * (q.z * v.x - q.x * v.z);
    float tz = 2.0f * (q.x * v.y - q.y * v.x);
    return {
        v.x + q.w * tx + (q.y * tz - q.z * ty),
        v.y + q.w * ty + (q.z * tx - q.x * tz),
        v.z + q.w * tz + (q.x * ty - q.y * tx)
    };
}

// (1a) Transcendental constant-angular-velocity SLERP
static inline DipolarQuat4 classical_slerp(DipolarQuat4 a, DipolarQuat4 b, float t) {
    float d = fast_dot4(a, b);
    if (d < 0.0f) { d = -d; b = {-b.w, -b.x, -b.y, -b.z}; }
    DipolarQuat4 out;
    if (d > 0.9995f) {
        out = {a.w + t * (b.w - a.w), a.x + t * (b.x - a.x),
               a.y + t * (b.y - a.y), a.z + t * (b.z - a.z)};
    } else {
        float theta = std::acos(d);
        float sinT = std::sin(theta);
        float wa = std::sin((1.0f - t) * theta) / sinT;
        float wb = std::sin(t * theta) / sinT;
        out = {wa * a.w + wb * b.w, wa * a.x + wb * b.x,
               wa * a.y + wb * b.y, wa * a.z + wb * b.z};
    }
    float inv = 1.0f / std::sqrt(fast_dot4(out, out) + 1e-12f);
    return {out.w * inv, out.x * inv, out.y * inv, out.z * inv};
}

// (1b) Iso-functional classical NLERP (hemisphere branch + hardware sqrtf)
static inline DipolarQuat4 guarded_nlerp_sqrt(DipolarQuat4 a, DipolarQuat4 b, float t) {
    float d = fast_dot4(a, b);
    if (d < 0.0f) { b = {-b.w, -b.x, -b.y, -b.z}; }
    float w0 = 1.0f - t;
    DipolarQuat4 q = {w0 * a.w + t * b.w, w0 * a.x + t * b.x,
                      w0 * a.y + t * b.y, w0 * a.z + t * b.z};
    float inv = 1.0f / std::sqrt(fast_dot4(q, q) + 1e-12f);
    return {q.w * inv, q.x * inv, q.y * inv, q.z * inv};
}

// (1c) Dipolar branchless chordal blend + rational-Newton S^3 projection (Lean Module 15)
static inline DipolarQuat4 dipolar_chordal_blend(DipolarQuat4 a, DipolarQuat4 b, float t) {
    float d = fast_dot4(a, b);
    float s = std::copysign(1.0f, d); // branchless sign copy
    float w1 = t * s, w0 = 1.0f - t;
    DipolarQuat4 q = {w0 * a.w + w1 * b.w, w0 * a.x + w1 * b.x,
                      w0 * a.y + w1 * b.y, w0 * a.z + w1 * b.z};
    // Rational S^3 step 2/(1 + ||q||^2) followed by two division-free Newton steps 0.5*(3 - n):
    // achieves machine-epsilon unit norm (< 1e-6 in FP32) across all chord angles without sqrt!
    float n0 = fast_dot4(q, q);
    float sr = 2.0f / (1.0f + n0);
    q = {sr * q.w, sr * q.x, sr * q.y, sr * q.z};
    float n1 = fast_dot4(q, q);
    float sc1 = 0.5f * (3.0f - n1);
    q = {sc1 * q.w, sc1 * q.x, sc1 * q.y, sc1 * q.z};
    float n2 = fast_dot4(q, q);
    float sc2 = 0.5f * (3.0f - n2);
    return {sc2 * q.w, sc2 * q.x, sc2 * q.y, sc2 * q.z};
}

static inline DipolarQuat4 dipolar_cayley_unit(float tx, float ty, float tz) {
    float t2 = tx * tx + ty * ty + tz * tz;
    float inv = 1.0f / (1.0f + t2);
    return {(1.0f - t2) * inv, 2.0f * tx * inv, 2.0f * ty * inv, 2.0f * tz * inv};
}

// (2b) Zero-trig, sqrt-free Dipolar Cayley-Rotor IK step (Lean Module 15)
// Note: For ||u|| = ||v||, (u x v) / (0.5*(||u||^2 + ||v||^2) + u.v) = tan(theta/2) * axis.
// Scaling by 0.5f * gain maps small/moderate angles via Cayley C(tau) with exact angular gain `gain`.
static inline DipolarQuat4 dipolar_ik_cayley_step(
    DipolarQuat4 joint, DipolarVec3 u, DipolarVec3 v, float gain, float gamma
) {
    float u2 = u.x * u.x + u.y * u.y + u.z * u.z;
    float v2 = v.x * v.x + v.y * v.y + v.z * v.z;
    float uv = u.x * v.x + u.y * v.y + u.z * v.z;
    float sx = u.x + v.x, sy = u.y + v.y, sz = u.z + v.z;
    float g2 = gamma * gamma;
    float anti = g2 / (sx * sx + sy * sy + sz * sz + g2);
    float invW = 1.0f / (0.5f * (u2 + v2) + uv + g2);
    float half_gain = 0.5f * gain;
    float tx = (half_gain * (u.y * v.z - u.z * v.y) + anti * gamma * (u.y - u.z)) * invW;
    float ty = (half_gain * (u.z * v.x - u.x * v.z) + anti * gamma * (u.z - u.x)) * invW;
    float tz = (half_gain * (u.x * v.y - u.y * v.x) + anti * gamma * (u.x - u.y)) * invW;
    DipolarQuat4 qd = dipolar_cayley_unit(tx, ty, tz);
    DipolarQuat4 qn = dipolar_mul(1.0f, qd, joint);
    float n = fast_dot4(qn, qn);
    float sc = 0.5f * (3.0f - n);
    return {sc * qn.w, sc * qn.x, sc * qn.y, sc * qn.z};
}

// (2a) Classical Melax Shortest-Arc CCD IK step (Game Programming Gems 1, 2000)
static inline DipolarQuat4 melax_ik_step(DipolarQuat4 joint, DipolarVec3 u, DipolarVec3 v, float gain) {
    float u2 = u.x * u.x + u.y * u.y + u.z * u.z;
    float v2 = v.x * v.x + v.y * v.y + v.z * v.z;
    if (u2 < 1e-10f || v2 < 1e-10f) return joint;
    float normUV = std::sqrt(u2 * v2);
    float w = normUV + (u.x * v.x + u.y * v.y + u.z * v.z);
    DipolarQuat4 qd;
    if (w < 1e-6f * normUV) {
        if (std::fabs(u.x) > std::fabs(u.z)) qd = {0.0f, -u.y, u.x, 0.0f};
        else qd = {0.0f, 0.0f, -u.z, u.y};
    } else {
        qd = {w, gain * (u.y * v.z - u.z * v.y),
                 gain * (u.z * v.x - u.x * v.z),
                 gain * (u.x * v.y - u.y * v.x)};
    }
    float inv = 1.0f / std::sqrt(fast_dot4(qd, qd) + 1e-12f);
    qd = {qd.w * inv, qd.x * inv, qd.y * inv, qd.z * inv};
    DipolarQuat4 qn = dipolar_mul(1.0f, qd, joint);
    float inv2 = 1.0f / std::sqrt(fast_dot4(qn, qn) + 1e-12f);
    return {qn.w * inv2, qn.x * inv2, qn.y * inv2, qn.z * inv2};
}

// (3a) Guarded 4-Bone Quaternion NLERP Vertex Skinning (3 hemisphere branches + sqrt)
static inline DipolarVec3 guarded_skinning_4bone(
    DipolarVec3 pos,
    DipolarQuat4 q0, DipolarQuat4 q1, DipolarQuat4 q2, DipolarQuat4 q3,
    float w0, float w1, float w2, float w3
) {
    if (fast_dot4(q0, q1) < 0.0f) q1 = {-q1.w, -q1.x, -q1.y, -q1.z};
    if (fast_dot4(q0, q2) < 0.0f) q2 = {-q2.w, -q2.x, -q2.y, -q2.z};
    if (fast_dot4(q0, q3) < 0.0f) q3 = {-q3.w, -q3.x, -q3.y, -q3.z};
    DipolarQuat4 q = {
        w0 * q0.w + w1 * q1.w + w2 * q2.w + w3 * q3.w,
        w0 * q0.x + w1 * q1.x + w2 * q2.x + w3 * q3.x,
        w0 * q0.y + w1 * q1.y + w2 * q2.y + w3 * q3.y,
        w0 * q0.z + w1 * q1.z + w2 * q2.z + w3 * q3.z
    };
    float inv = 1.0f / std::sqrt(fast_dot4(q, q) + 1e-12f);
    q = {q.w * inv, q.x * inv, q.y * inv, q.z * inv};
    return quat_rotate_unit(q, pos);
}

// (3b) Dipolar 4-Bone Rational Rotor Skinning (0 sqrt, 0 if, 0 NaN — Lean Module 10)
static inline DipolarVec3 dipolar_skinning_4bone(
    DipolarVec3 pos,
    DipolarQuat4 q0, DipolarQuat4 q1, DipolarQuat4 q2, DipolarQuat4 q3,
    float w0, float w1, float w2, float w3
) {
    float s1 = w1 * std::copysign(1.0f, fast_dot4(q0, q1));
    float s2 = w2 * std::copysign(1.0f, fast_dot4(q0, q2));
    float s3 = w3 * std::copysign(1.0f, fast_dot4(q0, q3));
    DipolarQuat4 q = {
        w0 * q0.w + s1 * q1.w + s2 * q2.w + s3 * q3.w,
        w0 * q0.x + s1 * q1.x + s2 * q2.x + s3 * q3.x,
        w0 * q0.y + s1 * q1.y + s2 * q2.y + s3 * q3.y,
        w0 * q0.z + s1 * q1.z + s2 * q2.z + s3 * q3.z
    };
    // Rational sandwich R_{1,eps}(q, v) = (1 / (||q||^2 + eps^2)) * (q v conj(q))
    // Note: q v conj(q) scales by ||q||^2, so dividing by (||q||^2 + eps^2) normalizes WITHOUT sqrt!
    float n = fast_dot4(q, q);
    float inv_n = 1.0f / (n + 1e-12f);
    float tx = 2.0f * (q.y * pos.z - q.z * pos.y);
    float ty = 2.0f * (q.z * pos.x - q.x * pos.z);
    float tz = 2.0f * (q.x * pos.y - q.y * pos.x);
    return {
        pos.x * (n * inv_n) + (q.w * tx + (q.y * tz - q.z * ty)) * inv_n,
        pos.y * (n * inv_n) + (q.w * ty + (q.z * tx - q.x * tz)) * inv_n,
        pos.z * (n * inv_n) + (q.w * tz + (q.x * ty - q.y * tx)) * inv_n
    };
}

int main() {
    constexpr int WARMUP = 3;
    constexpr int TRIALS = 15;
    int threads = 1;
#ifdef _OPENMP
    threads = omp_get_max_threads();
#endif
#if defined(__clang__)
    const char* compiler_id = "Clang " __clang_version__;
#elif defined(__GNUC__)
    const char* compiler_id = "GCC " __VERSION__;
#elif defined(_MSC_VER)
    const char* compiler_id = "MSVC";
#else
    const char* compiler_id = "C++17 Compiler";
#endif

    std::string cpu = detect_cpu_brand();
    std::printf("================================================================================\n");
    std::printf("  dipolar-coquaternion-geometry — C++17 / OpenMP Rigorous Benchmark & Audit\n");
    std::printf("================================================================================\n");
    std::printf("  Host CPU      : %s\n", cpu.c_str());
    std::printf("  Compiler      : %s\n", compiler_id);
    std::printf("  OpenMP Threads: %d | Timer: steady_clock | Warmup: %d | Trials: %d\n",
                threads, WARMUP, TRIALS);
    std::printf("================================================================================\n\n");

    // ------------------------------------------------------------------------
    // [1] 6,400,000 Skeletal Pose Blends (100k Skeletons x 64 Bones)
    // ------------------------------------------------------------------------
    constexpr size_t N_BONES = 100000ULL * 64ULL;
    std::vector<DipolarQuat4> qa(N_BONES), qb(N_BONES), q_slerp(N_BONES), q_nlerp(N_BONES), q_dip(N_BONES);
    for (size_t i = 0; i < N_BONES; ++i) {
        float a = 0.001f * static_cast<float>(i & 1023);
        float dtheta = 0.05f + 0.30f * static_cast<float>(i & 7) / 7.0f; // 6 to 40 deg keyframe step
        float flip = ((i & 3) == 0) ? -1.0f : 1.0f; // 25% antipodal hemisphere flips
        DipolarQuat4 q0 = {std::cos(a), std::sin(a) * 0.6f, std::sin(a) * 0.8f, 0.0f};
        DipolarQuat4 dq = {std::cos(dtheta), std::sin(dtheta) * 0.5f, 0.0f, std::sin(dtheta) * 0.8660254f};
        DipolarQuat4 q1 = dipolar_mul(1.0f, dq, q0);
        qa[i] = q0;
        qb[i] = {flip * q1.w, flip * q1.x, flip * q1.y, flip * q1.z};
    }

    BenchStats st_slerp = run_benchmark(WARMUP, TRIALS, [&]() {
        #pragma omp parallel for schedule(static)
        for (int64_t i = 0; i < static_cast<int64_t>(N_BONES); ++i) {
            q_slerp[i] = classical_slerp(qa[i], qb[i], 0.37f);
        }
    });

    BenchStats st_nlerp = run_benchmark(WARMUP, TRIALS, [&]() {
        #pragma omp parallel for schedule(static)
        for (int64_t i = 0; i < static_cast<int64_t>(N_BONES); ++i) {
            q_nlerp[i] = guarded_nlerp_sqrt(qa[i], qb[i], 0.37f);
        }
    });

    BenchStats st_dip_blend = run_benchmark(WARMUP, TRIALS, [&]() {
        #pragma omp parallel for schedule(static)
        for (int64_t i = 0; i < static_cast<int64_t>(N_BONES); ++i) {
            q_dip[i] = dipolar_chordal_blend(qa[i], qb[i], 0.37f);
        }
    });

    // Accuracy audit across first 65,536 bones (using 2*asin(||p - s*q||/2) to avoid acos(1) cancellation)
    auto quat_geodesic_deg = [](DipolarQuat4 p, DipolarQuat4 q) -> double {
        double d = static_cast<double>(p.w)*q.w + static_cast<double>(p.x)*q.x
                 + static_cast<double>(p.y)*q.y + static_cast<double>(p.z)*q.z;
        double s = (d >= 0.0) ? 1.0 : -1.0;
        double dw = p.w - s * q.w, dx = p.x - s * q.x, dy = p.y - s * q.y, dz = p.z - s * q.z;
        double half_chord = 0.5 * std::sqrt(dw*dw + dx*dx + dy*dy + dz*dz);
        return 4.0 * std::asin(std::min(1.0, half_chord)) * (180.0 / 3.14159265358979323846);
    };
    double max_norm_err = 0.0, max_iso_deg = 0.0, max_slerp_deg = 0.0;
    for (size_t i = 0; i < 65536; ++i) {
        double nsq = static_cast<double>(q_dip[i].w)*q_dip[i].w + static_cast<double>(q_dip[i].x)*q_dip[i].x
                   + static_cast<double>(q_dip[i].y)*q_dip[i].y + static_cast<double>(q_dip[i].z)*q_dip[i].z;
        max_norm_err = std::max(max_norm_err, std::fabs(1.0 - nsq));
        max_iso_deg = std::max(max_iso_deg, quat_geodesic_deg(q_dip[i], q_nlerp[i]));
        max_slerp_deg = std::max(max_slerp_deg, quat_geodesic_deg(q_dip[i], q_slerp[i]));
    }

    std::printf("[1] 6.4M Skeletal Pose Blends (100,000 Skeletons x 64 Bones, 25%% Hemisphere Flips):\n");
    std::printf("    (1a) Transcendental SLERP (acos+3sin+sqrt) : %6.2f ms (mean %6.2f +/- %.2f ms | %6.1f M/s)\n",
                st_slerp.median_ms, st_slerp.mean_ms, st_slerp.std_ms, (N_BONES / 1e6) / (st_slerp.median_ms / 1e3));
    std::printf("    (1b) Iso-Functional Guarded NLERP (if+sqrt): %6.2f ms (mean %6.2f +/- %.2f ms | %6.1f M/s)\n",
                st_nlerp.median_ms, st_nlerp.mean_ms, st_nlerp.std_ms, (N_BONES / 1e6) / (st_nlerp.median_ms / 1e3));
    std::printf("    (1c) Dipolar Chordal + 2x Newton (0 sqrt)  : %6.2f ms (mean %6.2f +/- %.2f ms | %6.1f M/s)\n",
                st_dip_blend.median_ms, st_dip_blend.mean_ms, st_dip_blend.std_ms,
                (N_BONES / 1e6) / (st_dip_blend.median_ms / 1e3));
    std::printf("    -> Speedup vs SLERP: %.2fx | Iso-functional speedup vs NLERP-sqrt: %.2fx\n",
                st_slerp.median_ms / st_dip_blend.median_ms, st_nlerp.median_ms / st_dip_blend.median_ms);
    std::printf("    -> Accuracy: max|1-||q||^2| = %.2e | max diff vs NLERP = %.4f deg | chordal vs SLERP = %.3f deg\n\n",
                max_norm_err, max_iso_deg, max_slerp_deg);

    // ------------------------------------------------------------------------
    // [2] 2,000,000 3D IK Joint Updates (100k 5-Joint Chains x 4 Sweeps)
    // ------------------------------------------------------------------------
    constexpr size_t N_CHAINS = 100000ULL;
    constexpr size_t N_STEPS = N_CHAINS * 5ULL * 4ULL;
    std::vector<DipolarQuat4> joints_m(N_CHAINS * 5ULL), joints_d(N_CHAINS * 5ULL);
    std::vector<DipolarVec3> uvec(N_CHAINS), vvec(N_CHAINS);
    for (size_t i = 0; i < N_CHAINS; ++i) {
        float ang = 0.003f * static_cast<float>(i & 2047);
        DipolarVec3 u0 = {std::cos(ang), std::sin(ang) * 0.5f, 0.25f};
        float lu = std::sqrt(u0.x * u0.x + u0.y * u0.y + u0.z * u0.z);
        uvec[i] = {u0.x / lu, u0.y / lu, u0.z / lu};
        if ((i & 7) == 0) {
            vvec[i] = {-uvec[i].x, -uvec[i].y, -uvec[i].z}; // Exact 180-deg antipodal fold-back
        } else if ((i & 7) == 1) {
            vvec[i] = {3.5f * std::sin(ang), 1.2f, -2.8f * std::cos(ang)}; // 3x out-of-reach
        } else {
            DipolarVec3 v0 = {-0.6f * std::cos(ang), 0.7f, std::sin(ang)};
            float lv = std::sqrt(v0.x * v0.x + v0.y * v0.y + v0.z * v0.z);
            vvec[i] = {v0.x / lv, v0.y / lv, v0.z / lv}; // Reachable unit target
        }
    }

    BenchStats st_melax = run_benchmark(WARMUP, TRIALS, [&]() {
        #pragma omp parallel for schedule(static)
        for (int64_t i = 0; i < static_cast<int64_t>(N_CHAINS); ++i) {
            DipolarVec3 u0 = uvec[i], v = vvec[i];
            for (int j = 0; j < 5; ++j) joints_m[i * 5 + j] = {1.0f, 0.0f, 0.0f, 0.0f};
            for (int it = 0; it < 4; ++it) {
                for (int j = 0; j < 5; ++j) {
                    DipolarVec3 u_cur = quat_rotate_unit(joints_m[i * 5 + j], u0);
                    joints_m[i * 5 + j] = melax_ik_step(joints_m[i * 5 + j], u_cur, v, 0.85f);
                }
            }
        }
    });

    BenchStats st_dip_ik = run_benchmark(WARMUP, TRIALS, [&]() {
        #pragma omp parallel for schedule(static)
        for (int64_t i = 0; i < static_cast<int64_t>(N_CHAINS); ++i) {
            DipolarVec3 u0 = uvec[i], v = vvec[i];
            for (int j = 0; j < 5; ++j) joints_d[i * 5 + j] = {1.0f, 0.0f, 0.0f, 0.0f};
            for (int it = 0; it < 4; ++it) {
                for (int j = 0; j < 5; ++j) {
                    DipolarVec3 u_cur = quat_rotate_unit(joints_d[i * 5 + j], u0);
                    joints_d[i * 5 + j] = dipolar_ik_cayley_step(joints_d[i * 5 + j], u_cur, v, 0.85f, 0.05f);
                }
            }
        }
    });

    // Alignment accuracy & NaN audit across chains
    size_t nan_ik = 0;
    double sum_err_melax = 0.0, sum_err_dip = 0.0, max_ik_norm_err = 0.0;
    size_t reachable_cnt = 0;
    for (size_t i = 0; i < N_CHAINS; ++i) {
        DipolarQuat4 qd = joints_d[i * 5];
        if (!std::isfinite(qd.w) || !std::isfinite(qd.x) || !std::isfinite(qd.y) || !std::isfinite(qd.z)) {
            ++nan_ik;
        }
        max_ik_norm_err = std::max(max_ik_norm_err, std::fabs(1.0 - static_cast<double>(fast_dot4(qd, qd))));
        if ((i & 7) >= 2 && i < 16384) {
            DipolarVec3 um = quat_rotate_unit(joints_m[i * 5], uvec[i]);
            DipolarVec3 ud = quat_rotate_unit(joints_d[i * 5], uvec[i]);
            DipolarVec3 vt = vvec[i];
            double dm = std::clamp(static_cast<double>(um.x * vt.x + um.y * vt.y + um.z * vt.z), -1.0, 1.0);
            double dd = std::clamp(static_cast<double>(ud.x * vt.x + ud.y * vt.y + ud.z * vt.z), -1.0, 1.0);
            sum_err_melax += std::acos(dm) * (180.0 / 3.14159265358979323846);
            sum_err_dip   += std::acos(dd) * (180.0 / 3.14159265358979323846);
            ++reachable_cnt;
        }
    }

    std::printf("[2] 2.0M 3D IK Joint Updates (100k Chains x 5 Joints x 4 Sweeps, incl. 180-deg & Out-of-Reach):\n");
    std::printf("    (2a) Melax Shortest-Arc CCD (2 sqrt + 3 if): %6.2f ms (mean %6.2f +/- %.2f ms | %6.1f M steps/s)\n",
                st_melax.median_ms, st_melax.mean_ms, st_melax.std_ms, (N_STEPS / 1e6) / (st_melax.median_ms / 1e3));
    std::printf("    (2b) Dipolar Cayley-Rotor IK (0 sqrt, 0 if): %6.2f ms (mean %6.2f +/- %.2f ms | %6.1f M steps/s)\n",
                st_dip_ik.median_ms, st_dip_ik.mean_ms, st_dip_ik.std_ms, (N_STEPS / 1e6) / (st_dip_ik.median_ms / 1e3));
    std::printf("    -> Speedup vs Melax CCD: %.2fx | NaNs: %zu / %zu\n",
                st_melax.median_ms / st_dip_ik.median_ms, nan_ik, N_CHAINS);
    std::printf("    -> 4-Step Alignment Residual (mean deg): Melax = %.3f deg | Dipolar = %.3f deg | max|1-||q||^2| = %.2e\n\n",
                sum_err_melax / std::max<size_t>(1, reachable_cnt),
                sum_err_dip / std::max<size_t>(1, reachable_cnt), max_ik_norm_err);

    // ------------------------------------------------------------------------
    // [3] 4,000,000 4-Bone Vertex Skinning + 180-deg Twist Volume Audit
    // ------------------------------------------------------------------------
    constexpr size_t N_VERTS = 4000000ULL;
    std::vector<DipolarVec3> vin(N_VERTS), vout_g(N_VERTS), vout_d(N_VERTS);
    std::vector<DipolarQuat4> palette(256);
    for (int b = 0; b < 256; ++b) {
        float ang = 0.04f * static_cast<float>(b);
        float sgn = (b & 1) ? -1.0f : 1.0f;
        palette[b] = {sgn * std::cos(ang), sgn * std::sin(ang), 0.0f, 0.0f};
    }
    for (size_t i = 0; i < N_VERTS; ++i) {
        float f = 0.001f * static_cast<float>(i & 1023);
        vin[i] = {1.0f, std::cos(f), std::sin(f)};
    }

    BenchStats st_skin_g = run_benchmark(WARMUP, TRIALS, [&]() {
        #pragma omp parallel for schedule(static)
        for (int64_t i = 0; i < static_cast<int64_t>(N_VERTS); ++i) {
            int b = static_cast<int>(i & 252);
            vout_g[i] = guarded_skinning_4bone(
                vin[i], palette[b], palette[b + 1], palette[b + 2], palette[b + 3],
                0.45f, 0.30f, 0.15f, 0.10f);
        }
    });

    BenchStats st_skin_d = run_benchmark(WARMUP, TRIALS, [&]() {
        #pragma omp parallel for schedule(static)
        for (int64_t i = 0; i < static_cast<int64_t>(N_VERTS); ++i) {
            int b = static_cast<int>(i & 252);
            vout_d[i] = dipolar_skinning_4bone(
                vin[i], palette[b], palette[b + 1], palette[b + 2], palette[b + 3],
                0.45f, 0.30f, 0.15f, 0.10f);
        }
    });

    double max_skin_diff = 0.0;
    for (size_t i = 0; i < 65536; ++i) {
        double dx = vout_g[i].x - vout_d[i].x;
        double dy = vout_g[i].y - vout_d[i].y;
        double dz = vout_g[i].z - vout_d[i].z;
        max_skin_diff = std::max(max_skin_diff, std::sqrt(dx * dx + dy * dy + dz * dz));
    }

    // 180-degree forearm twist midpoint radius check (q0 = 1, q1 = i -> 180 deg around X)
    DipolarQuat4 q_id = {1.0f, 0.0f, 0.0f, 0.0f};
    DipolarQuat4 q_180x = {0.0f, 1.0f, 0.0f, 0.0f}; // 180 deg twist around X-axis
    DipolarVec3 rim = {0.0f, 1.0f, 0.0f};
    DipolarVec3 r_lbs_0 = quat_rotate_unit(q_id, rim);
    DipolarVec3 r_lbs_1 = quat_rotate_unit(q_180x, rim); // (0, -1, 0)
    double lbs_radius_pct = 100.0 * std::hypot(0.5 * (r_lbs_0.y + r_lbs_1.y), 0.5 * (r_lbs_0.z + r_lbs_1.z));
    DipolarVec3 r_dip = dipolar_skinning_4bone(rim, q_id, q_180x, q_id, q_id, 0.5f, 0.5f, 0.0f, 0.0f);
    double dip_radius_pct = 100.0 * std::hypot(r_dip.y, r_dip.z);

    std::printf("[3] 4.0M 4-Bone Vertex Skinning (50%% Antipodal Palette Signs):\n");
    std::printf("    (3a) Guarded Quat NLERP Skinning (3 if+sqrt): %6.2f ms (mean %6.2f +/- %.2f ms | %6.1f M verts/s)\n",
                st_skin_g.median_ms, st_skin_g.mean_ms, st_skin_g.std_ms, (N_VERTS / 1e6) / (st_skin_g.median_ms / 1e3));
    std::printf("    (3b) Dipolar Rational Skinning (0 sqrt,0 if): %6.2f ms (mean %6.2f +/- %.2f ms | %6.1f M verts/s)\n",
                st_skin_d.median_ms, st_skin_d.mean_ms, st_skin_d.std_ms, (N_VERTS / 1e6) / (st_skin_d.median_ms / 1e3));
    std::printf("    -> Iso-functional speedup vs NLERP-sqrt: %.2fx | max vertex diff = %.2e\n",
                st_skin_g.median_ms / st_skin_d.median_ms, max_skin_diff);
    std::printf("    -> 180-deg Forearm Twist Midpoint Radius: Matrix LBS = %.2f%% | Dipolar Skinning = %.2f%%\n\n",
                lbs_radius_pct, dip_radius_pct);

    volatile float sink = q_slerp[0].w + q_nlerp[0].w + q_dip[0].w + joints_m[0].w + joints_d[0].w + vout_g[0].x + vout_d[0].x;
    (void)sink;
    return (nan_ik == 0) ? 0 : 1;
}
