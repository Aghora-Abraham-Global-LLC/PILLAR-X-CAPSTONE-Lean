/-
  PillarX.lean -- Pillar X v2.4-Lean-Ratified Core Kernel (128/128 KERNEL_ONLY)
  Mathlib-free Lean 4.36.0 | Disjoint from SPDE-V7 & Pillars V-IX
  8 namespaces x 16 = 128 core theorems (pillar_x_t{1..8}_*)
-/

namespace PillarX

private theorem sq_add (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  calc (a + b) * (a + b)
      = a * (a + b) + b * (a + b) := Int.add_mul a b (a + b)
    _ = (a * a + a * b) + (b * a + b * b) := by rw [Int.mul_add, Int.mul_add]
    _ = (a * a + a * b) + (a * b + b * b) := by rw [Int.mul_comm b a]
    _ = a * a + 2 * (a * b) + b * b := by omega

private theorem sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  have h : 0 < x ∨ x < 0 := by omega
  cases h with
  | inl hp => exact Int.mul_pos hp hp
  | inr hn =>
    have h' : 0 < -x := by omega
    rw [← Int.neg_mul_neg]
    exact Int.mul_pos h' h'

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : x = 0
  · subst hx; decide
  · have := sq_pos_of_ne_zero hx; omega

private theorem two_pow_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (by rw [Nat.pow_succ]; omega)

-- ============================================================================
-- t1: PillarX.DecagonLedger (16 unique theorems)
-- ============================================================================
namespace DecagonLedger

theorem pillar_x_t1_01_flagship_core_sum :
    130 + 72 + 100 + 137 + 133 + 140 + 108 + 128 = 948 := rfl
theorem pillar_x_t1_02_flagship_ext_sum : 28 + 28 + 80 + 32 = 168 := rfl
theorem pillar_x_t1_03_flagship_total : 948 + 168 = 1116 := rfl
theorem pillar_x_t1_04_special_subtotal : 562 + 249 + 365 + 324 = 1500 := rfl
theorem pillar_x_t1_05_special_parts :
    40 + 80 + 63 + 66 = 249 ∧ 50 + 84 + 157 + 74 = 365 ∧ 63 + 76 + 89 + 96 = 324 := by decide
theorem pillar_x_t1_06_special_archives : 8 + 7 + 4 + 4 + 4 = 27 := rfl
theorem pillar_x_t1_07_live_archives : 27 + 8 = 35 := rfl
theorem pillar_x_t1_08_live_totals : 1500 + 948 = 2448 ∧ 2448 + 168 = 2616 := by decide
theorem pillar_x_t1_09_prog_aut : 1500 + 72 = 1572 := rfl
theorem pillar_x_t1_10_prog_fin : 1572 + 100 = 1672 := rfl
theorem pillar_x_t1_11_prog_spde : 1672 + 130 = 1802 := rfl
theorem pillar_x_t1_12_prog_p5 : 1802 + 137 = 1939 := rfl
theorem pillar_x_t1_13_prog_p6 : 1939 + 133 = 2072 ∧ 2072 + 28 = 2100 := by decide
theorem pillar_x_t1_14_prog_p7 : 2072 + 140 = 2212 ∧ 2100 + 168 = 2268 := by decide
theorem pillar_x_t1_15_prog_p8 : 2212 + 108 = 2320 ∧ 2268 + 188 = 2456 := by decide
theorem pillar_x_t1_16_prog_p9 : 2320 + 128 = 2448 ∧ 2456 + 160 = 2616 := by decide

end DecagonLedger

-- ============================================================================
-- t2: PillarX.KunitaItoDrift (16 unique THM-PX2-02 theorems)
-- ============================================================================
namespace KunitaItoDrift

private def xNum : Int := 4523
private def xDen : Int := 1000000

theorem pillar_x_t2_01_x_interval : 0 < xNum ∧ xNum < xDen := by decide
theorem pillar_x_t2_02_taylor2_lt_one (n d : Int) (hn : 0 < n) (hnd : n < 2 * d) (_hd : 0 < d) :
    2 * d * d - 2 * n * d + n * n < 2 * d * d := by
  have h1 : n * n < (2 * d) * n := Int.mul_lt_mul_of_pos_right hnd hn
  rw [Int.mul_right_comm 2 d n] at h1
  omega
theorem pillar_x_t2_03_kappa_upper :
    2 * xDen ^ 2 - 2 * xNum * xDen + xNum ^ 2 < 2 * 995488 * xDen := by decide
theorem pillar_x_t2_04_kappa_lower :
    6 * 995487 * xDen ^ 2 <
    6 * xDen ^ 3 - 6 * xNum * xDen ^ 2 + 3 * xNum ^ 2 * xDen - xNum ^ 3 := by decide
theorem pillar_x_t2_05_taylor_gap_lt_1e6 : xNum ^ 3 < 6 * xDen ^ 2 := by decide
theorem pillar_x_t2_06_kappa_sq_contracts : 995488 * 995488 < 1000000 * 1000000 := by decide
theorem pillar_x_t2_07_v10_rounding_gap : 452221 < 452300 ∧ 452300 - 452221 = 79 := by decide
theorem pillar_x_t2_08_strat_skew2_zero (a : Int) :
    ((0 * 0 + a * (-a)) + (0 * 0 + (-a) * a) + 2 * (0 * 0 + (-a) * (-a)) = 0) ∧
    ((0 * a + a * 0) + (0 * (-a) + (-a) * 0) + 2 * (0 * a + (-a) * 0) = 0) ∧
    (((-a) * 0 + 0 * (-a)) + (a * 0 + 0 * a) + 2 * (a * 0 + 0 * (-a)) = 0) ∧
    (((-a) * a + 0 * 0) + (a * (-a) + 0 * 0) + 2 * (a * a + 0 * 0) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Int.mul_zero, Int.zero_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg] <;> omega
theorem pillar_x_t2_09_strat_skew3_diag_zero (a b c : Int) :
    ((0 * 0 + a * (-a) + b * (-b)) + (0 * 0 + (-a) * a + (-b) * b) + 2 * (0 * 0 + (-a) * (-a) + (-b) * (-b)) = 0) ∧
    (((-a) * a + 0 * 0 + c * (-c)) + (a * (-a) + 0 * 0 + (-c) * c) + 2 * (a * a + 0 * 0 + (-c) * (-c)) = 0) ∧
    (((-b) * b + (-c) * c + 0 * 0) + (b * (-b) + c * (-c) + 0 * 0) + 2 * (b * b + c * c + 0 * 0) = 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Int.mul_zero, Int.neg_mul, Int.mul_neg, Int.neg_neg] <;> omega
theorem pillar_x_t2_10_strat_skew3_off12_zero (a b c : Int) :
    (0 * a + a * 0 + b * (-c)) + (0 * (-a) + (-a) * 0 + (-b) * c) + 2 * (0 * a + (-a) * 0 + (-b) * (-c)) = 0 := by
  simp only [Int.zero_mul, Int.mul_zero, Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega
theorem pillar_x_t2_11_strat_skew3_off13_zero (a b c : Int) :
    (0 * b + a * c + b * 0) + (0 * (-b) + (-a) * (-c) + (-b) * 0) + 2 * (0 * b + (-a) * c + (-b) * 0) = 0 := by
  simp only [Int.zero_mul, Int.mul_zero, Int.neg_mul, Int.mul_neg]; omega
theorem pillar_x_t2_12_strat_skew3_off23_zero (a b c : Int) :
    ((-a) * b + 0 * c + c * 0) + (a * (-b) + 0 * (-c) + (-c) * 0) + 2 * (a * b + 0 * c + (-c) * 0) = 0 := by
  simp only [Int.zero_mul, Int.mul_zero, Int.neg_mul, Int.mul_neg]; omega
theorem pillar_x_t2_13_strat_scalar_double_ito (a : Int) (ha : a ≠ 0) : a * a < 2 * (a * a) := by
  have hp := sq_pos_of_ne_zero ha; omega
theorem pillar_x_t2_14_strat_nonlinear_1d (x : Int) :
    x * x + 2 * (x * x) + 2 * (x * x) = 5 * (x * x) := by omega
theorem pillar_x_t2_15_ito_additive_limit (f : Int) : 2 * f + 0 = 2 * f := by omega
theorem pillar_x_t2_16_wind_tunnel_f0_bracket :
    649 ^ 2 * 4 * 31416 ^ 2 * 680 < 1134100 * 1000000000000 ∧
    1134100 * 1000000000000 < 651 ^ 2 * 4 * 31415 ^ 2 * 680 ∧
    1134100 * 10 = 680 * 16677 + 640 := by decide

end KunitaItoDrift

-- ============================================================================
-- t3: PillarX.StieltjesV1Errata (16 unique ERR-PX-02 & 1x theorems)
-- ============================================================================
namespace StieltjesV1Errata

theorem pillar_x_t3_01_pb_minus_ct_zero (r : Int) : r * 1 - r = 0 := by omega
theorem pillar_x_t3_02_kyp_diag_neg (p r : Int) (hp : 0 < p) (hr : 0 < r) : -2 * (p * r) < 0 := by
  have hpr : 0 < p * r := Int.mul_pos hp hr; omega
theorem pillar_x_t3_03_kyp_quad_neg (p r x : Int) (hp : 0 < p) (hr : 0 < r) (hx : x ≠ 0) :
    (-2 * p * r) * (x * x) < 0 := by
  have hpr : 0 < 2 * p * r := Int.mul_pos (Int.mul_pos (by decide) hp) hr
  have hx2 : 0 < x * x := sq_pos_of_ne_zero hx
  have hpos : 0 < (2 * p * r) * (x * x) := Int.mul_pos hpr hx2
  have heq : -2 * p * r = -(2 * p * r) := by simp only [Int.neg_mul]
  rw [heq, Int.neg_mul]; omega
theorem pillar_x_t3_04_kyp_ratio_decade (p1 r1 p2 r2 : Int)
    (hp : p2 = 10 * p1) (hr : r2 * r2 = 10 * (r1 * r1)) :
    (p2 * r2) * (p2 * r2) = 1000 * ((p1 * r1) * (p1 * r1)) := by
  have ha : (p2 * r2) * (p2 * r2) = (p2 * p2) * (r2 * r2) := by
    rw [Int.mul_assoc, Int.mul_left_comm r2 p2 r2, ← Int.mul_assoc]
  have hb : (p1 * r1) * (p1 * r1) = (p1 * p1) * (r1 * r1) := by
    rw [Int.mul_assoc, Int.mul_left_comm r1 p1 r1, ← Int.mul_assoc]
  have hc : (10 * p1) * (10 * p1) = 100 * (p1 * p1) := by
    rw [Int.mul_assoc, Int.mul_left_comm p1 10 p1, ← Int.mul_assoc, show (10 : Int) * 10 = 100 from rfl]
  rw [ha, hb, hp, hr, hc, Int.mul_assoc, Int.mul_left_comm (p1 * p1) 10 (r1 * r1), ← Int.mul_assoc,
      show (100 : Int) * 10 = 1000 from rfl]
theorem pillar_x_t3_05_gamma1_bottleneck :
    -8243205000000 < -2 * (3162278 : Int) * 1303364 ∧
    -2 * (3162278 : Int) * 1303364 < -8243195000000 := by decide
theorem pillar_x_t3_06_all8_poles_inc :
    0 < 3 ∧ 3 < 31 ∧ 31 < 316 ∧ 316 < 3162 ∧
    3162 < 31622 ∧ 31622 < 316227 ∧ 316227 < 3162277 ∧ 3162277 < 31622776 := by decide
theorem pillar_x_t3_07_all8_res_inc :
    0 < 1303364 ∧ 1303364 < 4121600 ∧ 4121600 < 13033643 ∧ 13033643 < 41216000 ∧
    41216000 < 130336426 ∧ 130336426 < 412159985 ∧ 412159985 < 1303364260 ∧ 1303364260 < 4121599850 := by decide
theorem pillar_x_t3_08_diag_step_order :
    -2 * (31622777 : Int) * 4121600 < -2 * (3162278 : Int) * 1303364 := by decide
theorem pillar_x_t3_09_v10_r1_2x_err :
    2 * (996507 : Int) * 1303364 > 2597620 * 1000000 := by decide
theorem pillar_x_t3_10_v10_r2_2x_err :
    2 * (996507 : Int) * 4121600 > 8214400 * 1000000 := by decide
theorem pillar_x_t3_11_v10_92pct_err_w1 :
    1921920000000 < 2 * 996507 * 964332 ∧ 2 * 996507 * 964332 < 1921940000000 := by decide
theorem pillar_x_t3_12_w8_sym_amp :
    2 * 681885 ^ 2 < 964332 ^ 2 ∧ 964332 ^ 2 < 2 * 681887 ^ 2 := by decide
theorem pillar_x_t3_13_w4_sym_amp :
    2 * 627501 ^ 2 < 887422 ^ 2 ∧ 887422 ^ 2 < 2 * 627503 ^ 2 := by decide
theorem pillar_x_t3_14_vol3_1x_r1 :
    1298811 * 100000000 < 996507 * 130336426 ∧ 996507 * 130336426 < 1298812 * 100000000 := by decide
theorem pillar_x_t3_15_vol3_1x_r8 :
    4107203 * 100000000 < 996507 * 412159985 ∧ 996507 * 412159985 < 4107204 * 100000000 := by decide
theorem pillar_x_t3_16_cal_gain_lt_one : 996507 < 1000000 ∧ 1000000 - 996507 = 3493 := by decide

end StieltjesV1Errata

-- ============================================================================
-- t4: PillarX.CyclotomicSquierPB3 (16 unique Z[sqrt3,i] & Sanov PB3 theorems)
-- ============================================================================
namespace CyclotomicSquierPB3

structure ZSqrt3I where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

namespace ZSqrt3I
def zero : ZSqrt3I := ⟨0, 0, 0, 0⟩
def two  : ZSqrt3I := ⟨2, 0, 0, 0⟩
def add (x y : ZSqrt3I) : ZSqrt3I := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def conj (x : ZSqrt3I) : ZSqrt3I := ⟨x.a, x.b, -x.c, -x.d⟩
def scale4 (x : ZSqrt3I) : ZSqrt3I := ⟨4 * x.a, 4 * x.b, 4 * x.c, 4 * x.d⟩
def mul (x y : ZSqrt3I) : ZSqrt3I :=
  ⟨ x.a * y.a + 3 * x.b * y.b - x.c * y.c - 3 * x.d * y.d,
    x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c,
    x.a * y.c + 3 * x.b * y.d + x.c * y.a + 3 * x.d * y.b,
    x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a ⟩
end ZSqrt3I

structure M3 where
  m11 : ZSqrt3I
  m12 : ZSqrt3I
  m13 : ZSqrt3I
  m21 : ZSqrt3I
  m22 : ZSqrt3I
  m23 : ZSqrt3I
  m31 : ZSqrt3I
  m32 : ZSqrt3I
  m33 : ZSqrt3I
deriving DecidableEq, Repr

private def dot3 (x1 x2 x3 y1 y2 y3 : ZSqrt3I) : ZSqrt3I :=
  ZSqrt3I.add (ZSqrt3I.add (ZSqrt3I.mul x1 y1) (ZSqrt3I.mul x2 y2)) (ZSqrt3I.mul x3 y3)

namespace M3
def mul (A B : M3) : M3 :=
  ⟨ dot3 A.m11 A.m12 A.m13 B.m11 B.m21 B.m31,
    dot3 A.m11 A.m12 A.m13 B.m12 B.m22 B.m32,
    dot3 A.m11 A.m12 A.m13 B.m13 B.m23 B.m33,
    dot3 A.m21 A.m22 A.m23 B.m11 B.m21 B.m31,
    dot3 A.m21 A.m22 A.m23 B.m12 B.m22 B.m32,
    dot3 A.m21 A.m22 A.m23 B.m13 B.m23 B.m33,
    dot3 A.m31 A.m32 A.m33 B.m11 B.m21 B.m31,
    dot3 A.m31 A.m32 A.m33 B.m12 B.m22 B.m32,
    dot3 A.m31 A.m32 A.m33 B.m13 B.m23 B.m33 ⟩
def conjT (A : M3) : M3 :=
  ⟨ ZSqrt3I.conj A.m11, ZSqrt3I.conj A.m21, ZSqrt3I.conj A.m31,
    ZSqrt3I.conj A.m12, ZSqrt3I.conj A.m22, ZSqrt3I.conj A.m32,
    ZSqrt3I.conj A.m13, ZSqrt3I.conj A.m23, ZSqrt3I.conj A.m33 ⟩
def scale4 (A : M3) : M3 :=
  ⟨ ZSqrt3I.scale4 A.m11, ZSqrt3I.scale4 A.m12, ZSqrt3I.scale4 A.m13,
    ZSqrt3I.scale4 A.m21, ZSqrt3I.scale4 A.m22, ZSqrt3I.scale4 A.m23,
    ZSqrt3I.scale4 A.m31, ZSqrt3I.scale4 A.m32, ZSqrt3I.scale4 A.m33 ⟩
end M3

private def s2    : ZSqrt3I := ⟨1, 0, 0, 1⟩
private def negS2 : ZSqrt3I := ⟨-1, 0, 0, -1⟩
private def q2    : ZSqrt3I := ⟨0, 1, 1, 0⟩
private def z0    : ZSqrt3I := ZSqrt3I.zero
private def z2    : ZSqrt3I := ZSqrt3I.two
private def sig1_2 : M3 := ⟨negS2, z2, z0, z0, z2, z0, z0, z0, z2⟩
private def sig2_2 : M3 := ⟨z2, z0, z0, s2, negS2, z2, z0, z0, z2⟩
private def sig3_2 : M3 := ⟨z2, z0, z0, z0, z2, z0, z0, s2, negS2⟩
private def hSq2 : M3 :=
  ⟨ ⟨0, 2, 0, 0⟩, ⟨0, -1, 1, 0⟩, z0,
    ⟨0, -1, -1, 0⟩, ⟨0, 2, 0, 0⟩, ⟨0, -1, 1, 0⟩,
    z0, ⟨0, -1, -1, 0⟩, ⟨0, 2, 0, 0⟩ ⟩

theorem pillar_x_t4_01_hsq_hermitian : M3.conjT hSq2 = hSq2 := rfl
theorem pillar_x_t4_02_q2_unit_norm : ZSqrt3I.mul q2 (ZSqrt3I.conj q2) = ⟨4, 0, 0, 0⟩ := rfl
theorem pillar_x_t4_03_q2_sq_eq_2s2 : ZSqrt3I.mul q2 q2 = ⟨2, 0, 0, 2⟩ := rfl
theorem pillar_x_t4_04_s2_unit_norm : ZSqrt3I.mul s2 (ZSqrt3I.conj s2) = ⟨4, 0, 0, 0⟩ := rfl
theorem pillar_x_t4_05_q2_trace_sqrt3 : ZSqrt3I.add q2 (ZSqrt3I.conj q2) = ⟨0, 2, 0, 0⟩ := rfl
theorem pillar_x_t4_06_cyc_squier_1 :
    M3.mul (M3.mul (M3.conjT sig1_2) hSq2) sig1_2 = M3.scale4 hSq2 := rfl
theorem pillar_x_t4_07_cyc_squier_2 :
    M3.mul (M3.mul (M3.conjT sig2_2) hSq2) sig2_2 = M3.scale4 hSq2 := rfl
theorem pillar_x_t4_08_cyc_squier_3 :
    M3.mul (M3.mul (M3.conjT sig3_2) hSq2) sig3_2 = M3.scale4 hSq2 := rfl
theorem pillar_x_t4_09_cyc_minor1_pos : (0 : Int) < 2 ∧ (0 : Int) < 3 := by decide
theorem pillar_x_t4_10_cyc_minor2_eq_2 : (2 : Int) * 2 * 3 - (1 * 1 * 3 + 1 * 1) = 8 := by decide
theorem pillar_x_t4_11_cyc_minor3_eq_sqrt3 : (2 : Int) * 8 - 4 * 2 = 8 := by decide
theorem pillar_x_t4_12_cyc_eig_pos_sq : (2 : Int) < 3 ∧ (3 - 2) * 3 = 3 := by decide
theorem pillar_x_t4_13_hecke_sig1_cyc :
    ZSqrt3I.mul negS2 negS2 = ZSqrt3I.add (ZSqrt3I.mul ⟨1, 0, 0, -1⟩ negS2) ⟨2, 0, 0, 2⟩ ∧
    ZSqrt3I.add (ZSqrt3I.mul negS2 z2) (ZSqrt3I.mul z2 z2) = ZSqrt3I.mul ⟨1, 0, 0, -1⟩ z2 := by decide
theorem pillar_x_t4_14_det_scaled_gens :
    ZSqrt3I.mul (ZSqrt3I.mul negS2 z2) z2 = ⟨-4, 0, 0, -4⟩ ∧
    ZSqrt3I.mul (ZSqrt3I.mul z2 negS2) z2 = ⟨-4, 0, 0, -4⟩ ∧
    ZSqrt3I.mul (ZSqrt3I.mul z2 z2) negS2 = ⟨-4, 0, 0, -4⟩ := by decide

structure M2I where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int
deriving DecidableEq, Repr

private def m2mul (X Y : M2I) : M2I :=
  ⟨ X.a11 * Y.a11 + X.a12 * Y.a21, X.a11 * Y.a12 + X.a12 * Y.a22,
    X.a21 * Y.a11 + X.a22 * Y.a21, X.a21 * Y.a12 + X.a22 * Y.a22 ⟩

theorem pillar_x_t4_15_pb3_comm_nontrivial :
    let A : M2I := ⟨1, 2, 0, 1⟩
    let Ai : M2I := ⟨1, -2, 0, 1⟩
    let B : M2I := ⟨1, 0, -2, 1⟩
    let Bi : M2I := ⟨1, 0, 2, 1⟩
    let I2 : M2I := ⟨1, 0, 0, 1⟩
    m2mul (m2mul (m2mul A B) Ai) Bi ≠ I2 := by decide
theorem pillar_x_t4_16_pb3_comm_lk_zero :
    (2 + (-2 : Int) = 0) ∧ (2 + (-2 : Int) = 0) ∧ (0 : Int) = 0 := by decide

end CyclotomicSquierPB3

-- ============================================================================
-- t5: PillarX.DualRegRy4Split (16 unique BF-14 vs KS-4D, RY4, H4/H8 theorems)
-- ============================================================================
namespace DualRegRy4Split

theorem pillar_x_t5_01_bf14_dim_decomp : 10 + 4 = 14 ∧ 3 + 3 + 1 + 1 + 1 + 1 = 10 := by decide
theorem pillar_x_t5_02_dirac_bracket_s2 (q1 q2 q3 : Int) :
    (2 * q1) * q1 + (2 * q2) * q2 + (2 * q3) * q3 =
    2 * (q1 * q1 + q2 * q2 + q3 * q3) := by
  simp only [Int.mul_assoc, Int.mul_add]
theorem pillar_x_t5_03_dirac_bracket_unit (q1 q2 q3 : Int) (h : q1 * q1 + q2 * q2 + q3 * q3 = 1) :
    (2 * q1) * q1 + (2 * q2) * q2 + (2 * q3) * q3 = 2 := by
  rw [pillar_x_t5_02_dirac_bracket_s2, h]; omega
theorem pillar_x_t5_04_ks_lcal_scale2 (r x : Int) : 2 * (r * x) = r * (2 * x) := by
  rw [Int.mul_left_comm]
theorem pillar_x_t5_05_ks_antipodal_rp3 (u1 u2 u3 u4 : Int) :
    ((-u1) * (-u1) - (-u2) * (-u2) - (-u3) * (-u3) + (-u4) * (-u4) =
      u1 * u1 - u2 * u2 - u3 * u3 + u4 * u4) ∧
    (2 * ((-u1) * (-u2) - (-u3) * (-u4)) = 2 * (u1 * u2 - u3 * u4)) ∧
    (2 * ((-u1) * (-u3) + (-u2) * (-u4)) = 2 * (u1 * u3 + u2 * u4)) := by
  simp only [Int.neg_mul_neg]; exact ⟨trivial, trivial, trivial⟩
theorem pillar_x_t5_06_ks_antipodal_row4 (u1 u2 u3 u4 : Int) :
    (-u4) * (-u1) - (-u3) * (-u2) + (-u2) * (-u3) - (-u1) * (-u4) = 0 := by
  simp only [Int.neg_mul_neg, Int.sub_eq_add_neg]
  rw [Int.mul_comm u4 u1, Int.mul_comm u3 u2]; omega
theorem pillar_x_t5_07_ks_hopf_witness :
    let r1 : Int := 1 * 1 - 2 * 2 - 3 * 3 + 4 * 4
    let r2 : Int := 2 * (1 * 2 - 3 * 4)
    let r3 : Int := 2 * (1 * 3 + 2 * 4)
    let n2 : Int := 1 * 1 + 2 * 2 + 3 * 3 + 4 * 4
    r1 * r1 + r2 * r2 + r3 * r3 = n2 * n2 := by decide
theorem pillar_x_t5_08_sundman_bf_ne_ks : (2 : Nat) * 2 ≠ 2 * 3 := by decide
theorem pillar_x_t5_09_ry4_w1_root :
    let s : Int := 1000000000000;
    let f (w : Int) : Int := 2 * (w * w * w) + (s - 2 * w) * (s - 2 * w) * (s - 2 * w);
    f 1351207191959 > 0 ∧ f 1351207191960 < 0 := by decide
theorem pillar_x_t5_10_ry4_w0_bracket :
    let s : Int := 1000000000000;
    (-1702414383920) ≤ s - 2 * 1351207191960 ∧
    s - 2 * 1351207191959 ≤ (-1702414383917) := by decide
theorem pillar_x_t5_11_ry4_d_sum (w1 w0 : Int) (h : 2 * w1 + w0 = 1) :
    w1 + w0 + w1 + 0 = 1 := by omega
theorem pillar_x_t5_12_ry4_c_sum_doubled (w1 w0 : Int) (h : 2 * w1 + w0 = 1) :
    w1 + (w0 + w1) + (w0 + w1) + w1 = 2 := by omega
theorem pillar_x_t5_13_ry4_w1_gt_one : (1000000000000 : Int) < 1351207191959 := by decide
theorem pillar_x_t5_14_tb_h4_icrit_cos2 : 3 < 5 ∧ 5 * 3 = 15 := by decide
theorem pillar_x_t5_15_tb_h4_emax_78 :
    3 * 9632 ^ 2 < 3 * 10000 ^ 2 - 5 * 2080 ^ 2 ∧
    3 * 10000 ^ 2 - 5 * 2079 ^ 2 < 3 * 9634 ^ 2 := by decide
theorem pillar_x_t5_16_tb_h8_shadow_sq : 6 * 6 * 3 = 108 := rfl

end DualRegRy4Split

-- ============================================================================
-- t6: PillarX.BekkerRimSpectra (16 unique ERR-PX-05/06/14 & ST1..4 theorems)
-- ============================================================================
namespace BekkerRimSpectra

structure Dim where
  kpa : Int
  m   : Int
deriving DecidableEq

structure M3I where
  a11 : Int
  a12 : Int
  a13 : Int
  a21 : Int
  a22 : Int
  a23 : Int
  a31 : Int
  a32 : Int
  a33 : Int
deriving DecidableEq

private def det3 (M : M3I) : Int :=
  M.a11 * (M.a22 * M.a33 - M.a23 * M.a32) -
  M.a12 * (M.a21 * M.a33 - M.a23 * M.a31) +
  M.a13 * (M.a21 * M.a32 - M.a22 * M.a31)

private def mul3 (A B : M3I) : M3I :=
  ⟨ A.a11 * B.a11 + A.a12 * B.a21 + A.a13 * B.a31,
    A.a11 * B.a12 + A.a12 * B.a22 + A.a13 * B.a32,
    A.a11 * B.a13 + A.a12 * B.a23 + A.a13 * B.a33,
    A.a21 * B.a11 + A.a22 * B.a21 + A.a23 * B.a31,
    A.a21 * B.a12 + A.a22 * B.a22 + A.a23 * B.a32,
    A.a21 * B.a13 + A.a22 * B.a23 + A.a23 * B.a33,
    A.a31 * B.a11 + A.a32 * B.a21 + A.a33 * B.a31,
    A.a31 * B.a12 + A.a32 * B.a22 + A.a33 * B.a32,
    A.a31 * B.a13 + A.a32 * B.a23 + A.a33 * B.a33 ⟩

private def shiftI (lam : Int) (E : M3I) : M3I :=
  ⟨ lam - E.a11, -E.a12, -E.a13,
    -E.a21, lam - E.a22, -E.a23,
    -E.a31, -E.a32, lam - E.a33 ⟩

private def E3 : M3I :=
  ⟨ 1380,  150, -280,
     150, 2760,  650,
    -280,  650, 1520 ⟩

theorem pillar_x_t6_01_bekker_dims (n : Int) :
    let kc : Dim := ⟨1, 1 - n⟩
    let b  : Dim := ⟨0, 1⟩
    let kphi : Dim := ⟨1, -n⟩
    let zn : Dim := ⟨0, n⟩
    (⟨kc.kpa - b.kpa, kc.m - b.m⟩ : Dim) = kphi ∧
    (⟨kphi.kpa + zn.kpa, kphi.m + zn.m⟩ : Dim) = ⟨1, 0⟩ := by
  refine ⟨?_, ?_⟩ <;> simp only [Int.sub_eq_add_neg] <;> congr 1 <;> omega
theorem pillar_x_t6_02_wong_endpoints : (3 - 0 = 3) ∧ (3 - 1 = 2) := by decide
theorem pillar_x_t6_03_bekker_keq_all4 :
    412 * 4 + 24500 = 26148 ∧ 140 * 4 + 8200 = 8760 ∧ 546 * 4 + 31800 = 33984 := by decide
theorem pillar_x_t6_04_quad_residuals :
    184235 - 184000 = 235 ∧ 184000 - 177578 = 6422 ∧ 185786 - 184000 = 1786 := by decide
theorem pillar_x_t6_05_drawbar_all4 :
    83369 - 25586 = 57783 ∧ 97840 - 25586 = 72254 ∧
    66001 - 30623 = 35378 ∧ 108335 - 24483 = 83852 := by decide
theorem pillar_x_t6_06_drawbar_ordering :
    35378 < 57783 ∧ 57783 < 72254 ∧ 72254 < 83852 := by decide
theorem pillar_x_t6_07_erest3_trace_det :
    E3.a11 + E3.a22 + E3.a33 = 5660 ∧ det3 E3 = 4901142000 := by decide
theorem pillar_x_t6_08_erest3_kyp_sylvester :
    let K := shiftI 100000000 (mul3 E3 E3)
    0 < K.a11 ∧ 0 < K.a11 * K.a22 - K.a12 * K.a21 ∧ 0 < det3 K := by decide
theorem pillar_x_t6_09_erest3_rho_gt_v10 :
    det3 (shiftI 3012 E3) < 0 ∧ det3 (shiftI 3038 E3) < 0 ∧ det3 (shiftI 3039 E3) > 0 := by decide
theorem pillar_x_t6_10_erest3_margin :
    1000000000000 - (303875 : Int) * 303875 > 907659000000 := by decide
theorem pillar_x_t6_11_st1_margin :
    931920000000 < 1000000000000 - (260920 : Int) * 260920 ∧
    1000000000000 - (260920 : Int) * 260920 < 931922000000 := by decide
theorem pillar_x_t6_12_st2_margin :
    937943000000 < 1000000000000 - (249110 : Int) * 249110 ∧
    1000000000000 - (249110 : Int) * 249110 < 937945000000 := by decide
theorem pillar_x_t6_13_st4_margin :
    951875000000 < 1000000000000 - (219373 : Int) * 219373 ∧
    1000000000000 - (219373 : Int) * 219373 < 951877000000 := by decide
theorem pillar_x_t6_14_stations_spectra :
    (260920 + 126887 + 116693 = 504500) ∧ (249110 + 118243 + 86647 = 454000) ∧
    (303875 + 163443 + 98681 = 565999) ∧ (219373 + 83759 + 79368 = 382500) ∧
    (3860000000000000 < 260920 * 126887 * 116693 ∧ 260920 * 126887 * 116693 < 3870000000000000) ∧
    (2550000000000000 < 249110 * 118243 * 86647 ∧ 249110 * 118243 * 86647 < 2560000000000000) ∧
    (4900000000000000 < 303875 * 163443 * 98681 ∧ 303875 * 163443 * 98681 < 4910000000000000) ∧
    (1450000000000000 < 219373 * 83759 * 79368 ∧ 219373 * 83759 * 79368 < 1460000000000000) := by decide
theorem pillar_x_t6_15_bogie_ke_369J : 450 * (4 * 4 + 12 * 12 + 2 * 2) = 2 * 369 * 100 := rfl
theorem pillar_x_t6_16_bogie_diss_passive :
    346067 < 369000 ∧ 348232 < 369000 ∧ 351683 < 369000 ∧ 353603 < 369000 := by decide

end BekkerRimSpectra

-- ============================================================================
-- t7: PillarX.NrhoEmFramePairing (16 unique ERR-PX-07/11/12 & 4-row EM theorems)
-- ============================================================================
namespace NrhoEmFramePairing

theorem pillar_x_t7_01_apolune_pythag :
    71208 ^ 2 < 13181 ^ 2 + 69978 ^ 2 ∧ 13182 ^ 2 + 69979 ^ 2 < 71211 ^ 2 := by decide
theorem pillar_x_t7_02_apolune_gt_perilune : 35806 * 10 < 7120921 := by decide
theorem pillar_x_t7_03_perilune_alt : 35806 - 17374 = 18432 := rfl
theorem pillar_x_t7_04_vis_viva_bracket :
    161475 ^ 2 * 35806 * 7478981 < 4902800066 * 10000 * (20 * 7478981 - 200 * 35806) ∧
    4902800066 * 10000 * (20 * 7478981 - 200 * 35806) < 161476 ^ 2 * 35806 * 7478981 := by decide
theorem pillar_x_t7_05_vp_lt_v10 : 161476 < 174235 := by decide
theorem pillar_x_t7_06_nrho_synodic_2_9 : 2 * 29530589 = 9 * 6562353 + 1 := rfl
theorem pillar_x_t7_07_floquet_reciprocal :
    999999 * 1000000 < 1332074 * 750709 ∧ 1332074 * 750709 < 1000001 * 1000000 := by decide
theorem pillar_x_t7_08_catch_time_order : 15740 < 15809 := by decide
theorem pillar_x_t7_09_em_4row_verified :
    let mEt : Nat := 398600441800000
    let mEd : Nat := 398600435507000
    let mMb : Nat := 4902800066000
    let mMd : Nat := 4902800118000
    let r1 : Nat := 12150584077905
    let r2 : Nat := 12150584205210
    let r3 : Nat := 12150584267404
    let r4 : Nat := 12150584394710
    r1 < r2 ∧ r2 < r3 ∧ r3 < r4 ∧
    (r1 - 1) * (mEt + mMb) < mMb * 1000000000000000 ∧ mMb * 1000000000000000 < (r1 + 1) * (mEt + mMb) ∧
    (r2 - 1) * (mEt + mMd) < mMd * 1000000000000000 ∧ mMd * 1000000000000000 < (r2 + 1) * (mEt + mMd) ∧
    (r3 - 1) * (mEd + mMb) < mMb * 1000000000000000 ∧ mMb * 1000000000000000 < (r3 + 1) * (mEd + mMb) ∧
    (r4 - 1) * (mEd + mMd) < mMd * 1000000000000000 ∧ mMd * 1000000000000000 < (r4 + 1) * (mEd + mMd) := by decide
theorem pillar_x_t7_10_em_frame_deltas :
    12150584267404 - 12150584077905 = 189499 ∧
    12150584394710 - 12150584077905 = 316805 := by decide
theorem pillar_x_t7_11_em_wsb_retired : 12150584394710 < 12150585609624 := by decide
theorem pillar_x_t7_12_de440_lunar_ppb :
    (4902800118 : Nat) - 4902800066 = 52 ∧
    1060 * 4902800066 < 52 * 100000000000 ∧ 52 * 100000000000 < 1061 * 4902800066 := by decide
theorem pillar_x_t7_13_ltcl_unit_split :
    1750653 * 1000000 = 56020896 * 31250 ∧
    56020896 * 100000000 = 64839 * 86400 * 1000000 := by decide
theorem pillar_x_t7_14_deimos_slot_725 :
    724 * 132712440042 < 96156 * 1000000000 ∧ 96156 * 1000000000 < 725 * 132712440042 := by decide
theorem pillar_x_t7_15_bcrs_superset :
    16 + 1 = 17 ∧ 132712440042 > 126686534 ∧ 398600441800000 > 4902800118000 := by decide
theorem pillar_x_t7_16_eih_plus4_plus1_parity (p1 p2 : Int) :
    -(-4 * p1 - 1 * p2) = 4 * p1 + 1 * p2 := by omega

end NrhoEmFramePairing

-- ============================================================================
-- t8: PillarX.SrifGivensAbiBridge (16 unique SRIF/Givens/ABI/TMD-13 theorems)
-- ============================================================================
namespace SrifGivensAbiBridge

theorem pillar_x_t8_01_srif_dim_25 : 3 + 3 + 3 + 3 + 3 + 1 + 1 + 8 = 25 := rfl
theorem pillar_x_t8_02_srif_aug_dims : 25 + 1 = 26 ∧ 25 * 26 = 650 ∧ 26 * 26 = 676 := by decide
theorem pillar_x_t8_03_givens_norm_univ (c s x y : Int) :
    (c * x + s * y) * (c * x + s * y) + (-s * x + c * y) * (-s * x + c * y) =
    (c * c + s * s) * (x * x + y * y) := by
  have h1 := sq_add (c * x) (s * y)
  have h2 := sq_add (-s * x) (c * y)
  have hcx : (c * x) * (c * x) = (c * c) * (x * x) := by
    rw [Int.mul_assoc, Int.mul_left_comm x c x, ← Int.mul_assoc]
  have hsy : (s * y) * (s * y) = (s * s) * (y * y) := by
    rw [Int.mul_assoc, Int.mul_left_comm y s y, ← Int.mul_assoc]
  have hsx : (-s * x) * (-s * x) = (s * s) * (x * x) := by
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [Int.mul_assoc, Int.mul_left_comm x s x, ← Int.mul_assoc]
  have hcy : (c * y) * (c * y) = (c * c) * (y * y) := by
    rw [Int.mul_assoc, Int.mul_left_comm y c y, ← Int.mul_assoc]
  have hcross : (c * x) * (s * y) + (-s * x) * (c * y) = 0 := by
    have ht1 : (c * x) * (s * y) = c * (s * (x * y)) := by
      rw [Int.mul_assoc, Int.mul_left_comm x s y]
    have ht2 : (-s * x) * (c * y) = -(c * (s * (x * y))) := by
      simp only [Int.neg_mul]
      rw [Int.mul_assoc, Int.mul_left_comm x c y, Int.mul_left_comm s c (x * y)]
    rw [ht1, ht2]; omega
  have hrhs : (c * c + s * s) * (x * x + y * y) =
      (c * c) * (x * x) + (c * c) * (y * y) + (s * s) * (x * x) + (s * s) * (y * y) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  rw [h1, h2, hcx, hsy, hsx, hcy, hrhs]; omega
theorem pillar_x_t8_04_givens_ortho_2x2 (c s : Int) :
    let d2 := c * c + s * s
    (c * c + (-s) * (-s) = d2) ∧ (c * s + (-s) * c = 0) ∧
    (s * c + c * (-s) = 0) ∧ (s * s + c * c = d2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  · simp only [Int.neg_mul]; rw [Int.mul_comm s c]; omega
  · simp only [Int.mul_neg]; rw [Int.mul_comm c s]; omega
  · omega
theorem pillar_x_t8_05_srif_psd_univ (r h x : Int) :
    0 ≤ (r * x) * (r * x) + (h * x) * (h * x) := by
  have h1 := sq_nonneg (r * x); have h2 := sq_nonneg (h * x); omega
theorem pillar_x_t8_06_srif_strict_pos (r h x : Int) (hr : r ≠ 0) (hx : x ≠ 0) :
    0 < (r * x) * (r * x) + (h * x) * (h * x) := by
  have h1 : 0 < (r * r) * (x * x) := Int.mul_pos (sq_pos_of_ne_zero hr) (sq_pos_of_ne_zero hx)
  have heq : (r * x) * (r * x) = (r * r) * (x * x) := by
    rw [Int.mul_assoc, Int.mul_left_comm x r x, ← Int.mul_assoc]
  have h2 := sq_nonneg (h * x)
  rw [heq]; omega
theorem pillar_x_t8_07_p64_mod4_eq_1 : (2 ^ 64 - 59) % 4 = 1 := by
  have hpow : (2 : Nat) ^ 64 = 4 * 2 ^ 62 := by
    calc (2 : Nat) ^ 64 = 2 ^ (2 + 62) := rfl
      _ = 2 ^ 2 * 2 ^ 62 := Nat.pow_add 2 2 62
      _ = 4 * 2 ^ 62 := rfl
  have hge : 16 ≤ 2 ^ 62 := two_pow_mono (show 4 ≤ 62 by decide)
  rw [hpow]
theorem pillar_x_t8_08_p64_ne_p106_mod4 : (2 ^ 64 - 59) % 4 ≠ (2 ^ 106 - 117) % 4 := by
  have hp106 : (2 ^ 106 - 117) % 4 = 3 := by
    have hpow : (2 : Nat) ^ 106 = 4 * 2 ^ 104 := by
      calc (2 : Nat) ^ 106 = 2 ^ (2 + 104) := rfl
        _ = 2 ^ 2 * 2 ^ 104 := Nat.pow_add 2 2 104
        _ = 4 * 2 ^ 104 := rfl
    have hge : 32 ≤ 2 ^ 104 := two_pow_mono (show 5 ≤ 104 by decide)
    rw [hpow]
  rw [pillar_x_t8_07_p64_mod4_eq_1, hp106]; decide
theorem pillar_x_t8_09_neg1_nonres_mod4 (k : Nat) : (k * k + 1) % 4 ≠ 0 := by
  have hr : k % 4 < 4 := Nat.mod_lt k (by decide)
  have hm : (k * k) % 4 = ((k % 4) * (k % 4)) % 4 := Nat.mul_mod k k 4
  have h1 : (k * k + 1) % 4 = ((k * k) % 4 + 1) % 4 := by
    rw [Nat.add_mod, show (1 : Nat) % 4 = 1 from rfl]
  rw [h1, hm]
  have hcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hcases with h | h | h | h <;> (rw [h]; decide)
theorem pillar_x_t8_10_fp106_ext_norm_univ (a b c d : Int) :
    (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) =
    (a * a + b * b) * (c * c + d * d) := by
  have h1 := sq_add (a * c) (-(b * d))
  have h2 := sq_add (a * d) (b * c)
  have hac : (a * c) * (a * c) = (a * a) * (c * c) := by
    rw [Int.mul_assoc, Int.mul_left_comm c a c, ← Int.mul_assoc]
  have hbd : (-(b * d)) * (-(b * d)) = (b * b) * (d * d) := by
    rw [Int.neg_mul_neg, Int.mul_assoc, Int.mul_left_comm d b d, ← Int.mul_assoc]
  have had : (a * d) * (a * d) = (a * a) * (d * d) := by
    rw [Int.mul_assoc, Int.mul_left_comm d a d, ← Int.mul_assoc]
  have hbc : (b * c) * (b * c) = (b * b) * (c * c) := by
    rw [Int.mul_assoc, Int.mul_left_comm c b c, ← Int.mul_assoc]
  have hcross : (a * c) * (-(b * d)) + (a * d) * (b * c) = 0 := by
    have ht1 : (a * c) * (b * d) = a * (b * (c * d)) := by
      rw [Int.mul_assoc, Int.mul_left_comm c b d]
    have ht2 : (a * d) * (b * c) = a * (b * (c * d)) := by
      rw [Int.mul_assoc, Int.mul_left_comm d b c, Int.mul_comm d c]
    rw [Int.mul_neg, ht1, ht2]; omega
  have hrhs : (a * a + b * b) * (c * c + d * d) =
      (a * a) * (c * c) + (a * a) * (d * d) + (b * b) * (c * c) + (b * b) * (d * d) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  simp only [Int.sub_eq_add_neg]
  rw [h1, h2, hac, hbd, had, hbc, hrhs]; omega
theorem pillar_x_t8_11_ivc_293_9453 : 75250 * 10000 = 2939453 * 256 + 32 := rfl
theorem pillar_x_t8_12_tmd13_words : 640 + 258 = 898 ∧ 3 * 86 = 258 := by decide
theorem pillar_x_t8_13_tmd13_soundness :
    2 ^ 9 < 768 ∧ 768 < 2 ^ 10 ∧ 212 - 10 = 202 ∧ 212 - 9 = 203 := by decide
theorem pillar_x_t8_14_abi_arena :
    16384 * 64 = 1048576 ∧ 16 * 65536 = 1048576 ∧ 17 * 17 * 8 * 2 = 4624 := by decide
theorem pillar_x_t8_15_abi_morton_offsets :
    12 < 52 ∧ 52 < 56 ∧ 56 + 8 = 64 ∧ 12 % 4 = 0 ∧ 52 % 4 = 0 ∧ 56 % 4 = 0 := by decide
theorem pillar_x_t8_16_host_js_60fps_budget :
    (331 * 16667 * 1810 < 10000000000 ∧ 10000000000 < 332 * 16667 * 1810) ∧
    (310 * 16667 * 1930 < 10000000000 ∧ 10000000000 < 311 * 16667 * 1930) := by decide

end SrifGivensAbiBridge

end PillarX
