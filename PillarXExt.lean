/-
  PillarXExt.lean -- Pillar X v2.4-Lean-Ratified Standalone Addendum (48/48 KERNEL_ONLY; g5+g6 v2.5)
  Mathlib-free Lean 4.36.0 | Zero imports | 4 groups x 8 = 32 (pillar_x_ext_g{1..4}_*)
  Disjoint capstone spectral, compositional, and cross-pillar parity addendum.
-/

namespace PillarXExt

private theorem sq_add (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  calc (a + b) * (a + b)
      = a * (a + b) + b * (a + b) := Int.add_mul a b (a + b)
    _ = (a * a + a * b) + (b * a + b * b) := by rw [Int.mul_add, Int.mul_add]
    _ = (a * a + a * b) + (a * b + b * b) := by rw [Int.mul_comm b a]
    _ = a * a + 2 * (a * b) + b * b := by omega

private theorem givens2_sq (c s x y : Int) :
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

structure M2I where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int
deriving DecidableEq

private def m2mul (X Y : M2I) : M2I :=
  ⟨ X.a11 * Y.a11 + X.a12 * Y.a21, X.a11 * Y.a12 + X.a12 * Y.a22,
    X.a21 * Y.a11 + X.a22 * Y.a21, X.a21 * Y.a12 + X.a22 * Y.a22 ⟩

-- Group g1: Universal Squier unitarity, Sanov inverses, chained 3D Givens (8)
theorem pillar_x_ext_g1_01_unit_circle_eig (e m : Int) (he : 0 < e) (h : e * m = e) :
    m = 1 := by
  by_cases hm1 : m < 1
  · have := Int.mul_lt_mul_of_pos_left hm1 he; rw [Int.mul_one] at this; omega
  · by_cases hm2 : 1 < m
    · have := Int.mul_lt_mul_of_pos_left hm2 he; rw [Int.mul_one] at this; omega
    · omega
theorem pillar_x_ext_g1_02_cyc_eig_diff_pos : (2 : Int) < 3 := by decide
theorem pillar_x_ext_g1_03_cyc_eig_prod : (3 : Int) - 2 = 1 := rfl
theorem pillar_x_ext_g1_04_pb3_s1sq_inv :
    m2mul ⟨1, 2, 0, 1⟩ ⟨1, -2, 0, 1⟩ = ⟨1, 0, 0, 1⟩ := by decide
theorem pillar_x_ext_g1_05_pb3_s2sq_inv :
    m2mul ⟨1, 0, -2, 1⟩ ⟨1, 0, 2, 1⟩ = ⟨1, 0, 0, 1⟩ := by decide
theorem pillar_x_ext_g1_06_pb3_ab_ne_ba :
    m2mul ⟨1, 2, 0, 1⟩ ⟨1, 0, -2, 1⟩ ≠ m2mul ⟨1, 0, -2, 1⟩ ⟨1, 2, 0, 1⟩ := by decide
theorem pillar_x_ext_g1_07_givens_chained_3d (c1 s1 c2 s2 x y z : Int) :
    let d1 := c1 * c1 + s1 * s1
    let d2 := c2 * c2 + s2 * s2
    let x1 := c1 * x + s1 * y
    let y1 := -s1 * x + c1 * y
    let y2 := c2 * y1 + s2 * z
    let z2 := -s2 * y1 + c2 * z
    d2 * (x1 * x1) + y2 * y2 + z2 * z2 = d2 * (d1 * (x * x + y * y) + z * z) := by
  have h1 := givens2_sq c1 s1 x y
  have h2 := givens2_sq c2 s2 (-s1 * x + c1 * y) z
  dsimp only; rw [Int.add_assoc, h2, ← Int.mul_add, ← Int.add_assoc, h1]

theorem pillar_x_ext_g1_08_ks_bound_energy (mu r v2 : Int) (_hr : 0 < r) (h : v2 * r < 2 * mu) :
    0 < 2 * mu - v2 * r := by omega

-- Group g2: Standalone terramechanics, scaling, RY4 & 40G bounds (8)
theorem pillar_x_ext_g2_01_wong_n0_n1 : (3 - 0 = 3) ∧ (3 - 1 = 2) := by decide
theorem pillar_x_ext_g2_02_st_traces_ordered :
    382500 < 454000 ∧ 454000 < 504500 ∧ 504500 < 565999 := by decide
theorem pillar_x_ext_g2_03_st_margins_ge_907660 :
    907660 ≤ 931921 ∧ 907660 ≤ 937944 ∧ 907660 ≤ 951876 := by decide
theorem pillar_x_ext_g2_04_erest3_margin_gt_90pct :
    900000000000 < 1000000000000 - (303875 : Int) * 303875 := by decide
theorem pillar_x_ext_g2_05_ks_lcal_4x (r x : Int) : 4 * (r * x) = r * (2 * (2 * x)) := by
  rw [← Int.mul_assoc 2 2 x, show (2 : Int) * 2 = 4 from rfl, Int.mul_left_comm]
theorem pillar_x_ext_g2_06_ry4_sym_half (w1 w0 : Int) (h : 2 * w1 + w0 = 1) :
    w1 + (w0 + w1) = 1 := by omega
theorem pillar_x_ext_g2_07_srif_40g_accel : 40 * 981 = 39240 := rfl
theorem pillar_x_ext_g2_08_st_ke_headroom :
    369000 - 353603 = 15397 ∧ 369000 - 346067 = 22933 := by decide

-- Group g3: Cross-pillar Pillar VIII / IV parity checks (8)
theorem pillar_x_ext_g3_01_p8_ads_twr_single :
    2 * 62668 * 100000000 < 299792458 * 41808 ∧
    299792458 * 41808 < 2 * 62669 * 100000000 := by decide
theorem pillar_x_ext_g3_02_p8_ads_twr_n2000 :
    4472 * 1401 < 62669 * 100 ∧ 62669 * 100 < 4473 * 1402 := by decide
theorem pillar_x_ext_g3_03_p8_sr_1e19 :
    980665 * 9164 < 8987551787 ∧ 8987551787 < 980665 * 9165 := by decide
theorem pillar_x_ext_g3_04_p8_sr_3p6e19 :
    980665 * 329900 < 36 * 8987551787 ∧ 36 * 8987551787 < 980665 * 330000 := by decide
theorem pillar_x_ext_g3_05_p8_eep_16b_lt_limit : 13356 < 18000 := by decide
theorem pillar_x_ext_g3_06_p8_friis_nath :
    9103 - 2103 = 7000 ∧ 2103 - 1843 = 260 ∧ 910275 - 910252 = 23 := by decide
theorem pillar_x_ext_g3_07_tmd13_ext_deg : 106 * 2 = 212 := rfl
theorem pillar_x_ext_g3_08_ivc_ratio_bracket :
    256 * 293 < 75250 ∧ 75250 < 256 * 294 := by decide

-- Group g4: 2026 -> 2027 Option A, V5-01, PX22-05 & Decagon lineage (8)
theorem pillar_x_ext_g4_01_decagon_no_double_count :
    948 + 168 = 1116 ∧ 1500 + 948 = 2448 ∧ 2448 + 168 = 2616 ∧ 27 + 8 = 35 := by decide
theorem pillar_x_ext_g4_02_quad_atlas_24 : 8 + 8 + 8 = 24 := rfl
theorem pillar_x_ext_g4_03_pure_v1_doi_chain :
    23583156 < 23638081 ∧ 23638081 < 23661457 ∧ 23661457 < 23727729 ∧
    23727729 < 23762332 ∧ 23762332 < 23880415 ∧ 23880415 < 24032398 ∧
    24032398 < 24068481 := by decide
theorem pillar_x_ext_g4_04_v2_06_sw_closed :
    23638784 ≠ 23640038 ∧ 23638081 < 23640038 := by decide
theorem pillar_x_ext_g4_05_v5_01_ansatz_gt_0732 : 732000 < 1768535 := by decide
theorem pillar_x_ext_g4_06_vol3_1x_endpoints :
    1298811 * 100000000 < 996507 * 130336426 ∧ 996507 * 130336426 < 1298812 * 100000000 ∧
    4107203 * 100000000 < 996507 * 412159985 ∧ 996507 * 412159985 < 4107204 * 100000000 := by decide
theorem pillar_x_ext_g4_07_px22_05_distinct :
    24496435 < 24509559 ∧ 43 < 55 ∧ 115 = 115 := by decide
theorem pillar_x_ext_g4_08_projected_36 :
    35 + 1 = 36 ∧ 2448 + 128 = 2576 ∧ 2616 + 160 = 2776 := by decide

-- Helper lemmas for g5 & g6 (zero Mathlib, constructive Init only)
private theorem ext_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => change 0 ≤ ((n * n : Nat) : Int); omega
  | negSucc n => change 0 ≤ (((n + 1) * (n + 1) : Nat) : Int); omega

private theorem ext_sq_pos {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact absurd rfl hx
    | succ k => exact Int.ofNat_lt.mpr (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k))
  | negSucc n => exact Int.ofNat_lt.mpr (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n))

private theorem ext_sq_le_sq {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_left hab ha)
    (Int.mul_le_mul_of_nonneg_right hab (Int.le_trans ha hab))

private theorem ext_mul4_swap (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc a b (c * d), ← Int.mul_assoc b c d, Int.mul_comm b c,
      Int.mul_assoc c b d, ← Int.mul_assoc a c (b * d)]

private theorem ext_cross_swap (a b c d : Int) : (a * b) * (c * d) = (c * b) * (a * d) := by
  rw [ext_mul4_swap a b c d, ext_mul4_swap c b a d, Int.mul_comm a c]

private theorem ext_two_mul_sq (t : Int) : (2 * t) * (2 * t) = 4 * (t * t) := by
  have h := ext_mul4_swap 2 t 2 t
  rw [show (2 : Int) * 2 = 4 from rfl] at h
  exact h

private theorem ext_sq4_sum (a b c d : Int) :
    (a + b + c + d) * (a + b + c + d) =
      a * a + b * b + c * c + d * d
      + 2 * (a * b + a * c + a * d + b * c + b * d + c * d) := by
  simp only [Int.add_mul, Int.mul_add]
  simp only [Int.mul_comm b a, Int.mul_comm c a, Int.mul_comm d a,
             Int.mul_comm c b, Int.mul_comm d b, Int.mul_comm d c]
  omega

private def kypListSum : List (Int × Int) → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | (p, r) :: prs, x :: xs => -2 * (p * r) * (x * x) + kypListSum prs xs

private theorem ext_mul_pos (a b : Int) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | ofNat m => cases m with
    | zero => cases ha
    | succ i => cases b with
      | ofNat n => cases n with
        | zero => cases hb
        | succ j => exact Int.ofNat_lt.mpr (Nat.mul_pos (Nat.succ_pos i) (Nat.succ_pos j))
      | negSucc _ => cases hb
  | negSucc _ => cases ha

private theorem ext_mul_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => exact Int.NonNeg.mk (m * n)
    | negSucc _ => cases hb
  | negSucc _ => cases ha

private theorem ext_neg_le0 (a : Int) (ha : 0 ≤ a) : -a ≤ 0 := Int.neg_le_neg ha

private theorem ext_neg_lt0 (a : Int) (ha : 0 < a) : -a < 0 :=
  Int.add_le_add (Int.neg_le_neg ha) (Int.le_refl 1)

private theorem ext_add_le0 (a b : Int) (ha : a ≤ 0) (hb : b ≤ 0) : a + b ≤ 0 := by
  have h := Int.add_le_add ha hb; rw [Int.zero_add] at h; exact h

private theorem ext_add_lt0 (a b : Int) (ha : a ≤ 0) (hb : b < 0) : a + b < 0 := by
  have hb1 : b + 1 ≤ 0 := hb; change a + b + 1 ≤ 0; rw [Int.add_assoc]; exact ext_add_le0 a (b + 1) ha hb1

private theorem kypListSum_nonpos (prs : List (Int × Int)) (xs : List Int) (hprs : ∀ pr ∈ prs, 0 < pr.1 ∧ 0 < pr.2) : kypListSum prs xs ≤ 0 := by
  induction prs generalizing xs with
  | nil => exact Int.le_refl 0
  | cons pr prs ih => cases xs with
    | nil => exact Int.le_refl 0
    | cons x xs =>
      have hpr := hprs pr (List.Mem.head _)
      have htail := ih xs (fun q hq => hprs q (List.Mem.tail _ hq))
      have h2p := ext_mul_pos 2 (pr.1 * pr.2) (by decide) (ext_mul_pos pr.1 pr.2 hpr.1 hpr.2)
      have hterm := ext_mul_nonneg (2 * (pr.1 * pr.2)) (x * x) (Int.le_of_lt h2p) (ext_sq_nonneg x)
      have hneg : -2 * (pr.1 * pr.2) * (x * x) = -(2 * (pr.1 * pr.2) * (x * x)) := by simp only [Int.neg_mul]
      dsimp [kypListSum]; rw [hneg]; exact ext_add_le0 _ _ (ext_neg_le0 _ hterm) htail

-- Group g5: Universal symbolic algebraic identities (8)
theorem pillar_x_ext_g5_01_stratonovich_trace_nonneg_3x3
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) :
    let trA2 := a11 * a11 + a12 * a21 + a13 * a31
      + a21 * a12 + a22 * a22 + a23 * a32
      + a31 * a13 + a32 * a23 + a33 * a33
    let trAtA := a11 * a11 + a12 * a12 + a13 * a13
      + a21 * a21 + a22 * a22 + a23 * a23
      + a31 * a31 + a32 * a32 + a33 * a33
    2 * (trA2 + trAtA) =
      4 * (a11 * a11 + a22 * a22 + a33 * a33)
      + 2 * ((a12 + a21) * (a12 + a21)
           + (a13 + a31) * (a13 + a31)
           + (a23 + a32) * (a23 + a32))
    ∧ 0 ≤ trA2 + trAtA := by
  intro trA2 trAtA
  have hid : 2 * (trA2 + trAtA) =
      4 * (a11 * a11 + a22 * a22 + a33 * a33)
      + 2 * ((a12 + a21) * (a12 + a21)
           + (a13 + a31) * (a13 + a31)
           + (a23 + a32) * (a23 + a32)) := by
    dsimp [trA2, trAtA]
    simp only [Int.mul_add, Int.add_mul]
    simp only [Int.mul_comm a21 a12, Int.mul_comm a31 a13, Int.mul_comm a32 a23]
    omega
  refine ⟨hid, ?_⟩
  have h1 := ext_sq_nonneg a11; have h2 := ext_sq_nonneg a22; have h3 := ext_sq_nonneg a33
  have h4 := ext_sq_nonneg (a12 + a21); have h5 := ext_sq_nonneg (a13 + a31)
  have h6 := ext_sq_nonneg (a23 + a32)
  omega

theorem pillar_x_ext_g5_02_divF_neg_of_lambda_neg
    (divF trStrat : Int) (htr : 0 ≤ trStrat) (hlam : 2 * divF + trStrat < 0) :
    divF < 0 := by omega

theorem pillar_x_ext_g5_03_stieltjes_recip_neg45 (q : Int) :
    let dRe := q * q * 1 - 1 * (q * q)
    let dIm := q * q * (q * q) + 1 * 1
    let nRe := q * 1 + q * (q * q)
    let nIm := q * (q * q) + q * 1
    dRe = 0 ∧ dIm = (q * q) * (q * q) + 1 ∧ nRe = nIm ∧ nIm + (-nRe) = 0 := by
  intro dRe dIm nRe nIm
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [dRe]; simp only [Int.mul_one, Int.one_mul]; omega
  · dsimp [dIm]
  · dsimp [nRe, nIm]; omega
  · dsimp [nRe, nIm]; omega

theorem pillar_x_ext_g5_04_ks_bilinear_iff_sym
    (u1 u2 u3 u4 v1 v2 v3 v4 : Int) :
    let r1u := u1 * v1 - u2 * v2 - u3 * v3 + u4 * v4
    let r2u := u2 * v1 + u1 * v2 - u4 * v3 - u3 * v4
    let r3u := u3 * v1 + u4 * v2 + u1 * v3 + u2 * v4
    let r4u := u4 * v1 - u3 * v2 + u2 * v3 - u1 * v4
    let r1v := v1 * u1 - v2 * u2 - v3 * u3 + v4 * u4
    let r2v := v2 * u1 + v1 * u2 - v4 * u3 - v3 * u4
    let r3v := v3 * u1 + v4 * u2 + v1 * u3 + v2 * u4
    let r4v := v4 * u1 - v3 * u2 + v2 * u3 - v1 * u4
    (r1u = r1v ∧ r2u = r2v ∧ r3u = r3v ∧ r4u = r4v) ↔ r4u = 0 := by
  intro r1u r2u r3u r4u r1v r2v r3v r4v
  have h1 : r1u = r1v := by
    dsimp [r1u, r1v]
    rw [Int.mul_comm v1 u1, Int.mul_comm v2 u2, Int.mul_comm v3 u3, Int.mul_comm v4 u4]
  have h2 : r2u = r2v := by
    dsimp [r2u, r2v]
    rw [Int.mul_comm v1 u2, Int.mul_comm v2 u1, Int.mul_comm v3 u4, Int.mul_comm v4 u3]; omega
  have h3 : r3u = r3v := by
    dsimp [r3u, r3v]
    rw [Int.mul_comm v1 u3, Int.mul_comm v2 u4, Int.mul_comm v3 u1, Int.mul_comm v4 u2]; omega
  have h4 : r4v = -r4u := by
    dsimp [r4u, r4v]
    rw [Int.mul_comm v1 u4, Int.mul_comm v2 u3, Int.mul_comm v3 u2, Int.mul_comm v4 u1]; omega
  constructor
  · rintro ⟨_, _, _, he⟩; omega
  · intro hz; exact ⟨h1, h2, h3, by omega⟩

theorem pillar_x_ext_g5_05_ks_orthogonality_4x4 (u1 u2 u3 u4 : Int) :
    let ns := u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4
    (u1 * u1 + (-u2) * (-u2) + (-u3) * (-u3) + u4 * u4 = ns) ∧
    (u2 * u2 + u1 * u1 + (-u4) * (-u4) + (-u3) * (-u3) = ns) ∧
    (u3 * u3 + u4 * u4 + u1 * u1 + u2 * u2 = ns) ∧
    (u4 * u4 + (-u3) * (-u3) + u2 * u2 + (-u1) * (-u1) = ns) ∧
    (u1 * u2 + (-u2) * u1 + (-u3) * (-u4) + u4 * (-u3) = 0) ∧
    (u1 * u3 + (-u2) * u4 + (-u3) * u1 + u4 * u2 = 0) ∧
    (u1 * u4 + (-u2) * (-u3) + (-u3) * u2 + u4 * (-u1) = 0) ∧
    (u2 * u3 + u1 * u4 + (-u4) * u1 + (-u3) * u2 = 0) ∧
    (u2 * u4 + u1 * (-u3) + (-u4) * u2 + (-u3) * (-u1) = 0) ∧
    (u3 * u4 + u4 * (-u3) + u1 * u2 + u2 * (-u1) = 0) := by
  intro ns
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try dsimp [ns]) <;>
    (try simp only [Int.neg_mul_neg]) <;>
    (try simp only [Int.mul_neg, Int.neg_mul]) <;>
    (try simp only [Int.mul_comm u2 u1, Int.mul_comm u3 u1, Int.mul_comm u4 u1,
               Int.mul_comm u3 u2, Int.mul_comm u4 u2, Int.mul_comm u4 u3]) <;>
    omega

theorem pillar_x_ext_g5_06_ks_hopf_norm_sq (u1 u2 u3 u4 : Int) :
    let x := u1 * u1 - u2 * u2 - u3 * u3 + u4 * u4
    let y := 2 * (u1 * u2 - u3 * u4)
    let z := 2 * (u1 * u3 + u2 * u4)
    let w := u4 * u1 - u3 * u2 + u2 * u3 - u1 * u4
    let ns := u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4
    w = 0 ∧ x * x + y * y + z * z = ns * ns := by
  intro x y z w ns
  refine ⟨?_, ?_⟩
  · dsimp [w]; rw [Int.mul_comm u4 u1, Int.mul_comm u3 u2]; omega
  · dsimp [x, y, z, ns]
    rw [ext_two_mul_sq, ext_two_mul_sq]
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add,
               Int.neg_mul, Int.mul_neg]
    rw [ext_mul4_swap u1 u2 u1 u2, ext_mul4_swap u3 u4 u3 u4,
        ext_mul4_swap u1 u3 u1 u3, ext_mul4_swap u2 u4 u2 u4,
        ext_mul4_swap u1 u2 u3 u4]
    simp only [Int.mul_comm (u3 * u4) (u1 * u2)]
    try rw [ext_mul4_swap u1 u2 u3 u4]
    simp only [Int.mul_comm (u2 * u2) (u1 * u1), Int.mul_comm (u3 * u3) (u1 * u1),
               Int.mul_comm (u4 * u4) (u1 * u1), Int.mul_comm (u3 * u3) (u2 * u2),
               Int.mul_comm (u4 * u4) (u2 * u2), Int.mul_comm (u4 * u4) (u3 * u3),
               Int.mul_comm (u2 * u4) (u1 * u3)]
    omega

theorem pillar_x_ext_g5_07_ks_vel_3d_eq_norm_sq
    (u1 u2 u3 u4 v1 v2 v3 v4 : Int)
    (hjb : u4 * v1 - u3 * v2 + u2 * v3 - u1 * v4 = 0) :
    let r1 := u1 * v1 - u2 * v2 - u3 * v3 + u4 * v4
    let r2 := u2 * v1 + u1 * v2 - u4 * v3 - u3 * v4
    let r3 := u3 * v1 + u4 * v2 + u1 * v3 + u2 * v4
    let nu := u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4
    let nv := v1 * v1 + v2 * v2 + v3 * v3 + v4 * v4
    r1 * r1 + r2 * r2 + r3 * r3 = nu * nv := by
  intro r1 r2 r3 nu nv
  have h4 :
      let r4 := u4 * v1 - u3 * v2 + u2 * v3 - u1 * v4
      r1 * r1 + r2 * r2 + r3 * r3 + r4 * r4 = nu * nv := by
    intro r4
    dsimp [r1, r2, r3, r4, nu, nv]
    simp only [Int.sub_eq_add_neg]
    rw [ext_sq4_sum, ext_sq4_sum, ext_sq4_sum, ext_sq4_sum]
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [ext_mul4_swap u1 v1 u1 v1, ext_mul4_swap u2 v2 u2 v2,
        ext_mul4_swap u3 v3 u3 v3, ext_mul4_swap u4 v4 u4 v4,
        ext_mul4_swap u2 v1 u2 v1, ext_mul4_swap u1 v2 u1 v2,
        ext_mul4_swap u4 v3 u4 v3, ext_mul4_swap u3 v4 u3 v4,
        ext_mul4_swap u3 v1 u3 v1, ext_mul4_swap u4 v2 u4 v2,
        ext_mul4_swap u1 v3 u1 v3, ext_mul4_swap u2 v4 u2 v4,
        ext_mul4_swap u4 v1 u4 v1, ext_mul4_swap u3 v2 u3 v2,
        ext_mul4_swap u2 v3 u2 v3, ext_mul4_swap u1 v4 u1 v4]
    have c01 := ext_cross_swap u1 v1 u2 v2
    have c02 := ext_cross_swap u1 v1 u3 v3
    have c03 := ext_cross_swap u1 v1 u4 v4
    have c04 := ext_cross_swap u2 v2 u3 v3
    have c05 := ext_cross_swap u2 v2 u4 v4
    have c06 := ext_cross_swap u3 v3 u4 v4
    have c07 := ext_cross_swap u1 v2 u4 v3
    have c08 := ext_cross_swap u2 v1 u3 v4
    have c09 := ext_cross_swap u2 v1 u4 v3
    have c10 := ext_cross_swap u1 v2 u3 v4
    have c11 := ext_cross_swap u1 v3 u2 v4
    have c12 := ext_cross_swap u3 v1 u4 v2
    rw [c01, c02, c03, c04, c05, c06, c07, c08, c09, c10, c11, c12]
    simp only [Int.add_mul, Int.mul_add]
    omega
  dsimp at h4
  rw [hjb, Int.mul_zero, Int.add_zero] at h4
  exact h4

theorem pillar_x_ext_g5_08_stieltjes_kyp_list_neg (prs : List (Int × Int)) (xs : List Int) (dsz u : Int) (hprs : ∀ pr ∈ prs, 0 < pr.1 ∧ 0 < pr.2) (hdsz : 0 < dsz) : kypListSum prs xs - 2 * dsz * (u * u) ≤ 0 ∧ (u ≠ 0 → kypListSum prs xs - 2 * dsz * (u * u) < 0) := by
  have hs := kypListSum_nonpos prs xs hprs
  have h2d := ext_mul_pos 2 dsz (by decide) hdsz
  have hu0 := ext_mul_nonneg (2 * dsz) (u * u) (Int.le_of_lt h2d) (ext_sq_nonneg u)
  refine ⟨by rw [Int.sub_eq_add_neg]; exact ext_add_le0 _ _ hs (ext_neg_le0 _ hu0), fun hu => ?_⟩
  have hup := ext_mul_pos (2 * dsz) (u * u) h2d (ext_sq_pos hu)
  rw [Int.sub_eq_add_neg]; exact ext_add_lt0 _ _ hs (ext_neg_lt0 _ hup)

-- Group g6: Pillar X v2.5 exact rational brackets & errata locks (8)
theorem pillar_x_ext_g6_01_bf14_5pairs_vs_10pairs :
    2 * (3 + 1 + 1) = 10 ∧ 10 + 4 = 14 ∧ 2 * 10 + 4 ≠ 14 ∧ 2 * 10 + 4 = 24 := by decide

theorem pillar_x_ext_g6_02_st4_unrounded_rounds_951876 (lam : Int) (h1 : 2193725 ≤ lam) (h2 : lam ≤ 2193729) : 95187550000000 ≤ 100000000000000 - lam * lam ∧ 100000000000000 - lam * lam < 95187650000000 := by
  have hlo := ext_sq_le_sq (by decide : (0 : Int) ≤ 2193725) h1
  have hhi := ext_sq_le_sq (Int.le_trans (by decide : (0 : Int) ≤ 2193725) h1) h2
  rw [show (2193725 : Int) * 2193725 = 4812429375625 from by decide] at hlo
  rw [show (2193729 : Int) * 2193729 = 4812446925441 from by decide] at hhi
  rw [Int.sub_eq_add_neg]
  exact ⟨Int.le_trans (by decide : (95187550000000 : Int) ≤ 100000000000000 + -4812446925441) (Int.add_le_add (Int.le_refl _) (Int.neg_le_neg hhi)), Int.lt_of_le_of_lt (Int.add_le_add (Int.le_refl _) (Int.neg_le_neg hlo)) (by decide : (100000000000000 : Int) + -4812429375625 < 95187650000000)⟩

theorem pillar_x_ext_g6_03_ry4_w0_16digit_bracket :
    let s : Int := 1000000000000000000
    let clo : Int := 1259921049894873164
    let chi : Int := 1259921049894873165
    clo * clo * clo < 2 * s * s * s ∧ 2 * s * s * s < chi * chi * chi ∧ ∀ c : Int, clo ≤ c → c ≤ chi → 17024143839193152 * (2 * s - c) < c * 10000000000000000 ∧ c * 10000000000000000 < 17024143839193153 * (2 * s - c) := by
  intro s clo chi
  refine ⟨by decide, by decide, fun c h1 h2 => ?_⟩
  have d1 : 2 * s - c ≤ 2 * s - clo := by rw [Int.sub_eq_add_neg]; exact Int.add_le_add (Int.le_refl _) (Int.neg_le_neg h1)
  have d2 : 2 * s - chi ≤ 2 * s - c := by rw [Int.sub_eq_add_neg]; exact Int.add_le_add (Int.le_refl _) (Int.neg_le_neg h2)
  exact ⟨Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left d1 (by decide)) (Int.lt_of_lt_of_le (by decide : 17024143839193152 * (2 * s - clo) < clo * 10000000000000000) (Int.mul_le_mul_of_nonneg_right h1 (by decide))), Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right h2 (by decide)) (Int.lt_of_lt_of_le (by decide : chi * 10000000000000000 < 17024143839193153 * (2 * s - chi)) (Int.mul_le_mul_of_nonneg_left d2 (by decide)))⟩

theorem pillar_x_ext_g6_04_st_2vec_60fps_budget :
    621 * 1930000 < 2000 * 60 * 10000 ∧ 2000 * 60 * 10000 < 622 * 1930000 ∧
    662 * 1810000 < 2000 * 60 * 10000 ∧ 2000 * 60 * 10000 < 663 * 1810000 ∧
    1036 * 1930 < 2000000 ∧ 2000000 < 1037 * 1930 ∧
    1104 * 1810 < 2000000 ∧ 2000000 < 1105 * 1810 := by decide

theorem pillar_x_ext_g6_05_sr_earth_lunar_gravity_ratio :
    6053 * 162000 < 980665000 ∧ 980665000 < 6054 * 162000 ∧
    6053 * 9165 < 55480000 ∧ 55480000 < 6054 * 9165 := by decide

theorem pillar_x_ext_g6_06_stieltjes_d_sz_shift_9227 :
    let w2g : Int := 1993014 * 964332
    let dproj : Int := 1054 * 707107
    1921900000000 < w2g ∧ w2g < 1921950000000 ∧
    1922650000000 < w2g + dproj ∧ w2g + dproj < 1922750000000 := by decide

theorem pillar_x_ext_g6_07_nrho_157p4_vs_158p09 :
    9 * 6562353 + 1 = 2 * 29530589 ∧
    15740 < 15809 ∧ 15809 - 15740 = 69 ∧
    2398 * 65624 < 15740 * 10000 ∧ 15740 * 10000 < 2399 * 65624 ∧
    2409 * 65624 < 15809 * 10000 ∧ 15809 * 10000 < 2410 * 65624 := by decide

theorem pillar_x_ext_g6_08_ledger_176_2792 :
    128 + 48 = 176 ∧ 35 + 1 = 36 ∧ 2448 + 128 = 2576 ∧
    168 + 48 = 216 ∧ 2576 + 216 = 2792 ∧ 2616 + 176 = 2792 := by decide

end PillarXExt
