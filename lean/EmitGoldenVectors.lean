/-
  EmitGoldenVectors — Deterministic Pure-Init Lean 4.37.0 Golden-Vector Generator (`arXiv:2611.22646`)
  Emits 128 balanced exact-rational golden vectors across 8 families (16 each) using
  `ConstellationCore.{RatQ,WireJson}`:
    1. p1_hard_budget_trace          (16 vectors: W1 + 15 adversarial hard vs. soft traces)
    2. p1_clamp_necessity_boundary   (16 vectors: 8 exhausted `< 1` + 8 safe `>= 1` incl. `= 1`)
    3. p2_size_coverage_finsum       (16 vectors: 12 in-envelope + 4 out-of-envelope FinSum checks)
    4. p3_trichotomy_separation      (16 vectors: W2 `r=8` + `r=4` fail + `r=6..20` & rationals)
    5. p3_uniform_amgm_frontier      (16 vectors: W3 tight + under-buffered RT2 + over-buffered)
    6. p3_hindsight_amgm_frontier    (16 vectors: W3 tight + under-buffered + over-buffered RT3)
    7. p4_adaptive_empirical_tracking (16 vectors: oracle recovery + padded domination + unpadded fail)
    8. p5_channel1_cbf_ville_bridge  (16 vectors: Connectome Evergreen cap + 12 safe + 4 Ville breach)

  CLI: `lake exe emit_golden_vectors --stdout` or `lake env lean --run EmitGoldenVectors.lean --stdout`.
-/
import HardConformalCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.WireJson
open HardConformalCert.Core
open HardConformalCert.Spec

/-! ### 1. Canonical Reduced Rational JSON Formatting (`ConstellationCore.WireJson`) -/

private def hcRat (n : Int) (d : Nat) : RatQ :=
  RatQ.mkNorm n d

private def hcFmtRat (q : RatQ) : String :=
  let r := RatQ.reduce q
  jArr [jInt r.num, jNat r.den]

private def hcFmtRatList (xs : List RatQ) : String :=
  jArr (xs.map hcFmtRat)

private def hcFmtBoolList (bs : List Bool) : String :=
  jArr (bs.map jBool)

private def hcPad3 (n : Nat) : String :=
  if n < 10 then "00" ++ toString n
  else if n < 100 then "0" ++ toString n
  else toString n

private def hcVecObj (idx : Nat) (family inputJson expectedJson : String) : String :=
  "  " ++ jObj [
    jField "id" (jStr ("hc_" ++ hcPad3 idx)),
    jField "family" (jStr family),
    jField "input" inputJson,
    jField "expected" expectedJson
  ]

private def hcDivSafe (a b : RatQ) : RatQ :=
  if h : RatQ.lt RatQ.zero b then RatQ.divPos a b h else RatQ.zero

private def hcMkBudgetParams (alpha B : RatQ) : BudgetParams :=
  match ha : RatQ.bltRat RatQ.zero alpha && RatQ.bltRat alpha RatQ.one, hb : RatQ.bleRat RatQ.zero B with
  | true, true =>
    { alpha := alpha
      B := B
      alpha_pos := (RatQ.bltRat_iff RatQ.zero alpha).mp (ConstellationCore.CertComb.bool_and_left ha)
      alpha_lt_one := (RatQ.bltRat_iff alpha RatQ.one).mp (ConstellationCore.CertComb.bool_and_right ha)
      B_nonneg := (RatQ.bleRat_iff RatQ.zero B).mp hb }
  | true, false =>
    { alpha := alpha
      B := RatQ.zero
      alpha_pos := (RatQ.bltRat_iff RatQ.zero alpha).mp (ConstellationCore.CertComb.bool_and_left ha)
      alpha_lt_one := (RatQ.bltRat_iff alpha RatQ.one).mp (ConstellationCore.CertComb.bool_and_right ha)
      B_nonneg := RatQ.le_refl RatQ.zero }
  | false, true =>
    { alpha := RatQ.mkQ 1 10
      B := B
      alpha_pos := by decide
      alpha_lt_one := by decide
      B_nonneg := (RatQ.bleRat_iff RatQ.zero B).mp hb }
  | false, false =>
    { alpha := RatQ.mkQ 1 10
      B := RatQ.zero
      alpha_pos := by decide
      alpha_lt_one := by decide
      B_nonneg := RatQ.le_refl RatQ.zero }

/-! ### 2. Family 1 (`p1_hard_budget_trace`, 16 Vectors) -/

private def fam1Cases : List (RatQ × RatQ × Nat × RatQ × List Bool) := [
  -- 0: Exact W1 witness (alpha=1/10, B=1/2, k=3, M_prev=4/5, e_4=1)
  (w1Alpha, w1Budget, 3, w1MPrev, [true]),
  (hcRat 1 10, hcRat 0 1, 0, RatQ.zero, [true, true, false, true, false, false, true, false]),
  (hcRat 1 10, hcRat 1 2, 0, RatQ.zero, [true, false, true, true, false, true, false, true]),
  (hcRat 1 10, hcRat 1 1, 0, RatQ.zero, [true, true, true, false, false, true, true, false]),
  (hcRat 1 10, hcRat 3 2, 0, RatQ.zero, [true, true, false, true, true, true, false, true]),
  (hcRat 1 8, hcRat 1 4, 0, RatQ.zero, [true, true, true, true, false, false, true, true]),
  (hcRat 1 8, hcRat 3 4, 0, RatQ.zero, [false, true, true, false, true, true, true, false]),
  (hcRat 1 8, hcRat 5 4, 0, RatQ.zero, [true, false, false, true, true, true, true, true]),
  (hcRat 1 5, hcRat 0 1, 0, RatQ.zero, [true, true, true, false, true, true, false, true]),
  (hcRat 1 5, hcRat 2 5, 0, RatQ.zero, [false, false, true, true, true, false, true, true]),
  (hcRat 1 5, hcRat 4 5, 0, RatQ.zero, [true, false, true, false, true, false, true, false]),
  (hcRat 1 5, hcRat 3 2, 0, RatQ.zero, [true, true, true, true, true, false, false, false]),
  (hcRat 1 4, hcRat 1 2, 0, RatQ.zero, [true, true, false, true, true, false, true, true]),
  (hcRat 1 4, hcRat 1 1, 0, RatQ.zero, [false, false, false, false, true, true, true, true]),
  (hcRat 3 10, hcRat 1 5, 0, RatQ.zero, [true, true, true, false, true, false, true, true]),
  (hcRat 3 10, hcRat 2 1, 0, RatQ.zero, [true, true, true, true, true, true, false, true])
]

private def emitFam1 : List String :=
  (List.range fam1Cases.length).zip fam1Cases |>.map fun (i, (alpha, B, k0, m0, errs)) =>
    let p := hcMkBudgetParams alpha B
    let s0 := RatQ.sub (RatQ.add (RatQ.mul p.alpha (RatQ.ofNat k0)) p.B) m0
    let initSt : BudgetState := ⟨k0, m0, s0, 0, 0⟩
    let hFin := runHardTrace p initSt errs
    let sFin := runSoftTrace p initSt errs
    let inp := jObj [
      jField "alpha" (hcFmtRat p.alpha),
      jField "B" (hcFmtRat p.B),
      jField "init_k" (jNat k0),
      jField "init_M" (hcFmtRat m0),
      jField "raw_errors" (hcFmtBoolList errs)
    ]
    let exp := jObj [
      jField "hard_final_k" (jNat hFin.k),
      jField "hard_final_M" (hcFmtRat hFin.M),
      jField "hard_final_S" (hcFmtRat hFin.S),
      jField "hard_clamps" (jNat hFin.clamps),
      jField "hard_violations" (jNat hFin.violations),
      jField "hard_budget_ok" (jBool (RatQ.bleRat RatQ.zero hFin.S && decide (hFin.violations = 0))),
      jField "soft_final_S" (hcFmtRat sFin.S),
      jField "soft_violations" (jNat sFin.violations),
      jField "soft_breached" (jBool (decide (0 < sFin.violations)))
    ]
    hcVecObj (i + 1) "p1_hard_budget_trace" inp exp

/-! ### 3. Family 2 (`p1_clamp_necessity_boundary`, 16 Vectors) -/

private def fam2Cases : List (RatQ × RatQ) := [
  -- 8 exhausted cases (S_prev + alpha < 1)
  (RatQ.zero, hcRat 1 10),
  (hcRat 1 4, hcRat 1 10),
  (hcRat 1 2, hcRat 1 5),
  (hcRat 3 4, hcRat 1 5),
  (hcRat 7 8, hcRat 1 10),
  (hcRat 89 100, hcRat 1 10),
  (hcRat 19 20, hcRat 1 25),
  (hcRat 99 100, hcRat 1 200),
  -- 8 safe cases (S_prev + alpha >= 1, including exact boundary = 1)
  (hcRat 9 10, hcRat 1 10),
  (hcRat 4 5, hcRat 1 5),
  (hcRat 3 4, hcRat 1 4),
  (hcRat 7 8, hcRat 1 8),
  (hcRat 1 1, hcRat 1 10),
  (hcRat 6 5, hcRat 1 5),
  (hcRat 3 2, hcRat 1 4),
  (hcRat 5 2, hcRat 3 10)
]

private def emitFam2 : List String :=
  (List.range fam2Cases.length).zip fam2Cases |>.map fun (i, (sPrev, alpha)) =>
    let clamped := hardClampNeeded sPrev alpha
    let sMiss := nextSlack sPrev alpha RatQ.one
    let sSafe := nextSlack sPrev alpha RatQ.zero
    let inp := jObj [
      jField "S_prev" (hcFmtRat sPrev),
      jField "alpha" (hcFmtRat alpha)
    ]
    let exp := jObj [
      jField "clamp_needed" (jBool clamped),
      jField "s_unclamped_miss" (hcFmtRat sMiss),
      jField "s_clamped_safe" (hcFmtRat sSafe),
      jField "unclamped_breaches" (jBool (RatQ.bltRat sMiss RatQ.zero))
    ]
    hcVecObj (i + 17) "p1_clamp_necessity_boundary" inp exp

/-! ### 4. Family 3 (`p2_size_coverage_finsum`, 16 Vectors) -/

private def fam3Cases : List (RatQ × RatQ × List RatQ × List RatQ) := [
  (hcRat 1 2, hcRat 2 1, [hcRat 1 10, hcRat 1 5, hcRat 3 10, hcRat 2 5], [hcRat 1 10, hcRat 1 4, hcRat 1 2, hcRat 3 5]),
  (hcRat 1 1, hcRat 3 1, [hcRat 1 4, hcRat 1 4, hcRat 1 4, hcRat 1 4], [hcRat 1 4, hcRat 1 2, hcRat 3 4, hcRat 1 2]),
  (hcRat 3 4, hcRat 5 4, [hcRat 1 2, hcRat 1 3, hcRat 1 6, hcRat 1 1], [hcRat 1 2, hcRat 1 3, hcRat 1 6, hcRat 1 1]),
  (hcRat 2 3, hcRat 3 2, [hcRat 0 1, hcRat 1 5, hcRat 2 5, hcRat 3 5], [hcRat 0 1, hcRat 1 5, hcRat 1 2, hcRat 4 5]),
  (hcRat 1 4, hcRat 4 1, [hcRat 1 8, hcRat 3 8, hcRat 5 8, hcRat 7 8], [hcRat 1 4, hcRat 1 2, hcRat 1 1, hcRat 2 1]),
  (hcRat 1 1, hcRat 2 1, [hcRat 1 6, hcRat 1 3, hcRat 1 2, hcRat 2 3, hcRat 5 6, hcRat 1 1],
                         [hcRat 1 4, hcRat 1 2, hcRat 3 4, hcRat 1 1, hcRat 5 4, hcRat 3 2]),
  (hcRat 1 3, hcRat 2 3, [hcRat 3 10, hcRat 3 10, hcRat 3 10, hcRat 3 10, hcRat 3 10, hcRat 3 10],
                         [hcRat 1 10, hcRat 1 5, hcRat 3 20, hcRat 1 5, hcRat 1 10, hcRat 3 20]),
  (hcRat 5 4, hcRat 5 2, [hcRat 1 5, hcRat 2 5, hcRat 3 5, hcRat 4 5, hcRat 1 1, hcRat 6 5],
                         [hcRat 2 5, hcRat 4 5, hcRat 1 1, hcRat 3 2, hcRat 2 1, hcRat 5 2]),
  (hcRat 1 2, hcRat 1 2, [hcRat 1 4, hcRat 1 2, hcRat 3 4, hcRat 1 1], [hcRat 1 8, hcRat 1 4, hcRat 3 8, hcRat 1 2]),
  (hcRat 2 1, hcRat 5 1, [hcRat 1 10, hcRat 1 10, hcRat 1 5, hcRat 1 5, hcRat 3 10, hcRat 3 10, hcRat 2 5, hcRat 2 5],
                         [hcRat 3 10, hcRat 2 5, hcRat 3 5, hcRat 4 5, hcRat 1 1, hcRat 6 5, hcRat 7 5, hcRat 8 5]),
  (hcRat 3 5, hcRat 9 5, [hcRat 1 2, hcRat 1 2, hcRat 1 2, hcRat 1 2, hcRat 1 2, hcRat 1 2, hcRat 1 2, hcRat 1 2],
                         [hcRat 3 10, hcRat 9 10, hcRat 1 2, hcRat 3 5, hcRat 7 10, hcRat 4 5, hcRat 1 2, hcRat 3 5]),
  (hcRat 1 10, hcRat 1 1, [hcRat 1 1, hcRat 2 1, hcRat 3 1, hcRat 4 1], [hcRat 1 2, hcRat 1 1, hcRat 3 2, hcRat 2 1]),
  -- 4 fail-closed out-of-envelope rows (2 below c1*sum, 2 above c2*sum)
  (hcRat 1 1, hcRat 2 1, [hcRat 1 2, hcRat 1 2, hcRat 1 2, hcRat 1 2], [hcRat 1 4, hcRat 1 4, hcRat 1 4, hcRat 1 4]),
  (hcRat 3 2, hcRat 3 1, [hcRat 1 1, hcRat 1 1, hcRat 1 1, hcRat 1 1], [hcRat 1 1, hcRat 1 1, hcRat 1 1, hcRat 1 1]),
  (hcRat 1 2, hcRat 1 1, [hcRat 1 4, hcRat 1 4, hcRat 1 4, hcRat 1 4], [hcRat 1 2, hcRat 1 2, hcRat 1 2, hcRat 1 2]),
  (hcRat 1 2, hcRat 3 2, [hcRat 1 2, hcRat 1 2, hcRat 1 2, hcRat 1 2], [hcRat 1 1, hcRat 1 1, hcRat 1 1, hcRat 1 1])
]

private def emitFam3 : List String :=
  (List.range fam3Cases.length).zip fam3Cases |>.map fun (i, (c1, c2, ds, exs)) =>
    let cumD := listSumRatQ ds
    let cumE := listSumRatQ exs
    let lo := RatQ.mul c1 cumD
    let hi := RatQ.mul c2 cumD
    let wid := RatQ.sub hi lo
    let inEnv := RatQ.bleRat lo cumE && RatQ.bleRat cumE hi
    let inp := jObj [
      jField "c1" (hcFmtRat c1),
      jField "c2" (hcFmtRat c2),
      jField "deltas" (hcFmtRatList ds),
      jField "excesses" (hcFmtRatList exs)
    ]
    let exp := jObj [
      jField "cum_delta" (hcFmtRat cumD),
      jField "cum_excess" (hcFmtRat cumE),
      jField "lower_bound" (hcFmtRat lo),
      jField "upper_bound" (hcFmtRat hi),
      jField "interval_width" (hcFmtRat wid),
      jField "in_envelope" (jBool inEnv)
    ]
    hcVecObj (i + 33) "p2_size_coverage_finsum" inp exp

/-! ### 5. Family 4 (`p3_trichotomy_separation`, 16 Vectors) -/

private def fam4Cases : List RatQ := [
  w2R,              -- 0: W2 exact r = 8 (42 < 64 < 512, T = 262144)
  hcRat 4 1,        -- 1: sub-threshold r = 4 (18 > 16 -> strict_trichotomy = false)
  hcRat 6 1,        -- 2: boundary r = 6 (30 < 36 < 216 -> true)
  hcRat 7 1,
  hcRat 9 1,
  hcRat 10 1,
  hcRat 11 1,
  hcRat 12 1,
  hcRat 13 1,
  hcRat 14 1,
  hcRat 15 1,
  hcRat 16 1,
  hcRat 18 1,
  hcRat 20 1,
  hcRat 15 2,       -- 14: fractional r = 7.5 >= 7
  hcRat 25 3        -- 15: fractional r = 25/3 >= 7
]

private def emitFam4 : List String :=
  (List.range fam4Cases.length).zip fam4Cases |>.map fun (i, r) =>
    let lp := logProxy r
    let us := uniformScale r
    let hs := hindsightScale r
    let t6 := hcPow6 r
    let ratio := hcDivSafe hs us
    let strictOk := RatQ.bltRat RatQ.zero lp && RatQ.bltRat lp us && RatQ.bltRat us hs
    let inp := jObj [jField "r" (hcFmtRat r)]
    let exp := jObj [
      jField "log_proxy" (hcFmtRat lp),
      jField "uniform_scale" (hcFmtRat us),
      jField "hindsight_scale" (hcFmtRat hs),
      jField "horizon_T" (hcFmtRat t6),
      jField "ratio_hind_over_unif" (hcFmtRat ratio),
      jField "strict_trichotomy" (jBool strictOk)
    ]
    hcVecObj (i + 49) "p3_trichotomy_separation" inp exp

/-! ### 6. Family 5 (`p3_uniform_amgm_frontier`, 16 Vectors) -/

private def fam5Cases : List (RatQ × RatQ × RatQ × RatQ) := [
  -- 0..3: exact AM-GM tight points (0 is exact W3: T=8, v1=1, C=32, delta=1 -> cost=12)
  (w3Tu, w3V1, w3Cu, w3Du),
  (hcRat 1 1, hcRat 2 1, hcRat 1 1, hcRat 1 1),
  (hcRat 4 1, hcRat 1 1, hcRat 1 1, hcRat 1 2),
  (hcRat 16 1, hcRat 1 2, hcRat 16 1, hcRat 1 2),
  -- 4..9: under-buffered delta < delta* (RT2 excess explosion)
  (hcRat 8 1, hcRat 1 1, hcRat 32 1, hcRat 1 2),
  (hcRat 8 1, hcRat 1 1, hcRat 32 1, hcRat 1 4),
  (hcRat 64 1, hcRat 1 1, hcRat 64 1, hcRat 1 8),
  (hcRat 27 1, hcRat 1 1, hcRat 27 1, hcRat 1 6),
  (hcRat 100 1, hcRat 1 2, hcRat 50 1, hcRat 1 10),
  (hcRat 125 1, hcRat 1 1, hcRat 25 1, hcRat 1 10),
  -- 10..15: over-buffered delta > delta*
  (hcRat 8 1, hcRat 1 1, hcRat 32 1, hcRat 2 1),
  (hcRat 8 1, hcRat 1 1, hcRat 32 1, hcRat 3 2),
  (hcRat 64 1, hcRat 1 1, hcRat 64 1, hcRat 1 1),
  (hcRat 27 1, hcRat 2 1, hcRat 54 1, hcRat 1 1),
  (hcRat 10 1, hcRat 3 2, hcRat 15 1, hcRat 2 1),
  (hcRat 32 1, hcRat 1 4, hcRat 8 1, hcRat 3 2)
]

private def emitFam5 : List String :=
  (List.range fam5Cases.length).zip fam5Cases |>.map fun (i, (T, v1, C, d)) =>
    let cost := RatQ.add (RatQ.mul (RatQ.mul T v1) d) (hcDivSafe C (RatQ.mul T (RatQ.sq d)))
    let c3 := hcCube cost
    let rhs := RatQ.mul (RatQ.mul (RatQ.mul (RatQ.mkQ 27 4) (RatQ.sq v1)) C) T
    let gap := RatQ.sub c3 rhs
    let inp := jObj [
      jField "T" (hcFmtRat T),
      jField "v1" (hcFmtRat v1),
      jField "C" (hcFmtRat C),
      jField "delta" (hcFmtRat d)
    ]
    let exp := jObj [
      jField "cost_unif" (hcFmtRat cost),
      jField "cost_unif_cubed" (hcFmtRat c3),
      jField "amgm_rhs" (hcFmtRat rhs),
      jField "gap_cubed" (hcFmtRat gap),
      jField "is_tight" (jBool (RatQ.beqRat gap RatQ.zero)),
      jField "lower_bound_holds" (jBool (RatQ.bleRat rhs c3))
    ]
    hcVecObj (i + 65) "p3_uniform_amgm_frontier" inp exp

/-! ### 7. Family 6 (`p3_hindsight_amgm_frontier`, 16 Vectors) -/

private def fam6Cases : List (RatQ × RatQ × RatQ × RatQ) := [
  -- 0..3: exact AM-GM tight points (0 is exact W3: T=4, v1=1, K=4, delta=1 -> cost=8)
  (w3Th, w3V1, w3Kh, w3Dh),
  (hcRat 9 1, hcRat 1 1, hcRat 1 1, hcRat 1 3),
  (hcRat 16 1, hcRat 1 1, hcRat 4 1, hcRat 1 2),
  (hcRat 25 1, hcRat 2 1, hcRat 2 1, hcRat 1 5),
  -- 4..9: under-buffered delta < sqrt(K/(T*v1))
  (hcRat 4 1, hcRat 1 1, hcRat 4 1, hcRat 1 2),
  (hcRat 4 1, hcRat 1 1, hcRat 4 1, hcRat 1 4),
  (hcRat 16 1, hcRat 1 1, hcRat 4 1, hcRat 1 4),
  (hcRat 64 1, hcRat 1 1, hcRat 4 1, hcRat 1 16),
  (hcRat 100 1, hcRat 1 2, hcRat 8 1, hcRat 1 10),
  (hcRat 36 1, hcRat 1 1, hcRat 9 1, hcRat 1 4),
  -- 10..15: over-buffered delta > sqrt(K/(T*v1))
  (hcRat 4 1, hcRat 1 1, hcRat 4 1, hcRat 2 1),
  (hcRat 4 1, hcRat 1 1, hcRat 4 1, hcRat 3 1),
  (hcRat 16 1, hcRat 1 1, hcRat 4 1, hcRat 1 1),
  (hcRat 64 1, hcRat 1 1, hcRat 4 1, hcRat 1 2),
  (hcRat 25 1, hcRat 1 2, hcRat 2 1, hcRat 1 1),
  (hcRat 12 1, hcRat 3 4, hcRat 3 1, hcRat 3 2)
]

private def emitFam6 : List String :=
  (List.range fam6Cases.length).zip fam6Cases |>.map fun (i, (T, v1, K, d)) =>
    let cost := RatQ.add (RatQ.mul (RatQ.mul T v1) d) (hcDivSafe K d)
    let c2 := RatQ.sq cost
    let rhs := RatQ.mul (RatQ.mul (RatQ.mul (RatQ.ofInt 4) v1) K) T
    let gap := RatQ.sub c2 rhs
    let inp := jObj [
      jField "T" (hcFmtRat T),
      jField "v1" (hcFmtRat v1),
      jField "K" (hcFmtRat K),
      jField "delta" (hcFmtRat d)
    ]
    let exp := jObj [
      jField "cost_hind" (hcFmtRat cost),
      jField "cost_hind_sq" (hcFmtRat c2),
      jField "amgm_rhs" (hcFmtRat rhs),
      jField "gap_sq" (hcFmtRat gap),
      jField "is_tight" (jBool (RatQ.beqRat gap RatQ.zero)),
      jField "lower_bound_holds" (jBool (RatQ.bleRat rhs c2))
    ]
    hcVecObj (i + 81) "p3_hindsight_amgm_frontier" inp exp

/-! ### 8. Family 7 (`p4_adaptive_empirical_tracking`, 16 Vectors) -/

private def fam7Cases : List (RatQ × RatQ × RatQ × RatQ × RatQ × RatQ × Bool) := [
  -- 0..11: padded adaptive tracking (including eps=0 oracle recovery and tight endpoints)
  (hcRat 1 1, hcRat 1 1, RatQ.zero, hcRat 1 5, hcRat 2 1, RatQ.zero, true),
  (hcRat 1 1, hcRat 9 10, hcRat 1 10, hcRat 1 5, hcRat 2 1, hcRat 1 2, true),
  (hcRat 1 1, hcRat 11 10, hcRat 1 10, hcRat 1 5, hcRat 2 1, hcRat 1 2, true),
  (hcRat 3 2, hcRat 11 8, hcRat 1 8, hcRat 1 4, hcRat 3 2, hcRat 1 2, true),
  (hcRat 3 2, hcRat 13 8, hcRat 1 8, hcRat 1 4, hcRat 3 2, hcRat 1 2, true),
  (hcRat 2 1, hcRat 19 10, hcRat 1 10, hcRat 1 2, hcRat 1 1, hcRat 1 5, true),
  (hcRat 2 1, hcRat 21 10, hcRat 1 10, hcRat 1 2, hcRat 1 1, hcRat 1 5, true),
  (hcRat 5 4, hcRat 1 1, hcRat 1 4, hcRat 1 4, hcRat 4 1, hcRat 1 1, true),
  (hcRat 5 4, hcRat 3 2, hcRat 1 4, hcRat 1 4, hcRat 4 1, hcRat 1 1, true),
  (hcRat 7 10, hcRat 13 20, hcRat 1 20, hcRat 1 10, hcRat 5 2, hcRat 1 2, true),
  (hcRat 7 10, hcRat 3 4, hcRat 1 20, hcRat 1 10, hcRat 5 2, hcRat 1 2, true),
  (hcRat 3 1, hcRat 11 4, hcRat 1 4, hcRat 1 2, hcRat 3 1, hcRat 1 2, true),
  -- 12..15: unpadded negative comparison rows (`q_hat = q_star - eps` fails domination!)
  (hcRat 1 1, hcRat 9 10, hcRat 1 10, hcRat 1 5, hcRat 2 1, hcRat 1 2, false),
  (hcRat 3 2, hcRat 11 8, hcRat 1 8, hcRat 1 4, hcRat 3 2, hcRat 1 2, false),
  (hcRat 5 4, hcRat 1 1, hcRat 1 4, hcRat 1 4, hcRat 4 1, hcRat 1 1, false),
  (hcRat 2 1, hcRat 19 10, hcRat 1 10, hcRat 1 2, hcRat 1 1, hcRat 1 5, false)
]

private def emitFam7 : List String :=
  (List.range fam7Cases.length).zip fam7Cases |>.map fun (i, (qStar, qHat, eps, dNom, c2, kappa, padded)) =>
    let dEff := match padded with | true => effectiveInflation dNom eps | false => dNom
    let thresh := RatQ.add qHat dEff
    let oracleTgt := RatQ.add qStar dNom
    let dom := RatQ.bleRat oracleTgt thresh
    let exCost := RatQ.mul c2 (RatQ.sub thresh qStar)
    let ovh := adaptiveOverheadFactor kappa
    let exCap := RatQ.mul (RatQ.mul c2 ovh) dNom
    let within := RatQ.bleRat exCost exCap
    let inp := jObj [
      jField "q_star" (hcFmtRat qStar),
      jField "q_hat" (hcFmtRat qHat),
      jField "eps" (hcFmtRat eps),
      jField "d_nom" (hcFmtRat dNom),
      jField "c2" (hcFmtRat c2),
      jField "kappa" (hcFmtRat kappa),
      jField "padded" (jBool padded)
    ]
    let exp := jObj [
      jField "d_eff" (hcFmtRat dEff),
      jField "threshold" (hcFmtRat thresh),
      jField "oracle_target" (hcFmtRat oracleTgt),
      jField "dominates_oracle" (jBool dom),
      jField "excess_cost" (hcFmtRat exCost),
      jField "overhead_factor" (hcFmtRat ovh),
      jField "excess_cap" (hcFmtRat exCap),
      jField "within_cap" (jBool within)
    ]
    hcVecObj (i + 97) "p4_adaptive_empirical_tracking" inp exp

/-! ### 9. Family 8 (`p5_channel1_cbf_ville_bridge`, 16 Vectors) -/

private def fam8Cases : List (RatQ × RatQ × Nat × RatQ × RatQ × RatQ) := [
  -- 0..11: safe Channel-1 Connectome Evergreen CBF & Ville barrier states
  (hcRat 1 10, connectomeSurfaceCap, 0, hcRat 28 1, hcRat 120 3, hcRat 1 5),
  (hcRat 1 10, connectomeSurfaceCap, 10, hcRat 28 1, hcRat 116 3, hcRat 1 5),
  (hcRat 1 10, hcRat 1 2, 4, hcRat 4 5, hcRat 1 10, hcRat 1 2),
  (hcRat 1 10, hcRat 1 1, 10, hcRat 1 1, hcRat 1 1, hcRat 1 5),
  (hcRat 1 10, hcRat 2 1, 20, hcRat 3 1, hcRat 1 1, hcRat 1 4),
  (hcRat 1 5, hcRat 1 1, 5, hcRat 1 1, hcRat 1 1, hcRat 1 5),
  (hcRat 1 5, hcRat 3 2, 10, hcRat 3 1, hcRat 1 2, hcRat 1 5),
  (hcRat 1 4, hcRat 1 1, 8, hcRat 2 1, hcRat 1 1, hcRat 1 2),
  (hcRat 1 8, hcRat 3 4, 8, hcRat 1 1, hcRat 1 2, hcRat 1 4),
  (hcRat 3 10, hcRat 1 2, 10, hcRat 3 1, hcRat 1 2, hcRat 1 5),
  (hcRat 1 10, hcRat 5 1, 75, hcRat 10 1, hcRat 5 2, hcRat 1 5),
  (hcRat 1 5, hcRat 4 1, 75, hcRat 15 1, hcRat 4 1, hcRat 1 1),
  -- 12..15: unsafe Ville / CBF breach detection rows (W_k > B => S_k < 0)
  (hcRat 1 10, hcRat 1 2, 4, hcRat 11 10, hcRat 1 2, hcRat 1 5),
  (hcRat 1 10, hcRat 1 2, 4, hcRat 9 5, hcRat 0 1, hcRat 1 5),
  (hcRat 1 5, hcRat 1 1, 5, hcRat 5 2, hcRat 1 2, hcRat 1 4),
  (hcRat 1 10, connectomeSurfaceCap, 0, hcRat 70 1, hcRat 10 1, hcRat 1 5)
]

private def emitFam8 : List String :=
  (List.range fam8Cases.length).zip fam8Cases |>.map fun (i, (alpha, B, k, mK, hPrev, gamma)) =>
    let sK := RatQ.sub (RatQ.add (RatQ.mul alpha (RatQ.ofNat k)) B) mK
    let wK := villeExcursion mK alpha k
    let cbfFloor := RatQ.mul (cbfRetention gamma) hPrev
    let slackEq := RatQ.beqRat sK (RatQ.sub B wK)
    let cbfOk := RatQ.bleRat RatQ.zero hPrev && RatQ.bleRat cbfFloor sK && RatQ.bleRat RatQ.zero sK
    let villeOk := RatQ.bleRat wK B
    let inp := jObj [
      jField "alpha" (hcFmtRat alpha),
      jField "B" (hcFmtRat B),
      jField "k" (jNat k),
      jField "M_k" (hcFmtRat mK),
      jField "h_prev" (hcFmtRat hPrev),
      jField "gamma" (hcFmtRat gamma)
    ]
    let exp := jObj [
      jField "S_k" (hcFmtRat sK),
      jField "W_k" (hcFmtRat wK),
      jField "cbf_floor" (hcFmtRat cbfFloor),
      jField "slack_eq_B_minus_W" (jBool slackEq),
      jField "cbf_preserved" (jBool cbfOk),
      jField "ville_safe" (jBool villeOk)
    ]
    hcVecObj (i + 113) "p5_channel1_cbf_ville_bridge" inp exp

/-! ### 10. Combined Deterministic JSON Payload (`128` Vectors) & CLI Entrypoint -/

private def allVectors : List String :=
  emitFam1 ++ emitFam2 ++ emitFam3 ++ emitFam4 ++ emitFam5 ++ emitFam6 ++ emitFam7 ++ emitFam8

private def renderFullJson : String :=
  "{\n" ++
  "  \"schema_version\": \"hardconformalcert.golden_vectors.v1\",\n" ++
  "  \"source\": \"lean/EmitGoldenVectors.lean\",\n" ++
  "  \"total_vectors\": " ++ toString allVectors.length ++ ",\n" ++
  "  \"vectors\": [\n" ++
  String.intercalate ",\n" allVectors ++ "\n" ++
  "  ]\n" ++
  "}\n"

def main (args : List String) : IO Unit := do
  let toStdout := args.any (fun a => a == "--stdout")
  if toStdout then
    IO.print renderFullJson
  else
    IO.FS.writeFile "../artifacts/golden_vectors.json" renderFullJson
    IO.println ("Wrote ../artifacts/golden_vectors.json (" ++ toString allVectors.length ++ " vectors)")
