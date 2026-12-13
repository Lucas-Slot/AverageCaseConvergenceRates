import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerEvaluation

/-! Composition in the bidisk Wiener space on a smaller polydisk. The
substitution is Lipschitz in the two spatial series uniformly in the monomial degree. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def wienerPow (f : BidiskWiener) : ℕ → BidiskWiener
  | 0 => seriesMonomial (0,0)
  | k+1 => wienerMul f (wienerPow f k)

theorem wienerPow_norm {f : BidiskWiener} (hf : ‖f‖ ≤ 1) (k : ℕ) : ‖wienerPow f k‖ ≤ 1 := by
  induction k with
  | zero => simp [wienerPow]
  | succ k ih => exact (wienerMul_bound ..).trans (mul_le_one₀ hf (norm_nonneg _) ih)

theorem wienerMul_sub_bound (x y u v : BidiskWiener) :
    ‖wienerMul x u-wienerMul y v‖ ≤ ‖x‖*‖u-v‖+‖x-y‖*‖v‖ := by
  have he : wienerMul x u-wienerMul y v=wienerMul x (u-v)+wienerMul (x-y) v := by
    simp only [map_sub,ContinuousLinearMap.sub_apply]; abel
  rw [he]
  exact (norm_add_le ..).trans (add_le_add (wienerMul_bound ..) (wienerMul_bound ..))

theorem wienerPow_sub_bound {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) {f g : BidiskWiener}
    (hf : ‖f‖ ≤ q) (hg : ‖g‖ ≤ q) (k : ℕ) : ‖wienerPow f k-wienerPow g k‖ ≤ ‖f-g‖/(1-q) := by
  have hp : 0 < 1-q := by linarith
  induction k with
  | zero => simp [wienerPow,div_nonneg (norm_nonneg _) hp.le]
  | succ k ih =>
    apply (wienerMul_sub_bound ..).trans
    calc _ ≤ q*(‖f-g‖/(1-q))+‖f-g‖*1 := add_le_add (mul_le_mul hf ih (norm_nonneg _) hq)
              (mul_le_mul_of_nonneg_left (wienerPow_norm (hg.trans hq₁.le) _) (norm_nonneg _))
         _ = _ := by field_simp; ring

def wienerSubstColumn (Z : BidiskWiener × BidiskWiener) (i : ℕ × ℕ) :=
  wienerMul (wienerPow Z.1 i.1) (wienerPow Z.2 i.2)

theorem wienerSubstColumn_norm {Z : BidiskWiener × BidiskWiener} (hz : ‖Z‖ ≤ 1) (i : ℕ × ℕ) :
    ‖wienerSubstColumn Z i‖ ≤ 1 := (wienerMul_bound ..).trans (mul_le_one₀
      (wienerPow_norm ((le_max_left ..).trans hz) _) (norm_nonneg _) (wienerPow_norm ((le_max_right ..).trans hz) _))

theorem wienerSubstColumn_diff {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) {X Y : BidiskWiener × BidiskWiener}
    (hX : ‖X‖ ≤ q) (hY : ‖Y‖ ≤ q) (i : ℕ × ℕ) :
    ‖wienerSubstColumn X i-wienerSubstColumn Y i‖ ≤ 2*‖X-Y‖/(1-q) := by
  have hp : 0 < 1-q := by linarith
  have hx₁ := (le_max_left ..).trans hX
  have hx₂ := (le_max_right ..).trans hX
  have hy₁ := (le_max_left ..).trans hY
  have hy₂ := (le_max_right ..).trans hY
  have h₁ := (wienerPow_sub_bound hq hq₁ hx₁ hy₁ i.1).trans
    (div_le_div_of_nonneg_right (show ‖X.1-Y.1‖ ≤ ‖X-Y‖ from le_max_left ..) hp.le)
  have h₂ := (wienerPow_sub_bound hq hq₁ hx₂ hy₂ i.2).trans
    (div_le_div_of_nonneg_right (show ‖X.2-Y.2‖ ≤ ‖X-Y‖ from le_max_right ..) hp.le)
  apply (wienerMul_sub_bound ..).trans
  calc _ ≤ 1*(‖X-Y‖/(1-q))+(‖X-Y‖/(1-q))*1 := add_le_add
              (mul_le_mul (wienerPow_norm (hx₁.trans hq₁.le) _) h₂ (norm_nonneg _) zero_le_one)
              (mul_le_mul h₁ (wienerPow_norm (hy₂.trans hq₁.le) _) (norm_nonneg _) (by positivity))
       _ = _ := by ring

def wienerSubst (F : BidiskWiener) (Z : BidiskWiener × BidiskWiener) : BidiskWiener :=
  ∑' i, F i • wienerSubstColumn Z i

def wienerSubstMap (Z : BidiskWiener × BidiskWiener) (hz : ‖Z‖ ≤ 1) : BidiskWiener →L[ℝ] BidiskWiener :=
  coefficientSeriesLift (wienerSubstColumn Z) 1 (wienerSubstColumn_norm hz)

theorem wienerSubst_norm (F : BidiskWiener) {Z : BidiskWiener × BidiskWiener} (hz : ‖Z‖ ≤ 1) :
    ‖wienerSubst F Z‖ ≤ ‖F‖ := ((wienerSubstMap Z hz).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (coefficientSeriesLift_norm _ zero_le_one _))

theorem wienerSubst_lipschitz {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) {X Y : BidiskWiener × BidiskWiener}
    (hX : ‖X‖ ≤ q) (hY : ‖Y‖ ≤ q) (F : BidiskWiener) :
    ‖wienerSubst F X-wienerSubst F Y‖ ≤ (2*‖X-Y‖/(1-q))*‖F‖ := by
  let L := wienerSubstMap X (hX.trans hq₁.le) - wienerSubstMap Y (hY.trans hq₁.le)
  let C := 2*‖X-Y‖/(1-q)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have he : L = coefficientSeriesLift (fun i ↦ wienerSubstColumn X i-wienerSubstColumn Y i) C
      (wienerSubstColumn_diff hq hq₁ hX hY) := by
    apply coefficientSeries_ext
    intro i
    simp [L,wienerSubstMap]
  change ‖L F‖ ≤ C*‖F‖
  exact (L.le_opNorm F).trans (mul_le_mul_of_nonneg_right (he ▸ coefficientSeriesLift_norm _ hC _) (norm_nonneg _))

theorem wienerPow_eval (F : BidiskWiener) {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) (k : ℕ) :
    wienerEval (wienerPow F k) z=(wienerEval F z)^k := by
  induction k with
  | zero =>
    rw [wienerPow,← wienerCharacter_eval _ hz]
    simp [wienerCharacter,bidiskMonomial]
  | succ k ih => rw [wienerPow,wienerEval_mul _ _ hz,ih,pow_succ']

theorem wienerSubst_eval (F : BidiskWiener) {Z : BidiskWiener × BidiskWiener} (hZ : ‖Z‖ ≤ 1)
    {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
    wienerEval (wienerSubst F Z) z = wienerEval F (wienerEval Z.1 z,wienerEval Z.2 z) := by
  let w := (wienerEval Z.1 z,wienerEval Z.2 z)
  have hw : ‖w‖ ≤ 1 := max_le ((wienerEval_norm _ hz).trans ((le_max_left ..).trans hZ))
    ((wienerEval_norm _ hz).trans ((le_max_right ..).trans hZ))
  have he : (wienerCharacter z hz).comp (wienerSubstMap Z hZ) = wienerCharacter w hw := by
    apply coefficientSeries_ext
    intro i
    simp only [ContinuousLinearMap.comp_apply,wienerSubstMap,coefficientSeriesLift_monomial]
    rw [wienerCharacter_eval,wienerSubstColumn,wienerEval_mul _ _ hz,wienerPow_eval _ hz,wienerPow_eval _ hz]
    simp [wienerCharacter,bidiskMonomial,w]
  exact congrArg (fun L : BidiskWiener →L[ℝ] ℂ ↦ L F) he

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
