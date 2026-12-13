import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellRecenter
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellPerturbed

/-! # The angular alternative for a sampled elliptic root cluster -/

noncomputable section

open Set Metric Complex Polynomial Finset Matrix
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- At the bounded center of the actual signed sample, failure of six planar squares
forces all four measured angular slots into windows linear in the target-to-parent ratio.
The fourth slot is measured at the initial midpoint and the lower slots at the true
trace-free center. -/
theorem sampled_elliptic_root_cluster {M t Q G Z : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) :
    ∃ B₀ C ε η L R₀ : ℝ, 0 < B₀ ∧ 0 < C ∧ 0 < ε ∧ 0 < η ∧ 0 < L ∧ 0 < R₀ ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {y : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F y U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ),
      P.r = r → 1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
      let τ := C*(r/a)/(Real.sqrt A*j^3)
      τ ≤ ε → ∀ p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile hr hj A e) p 0 →
      ∀ α β : ℝ, |α|+|β| ≤ η → realBinaryRow p 4 = midpointQuarticRow α β →
      let f := S.signedProfile hr hj A e
      (∃ x ∈ closedBall 0 R₀, ellipticCenterField (realChartValue f) x = 0 ∧
        ∃ w : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ, HasFPowerSeriesAt f w (realSlice x) ∧
          (∃ u v, realBinaryRow w 3 = circleHarmonic 3 u v) ∧
          ∀ i, ‖circleEval (ellipticReferenceRows w (midpointQuarticRow α β) i)‖ ≤ L*τ) ∨
      chartCertificate P.f (pathRadiusFraction c (3+h)*r) 0
        (max (2*B) ((2/(δ^2*a^4))⁻¹*max B₀ (2*H^2))) (6+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨B₁,C₁,ε₁,R₀,K,hB₁,hC₁,hε₁,hR₀,hK,Hcenter⟩ := sampled_elliptic_trace_center hM ht hQ hG hZ
  obtain ⟨B₂,C₂,ε₂,D,hB₂,hC₂,hε₂,_,hD,Hparent⟩ :=
    sampled_well_parent hM ht hQ hG hZ (by norm_num : (0 : ℝ) ≤ 2) hR₀.le
  let C := max C₁ C₂
  have hC : 0 < C := hC₁.trans_le (le_max_left ..)
  let P₀ := max 1 (4*(G*Q+R₀))
  let D₀ := 2*8^6*D
  let E := D₀+K*R₀
  have hD₀ : D ≤ D₀ := by dsimp [D₀]; linarith only [hD]
  have hE₀ : D₀ ≤ E := le_add_of_nonneg_right (by positivity)
  have hE : 1 ≤ E := hD.trans (hD₀.trans hE₀)
  have hEpos : 0 < E := zero_lt_one.trans_le hE
  obtain ⟨η₃,R₃,L,ε₃,hη₃,hR₃,hL,hε₃,Hsolve⟩ := perturbed_midpoint_parent (le_max_left .. : 1 ≤ P₀) hE
  have hR₃pos : 0 < R₃ := zero_lt_one.trans_le ((le_max_left .. : 1 ≤ P₀).trans hR₃)
  let B₀ := max (M*B₁) (max (M*B₂) (R₃^4*(1296*D)))
  have hB₀ : 0 < B₀ := (by positivity : 0 < R₃^4*(1296*D)).trans_le
    ((le_max_right ..).trans (le_max_right ..))
  let ε := min ε₁ (min ε₂ (min ε₃ (1/E)))
  let η := min η₃ (1/40)
  refine ⟨B₀,C,ε,η,L,R₀,hB₀,hC,lt_min hε₁ (lt_min hε₂ (lt_min hε₃ (by positivity))),
    lt_min hη₃ (by norm_num),hL,hR₀,?_⟩
  intro h d a δ c B R H J V ha hδ y U F P S r j A hr hj hA e hPr hG' hZ' τ hτε p hp α β hgap hQp f
  let ν := a^4/(A*r^4)
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hratio (c' : ℝ) (hc' : c' ≤ C) : c'*(r/a)/(Real.sqrt A*j^3) ≤ τ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc' (div_nonneg hr.le ha.le)) (by positivity)
  have hτ₁ := hratio C₁ (le_max_left ..)
  have hτ₂ := hratio C₂ (le_max_right ..)
  have hεa := hτε.trans (min_le_right .. : ε ≤ min ε₂ (min ε₃ (1/E)))
  have hεb := hεa.trans (min_le_right .. : min ε₂ (min ε₃ (1/E)) ≤ min ε₃ (1/E))
  have hτE := (le_div_iff₀ hEpos).mp (hεb.trans (min_le_right ..))
  have hτunit : τ ≤ 1 := (le_mul_of_one_le_right hτ.le hE).trans hτE
  have hEunit : E*τ^2 ≤ 1 := by nlinarith only [hτunit,mul_le_mul_of_nonneg_right hτE hτ.le]
  have hgap₀ := hgap.trans (min_le_right .. : η ≤ 1/40)
  have hctrl := midpoint_quartic_control (hgap₀.trans (by norm_num : (1:ℝ)/40 ≤ 1))
  have hc (i : ℕ) : ‖(realBinaryRow p 4 - roundQuarticRow).coeff i‖ ≤ 1/40 := by
    rw [hQp]; exact (hctrl.1 i).trans hgap₀
  have Hq := (round_taylor_fourth (p := p) (by norm_num : (0 : ℝ) ≤ 1/40) le_rfl hc).1
  have hfour (v : Fin 2 → ℝ) (hv : ‖v‖ ≤ 1) : |directionalCoeff p (realSlice v) 4| ≤ 2 := by
    rw [abs_of_nonneg ((by positivity : 0 ≤ ‖v‖^4/8).trans (Hq v).1)]
    simpa using (Hq v).2.trans (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg v) hv (n := 4)) (by norm_num : (0:ℝ) ≤ 2))
  have hcap {W : ℝ} (hW : W ≤ B₀) : max (2*B) ((2/(δ^2*a^4))⁻¹*max W (2*H^2)) ≤
      max (2*B) ((2/(δ^2*a^4))⁻¹*max B₀ (2*H^2)) :=
    max_le_max le_rfl (mul_le_mul_of_nonneg_left (max_le_max hW le_rfl) (by positivity))
  rcases Hcenter S hr hj hA e hPr hG' hZ' (hτ₁.trans (hτε.trans (min_le_left ..))) p hp hc with
    ⟨x,hx,hctr,_,Hjets⟩ | Hc
  · rcases Hparent S hr hj hA e hPr hG' hZ' (hτ₂.trans (hεa.trans (min_le_left ..))) p hp hfour with
      ⟨T,hf,hsize,hrad,htail,hamp,hjet⟩ | ⟨m,hm,hs⟩
    · have hnx := mem_closedBall_zero_iff.mp hx
      have hxin : ‖x‖ < (T.L : ℝ) := hnx.trans_lt (by linarith only [hsize,hR₀])
      obtain ⟨w,hw⟩ := T.family.analytic (realSlice x) (ball_subset_closedBall
        (mem_ball_zero_iff.mpr (by rwa [norm_realSlice_eq])))
      have hft : T.f=f := hf
      have hw₀ : HasFPowerSeriesAt f w (realSlice x) := hft ▸ hw
      obtain ⟨hharm,hdrift⟩ := Hjets w hw₀
      have hj₀ := hjet x hnx
      rw [← hf] at hj₀
      obtain ⟨h5,hlow⟩ := elliptic_moving_jet_data T hxin hw (mul_nonneg (zero_le_one.trans hD)
        (by positivity)) hj₀.2 hj₀.1
      have hRin : 2*‖x‖ ≤ (T.L : ℝ) := by linarith only [hnx,hsize]
      have hstd (u v : ℝ) (hu : |u| ≤ 2) (hv : |v| ≤ 2) : ‖(![u,v] : Fin 2 → ℝ)‖ ≤ 2 := by
        apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr
        intro i; fin_cases i <;> assumption
      obtain ⟨T',hf',hr',ht',hamp'⟩ := vertex_translated_parent T hD hRin (hstd 1 0 (by norm_num) (by norm_num))
        (hstd 0 1 (by norm_num) (by norm_num)) hrad htail
      have hpow := pow_le_pow_left₀ (by positivity) hτ₂ 2
      have hc' : D₀*(C₂*(r/a)/(Real.sqrt A*j^3))^2 ≤ E*τ^2 :=
        mul_le_mul hE₀ hpow (sq_nonneg _) hEpos.le
      have hradius := hr'.trans hc'
      have hL₁ : 1 ≤ (T'.L : ℝ) := by
        have hLpos : 0 < (T'.L : ℝ) := T'.radius_pos
        have hs := (div_le_iff₀ (sq_pos_of_pos hLpos)).mp (hradius.trans hEunit)
        by_contra! h
        nlinarith only [hs,mul_pos (sub_pos.mpr h) (by linarith only [hLpos] : 0 < 1+(T'.L : ℝ))]
      have hK' := T'.bound_nonneg
      have htail' : T'.K/(T'.L : ℝ)^2 ≤ E*τ^2 :=
        (div_le_div_of_nonneg_right (by linarith only [hK']) (sq_nonneg _)).trans (ht'.trans hc')
      have hDx : D*(C₂*(r/a)/(Real.sqrt A*j^3)) ≤ E*τ :=
        mul_le_mul (hD₀.trans hE₀) hτ₂ (by positivity) hEpos.le
      have hKx : K*R₀ ≤ E := le_add_of_nonneg_left ((zero_le_one.trans hD).trans hD₀)
      have hdmove (i : Fin 5) : |(realBinaryRow w 4).coeff i-(midpointQuarticRow α β).coeff i| ≤ E*τ := by
        rw [← hQp]
        apply (hdrift i).trans
        calc _ ≤ (K*τ)*R₀ := mul_le_mul (mul_le_mul_of_nonneg_left hτ₁ hK.le) hnx (norm_nonneg _) (by positivity)
             _ = (K*R₀)*τ := by ring
             _ ≤ _ := mul_le_mul_of_nonneg_right hKx hτ.le
      have hwp := elliptic_standard_series hw
      rw [← hf'] at hwp
      rcases Hsolve T' hwp hτ (hεb.trans (min_le_left ..)) hradius htail' (fun k ↦ (h5 k).trans hDx)
        (fun k hk v hv ↦ (hlow k hk v hv).trans (hD₀.trans hE₀)) hharm α β
        (hgap.trans (min_le_left ..)) hdmove with hslots | ⟨m,hm,hs⟩
      · exact Or.inl ⟨x,hx,hctr,w,hw₀,hharm,hslots⟩
      · right
        rw [hf'] at hs
        have hcover : G*Q+‖x‖ ≤ P₀/4 := by linarith only [hnx, le_max_right 1 (4*(G*Q+R₀))]
        have hs' := elliptic_shift_coverage hcover hs
        have hKD : T'.K+1 ≤ ν*D := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL₁)).trans (hamp'.trans hamp)
        have hcert : chartCertificate (S.signedProfile hr hj A e) (G*Q) 0 (ν*B₀) 6 := by
          rw [← hf]
          refine ⟨0,m,le_rfl,le_rfl,hm,hs'.mono le_rfl ?_⟩
          calc _ ≤ R₃^4*(1296*(ν*D)) := by gcongr
               _ = ν*(R₃^4*(1296*D)) := by ring
               _ ≤ _ := mul_le_mul_of_nonneg_left ((le_max_right ..).trans (le_max_right ..)) hν.le
        have H' := S.lift_signed_cap hr hj hA e hPr hQ hG' hcert
        simpa only [← show ν = a^4/(A*r^4) from rfl, mul_zero, inv_mul_cancel_left₀ hν.ne'] using H'
    · exact Or.inr ⟨0,m+2*(1+h)^2+((3+h)-2),le_rfl,le_rfl,by omega,
        hs.mono le_rfl (hcap ((le_max_left ..).trans (le_max_right ..)))⟩
  · exact Or.inr (Hc.weaken_bounds le_rfl (hcap (le_max_left ..)) (by omega))

/-- The four complex angular windows give the two real widths in each degree.
The free radial quadratic does not enter the quadratic window. -/
theorem elliptic_window_coordinates (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    {α β W : ℝ} (hgap : |α|+|β| ≤ 1) (u v : ℝ)
    (hc : realBinaryRow p 3 = circleHarmonic 3 u v)
    (hs : ∀ i, ‖circleEval (ellipticReferenceRows p (midpointQuarticRow α β) i)‖ ≤ W) :
    let l := realBinaryRow p 1
    let q := realBinaryRow p 2
    max |l.coeff 1| |l.coeff 0| ≤ W ∧
      max |(q.coeff 2-q.coeff 0)/2| |q.coeff 1/2| ≤ W ∧
      max |u| |v| ≤ W ∧ |α|+|β| ≤ W := by
  intro l q
  have hd₁ : l.natDegree ≤ 1 := binaryRow_degree _
  have hl : l = circleHarmonic 1 (l.coeff 1) (l.coeff 0) := by
    conv_lhs => rw [l.as_sum_range_C_mul_X_pow' (n := 2) (by omega)]
    simp [circleHarmonic, circleHarmonicPair, Finset.sum_range_succ, add_comm]
  let a := (q.coeff 2 - q.coeff 0)/2
  let b := q.coeff 1/2
  let r := (q.coeff 2 + q.coeff 0)/2
  have hd₂ : q.natDegree ≤ 2 := binaryRow_degree _
  have hq : q = circleHarmonic 2 a b + C r*(1+X^2) := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
    apply Polynomial.funext
    intro z
    simp [circleHarmonic,circleHarmonicPair,a,b,r,Finset.sum_range_succ]
    <;> ring
  have h₁ := hs 0
  have h₂ := hs 1
  have h₃ := hs 2
  have h₄ := hs 3
  change ‖circleEval (ellipticAngularDerivative 1 l)‖ ≤ W at h₁
  change ‖circleEval (ellipticAngularDerivative 2 q)‖ ≤ W at h₂
  change ‖circleEval (ellipticAngularDerivative 3 (realBinaryRow p 3))‖ ≤ W at h₃
  change ‖circleEval (ellipticAngularDerivative 4 (midpointQuarticRow α β))‖ ≤ W at h₄
  rw [hl] at h₁
  rw [hq,elliptic_angular_add,(elliptic_radial_angular r 0).1,add_zero] at h₂
  rw [hc] at h₃
  exact ⟨(elliptic_harmonic_detects 0 _ _).trans h₁, (elliptic_harmonic_detects 1 a b).trans h₂,
    (elliptic_harmonic_detects 2 u v).trans h₃,(midpoint_gap_le_angular hgap).trans h₄⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
