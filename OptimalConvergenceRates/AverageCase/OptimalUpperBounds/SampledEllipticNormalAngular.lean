import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticNormalCenter
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticNormalFrameBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticNormalFrameCoverage

/-! The angular alternative on the quartic's own normal frame for an actual
sample near the round chart. Exact factors pull back to the original target. -/

noncomputable section

open Set Metric Complex Polynomial Matrix
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- Taylor parent and coefficient bounds at the sample's normal center. -/
structure EllipticAngularParent (f : (Fin 2 → ℂ) → ℂ) (x : Fin 2 → ℝ)
    (w : Fin 12 → ℝ) (D τ amplitude : ℝ) where
  parent : TaylorParent 2
  series : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ
  represents : parent.f = f ∘ vertexFrameChart x ![1,0] (ellipticNormalVertical (w 1) (w 2))
  expansion : HasFPowerSeriesAt parent.f series 0
  radius : 1/(parent.L:ℝ)^2 ≤ D*τ^2
  tail : 2*parent.K/(parent.L:ℝ)^2 ≤ D*τ^2
  size : (parent.K+1)*(parent.L:ℝ)^4 ≤ amplitude*D
  low (j : ℕ) (hj : j ≤ 4) (y : Fin 2 → ℝ) (hy : ‖y‖ ≤ 1) :
    |directionalCoeff series (realSlice y) j| ≤ D
  fifth (y : Fin 2 → ℝ) (hy : ‖y‖ ≤ 1) : |directionalCoeff series (realSlice y) 5| ≤ D*τ
  quadratic : realBinaryRow series 2 = C (w 11)*(1+X^2)+circleHarmonic 2 (w 9) (w 10)
  cubic : realBinaryRow series 3 = circleHarmonic 3 (w 5) (w 6)
  quartic : realBinaryRow series 4 = C (w 0)*(1+X^2)^2+circleHarmonic 4 (w 3) (w 4)
  angular :
    let l := realBinaryRow series 1
    let q := realBinaryRow series 2
    max |l.coeff 1| |l.coeff 0| ≤ D*τ ∧
    max |(q.coeff 2-q.coeff 0)/2| |q.coeff 1/2| ≤ D*τ ∧
    max |w 5| |w 6| ≤ D*τ ∧ max |w 3| |w 4| ≤ D*τ

theorem sampled_elliptic_normal_angular {M t Q G Z : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) :
    ∃ B₀ C ε η R₀ D θ : ℝ, 0 < B₀ ∧ 0 < C ∧ 0 < ε ∧ 0 < η ∧ 1 ≤ R₀ ∧ 1 ≤ D ∧ 0 < θ ∧ θ ≤ 1/8 ∧
    ∃ g : (Fin 5 → ℝ) → Fin 5 → ℝ,
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {y : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F y U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ),
      P.r = r → 1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
      let τ := C*(r/a)/(Real.sqrt A*j^3)
      let f := S.signedProfile hr hj A e
      τ ≤ ε → ‖(movingRealRows (realChartValue f) 0).2.2-roundQuarticCoefficients‖ ≤ η →
      (∃ x : Fin 2 → ℝ, EllipticNormalCenter g R₀ θ (realChartValue f) x ∧
        Nonempty (EllipticAngularParent f x (ellipticNormalCoordinates g (realChartValue f) x) D τ (a^4/(A*r^4)))) ∨
      chartCertificate P.f (pathRadiusFraction c (3+h)*r) 0
        (max (2*B) ((2/(δ^2*a^4))⁻¹*max B₀ (2*H^2))) (6+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨B₁,C,R₀,D,hB₁,hC,hR₀,hD,Hcenter⟩ := sampled_elliptic_normal_center hM ht hQ hG hZ
  let E := 2*8^6*D
  have hDE : D ≤ E := by dsimp [E]; linarith only [hD]
  have hE := hD.trans hDE
  have hE₀ := zero_lt_one.trans_le hE
  let P₀ := max 1 (8*(G*Q+R₀))
  obtain ⟨η₁,R₁,L,ε₁,hη₁,hR₁,hL,hε₁,Hangle⟩ := elliptic_normal_parent_angular
    (le_max_left .. : 1 ≤ P₀) hE
  let θ := min (1/8) (η₁/8)
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ₁ : θ ≤ 1/8 := min_le_left ..
  obtain ⟨ε₂,η,hε₂,hη,g,Hc⟩ := Hcenter θ hθ
  let ε := min ε₂ (min ε₁ (1/E))
  let D' := max E L
  have hE' : E ≤ D' := le_max_left ..
  have hL' : L ≤ D' := le_max_right ..
  have hR₁pos : 0 < R₁ := zero_lt_one.trans_le ((le_max_left .. : 1 ≤ P₀).trans hR₁)
  let B₀ := max (M*B₁) (R₁^4*(1296*D))
  have hB₀ : 0 < B₀ := (by positivity : 0 < R₁^4*(1296*D)).trans_le (le_max_right ..)
  refine ⟨B₀,C,ε,η,R₀,D',θ,hB₀,hC,lt_min hε₂ (lt_min hε₁ (by positivity)),hη,hR₀,hE.trans hE',hθ,hθ₁,g,?_⟩
  intro h d a δ c B R H J V ha hδ y U F P S r j A hr hj hA e hPr hG' hZ' τ f hτε hnear
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  rcases Hc S hr hj hA e hPr hG' hZ' (hτε.trans (min_le_left ..)) hnear with
    ⟨T,x,hT,hsize,hrad,htail,hamp,hlo,h₅,Hx⟩ | hearly
  · have hft : T.f=f := hT
    have hx : x ∈ closedBall (0 : Fin 2 → ℝ) R₀ := mem_closedBall_zero_iff.mpr
      (Hx.center_norm.trans (by linarith only [hR₀]))
    have hnx := mem_closedBall_zero_iff.mp hx
    have hxin : ‖x‖ < (T.L:ℝ) := by linarith only [hnx,hsize,hR₀]
    obtain ⟨p,hp⟩ := T.family.analytic _ (ball_subset_closedBall (mem_ball_zero_iff.mpr
      (by rwa [norm_realSlice_eq] : ‖realSlice x‖ < (T.L:ℝ))))
    let w := ellipticNormalCoordinates g (realChartValue f) x
    let q := g (ellipticRawQuartic (ellipticMeasuredRows (realChartValue f) x))
    have hframe := Hx.frame x hx
    have hpar (i : Fin 5) : |q i-ellipticRoundParameters i| ≤ θ :=
      (norm_le_pi_norm (q-ellipticRoundParameters) i).trans hframe.1.le
    have hγ : |w 0-1/4| ≤ θ := hpar 0
    have hcoord {a : ℝ} (ha : |a-0| ≤ θ) : |a| ≤ θ := by simpa only [sub_zero] using ha
    have hs : |w 1| ≤ 1 := (hcoord (hpar 1)).trans (hθ₁.trans (by norm_num))
    have hscale : |w 2-1| ≤ θ := hpar 2
    have hd : 1/2 < w 2 := hframe.2.1
    have hdb : |w 2| ≤ 2 := by rw [abs_of_pos (by linarith)]; linarith only [(abs_le.mp hscale).2,hθ₁]
    have hd₀ : w 2 ≠ 0 := by linarith
    have hθ₈ : 8*θ ≤ η₁ := by
      have hh : θ ≤ η₁/8 := min_le_right ..
      linarith only [hh]
    have hquart (i : ℕ) : ‖(Polynomial.C (w 0)*(1+X^2)^2+circleHarmonic 4 (w 3) (w 4)-roundQuarticRow).coeff i‖ ≤ η₁ :=
      (elliptic_normal_quartic_closeness hγ (hcoord (hpar 3)) (hcoord (hpar 4)) i).trans hθ₈
    have hw : ellipticNonlinearJetChart w=ellipticMeasuredRows (realChartValue T.f) x := by rw [hft]; exact hframe.2.2.1
    obtain ⟨h₇,h₈⟩ := Hx.trace_zero
    have hquad := elliptic_normal_frame_quadratic T hxin hp w hw hd₀
    obtain ⟨hc,hq⟩ := elliptic_normal_frame_rows T hxin hp w hw hd₀ h₇ h₈
    obtain ⟨N,hN,hnp,hnr,hnt,hna,hn5,hn5',hnlo⟩ := elliptic_translated_normal_parent T hp hD hτ hs hd
      (by linarith only [hnx,hsize]) hrad htail (fun j hj ↦ hft.symm ▸ hlo j hj x hx) (hft.symm ▸ h₅ x hx)
    have hN₀ := N.bound_nonneg
    have hnt' : N.K/(N.L:ℝ)^2 ≤ E*τ^2 :=
      (div_le_div_of_nonneg_right (by linarith only [hN₀]) (sq_nonneg _)).trans hnt
    rcases Hangle N hnp hτ (hτε.trans ((min_le_right ..).trans (min_le_left ..))) hnr hnt' hn5 hnlo
      (fun i ↦ hq.symm ▸ hquart i) (w 0) (w 5) (w 6) (w 3) (w 4) hc hq with hwin | ⟨m,hm,hsq⟩
    · have hwin' := mul_le_mul_of_nonneg_right hL' hτ.le
      exact Or.inl ⟨x,Hx,⟨⟨N,_,hN.trans (by rw [hft]),hnp,hnr.trans (mul_le_mul_of_nonneg_right hE' (sq_nonneg _)),
        hnt.trans (mul_le_mul_of_nonneg_right hE' (sq_nonneg _)),
        hna.trans (hamp.trans (mul_le_mul_of_nonneg_left (hDE.trans hE') (by positivity))),
        fun j hj v hv ↦ (hnlo j hj v hv).trans hE',fun v hv ↦ (hn5' v hv).trans (mul_le_mul_of_nonneg_right hE' hτ.le),
        hquad,hc,hq,hwin.1.trans hwin',hwin.2.1.trans hwin',hwin.2.2.1.trans hwin',hwin.2.2.2.trans hwin'⟩⟩⟩
    · rw [hN] at hsq
      have hcover : 2*(G*Q+‖x‖) ≤ P₀/4 := by linarith only [hnx,le_max_right 1 (8*(G*Q+R₀))]
      have hs' := elliptic_normal_frame_coverage hs hdb hd₀ hcover hsq
      let ν := a^4/(A*r^4)
      have hν : 0 < ν := by dsimp only [ν]; positivity
      have hτε' : τ ≤ 1/E := hτε.trans ((min_le_right ..).trans (min_le_right ..))
      have htone := (le_div_iff₀ hE₀).mp hτε'
      have hτone : τ ≤ 1 := (le_mul_of_one_le_right hτ.le hE).trans htone
      have hunit : E*τ^2 ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_right htone hτ.le,hτone]
      have hNL : 1 ≤ (N.L:ℝ) := by
        have hn : 0 < (N.L:ℝ) := N.radius_pos
        have hu := (div_le_iff₀ (sq_pos_of_pos hn)).mp (hnr.trans hunit)
        by_contra! h
        nlinarith only [hu,mul_pos (sub_pos.mpr h) (by linarith only [hn] : 0 < 1+(N.L:ℝ))]
      have hk : N.K+1 ≤ ν*D := (le_mul_of_one_le_right (by linarith only [hN₀]) (one_le_pow₀ hNL)).trans (hna.trans hamp)
      have cert : chartCertificate f (G*Q) 0 (ν*B₀) 6 := by
        rw [←hft]
        refine ⟨0,m,le_rfl,le_rfl,hm,hs'.mono le_rfl ?_⟩
        calc _ ≤ R₁^4*(1296*(ν*D)) := by gcongr
             _ = ν*(R₁^4*(1296*D)) := by ring
             _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right ..) hν.le
      have H' := S.lift_signed_cap hr hj hA e hPr hQ hG' cert
      exact Or.inr (by simpa only [←show ν=a^4/(A*r^4) from rfl,mul_zero,inv_mul_cancel_left₀ hν.ne'] using H')
  · exact Or.inr (hearly.weaken_bounds le_rfl (max_le_max le_rfl (mul_le_mul_of_nonneg_left
      (max_le_max (le_max_left ..) le_rfl) (by positivity))) (by omega))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
