import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FailedSignedQuarticCharts
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledSignedFourthBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledWellParent

/-! The measured quartic in a restarted chart stays in the same model neighborhood
throughout a fixed disk of outer centers. The spatial dilation cancels its quartic
amplitude, and the fifth derivative controls the change under translation. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem micro_quartic_drift {f : (Fin 2 → ℝ) → ℝ} {D X ℓ : ℝ} (hX : 0 ≤ X)
    (hℓ : 0 < ℓ) (hf : ∀ z ∈ closedBall 0 X, AnalyticAt ℝ f z)
    (h₅ : ∀ z ∈ closedBall 0 X, ‖iteratedFDeriv ℝ 5 f z‖ ≤ D)
    (x y : Fin 2 → ℝ) (hz : ‖x+ℓ • y‖ ≤ X) :
    ‖(movingRealRows (microProfile f x ℓ) y).2.2-(movingRealRows f 0).2.2‖ ≤ D*‖x+ℓ • y‖ := by
  let z := x+ℓ • y
  have he := congrArg (fun p : BinaryJetBlocks ↦ p.2.2) (micro_taylor_blocks f x y hℓ)
  change (movingRealRows (microProfile f x ℓ) y).2.2 = (movingRealRows f z).2.2 at he
  rw [he, show movingRealRows f z = _ from vertex_output_rows f z,
    show movingRealRows f 0 = _ from vertex_output_rows f 0]
  have hunit (i : Fin 2) : ‖(Pi.single i (1 : ℝ) : Fin 2 → ℝ)‖ ≤ 1 := by
    rw [Pi.norm_single,norm_one]
  simpa only [sub_zero] using vertexJets_lipschitz (k := 4) (convex_closedBall 0 X) hf h₅
    (hunit 0) (hunit 1) (mem_closedBall_zero_iff.mpr hz) (mem_closedBall_self hX)

theorem TaylorParent.micro_quartic_drift (P : TaylorParent 2) {F : (Fin 2 → ℂ) → ℂ} (hP : P.f=F)
    {X D ℓ : ℝ} (hX : 0 ≤ X) (hspan : 2*X ≤ (P.L : ℝ)) (hℓ : 0 < ℓ)
    (h₅ : ∀ z : Fin 2 → ℝ, ‖z‖ ≤ X → ‖iteratedFDeriv ℝ 5 (realChartValue F) z‖ ≤ D)
    (x y : Fin 2 → ℝ) (hz : ‖x+ℓ • y‖ ≤ X) :
    ‖(movingRealRows (microProfile (realChartValue F) x ℓ) y).2.2-(movingRealRows (realChartValue F) 0).2.2‖ ≤
      D*‖x+ℓ • y‖ := by
  apply OptimalUpperBounds.micro_quartic_drift hX hℓ _ (fun z hz' ↦ h₅ z (mem_closedBall_zero_iff.mp hz')) x y hz
  intro z hz'
  rw [← hP]
  apply analytic_realChartValue
  apply P.family.analytic
  exact ball_subset_closedBall (mem_ball_zero_iff.mpr ((norm_realSlice_le z).trans_lt
    ((mem_closedBall_zero_iff.mp hz').trans_lt (by linarith only [P.radius_pos,hspan]))))

/-- Above the signed width floor, one of finitely many real-root or positive-square
models works simultaneously at all bounded centers of the restarted objective. -/
theorem sampled_restarted_quartic_charts {M t Q G A₀ δ B H X : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hA₀ : 0 < A₀) (hδ : 0 < δ) (hX : 0 ≤ X)
    (W : (Fin 5 → ℝ) → Set (Fin 5 → ℝ))
    (hW : ∀ p ∈ quarticNonfloorSet, (∀ x y, 0 ≤ binaryQuarticValue p x y) →
      ¬IsFourthPowerQuartic p → RealRootOrPositiveSquare p → ∃ R > 0, ball p R ⊆ W p) :
    ∃ (I : Finset quarticNonfloorSet) (ε V₀ : ℝ), 0 < ε ∧
      (∀ p ∈ I, (∀ x y, 0 ≤ binaryQuarticValue p.val x y) ∧ ¬IsFourthPowerQuartic p.val ∧
        RealRootOrPositiveSquare p.val) ∧
      ∀ {h d : ℕ} {a c R J V : ℝ} {ha : 0 < a} {u : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
        {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
        (S : SampledPlanarResidual F u U P a δ ha hδ c B R t H J M Q V)
        {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ), P.r = r →
        a ≤ 1 → r ≤ 1 → A ≤ A₀ → 1+j+|e| ≤ G → (r/a)/(Real.sqrt A*j^3) ≤ ε →
        let f := realChartValue (S.signedProfile hr hj A e)
        (movingRealRows f 0).2.2 ∈ quarticNonfloorSet →
          (∃ p ∈ I, ∀ {ℓ : ℝ}, 0 < ℓ → ∀ x y : Fin 2 → ℝ, ‖x+ℓ • y‖ ≤ X →
            (movingRealRows (microProfile f x ℓ) y).2.2 ∈ W p.val) ∨
          chartCertificate P.f (pathRadiusFraction c (3+h)*r) 0 V₀
            (6+2*(1+h)^2+((3+h)-2)) := by
  classical
  have radius (q : Fin 5 → ℝ) : ∃ w > (0 : ℝ), q ∈ quarticNonfloorSet →
      (∀ x y, 0 ≤ binaryQuarticValue q x y) → ¬IsFourthPowerQuartic q →
      RealRootOrPositiveSquare q → ball q w ⊆ W q := by
    by_cases hex : ∃ w > (0 : ℝ), ball q w ⊆ W q
    · obtain ⟨w,hw,hh⟩ := hex
      exact ⟨w,hw,fun _ _ _ _ ↦ hh⟩
    · exact ⟨1,zero_lt_one,fun hq hn hpow hp ↦ (hex (hW q hq hn hpow hp)).elim⟩
  choose rad hrad hsub using radius
  obtain ⟨I,κ,V₁,hκ,hI,Hcharts⟩ := finite_failed_signed_charts (B := B) (H := H)
    hM ht hQ hG hA₀ hδ (fun q ↦ ball q (rad q/2))
    (fun q _ _ _ _ ↦ ⟨rad q/2,half_pos (hrad q),Subset.rfl⟩)
  let radii := insert 1 (I.image fun p ↦ rad p.val/2)
  have hne : radii.Nonempty := Finset.insert_nonempty ..
  let γ := radii.min' hne
  have hγ : 0 < γ := by
    have hw := radii.min'_mem hne
    rcases Finset.mem_insert.mp hw with hh | hh
    · exact lt_of_lt_of_eq zero_lt_one hh.symm
    · obtain ⟨p,_,hh⟩ := Finset.mem_image.mp hh
      exact lt_of_lt_of_eq (half_pos (hrad p.val)) hh
  let Z := 1+Real.sqrt A₀*G^2
  have hZ : 0 < Z := by dsimp only [Z]; positivity
  obtain ⟨B₂,C,ε₂,D,hB₂,hC,hε₂,_,hD,Hparent⟩ :=
    sampled_well_parent hM ht hQ hG hZ (by norm_num : (0 : ℝ) ≤ 120) hX
  let V₂ := max (2*B) ((δ^2/2)*max (M*B₂) (2*H^2))
  let η := min (1/κ) (min (ε₂/C) (γ/(C*D*(X+1))))
  have hD₀ := zero_lt_one.trans_le hD
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨I,η,max V₁ V₂,hη,hI,?_⟩
  intro h d a c R J V ha u U F P S r j A hr hj hA e hPr ha₁ hr₁ hAA he hratio f hq
  let β := (r/a)/(Real.sqrt A*j^3)
  have hβ : 0 < β := by dsimp only [β]; positivity
  rcases Hcharts S hr hj hA e hPr ha₁ hr₁ hAA he (hratio.trans (min_le_left ..)) hq
    with ⟨p,hp,hnear⟩ | ⟨v,k,hv,hv',hk,hs⟩
  · have hG' : j ≤ G := by linarith only [he,abs_nonneg e]
    have hZ' : Real.sqrt A*j^2 ≤ Z :=
      (mul_le_mul (Real.sqrt_le_sqrt hAA) (pow_le_pow_left₀ hj.le hG' 2) (sq_nonneg _)
        (Real.sqrt_nonneg _)).trans (le_add_of_nonneg_left zero_le_one)
    have hcut := hratio.trans (min_le_right .. : η ≤ min (ε₂/C) (γ/(C*D*(X+1))))
    have hτ : C*(r/a)/(Real.sqrt A*j^3) ≤ ε₂ := by
      rw [mul_div_assoc,mul_comm C]
      exact (le_div_iff₀ hC).mp (hcut.trans (min_le_left ..))
    obtain ⟨v,hv,_,hfour⟩ := S.signed_bin_fourth_bounds hr hj hA e hM ht hq.1 hq.2.2.1
    rcases Hparent S hr hj hA e hPr he hZ' hτ v hv hfour with
      ⟨T,hT,hTX,_,_,_,hjet⟩ | ⟨k,hk,hfact⟩
    · left
      refine ⟨p,hp,?_⟩
      intro ℓ hℓ x y hz
      have hmove := T.micro_quartic_drift hT hX hTX hℓ (fun z hz' ↦ (hjet z hz').2) x y hz
      have htot := (le_div_iff₀ (show 0 < C*D*(X+1) by positivity)).mp (hcut.trans (min_le_right ..))
      have hrad' : γ ≤ rad p.val/2 := radii.min'_le _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem (fun q : quarticNonfloorSet ↦ rad q.val/2) hp))
      have hdist : ‖(movingRealRows (microProfile f x ℓ) y).2.2-(movingRealRows f 0).2.2‖ ≤ γ := by
        apply hmove.trans
        rw [mul_div_assoc C]
        change D*(C*β)*‖x+ℓ • y‖ ≤ γ
        calc _ ≤ D*(C*β)*(X+1) := mul_le_mul_of_nonneg_left (by linarith only [hz]) (by positivity)
             _ = β*(C*D*(X+1)) := by ring
             _ ≤ γ := htot
      obtain ⟨hn,hpow,hkind⟩ := hI p hp
      apply hsub p.val p.property hn hpow hkind
      apply mem_ball.mpr
      have hdist' := dist_triangle (movingRealRows (microProfile f x ℓ) y).2.2 (movingRealRows f 0).2.2 p.val
      have hnear' := mem_ball.mp hnear
      rw [dist_eq_norm] at hnear' ⊢
      simp only [dist_eq_norm] at hdist'
      linarith only [hdist',hdist,hrad',hnear']
    · right
      have hbound := mul_le_mul_of_nonneg_right (signed_parent_factor_bound (δ := δ) ha ha₁)
        (show 0 ≤ max (M*B₂) (2*H^2) from (mul_nonneg hM hB₂.le).trans (le_max_left ..))
      exact ⟨0,_,le_rfl,le_rfl,by omega,hfact.mono le_rfl
        ((max_le_max_left _ hbound).trans (le_max_right V₁ V₂))⟩
  · exact Or.inr ⟨v,k,hv,hv',hk,hs.mono le_rfl (le_max_left ..)⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
