import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RegularQuarticNeighborhood
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedTargetBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedVertexRadius
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexFrameCoverage
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalHighTail

/-! Exact squares for a signed sampled profile near a positive squarefree quartic. -/

noncomputable section

open Set Metric Complex Polynomial
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- Choose the enlargement before the analytic ratio becomes small. -/
theorem signed_regular_scale {D C h X : ℝ} (hD : 0 ≤ D) (hC : 0 < C) (hh : 0 < h) :
    ∃ S κ : ℝ, 0 < S ∧ X ≤ S ∧ 0 < κ ∧ (1+D)/S ≤ 1 ∧
      ∀ {D₆ : ℝ}, 0 ≤ D₆ → ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ ε →
      let a := 1728*((1+D)/S)
      let b := 8748*D*τ*S + 8192*D₆*τ^2*S^2
      8*C*(a+κ+b) ≤ 1 ∧ 2*C*b ≤ 1/256 ∧ 256*(a+2*b) ≤ h := by
  let κ := min (h/1024) (1/(1024*C))
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hk₁ : 1024*κ ≤ h := by linarith only [min_le_left (h/1024) (1/(1024*C))]
  have hk₂ : 1024*C*κ ≤ 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 1024*C)).mp (min_le_right (h/1024) (1/(1024*C)))
    linarith only [H]
  let S := max X (max (1+D) (1728*(1+D)/κ))
  have hDS : 1+D ≤ S := (le_max_left ..).trans (le_max_right ..)
  have hS : 0 < S := by linarith only [hDS,hD]
  have ha : 1728*((1+D)/S) ≤ κ := by
    rw [← mul_div_assoc,div_le_iff₀ hS]
    have H := (div_le_iff₀ hκ).mp ((le_max_right ..).trans (le_max_right ..) : 1728*(1+D)/κ ≤ S)
    linarith only [H]
  refine ⟨S,κ,hS,le_max_left ..,hκ,(div_le_one hS).mpr hDS,?_⟩
  intro D₆ hD₆
  let L := 1+8748*D*S+8192*D₆*S^2
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨min 1 (κ/L),lt_min zero_lt_one (div_pos hκ hL),min_le_left ..,?_⟩
  intro τ hτ hε a b
  have hτ' := hε.trans (min_le_left ..)
  have hτκ := (le_div_iff₀ hL).mp (hε.trans (min_le_right ..))
  have hb : b ≤ κ := by
    have H := mul_le_mul_of_nonneg_left ((show τ^2 ≤ τ by simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left hτ' hτ)) (mul_nonneg (by positivity : 0 ≤ 8192*D₆) (sq_nonneg S))
    dsimp only [b,L] at *
    nlinarith only [H,hτκ,hτ]
  have hCa := mul_le_mul_of_nonneg_left ha hC.le
  have hCb := mul_le_mul_of_nonneg_left hb hC.le
  dsimp only [a] at *
  refine ⟨by linarith only [hCa,hCb,hk₂,mul_pos hC hκ],
    by linarith only [hCb,hk₂,mul_pos hC hκ],by linarith only [ha,hb,hk₁,hκ]⟩

/-- Bounds for the nonquartic part and its gradient on a fixed enlarged disk. -/
theorem TaylorParent.signed_regular_remainder (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    {D D₆ τ S : ℝ} (hD : 0 ≤ D) (hτ : 0 ≤ τ) (hS : 0 < S) (hDS : (1+D)/S ≤ 1)
    (hSL : S/(P.L:ℝ) ≤ 1/8) (h₆ : P.K/(P.L:ℝ)^2 ≤ D₆*τ^2)
    (hlow : ∀ (i : Fin 4) (v : Fin 2 → ℝ), ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) i| ≤ D)
    (hfifth : ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) 5| ≤ D*τ) :
    ‖smallTaylorPart p S‖ ≤ 1728*((1+D)/S) ∧
    ‖tailTaylorPart p S‖ ≤ 8748*D*τ*S + 8192*D₆*τ^2*S^2 := by
  constructor
  · apply smallTaylorPart_estimate (by positivity) hS hDS
    intro i v hv
    have H := pow_le_pow_right₀ (a := 1+D) (by linarith : 1 ≤ 1+D)
      (show 1 ≤ 4-i.val by omega)
    rw [pow_one] at H
    exact (hlow i v hv).trans ((by linarith : D ≤ 1+D).trans H)
  · let w := scaledTaylorTerm p S 5
    let t := tailTaylorPart p S
    have h₅ := scaledTaylorTerm_bound p hS 5 (show 0 ≤ D*τ*3^5 by positivity)
      (realBinaryRow_inner (mul_nonneg hD hτ) hfifth)
    rw [show S^5/S^4 = S by field_simp] at h₅
    have hw : ‖w‖ ≤ 8748*D*τ*S := h₅.trans_eq (by norm_num; ring)
    have hh := physical_high_tail P hp hS hSL
    have ht : ‖t-w‖ ≤ 8192*D₆*τ^2*S^2 := by
      apply hh.trans
      rw [div_pow]
      calc _ = 8192*(P.K/(P.L:ℝ)^2)*S^2 := by ring
           _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h₆ (sq_nonneg S)]
    have he := norm_add_le (t-w) w
    rw [sub_add_cancel] at he
    linarith only [he,ht,hw]

set_option maxHeartbeats 1400000 in
-- Converting a certificate back to the original chart elaborates both scales and the frame.
/-- Near a fixed squarefree quartic, the bounded right inverse is taken just once,
at the limiting polynomial. The true sampled coefficients enter as a perturbation. -/
theorem signed_regular_quartic_certificate (q₀ : ℝ[X]) (hdegree : q₀.natDegree = 4)
    (hsq : Squarefree q₀) {M t Q G Z W h₀ : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 ≤ W) (hh : 0 < h₀) (hh₁ : h₀ ≤ 1) :
    ∃ B₀ C ε η V₀ : ℝ, 0 < B₀ ∧ 0 < C ∧ 0 < ε ∧ 0 < η ∧ 0 < V₀ ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {x : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
      {P : StoppingInput (3+h)} (S : SampledPlanarResidual F x U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ), P.r = r →
      1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
      let τ := C*(r/a)/(Real.sqrt A*j^3)
      τ ≤ ε → ∀ p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile hr hj A e) p 0 →
      (∀ y : Fin 2 → ℝ, h₀*‖y‖^4 ≤ directionalCoeff p (realSlice y) 4 ∧
        directionalCoeff p (realSlice y) 4 ≤ W*‖y‖^4) →
      (∀ i, ‖(realBinaryRow p 4 - q₀).coeff i‖ ≤ η) →
      let ν := a^4/(A*r^4)
      let k := 2/(δ^2*a^4)
      chartCertificate P.f (pathRadiusFraction c (3+h)*r) 0
        (max (2*B) (k⁻¹*max (max (M*B₀) (ν⁻¹*V₀)) (2*H^2))) (6+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨Cq,U,V,hCq,hU,hV,hdiv⟩ := squarefree_physical_division q₀ hdegree hsq
  obtain ⟨B₀,C,D,hB₀,hC,hD,hstop⟩ := signed_target_bounds hM ht hQ hG hZ hW
  obtain ⟨T,κ,hT,hQT,hκ,hDT,Hcut⟩ := signed_regular_scale (X := 4*Q*G) hD.le hCq hh
  obtain ⟨E,ε₁,hE,hε₁,Hparent⟩ := signed_vertex_parent hM ht hG hZ hC (X := 4*T) (by positivity)
  obtain ⟨ε₂,hε₂,hε₂₁,hcut⟩ := Hcut hE.le
  let V₀ := T^4*(1296*(W+1))
  have hV₀ : 0 < V₀ := by dsimp [V₀]; positivity
  refine ⟨B₀,C,min ε₁ ε₂,κ/20,V₀,hB₀,hC,lt_min hε₁ hε₂,by positivity,hV₀,?_⟩
  intro h d a δ c B R H J V' ha hδ x U' F P S r j A hr hj hA e hPr he hA' τ hτε p hp hQ' hcoeff ν k
  have hτε₁ := hτε.trans (min_le_left ..)
  have hτε₂ := hτε.trans (min_le_right ..)
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hk : 0 ≤ k⁻¹ := by dsimp [k]; positivity
  have hK (y : Fin 2 → ℝ) (hy : ‖y‖ ≤ 1) : |directionalCoeff p (realSlice y) 4| ≤ W := by
    rw [abs_of_nonneg ((mul_nonneg hh.le (pow_nonneg (norm_nonneg y) _)).trans (hQ' y).1)]
    exact (hQ' y).2.trans (mul_le_of_le_one_right hW (pow_le_one₀ (norm_nonneg y) hy))
  rcases hstop S hr hj hA e hPr he hA' (hτε₂.trans hε₂₁) p hp hK with Hstop | ⟨m,hm,hs⟩
  · obtain ⟨T',heq,hTL,h₆,_,_⟩ := Hparent S hr hj hA e he hA' hτε₁
    have hp' : HasFPowerSeriesAt T'.f p 0 := by rw [heq]; exact hp
    have hTL' : T/(T'.L:ℝ) ≤ 1/8 := (div_le_iff₀ (show 0 < (T'.L:ℝ) from T'.radius_pos)).mpr
      (by linarith only [hTL])
    obtain ⟨ha',hb'⟩ := T'.signed_regular_remainder hp' hD.le hτ hT hDT hTL' h₆
      (fun i ↦ Hstop.1 (⟨i.val,by omega⟩ : Fin 5)) Hstop.2
    have hdiff := quartic_gradient_perturbation (binaryRow_degree _) hdegree.le
      (by positivity : 0 ≤ κ/20) hcoeff
    have hdiff' : ‖homogeneousGradient 4 (realBinaryRow p 4) - homogeneousGradient 4 q₀‖ ≤ κ :=
      hdiff.trans_eq (by ring)
    obtain ⟨h₁,h₂,h₃⟩ := hcut hτ hτε₂
    obtain ⟨m,hm,hf⟩ := T'.regular_quartic_neighborhood hp' hT hTL' hh₁ hW hQ'
      ha' hb' U V hCq hU hV hdiv (by apply le_trans _ h₁; gcongr) h₂ h₃
    rw [heq] at hf
    let L := T/4
    have hLG : Q*G ≤ L := by dsimp [L]; linarith only [hQT]
    have hX : (1+|e|)*(Q*(P.r/a)) ≤ L*(r/(a*j)*j) := by
      have hh := (mul_le_mul_of_nonneg_left (show 1+|e| ≤ G by linarith only [he,hj]) hQ).trans hLG
      convert mul_le_mul_of_nonneg_right hh (div_nonneg hr.le ha.le) using 1 <;> (try simp only [hPr]) <;> field_simp <;> ring
    have hY : Q*(P.r/a) ≤ L*(r/(a*j)) := by
      have hh := (mul_le_mul_of_nonneg_left (show j ≤ G by linarith only [he,abs_nonneg e]) hQ).trans hLG
      convert mul_le_mul_of_nonneg_right hh (div_nonneg hr.le (mul_nonneg ha.le hj.le)) using 1 <;> (try simp only [hPr]) <;> field_simp <;> ring
    obtain ⟨u,i,hi,hu,hi₆,hw⟩ := S.lift_signed_certificate hr hj hA e 6 hX hY
      (show chartCertificate (S.signedProfile hr hj A e) L 0 V₀ 6 from ⟨0,m,le_rfl,le_rfl,hm,hf⟩)
    simp only [mul_zero] at hu
    refine ⟨u,i,hi,hu,hi₆,?_⟩
    rw [← hPr]
    apply hw.mono le_rfl
    gcongr
    exact le_max_right .. 
  · refine ⟨0,_,le_rfl,le_rfl,by omega,hs.mono le_rfl ?_⟩
    gcongr
    exact le_max_left ..

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
