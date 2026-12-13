import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MicroTaylorCoordinates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledWellParent

/-! Transport of the micro weak fifth to the stationary parent, in the
same direction selected by the output quartic. Translation in the outer
disk costs two powers of the outer Taylor ratio. -/

noncomputable section

open Set Metric Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem TaylorParent.sixth_on_disk (T : TaylorParent 2) {X : ℝ} (hX : X ≤ (T.L:ℝ)/2) :
    ∀ z ∈ closedBall (0 : Fin 2 → ℝ) X,
      AnalyticAt ℝ (realChartValue T.f) z ∧ ‖iteratedFDeriv ℝ 6 (realChartValue T.f) z‖ ≤ 28^6*(T.K/(T.L:ℝ)^2) := by
  let L : ℝ := T.L
  have hL : 0 < L := T.radius_pos
  have hf : AnalyticOnNhd ℂ T.f (ball 0 L) := T.family.analytic.mono ball_subset_closedBall
  intro z hz
  have hnorm := (norm_realSlice_le z).trans (mem_closedBall_zero_iff.mp hz)
  have hmem : realSlice z ∈ ball 0 L := mem_ball_zero_iff.mpr (by linarith only [hnorm,hX,hL])
  refine ⟨analytic_realChartValue (hf _ hmem),(realChartValue_norm_jet isOpen_ball hf hmem).trans ?_⟩
  have H := chart_iteratedFDeriv_bound (by positivity : 0 < L/14) hf
    (fun z hz ↦ T.family.bound z (ball_subset_closedBall hz)) 6 (z := realSlice z)
    (mem_ball_zero_iff.mpr (by norm_num; linarith only [hnorm,hX,hL]))
  apply H.trans_eq
  change (2/(L/14))^6*(T.K*L^4)=28^6*(T.K/L^2)
  field_simp
  <;> ring

def signedFifthDirection (j e : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ := ![j*u 0+e*u 1,u 1]

theorem unitWellCoeff_pure (f : (Fin 2 → ℝ) → ℝ) (x u : Fin 2 → ℝ) (k : ℕ) :
    unitWellCoeff f x u 0 k=iteratedFDeriv ℝ k f x (fun _ ↦ u)/(k.factorial:ℝ) := by
  calc _ = iteratedFDeriv ℝ (0+k) f x (fun _ ↦ u)/((0+k).factorial:ℝ) := vertexJets_pure f x u (vertexNormal u) (0+k)
       _ = _ := by rw [Nat.zero_add]

theorem signed_pure_order {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ) (x u : Fin 2 → ℝ) (k : ℕ) :
    unitWellCoeff (realChartValue (S.signedProfile hr hj A e)) x u 0 k =
      (a^4/(A*r^4))*(r/(a*j))^k*unitWellCoeff (realChartValue S.b) ((r/(a*j)) • signedFifthDirection j e x) (signedFifthDirection j e u) 0 k := by
  let s := r/(a*j)
  let ν := a^4/(A*r^4)
  have hs : 0 < s := by dsimp [s]; positivity
  have hν : 0 < ν := by dsimp [ν]; positivity
  let T := (signedChartFrame hs.ne' hj.ne' e).toContinuousLinearEquiv
  let B : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfUnit (Units.mk0 ν hν.ne')).toContinuousLinearEquiv
  let g := realChartValue S.b
  have he : realChartValue (S.signedProfile hr hj A e) = B ∘ (g ∘ T) := by
    funext x
    change (((ν : ℝ) : ℂ)*S.b (complexFrame (signedChartFrame hs.ne' hj.ne' e) (realSlice x))).re = _
    rw [complexFrame_real,Complex.re_ofReal_mul]
    rfl
  have hd := T.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ (Set.mem_univ (T x)) k
  simp only [Set.preimage_univ,iteratedFDerivWithin_univ,map_zero] at hd
  have hu (y : Fin 2 → ℝ) : T y=s • signedFifthDirection j e y := by ext i; fin_cases i <;> rfl
  rw [unitWellCoeff_pure,unitWellCoeff_pure,he,B.iteratedFDeriv_comp_left,hd]
  change ν*iteratedFDeriv ℝ k g (T x) (fun _ ↦ T u)/(k.factorial : ℝ)=_
  rw [hu u,(iteratedFDeriv ℝ k g (T x)).map_smul_univ (fun _ ↦ s) (fun _ ↦ signedFifthDirection j e u)]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  change ν*(s^k*_)/(k.factorial:ℝ)=ν*s^k*(_/(k.factorial:ℝ))
  rw [hu x]
  ring

theorem signed_pure_fifth {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ) (u : Fin 2 → ℝ) :
    unitWellCoeff (realChartValue (S.signedProfile hr hj A e)) 0 u 0 5 =
      (r/(a*A*j^5))*unitWellCoeff (realChartValue S.b) 0 (signedFifthDirection j e u) 0 5 := by
  have hz : signedFifthDirection j e 0=0 := by ext i; fin_cases i <;> simp [signedFifthDirection]
  rw [signed_pure_order S hr hj hA e 0 u 5,hz,smul_zero]
  congr 1
  field_simp
  <;> ring

theorem sampled_micro_fifth_at_parent {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ)
    (T : TaylorParent 2) (hT : T.f=S.signedProfile hr hj A e)
    (x y u : Fin 2 → ℝ) {L X W τ D : ℝ} (hL : 0 < L) (hu : u 0^2+u 1^2=1)
    (hX : 0 ≤ X) (hTL : X ≤ (T.L:ℝ)/2) (hz : ‖x+L • y‖ ≤ X) (h₆ : T.K/(T.L:ℝ)^2 ≤ D*τ^2)
    (h₅ : |unitWellCoeff (microProfile (realChartValue (S.signedProfile hr hj A e)) x L) y u 0 5| ≤ W) :
    |unitWellCoeff (realChartValue S.b) 0 (signedFifthDirection j e u) 0 5| ≤
      (W/L+28^6*(D*τ^2)*‖x+L • y‖)*(a*A*j^5)/r := by
  have h := T.sixth_on_disk hTL
  rw [hT] at h
  have hb := outer_weak_fifth_at_origin _ x y u hL hu hX hz (fun z hz ↦ (h z hz).1)
    (fun z hz ↦ (h z hz).2.trans (mul_le_mul_of_nonneg_left h₆ (by positivity))) h₅
  rw [signed_pure_fifth S hr hj hA,abs_mul,abs_of_pos (by positivity : 0 < r/(a*A*j^5))] at hb
  apply (le_div_iff₀ hr).mpr
  calc _ = (r/(a*A*j^5)*|unitWellCoeff (realChartValue S.b) 0 (signedFifthDirection j e u) 0 5|)*(a*A*j^5) := by field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)

theorem sampled_real_fifth_tolerance {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ)
    (T : TaylorParent 2) (hT : T.f=S.signedProfile hr hj A e)
    (x u : Fin 2 → ℝ) {X W D C : ℝ} (hu : u 0^2+u 1^2=1) (hX : 0 ≤ X) (hD : 0 ≤ D)
    (hTL : 2*X ≤ (T.L:ℝ)) (hx : ‖x‖ ≤ X) :
    let τ := C*(r/a)/(Real.sqrt A*j^3)
    T.K/(T.L:ℝ)^2 ≤ D*τ^2 →
    |unitWellCoeff (realChartValue (S.signedProfile hr hj A e)) x u 0 5| ≤ W*τ^2 →
    |unitWellCoeff (realChartValue S.b) 0 (signedFifthDirection j e u) 0 5| ≤
      (W+28^6*D*X)*C^2*(r/(a*j)) := by
  intro τ h₆ h₅
  have hm : microProfile (realChartValue (S.signedProfile hr hj A e)) 0 1 =
      realChartValue (S.signedProfile hr hj A e) := by funext z; simp [microProfile]
  have h := sampled_micro_fifth_at_parent S hr hj hA e T hT 0 x u zero_lt_one hu hX (by linarith)
    (by simpa using hx) h₆ (by simpa only [hm] using h₅)
  simp only [one_smul,zero_add,div_one] at h
  apply h.trans
  calc _ ≤ (W*τ^2+28^6*(D*τ^2)*X)*(a*A*j^5)/r := by gcongr
       _ = _ := by
         dsimp only [τ]
         field_simp
         rw [Real.sq_sqrt hA.le]
         <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
