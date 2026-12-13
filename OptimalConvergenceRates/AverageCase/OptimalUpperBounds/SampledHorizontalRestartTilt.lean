import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledHorizontalRestartFactors
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalRestartTilt

/-! Failure of the original cap forces failure of quadratic growth at the same
horizontal grid point at which the rescaled derivatives are small. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sampled_horizontal_restart_failed_growth {M t Q G Z W η A₀ δ B H : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 < W) (hη : 0 < η) (hA₀ : 0 < A₀) (hδ : 0 < δ) :
    ∃ X Y D J₀ C V₀ j₀ ε : ℝ,
      0 ≤ X ∧ 1 ≤ Y ∧ 1 ≤ D ∧ 1 ≤ J₀ ∧ 0 < C ∧ 0 < j₀ ∧ 0 < ε ∧ J₀*j₀ ≤ 1 ∧
      ∀ {h d : ℕ} {a c R J V : ℝ} {ha : 0 < a} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
      {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A κ : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ),
      P.r = r → r ≤ a → a ≤ 1 → A ≤ A₀ → j ≤ j₀ → 1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
      (r/a)/(Real.sqrt A*j^3) ≤ ε → C*(r/a)/(Real.sqrt A*j^2) ≤ κ → κ ≤ 1 →
      ∀ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ, HasFPowerSeriesAt (S.signedProfile hr hj A e) q 0 →
      (∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 → |directionalCoeff q (realSlice y) 4| ≤ W) →
      η ≤ directionalCoeff q (Pi.single 0 1) 4 →
      ¬chartCertificate P.f (pathRadiusFraction c (3+h)*r) 0 V₀ (327+2*(1+h)^2+((3+h)-2)) →
      ∃ g ∈ horizontalShellGrid X j, |g| ≤ X ∧
        let f := microProfile (realChartValue (S.signedProfile hr hj A e)) (Pi.single 0 g) (J₀*j)
        (∀ k ≤ 4, ‖iteratedFDeriv ℝ k f 0‖ ≤ D) ∧
        ‖iteratedFDeriv ℝ 5 f 0‖ ≤ D*(C*(r/a)/(Real.sqrt A*j^2)) ∧
        ¬HasQuadraticGrowth (fun y ↦ f (WithLp.ofLp y)) (tiltSamplingDisk Y) κ 0 := by
  obtain ⟨X,D,K,hX,hD,hK,Hgrid⟩ :=
    sampled_horizontal_restart_factors (B := B) (H := H) hM ht hQ hG hZ hW hη hA₀ hδ
  obtain ⟨Y,C,V,b,hY,hC,hV,hb,Htilt⟩ := horizontal_restart_tilt hD
  obtain ⟨J₀,V₀,j₀,ε,η₀,hJ,hj₀,hε,hη₀,hJj,Hrect⟩ := Hgrid 8 hV.le
  let C₀ := max 1 C*(J₀*K)
  have hJ' := zero_lt_one.trans_le hJ
  have hm := zero_lt_one.trans_le (le_max_left 1 C)
  refine ⟨X,Y,D,J₀,C₀,V₀,j₀,min ε (b/K),hX,hY,hD,hJ,by dsimp only [C₀]; positivity,
    hj₀,lt_min hε (div_pos hb hK),hJj,?_⟩
  intro h d a c R J V' ha p U F P S r j A κ hr hj hA e hPr hra ha₁ hA₁ hj₁ he hZ' hratio hκ hκ₁ q hq hfour h₄ hbad
  rcases Hrect S hr hj hA e hPr hra ha₁ hA₁ hj₁ he hZ' (hratio.trans (min_le_left ..)) q hq hfour h₄ with
    hu | ⟨g,hg,hgx,T,hT,hx,hrad,htail,hlow,h₅,Hlift⟩
  · exact (hbad hu).elim
  let τ := K*(r/a)/(Real.sqrt A*j^3)
  let ℓ := J₀*j
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hℓ : 0 < ℓ := mul_pos hJ' hj
  have hrad' : ℓ*τ ≤ b := by
    have hh := (le_div_iff₀ hK).mp (hratio.trans (min_le_right ..))
    apply (mul_le_of_le_one_left hτ.le ((mul_le_mul_of_nonneg_left hj₁ hJ'.le).trans hJj)).trans
    convert hh using 1 <;> dsimp only [τ] <;> ring
  have hcost : (max 1 C)*(ℓ*τ)=C₀*(r/a)/(Real.sqrt A*j^2) := by
    dsimp only [C₀,ℓ,τ]
    field_simp
    <;> ring
  have hscale := (le_mul_of_one_le_left (mul_nonneg hℓ.le hτ.le) (le_max_left 1 C)).trans_eq hcost
  refine ⟨g,hg,hgx,hlow,h₅.trans (mul_le_mul_of_nonneg_left hscale (zero_le_one.trans hD)),?_⟩
  intro hgood
  rw [← hT] at hlow h₅ hgood
  obtain ⟨k,hk,hf⟩ := Htilt T _ hℓ hτ hrad' hx hrad htail hlow h₅
    ((mul_le_mul_of_nonneg_right (le_max_right 1 C) (mul_nonneg hℓ.le hτ.le)).trans (hcost.le.trans hκ))
    hκ₁ (a := 0) ⟨0,fun y _ ↦ by simp [tiltedObjective,ℓ]⟩ hgood
  rw [hT] at hf
  have hc := Hlift le_rfl hη₀.le hk hf
  apply hbad
  simpa only [mul_zero,show (2+(2*(8+1))^2+1 : ℕ) = 327 by decide] using hc

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
