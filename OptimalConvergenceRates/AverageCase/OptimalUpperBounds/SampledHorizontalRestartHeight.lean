import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledHorizontalRestartFactors

/-! The improved elementary height on a narrow horizontal chart of the
actual sampled planar residual, transported back to the original cap. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sampled_horizontal_restart_height {M t Q G Z W η A₀ δ B H : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 < W) (hη : 0 < η) (hA₀ : 0 < A₀) (hδ : 0 < δ) :
    ∃ C V₀ j₀ ε : ℝ, 0 < C ∧ 0 < j₀ ∧ 0 < ε ∧
      ∀ {h d : ℕ} {a c R J V : ℝ} {ha : 0 < a} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
      {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ),
      P.r = r → r ≤ a → a ≤ 1 → A ≤ A₀ → j ≤ j₀ → 1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
      (r/a)/(Real.sqrt A*j^3) ≤ ε → ∀ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile hr hj A e) q 0 →
      (∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 → |directionalCoeff q (realSlice y) 4| ≤ W) →
      η ≤ directionalCoeff q (Pi.single 0 1) 4 →
      chartCertificate P.f (pathRadiusFraction c (3+h)*r) (C*r^4*(r/a)*(Real.sqrt A*j^2))
        V₀ (259+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨X,D,K,hX,hD,hK,Hgrid⟩ :=
    sampled_horizontal_restart_factors (B := B) (H := H) hM ht hQ hG hZ hW hη hA₀ hδ
  obtain ⟨A₁,E,b,hA₁,hE,hb,Hlocal⟩ := horizontal_restart_elementary hD
  obtain ⟨J₀,V₀,j₀,ε,η₀,hJ,hj₀,hε,hη₀,hJj,Hrect⟩ := Hgrid 7 hE.le
  let C := (δ^2/2)*(4*A₁)*J₀^5*K
  let b₀ := min b (η₀/A₁)
  have hJ' := zero_lt_one.trans_le hJ
  have hb₀ : 0 < b₀ := lt_min hb (div_pos hη₀ hA₁)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,V₀,j₀,min ε (b₀/K),hC,hj₀,lt_min hε (div_pos hb₀ hK),?_⟩
  intro h d a c R J V ha p U F P S r j A hr hj hA e hPr hra ha₁ hA₀' hj' he hZ' hratio q hq hfour h₄
  rcases Hrect S hr hj hA e hPr hra ha₁ hA₀' hj' he hZ' (hratio.trans (min_le_left ..)) q hq hfour h₄ with
    hu | ⟨g,_,_,T,hT,hx,hrad,htail,hlow,h₅,Hlift⟩
  · exact hu.mono (by positivity)
  let τ := K*(r/a)/(Real.sqrt A*j^3)
  let ℓ := J₀*j
  have hℓ : 0 < ℓ := mul_pos hJ' hj
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hsmall : ℓ*τ ≤ b₀ := by
    have hh := (le_div_iff₀ hK).mp (hratio.trans (min_le_right ..))
    apply (mul_le_of_le_one_left hτ.le ((mul_le_mul_of_nonneg_left hj' hJ'.le).trans hJj)).trans
    convert hh using 1 <;> dsimp only [τ] <;> ring
  rw [← hT] at hlow h₅
  obtain ⟨k,hk,hf⟩ := Hlocal T _ hℓ hτ (hsmall.trans (min_le_left ..)) hx hrad htail hlow h₅
  rw [hT] at hf
  have hη : A₁*(ℓ*τ) ≤ η₀ := by
    rw [mul_comm A₁]
    exact (le_div_iff₀ hA₁).mp (hsmall.trans (min_le_right ..))
  have hs := Hlift (mul_nonneg hA₁.le (mul_nonneg hℓ.le hτ.le)) hη hk hf
  have hheight : (δ^2/2)*(A*r^4)*(4*ℓ^4*(A₁*(ℓ*τ))) = C*r^4*(r/a)*(Real.sqrt A*j^2) := by
    have hsqrt := Real.sqrt_pos.mpr hA
    dsimp only [C,ℓ,τ]
    field_simp
    ring_nf
    rw [Real.sq_sqrt hA.le]
  exact hs.mono hheight.le

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
