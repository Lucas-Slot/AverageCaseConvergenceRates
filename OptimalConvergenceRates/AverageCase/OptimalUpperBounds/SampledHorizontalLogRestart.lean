import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledHorizontalRestartFactors
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalRestartLogFactors
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexLineEstimate

/-! A sampled horizontal restart with polynomial cost in the truncation order.
The factor count and the logarithm of the original complex amplitude may both
grow polynomially. The same length is used for the measured jets and the local
certificate whose shift is transferred to the original chart. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sampled_horizontal_log_restart {M t Q G Z W η A₀ δ B H : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 < W) (hη : 0 < η) (hA₀ : 0 < A₀) (hδ : 0 < δ) :
    ∃ X D C : ℝ, 0 ≤ X ∧ 1 ≤ D ∧ 0 < C ∧ ∀ (m : ℕ → ℕ) (logAmp : ℕ → ℝ),
      (∀ n, 0 ≤ logAmp n) → CutoffPolynomialBound id (fun n ↦ (m n : ℝ)) →
      CutoffPolynomialBound id logAmp → ∃ (K : ℝ) (u : ℕ), 0 < K ∧ ∀ n : ℕ,
      let budget := K*(n+2 : ℝ)^u
      ∃ J₀ : ℝ, 1 ≤ J₀ ∧ J₀ ≤ budget ∧
      ∀ {h d : ℕ} {a c R J V : ℝ} {ha : 0 < a} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
        {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
        (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
        {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ),
        P.r = r → r ≤ a → a ≤ 1 → A ≤ A₀ → j ≤ 1/budget → 1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
        (r/a)/(Real.sqrt A*j^3) ≤ 1/budget → ∀ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
        HasFPowerSeriesAt (S.signedProfile hr hj A e) q 0 →
        (∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 → |directionalCoeff q (realSlice y) 4| ≤ W) →
        η ≤ directionalCoeff q (Pi.single 0 1) 4 →
        let τ := C*(r/a)/(Real.sqrt A*j^3)
        let ℓ := J₀*j
        let F₀ := S.signedProfile hr hj A e
        let count := (2+(2*(m n+1))^2+1)+2*(1+h)^2+((3+h)-2)
        chartCertificate P.f (pathRadiusFraction c (3+h)*r) 0 budget count ∨
          ∃ g ∈ horizontalShellGrid X j, |g| ≤ X ∧ ∃ T : TaylorParent 2, T.f = F₀ ∧
            ‖(Pi.single 0 g : Fin 2 → ℝ)‖ ≤ (T.L : ℝ)/2 ∧
            1/(T.L : ℝ)^2 ≤ D*τ^2 ∧ T.K/(T.L : ℝ)^2 ≤ D*τ^2 ∧
            (∀ k ≤ 4, ‖iteratedFDeriv ℝ k (microProfile (realChartValue F₀) (Pi.single 0 g) ℓ) 0‖ ≤ D) ∧
            ‖iteratedFDeriv ℝ 5 (microProfile (realChartValue F₀) (Pi.single 0 g) ℓ) 0‖ ≤ D*(ℓ*τ) ∧
            ∀ {v E : ℝ} {k : ℕ}, 0 ≤ v → v ≤ 1/budget → k ≤ m n → E ≤ Real.exp (2*logAmp n) →
              LocalSquareFactors (complexMicroProfile F₀ (Pi.single 0 g) ℓ) 8 v E k →
              chartCertificate P.f (pathRadiusFraction c (3+h)*r)
                ((δ^2/2)*(A*r^4)*(4*ℓ^4*v)) budget count := by
  obtain ⟨X,D,C,hX,hD,hC,cost,hcost,Hgrid⟩ :=
    sampled_horizontal_restart_factors_controlled (B := B) (H := H) hM ht hQ hG hZ hW hη hA₀ hδ
  obtain ⟨Alog,εlog,hAlog,hεlog,Hdisk⟩ := horizontal_restart_log_factors hD
  refine ⟨X,D,C,hX,hD,hC,?_⟩
  intro m logAmp hnon hm hlog
  let w n := 4*(1+logAmp n)
  let E n := w n^4*(Alog*Real.exp 2)^2
  let base n := cost (horizontalRectangleCost (m n) (η⁻¹*E n))
  let total n := max 1 (max (w n^4*base n) (C/εlog))
  have hw : CutoffPolynomialBound id w :=
    (CutoffPolynomialBound.const _ 4).mul ((CutoffPolynomialBound.const _ 1).add hlog)
  have hE : CutoffPolynomialBound id E := (hw.pow 4).mul (CutoffPolynomialBound.const _ _)
  have hb : CutoffPolynomialBound id base :=
    hcost (horizontal_rectangle_cost_polynomial hm ((CutoffPolynomialBound.const _ η⁻¹).mul hE))
  have ht' : CutoffPolynomialBound id total := (CutoffPolynomialBound.const _ 1).max
    (((hw.pow 4).mul hb).max (CutoffPolynomialBound.const _ (C/εlog)))
  obtain ⟨K,u,hK,hKu⟩ := ht'
  refine ⟨K,u,hK,?_⟩
  intro n budget
  have hw₁ : 1 ≤ w n := by dsimp only [w]; linarith only [hnon n]
  have hw₀ := zero_lt_one.trans_le hw₁
  obtain ⟨J₁,V₀,j₀,ε,η₀,hJ,hj₀,hε,hη₀,hJj,hJb,hVb,hjb,hεb,hηb,H⟩ :=
    Hgrid (m n) (show 0 ≤ E n by dsimp only [E]; positivity)
  have ht₁ : 1 ≤ total n := le_max_left ..
  have htotal : total n ≤ budget := (le_abs_self _).trans (hKu n)
  have hbig := ht₁.trans htotal
  have hpos := zero_lt_one.trans_le hbig
  have hbase : 1 ≤ base n := hJ.trans hJb
  have hscaled : w n^4*base n ≤ budget := (le_max_left ..).trans ((le_max_right ..).trans htotal)
  have hbnd : base n ≤ budget :=
    (le_mul_of_one_le_left (zero_le_one.trans hbase) (one_le_pow₀ hw₁)).trans hscaled
  have hw₄ : w n ≤ w n^4 := by simpa only [pow_one] using pow_le_pow_right₀ hw₁ (by decide : 1 ≤ 4)
  have hJ' : w n*J₁ ≤ budget :=
    (mul_le_mul hw₄ hJb (zero_le_one.trans hJ) (pow_nonneg hw₀.le 4)).trans hscaled
  have small {x : ℝ} (hx : 0 < x) (h : x⁻¹ ≤ budget) : 1/budget ≤ x := by
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hx) h
  have hsmε : 1/budget ≤ εlog/C := small (div_pos hεlog hC)
    (by rw [inv_div]; exact (le_max_right ..).trans ((le_max_right ..).trans htotal))
  have hsmη : 1/budget ≤ η₀/w n^4 := small (div_pos hη₀ (pow_pos hw₀ 4))
    (by rw [inv_div,div_eq_mul_inv]; exact (mul_le_mul_of_nonneg_left hηb (pow_nonneg hw₀.le 4)).trans hscaled)
  refine ⟨w n*J₁,one_le_mul_of_one_le_of_one_le hw₁ hJ,hJ',?_⟩
  intro h d a c R J V ha p U F P S r j A hr hj hA e hPr hra ha₁ hA₁ hj₁ he hZ' hratio q hq hfour h₄ τ ℓ F₀ count
  have hℓ : 0 < ℓ := mul_pos (mul_pos hw₀ (zero_lt_one.trans_le hJ)) hj
  have hjℓ : j ≤ ℓ := le_mul_of_one_le_left hj.le (one_le_mul_of_one_le_of_one_le hw₁ hJ)
  have hℓ₁ : ℓ ≤ 1 := (mul_le_mul hJ' hj₁ hj.le hpos.le).trans_eq (by field_simp)
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hτ' : τ ≤ εlog := by
    have hh := (le_div_iff₀ hC).mp (hratio.trans hsmε)
    convert hh using 1 <;> dsimp only [τ] <;> ring
  rcases H S hr hj hA e hPr hra ha₁ hA₁ (hj₁.trans (small hj₀ (hjb.trans hbnd))) he hZ'
    (hratio.trans (small hε (hεb.trans hbnd))) q hq hfour h₄ hjℓ hℓ₁ with
    hcap | ⟨g,hg,hgx,T,hT,hx,hrad,htail,hlow,hfive,Hlift⟩
  · exact Or.inl (hcap.weaken_bounds le_rfl (hVb.trans hbnd) le_rfl)
  refine Or.inr ⟨g,hg,hgx,T,hT,hx,hrad,htail,hlow,hfive,?_⟩
  intro v E' k hv hv' hk hE' hf
  have hsh : w n^4*v ≤ η₀ := by
    rw [mul_comm]; exact (le_div_iff₀ (pow_pos hw₀ 4)).mp (hv'.trans hsmη)
  have hv₁ : v ≤ 1 := hv'.trans (small zero_lt_one (by simpa only [inv_one] using hbig))
  have H' := Hdisk T (Pi.single 0 g) hℓ hτ ((mul_le_of_le_one_left hτ.le hℓ₁).trans hτ') hx hrad htail
  dsimp only at H'
  rw [hT] at H'
  have hf' := H' hlow hfive hv₁ (hnon n) hE' hf
  change LocalSquareFactors (complexMicroProfile F₀ (Pi.single 0 g) (ℓ/w n)) 8 (w n^4*v) (E n) k at hf'
  have hlen : ℓ/w n = J₁*j := by dsimp only [ℓ]; field_simp
  rw [hlen] at hf'
  have hp := Hlift (mul_nonneg (pow_nonneg hw₀.le _) hv) hsh hk hf'
  refine hp.weaken_bounds (le_of_eq ?_) (hVb.trans hbnd) le_rfl
  dsimp only [ℓ]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
