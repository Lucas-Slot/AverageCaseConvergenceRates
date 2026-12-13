import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledRealParabola
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealDiskTaylorJets
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ExactSampledReal

/-! The gradient on the enlarged physical flag. The two soft components
have cubic size by four real samples. The hard components have quadratic
size from the stopped Hessian and displacement bounds. -/

noncomputable section

open Set Metric Complex Filter Finset
open scoped Topology
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem pi_functional_bound {n : ℕ} (L : (Fin n → ℂ) →L[ℂ] ℂ) {A : ℝ}
    (hA : 0 ≤ A) (hL : ∀ i, ‖L (Pi.single i 1)‖ ≤ A) (v : Fin n → ℂ) :
    ‖L v‖ ≤ n*A*‖v‖ := by
  calc ‖L v‖ = ‖∑ i, v i • L (Pi.single i 1)‖ := by
        conv_lhs => rw [pi_eq_sum_univ' v,map_sum]
        simp only [map_smul]
       _ ≤ ∑ _i : Fin n, ‖v‖*A := (norm_sum_le ..).trans (sum_le_sum fun i _ ↦ by
         rw [norm_smul]; exact mul_le_mul (norm_le_pi_norm _ i) (hL i) (norm_nonneg _) (norm_nonneg _))
       _ = _ := by simp; ring

theorem sampled_central_gradient {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    (ht : 0 < t) (hM : 0 ≤ M) (hV : 0 ≤ V) :
    let σ := P.r/a
    let A := 8*(V+2*M/(t/2)^4)
    σ ≤ t/4 → σ ≤ 1 →
    ‖fderiv ℂ S.f 0‖ ≤ (2*A+(1+h:ℝ)*M)*σ^2 := by
  intro σ A hσt hσ'
  have hσ : 0 < σ := div_pos P.threshold_pos ha
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let L := fderiv ℂ S.f 0
  let ρ : NNReal := ⟨t/2,by positivity⟩
  let n := 1+h
  let E := Fin 2 → ℂ
  let W := Fin n → ℂ
  have hρ : 0 < ρ := by change 0 < t/2; positivity
  have hin : closedBall (0 : E × W) (ρ:ℝ) ⊆ ball 0 t := closedBall_subset_ball (by change t/2 < t; linarith)
  obtain ⟨q,hq⟩ := S.analytic_objective
  obtain ⟨hf,hm,hh,_⟩ := S.physical_jets
  have hreal (v : Fin 2 → ℝ) : (S.f (realSlice v,0)).im=0 ∧ 0 ≤ (S.f (realSlice v,0)).re := by
    have H := S.physical_value v 0
    rw [show realSlice (0 : Fin n → ℝ)=(0:W) by ext i; change ((0:ℝ):ℂ)=0; norm_num] at H
    rw [H]
    exact ⟨rfl,mul_nonneg (by positivity) (affineProjectiveValue_min ..)⟩
  have hsoft (i : Fin 2) : ‖L (Pi.single i 1,(0:W))‖ ≤ A*σ^3 := by
    let e : Fin 2 → ℝ := Pi.single i 1
    let v := (realSlice e,(0:W))
    have he : ‖e‖ ≤ 1 := by simp [e,Pi.norm_single]
    have hv : ‖v‖ ≤ 1 := by simp [v,Prod.norm_def,norm_realSlice_eq,he]
    have hz (s : ℝ) : (s:ℂ) • v=(realSlice (s • e),0) := by
      apply Prod.ext
      · ext j; simp [v,realSlice,smul_eq_mul]
      · simp [v]
    have h := real_disk_taylor_jets hq hρ (fun z hz ↦ (hf z (hin hz)).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ hm z (hin hz)) hσ (by change σ ≤ t/2/2; linarith) hv (A := V) (fun s hs ↦ by
        rw [hz,abs_of_nonneg (hreal _).2]
        apply S.real_soft_bound
        rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hσ]
        have HH := (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hσ.le) he).trans (mul_le_of_le_one_left hσ.le hs)
        change _ ≤ 8*σ; linarith) (1 : Fin 4)
    have hcoeff : |(L v).re| ≤ A*σ^3 := by
      change |(fderiv ℂ S.f 0 v).re| ≤ _
      rw [hq.fderiv_eq]
      exact h
    let T : ℂ →L[ℂ] E × W := (ContinuousLinearMap.id ℂ ℂ).smulRight v
    have hq' := (show HasFPowerSeriesAt S.f q (T 0) by simpa using hq).compContinuousLinearMap (u := T)
    have hC := real_curve_coefficients hq' Complex.imCLM (Filter.Eventually.of_forall (fun s ↦ by
      change (S.f ((s:ℂ) • v)).im=0; rw [hz]; exact (hreal _).1)) 1
    have hzero : (L v).im=0 := by
      change (q 1 (fun _ ↦ (1:ℂ) • v)).im=0 at hC
      have hsn : Fin.snoc (0 : Fin 0 → E × W) v=(fun _ ↦ v) := by ext1 j; fin_cases j; rfl
      simpa only [L,hq.fderiv_eq,continuousMultilinearCurryFin1_apply,hsn,one_smul] using hC
    have hc : ((L v).re : ℂ)=L v := Complex.ext rfl hzero.symm
    have hn : ‖L v‖=|(L v).re| := by conv_lhs => rw [←hc,Complex.norm_real,Real.norm_eq_abs]
    have hv' : realSlice e=(Pi.single i 1 : Fin 2 → ℂ) := by ext j; simp [realSlice,e,Pi.single_apply]; split <;> simp
    rw [←hv']
    exact hn.le.trans hcoeff
  let L₁ := L.comp (ContinuousLinearMap.inl ℂ E W)
  let L₂ := L.comp (ContinuousLinearMap.inr ℂ E W)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hsum : L v=L₁ v.1+L₂ v.2 := by
    change L v=L (v.1,0)+L (0,v.2)
    rw [←map_add]; simp
  have h₁ := pi_functional_bound L₁ (mul_nonneg hA (pow_nonneg hσ.le 3)) hsoft v.1
  have h₂ := pi_functional_bound L₂ (mul_nonneg hM (sq_nonneg σ))
    (fun i ↦ (norm_le_pi_norm (fiberGradient S.f 0) i).trans hh) v.2
  have hpow : σ^3 ≤ σ^2 := pow_le_pow_of_le_one hσ.le hσ' (by decide)
  change ‖L v‖ ≤ _
  rw [hsum]
  apply (norm_add_le ..).trans
  apply (add_le_add h₁ h₂).trans
  have h₁' : (2:ℝ)*(A*σ^3)*‖v.1‖ ≤ 2*(A*σ^2)*‖v‖ := by gcongr; exact le_max_left .. 
  have h₂' : (n:ℝ)*(M*σ^2)*‖v.2‖ ≤ (n:ℝ)*(M*σ^2)*‖v‖ := by gcongr; exact le_max_right ..
  dsimp only [n] at h₂' ⊢
  push_cast at h₁' h₂' ⊢
  linarith only [h₁',h₂']

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
