import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseFlowDomain
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FiniteParameterFlow

/-! The retained matrix-pencil coefficients solve their parameter
equations through unit time. Their spatial velocity and the discarded
horizontal tail are bounded on the same interval. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def transverseParameterField (d : TransversePencilData) (N : ℕ) (u : ℝ) (s : TransverseParameters N) :=
  transverseParameterRate N d.t (d.velocity u s).low

theorem transverse_parameter_flow {d : TransversePencilData} {N : ℕ} {a : ℝ} (h : TransverseFlowDomain d N a) :
    ∃ γ : ℝ → TransverseParameters N, γ 0 = 0 ∧ ∀ u ∈ Icc (0 : ℝ) 1, ‖γ u‖ ≤ a ∧
      HasDerivWithinAt γ (transverseParameterField d N u (γ u)) (Icc 0 1) u := by
  let F (z : ℝ × TransverseParameters N) := transverseParameterField d N z.1 z.2
  let R : NNReal := ⟨a,h.radius_nonneg⟩
  let S : NNReal := ⟨30*vertexWeight d.t d.E,mul_nonneg (by norm_num) (vertexWeight_nonneg h.positive.le _)⟩
  have hc : ContDiffOn ℝ 1 F (Icc (0 : ℝ) 1 ×ˢ closedBall 0 (R : ℝ)) := by
    intro z hz
    have H := h.velocity_regular (z := z) hz.1 (mem_closedBall_zero_iff.mp hz.2)
    exact ((transverseParameterRate N d.t).contDiff.contDiffAt.comp z H.low).contDiffWithinAt
  obtain ⟨γ,h₀,H⟩ := finite_parameter_unit_flow F 0 R S (show S ≤ R from h.speed) hc (by
    intro u hu s hs
    exact (transverseParameterRate_bound N h.positive h.scale_le _).trans
      (h.velocity_bounds hu (mem_closedBall_zero_iff.mp hs)).2.2.2.2.2)
  exact ⟨γ,h₀,fun u hu ↦ ⟨mem_closedBall_zero_iff.mp (H u hu).1,(H u hu).2.1⟩⟩

def TransverseVelocity.characteristic (v : TransverseVelocity) : WienerFlowState :=
  (0,(1/2 : ℝ) • v.x,(1/2 : ℝ) • v.y)

theorem TransverseFlowDomain.characteristic_bound {d : TransversePencilData} {N : ℕ} {a u : ℝ}
    (h : TransverseFlowDomain d N a) (hu : u ∈ Icc 0 1) {s : TransverseParameters N} (hs : ‖s‖ ≤ a) :
    ‖(d.velocity u s).characteristic‖ ≤ 1/1024 := by
  obtain ⟨_,_,hx,_,hy,_⟩ := h.velocity_bounds hu hs
  have hB := vertexWeight_nonneg h.positive.le d.E
  have hb : 78*vertexWeight d.t d.E/d.t ≤ 2/1024 := by
    apply (div_le_iff₀ h.positive).mpr
    have hN := mul_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ)) h.radius_nonneg
    linarith only [h.radius,hN,h.speed,hB]
  have hx' := hx.trans ((div_le_div_of_nonneg_right (by linarith only [hB]) h.positive.le).trans hb)
  change max ‖(0 : BidiskWiener)‖ (max ‖(1/2 : ℝ) • _‖ ‖(1/2 : ℝ) • _‖) ≤ 1/1024
  simp only [norm_zero,norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2),max_le_iff]
  refine ⟨by norm_num,?_,?_⟩ <;> linarith only [hx',hy.trans hb]

def TransversePencilData.HasCoreGradient (d : TransversePencilData) : Prop :=
  HasWienerGradient (wienerEval d.core)
    ((2 : ℝ) • transverseHorizontalColumn d.t d.c₀ d.c₁ d.D,(2 : ℝ) • transverseVerticalColumn d.t)

theorem TransversePencilData.current_gradient {d : TransversePencilData} (h : d.HasCoreGradient)
    (hE : HasWienerGradient (wienerEval d.E) (d.Ex,d.Ey)) {N : ℕ} (u : ℝ) (s : TransverseParameters N) :
    HasWienerGradient (wienerEval (d.current u s))
      ((2 : ℝ) • (transverseHorizontalColumn d.t d.c₀ d.c₁ d.D+d.errorX u s),
       (2 : ℝ) • (transverseVerticalColumn d.t+d.errorY u s)) := by
  have H := (h.add_series (transversePolynomial_gradient d.t s)).add_series (hE.smul_series (1-u))
  convert H using 1 <;> try rfl
  apply Prod.ext <;> simp [errorX,errorY,smul_add,smul_smul] <;> module

theorem transverse_current_time_derivative {d : TransversePencilData} {N : ℕ} {u : ℝ}
    (ht : 0 < d.t) {γ : ℝ → TransverseParameters N}
    (hγ : HasDerivWithinAt γ (transverseParameterField d N u (γ u)) (Icc 0 1) u) :
    HasDerivWithinAt (fun v ↦ d.current v (γ v))
      (transverseCutoff N (d.velocity u (γ u)).low-d.E) (Icc 0 1) u := by
  have hp := (transversePolynomial N d.t).hasFDerivAt.comp_hasDerivWithinAt u hγ
  change HasDerivWithinAt (fun v ↦ transversePolynomial N d.t (γ v))
    (transversePolynomial N d.t (transverseParameterRate N d.t (d.velocity u (γ u)).low)) _ _ at hp
  rw [transversePolynomial_rate N ht] at hp
  have he := ((hasDerivWithinAt_const u (Icc 0 1) (1 : ℝ)).sub (hasDerivWithinAt_id u _)).smul_const d.E
  simpa only [TransversePencilData.current,zero_add,zero_sub,neg_smul,one_smul,sub_eq_add_neg,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,id_eq] using! (((hasDerivWithinAt_const u (Icc 0 1) d.core).add hp).add he)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
