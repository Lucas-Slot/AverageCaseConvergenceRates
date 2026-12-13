import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.GrowthCertificates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.CenteredGrowthQuartic

/-! Division of the actual translated Taylor error on the bidisk centered
at a growth minimum. Fifth-order vanishing supplies both zero derivatives. -/

noncomputable section
open Set Metric Complex Filter MvPolynomial
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def translatePair (a : Fin 2 → ℝ) (v : ℂ × ℂ) : Fin 2 → ℂ :=
  realSlice a + ![v.1,v.2]

theorem translatePair_analytic (a : Fin 2 → ℝ) : AnalyticOnNhd ℂ (translatePair a) univ := by
  intro z _
  let L : (ℂ × ℂ) →L[ℂ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℂ ℂ ℂ,ContinuousLinearMap.snd ℂ ℂ ℂ]
  have he : translatePair a=fun v ↦ realSlice a+L v := by
    funext v i
    fin_cases i <;> rfl
  rw [he]
  exact analyticAt_const.add (L.analyticAt z)

theorem translatePair_norm (a : Fin 2 → ℝ) (v : ℂ × ℂ) : ‖translatePair a v-realSlice a‖ ≤ ‖v‖ := by
  simp only [translatePair,add_sub_cancel_left]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
  intro i
  fin_cases i
  · exact le_max_left .. 
  · exact le_max_right ..

theorem translatePair_displacement (a : Fin 2 → ℝ) (z : Fin 2 → ℂ) :
    translatePair a (planarDisplacement a z) = z := by
  ext i
  fin_cases i <;> simp [translatePair,planarDisplacement,realSlice]

theorem growth_taylor_remainder {f : (Fin 2 → ℂ) → ℂ} (p : MvPolynomial (Fin 2) ℝ)
    (a : Fin 2 → ℝ) {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (hf : ∀ z, ‖z-realSlice a‖ < R → AnalyticAt ℂ f z)
    (hr : ∀ x : Fin 2 → ℝ, ‖realSlice x-realSlice a‖ < R → (f (realSlice x)).im=0)
    (herr : ∀ z, ‖z-realSlice a‖ < R → ‖f z-complexPolynomialValue p z‖ ≤ K*‖z-realSlice a‖^5) :
    ∃ E : ℂ × ℂ → ℂ, BinaryDiskFamily E R (K*R^5) ∧ E (0,0)=0 ∧
      deriv (fun z : ℂ ↦ E (z,0)) 0 = 0 ∧ deriv (fun z : ℂ ↦ E (0,z)) 0 = 0 ∧
      ∀ z, f z=complexPolynomialValue p z+E (planarDisplacement a z) := by
  let E (v : ℂ × ℂ) := f (translatePair a v)-complexPolynomialValue p (translatePair a v)
  have hz (v : ℂ × ℂ) (hv : v ∈ ball 0 R) : ‖translatePair a v-realSlice a‖ < R :=
    (translatePair_norm ..).trans_lt (mem_ball_zero_iff.mp hv)
  have hb (v : ℂ × ℂ) (hv : v ∈ ball 0 R) : ‖E v‖ ≤ K*‖v‖^5 :=
    (herr _ (hz v hv)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (translatePair_norm ..) 5) hK)
  have h₀ : E (0,0)=0 := by
    change E 0=0
    simpa using hb 0 (mem_ball_self hR)
  have hd (g : ℂ → ℂ × ℂ) (hg : ∀ z, ‖g z‖ ≤ ‖z‖) : deriv (fun z ↦ E (g z)) 0=0 := by
    have H : (fun z ↦ E (g z)) =O[𝓝 (0:ℂ)] (fun z ↦ ‖z-0‖^5) := by
      apply Asymptotics.IsBigO.of_bound K
      filter_upwards [ball_mem_nhds (0:ℂ) hR] with z h
      have hh := hb (g z) (mem_ball_zero_iff.mpr ((hg z).trans_lt (mem_ball_zero_iff.mp h)))
      simpa only [sub_zero, Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) 5)] using
        hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hg z) 5) hK)
    exact (H.hasFDerivAt (𝕜 := ℂ) (by decide : 1 < 5)).hasDerivAt.deriv
  refine ⟨E,⟨?_,?_,?_⟩,h₀,hd (fun z ↦ (z,0)) (fun z ↦ by simp),
    hd (fun z ↦ (0,z)) (fun z ↦ by simp),?_⟩
  · intro v hv
    exact ((hf _ (hz _ hv)).sub (analytic_complexPolynomialValue p _)).comp (translatePair_analytic a v trivial)
  · intro v hv
    exact (hb _ hv).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hv).le 5) hK)
  · intro x y hxy
    let u : Fin 2 → ℝ := a+![x,y]
    have he : translatePair a ((x:ℂ),(y:ℂ))=realSlice u := by
      ext i
      fin_cases i <;> simp [translatePair,u,realSlice] <;> rfl
    have hu := hz _ hxy
    rw [he] at hu
    simp [E,he,complexPolynomialValue_real,hr u hu]
  · intro z
    simp [E,translatePair_displacement]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
