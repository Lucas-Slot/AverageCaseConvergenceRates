import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedSlopeCoordinates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FrozenPlanarSection

/-! On every fixed nonlinear fiber the actual gradient of a sampled signed
profile varies affinely in the original two Gaussian slopes. This also holds
after translating the center and making a second spatial dilation. -/

noncomputable section
open Set Metric Complex Matrix Finset
open scoped Topology
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem frozen_signed_slope_profile (h : ℕ) {J R t H : ℝ} (hJ : 0 ≤ J) (hR : 0 < R)
    (ht : 0 < t) (hH : 0 < H) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d : ℕ} (hd : 1 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
      (F G : Form ((3+h)+1) (2*d)) {P P' : StoppingInput (3+h)} {l a b δ : ℝ}
      (hl : 0 < l) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) {c B M Q V : ℝ}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      (S' : SampledPlanarResidual G p U P' b δ hb hδ c B R t H J M Q V),
      l ≤ a → a ≤ 2*l → l ≤ b → b ≤ 2*l → P.r/a ≤ η → P'.r/b ≤ η →
      let Z (F : Form ((3+h)+1) (2*d)) := splitTiltJet (slopeIndexEquiv hd (softFlagEmbedding h))
        (projectiveTaylorBlock le_rfl p U F)
      (Z G).2 = (Z F).2 → ∀ {P₀ r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ),
      0 ≤ P₀ → r/(l*j)*(1+j+|e|)*(P₀+5) ≤ η →
      let f := realChartValue (S.signedProfile hr hj A e)
      let g := realChartValue (S'.signedProfile hr hj A e)
      let u := fun i ↦ (Z G).1 i-(Z F).1 i
      let K := (2/(δ^2*A*r^4))*(spherePolyMin F.toMvPolynomial-spherePolyMin G.toMvPolynomial)
      AnalyticOnNhd ℝ f (ball 0 (P₀+5)) ∧ EqOn g
        (fun z ↦ f z+(slopeFunctional ((signedSlopeMatrix δ A r j 1 e).mulVec u) z+K))
        (ball 0 (P₀+5)) := by
  obtain ⟨ε,hε,Hf⟩ := frozen_planar_section h hJ hR ht hH
  let η := min ε (t/2)
  have hη : 0 < η := lt_min hε (by positivity)
  have het : η < t := (min_le_right ..).trans_lt (by linarith)
  refine ⟨η,hη,?_⟩
  intro d hd p U F G P P' l a b δ hl ha hb hδ c B M Q V S S' hla hal hlb hbl hσ hσ' Z hZ
    P₀ r j A hr hj hA e hP hsmall f g u K
  let T (a : ℝ) (ha : 0 < a) := signedChartFrame (show r/(a*j) ≠ 0 by positivity) hj.ne' e
  have hbound (z : Fin 2 → ℝ) (hz : z ∈ ball 0 (P₀+5)) : ‖T a ha z‖ ≤ η := by
    have hh := signed_frame_protected hr hl hla hj hP hsmall (realSlice z)
      (mem_ball_zero_iff.mpr (by rw [norm_realSlice_eq]; exact mem_ball_zero_iff.mp hz))
    rw [complexFrame_real,norm_realSlice_eq] at hh
    exact hh
  have hf (z : Fin 2 → ℝ) (hz : z ∈ ball 0 (P₀+5)) : AnalyticAt ℝ f z := by
    apply analytic_realChartValue
    change AnalyticAt ℂ (fun w ↦ ((a^4/(A*r^4) : ℝ) : ℂ)*S.b (complexFrame (T a ha) w)) _
    apply analyticAt_const.mul
    apply (S.analytic_section _ _).comp ((complexFrame (T a ha)).analyticAt _)
    rw [complexFrame_real,mem_ball_zero_iff,norm_realSlice_eq]
    exact (hbound z hz).trans_lt het
  refine ⟨hf,?_⟩
  intro z hz
  have heq : T b hb z = (a/b) • T a ha z := by
    ext i
    fin_cases i <;> simp [T,signedChartFrame,smul_eq_mul] <;> field_simp <;> ring
  have hh := Hf hd p U F G ha hb hδ S S' (by linarith) (by linarith)
    (hσ.trans (min_le_left ..)) (hσ'.trans (min_le_left ..)) hZ (T a ha z) ((hbound z hz).trans (min_le_left ..))
  change (S'.b (realSlice ((a/b) • T a ha z))).re =
    (2/(δ^2*b^4))/(2/(δ^2*a^4))*(S.b (realSlice (T a ha z))).re+
    (2/(δ^2*b^4))*(δ*a*∑ i, u i*T a ha z i +
      spherePolyMin F.toMvPolynomial-spherePolyMin G.toMvPolynomial) at hh
  change (((b^4/(A*r^4) : ℝ) : ℂ)*S'.b (complexFrame (T b hb) (realSlice z))).re =
    (((a^4/(A*r^4) : ℝ) : ℂ)*S.b (complexFrame (T a ha) (realSlice z))).re+_
  rw [complexFrame_real,complexFrame_real,heq,Complex.re_ofReal_mul,Complex.re_ofReal_mul,hh]
  simp only [slopeFunctional_apply,Fin.sum_univ_two,signedSlopeMatrix,Matrix.mulVec,
    dotProduct,Matrix.cons_val_zero,Matrix.cons_val_one,one_pow,mul_one]
  change b^4/(A*r^4)*((2/(δ^2*b^4))/(2/(δ^2*a^4))*(S.b (realSlice (T a ha z))).re+
    2/(δ^2*b^4)*(δ*a*(u 0*(r/(a*j)*(j*z 0+e*z 1))+u 1*(r/(a*j)*z 1))+
      spherePolyMin F.toMvPolynomial-spherePolyMin G.toMvPolynomial)) =
    a^4/(A*r^4)*(S.b (realSlice (T a ha z))).re+
      (((2/(δ*A*r^3*j)*j*u 0+0*u 1)*z 0+
        (2/(δ*A*r^3*j)*e*u 0+2/(δ*A*r^3*j)*u 1)*z 1)+K)
  dsimp only [K]
  field_simp
  <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
