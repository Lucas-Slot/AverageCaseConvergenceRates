import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledRawHardAxes
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryBlockPullback

/-! Uniform length of the physical tangent after removing the scale δa.
This also controls the denominator along that line on every sampled flag. -/

noncomputable section

open Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem real_frame_parameter_bound {n : ℕ} (p : Fin n → ℝ) (U : ChartFrame n) {Z : ℝ}
    (hp : ‖frameParameters p U‖ ≤ Z) (v : Fin n → ℝ) : ‖U v‖ ≤ (n:ℝ)*Z*‖v‖ := by
  let A := frameParameters p U
  have he (i j) : |U (Pi.single j 1) i| ≤ Z := (norm_le_pi_norm (A.1.2 i) j).trans
    ((norm_le_pi_norm A.1.2 i).trans ((le_max_right ‖A.1.1‖ ‖A.1.2‖).trans ((le_max_left ‖A.1‖ ‖A.2‖).trans hp)))
  have hb := complexFrame_bound U he ((norm_nonneg _).trans hp) (realSlice v)
  rwa [complexFrame_real,norm_realSlice_eq,norm_realSlice_eq] at hb

theorem sampled_real_block_norm {h d : ℕ} {a δ c B R t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
    {P : StoppingInput (3+h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    (v : Fin (3+h) → ℝ) :
    let E := coordinateFlagFrame (sampledBlockFrame a δ ha.ne' hδ.ne' S.N)
    let D := max 1 (Real.sqrt ((3/4:ℝ)*c))⁻¹
    ‖E v‖ ≤ δ*(4*D*a)*‖v‖ := by
  intro E D
  let z := (reindexFlag h).symm v
  change ‖reindexFlag h (sampledBlockFrame a δ ha.ne' hδ.ne' S.N z)‖ ≤ _
  rw [norm_reindexFlag]
  have hv : ‖z‖=‖v‖ := (norm_reindexFlag z).symm.trans (congrArg norm ((reindexFlag h).apply_symm_apply v))
  simpa only [hv] using sampledBlockFrame_bound ha hδ (le_max_left 1 _) S.N S.hard_bound z

theorem sampled_raw_tangent_bound {h d : ℕ} (hd : 3 ≤ 2*d) {a δ c B R t H J M Q V Z K : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
    {P : StoppingInput (3+h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    (u : Fin 2 → ℝ) (hp : ‖frameParameters p U‖ ≤ Z)
    (hk : ‖centralHardTangent S.f S.hessian_bound (realSlice u)‖ ≤ K) :
    let g := packedFlagJet (fullProjectiveJet p U F).val
    let l := realHardTangent g u
    let D := max 1 (Real.sqrt ((3/4:ℝ)*c))⁻¹
    ‖U (flagRealPacking h l)‖ ≤ ((3+h:ℝ)*Z)*((3+h:ℝ)*4*D*K) := by
  intro g l D
  let E := coordinateFlagFrame (sampledBlockFrame a δ ha.ne' hδ.ne' S.N)
  let v := centralHardTangent S.f S.hessian_bound (realSlice u)
  have hD : 0 ≤ D := zero_le_one.trans (le_max_left ..)
  have hZ := (norm_nonneg _).trans hp
  have hb := complexFrame_norm_of_real_bound E (D := δ*(4*D*a)) (by positivity)
    (sampled_real_block_norm S) (packFlagProduct h v)
  rw [norm_packFlagProduct] at hb
  have he := (sampled_central_physical_axes hd S u).1
  change complexFrame E (packFlagProduct h v)=realSlice ((δ*a) • flagRealPacking h l) at he
  rw [he,norm_realSlice_eq,norm_smul,Real.norm_of_nonneg (mul_nonneg hδ.le ha.le)] at hb
  have h₁ : (δ*a)*‖flagRealPacking h l‖ ≤ (δ*a)*((3+h:ℝ)*4*D*K) := by
    apply hb.trans
    push_cast
    calc _ ≤ (3+h:ℝ)*(δ*(4*D*a))*K := by gcongr
         _ = _ := by ring
  have hv := (le_of_mul_le_mul_left h₁ (mul_pos hδ ha))
  apply (real_frame_parameter_bound p U hp _).trans
  push_cast
  gcongr

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
