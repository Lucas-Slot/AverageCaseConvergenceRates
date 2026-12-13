import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RawPhysicalObjective
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledObservedValue
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedFifthTransport
import OptimalConvergenceRates.AverageCase.SphereGapRegularity

/-! # A common measurable realization of the signed profile

In physical coordinates the tested displacement is independent of the preceding
radius. Subtracting the sphere minimum also removes the additive ambiguity in
the observed value. -/

noncomputable section

open Set Metric MeasureTheory OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem continuous_sample_min {n D : ℕ} (hn : 0 < n) :
    Continuous (fun F : Form n D ↦ spherePolyMin F.toMvPolynomial) := by
  apply LipschitzWith.continuous (K := (Fintype.card (MonomialIndex n D) : NNReal))
  rw [lipschitzWith_iff_dist_le_mul]
  intro F G
  rw [Real.dist_eq, dist_eq_norm]
  exact (GapRegularity.abs_spherePolyMin_sub_le_coeffDist hn F G).trans
    (GapRegularity.coeffDist_le_card_mul_norm F G)

def rawSignedProfile {h d : ℕ} (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h))
    (F : Form ((3 + h) + 1) (2 * d)) (r δ j A e sc hc : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  let g := packedFlagJet (h := h) (fullProjectiveJet p U F).val
  2 / (δ ^ 2 * A * r ^ 4) * (rawObservedValue p U F (fderiv ℝ (fderiv ℝ g) 0)
    ((δ * r / j) • signedFifthDirection j e x) sc hc - spherePolyMin F.toMvPolynomial)

theorem measurable_rawSignedProfile {h d : ℕ} (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h))
    (r δ j A e sc hc : ℝ) : Measurable fun z : Form ((3 + h) + 1) (2 * d) × (Fin 2 → ℝ) ↦
      rawSignedProfile p U z.1 r δ j A e sc hc z.2 := by
  have hdir : Continuous (signedFifthDirection j e) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [signedFifthDirection] <;> fun_prop
  have hw : Measurable (fun z : Form ((3 + h) + 1) (2 * d) × (Fin 2 → ℝ) ↦
      (z.1, (δ * r / j) • signedFifthDirection j e z.2)) :=
    measurable_fst.prodMk ((hdir.measurable.comp measurable_snd).const_smul (δ * r / j))
  have hv := (measurable_fullJet_observedValue (d := d) p U sc hc).comp hw
  have hm := (continuous_sample_min (D := 2 * d) (show 0 < (3 + h) + 1 by omega)).measurable
  exact measurable_const.mul (hv.sub (hm.comp measurable_fst))

theorem SampledPlanarResidual.rawSignedProfile_eq {h d : ℕ} (hd : 3 ≤ 2 * d)
    {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)} {F : Form ((3 + h) + 1) (2 * d)}
    {P : StoppingInput (3 + h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {l k j A : ℝ} (hj : 0 < j) (hA : 0 < A) (hl : 0 < l) (hla : l ≤ a) (hal : a ≤ 2 * l)
    (hk : 0 ≤ k) (hkR : 16 * k ≤ R) (hR : 0 < R) (hkH : k < H / 2) (e : ℝ) (x : Fin 2 → ℝ) :
    let s := P.r / (a * j)
    let w := s • signedFifthDirection j e x
    ‖w‖ ≤ k → ‖w‖ < t → J * (P.r / a + ‖w‖) ^ 2 ≤ k →
    16 * ((2 * ((1 + h : ℕ) : ℝ) + 1) * (J * (P.r / a + ‖w‖) ^ 2) ^ 2) ≤ k ^ 2 →
    rawSignedProfile p U F P.r δ j A e (δ * l * R) (δ ^ 2 * l ^ 4 * k ^ 2 / 2) x =
      realChartValue (S.signedProfile P.threshold_pos hj A e) x := by
  intro s w hx hxt hw hh
  have hr := P.threshold_pos
  have hs : 0 < s := div_pos hr (mul_pos ha hj)
  have he : (δ * a) • w = (δ * P.r / j) • signedFifthDirection j e x := by
    dsimp only [w]
    rw [smul_smul]
    congr 1
    dsimp [s]; field_simp
  have ht : signedChartFrame hs.ne' hj.ne' e x = w := by ext i; fin_cases i <;> rfl
  have hh' := S.rawObservedValue_shell hd hl hla hal hk hkR hR hkH w hx hxt hw hh
  dsimp only at hh'
  rw [he] at hh'
  unfold rawSignedProfile realChartValue SampledPlanarResidual.signedProfile
  dsimp only
  rw [hh', add_sub_cancel_right, complexFrame_real, Complex.re_ofReal_mul, ht]
  field_simp

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
