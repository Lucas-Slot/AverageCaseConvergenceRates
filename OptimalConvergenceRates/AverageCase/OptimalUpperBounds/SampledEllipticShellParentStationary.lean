import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellLaurentError
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChordMinimum

/-! # The angular error of the actual sampled stationary chord -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticChordErrorConstant (D : ℝ) : ℝ := 305*10^12*D+ellipticTailConstant D

/-- Under the true radial-bin relation `τ≤R²`, the stationary signed chord
has holomorphic angular error bounded by a fixed constant times `τ R²`. -/
theorem elliptic_parent_stationary_chord (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    (c T k v : ℂ) {R τ D : ℝ} (hR : 0<R) (hR₁ : R≤1) (hτ : 0≤τ) (hτR : τ≤R^2)
    (hD : 0≤D) (hsmall : ellipticChordErrorConstant D^2*τ≤1)
    (hv : ‖v‖≤R) (hc : ‖c‖≤D*τ) (hT : ‖T‖≤D*τ) (hk : ‖k‖≤D*τ)
    (hL : ‖v‖+64*(200*R)≤(P.L:ℝ)/2) (hK : 2*P.K/(P.L:ℝ)^2≤D*τ^2)
    (h₅ : ∀ x : Fin 2 → ℝ, ‖x‖≤1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ) :
    let E := ellipticParentChordError P p c T k v
    let C := ellipticChordErrorConstant D
    ∃ G V : ℂ → ℂ, ∀ w ∈ ellipticChordAnnulus, ‖G w‖≤C*τ/8 ∧
      2*G w+ellipticChordNormalDeriv E (w,G w)=0 ∧ AnalyticAt ℂ G w ∧
      V w=G w^2+E (w,G w) ∧ ‖V w‖≤(C+3*C^2)*τ*R^2 ∧ AnalyticAt ℂ V w ∧
      ∀ q ∈ closedBall (0:ℂ) (8*R), 2*q+ellipticChordNormalDeriv E (w,q)=0 → q=G w := by
  intro E C
  have hC : 0≤C := by dsimp [C,ellipticChordErrorConstant,ellipticTailConstant]; positivity
  have hτ₁ := hτR.trans (pow_le_one₀ hR.le hR₁)
  obtain ⟨H,H₀⟩ := elliptic_parent_laurent_error P hp c T k v hR hR₁ hτ hτ₁ hD hv hc hT hk hL hK h₅
  have hCR : C*τ≤R := by
    have hh := mul_le_mul_of_nonneg_right hsmall hτ
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) hR.le
    change C^2*τ≤1 at hsmall
    nlinarith only [hh,hτR]
  let M := C*τ*R
  have hM : 0≤M := by dsimp [M]; positivity
  have hB (w : ℂ) (hw : w∈ellipticChordAnnulus) (q : ℂ) (hq : q∈closedBall (0:ℂ) (2*(8*R))) :
      AnalyticAt ℂ E (w,q) ∧ ‖E (w,q)‖≤M := H w hw q (by convert hq using 2 <;> ring)
  obtain ⟨G,V,Hg⟩ := elliptic_chord_minimum_from_values elliptic_chord_annulus_open
    (by positivity : 0<8*R) hM (by dsimp only [M]; nlinarith only [mul_le_mul_of_nonneg_right hCR hR.le,sq_nonneg R])
    E (fun w hw q hq ↦ (hB w hw q hq).1) (fun w hw q hq ↦ (hB w hw q hq).2)
  let W (w : ℂ) := V w+E (w,0)
  refine ⟨G,W,?_⟩
  intro w hw
  obtain ⟨hg,hcrit,hga,hv₀,hvb,hva,huniq⟩ := Hg w hw
  have he : M/(8*R)=C*τ/8 := by dsimp [M]; field_simp
  have hz : (0:ℂ)∈closedBall 0 (2*(8*R)) := mem_closedBall_self (by positivity)
  have he₀ := (hB w hw 0 hz).1.comp (f:=fun a : ℂ ↦ (a,0)) (analyticAt_id.prod analyticAt_const)
  refine ⟨hg.trans_eq he,hcrit,hga,by dsimp only [W]; rw [hv₀]; ring,?_,hva.add he₀,huniq⟩
  rw [he] at hvb
  apply (norm_add_le ..).trans
  have hτsq := mul_le_mul_of_nonneg_left hτR hτ
  have hh := mul_le_mul_of_nonneg_left hτsq (sq_nonneg C)
  have hb : ‖E (w,0)‖ ≤ C*τ*R^2 := H₀ w hw
  nlinarith only [hvb,hb,hh,sq_nonneg (C*τ)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
