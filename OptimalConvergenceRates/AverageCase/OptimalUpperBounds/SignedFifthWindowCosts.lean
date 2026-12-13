import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedQuarticTransport
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShallowMeasuredRows

/-! The two physical fifth tolerances in a signed shell. The common test
costs the signed amplitude, and the test in the actual shallow direction
costs the physical length ratio. The latter allows a translated micro vertex. -/

noncomputable section

open Set Metric Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem unitWellCoeff_output_quartic {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} (hf : AnalyticAt ℝ f x)
    (u : Fin 2 → ℝ) :
    let q := binaryOutputEquiv (fun j ↦ binaryTaylorRow j f x)
    unitWellCoeff f x u 0 4=binaryQuarticValue q.2.2 (u 0) (u 1) := by
  intro q
  simpa [q,binaryQuarticValue,unitWellCoeff] using vertex_output_quartic hf u (vertexNormal u) 1 0

theorem unitWellCoeff_micro_fourth (f : (Fin 2 → ℝ) → ℝ) (x y u : Fin 2 → ℝ) {L : ℝ} (hL : 0 < L) :
    unitWellCoeff (microProfile f x L) y u 0 4=unitWellCoeff f (x+L • y) u 0 4 := by
  rw [unitWellCoeff_pure,unitWellCoeff_pure,micro_iterated_derivative f x y hL,
    inv_mul_cancel₀ (pow_ne_zero _ hL.ne'),one_mul]

private theorem physical_lower_errors {r a j G : ℝ} (hr : 0 < r) (ha : 0 < a) (ha₁ : a ≤ 1) (hj : 0 < j)
    (hjG : j ≤ G) (hσ : r/a ≤ 1) : (r/a)^2+a*r ≤ 2*G*(r/(a*j)) := by
  have hs : 0 ≤ r/(a*j) := by positivity
  have he : r/a=j*(r/(a*j)) := by field_simp
  have h₀ : (r/a)^2 ≤ r/a := by rw [pow_two]; exact mul_le_of_le_one_left (by positivity) hσ
  have h₁ : a*r ≤ r/a := (mul_le_of_le_one_left hr.le ha₁).trans (le_div_self hr.le ha ha₁)
  linarith only [add_le_add h₀ h₁,mul_le_mul_of_nonneg_right hjG hs,he]

theorem common_signed_fifth_cost {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {A j G Z D C : ℝ} (hj : 0 < j) (hA : 0 < A) (e : ℝ) (u : Fin 2 → ℝ)
    (hjG : j ≤ G) (hD : 0 ≤ D) (hC : 0 < C) (ha₁ : a ≤ 1) (hσ : P.r/a ≤ 1) :
    let s := P.r/(a*j)
    let H₀ := Real.sqrt A*j^2
    let τ := C*s/H₀
    let v := signedFifthDirection j e u
    let f := realChartValue (S.signedProfile P.threshold_pos hj A e)
    H₀ ≤ Z → τ ≤ 1 → |unitWellCoeff f 0 u 0 4| ≤ D → |unitWellCoeff f 0 u 0 5| ≤ D*τ →
      |unitWellCoeff (realChartValue S.b) 0 v 0 5|+a*|unitWellCoeff (realChartValue S.b) 0 v 0 4|+(P.r/a)^2+a*P.r ≤
        (D*C+D*Z+2*G/C)*H₀ := by
  intro s H₀ τ v f hZ hτ h₄ h₅
  have hr := P.threshold_pos
  have hH : 0 < H₀ := mul_pos (Real.sqrt_pos.mpr hA) (pow_pos hj 2)
  have he : H₀^2=A*j^4 := by dsimp only [H₀]; rw [mul_pow,Real.sq_sqrt hA.le]; ring
  have hz : signedFifthDirection j e 0=0 := by ext i; fin_cases i <;> simp [signedFifthDirection]
  rw [show f=realChartValue (S.signedProfile P.threshold_pos hj A e) from rfl,
    signed_pure_order S hr hj hA e 0 u 4,hz,smul_zero,abs_mul,abs_of_pos (by positivity : 0 < a^4/(A*P.r^4)*(P.r/(a*j))^4)] at h₄
  have hc : a^4/(A*P.r^4)*(P.r/(a*j))^4=(H₀^2)⁻¹ := by rw [he]; field_simp
  rw [hc,←div_eq_inv_mul] at h₄
  have hb₄ := (div_le_iff₀ (sq_pos_of_pos hH)).mp h₄
  rw [show f=realChartValue (S.signedProfile P.threshold_pos hj A e) from rfl,
    signed_pure_fifth S hr hj hA,abs_mul,abs_of_pos (by positivity : 0 < P.r/(a*A*j^5))] at h₅
  have hb₅ : |unitWellCoeff (realChartValue S.b) 0 v 0 5| ≤ D*C*H₀ := by
    apply (le_div_iff₀' (by positivity : 0 < P.r/(a*A*j^5))).mpr h₅ |>.trans_eq
    dsimp only [τ,s,H₀]
    field_simp <;> rw [Real.sq_sqrt hA.le]
  have hs := (div_le_iff₀ hH).mp hτ
  have hG : 0 ≤ 2*G := by linarith only [hj,hjG]
  have herr := (physical_lower_errors hr ha ha₁ hj hjG hσ).trans
    (mul_le_mul_of_nonneg_left ((le_div_iff₀' hC).mpr (by simpa only [one_mul] using hs)) hG)
  have hq : a*|unitWellCoeff (realChartValue S.b) 0 v 0 4| ≤ D*(Z*H₀) :=
    (mul_le_of_le_one_left (abs_nonneg _) ha₁).trans (hb₄.trans (by rw [pow_two]; gcongr))
  calc _ ≤ D*C*H₀+D*(Z*H₀)+2*G*(H₀/C) := by linarith only [hb₅,hq,herr]
       _ = _ := by ring

theorem weak_signed_fifth_cost {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {A j G X T W C L : ℝ} (hj : 0 < j) (hA : 0 < A) (e : ℝ) (x y u : Fin 2 → ℝ)
    (hG : 1+j+|e| ≤ G) (ht : 0 < t) (hM : 0 ≤ M) (hT : 0 ≤ T) (hL : 0 < L) (ha₁ : a ≤ 1)
    (hσ : P.r/a ≤ 1) (hx : ‖x+L • y‖ ≤ X) (hu : ‖u‖ ≤ 1) :
    let s := P.r/(a*j)
    let v := signedFifthDirection j e u
    let f := realChartValue (S.signedProfile P.threshold_pos hj A e)
    let τ := C*s/(Real.sqrt A*j^2)
    s ≤ 1 → s*G*X ≤ t/2 → |unitWellCoeff (microProfile f x L) y u 0 4| ≤ T*τ^2 →
      |unitWellCoeff (realChartValue S.b) 0 v 0 5| ≤ W*s →
      |unitWellCoeff (realChartValue S.b) 0 v 0 5|+a*|unitWellCoeff (realChartValue S.b) 0 v 0 4|+(P.r/a)^2+a*P.r ≤
        (W+T*C^2+(24/t)^5*M*G^5*X+2*G)*s := by
  intro s v f τ hs hsep h₄ h₅
  have hr := P.threshold_pos
  have hs₀ : 0 ≤ s := div_nonneg hr.le (mul_nonneg ha.le hj.le)
  rw [unitWellCoeff_micro_fourth f x y u hL] at h₄
  have hh := sampled_weak_quartic_tolerance S hr hj hA hG ht hM (x+L • y) u hx hu hsep
  have he : A*j^4*(T*τ^2)=T*C^2*s^2 := by
    dsimp only [τ]
    field_simp
    rw [Real.sq_sqrt hA.le]
    <;> ring
  have hq := (mul_le_of_le_one_left (abs_nonneg (unitWellCoeff (realChartValue S.b) 0 v 0 4)) ha₁).trans hh
  have ht' := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ A*j^4)
  rw [he] at ht'
  have hs' : s^2 ≤ s := by rw [pow_two]; exact mul_le_of_le_one_left hs₀ hs
  have herr := physical_lower_errors hr ha ha₁ hj (by linarith only [hG,abs_nonneg e] : j ≤ G) hσ
  change _ ≤ 2*G*s at herr
  change a*|unitWellCoeff (realChartValue S.b) 0 v 0 4| ≤ A*j^4*|unitWellCoeff f (x+L • y) u 0 4|+_*s at hq
  linarith only [hq,h₅,ht',herr,mul_le_mul_of_nonneg_left hs' (mul_nonneg hT (sq_nonneg C))]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
