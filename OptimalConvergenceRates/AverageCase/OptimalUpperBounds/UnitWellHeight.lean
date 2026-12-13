import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexTransverseWeightedHeight
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WellHermiteRows

/-! The height in the unit critical direction. Normalizing the two axes
makes the unused Hessian coordinate and its offset depend only on the
chosen critical direction and on the measured higher Taylor rows. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def unitWellCoeff (f : (Fin 2 → ℝ) → ℝ) (x u : Fin 2 → ℝ) (i j : ℕ) :=
  vertexJets f u (vertexNormal u) (i+j) x ⟨i,by omega⟩

theorem unit_well_coeff {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} {κ : ℝ} (w : VertexWellDirection f x κ)
    (i j : ℕ) :
    unitWellCoeff f x (wellAxis w.e w.s) i j=((Real.sqrt (1+w.s^2))⁻¹)^(i+j)*w.coeff i j := by
  let a := (Real.sqrt (1+w.s^2))⁻¹
  have hn : vertexNormal (wellAxis w.e w.s)=a • vertexWellNormal w.e w.s := by
    funext l; fin_cases l
    · change -(a*(w.e 1+w.s*w.e 0))=a*(-w.e 1-w.s*w.e 0)
      ring
    · change a*(w.e 0+w.s*(-w.e 1))=a*(w.e 0-w.s*w.e 1)
      ring
  change vertexJets f (a • vertexWellAxis w.e w.s) (vertexNormal (wellAxis w.e w.s)) (i+j) x _=_
  rw [hn,vertexJets_dilate]
  rfl

theorem vertex_line_mass_contraction {b c : ℕ → ℕ → ℝ} (h : ∀ i j, |b i j| ≤ |c i j|) :
    vertexLineJetMass b ≤ vertexLineJetMass c := by
  have hs (i j : ℕ) := pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
  simp only [sq_abs] at hs
  unfold vertexLineJetMass
  linarith only [hs 1 1,hs 1 0,h 0 0,h 0 1,h 0 3,h 0 5,h 0 2]

theorem vertex_unit_well (P : TaylorParent 2) {x : Fin 2 → ℝ} {κ : ℝ} (hx : ‖x‖ < (P.L : ℝ))
    (hκ : 0 < κ) (w : VertexWellDirection (realChartValue P.f) x κ) :
    let u := wellAxis w.e w.s
    ∃ b : VertexWellDirection (realChartValue P.f) x (κ/4),
      b.e=u ∧ b.s=0 ∧ b.coeff=unitWellCoeff (realChartValue P.f) x u ∧ |b.depth| ≤ |w.depth| ∧
        vertexLineJetMass b.coeff ≤ vertexLineJetMass w.coeff := by
  intro u
  let f := realChartValue P.f
  let a := (Real.sqrt (1+w.s^2))⁻¹
  let c := unitWellCoeff f x u
  have hcrit := vertex_well_critical_axis P hx w.e w.s hκ.le w.mixed_cubic w.stationary w.curvature
  have he (i j : ℕ) : c i j=a^(i+j)*w.coeff i j := unit_well_coeff w i j
  have hmix : w.coeff 1 2=0 := hcrit.mixed_cubic
  have hslope : w.coeff 1 3=0 := hcrit.stationary
  have hdepth : w.coeff 0 4=w.depth := hcrit.depth
  have hcurv : κ ≤ 2*w.coeff 2 2-4*w.depth := hcrit.curvature
  have ht : 1 ≤ 1+w.s^2 := le_add_of_nonneg_right (sq_nonneg _)
  have ht₀ := zero_lt_one.trans_le ht
  have hs := pow_le_pow_left₀ (abs_nonneg _) w.slope_bound 2
  rw [sq_abs,one_pow] at hs
  have ht₂ : 1+w.s^2 ≤ 2 := by linarith only [hs]
  have hsqrt := Real.one_le_sqrt.mpr ht
  have ha : 0 < a := inv_pos.mpr (zero_lt_one.trans_le hsqrt)
  have ha₁ : a ≤ 1 := inv_le_one_of_one_le₀ hsqrt
  have hfour : 1/4 ≤ a^4 := by
    change 1/4 ≤ ((Real.sqrt (1+w.s^2))⁻¹)^4
    rw [inv_pow,show Real.sqrt (1+w.s^2)^4=(Real.sqrt (1+w.s^2)^2)^2 by ring,Real.sq_sqrt ht₀.le,
      inv_eq_one_div,div_le_div_iff₀ (by norm_num) (sq_pos_of_pos ht₀)]
    nlinarith only [pow_le_pow_left₀ ht₀.le ht₂ 2]
  have hmono (i j : ℕ) : |c i j| ≤ |w.coeff i j| := by
    rw [he,abs_mul,abs_of_nonneg (pow_nonneg ha.le _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ha.le ha₁)
  have hc : κ/4 ≤ 2*c 2 2-4*c 0 4 := by
    rw [he,he,hdepth]
    norm_num only [Nat.reduceAdd]
    nlinarith only [mul_le_mul_of_nonneg_right hfour hκ.le,mul_le_mul_of_nonneg_left hcurv (pow_nonneg ha.le 4)]
  have hm : c 1 2=0 := by rw [he,hmix,mul_zero]
  have hs' : c 1 3=0 := by rw [he,hslope,mul_zero]
  let b : VertexWellDirection f x (κ/4) := {
    e := u
    s := 0
    unit := wellAxis_unit w.unit w.s
    slope_bound := by norm_num
    mixed_cubic := by simpa [c,unitWellCoeff,mixedCubicAtSlope,mixedCubicTilt] using hm
    stationary := by simpa [c,unitWellCoeff,angularQuarticSlope] using hs'
    curvature := by simpa [c,unitWellCoeff,angularQuarticCurvature] using hc }
  have hb : b.coeff=c := by
    funext i j
    change vertexLineCoeff f x u 0 i j=c i j
    simp only [vertexLineCoeff,zero_smul,add_zero,sub_zero,c,unitWellCoeff]
  have hbd : b.depth=c 0 4 := by
    change binaryQuarticValue (vertexJets f u (vertexNormal u) 4 x) 1 0=_
    simp [binaryQuarticValue,c,unitWellCoeff]
  refine ⟨b,rfl,rfl,hb,?_,hb ▸ vertex_line_mass_contraction hmono⟩
  rw [hbd,←hdepth]
  exact hmono 0 4

theorem vertex_unit_transverse_weighted (P : TaylorParent 2) {x : Fin 2 → ℝ} {D B τ κ R X : ℝ}
    (hD : 1 ≤ D) (hB : 0 ≤ B) (hκ : 0 < κ) (hR : 0 ≤ R) (hX : 0 ≤ X) (hx : ‖x‖ ≤ X)
    (hcenter : 2*‖x‖ ≤ (P.L : ℝ)) (hτ : 0 < τ)
    (hε : τ ≤ transversePositiveLimit (2*8^6*D) (κ/4) (2*(R+X)))
    (hr : 1/(P.L : ℝ)^2 ≤ D*τ^2) (ht : P.K/(P.L : ℝ)^2 ≤ D*τ^2)
    (hd : ∀ k ≤ 4, ‖iteratedFDeriv ℝ k (realChartValue P.f) x‖ ≤ D)
    (h₅ : ‖iteratedFDeriv ℝ 5 (realChartValue P.f) x‖ ≤ D*τ)
    (w : VertexWellDirection (realChartValue P.f) x κ) (ha : |w.depth| ≤ B*τ^2)
    (hm : vertexLineJetMass w.coeff ≤ B*τ^2) :
    let E := 2*8^6*D
    let r := 2*(R+X)
    let T := transverseWorkingRadius E (κ/4) r
    let c := unitWellCoeff (realChartValue P.f) x (wellAxis w.e w.s)
    let v := vertexTransverseMinimum c T
    let Y := transverseWeightCost E (κ/4) r B
    chartCertificate P.f R (Y*τ^3/max τ |v|) Y 15 := by
  intro E r T c v Y
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  obtain ⟨b,_,_,hb,hba,hbm⟩ := vertex_unit_well P (by linarith only [hcenter,hL]) hκ w
  have H := vertex_shallow_transverse_weighted P hD hB (by positivity : 0 < κ/4) hR hX hx hcenter hτ hε hr ht
    hd h₅ b (hba.trans ha) (hbm.trans hm)
  rw [hb] at H
  exact H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
