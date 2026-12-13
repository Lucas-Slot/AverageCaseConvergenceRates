import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ThinGradient
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ThinCoordinates

/-! The inverse along the reverse quartic deformation stays bounded and
Lipschitz in the thin-disk norm throughout the allowed parameter ball. -/

noncomputable section
open Set
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem ThinGradientBound.mono {r t e ε η} (h : ThinGradientBound r t e ε) (hle : ε ≤ η) :
    ThinGradientBound r t e η :=
  ⟨h.bulk.trans hle,h.horizontal.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)),
    h.horizontalNormal.trans (mul_le_mul_of_nonneg_right hle r.property.1),
    h.verticalNormal.trans (mul_le_mul_of_nonneg_right hle t.property.1),
    h.vertical.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))⟩

theorem thin_gradient_along {r t : DiskCompression} (hr : 0 < (r:ℝ)) (ht : 0 < (t:ℝ))
    {C ε η : ℝ} (hC : 0 < C) (hη : 0 ≤ η) {P H : WienerPair}
    (hP : ThinGradientBound r t P ε) (hH : ThinGradientBound r t H η)
    (hs : 16*C*(ε+η) ≤ 1) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) {D : BidiskWiener}
    (hD : thinSize r t D ≤ 1/256) :
    ThinGradientBound r t (gradientAlong C P H u D) (1/(10*C)) := by
  apply ((hP.add ((thin_low_gradient_bound r t hr ht D).smul C⁻¹)).add (hH.smul (1-u))).mono
  rw [abs_of_nonneg (inv_nonneg.mpr hC.le),abs_of_nonneg (sub_nonneg.mpr hu.2)]
  apply (le_div_iff₀ (by positivity : 0 < 10*C)).mpr
  have H' := mul_le_of_le_one_left hη (by linarith [hu.1] : 1-u ≤ 1)
  have he : (ε+C⁻¹*(8*thinSize r t D)+(1-u)*η)*(10*C)=
      10*C*ε+80*thinSize r t D+10*C*((1-u)*η) := by field_simp; ring
  rw [he]
  nlinarith only [hs,hD,mul_le_mul_of_nonneg_left H' hC.le]

theorem thin_gradient_along_sub {r t : DiskCompression} (hr : 0 < (r:ℝ)) (ht : 0 < (t:ℝ))
    {C η : ℝ} (hC : 0 < C) (P : WienerPair) {H : WienerPair} (hH : ThinGradientBound r t H η)
    (u v : ℝ) (D E : BidiskWiener) :
    ThinGradientBound r t (gradientAlong C P H u D-gradientAlong C P H v E)
      (C⁻¹*8*thinSize r t (D-E)+|u-v| *η) := by
  have he : gradientAlong C P H u D-gradientAlong C P H v E=C⁻¹ • lowGradient (D-E)+(v-u) • H := by
    simp only [gradientAlong,map_sub,smul_sub,sub_smul]
    abel
  rw [he]
  simpa only [abs_of_nonneg (inv_nonneg.mpr hC.le),abs_sub_comm v u,mul_assoc] using
    (((thin_low_gradient_bound r t hr ht (D-E)).smul C⁻¹).add (hH.smul (v-u)))

theorem thin_divided_tail {r t : DiskCompression} (hr : 0 < (r:ℝ)) (ht : 0 < (t:ℝ))
    {C ε η : ℝ} (hC : 0 < C) (hη : 0 ≤ η) {U V} (h : ThinInverseBounds r t C U V)
    {P H : WienerPair} (hP : ThinGradientBound r t P ε) (hH : ThinGradientBound r t H η)
    (hs : 16*C*(ε+η) ≤ 1) (tail : BidiskWiener) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    {D E : BidiskWiener} (hD : thinSize r t D ≤ 1/256) (hE : thinSize r t E ≤ 1/256) :
    let F := dividedTail U V C P H tail
    thinSize r t (F u D) ≤ 2*thinSize r t tail ∧ thinSize r t (F u D-F v E) ≤
      (20*C*thinSize r t tail)*(C⁻¹*8*thinSize r t (D-E)+|u-v| *η) := by
  intro F
  let G (u : ℝ) (D : BidiskWiener) := wienerGradientChange U V (gradientAlong C P H u D)
  let J := neumannResolvent (G u D)
  let L := neumannResolvent (G v E)
  have hh : 5*C*(1/(10*C)) ≤ 1/2 := by field_simp; linarith
  obtain ⟨_,hJ,hbJ⟩ := h.resolvent hr ht hC.le (by positivity) (thin_gradient_along hr ht hC hη hP hH hs hu hD) hh
  obtain ⟨hL,_,hbL⟩ := h.resolvent hr ht hC.le (by positivity) (thin_gradient_along hr ht hC hη hP hH hs hv hE) hh
  refine ⟨hbJ tail,?_⟩
  let δ := C⁻¹*8*thinSize r t (D-E)+|u-v| *η
  have hsize (X : BidiskWiener) : 0 ≤ thinSize r t X := (norm_nonneg _).trans (thinSize_controls r t hr ht X).1
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity [hsize (D-E)]
  have he : J-L=J*(G v E-G u D)*L := by
    change J*(1+G u D)=1 at hJ
    change (1+G v E)*L=1 at hL
    rw [show G v E-G u D=(1+G v E)-(1+G u D) by abel,mul_sub,sub_mul,mul_assoc,hL,hJ,mul_one,one_mul]
  have hdiff : G v E-G u D=wienerGradientChange U V (gradientAlong C P H v E-gradientAlong C P H u D) :=
    (wienerGradientChange_sub ..).symm
  have hgs : thinSize r t (E-D)=thinSize r t (D-E) := by
    unfold thinSize
    simp only [map_sub,norm_sub_rev E D,norm_sub_rev (wienerThin true r E) (wienerThin true r D),
      norm_sub_rev (wienerThin false t E) (wienerThin false t D)]
  have hg : ThinGradientBound r t (gradientAlong C P H v E-gradientAlong C P H u D) δ := by
    simpa only [δ,hgs,abs_sub_comm v u] using thin_gradient_along_sub hr ht hC P hH v u E D
  let Y := L tail
  have HY := thin_gradient_change r t hr ht U V hC.le hδ _ hg Y (h.x Y) (h.y Y) (h.horizontal Y) (h.vertical Y)
  change thinSize r t ((J-L) tail) ≤ _
  rw [he,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hdiff]
  apply (hbJ _).trans
  calc _ ≤ 2*((5*C*δ)*(2*thinSize r t tail)) := mul_le_mul_of_nonneg_left
          (HY.trans (mul_le_mul_of_nonneg_left (hbL tail) (by positivity))) (by norm_num)
       _ = _ := by dsimp only [δ]; ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
