import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticNormalTaylorModel
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticFailedCenteredCoarseChart
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFactorRescaling

/-! Sharp radial scale on a measured angular parent. The normalization of the
quartic amplitude is undone in both the certificate height and the growth test. -/

noncomputable section

open Set Metric Complex
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def TaylorParent.scaleAmplitude {n : ℕ} (P : TaylorParent n) (u : ℝ) (hu : 0 ≤ u) : TaylorParent n where
  f z := (u:ℂ)*P.f z
  L := P.L
  K := u*P.K
  radius_pos := P.radius_pos
  bound_nonneg := mul_nonneg hu P.bound_nonneg
  family := by
    refine ⟨fun z hz ↦ analyticAt_const.mul (P.family.analytic z hz),?_,?_⟩
    · intro z hz
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hu]
      exact (mul_le_mul_of_nonneg_left (P.family.bound z hz) hu).trans_eq (mul_assoc ..).symm
    · intro y hy
      exact mul_nonneg (Complex.nonneg_iff.mpr ⟨hu,rfl⟩) (P.family.nonnegative y hy)

theorem TaylorParent.restore_amplitude {n : ℕ} (P : TaylorParent n) {γ b h K : ℝ} (hγ : 0 < γ) {m : ℕ}
    (Hs : LocalSquareFactors (P.scaleAmplitude γ⁻¹ (inv_nonneg.mpr hγ.le)).f b h K m) :
    LocalSquareFactors P.f b (γ*h) (γ*K) m := by
  have H := Hs.rescale_amplitude (f:=P.f) (a:=1) zero_lt_one hγ.le (fun x _ ↦ by
    simp only [one_smul,TaylorParent.scaleAmplitude,Complex.ofReal_inv,←mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast hγ.ne' : (γ:ℂ) ≠ 0),one_mul])
  simpa only [one_mul] using H

private theorem scale_growth {f : TiltPlane → ℝ} {S : Set TiltPlane} {κ u : ℝ}
    (hκ : 0 ≤ κ) (hu : 1 ≤ u) (H : HasQuadraticGrowth f S κ 0) :
    HasQuadraticGrowth (fun v ↦ u*f v) S κ 0 := by
  obtain ⟨x,hx,H⟩ := H
  refine ⟨x,hx,?_⟩
  intro y hy
  have h := H y hy
  simp [tiltedObjective] at h ⊢
  exact (le_mul_of_one_le_left (mul_nonneg hκ (sq_nonneg _)) hu).trans
    ((mul_le_mul_of_nonneg_left h (zero_le_one.trans hu)).trans_eq (mul_sub ..))

theorem elliptic_angular_parent_radial {D b : ℝ} (hD : 1 ≤ D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ K ≥ B, ∃ ε : ℝ, 0 < ε ∧
      ∀ {f x w τ A} (J : EllipticAngularParent f x w D τ A), 0 < τ → τ ≤ ε →
      1/8 ≤ w 0 → w 0 ≤ 1 → (¬∃ m ≤ 37, LocalSquareFactors J.parent.f b 0 K m) →
      let h := ellipticMeasuredHarmonics J.series w
      let a := ellipticMeasuredRadialParameter w
      ∃ (bin : EllipticRadialBin) (ρ : ℝ), 0 < ρ ∧ ρ ≤ 1/2 ∧ τ ≤ B*ρ^2 ∧ ρ^5 ≤ B*τ ∧
        (match bin with | .small => ρ = Real.sqrt τ | .positive => 0 < a ∧ ρ = Real.sqrt a) ∧
        ∀ U : ℝ, ρ ≤ U → U ≤ 2*ρ → K*τ*U^3 ≤ 1 ∧ bin.admissible K τ U ∧
          bin.centeredBounds K τ U a (h 0) (h 1) (h 2) (h 3) ∧
          (∃ h ∈ Set.Icc 0 (K*τ*U^5), ∃ m ≤ 37, LocalSquareFactors J.parent.f b h K m) ∧
          ¬HasQuadraticGrowth (fun v ↦ (J.parent.f (realSlice (WithLp.ofLp v))).re)
            (tiltSamplingDisk (K*U)) (K*τ*U^3) 0 := by
  let E := 16*D
  have hDE : D ≤ E := by dsimp [E]; linarith only [hD]
  have hE := hD.trans hDE
  obtain ⟨B,hB,H⟩ := elliptic_failed_centered_chart_of_coarse_jets (b:=b) hE
  refine ⟨B,hB,?_⟩
  intro K hBK
  obtain ⟨ε,hε,Hscale⟩ := H K hBK
  refine ⟨ε,hε,?_⟩
  intro f x w τ A J hτ hτε hγ₁ hγ₂ hfail h a
  let γ := w 0
  have hγ : 0 < γ := by dsimp [γ]; linarith only [hγ₁]
  have hi : γ⁻¹ ≤ 8 := by rw [inv_eq_one_div,div_le_iff₀ hγ]; dsimp [γ]; linarith only [hγ₁]
  have hilo : 1 ≤ γ⁻¹ := by rw [inv_eq_one_div,le_div_iff₀ hγ,one_mul]; exact hγ₂
  let N := J.parent.scaleAmplitude γ⁻¹ (inv_nonneg.mpr hγ.le)
  let q := ((γ⁻¹:ℝ):ℂ) • J.series
  have hq : HasFPowerSeriesAt N.f q 0 := J.expansion.const_smul (c:=((γ⁻¹:ℝ):ℂ))
  have h8 : 8*D ≤ E := by dsimp only [E]; linarith only [hD]
  have hK := zero_lt_one.trans_le (hB.trans hBK)
  have hcap : γ*K ≤ K := mul_le_of_le_one_left hK.le hγ₂
  have hrad : 1/(N.L:ℝ)^2 ≤ E*τ^2 := J.radius.trans (mul_le_mul_of_nonneg_right hDE (sq_nonneg _))
  have htail : 2*N.K/(N.L:ℝ)^2 ≤ E*τ^2 := by
    change 2*(γ⁻¹*J.parent.K)/(J.parent.L:ℝ)^2 ≤ _
    rw [show 2*(γ⁻¹*J.parent.K)/(J.parent.L:ℝ)^2 = γ⁻¹*(2*J.parent.K/(J.parent.L:ℝ)^2) by ring]
    have hnon := J.parent.bound_nonneg
    exact (mul_le_mul hi J.tail (div_nonneg (by positivity) (sq_nonneg _)) (by norm_num)).trans
      ((mul_assoc ..).symm.le.trans (mul_le_mul_of_nonneg_right h8 (sq_nonneg _)))
  have hdir (y : Fin 2 → ℝ) (k : ℕ) {u : ℝ} (hu : |directionalCoeff J.series (realSlice y) k| ≤ u) :
      |directionalCoeff q (realSlice y) k| ≤ 8*u := by
    rw [elliptic_scaled_direction,abs_mul,abs_of_nonneg (inv_nonneg.mpr hγ.le)]
    exact mul_le_mul hi hu (abs_nonneg _) (by norm_num)
  have Hrad := Hscale N hq hτ hτε hrad htail
    (fun i y hy ↦ (hdir y i (J.low i (by omega) y hy)).trans h8)
    (fun y hy ↦ (hdir y 5 (J.fifth y hy)).trans ((mul_assoc ..).symm.le.trans
      (mul_le_mul_of_nonneg_right h8 hτ.le))) (γ⁻¹*(J.parent.f 0).re-a^2) a (h 0) (h 1) (h 2) 0 (h 3)
    (J.harmonic_bounds hγ₁ 0) (J.harmonic_bounds hγ₁ 1) (J.harmonic_bounds hγ₁ 2)
    (by rw [norm_zero]; exact mul_nonneg (zero_le_one.trans hE) (sq_nonneg _))
    (J.harmonic_bounds hγ₁ 3) (J.centered_model hγ.ne')
  obtain ⟨bin,ρ,hρ,hρ₁,hτρ,hρτ,hbin,hwin⟩ := Hrad (fun ⟨m,hm,hs⟩ ↦
    hfail ⟨m,hm,(by simpa only [mul_zero] using (J.parent.restore_amplitude hγ hs).mono le_rfl hcap)⟩)
  refine ⟨bin,ρ,hρ,hρ₁,hτρ,hρτ,hbin,?_⟩
  intro U hρU hUρ
  obtain ⟨hsmall,hadm,hbound,⟨η,hη,m,hm,hs⟩,hg⟩ := hwin U hρU hUρ
  refine ⟨hsmall,hadm,hbound,⟨γ*η,⟨mul_nonneg hγ.le hη.1,(mul_le_of_le_one_left hη.1 hγ₂).trans hη.2⟩,
    m,hm,(J.parent.restore_amplitude hγ hs).mono le_rfl hcap⟩,?_⟩
  intro hyes
  have hU := hρ.trans_le hρU
  have HH := scale_growth (by positivity : 0 ≤ K*τ*U^3) hilo hyes
  apply hg
  convert HH using 1
  funext v
  change (((γ⁻¹:ℝ):ℂ)*_).re=_
  simp [Complex.mul_re]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
