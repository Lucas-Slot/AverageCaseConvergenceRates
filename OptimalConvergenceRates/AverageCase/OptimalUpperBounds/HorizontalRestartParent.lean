import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShell
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedSlopeCoordinates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellMacroAmplitude

/-! The true restarted analytic objective on the disk of radius proportional to
the reciprocal of its fifth-order Taylor ratio. -/

noncomputable section

open Set Metric
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def complexMicroProfile (f : (Fin 2 → ℂ) → ℂ) (x : Fin 2 → ℝ) (ℓ : ℝ) :=
  normalizedResidual (fun z ↦ f (realSlice x + z)) ℓ

theorem realChartValue_complexMicroProfile (f : (Fin 2 → ℂ) → ℂ) (x : Fin 2 → ℝ) (ℓ : ℝ) :
    realChartValue (complexMicroProfile f x ℓ) = microProfile (realChartValue f) x ℓ := by
  funext y
  have he : realSlice (x+ℓ • y) = realSlice x + (ℓ : ℂ) • realSlice y := by
    funext i
    simp [realSlice,smul_eq_mul]
  simp only [complexMicroProfile,normalizedResidual,microProfile,realChartValue,he,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

private theorem micro_taylor_parent (P : TaylorParent 2) (x : Fin 2 → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hx : ‖x‖ ≤ (P.L : ℝ)/2) :
    ∃ V : TaylorParent 2, V.f = complexMicroProfile P.f x ℓ ∧
      (V.L : ℝ) = (P.L : ℝ)/(2*ℓ) ∧ V.K = 16*P.K := by
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  let R : NNReal := ⟨(P.L : ℝ)/(2*ℓ),by positivity⟩
  have hReq : (R : ℝ) = (P.L : ℝ)/(2*ℓ) := rfl
  have hR : 0 < (R : ℝ) := by rw [hReq]; positivity
  let φ (z : Fin 2 → ℂ) := realSlice x+(ℓ : ℂ) • z
  have hin (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ R) : ‖φ z‖ ≤ P.L := by
    apply (norm_add_le ..).trans
    rw [norm_realSlice_eq,norm_smul,Complex.norm_real,Real.norm_of_nonneg hℓ.le]
    have he : ℓ*(R : ℝ) = (P.L : ℝ)/2 := by rw [hReq]; field_simp
    linarith only [mul_le_mul_of_nonneg_left hz hℓ.le,he,hx]
  let g := complexMicroProfile P.f x ℓ
  have H : StoppingFamily 2 g R (16*P.K) := by
    constructor
    · intro z hz
      exact ((P.family.analytic _ (mem_closedBall_zero_iff.mpr (hin _ (mem_closedBall_zero_iff.mp hz)))).comp
        (f := φ) (by unfold φ; fun_prop)).const_smul (c := ((ℓ^4)⁻¹ : ℝ))
    · intro z hz
      change ‖((ℓ^4)⁻¹ : ℝ) • P.f (φ z)‖ ≤ _
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      apply (mul_le_mul_of_nonneg_left (P.family.bound _ (mem_closedBall_zero_iff.mpr
        (hin _ (mem_closedBall_zero_iff.mp hz)))) (by positivity : 0 ≤ (ℓ^4)⁻¹)).trans_eq
      rw [hReq]
      field_simp
      <;> ring
    · intro y hy
      have he : φ (realSlice y) = realSlice (x+ℓ • y) := by
        funext i
        simp [φ,realSlice,smul_eq_mul]
      have h := hin (realSlice y) ((norm_realSlice_le y).trans hy)
      rw [he,norm_realSlice_eq] at h
      change 0 ≤ ((ℓ^4)⁻¹ : ℝ) • P.f (φ (realSlice y))
      rw [he,Complex.real_smul]
      exact mul_nonneg (Complex.zero_le_real.mpr (by positivity)) (P.family.nonnegative _ h)
  exact ⟨⟨g,R,16*P.K,hR,by positivity [P.bound_nonneg],H⟩,rfl,rfl,rfl⟩

/-- All intermediate disks up to the reciprocal restart ratio have a uniform
quartic amplitude. The jets are those of the actual sampled real objective. -/
theorem horizontal_restart_family {D : ℝ} (hD : 1 ≤ D) :
    ∃ b K : ℝ, 0 < b ∧ 0 < K ∧ ∀ (P : TaylorParent 2) (x : Fin 2 → ℝ) {ℓ τ : ℝ},
      0 < ℓ → 0 < τ → ‖x‖ ≤ (P.L : ℝ)/2 →
      1/(P.L : ℝ)^2 ≤ D*τ^2 → P.K/(P.L : ℝ)^2 ≤ D*τ^2 →
      let f := microProfile (realChartValue P.f) x ℓ
      (∀ k ≤ 4, ‖iteratedFDeriv ℝ k f 0‖ ≤ D) → ‖iteratedFDeriv ℝ 5 f 0‖ ≤ D*(ℓ*τ) →
      ∀ R : NNReal, 1 ≤ (R : ℝ) → (R : ℝ)*(ℓ*τ) ≤ b →
        StoppingFamily 2 (complexMicroProfile P.f x ℓ) R K := by
  let d := Real.sqrt D+1
  let b := 1/(4*d)
  have hd : 1 ≤ d := by dsimp [d]; linarith [Real.sqrt_nonneg D]
  have hd₀ := zero_lt_one.trans_le hd
  have hD₀ := zero_lt_one.trans_le hD
  have hb : 0 < b := by dsimp [b]; positivity
  have hb₁ : b ≤ 1 := (div_le_one (by positivity : 0 < 4*d)).mpr (by linarith)
  refine ⟨b,3611*D,hb,by positivity,?_⟩
  intro P x ℓ τ hℓ hτ hx hrad htail f hlow hfifth R hR hRb
  obtain ⟨V,hV,hL,hK⟩ := micro_taylor_parent P x hℓ hx
  have hPL : 0 < (P.L : ℝ) := P.radius_pos
  have hVL : 0 < (V.L : ℝ) := V.radius_pos
  have hi : 1/(P.L : ℝ) ≤ Real.sqrt D*τ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rwa [div_pow,one_pow,mul_pow,Real.sq_sqrt hD₀.le]
  have hOne : 1 ≤ (d*τ)*(P.L : ℝ) :=
    (div_le_iff₀ hPL).mp (hi.trans (mul_le_mul_of_nonneg_right
      (show Real.sqrt D ≤ d by dsimp [d]; linarith) hτ.le))
  have hsize := (le_div_iff₀ (by positivity : 0 < 4*d)).mp hRb
  have hRbase : 4*(R : ℝ)*ℓ ≤ P.L := by
    apply le_of_mul_le_mul_right (a := d*τ) _ (mul_pos hd₀ hτ)
    nlinarith only [hsize,hOne]
  have hRL : (R : ℝ) ≤ (V.L : ℝ)/2 := by
    rw [hL, div_div, le_div_iff₀ (by positivity : 0 < 2*ℓ*2)]
    linarith only [hRbase]
  have hRatio : (ℓ*τ)*(R : ℝ) ≤ 1 := (mul_comm ..).le.trans (hRb.trans hb₁)
  have hTail' : V.K/(V.L : ℝ)^2 ≤ 64*D*(ℓ*τ)^2 := by
    rw [hL,hK]
    calc _ = (64*ℓ^2)*(P.K/(P.L : ℝ)^2) := by field_simp; ring
         _ ≤ (64*ℓ^2)*(D*τ^2) := mul_le_mul_of_nonneg_left htail (by positivity)
         _ = _ := by ring
  obtain ⟨p,hp⟩ := V.family.analytic 0 (mem_closedBall_self hVL.le)
  have hf : realChartValue V.f = f := by rw [hV,realChartValue_complexMicroProfile]
  have hjets (i : Fin 5) (v : Fin 2 → ℝ) (hv : ‖v‖ ≤ 1) :
      |directionalCoeff p (realSlice v) i| ≤ D :=
    (directional_jet_bound V hp i v hv).trans (hf.symm ▸ hlow i (by omega))
  have hj₅ (v : Fin 2 → ℝ) (hv : ‖v‖ ≤ 1) : |directionalCoeff p (realSlice v) 5| ≤ D*(ℓ*τ) :=
    (directional_jet_bound V hp 5 v hv).trans (hf.symm ▸ hfifth)
  rw [← hV]
  have hRV : (R : ℝ) ≤ V.L := hRL.trans (by linarith)
  refine ⟨V.family.analytic.mono (closedBall_subset_closedBall hRV),?_,
    fun y hy ↦ V.family.nonnegative y (hy.trans hRV)⟩
  intro z hz
  have H := elliptic_macro_amplitude V hp hR hRL hD₀.le (by positivity) hjets hj₅ z (mem_closedBall_zero_iff.mp hz)
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h₅ := mul_le_mul_of_nonneg_left hRatio (by positivity : 0 ≤ 1458*D)
  have ht := mul_le_mul_of_nonneg_right hTail' (by positivity : 0 ≤ 2*(R : ℝ)^2)
  have h₆ := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity : 0 ≤ ℓ*τ*(R : ℝ)) hRatio (n := 2)) (by positivity : 0 ≤ 128*D)
  have H₅ : 1458*(D*(ℓ*τ))*(R : ℝ) ≤ 1458*D := by
    simpa only [mul_assoc,mul_one] using h₅
  have H₆ : 2*V.K/(V.L : ℝ)^2*(R : ℝ)^2 ≤ 128*D := by
    calc _ = V.K/(V.L : ℝ)^2*(2*(R : ℝ)^2) := by ring
         _ ≤ _ := ht
         _ = 128*D*(ℓ*τ*(R : ℝ))^2 := by ring
         _ ≤ _ := by simpa only [mul_one] using h₆
  linarith only [H₅,H₆]

/-- The restarted sampled profile admits at most seven analytic squares on the
radius-eight disk after a shift proportional to the fine ratio `ℓ*τ`. -/
theorem horizontal_restart_elementary {D : ℝ} (hD : 1 ≤ D) :
    ∃ C V ε : ℝ, 0 < C ∧ 0 < V ∧ 0 < ε ∧ ∀ (P : TaylorParent 2) (x : Fin 2 → ℝ) {ℓ τ : ℝ},
      0 < ℓ → 0 < τ → ℓ*τ ≤ ε → ‖x‖ ≤ (P.L : ℝ)/2 →
      1/(P.L : ℝ)^2 ≤ D*τ^2 → P.K/(P.L : ℝ)^2 ≤ D*τ^2 →
      let f := microProfile (realChartValue P.f) x ℓ
      (∀ k ≤ 4, ‖iteratedFDeriv ℝ k f 0‖ ≤ D) → ‖iteratedFDeriv ℝ 5 f 0‖ ≤ D*(ℓ*τ) →
      ∃ k ≤ 7, LocalSquareFactors (complexMicroProfile P.f x ℓ) 8 (C*(ℓ*τ)) V k := by
  obtain ⟨b,K,hb,hK,H⟩ := horizontal_restart_family hD
  obtain ⟨A,V,hA,hV,Hshift⟩ := physical_planar_shift (Real.sqrt_nonneg K) (Real.sqrt_nonneg K)
  refine ⟨A*32^5/b,V*32^4,b/32,by positivity,by positivity,by positivity,?_⟩
  intro P x ℓ τ hℓ hτ hε hx hrad htail f hj h₅
  have ht := mul_pos hℓ hτ
  let R : NNReal := ⟨b/(ℓ*τ),by positivity⟩
  have hR : 32 ≤ (R : ℝ) := (le_div_iff₀ ht).mpr (by linarith only [hε])
  have he : (R : ℝ)*(ℓ*τ) = b := div_mul_cancel₀ _ ht.ne'
  have Hlarge := H P x hℓ hτ hx hrad htail hj h₅ R (by linarith) he.le
  have Hsmall := H P x hℓ hτ hx hrad htail hj h₅ 32 (by norm_num) (by change 32*(ℓ*τ) ≤ b; linarith only [hε])
  obtain ⟨k,u,hk,hu,hs⟩ := Hshift 32 R (by norm_num) hR _ Hlarge.analytic
    (by simpa only [Real.sq_sqrt hK.le] using Hlarge.bound) Hlarge.nonnegative (by
      intro y hy
      rw [Real.sq_sqrt hK.le]
      exact (Complex.re_le_norm _).trans (Hsmall.bound _ (mem_closedBall_zero_iff.mpr ((norm_realSlice_le y).trans hy))))
  have hheight : A*32^5/(R : ℝ) = A*32^5/b*(ℓ*τ) := by
    change A*32^5/(b/(ℓ*τ)) = _
    field_simp
    <;> ring
  exact ⟨k,hk,u,by simpa only [show (32 : ℝ)/4 = 8 by norm_num] using hu,
    by simpa only [hheight,show (32 : ℝ)/4 = 8 by norm_num] using hs⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
