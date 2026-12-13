import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticNormalRawRepairRows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellRecenter

/-! The radial scale selected in the quartic's normal frame gives a repair on the
original target and failed growth on the actual Euclidean sampling disk. -/

noncomputable section

open Set Metric Complex Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_angular_parent_physical_scale {D b R₀ : ℝ} (hD : 1 ≤ D) :
    ∃ C B : ℝ, 1 ≤ C ∧ C ≤ B ∧ ∀ K ≥ B, ∃ ε : ℝ, 0 < ε ∧
      ∀ {f x w τ A} (J : EllipticAngularParent f x w D τ A), 0 < τ → τ ≤ ε → ‖x‖ ≤ R₀ →
      1/8 ≤ w 0 → w 0 ≤ 1 → |w 1| ≤ 1 → 1/2 < w 2 → |w 2| ≤ 2 →
      (¬∃ m ≤ 37, LocalSquareFactors f b 0 K m) →
      let h := ellipticMeasuredHarmonics J.series w
      let a := ellipticMeasuredRadialParameter w
      ∃ (bin : EllipticRadialBin) (ρ : ℝ), 0 < ρ ∧ ρ ≤ 1/2 ∧ τ ≤ C*ρ^2 ∧ ρ^5 ≤ C*τ ∧
        (match bin with | .small => ρ = Real.sqrt τ | .positive => 0 < a ∧ ρ = Real.sqrt a) ∧
        ∀ U : ℝ, ρ ≤ U → U ≤ 2*ρ → K*τ*U^3 ≤ 1 ∧ bin.admissible K τ U ∧
          bin.centeredBounds C τ U a (h 0) (h 1) (h 2) (h 3) ∧
          (∃ h ∈ Set.Icc 0 (K*τ*U^5), ∃ m ≤ 37, LocalSquareFactors f b h K m) ∧
          ¬HasQuadraticGrowth (fun v ↦ realChartValue f (x+WithLp.ofLp v))
            (tiltSamplingDisk (K*U)) (K*τ*U^3) 0 := by
  let t := b+R₀
  obtain ⟨C,hC,H⟩ := elliptic_angular_parent_radial (b:=2*t) hD
  obtain ⟨ε₁,hε₁,chooseScale⟩ := H C le_rfl
  let E := max (2*8^6*D) (1024*C^2)
  have he : 2*8^6*D ≤ E := le_max_left ..
  have hD₁ : D ≤ E := (by linarith only [hD] : D ≤ 2*8^6*D).trans he
  have hD₂ : 32*D ≤ E := (by linarith only [hD] : 32*D ≤ 2*8^6*D).trans he
  have hE := hD.trans hD₁
  have hE' : 1 ≤ 32*C := by linarith
  obtain ⟨J₀,_,repair⟩ := elliptic_radial_scale_repair (T:=t) (by norm_num : 0 < (1/20736:ℝ)) hE hE'
  have ht := le_max_left 1 t
  obtain ⟨ε₂,hε₂,Hlength⟩ := elliptic_small_parent_scale (zero_le_one.trans hE) zero_lt_one
    zero_lt_one (by linarith only [ht] : 0 < 64*max 1 t)
  let B := max C J₀
  refine ⟨C,B,hC,le_max_left ..,?_⟩
  intro K hBK
  have hCK := (le_max_left C J₀).trans hBK
  have hK := zero_lt_one.trans_le (hC.trans hCK)
  obtain ⟨ε₃,hε₃,Hrepair⟩ := repair K ((le_max_right ..).trans hBK)
  let ε := min ε₁ (min ε₂ (min ε₃ (min 1 (min (1/(32*D)) (1/K)))))
  have hD₀ := zero_lt_one.trans_le hD
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ (lt_min hε₃ (lt_min zero_lt_one (lt_min (by positivity) (by positivity)))))
  refine ⟨ε,hε,?_⟩
  intro f x w τ A J hτ hτε hx hγ hγ' hs hd hdb hfail h a
  have h₂ := hτε.trans (min_le_right ..)
  have h₃ := h₂.trans (min_le_right ..)
  have h₄ := h₃.trans (min_le_right ..)
  have h₅ := h₄.trans (min_le_right ..)
  have hτ₁ := h₄.trans (min_le_left ..)
  have hτD := (le_div_iff₀ (by positivity : 0 < 32*D)).mp (h₅.trans (min_le_left ..))
  have hτK := (le_div_iff₀ hK).mp (h₅.trans (min_le_right ..))
  have hd₀ : w 2 ≠ 0 := by linarith
  have hfail' : ¬∃ m ≤ 37, LocalSquareFactors J.parent.f (2*t) 0 C m := by
    rintro ⟨m,hm,hF⟩
    rw [J.represents] at hF
    exact hfail ⟨m,hm,(elliptic_normal_frame_coverage hs hdb hd₀ (by dsimp only [t]; linarith only [hx]) hF).mono le_rfl hCK⟩
  obtain ⟨bin,ρ,hρ,hρ₁,hτρ,hρτ,hbin,hwin⟩ := chooseScale J hτ (hτε.trans (min_le_left ..)) hγ hγ' hfail'
  have hρunit : ρ ≤ 1 := hρ₁.trans (by norm_num)
  have hbase := (hwin ρ le_rfl (by linarith only [hρ])).2.2.1
  have hquarter : ‖h 3‖ ≤ 1/2 := (J.harmonic_bounds hγ 3).trans (by linarith only [hτD])
  obtain ⟨V,hV,hp,hr,htail,hval,hfive⟩ := J.raw_parent hD hτ hs hdb hd₀
  have hL : 0 < (V.L:ℝ) := V.radius_pos
  have hlen := (Hlength hτ (h₂.trans (min_le_left ..)) (le_rfl : (0:ℝ) ≤ 0)
    (by simpa only [zero_pow (by decide : 5≠0),one_mul] using hτ.le) hL
    (hr.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _)))).2
  have htrans {m : ℕ} {η : ℝ} (Hf : LocalSquareFactors V.f t η K m) : LocalSquareFactors f b η K m := by
    have heq : V.f=f ∘ vertexFrameChart x ![1,0] ![0,1] := hV.trans (by funext z; rw [Function.comp_apply,elliptic_standard_chart])
    rw [heq] at Hf
    exact elliptic_shift_coverage (by dsimp only [t]; linarith only [hx]) Hf
  refine ⟨bin,ρ,hρ,hρ₁,hτρ,hρτ,hbin,?_⟩
  intro U hρU hUρ
  have hU := hρ.trans_le hρU
  have hU₁ : U ≤ 1 := by linarith only [hUρ,hρ₁]
  obtain ⟨_,hadm,hbound,_⟩ := hwin U hρU hUρ
  obtain ⟨hrow,hpos⟩ := J.raw_repair_rows hC hτ.le hτ₁ hρ hρunit hρU hτρ hs hdb hd hγ hγ' bin hquarter hbase
  have hτU : τ ≤ (32*C)*U^2 := hτρ.trans (mul_le_mul (by linarith only [hC])
    (pow_le_pow_left₀ hρ.le hρU 2) (sq_nonneg _) (by positivity))
  have hUτ : U^5 ≤ (32*C)*τ := by nlinarith only [pow_le_pow_left₀ hU.le hUρ 5,hρτ]
  have hτsq : τ^2 ≤ τ := by nlinarith only [mul_le_of_le_one_right hτ.le hτ₁]
  obtain ⟨height,exactOnGrowth⟩ := Hrepair V hp (by linarith only [hlen]) hτ hU (h₃.trans (min_le_left ..))
    hτU hUτ (hval.trans hD₁) (fun j hj y hy ↦ (hrow j hj y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg hU.le _))) hpos
    (fun y hy ↦ (hfive y hy).trans (mul_le_mul_of_nonneg_right hD₂ hτ.le))
    (htail.trans (mul_le_mul he hτsq (sq_nonneg _) (zero_le_one.trans hE)))
  have hadm' : bin.admissible K τ U := by
    cases bin with
    | positive => trivial
    | small => exact ⟨hadm.1,hadm.2.trans (mul_le_mul_of_nonneg_right hCK hτ.le)⟩
  obtain ⟨η,hη,m,hm,hcert⟩ := height
  refine ⟨(mul_le_of_le_one_right (mul_nonneg hK.le hτ.le) (pow_le_one₀ hU.le hU₁)).trans (by linarith only [hτK]),
    hadm',hbound,⟨η,hη,m,hm,htrans hcert⟩,?_⟩
  intro hyes
  apply hfail
  have hreal (v : TiltPlane) : (V.f (realSlice (WithLp.ofLp v))).re=realChartValue f (x+WithLp.ofLp v) := by
    have hsum : realSlice x+realSlice (WithLp.ofLp v)=realSlice (x+WithLp.ofLp v) := by
      ext1 i; simp [realSlice]
    rw [hV]; exact congrArg (fun z ↦ (f z).re) hsum
  obtain ⟨m',hm',hc'⟩ := exactOnGrowth (by simpa only [hreal] using hyes)
  exact ⟨m',hm',htrans hc'⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
