import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellLaurentTail
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellLaurentBounds

/-! # The angular error budget for a Taylor parent on its actual radial bin -/

noncomputable section
open Set Metric Complex
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticTailConstant (D : ℝ) : ℝ := 4*D*(1458*12801^5+12801^6)/200^2

theorem elliptic_radial_tail_budget {K B τ R D v : ℝ} (hR : 0<R) (hR₁ : R≤1)
    (hτ : 0≤τ) (hτ₁ : τ≤1) (hD : 0≤D) (hv : 0≤v) (hvR : v≤R)
    (hB : 0≤B) (hBτ : B≤D*τ) (hK : 0≤K) (hKτ : K≤D*τ^2) :
    4*(1458*B*(v+64*(200*R))^5+K*(v+64*(200*R))^6)/(200*R)^2 ≤ ellipticTailConstant D*τ*R^3 := by
  have hv' : v+64*(200*R) ≤ 12801*R := by linarith only [hvR]
  have hτR : τ*R≤1 := mul_le_one₀ hτ₁ hR.le hR₁
  apply (div_le_iff₀ (by positivity)).mpr
  calc _ ≤ 4*(1458*(D*τ)*(12801*R)^5+(D*τ^2)*(12801*R)^6) := by gcongr
       _ = 4*D*τ*R^5*(1458*12801^5+12801^6*(τ*R)) := by ring
       _ ≤ 4*D*τ*R^5*(1458*12801^5+12801^6*1) := by gcongr
       _ = ellipticTailConstant D*τ*R^3*(200*R)^2 := by dsimp [ellipticTailConstant]; ring

def ellipticParentChordError (P : TaylorParent 2) (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    (c T k v : ℂ) (z : ℂ × ℂ) : ℂ :=
  ellipticLaurentChordError c T k v z.1 z.2+
    ellipticParentLaurentTail P p v (z.1,ellipticLaurentShift v z.1+z.2)

def ellipticChordAnnulus := {w : ℂ | w≠0 ∧ ‖w‖<64 ∧ ‖w⁻¹‖<64}

theorem elliptic_chord_annulus_open : IsOpen ellipticChordAnnulus := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  obtain ⟨hn,hw,hi⟩ := hw
  have H₁ : {w : ℂ | w≠0} ∈ 𝓝 w := isOpen_ne.mem_nhds hn
  have H₂ : {w : ℂ | ‖w‖<64} ∈ 𝓝 w := (isOpen_lt continuous_norm continuous_const).mem_nhds hw
  have H₃ : {w : ℂ | ‖w⁻¹‖<64} ∈ 𝓝 w := (continuousAt_inv₀ hn).norm.eventually_lt continuousAt_const hi
  exact Filter.inter_mem H₁ (Filter.inter_mem H₂ H₃)

theorem elliptic_parent_laurent_error (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    (c T k v : ℂ) {R τ D : ℝ} (hR : 0<R) (hR₁ : R≤1) (hτ : 0≤τ) (hτ₁ : τ≤1)
    (hD : 0≤D) (hv : ‖v‖≤R) (hc : ‖c‖≤D*τ) (hT : ‖T‖≤D*τ) (hk : ‖k‖≤D*τ)
    (hL : ‖v‖+64*(200*R)≤(P.L:ℝ)/2) (hK : 2*P.K/(P.L:ℝ)^2≤D*τ^2)
    (h₅ : ∀ x : Fin 2 → ℝ, ‖x‖≤1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ) :
    let E := ellipticParentChordError P p c T k v
    let C := 305*10^12*D+ellipticTailConstant D
    (∀ w ∈ ellipticChordAnnulus, ∀ q ∈ closedBall (0:ℂ) (16*R),
      AnalyticAt ℂ E (w,q) ∧ ‖E (w,q)‖≤C*τ*R) ∧
    ∀ w ∈ ellipticChordAnnulus, ‖E (w,0)‖≤C*τ*R^2 := by
  intro E C
  have ht := (elliptic_parent_laurent_tail P hp v (by positivity : 0<200*R) hL (mul_nonneg hD hτ) h₅).2
  have hK₀ : 0≤2*P.K/(P.L:ℝ)^2 := by positivity [P.bound_nonneg]
  have htailbound := elliptic_radial_tail_budget hR hR₁ hτ hτ₁ hD (norm_nonneg v) hv (mul_nonneg hD hτ)
    le_rfl hK₀ hK
  have hN : 0≤ellipticTailConstant D := by dsimp [ellipticTailConstant]; positivity
  have H (w : ℂ) (hw : w∈ellipticChordAnnulus) (q : ℂ) (hq : ‖q‖≤16*R) :
      AnalyticAt ℂ E (w,q) ∧ ‖E (w,q)‖ ≤ 10^12*(D*τ)*(‖q‖+(R+‖q‖)^2)+ellipticTailConstant D*τ*R^3 := by
    obtain ⟨hn,hw,hi⟩ := hw
    have H₀ : ‖ellipticLaurentShift v w‖ ≤ 128*R := by
      simp only [ellipticLaurentShift,norm_neg]
      apply (norm_add_le ..).trans
      simp only [norm_mul,Complex.norm_conj]
      calc _ ≤ R*64+R*64 := add_le_add (mul_le_mul hv hi.le (norm_nonneg _) hR.le)
               (mul_le_mul hv hw.le (norm_nonneg _) hR.le)
           _ = _ := by ring
    have hs : ‖ellipticLaurentShift v w+q‖ < 200*R := (norm_add_le ..).trans_lt (by linarith only [H₀,hq,hR])
    obtain ⟨ha,hb⟩ := ht w hn hw hi _ (mem_ball_zero_iff.mpr hs)
    have hcomp := ha.comp (f:=fun z : ℂ × ℂ ↦ (z.1,ellipticLaurentShift v z.1+z.2))
      (analyticAt_fst.prod (show AnalyticAt ℂ (fun z : ℂ × ℂ ↦ ellipticLaurentShift v z.1+z.2) (w,q) from
        ((elliptic_laurent_shift_analytic v hn).comp (f:=fun z : ℂ × ℂ ↦ z.1)
          (analyticAt_fst (p:=(w,q)))).add analyticAt_snd))
    refine ⟨(elliptic_laurent_chord_analytic c T k v hn).add hcomp,(norm_add_le ..).trans ?_⟩
    exact add_le_add (elliptic_laurent_chord_bound c T k v w q (mul_nonneg hD hτ) hc hT hk hv hw.le hi.le)
      (hb.trans htailbound)
  have h₃ : R^3≤R^2 := by simpa [pow_succ] using mul_le_of_le_one_right (sq_nonneg R) hR₁
  have h₂ : R^2≤R := by simpa [pow_two] using mul_le_of_le_one_right hR.le hR₁
  constructor
  · intro w hw q hq
    have hq' := mem_closedBall_zero_iff.mp hq
    obtain ⟨ha,hb⟩ := H w hw q hq'
    refine ⟨ha,hb.trans ?_⟩
    have hs : R+‖q‖≤17*R := by linarith only [hq']
    have hh : ‖q‖+(R+‖q‖)^2 ≤ 305*R := by
      have hh := pow_le_pow_left₀ (add_nonneg hR.le (norm_nonneg q)) hs 2
      nlinarith only [hh,hq',h₂]
    dsimp only [C]
    nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0≤10^12*(D*τ)),
      mul_le_mul_of_nonneg_left (h₃.trans h₂) (mul_nonneg hN hτ)]
  · intro w hw
    have hh := (H w hw 0 (by rw [norm_zero]; positivity)).2
    simp only [norm_zero,add_zero,zero_add] at hh
    dsimp only [C]
    nlinarith only [hh,mul_le_mul_of_nonneg_left h₃ (mul_nonneg hN hτ),
      mul_nonneg (mul_nonneg hD hτ) (sq_nonneg R)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
