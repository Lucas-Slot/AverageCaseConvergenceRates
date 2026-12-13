import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexTransverseTaylor

/-! The minimum of the retained quadratic on a fixed real square. Its
offset depends continuously on the cubic and quartic rows, and its
dependence on the unused Hessian entry has slope one. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexTransverseShape (a : Fin 5 → ℝ) (v : Fin 2 → ℝ) : ℝ :=
  a 0*v 0+a 1*v 1+a 2*(v 0)^2+a 3*v 0*v 1+a 4*(v 1)^2

def vertexTransverseOffset (R : ℝ) (a : Fin 5 → ℝ) : ℝ :=
  sInf (vertexTransverseShape a '' closedBall (0 : Fin 2 → ℝ) R)

theorem vertex_transverse_offset_continuous (R : ℝ) : Continuous (vertexTransverseOffset R) := by
  apply (isCompact_closedBall (0 : Fin 2 → ℝ) R).continuous_sInf (f := vertexTransverseShape)
  change Continuous (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ vertexTransverseShape p.1 p.2)
  unfold vertexTransverseShape
  fun_prop

def vertexTransverseRows (c : ℕ → ℕ → ℝ) : Fin 5 → ℝ := ![c 3 0,c 2 1,c 4 0,c 3 1,c 2 2]

def vertexTransverseMinimum (c : ℕ → ℕ → ℝ) (R : ℝ) : ℝ :=
  c 2 0+vertexTransverseOffset R (vertexTransverseRows c)

theorem vertex_transverse_minimum_translate {c d : ℕ → ℕ → ℝ} (R : ℝ)
    (h : vertexTransverseRows d=vertexTransverseRows c) :
    vertexTransverseMinimum d R=vertexTransverseMinimum c R+(d 2 0-c 2 0) := by
  unfold vertexTransverseMinimum
  rw [h]; ring

theorem vertex_transverse_minimum_attained (c : ℕ → ℕ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ v : Fin 2 → ℝ, ‖v‖ ≤ R ∧ vertexTransverseMinimum c R=vertexTransverseQuadratic c (v 0) (v 1) ∧
      ∀ z : Fin 2 → ℝ, ‖z‖ ≤ R → vertexTransverseMinimum c R ≤ vertexTransverseQuadratic c (z 0) (z 1) := by
  let a := vertexTransverseRows c
  have hc : Continuous (vertexTransverseShape a) := by unfold vertexTransverseShape; fun_prop
  have he (z : Fin 2 → ℝ) :
      vertexTransverseQuadratic c (z 0) (z 1)=c 2 0+vertexTransverseShape a z := by
    change _ = c 2 0+(c 3 0*z 0+c 2 1*z 1+c 4 0*(z 0)^2+c 3 1*z 0*z 1+c 2 2*(z 1)^2)
    unfold vertexTransverseQuadratic; ring
  obtain ⟨v,hv,heq,hle⟩ := (isCompact_closedBall (0 : Fin 2 → ℝ) R).exists_sInf_image_eq_and_le
    ⟨0,mem_closedBall_self hR⟩ hc.continuousOn
  have hm : vertexTransverseMinimum c R=c 2 0+vertexTransverseShape a v := congrArg (c 2 0+·) heq
  refine ⟨v,mem_closedBall_zero_iff.mp hv,hm.trans (he v).symm,?_⟩
  intro z hz
  rw [hm,he]
  exact add_le_add le_rfl (hle _ (mem_closedBall_zero_iff.mpr hz))

def vertexTransverseFloorCost (R D K : ℝ) :=
  let T := R+1
  4*D*T^3+D+6*K*T^5+8192*D*T^6+384*D^2*T^4

theorem vertex_transverse_minimum_floor (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {R D K τ : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hr : 1/(P.L : ℝ)^2 ≤ D*τ^2) (htail : P.K/(P.L : ℝ)^2 ≤ D*τ^2) :
    let c := vertexJetCoeff p
    (∀ i ≤ 5, |c 0 i| ≤ K*τ^2) → (∀ i < 4, |c (i+2) (3-i)| ≤ D*τ) →
    (∀ i j, i+j ≤ 4 → |c i j| ≤ D) → -(vertexTransverseFloorCost R D K)*τ ≤ vertexTransverseMinimum c R := by
  intro c hc hf hlow
  obtain ⟨v,hv,hvmin,_⟩ := vertex_transverse_minimum_attained c hR
  rw [hvmin]
  have hx : |v 0| ≤ R := (norm_le_pi_norm v 0).trans hv
  have hy : |v 1| ≤ R := (norm_le_pi_norm v 1).trans hv
  let T := R+1
  have hT : 1 ≤ T := by dsimp only [T]; linarith only [hR]
  have hT₀ := zero_lt_one.trans_le hT
  by_cases hTL : T/(P.L : ℝ) ≤ 1/8
  · have H := vertex_transverse_quadratic_floor P hp hR hTL hD hK hτ hτ₁ htail hc hf
      ((le_abs_self _).trans (hlow 4 0 (by decide))) _ _ hx hy
    change -(4*D*T^3+D+6*K*T^5+8192*D*T^6)*τ ≤ _ at H
    change -(4*D*T^3+D+6*K*T^5+8192*D*T^6+384*D^2*T^4)*τ ≤ _
    linarith only [H,show 0 ≤ 384*D^2*T^4*τ by positivity]
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  have hs : 1 ≤ 8*T/(P.L : ℝ) := calc
    (1 : ℝ) = 8*(1/8) := by norm_num
    _ ≤ 8*(T/(P.L : ℝ)) := mul_le_mul_of_nonneg_left (le_of_not_ge hTL) (by norm_num)
    _ = _ := by ring
  have hs₂ := pow_le_pow_left₀ zero_le_one hs 2
  rw [one_pow,div_pow] at hs₂
  have hτ₂ : τ^2 ≤ τ := by simpa only [sq,one_mul] using mul_le_mul_of_nonneg_right hτ₁ hτ.le
  have hone : 1 ≤ 64*T^2*D*τ := by
    calc 1 ≤ (8*T)^2/(P.L : ℝ)^2 := hs₂
         _ = (1/(P.L : ℝ)^2)*(64*T^2) := by ring
         _ ≤ (D*τ^2)*(64*T^2) := mul_le_mul_of_nonneg_right hr (by positivity)
         _ = (64*T^2*D)*τ^2 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hτ₂ (by positivity)
  have hb (i j : ℕ) (hij : i+j ≤ 4) (m : ℝ) (hm : |m| ≤ T^2) : |c i j*m| ≤ D*T^2 := by
    rw [abs_mul]
    exact mul_le_mul (hlow i j hij) hm (abs_nonneg _) hD
  have hT₂ : T ≤ T^2 := by rw [sq]; exact le_mul_of_one_le_right hT₀.le hT
  have hxT := hx.trans (by dsimp only [T]; linarith : R ≤ T)
  have hyT := hy.trans (by dsimp only [T]; linarith : R ≤ T)
  have hxx : |(v 0)^2| ≤ T^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hxT 2
  have hyy : |(v 1)^2| ≤ T^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hyT 2
  have hxy : |v 0*v 1| ≤ T^2 := by rw [abs_mul,sq]; exact mul_le_mul hxT hyT (abs_nonneg _) hT₀.le
  have H : -(6*D*T^2) ≤ vertexTransverseQuadratic c (v 0) (v 1) := by
    unfold vertexTransverseQuadratic
    linarith only [abs_le.mp (hb 2 0 (by decide) 1 (by simpa only [abs_one] using hT.trans hT₂)) |>.1,
      abs_le.mp (hb 3 0 (by decide) _ (hxT.trans hT₂)) |>.1,abs_le.mp (hb 2 1 (by decide) _ (hyT.trans hT₂)) |>.1,
      abs_le.mp (hb 4 0 (by decide) _ hxx) |>.1,abs_le.mp (hb 3 1 (by decide) _ hxy) |>.1,
      abs_le.mp (hb 2 2 (by decide) _ hyy) |>.1]
  change -(4*D*T^3+D+6*K*T^5+8192*D*T^6+384*D^2*T^4)*τ ≤ _
  nlinarith only [H,mul_le_mul_of_nonneg_left hone (by positivity : 0 ≤ 6*D*T^2),
    show 0 ≤ (4*D*T^3+D+6*K*T^5+8192*D*T^6)*τ by positivity]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
