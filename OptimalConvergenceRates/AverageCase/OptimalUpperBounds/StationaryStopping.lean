import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ReductionTransport

/-! Dimension induction for the physical stopping procedure. The choice of
all cap, amplitude and curvature constants precedes the choice of objective
and resolution. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem stationary_stopping (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ c B : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ B ∧ ∀ P : StoppingInput (n+1), P.K = K →
      (∃ m ≤ n+2, LocalSquareFactors P.f (c*P.r) 0 B m) ∨
      ∃ (k : ℕ) (T : StoppingInput k), ReachesStoppedResidual c B P T := by
  induction n generalizing K with
  | zero =>
    refine ⟨1,max 1 K,zero_lt_one,le_rfl,le_max_left ..,?_⟩
    intro P h
    refine Or.inl ⟨2,le_rfl,(disk_family_factors P.radius_pos P.family).mono
      (by simpa only [one_mul] using P.threshold_le) ?_⟩
    rw [h]
    exact (mul_le_of_le_one_right hK (pow_le_one₀ P.L.coe_nonneg P.radius_le)).trans (le_max_right ..)
  | succ n ih =>
    let A := max 1 (8*max 1 K)
    let M := 81*(4*A^4+2*K)+164*K
    have hA : 1 ≤ A := le_max_left ..
    have hM : 0 ≤ M := by dsimp [M]; positivity
    obtain ⟨α,R,ρ,m,hα,hα₁,hρ,hρR,hR₁,hm,H⟩ := uniform_stopping_step (n+1) hK
    let J := M/(ρ/2)^4
    have hJ : 0 ≤ J := by dsimp [J]; positivity
    obtain ⟨γ,B',hγ,hγ₁,hB',IH⟩ := ih hJ
    let c₀ := min ρ m
    have hc₀ : 0 < c₀ := lt_min hρ hm
    let c := min (min γ c₀) (min (α/2) (linkRadiusFraction c₀ (n+1)*γ))
    have hc : 0 < c := by
      exact lt_min (lt_min hγ hc₀) (lt_min (by positivity) (mul_pos (linkRadiusFraction_pos hc₀ _) hγ))
    have hcγ : c ≤ γ := (min_le_left .. : c ≤ min γ c₀).trans (min_le_left ..)
    have hcc : c ≤ c₀ := (min_le_left .. : c ≤ min γ c₀).trans (min_le_right ..)
    have hcα : c ≤ α/2 := (min_le_right .. : c ≤ min (α/2) _).trans (min_le_left ..)
    have hcℓ : c ≤ linkRadiusFraction c₀ (n+1)*γ := (min_le_right .. : c ≤ min (α/2) _).trans (min_le_right ..)
    let B := max (max A (2*M)) B'
    have hAB : A ≤ B := (le_max_left .. : A ≤ max A (2*M)).trans (le_max_left ..)
    have hMB : 2*M ≤ B := (le_max_right .. : 2*M ≤ max A (2*M)).trans (le_max_left ..)
    have hB : B' ≤ B := le_max_right ..
    refine ⟨c,B,hc,hcγ.trans hγ₁,hA.trans hAB,?_⟩
    intro P hPK
    have hf : StoppingFamily (n+1+1) P.f P.L K := hPK ▸ P.family
    obtain ⟨p,hp⟩ := P.family.analytic 0 (mem_closedBall_self P.L.coe_nonneg)
    rcases H P.f P.radius_pos P.threshold_pos hf p hp with hstop | ⟨S,hrs,hSL,hs⟩
    · refine Or.inr ⟨_,P,.stop P (by omega) ⟨p,hp,?_⟩⟩
      intro i v hv
      apply (hstop i v hv).trans
      exact pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hA) P.threshold_pos.le)
        (mul_le_mul_of_nonneg_right hAB P.threshold_pos.le) _
    have hS := P.threshold_pos.trans_le hrs
    have hS₁ : S ≤ 1 := by linarith [P.radius_le]
    rcases hs with ⟨u,hu⟩ | ⟨Q,a,ha,⟨D⟩⟩
    · refine Or.inl ⟨1,by omega,(positive_physical_factors hf hS
        (by linarith [P.L.coe_nonneg]) hα (by linarith) u hu).mono ?_ ?_⟩
      · calc _ ≤ (α/2)*P.r := mul_le_mul_of_nonneg_right hcα P.threshold_pos.le
             _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hrs (by positivity)
      · exact (mul_le_of_le_one_left hM (pow_le_one₀ hS.le hS₁)).trans (by linarith)
    let T : StoppingInput (n+1) := {
      f := physicalResidual D.residual S
      L := ⟨S*(ρ/2),by positivity⟩
      K := J
      r := (ρ/4)*P.r
      threshold_pos := mul_pos (by positivity) P.threshold_pos
      threshold_le := by
        change ρ/4*P.r ≤ S*(ρ/2)/2
        calc _ ≤ (ρ/4)*S := mul_le_mul_of_nonneg_left hrs (by positivity)
             _ = _ := by ring
      radius_le := by
        change S*(ρ/2) ≤ 1
        exact (mul_le_of_le_one_right hS.le (by linarith)).trans hS₁
      bound_nonneg := hJ
      family := physicalResidual_family D hS hρ }
    let l : ReductionLink P T := ⟨S,R,ρ,M,a,Q,D,hrs,hSL,hρR,hR₁,rfl,rfl,rfl,rfl⟩
    have hl : l.controlled c₀ M := ⟨min_le_left ..,(min_le_right .. : c₀ ≤ m).trans ha,le_rfl⟩
    rcases IH T rfl with ⟨k,hk,hf'⟩ | ⟨k,T',tail⟩
    · refine Or.inl ⟨k+1,by omega,(l.lift hl hc₀ hM hγ hγ₁ hf').mono
        (mul_le_mul_of_nonneg_right hcℓ P.threshold_pos.le) (max_le hMB hB)⟩
    · exact Or.inr ⟨k,T',.step l ⟨hcc.trans hl.1,hcc.trans hl.2.1,(by change M ≤ B; linarith)⟩ (tail.weaken hcγ hB (zero_le_one.trans hB'))⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
