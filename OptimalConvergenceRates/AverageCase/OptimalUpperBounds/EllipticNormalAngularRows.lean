import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellPerturbed

/-! The angular alternative directly in a quartic normal frame. The actual
cubic is harmonic, and the actual quartic consists of its radial part and a
fourth harmonic. Each harmonic coordinate then obeys the coarse Taylor width
on failure of an exact certificate on the prescribed target. -/

noncomputable section

open Set Metric Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_normal_parent_angular {P₀ D : ℝ} (hP : 1 ≤ P₀) (hD : 1 ≤ D) :
    ∃ η R L ε : ℝ, 0 < η ∧ P₀ ≤ R ∧ 0 < L ∧ 0 < ε ∧
      ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → ∀ {τ : ℝ}, 0 < τ → τ ≤ ε →
      1/(P.L:ℝ)^2 ≤ D*τ^2 → P.K/(P.L:ℝ)^2 ≤ D*τ^2 →
      (∀ k, ‖(realBinaryRow p 5).coeff k‖ ≤ D*τ) →
      (∀ k ≤ 4, ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) k| ≤ D) →
      (∀ k, ‖(realBinaryRow p 4 - roundQuarticRow).coeff k‖ ≤ η) →
      ∀ γ c₁ c₂ k₁ k₂ : ℝ, realBinaryRow p 3 = circleHarmonic 3 c₁ c₂ →
      realBinaryRow p 4 = C γ*(1+X^2)^2 + circleHarmonic 4 k₁ k₂ →
      let l := realBinaryRow p 1
      let q := realBinaryRow p 2
      (max |l.coeff 1| |l.coeff 0| ≤ L*τ ∧
        max |(q.coeff 2-q.coeff 0)/2| |q.coeff 1/2| ≤ L*τ ∧
        max |c₁| |c₂| ≤ L*τ ∧ max |k₁| |k₂| ≤ L*τ) ∨
        ∃ m ≤ 6, LocalSquareFactors P.f (P₀/4) 0 (R^4*(1296*(P.K+1))) m := by
  obtain ⟨B,hB,hcomp⟩ := harmonic_angular_comparable
  have hB₀ := zero_le_one.trans hB
  have hD₀ := zero_le_one.trans hD
  let K := 6*(1+2*B)
  have hK : 0 < K := by dsimp [K]; positivity
  let η := min (1/40) ((1/32)/(40*K))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨R,L,ε,hR,hL,hε,test⟩ := physical_elliptic_shell hP hB₀ hD (by positivity : 0 ≤ 3240*D)
    hD₀ (by norm_num : (0:ℝ)<1/8) (by norm_num)
  refine ⟨η,R,L,ε,hη,hR,hL,hε,?_⟩
  intro P p hp τ hτ hτε hr ht h₅ hjets hnear γ c₁ c₂ k₁ k₂ hc hk l q
  let w : Fin 4 → ℝ × ℝ := ![(l.coeff 1,l.coeff 0),((q.coeff 2-q.coeff 0)/2,q.coeff 1/2),(c₁,c₂),(k₁,k₂)]
  have he (i : Fin 4) : ellipticTaylorRows p i =
      ellipticAngularDerivative (i.val+1) (circleHarmonic (i.val+1) (w i).1 (w i).2) := by
    fin_cases i
    · change ellipticAngularDerivative 1 l = ellipticAngularDerivative 1 (circleHarmonic 1 (l.coeff 1) (l.coeff 0))
      congr 1
      have hd : l.natDegree ≤ 1 := binaryRow_degree _
      conv_lhs => rw [l.as_sum_range_C_mul_X_pow' (n:=2) (by omega)]
      simp [circleHarmonic,circleHarmonicPair,sum_range_succ,add_comm]
    · let A := (q.coeff 2-q.coeff 0)/2
      let B' := q.coeff 1/2
      let s := (q.coeff 2+q.coeff 0)/2
      have hd : q.natDegree ≤ 2 := binaryRow_degree _
      have hq : q = circleHarmonic 2 A B'+C s*(1+X^2) := by
        conv_lhs => rw [q.as_sum_range_C_mul_X_pow' (n:=3) (by omega)]
        apply Polynomial.funext
        intro z
        simp [circleHarmonic,circleHarmonicPair,A,B',s,sum_range_succ]
        ring
      change ellipticAngularDerivative 2 q = ellipticAngularDerivative 2 (circleHarmonic 2 A B')
      rw [hq,elliptic_angular_add,(elliptic_radial_angular s 0).1,add_zero]
    · exact congrArg (ellipticAngularDerivative 3) hc
    · change ellipticAngularDerivative 4 (realBinaryRow p 4)=ellipticAngularDerivative 4 (circleHarmonic 4 k₁ k₂)
      rw [hk,elliptic_angular_add,(elliptic_radial_angular 0 γ).2,zero_add]
  let s (i : Fin 4) := ‖circleEval (ellipticTaylorRows p i)‖
  by_cases hh : ∀ i, s i ≤ L*τ
  · have H (i : Fin 4) := (elliptic_harmonic_detects i.val (w i).1 (w i).2).trans
      ((congrArg (fun q ↦ ‖circleEval q‖) (he i).symm).le.trans (hh i))
    exact Or.inl ⟨H 0,H 1,H 2,H 3⟩
  right
  push Not at hh
  have Hq := round_taylor_fourth (p:=p) hη.le (min_le_left ..) hnear
  apply test P hp hτ hτε hr ht h₅ (fun i v hv ↦ (hjets _ (by omega) v hv).trans (le_self_pow₀ hD (by omega)))
    (fun v ↦ by linarith only [(Hq.1 v).1]) _ s (fun i ↦ ⟨norm_nonneg _,angular_jet_ceiling hD₀ i
      (hjets _ (by omega))⟩) (fun _ ↦ le_rfl) _ hh
  · have hsmall := (le_div_iff₀ (by positivity : 0 < 40*K)).mp (min_le_right (1/40:ℝ) ((1/32)/(40*K)))
    exact (mul_le_mul_of_nonneg_right Hq.2 hK.le).trans (by dsimp only [η,K] at *; linarith only [hsmall])
  · intro i k
    dsimp only [s]; rw [he i]
    exact hcomp i _ _ k

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
