import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HardAxisDivision
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnalyticHardSquares

/-! A parametric hard-fiber Morse certificate on the whole uniform polydisk. -/

noncomputable section
open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {n : ℕ}

theorem hardCoefficient_at_zero (f : E × (Fin n → ℂ) → ℂ) (i : Fin n) (x : E) :
    hardCoefficient f i (x,0)=deriv (fun t : ℂ ↦ f (x,Pi.single i t)) 0 := by
  have he (t : ℂ) : hardAxis i (0 : Fin n → ℂ) t=Pi.single i t := by
    funext j
    by_cases h : j=i
    · subst j; simp [hardAxis]
    · simp [hardAxis,Pi.single_apply,h,Ne.symm h]
  simpa only [hardCoefficient,Pi.zero_apply,axisSlope,dslope_same,Function.comp_apply,hardAxisInput,he]

theorem hard_quadratic_division {f : E × (Fin n → ℂ) → ℂ} {U X : Set E} {R M : ℝ}
    (H : HardDiskFamily f U X R M) (hR : 0 < R)
    (hstat : ∀ x ∈ U, ∀ i, deriv (fun t : ℂ ↦ f (x,Pi.single i t)) 0=0) :
    ∃ B : Fin n → Fin n → E × (Fin n → ℂ) → ℂ,
      (∀ i j, HardDiskFamily (B i j) U X R (4*M/R^2)) ∧ ∀ x ∈ U, ∀ v,
        f (x,v)-f (x,0)=∑ i, ∑ j, B i j (x,v)*v i*v j := by
  let A := hardCoefficient f
  let B (i : Fin n) := hardCoefficient (A i)
  refine ⟨B,fun i j ↦ ?_,?_⟩
  · have hh := ((H.coefficient hR i).coefficient hR j)
    convert hh using 1 <;> ring
  · intro x hx v
    rw [hardCoefficient_identity]
    apply sum_congr rfl
    intro i _
    have h := hardCoefficient_identity (A i) x v
    rw [show A i (x,0)=0 from (hardCoefficient_at_zero f i x).trans (hstat x hx i),sub_zero] at h
    change v i*A i (x,v)=_
    rw [h,mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp [B]
    ring

theorem hard_morse_squares {f : E × (Fin n → ℂ) → ℂ} (hn : 0 < n) {U X : Set E} {R M : ℝ}
    (hR : 0 < R) (hM : 4*M/R^2 ≤ 1/(2*(n:ℝ)))
    (H : HardDiskFamily (fun p ↦ f p-f (p.1,0)-∑ i, (p.2 i)^2) U X R M)
    (hstat : ∀ x ∈ U, ∀ i, deriv (fun t : ℂ ↦ f (x,Pi.single i t)-
      f (x,0)-∑ j, ((Pi.single i t : Fin n → ℂ) j)^2) 0=0) :
    ∃ p q : Fin n → Fin n → E × (Fin n → ℂ) → ℂ,
      (∀ i j, AnalyticOnNhd ℂ (p i j) (U ×ˢ ball 0 R) ∧ AnalyticOnNhd ℂ (q i j) (U ×ˢ ball 0 R)) ∧
      ∀ x ∈ U, ∀ v, ‖v‖ < R →
        (∑ i, ∑ j, ((p i j (x,v))^2+(q i j (x,v))^2))=f (x,v)-f (x,0) ∧
        (∀ i j, ‖p i j (x,v)‖^2 ≤ 2*R^2 ∧ ‖q i j (x,v)‖^2 ≤ 2*R^2) ∧
        (x ∈ X → (∀ i, (v i).im=0) → ∀ i j, (p i j (x,v)).im=0 ∧ (q i j (x,v)).im=0) := by
  obtain ⟨B,hB,he⟩ := hard_quadratic_division H hR hstat
  let A (i j : Fin n) (p : E × (Fin n → ℂ)) := B i j p+(if i=j then 1 else 0)
  let v (i : Fin n) (p : E × (Fin n → ℂ)) := p.2 i
  obtain ⟨p,q,ha,hq⟩ := analytic_hard_matrix_squares hn hR.le A v (U := U ×ˢ ball 0 R)
    (fun i j z hz ↦ ((hB i j).analytic z.1 hz.1 z.2 (mem_ball_zero_iff.mp hz.2)).add analyticAt_const)
    (fun i _ _ ↦ ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt _).comp analyticAt_snd)
    (fun i j z hz ↦ by
      simpa only [A,add_sub_cancel_right] using ((hB i j).bound z.1 hz.1 z.2 (mem_ball_zero_iff.mp hz.2)).trans hM)
    (fun i z hz ↦ (norm_le_pi_norm z.2 i).trans (mem_ball_zero_iff.mp hz.2).le)
  refine ⟨p,q,ha,?_⟩
  intro x hx w hw
  obtain ⟨hs,hb,hr⟩ := hq (x,w) ⟨hx,mem_ball_zero_iff.mpr hw⟩
  refine ⟨hs.trans ?_,hb,?_⟩
  · have h := he x hx w
    simp only [Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      sum_const_zero,sub_self,sub_zero] at h
    simp only [A,v,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,mem_univ,
      ite_true]
    linear_combination (norm := (simp [sq] <;> ring)) -h
  · intro hX hw'
    apply hr _ hw'
    intro i j
    simp only [A,add_im,(hB i j).real x hx hX w hw hw',zero_add]
    split_ifs <;> simp

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
