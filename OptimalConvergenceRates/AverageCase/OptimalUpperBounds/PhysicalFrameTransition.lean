import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalSlotUnit
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledHardEstimates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealPolydiskIdentity

/-! A change of sampled hard metric on a common Taylor fiber. After the exact
soft tilt has been inverted, the charts still evaluate the same physical
objective at linearly corresponding points on a uniform complex disk. -/

noncomputable section
open Set Metric Complex
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def blockTransition {k : ℕ} (s : ℝ) (U : ChartFrame k) :
    ((Fin 2 → ℂ) × (Fin k → ℂ)) →L[ℂ] ((Fin 2 → ℂ) × (Fin k → ℂ)) :=
  ((s:ℂ) • ContinuousLinearMap.fst ℂ _ _).prod ((complexFrame U).comp (ContinuousLinearMap.snd ℂ _ _))

theorem blockTransition_real {k : ℕ} (s : ℝ) (U : ChartFrame k) (v : Fin 2 → ℝ) (w : Fin k → ℝ) :
    blockTransition s U (realSlice v,realSlice w) = (realSlice (s • v),realSlice (U w)) := by
  apply Prod.ext
  · ext1 j
    simp [blockTransition,realSlice,smul_eq_mul]
  · exact complexFrame_real U w

theorem blockTransition_bound {k : ℕ} {s D : ℝ} (hs : 0 ≤ s) (hD : 0 ≤ D) (hsD : s ≤ D)
    (U : ChartFrame k) (hU : ∀ w, ‖U w‖ ≤ D*‖w‖) (v : (Fin 2 → ℂ) × (Fin k → ℂ)) :
    ‖blockTransition s U v‖ ≤ (1+(k:ℝ))*D*‖v‖ := by
  have he (i j) : |U (Pi.single j 1) i| ≤ D := by
    have H := hU (Pi.single j (1:ℝ))
    rw [Pi.norm_single,norm_one,mul_one] at H
    exact (norm_le_pi_norm _ i).trans H
  change max ‖(s:ℂ) • v.1‖ ‖complexFrame U v.2‖ ≤ _
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hs]
  apply max_le
  · exact mul_le_mul (hsD.trans (by nlinarith [mul_nonneg (Nat.cast_nonneg k (α := ℝ)) hD]))
      (norm_fst_le v) (norm_nonneg _) (by positivity)
  · apply (complexFrame_bound U he hD v.2).trans
    exact mul_le_mul (by nlinarith) (norm_snd_le v) (norm_nonneg _) (by positivity)

theorem real_frame_transition_value {h d : ℕ} (hd : 1 ≤ 2*d) {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
    {F G : Form ((3+h)+1) (2*d)} {P P' : StoppingInput (3+h)} {a b δ c B R t H J M Q V D : ℝ}
    {ha : 0 < a} {hb : 0 < b} {hδ : 0 < δ}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    (S' : SampledPlanarResidual G p U P' b δ hb hδ c B R t H J M Q V)
    (hD : 0 ≤ D) (hab : a/b ≤ D) (hT : ∀ w, ‖hardBlockChange S.N S'.N w‖ ≤ D*‖w‖)
    (x : Fin 2 → ℝ) (w : Fin (1+h) → ℝ) :
    let v := (realSlice x,realSlice w)
    let L := blockTransition (a/b) (hardBlockChange S.N S'.N)
    let m' : ℝ := 2/(δ^2*b^4)
    ‖v‖ < R → D*‖v‖ < R → 8*D*‖v‖ ≤ R →
      S'.normalizedObjective (L v) = (m':ℂ)*(S.exactProjectiveValue G v-(spherePolyMin G.toMvPolynomial : ℂ)) := by
  intro v L m' hv hsize hsize'
  let z := realSlice (packFlagReal x w)
  have he : ‖v‖ = max ‖x‖ ‖w‖ := by simp [v,Prod.norm_def,norm_realSlice_eq]
  rw [he] at hv hsize hsize'
  obtain ⟨hn,hinv,hr,_⟩ := S.inverse z (mem_ball_zero_iff.mpr ((packFlagReal_norm x w).trans_lt hv))
  obtain ⟨y,hy,hy'⟩ := frozen_block_inverse hd p U ha hb hδ hD S.N S'.N hab hT x w S.I S'.I hsize hsize'
    (hr (fun _ ↦ rfl)) (by simpa only [z,packFlagReal_norm] using hn) hinv
    (fun z hz ↦ (S'.inverse z hz).2.2.2)
  let E := coordinateFlagFrame (sampledBlockFrame a δ ha.ne' hδ.ne' S.N)
  have hval := sampled_exact_objective_real p U E S.I m' G v (packFlagReal y w) (by
    simpa only [v,packFlagReal,packFlagProduct_real] using hy)
  change S'.normalizedObjective (blockTransition _ _ (realSlice x,realSlice w)) = sampledExactObjective p U E S.I m' G v
  rw [hval,blockTransition_real,SampledPlanarResidual.normalizedObjective,packFlagProduct_real]
  change S'.f ((packFlagProduct h).symm (S'.I (realSlice (packFlagReal ((a/b) • x) (hardBlockChange S.N S'.N w))))) = _
  rw [hy']
  change S'.f ((packFlagProduct h).symm (realSlice (reindexFlag h _))) = _
  rw [←packFlagProduct_real,ContinuousLinearEquiv.symm_apply_apply,S'.physical_value]
  change _ = ((_ * (affineProjectiveValue G (p+U (physicalBlockPoint ha.ne' hδ.ne' S.N y w)) - _) : ℝ) : ℂ)
  rw [physicalBlockPoint_change ha.ne' hb.ne' hδ.ne' S.N S'.N]

theorem complex_frame_transition_value (h d : ℕ) (hd : 1 ≤ d) {c δ R t M L D : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hM : 0 ≤ M) (hD : 1 ≤ D) :
    ∃ r : ℝ, 0 < r ∧ ∀ {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}, ‖frameParameters p U‖ ≤ L →
      ∀ {F G : Form ((3+h)+1) (2*d)} {P P' : StoppingInput (3+h)} {a b B H J Q V : ℝ}
        (ha : 0 < a) (hb : 0 < b), a ≤ 1 →
        ∀ (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
          (S' : SampledPlanarResidual G p U P' b δ hb hδ c B R t H J M Q V),
          a/b ≤ D → (∀ w, ‖hardBlockChange S.N S'.N w‖ ≤ D*‖w‖) →
          let L' := blockTransition (a/b) (hardBlockChange S.N S'.N)
          let m' : ℝ := 2/(δ^2*b^4)
          ∀ v ∈ ball 0 r, ‖L' v‖ < min R (t/8) ∧ S'.normalizedObjective (L' v) =
            (m':ℂ)*(S.exactProjectiveValue G v-(spherePolyMin G.toMvPolynomial : ℂ)) := by
  obtain ⟨r₀,_,hr₀,_,H⟩ := physical_slot_unit (c := c) (L := L) h d 0 hd (Nat.zero_le _) hδ hR
  let C := (1+((1+h : ℕ) : ℝ))*D
  let b₀ := min R (t/8)
  have hb₀ : 0 < b₀ := lt_min hR (by positivity)
  have hD₀ := zero_lt_one.trans_le hD
  have hDC : D ≤ C := by dsimp [C]; nlinarith [mul_nonneg (Nat.cast_nonneg (1+h) (α := ℝ)) hD₀.le]
  have hC := hD₀.trans_le hDC
  let r := min r₀ (b₀/(16*C))
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hbR : b₀ ≤ R := min_le_left ..
  have hsmall : r*(16*C) ≤ b₀ := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨r,hr,?_⟩
  intro p U hp F G P P' a b B H₀ J Q V ha hb ha₁ S S' hab hhard L' m'
  have test {v : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)} (hv : v ∈ ball 0 r) :
      ‖v‖ ≤ r₀ ∧ C*‖v‖ < b₀ ∧ ‖v‖ < R ∧ D*‖v‖ < R ∧ 8*D*‖v‖ ≤ R := by
    have hn := mem_ball_zero_iff.mp hv
    have h₁ := mul_le_mul_of_nonneg_right hDC (norm_nonneg v)
    have h₂ := mul_le_mul_of_nonneg_right hD (norm_nonneg v)
    have h₃ := mul_le_mul_of_nonneg_left hn.le hC.le
    refine ⟨hn.le.trans (min_le_left ..),?_,?_,?_,?_⟩ <;> nlinarith only [hsmall,h₃,h₁,h₂,hb₀,hbR]
  have ha' := (S'.hard_estimates hR ht hM).1
  have hL (v) (hv : v ∈ ball 0 r) : ‖L' v‖ < b₀ :=
    (blockTransition_bound (div_nonneg ha.le hb.le) hD₀.le hab _ hhard v).trans_lt (test hv).2.1
  have he : EqOn (fun v ↦ S'.normalizedObjective (L' v))
      (fun v ↦ (m':ℂ)*(S.exactProjectiveValue G v-(spherePolyMin G.toMvPolynomial : ℂ))) (ball 0 r) := by
    apply eqOn_product_of_real hr
    · intro v hv
      exact (ha' _ (mem_ball_zero_iff.mpr (hL v hv))).comp (f := L') (L'.analyticAt v)
    · intro v hv
      exact analyticAt_const.mul (((H hp ha ha₁ S v (test hv).1).1 G).sub analyticAt_const)
    · intro x w hx hw
      have hv : (realSlice x,realSlice w) ∈ ball 0 r := by
        simpa only [mem_ball_zero_iff,Prod.norm_def,norm_realSlice_eq,max_lt_iff] using And.intro hx hw
      obtain ⟨_,_,h₁,h₂,h₃⟩ := test hv
      exact real_frame_transition_value (by omega) S S' hD₀.le hab hhard x w h₁ h₂ h₃
  exact fun v hv ↦ ⟨hL v hv,he hv⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
