import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TiltedVertexFrame

/-! A disk in the two oblique well directions covers the physical cap once
its radius absorbs the inverse determinant and the translation. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_oblique_coverage {f : (Fin 2 → ℂ) → ℂ} (x u v : Fin 2 → ℝ) {κ R S η B : ℝ} {m : ℕ}
    (hκ : 0 < κ) (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) (hd : κ ≤ |vertexDet u v|)
    (hR : 0 ≤ R) (hcov : 4*(R+‖x‖) ≤ κ*S)
    (H : chartCertificate (f ∘ vertexFrameChart x u v) S η B m) : chartCertificate f R η B m := by
  let d := vertexDet u v
  have hd' : d ≠ 0 := abs_pos.mp (hκ.trans_le hd)
  let a := fun z : Fin 2 → ℂ ↦ ((v 1 : ℂ)*z 0-(v 0 : ℂ)*z 1)/(d : ℂ)
  let b := fun z : Fin 2 → ℂ ↦ ((u 0 : ℂ)*z 1-(u 1 : ℂ)*z 0)/(d : ℂ)
  let φ (z : Fin 2 → ℂ) : Fin 2 → ℂ := ![a (z-realSlice x),b (z-realSlice x)]
  obtain ⟨η',k,hη,hη',hk,hs⟩ := H
  refine ⟨η',k,hη,hη',hk,hs.pullback φ ?_ ?_ ?_⟩
  · intro z _
    apply analyticAt_pi_iff.mpr
    intro i
    have hz : AnalyticAt ℂ (fun w : Fin 2 → ℂ ↦ w-realSlice x) z := analyticAt_id.sub analyticAt_const
    have ha (j : Fin 2) := ((ContinuousLinearMap.proj j : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt _).comp hz
    fin_cases i
    · exact ((analyticAt_const.mul (ha 0)).sub (analyticAt_const.mul (ha 1))).div_const
    · exact ((analyticAt_const.mul (ha 1)).sub (analyticAt_const.mul (ha 0))).div_const
  · intro z hz
    let w := z-realSlice x
    have hw : ‖w‖ ≤ R+‖x‖ := by
      have hh := norm_sub_le z (realSlice x); rw [norm_realSlice_eq] at hh
      exact hh.trans (add_le_add hz le_rfl)
    have hS : 0 ≤ S := nonneg_of_mul_nonneg_right
      ((by positivity : 0 ≤ 4*(R+‖x‖)).trans hcov) hκ
    have hel (y : Fin 2 → ℝ) (hy : ‖y‖ ≤ 2) (i j : Fin 2) : ‖(y i : ℂ)*w j‖ ≤ 2*(R+‖x‖) := by
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul ((norm_le_pi_norm y i).trans hy) ((norm_le_pi_norm w j).trans hw)
        (norm_nonneg _) (by norm_num)
    have H' (y : Fin 2 → ℝ) (hy : ‖y‖ ≤ 2) (i j : Fin 2) :
        ‖((y i : ℂ)*w j-(y j : ℂ)*w i)/(d : ℂ)‖ ≤ S := by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,div_le_iff₀ (abs_pos.mpr hd')]
      apply (norm_sub_le ..).trans
      have hh := add_le_add (hel y hy i j) (hel y hy j i)
      nlinarith only [hh,hcov,mul_le_mul_of_nonneg_right hd hS]
    apply (pi_norm_le_iff_of_nonneg hS).mpr
    intro i; fin_cases i
    · exact H' v hv 1 0
    · exact H' u hu 0 1
  · intro y _
    let z := y-x
    let X := (v 1*z 0-v 0*z 1)/d
    let Y := (u 0*z 1-u 1*z 0)/d
    let w : Fin 2 → ℝ := ![X,Y]
    have hreal : φ (realSlice y)=realSlice w := by
      funext i; fin_cases i <;> simp [φ,a,b,X,Y,z,realSlice,w]
    refine ⟨w,hreal,?_⟩
    change f (realSlice y)=f (vertexFrameChart x u v (realSlice w))
    rw [vertexFrameChart_real]
    apply congrArg (fun z ↦ f (realSlice z))
    change y=x+X • u+Y • v
    have hh : X • u+Y • v=z := by
      funext i
      fin_cases i
      · change (v 1*z 0-v 0*z 1)/d*u 0+(u 0*z 1-u 1*z 0)/d*v 0=z 0
        field_simp [hd'] <;> dsimp only [d,vertexDet] <;> ring
      · change (v 1*z 0-v 0*z 1)/d*u 1+(u 0*z 1-u 1*z 0)/d*v 1=z 1
        field_simp [hd'] <;> dsimp only [d,vertexDet] <;> ring
    rw [add_assoc,hh]
    dsimp only [z]; abel

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
