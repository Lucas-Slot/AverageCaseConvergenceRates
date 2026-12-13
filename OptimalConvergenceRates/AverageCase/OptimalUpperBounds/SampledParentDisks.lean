import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ParentDisplacements
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ParentFiberEstimates

/-! Uniform analytic parent coordinates for a sampled translation and the
two sampled soft columns. The hard coordinates of the resulting soft disk
have a quadratic displacement at the target scale. -/

noncomputable section
open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def rectangularFrame {n k : ℕ} (a : Fin n → Fin k → ℝ) : (Fin k → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ ∑ j : Fin k, (a i j:ℂ) • ContinuousLinearMap.proj j

theorem rectangularFrame_bound {n k : ℕ} (a : Fin n → Fin k → ℝ) (i : Fin n) (v : Fin k → ℂ)
    {A : ℝ} (hA : 0 ≤ A) (ha : ∀ j, |a i j| ≤ A) :
    ‖rectangularFrame a v i‖ ≤ (k:ℝ)*A*‖v‖ := by
  change ‖(∑ j : Fin k, (a i j:ℂ) • (ContinuousLinearMap.proj j : (Fin k → ℂ) →L[ℂ] ℂ)) v‖ ≤ _
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _j : Fin k, A*‖v‖ := sum_le_sum (fun j _ ↦ by
         rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
         exact mul_le_mul (ha j) (norm_le_pi_norm v j) (norm_nonneg _) hA)
       _ = _ := by simp; ring

theorem sampled_parent_disks {n : ℕ} {P : StoppingInput n} {T : StoppingInput 2}
    {x : Fin n → ℝ} {W : RealFrame n} {c L A r s δ : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ 1) (hδ : 0 < δ)
    (H : StoppedFlagAt P x W L A r s) (h : HardBlockAt P T x W c)
    (v : Fin n → ℝ) (K : Fin n → Fin 2 → ℝ)
    (hv : ∀ i, |v i| ≤ r ∧ stopWeight r s i*|v i| ≤ r^2)
    (hK : ∀ i j, |K i j| ≤ 1 ∧ stopWeight r s i*|K i j| ≤ r) :
    let a : ℝ := T.L
    let d := parentWidth a (fun i ↦ frameJet P x W (secondAxes i i))
    let σ := r/a
    let o := realSlice (fun i ↦ (v i/d i)/δ)
    let S := rectangularFrame (fun i j ↦ a*K i j/d i)
    let D := 2+δ⁻¹+2*Real.sqrt A*(1+δ⁻¹)
    σ ≤ 1 →
      (∀ u : Fin 2 → ℂ, ‖o+S u‖ ≤ D*(σ+‖u‖)) ∧
      (∀ (u : Fin 2 → ℂ) (i : Fin n), 2 ≤ i.val → ‖(o+S u) i‖ ≤ D*(σ+‖u‖)^2) ∧ ‖S‖ ≤ D := by
  intro a d σ o S D hσ'
  have ha : 0 < a := T.radius_pos
  have hσ : 0 ≤ σ := div_nonneg hr ha.le
  have hδ' := inv_pos.mpr hδ
  have hd := parent_sampling_displacements hc hA hr hrs hs zero_le_one H h
  have hroot := Real.sqrt_nonneg A
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsoft (i : Fin n) (hi : i.val < 2) : d i=a := if_pos hi
  have hcol (i : Fin n) (j : Fin 2) (hi : 2 ≤ i.val) : |a*K i j/d i| ≤ Real.sqrt A*σ := by
    simpa only [one_mul,mul_one] using hd.2.2 i (K i j) hi (by simpa only [one_mul] using (hK i j).2)
  have hz (i : Fin n) (hi : 2 ≤ i.val) : ‖o i‖ ≤ (Real.sqrt A*σ^2)*δ⁻¹ := by
    change ‖(((v i/d i/δ:ℝ):ℂ))‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hδ,div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ hδ'.le
    simpa only [mul_one,one_mul] using hd.2.1 i (v i) hi (by simpa only [one_mul] using (hv i).2)
  have hc' (i : Fin n) (j : Fin 2) : |a*K i j/d i| ≤ 1+Real.sqrt A := by
    by_cases hi : i.val < 2
    · rw [hsoft i hi, mul_div_cancel_left₀ _ ha.ne']
      linarith only [(hK i j).1,hroot]
    · linarith only [hcol i j (by omega),mul_le_of_le_one_right hroot hσ']
  have hS (u : Fin 2 → ℂ) (i : Fin n) : ‖S u i‖ ≤ 2*(1+Real.sqrt A)*‖u‖ := by
    simpa only [Nat.cast_ofNat] using rectangularFrame_bound _ i u (by positivity) (hc' i)
  have hS' : 2*(1+Real.sqrt A) ≤ D := by
    dsimp [D]; nlinarith only [hδ'.le,mul_nonneg hroot hδ'.le]
  have ho (i : Fin n) : ‖o i‖ ≤ D*σ := by
    by_cases hi : i.val < 2
    · have hsmall := hd.1 i (v i) hi (by simpa only [one_mul] using (hv i).1)
      change ‖(((v i/d i/δ:ℝ):ℂ))‖ ≤ _
      rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hδ,div_eq_mul_inv]
      have hδD : δ⁻¹ ≤ D := by dsimp [D]; linarith only [mul_nonneg hroot (by positivity : 0 ≤ 1+δ⁻¹)]
      have h' : |v i/d i| ≤ σ := by simpa only [one_mul] using hsmall
      exact (mul_le_mul h' hδD hδ'.le hσ).trans_eq (mul_comm ..)
    · apply (hz i (by omega)).trans
      have hh := mul_le_mul_of_nonneg_right (sq_le hσ hσ') (mul_nonneg hroot hδ'.le)
      have hd' : Real.sqrt A*δ⁻¹ ≤ D := by dsimp [D]; nlinarith only [mul_nonneg hroot hδ'.le,hroot,hδ'.le]
      nlinarith only [hh,mul_le_mul_of_nonneg_right hd' hσ]
  refine ⟨?_,?_,?_⟩
  · intro u
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hD (add_nonneg hσ (norm_nonneg _)))).mpr
    intro i
    exact (norm_add_le ..).trans ((add_le_add (ho i) ((hS u i).trans (mul_le_mul_of_nonneg_right hS' (norm_nonneg _)))).trans_eq (mul_add ..).symm)
  · intro u i hi
    have H' := rectangularFrame_bound (fun k j ↦ a*K k j/d k) i u (mul_nonneg hroot hσ) (fun j ↦ hcol i j hi)
    have hh := (norm_add_le (o i) (S u i)).trans (add_le_add (hz i hi) H')
    have h₁ : Real.sqrt A*δ⁻¹ ≤ D := by dsimp [D]; nlinarith only [hδ'.le,hroot,mul_nonneg hroot hδ'.le]
    have h₂ : Real.sqrt A ≤ D := by linarith only [hS',hroot]
    norm_num only [Nat.cast_ofNat] at hh
    change ‖o i+S u i‖ ≤ D*(σ+‖u‖)^2
    nlinarith only [hh,mul_le_mul_of_nonneg_right h₁ (sq_nonneg σ),
      mul_le_mul_of_nonneg_right h₂ (mul_nonneg hσ (norm_nonneg u)),mul_nonneg hD (sq_nonneg ‖u‖)]
  · apply ContinuousLinearMap.opNorm_le_bound _ hD
    intro u
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hD (norm_nonneg _))).mpr
    exact fun i ↦ (hS u i).trans (mul_le_mul_of_nonneg_right hS' (norm_nonneg _))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
