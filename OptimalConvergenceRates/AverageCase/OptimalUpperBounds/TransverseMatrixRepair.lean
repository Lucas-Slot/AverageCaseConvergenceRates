import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseHeightSquares

/-! Repair of the three remainders after the matrix column is extended.
The positive margin gives two additional squares, and a scalar shift
absorbs the residual of cubic order in the analytic ratio. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem transverse_matrix_repair {m : ℕ} {F n l e : (Fin 2 → ℂ) → ℂ} (v : Fin m → (Fin 2 → ℂ) → ℂ)
    {r A margin L ε δ : ℝ} (hr : 0 ≤ r) (hm : 0 < margin) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hbudget : ε+L^2/(2*margin) ≤ δ) (hv : ∀ i z, ‖z‖ ≤ r → AnalyticAt ℂ (v i) z ∧ ‖v i z‖^2 ≤ A)
    (hn : ∀ z, ‖z‖ ≤ r → AnalyticAt ℂ n z ∧ ‖n z‖ ≤ margin/4)
    (hl : ∀ z, ‖z‖ ≤ r → AnalyticAt ℂ l z ∧ ‖l z‖ ≤ L)
    (he : ∀ z, ‖z‖ ≤ r → AnalyticAt ℂ e z ∧ ‖e z‖ ≤ ε)
    (hf : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ r → let z := realSlice x
      (∀ i, (v i z).im=0) ∧ (n z).im=0 ∧ (l z).im=0 ∧ (e z).im=0 ∧
        F z=(∑ i, v i z^2)+(z 0)^2*((margin : ℂ)+n z)+z 0*l z+e z) :
    let q := Real.sqrt (margin/2)
    LocalSquareFactors F r (2*δ)
      (max A (max (r^2*margin) (max ((q*r+L/(2*q))^2) (3*δ)))) (m+3) := by
  intro q
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hq₂ : q^2=margin/2 := Real.sq_sqrt (by positivity)
  have hq' : 0 < 2*q := by positivity
  let U (z : Fin 2 → ℂ) := ((margin/2 : ℝ) : ℂ)+n z
  let d (z : Fin 2 → ℂ) := l z/((2*q : ℝ) : ℂ)
  let rem (z : Fin 2 → ℂ) := e z-(d z)^2
  let Z := closedBall (0 : Fin 2 → ℂ) r
  have hd (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ r) : ‖d z‖ ≤ L/(2*q) := by
    change ‖l z/((2*q : ℝ) : ℂ)‖ ≤ _
    rw [norm_div,norm_real,Real.norm_of_nonneg hq'.le]
    exact div_le_div_of_nonneg_right (hl z hz).2 hq'.le
  have hd₂ : (L/(2*q))^2=L^2/(2*margin) := by
    rw [div_pow,mul_pow,hq₂]; ring
  obtain ⟨g,hg,hg₂,hgB,hgr⟩ := analytic_sqrt_unit (U := Z) (f := U)
    (fun z hz ↦ analyticAt_const.add (hn z (mem_closedBall_zero_iff.mp hz)).1) (by
      intro z hz
      have hh := (abs_le.mp ((abs_re_le_norm _).trans (hn z (mem_closedBall_zero_iff.mp hz)).2)).1
      change 0 < (((margin/2 : ℝ) : ℂ)+n z).re
      rw [add_re,ofReal_re]; linarith only [hm,hh])
  obtain ⟨w,hw,hw₂,hwB,hwr⟩ := shifted_error_square (U := Z) (e := rem) hδ (by
    intro z hz
    have H := mem_closedBall_zero_iff.mp hz
    exact (he z H).1.sub ((hl z H).1.div_const.pow 2)) (by
    intro z hz
    have H := mem_closedBall_zero_iff.mp hz
    apply (norm_sub_le ..).trans
    rw [norm_pow]
    exact (add_le_add (he z H).2 ((pow_le_pow_left₀ (norm_nonneg _) (hd z H) 2).trans_eq hd₂)).trans hbudget)
  let f₁ (z : Fin 2 → ℂ) := z 0*g z
  let f₂ (z : Fin 2 → ℂ) := (q : ℂ)*z 0+d z
  let factors : Fin (m+3) → (Fin 2 → ℂ) → ℂ := Fin.cons w (Fin.cons f₂ (Fin.cons f₁ v))
  let C := max A (max (r^2*margin) (max ((q*r+L/(2*q))^2) (3*δ)))
  have hvC : A ≤ C := le_max_left ..
  have hgC : r^2*margin ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hqC : (q*r+L/(2*q))^2 ≤ C := ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
  have hwC : 3*δ ≤ C := ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)
  have hproj (z : Fin 2 → ℂ) : AnalyticAt ℂ (fun u : Fin 2 → ℂ ↦ u 0) z :=
    (ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z
  refine ⟨factors,?_,?_⟩
  · intro j
    refine Fin.cases (fun z hz ↦ ⟨hw z (mem_closedBall_zero_iff.mpr hz),(hwB z (mem_closedBall_zero_iff.mpr hz)).trans hwC⟩)
      (fun j ↦ Fin.cases (fun z hz ↦ ?_) (fun j ↦ Fin.cases (fun z hz ↦ ?_) (fun i z hz ↦
        ⟨(hv i z hz).1,(hv i z hz).2.trans hvC⟩) j) j) j
    · refine ⟨(analyticAt_const.mul (hproj z)).add (hl z hz).1.div_const,?_⟩
      apply le_trans _ hqC
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      apply (norm_add_le ..).trans
      rw [norm_mul,norm_real,Real.norm_of_nonneg hq.le]
      exact add_le_add (mul_le_mul_of_nonneg_left ((norm_le_pi_norm z 0).trans hz) hq.le) (hd z hz)
    · have hmem := mem_closedBall_zero_iff.mpr hz
      refine ⟨(hproj z).mul (hg z hmem),?_⟩
      change ‖z 0*g z‖^2 ≤ _
      rw [norm_mul,mul_pow,hgB _ hmem]
      apply le_trans _ hgC
      apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z 0).trans hz) 2) _ (norm_nonneg _) (sq_nonneg _)
      apply (norm_add_le ..).trans
      rw [norm_real,Real.norm_of_nonneg (by positivity)]
      linarith only [(hn z hz).2,hm]
  · intro x hx
    let z := realSlice x
    have hz : z ∈ Z := mem_closedBall_zero_iff.mpr ((norm_realSlice_le x).trans hx)
    obtain ⟨hvr,hnr,hlr,her,H⟩ := hf x hx
    have hn' : (n z).im=0 := hnr
    have hl' : l z=(((l z).re : ℝ) : ℂ) := Complex.ext rfl (by simpa only [ofReal_im] using hlr)
    have he' : (e z).im=0 := her
    have hdz : d z=(((l z).re/(2*q) : ℝ) : ℂ) := by simp only [d,ofReal_div,←hl']
    have hgz := hgr z hz (by simp [U,hn'])
    have hwz := hwr z hz (by simp only [rem,sub_im,hdz,←ofReal_pow,ofReal_im,he',sub_zero])
    refine ⟨fun i ↦ ?_,?_⟩
    · refine Fin.cases hwz (fun j ↦ Fin.cases ?_ (fun j ↦ Fin.cases ?_ hvr j) j) i
      · change ((q : ℂ)*(x 0 : ℂ)+d z).im=0
        rw [hdz,←ofReal_mul,←ofReal_add,ofReal_im]
      · change (z 0*g z).im=0
        simp only [mul_im,hgz,mul_zero,zero_mul,add_zero,z,realSlice,ofReal_im]
    · have H₁ := hg₂ z hz
      have H₂ := hw₂ z hz
      have hlin : (2 : ℂ)*q*d z=l z := by
        dsimp only [d]; push_cast; field_simp [show (q : ℂ) ≠ 0 by exact_mod_cast hq.ne']
      have hq₂' : (q : ℂ)^2=(margin : ℂ)/2 := by exact_mod_cast hq₂
      change F z+(↑(2*δ) : ℂ)=∑ i, factors i z^2
      rw [Fin.sum_univ_succ]
      simp only [factors,Fin.cons_zero,Fin.cons_succ]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,f₁,f₂]
      change F z=(∑ i,v i z^2)+(z 0)^2*((margin : ℂ)+n z)+z 0*l z+e z at H
      dsimp only [U] at H₁
      dsimp only [rem] at H₂
      push_cast at H₁ H₂ ⊢
      linear_combination H-H₂-(z 0)^2*H₁-(z 0)^2*hq₂'-(z 0)*hlin

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
