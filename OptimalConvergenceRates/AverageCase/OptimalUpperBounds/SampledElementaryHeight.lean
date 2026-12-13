import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShellResidual
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProjectiveStoppingHeights

/-! A sampled residual admits the elementary planar certificate on the whole
target disk. The physical height is controlled by the preceding radius of the
same sample, uniformly over the rotation. -/

noncomputable section

open Set Metric Complex
open scoped ComplexOrder
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem larger_disk_quartic_value {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {M V r b : ℝ} (hM : 0 ≤ M) (hV : 0 ≤ V) (hr : 0 < r) (hb : 1 ≤ b) (hbr : b*r ≤ 1/2)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hbound : ∀ z ∈ closedBall 0 1, ‖f z‖ ≤ M)
    (hn : ∀ x : Fin n → ℝ, ‖x‖ ≤ 1 → 0 ≤ f (realSlice x))
    (hval : ∀ x : Fin n → ℝ, ‖x‖ ≤ r → (f (realSlice x)).re ≤ V*r^4)
    (x : Fin n → ℝ) (hx : ‖x‖ ≤ b*r) :
    (f (realSlice x)).re ≤ (81*(V+2*M)*(1+b^4)+2*M)*(b*r)^4 := by
  obtain ⟨p,hp⟩ := hf 0 (mem_closedBall_self zero_le_one)
  let Q := realTaylor p 4
  let e := b⁻¹ • x
  let P := polynomialLine Q (RingHom.id ℝ) 0 e
  have hb' := zero_lt_one.trans_le hb
  have hsmall : r ≤ b*r := le_mul_of_one_le_left hr.le hb
  have hr₁ := hsmall.trans hbr
  have he : ‖e‖ ≤ r := by
    rw [show ‖e‖ = b⁻¹*‖x‖ from by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hb'.le)]]
    exact (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hb'.le)).trans_eq (by field_simp)
  have heval (v : ℝ) : P.eval v = MvPolynomial.eval (v • e) Q := by
    change P.eval v = MvPolynomial.eval (fun i ↦ v*e i) Q
    simpa [P] using polynomialLine_eval Q (RingHom.id ℝ) 0 e v
  have hshort (v : ℝ) (hv : |v| ≤ 1) : |P.eval v| ≤ (V+2*M)*r^4 := by
    have hu : ‖v • e‖ ≤ r := by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans he
    have happrox := real_quartic_approximation hp hf hbound hr.le hr₁ _ hu
    have hpos := (Complex.nonneg_iff.mp (hn _ (hu.trans (hr₁.trans (by norm_num))))).1
    have h₅ : r^5 ≤ r^4 := by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (hr₁.trans (by norm_num))
    have herr := (abs_le.mp happrox)
    rw [heval]
    apply abs_le.mpr
    dsimp only [Q]
    constructor <;> nlinarith only [herr.1,herr.2,hpos,hval _ hu,mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 2*M by positivity),
      mul_nonneg hV (pow_nonneg hr.le 4)]
  have hext := quartic_interval_growth ((polynomialLine_degree Q _ _ _).trans (realTaylor_degree p 4))
    zero_lt_one hshort b
  rw [div_one,heval,show b • e = x by simp [e,smul_smul,hb'.ne']] at hext
  have hbr₀ := mul_nonneg hb'.le hr.le
  have htail := real_quartic_approximation hp hf hbound hbr₀ hbr _ hx
  have h₅ : (b*r)^5 ≤ (b*r)^4 := by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (hbr.trans (by norm_num))
  calc _ ≤ |MvPolynomial.eval x Q|+2*M*(b*r)^5 := by
             have h := (abs_le.mp htail).1
             change -(2*M*(b*r)^5) ≤ MvPolynomial.eval x Q-_ at h
             linarith only [h,le_abs_self (MvPolynomial.eval x Q)]
       _ ≤ 81*((V+2*M)*r^4)*(1+b^4)+2*M*(b*r)^4 := add_le_add hext (mul_le_mul_of_nonneg_left h₅ (by positivity))
       _ ≤ _ := by
             have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hsmall 4)
               (by positivity : 0 ≤ 81*(V+2*M)*(1+b^4))
             linarith only [hh]

/-- Every sample on a separated shell has a certificate of physical height
at most a fixed multiple of `P.r^4*(P.r/a)`, with seven planar factors. -/
theorem sampled_elementary_height {t M Q V δ B H : ℝ} (ht : 0 < t)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hV : 0 ≤ V) (hδ : 0 < δ) :
    ∃ ε V₀ D : ℝ, 0 < ε ∧ 0 < D ∧
    ∀ {h d : ℕ} {a c R J : ℝ} {ha : 0 < a} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
      {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V),
      a ≤ 1 → P.r/a ≤ ε → ∀ {R' V' : ℝ} {N : ℕ}, R' ≤ pathRadiusFraction c (3+h)*P.r →
      V₀ ≤ V' → 7+2*(1+h)^2+((3+h)-2) ≤ N →
      chartCertificate P.f R' (D*P.r^4*(P.r/a)) V' N := by
  let γ := t/2
  let b := 4*Q+1
  let K := 81*(V*γ^4+2*(16*M))*(1+b^4)+2*(16*M)
  have hγ : 0 < γ := half_pos ht
  have hb : 1 ≤ b := by dsimp only [b]; linarith only [hQ]
  have hb' := zero_lt_one.trans_le hb
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  obtain ⟨C,A,hC,hA,Hshift⟩ := planar_shift_unit (Real.sqrt_nonneg (16*M)) (Real.sqrt_nonneg K)
  let D := δ^2*C*b^5/(2*γ^5)
  refine ⟨γ/(2*b),max (2*B) ((δ^2/2)*max A (2*H^2)),D,by positivity,by dsimp only [D]; positivity,?_⟩
  intro h d a c R J ha p U F P S ha₁ hσ R' V' N hR' hV' hN
  let r := P.r/(γ*a)
  let f := shellResidual a a γ S.b
  have hr : 0 < r := div_pos P.threshold_pos (mul_pos hγ ha)
  have hbr : b*r ≤ 1/2 := by
    have hlim := (le_div_iff₀ (by positivity : 0 < 2*b)).mp hσ
    rw [show b*r = ((P.r/a)*(2*b))/(2*γ) by dsimp only [r]; ring]
    exact (div_le_div_of_nonneg_right hlim (by positivity)).trans_eq (by field_simp)
  have hbr' := mul_pos hb' hr
  obtain ⟨hf,hbd,hn,hv⟩ := S.shell_bounds ha hγ (half_lt_self ht) le_rfl (by linarith only [ha]) hM
  have hval (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ b*r) : (f (realSlice x)).re ≤ K*(b*r)^4 :=
    larger_disk_quartic_value (by positivity : 0 ≤ 16*M) (by positivity : 0 ≤ V*γ^4)
      hr hb hbr hf hbd hn hv x hx
  obtain ⟨m,v,hm,hvb,hve⟩ := Hshift (b*r) hbr' (hbr.trans (by norm_num)) f hf
    (by simpa only [Real.sq_sqrt (by positivity : 0 ≤ 16*M)] using hbd) hn
    (by simpa only [Real.sq_sqrt hK] using hval)
  have hfac : LocalSquareFactors f (b*r/4) (C*(b*r)^5) (A*(b*r)^4) m := ⟨v,hvb,hve⟩
  have hraw := hfac.rescale_amplitude hγ (b := 1) zero_le_one (f := S.b) (by
    intro x _
    simp [f,shellResidual,ha.ne',mul_div_assoc]
    congr 1
    ext i
    simp [realSlice,smul_eq_mul])
  simp only [one_mul] at hraw
  have hradius : Q*(P.r/a) ≤ γ*(b*r/4) := by
    have H₀ : γ*(b*r/4) = (b/4)*(P.r/a) := by dsimp only [r]; field_simp
    rw [H₀]
    apply mul_le_mul_of_nonneg_right _ (div_nonneg P.threshold_pos.le ha.le)
    dsimp only [b]
    linarith
  have hnorm := mul_le_of_le_one_right hA.le (pow_le_one₀ hbr'.le (hbr.trans (by norm_num)) (n := 4))
  have hlift := S.lift_factors (hraw.mono hradius hnorm)
  have hscale : (2/(δ^2*a^4))⁻¹ ≤ δ^2/2 := by
    rw [inv_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ ha.le ha₁)) (by norm_num)
  refine ⟨_,_,by positivity,?_,by omega,hlift.mono hR' ((max_le_max_left _ (mul_le_mul_of_nonneg_right hscale
    (hA.le.trans (le_max_left ..)))).trans hV')⟩
  apply le_of_eq
  dsimp only [D,r]
  field_simp
  <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
