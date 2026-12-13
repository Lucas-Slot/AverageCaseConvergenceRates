import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.KernelQuadrature
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PolynomialRepair

/-! Gluing local polynomial truncations with exponential off-cap attenuation. -/

noncomputable section

open MvPolynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds
open QuarticConvergence SphereBallTransfers

private theorem peakK_weighted_error {l m : ℕ} {r B M θ e : ℝ} (hr : 0 < r)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hθ : 0 ≤ θ) (hπ : θ ≤ Real.pi)
    (hbudget : 2*Real.pi*B ≤ (2*(l:ℝ)+1)*r)
    (hin : θ ≤ r → |e| ≤ M*(1/2:ℝ)^m)
    (hout : r < θ → |e| ≤ M*(B*θ/r)^(2*m)) :
    |((peakKernel l).eval (Real.cos θ))^(4*m) * e| ≤ M*(1/2:ℝ)^m := by
  let a := |(peakKernel l).eval (Real.cos θ)|
  have ha : 0 ≤ a := abs_nonneg _
  have ha1 : a ≤ 1 := peakKernel_abs_le_one _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  rw [abs_mul, abs_pow]
  change a^(4*m) * |e| ≤ _
  by_cases h : θ ≤ r
  · exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ha ha1)).trans (hin h)
  have ht := lt_of_not_ge h
  have ht' : 0 < θ := hr.trans ht
  have hprod : a * (B*θ/r) ≤ 1/2 := by
    calc _ ≤ (Real.pi / (θ*(2*l+1))) * (B*θ/r) :=
           mul_le_mul_of_nonneg_right (peakKernel_decay l ht' hπ) (by positivity)
         _ = Real.pi*B/((2*l+1)*r) := by field_simp
         _ ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hsmall : a^(4*m) ≤ a^(2*m) := pow_le_pow_of_le_one ha ha1 (by omega)
  calc _ ≤ a^(2*m) * (M*(B*θ/r)^(2*m)) :=
         mul_le_mul hsmall (hout ht) (abs_nonneg _) (by positivity)
       _ = M*(a*(B*θ/r))^(2*m) := by rw [mul_pow]; ring
       _ ≤ M*(1/2:ℝ)^(2*m) :=
         mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hprod _) hM
       _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
         (show m ≤ 2*m by omega)) hM

/-- Uniform local Taylor errors and growth imply a global polynomial certificate.
The shift is at most a polynomial normalization times the geometric truncation error. -/
theorem glue_polynomial_truncations {n : ℕ} (hn : 3 ≤ n) :
    ∃ (A : ℕ) (C₀ : ℝ), 1 ≤ A ∧ 0 < C₀ ∧ ∀ {l m D : ℕ} {r B M : ℝ}
      (F : MvPolynomial (Fin n) ℝ), 1 ≤ l → 1 ≤ m → 0 < r → 0 ≤ B → 0 ≤ M →
      2*Real.pi*B ≤ (2*(l:ℝ)+1)*r → F.totalDegree ≤ D → 2*(m+2*m*l) ≤ D →
      (∀ v : sphereSet n, ∃ Q : MvPolynomial (Fin n) ℝ, Q.totalDegree ≤ 2*m ∧
        SphereSOSMod Q m ∧ ∀ x : sphereSet n, let θ := sphereAngularDistance v x
          (θ ≤ r → |eval x.val F - eval x.val Q| ≤ M*(1/2:ℝ)^m) ∧
          (r < θ → |eval x.val F - eval x.val Q| ≤ M*(B*θ/r)^(2*m))) →
      ∃ η : ℝ, 0 ≤ η ∧ η ≤ C₀*((8*l*m:ℕ):ℝ)^(n-1)*M*(1/2:ℝ)^m ∧
        SphereSOSMod (F + C η) (A*D) := by
  classical
  obtain ⟨A,hA,hrepair⟩ := repair_weighted_local_squares hn
  obtain ⟨c,hc,hquad⟩ := exists_peakQuadrature hn
  refine ⟨A,2/c,hA,by positivity,?_⟩
  intro l m D r B M F hl hm hr hB hM hbudget hF hD hlocal
  choose Q hdeg hsos he using hlocal
  obtain ⟨N,w,v,Z,hw,hws,hZ,hidentity⟩ := hquad hl hm
  let d := ((8*l*m:ℕ):ℝ)^(n-1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hZpos : 0 < Z := (div_pos hc hd).trans_le hZ
  let ε := M * (1/2:ℝ)^m
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  refine ⟨2*(ε/Z),by positivity,?_,?_⟩
  · have hinv := (inv_le_inv₀ hZpos (div_pos hc hd)).mpr hZ
    rw [inv_div] at hinv
    calc _ = (2*ε)*Z⁻¹ := by ring
         _ ≤ (2*ε)*(d/c) := mul_le_mul_of_nonneg_left hinv (by positivity)
         _ = _ := by dsimp [ε,d]; ring
  · apply hrepair F (fun i ↦ peakZonalRoot l m (v i).val) (fun i ↦ Q (v i)) w hZpos hw hws
      (fun i ↦ peakZonalRoot_degree ..) (fun i ↦ hdeg _) (fun i ↦ hsos _)
      (by omega) hD hF (fun x hx ↦ hidentity ⟨x,hx⟩)
    intro x hx i
    let x' : sphereSet n := ⟨x,hx⟩
    rw [eval_peakZonalRoot, ← pow_mul, show 2*m*2 = 4*m by omega,
      ← cos_sphereAngularDistance (v i) x']
    exact peakK_weighted_error hr hB hM (sphereAngularDistance_nonneg ..)
      (sphereAngularDistance_le_pi ..) hbudget (he _ x').1 (he _ x').2

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
