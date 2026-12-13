import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellPhysicalWiener
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalCurvatureLocalSquares

/-! A bounded analytic factor, real on the real slice, has a uniformly
bounded real Wiener series after shrinking the bidisk by a factor of eight. -/

noncomputable section

open Set Metric
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

theorem bounded_local_factor_wiener {f : (Fin 2 → ℂ) → ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hf : ∀ z, ‖z‖ ≤ R → AnalyticAt ℂ f z ∧ ‖f z‖ ≤ M)
    (hr : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ R → (f (realSlice x)).im=0) :
    ∃ W : BidiskWiener, ‖W‖ ≤ 10*M ∧ ∀ z : Fin 2 → ℂ, ‖z‖ < 1 →
      wienerEval W (z 0,z 1) = f (((R/8:ℝ):ℂ) • z) := by
  let F (z : Fin 2 → ℂ) := f ((R:ℂ) • z)+(M:ℂ)
  have hb (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ 1) : ‖(R:ℂ) • z‖ ≤ R := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le hz
  have H : StoppingFamily 2 F 1 (2*M) := by
    constructor
    · intro z hz
      exact (((hf _ (hb z (mem_closedBall_zero_iff.mp hz))).1).comp
        (f:=fun t : Fin 2 → ℂ ↦ (R:ℂ) • t) (by fun_prop)).add analyticAt_const
    · intro z hz
      have hh := (norm_add_le (f ((R:ℂ) • z)) (M:ℂ)).trans
        (add_le_add ((hf _ (hb z (mem_closedBall_zero_iff.mp hz))).2) (le_refl _))
      simpa [F,Complex.norm_real,Real.norm_of_nonneg hM,two_mul] using hh
    · intro x hx
      have hm : ‖R • x‖ ≤ R := by
        rw [norm_smul,Real.norm_of_nonneg hR.le]
        exact mul_le_of_le_one_right hR.le hx
      have he : (R:ℂ) • realSlice x = realSlice (R • x) := by ext i; simp [realSlice]
      have h := (abs_le.mp ((Complex.abs_re_le_norm (f (realSlice (R • x)))).trans
        ((hf _ (by rwa [norm_realSlice_eq])).2))).1
      change 0 ≤ f ((R:ℂ) • realSlice x)+(M:ℂ)
      rw [he,Complex.nonneg_iff]
      exact ⟨by simpa using (show 0 ≤ (f (realSlice (R • x))).re+M by linarith),by simp [hr _ hm]⟩
  let P : TaylorParent 2 := ⟨F,1,2*M,by norm_num,by positivity,H⟩
  obtain ⟨p,hp⟩ := H.analytic 0 (by simp)
  have hcoef (k i : ℕ) : ‖(realBinaryRow p k).coeff i‖ ≤ 2*M := by
    simpa [P] using realBinaryRow_outer P hp k i
  have hlow (i : Fin 4) : ‖scaledTaylorTerm p (1/8) i‖ ≤ 8192*M := by
    refine (scaledTaylorTerm_bound p (by norm_num : (0:ℝ)<1/8) _ (by positivity) (hcoef i)).trans ?_
    fin_cases i <;> norm_num <;> linarith
  have hL : ‖(smallTaylorPart p (1/8)).1‖ ≤ 32768*M := by
    have h : ‖smallTaylorPart p (1/8)‖ ≤ 32768*M := by
      unfold smallTaylorPart
      refine (norm_sum_le ..).trans ?_
      exact (Finset.sum_le_sum (fun i _ ↦ hlow i)).trans_eq (by simp; ring)
    exact (le_max_left ..).trans h
  have hQ : ‖principalWienerRow p‖ ≤ 10*M :=
    (homogeneousWiener_estimate 4 (realBinaryRow p 4) (binaryRow_degree _) (by positivity) (hcoef 4)).1.trans_eq
      (by norm_num; ring)
  have hT : ‖(tailTaylorPart p (1/8)).1‖ ≤ 512*M := by
    refine (le_max_left ..).trans ((tailTaylorPart_estimate P hp (by norm_num) (by norm_num [P])).2.trans_eq ?_)
    simp [P]
    ring
  let U := horizontalPhysicalWiener p (1/8)
  have hU : ‖U‖ ≤ 33290*M := by
    exact (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add hL hQ)) hT).trans_eq (by ring))
  let I₀ : BidiskWiener := seriesMonomial (0,0)
  let W := (1/8:ℝ)^4 • U - M • I₀
  refine ⟨W,?_,?_⟩
  · have hh := norm_sub_le ((1/8:ℝ)^4 • U) (M • I₀)
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hM] at hh
    norm_num [I₀] at hh
    dsimp only [W]
    linarith
  · intro z hz
    let e := wienerCharacter (z 0,z 1) (max_le ((norm_le_pi_norm z 0).trans hz.le)
      ((norm_le_pi_norm z 1).trans hz.le))
    have hi : e I₀ = 1 := by
      have hh : e I₀ = bidiskMonomial (0,0) (z 0,z 1) := coefficientSeriesLift_monomial ..
      simpa [bidiskMonomial] using hh
    have hh := P.horizontalWiener_eq hp (by norm_num : (0:ℝ)<1/8) (by norm_num [P]) z hz
    change f ((R:ℂ) • (((1/8:ℝ):ℂ) • z))+(M:ℂ) = ((1/8:ℝ):ℂ)^4 * e U at hh
    rw [smul_smul,show (R:ℂ)*((1/8:ℝ):ℂ)=((R/8:ℝ):ℂ) by push_cast; ring] at hh
    change e ((1/8:ℝ)^4 • U - M • I₀) = _
    rw [map_sub,map_smul,map_smul,Complex.real_smul,Complex.real_smul,hi,mul_one,Complex.ofReal_pow,← hh]
    ring

/-- Pad a shifted local analytic square certificate to a fixed number of real
Wiener factors, with a bound independent of the disk radius. -/
theorem local_square_wiener_padded {f : (Fin 2 → ℂ) → ℂ} {R B η : ℝ} {m n : ℕ}
    (hR : 0 < R) (hB : 0 ≤ B) (hm : m ≤ n) (H : LocalSquareFactors f R η B m) :
    ∃ V : Fin n → BidiskWiener, (∀ i, ‖V i‖ ≤ 10*Real.sqrt B) ∧
      ∀ x : Fin 2 → ℝ, ‖x‖ < 1 → f (((R/8:ℝ):ℂ) • realSlice x)+(η:ℂ) =
        ∑ i, (wienerEval (V i) ((x 0:ℂ),(x 1:ℂ)))^2 := by
  obtain ⟨u,hu,he⟩ := H
  choose W hW hw using fun i ↦ bounded_local_factor_wiener hR (Real.sqrt_nonneg B)
    (fun z hz ↦ ⟨(hu i z hz).1,Real.le_sqrt_of_sq_le ((hu i z hz).2)⟩)
    (fun x hx ↦ (he x hx).1 i)
  have hsum (x : Fin 2 → ℝ) (hx : ‖x‖ < 1) : f (((R/8:ℝ):ℂ) • realSlice x)+(η:ℂ) =
      ∑ i : Fin m, (wienerEval (W i) ((x 0:ℂ),(x 1:ℂ)))^2 := by
    have hn : ‖(R/8) • x‖ ≤ R := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R/8)]
      have := mul_le_of_le_one_right (by positivity : 0 ≤ R/8) hx.le
      linarith
    have hx' : ‖realSlice x‖ < 1 := by rwa [norm_realSlice_eq]
    have e : realSlice ((R/8) • x) = ((R/8:ℝ):ℂ) • realSlice x := by ext i; simp [realSlice]
    have h := (he _ hn).2
    change f (((R/8:ℝ):ℂ) • realSlice x)+(η:ℂ) = ∑ i : Fin m,
      (wienerEval (W i) (realSlice x 0,realSlice x 1))^2
    simpa only [e,← hw _ _ hx'] using h
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  let V : Fin (m+k) → BidiskWiener := Fin.addCases W (fun _ ↦ 0)
  have hb (i : Fin (m+k)) : ‖V i‖ ≤ 10*Real.sqrt B := by
    induction i using Fin.addCases with
    | left j => simpa [V] using hW j
    | right j => simp [V]
  have hs (x : Fin 2 → ℝ) (hx : ‖x‖ < 1) : f (((R/8:ℝ):ℂ) • realSlice x)+(η:ℂ) =
      ∑ i : Fin (m+k), (wienerEval (V i) ((x 0:ℂ),(x 1:ℂ)))^2 := by
    rw [Fin.sum_univ_add]
    simpa [V,wienerEval] using hsum x hx
  rw [hk]
  exact ⟨V,hb,hs⟩

/-- The actual local square certificate gives four real Wiener factors after
dilation, with a bound independent of the disk radius. -/
theorem local_square_wiener_four {f : (Fin 2 → ℂ) → ℂ} {R B : ℝ} {m : ℕ}
    (hR : 0 < R) (hB : 0 ≤ B) (hm : m ≤ 4) (H : LocalSquareFactors f R 0 B m) :
    ∃ V : Fin 4 → BidiskWiener, (∀ i, ‖V i‖ ≤ 10*Real.sqrt B) ∧
      ∀ x : Fin 2 → ℝ, ‖x‖ < 1 → f (((R/8:ℝ):ℂ) • realSlice x) =
        ∑ i, (wienerEval (V i) ((x 0:ℂ),(x 1:ℂ)))^2 := by
  simpa only [Complex.ofReal_zero,add_zero] using local_square_wiener_padded hR hB hm H

/-- For the actual prepared horizontal quartic at large curvature, one
fixed fraction of the curvature scale gives four uniformly bounded Wiener
factors. The root radius and target width can be arbitrarily small on this
same scale. -/
theorem large_curvature_wiener_factors :
    ∃ a M : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < M ∧ ∀ {K γ : ℝ}, 0 ≤ K → 0 < γ → ∃ C > 0,
    ∀ {f : (Fin 2 → ℂ) → ℂ} {S a₄ : ℝ} {ρ : DiskCompression}
      (P : HorizontalCurvatureQuartic f S ρ a₄) {j : ℝ}, 0 < j → C*j ≤ P.verticalCurvature →
      P.rootRadius^2 ≤ K*j*(P.verticalCurvature+P.rootRadius) →
      let σ := (P.verticalCurvature/128)*a
      0 < σ ∧ P.rootRadius+j ≤ γ*σ ∧ ∃ V : Fin 4 → BidiskWiener,
        (∀ i, ‖V i‖ ≤ M) ∧ ∀ x : Fin 2 → ℝ, ‖x‖ < 1 → normalizedResidual P.monicAtCenter σ (realSlice x) =
          ∑ i, (wienerEval (V i) ((x 0:ℂ),(x 1:ℂ)))^2 := by
  obtain ⟨R,B,hR,hB,H⟩ := HorizontalCurvatureQuartic.large_curvature_local_certificate
  let a := min R 1/8
  have hR' : 0 < min R 1 := lt_min hR zero_lt_one
  have ha : 0 < a := div_pos hR' (by norm_num)
  refine ⟨a,(a^2)⁻¹*(10*Real.sqrt B),ha,by dsimp only [a]; linarith [min_le_right R 1],by positivity,?_⟩
  intro K γ hK hγ
  obtain ⟨C,hC,h⟩ := H hK (mul_pos hγ ha)
  refine ⟨C,hC,?_⟩
  intro f S a₄ ρ P j hj hlarge hsize σ
  let t := P.verticalCurvature/128
  have ht : 0 < t := div_pos ((mul_pos hC hj).trans_le hlarge) (by norm_num)
  obtain ⟨hsep,m,hm,hf⟩ := h P hj hlarge hsize
  obtain ⟨W,hW,hw⟩ := local_square_wiener_four hR' hB.le (by omega : m ≤ 4)
    (hf.mono (min_le_left R 1) le_rfl)
  let V (i : Fin 4) := (a^2)⁻¹ • W i
  refine ⟨mul_pos ht ha,hsep.trans_eq (by dsimp [σ]; ring),V,fun i ↦ ?_,?_⟩
  · rw [show ‖V i‖ = (a^2)⁻¹*‖W i‖ by simp [V,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (a^2)⁻¹)]]
    exact mul_le_mul_of_nonneg_left (hW i) (by positivity)
  · intro x hx
    let z := ((x 0:ℂ),(x 1:ℂ))
    have hz : ‖z‖ ≤ 1 := max_le (by simpa [z] using (norm_le_pi_norm x 0).trans hx.le)
      (by simpa [z] using (norm_le_pi_norm x 1).trans hx.le)
    let e := wienerCharacter z hz
    have eV (i : Fin 4) : (wienerEval (V i) z)^2 = (((a^4)⁻¹:ℝ):ℂ) * (e (W i))^2 := by
      change (e ((a^2)⁻¹ • W i))^2 = _
      rw [map_smul,Complex.real_smul]
      push_cast
      ring
    change normalizedResidual P.monicAtCenter σ (realSlice x) = ∑ i, (wienerEval (V i) z)^2
    simp_rw [eV]
    rw [← Finset.mul_sum]
    have hsum : ∑ i, (e (W i))^2 = normalizedResidual P.monicAtCenter t ((a:ℂ) • realSlice x) := (hw x hx).symm
    rw [hsum]
    dsimp only [σ,normalizedResidual,t]
    simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_mul,
      smul_smul,mul_pow,mul_inv_rev, mul_assoc]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
