import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StoppedTensors
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagIncidence

/-! The three-direction probability estimate for a stop at the initial
projective chart, before any stationary coordinate has been removed. -/

noncomputable section

open Set Metric Complex MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem translated_real_tensor {n d k : ℕ} (hk : k ≠ 0) (G : Form (n+1) (2*d)) (x y : Fin n → ℝ) :
    iteratedFDeriv ℝ k (fun w ↦ (translatedChart G x (realSlice w)).re) y =
      iteratedFDeriv ℝ k (fun w ↦ affineProjectiveValue G (x+w)) y := by
  let f (w : Fin n → ℝ) := affineProjectiveValue G (x+w)
  have he : (fun w ↦ (translatedChart G x (realSlice w)).re) = f - fun _ ↦ spherePolyMin G.toMvPolynomial := by
    funext w
    have hh : (fun i ↦ (x i:ℂ)+realSlice w i) = fun i ↦ (((x+w) i:ℝ):ℂ) := by
      funext i; simp [realSlice]
    change (projectiveValue G (fun i ↦ (x i:ℂ)+realSlice w i) - ((spherePolyMin G.toMvPolynomial:ℝ):ℂ)).re = _
    rw [hh,projectiveValue_ofReal,sub_re,ofReal_re,ofReal_re]
    rfl
  have hf : ContDiff ℝ ⊤ f := (contDiff_affineProjectiveValue G).comp (contDiff_const.add contDiff_id)
  rw [he,iteratedFDeriv_sub_apply (hf.contDiffAt.of_le (by simp)) contDiffAt_const,
    iteratedFDeriv_const_of_ne hk]
  simp [f]

def initialStopped {n d : ℕ} (G : Form (n+1) (2*d)) (X K A r : ℝ) : Prop :=
  ∃ (x : Fin n → ℝ) (P : StoppingInput n), ‖x‖ ≤ X ∧ P.f = translatedChart G x ∧ P.r = r ∧
    P.K ≤ K ∧ HasStoppedJets P A

theorem initial_stop_witness {h d : ℕ} {G : Form ((3+h)+1) (2*d)} {X K A r : ℝ}
    (hK : 0 ≤ K) (hA : 1 ≤ A) (hr : 0 < r) (hr₁ : r ≤ 1) (H : initialStopped G X K A r) :
    let M := 81*(4*A^4+2*K)+164*K
    nestedFlagWitness G X 1 (64^3*M) r r := by
  intro M
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨x,P,hx,hf,hpr,hpk,hj⟩ := H
  let W := LinearEquiv.refl ℝ (FlagAxis h → ℝ)
  let x' := (reindexFlag h).symm x
  have hx' : ‖x'‖ ≤ X := by rw [← norm_reindexFlag,LinearEquiv.apply_symm_apply]; exact hx
  refine ⟨x',W,hx',by simp [W],by simp [W],by simp [W],?_⟩
  have hW (z : Fin (3+h) → ℝ) : coordinateFlagFrame W z = z := by simp [coordinateFlagFrame,W]
  simp only [x',LinearEquiv.apply_symm_apply,hW]
  let g (w : Fin (3+h) → ℝ) := affineProjectiveValue G (x+w)
  have bound {k : ℕ} (hk : k ≤ 3) (hk' : k ≠ 0) (i : Fin k → Fin (3+h)) :
      |tensorComponent g i 0| ≤ (64^3*M)*r^(4-k) := by
    have H := stopped_real_tensors hk P hA hj (x := 0)
      (by simp only [norm_zero]; positivity [P.threshold_pos]) (fun j ↦ Pi.single (i j) 1) (fun j ↦ by
        apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
        intro z; by_cases h : i j = z <;> simp [Pi.single_apply,h])
    rw [hf,translated_real_tensor hk',hpr] at H
    apply H.trans
    have hM' : 81*(4*A^4+2*P.K)+164*P.K ≤ M := by dsimp [M]; linarith
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le _)
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 64) hk) hM'
      (by positivity [P.bound_nonneg]) (by positivity)
  have hw (i : Fin (3+h)) : r ≤ chartAxisWeight (h := h) r r i :=
    Fin.addCases (fun j ↦ by simp [chartAxisWeight]) (fun j ↦ by simpa [chartAxisWeight] using hr₁) i
  have hD : 0 ≤ 64^3*M := by positivity
  refine ⟨fun i ↦ bound (by decide : 1 ≤ 3) (by decide) (firstAxis i),?_,?_⟩
  · intro i j
    apply (bound (by decide : 2 ≤ 3) (by decide) (secondAxes i j)).trans
    change 64^3*M*r^2 ≤ _
    simpa only [sq,mul_assoc] using mul_le_mul_of_nonneg_left (mul_le_mul (hw i) (hw j) hr.le (hr.le.trans (hw i))) hD
  · intro i j k
    apply (bound le_rfl (by decide : 3 ≠ 0) (thirdAxes i j k)).trans
    simp only [show 4-3=1 by decide,pow_one]
    apply mul_le_mul_of_nonneg_left _ hD
    linarith [hw i,hw j,hw k]

theorem initial_stop_incidence {h d : ℕ} (hd : 3 ≤ 2*d) {B X K A : ℝ}
    (hB : 0 ≤ B) (hX : 0 ≤ X) (hK : 0 ≤ K) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      law ((3+h)+1) (2*d) {G | ‖G‖ ≤ B ∧ initialStopped G X K A r} ≤ ENNReal.ofReal (C*r^28) := by
  let M := 81*(4*A^4+2*K)+164*K
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨C,hC,H⟩ := three_direction_incidence (h := h) hd hB hX zero_lt_one (show 0 ≤ 64^3*M by positivity)
  refine ⟨C,hC,?_⟩
  intro r hr hr₁
  apply le_trans _ (H r hr hr₁)
  exact measure_mono fun G hg ↦ ⟨hg.1,initial_stop_witness hK hA hr hr₁ hg.2⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
