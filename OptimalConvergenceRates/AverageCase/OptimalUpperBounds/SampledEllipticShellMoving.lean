import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexCorrection
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexFrameCoefficients
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellCenter

/-! # The trace center of the actual analytic Taylor jets -/

noncomputable section

open Set Metric Complex Polynomial Finset Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticTraceRows (b : Fin 4 → ℝ) : Fin 2 → ℝ :=
  ![(3*b 3+b 1)/4, (b 2+3*b 0)/4]

theorem ellipticTraceRows_bound (b : Fin 4 → ℝ) : ‖ellipticTraceRows b‖ ≤ ‖b‖ := by
  have H (i : Fin 4) := abs_le.mp (norm_le_pi_norm b i : |b i| ≤ ‖b‖)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  fin_cases i
  · change |(3*b 3 + b 1)/4| ≤ _
    exact abs_le.mpr ⟨by linarith only [(H 3).1,(H 1).1], by linarith only [(H 3).2,(H 1).2]⟩
  · change |(b 2 + 3*b 0)/4| ≤ _
    exact abs_le.mpr ⟨by linarith only [(H 2).1,(H 0).1], by linarith only [(H 2).2,(H 0).2]⟩

private theorem traceRows_sub (a b : Fin 4 → ℝ) :
    ellipticTraceRows (a-b) = ellipticTraceRows a - ellipticTraceRows b := by
  funext i; fin_cases i <;> simp [ellipticTraceRows] <;> ring

/-- All four cubic coefficients respond to a displacement through the five
coefficients of the actual fourth derivative at the same point. -/
theorem elliptic_cubic_translation {f : (Fin 2 → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0)
    (n e : Fin 2 → ℝ) (u v : ℝ) (i : Fin 4) :
    let q := vertexJets f e n 4 0
    vertexRows e n (fderiv ℝ (iteratedFDeriv ℝ 3 f) 0 (u • n + v • e)) i =
      u*(i.val + 1 : ℝ)*q i.succ + v*(4-(i.val : ℝ))*q i.castSucc := by
  intro q
  let L := fderiv ℝ (iteratedFDeriv ℝ 3 f) 0
  let T := iteratedFDeriv ℝ 4 f 0
  let w := vertexAxes e n 3 i.val
  have h₁ : Fin.cons e w = vertexAxes e n 4 i.val := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  let l : Fin 4 := ⟨3-i.val, by omega⟩
  have h₂ : (vertexAxes e n 4 (i.val+1)) ∘ Equiv.swap (0 : Fin 4) l = Fin.cons n w := by
    funext j
    fin_cases i <;> fin_cases j <;> simp [l,w,Function.comp_apply, Equiv.swap_apply_def, vertexAxes, Fin.cons] <;> rfl
  have he : L e w = T (vertexAxes e n 4 i.val) := by
    rw [← h₁, iteratedFDeriv_succ_apply_left]
    simp [L]
  have hn : L n w = T (vertexAxes e n 4 (i.val+1)) := by
    have H := hf.contDiffAt.iteratedFDeriv_comp_perm (vertexAxes e n 4 (i.val+1)) (Equiv.swap (0 : Fin 4) l)
    rw [h₂, iteratedFDeriv_succ_apply_left] at H
    simpa [L,T] using H
  change L (u • n + v • e) w / _ = _
  simp only [map_add, map_smul, ContinuousMultilinearMap.add_apply, ContinuousMultilinearMap.smul_apply,
    smul_eq_mul, hn, he]
  fin_cases i <;> norm_num [q, vertexJets, vertexRows, T, Nat.factorial] <;> ring

def ellipticCenterField (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ellipticTraceRows (vertexJets f ![0,1] ![1,0] 3 x)

private theorem round_trace_response {f : (Fin 2 → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0)
    (hcoeff : ∀ i : Fin 5, |vertexJets f ![0,1] ![1,0] 4 0 i - roundQuarticRow.coeff i| ≤ 1/40)
    (z : Fin 2 → ℝ) :
    ‖ellipticTraceRows (vertexRows ![0,1] ![1,0] (fderiv ℝ (iteratedFDeriv ℝ 3 f) 0 z)) - z‖ ≤ ‖z‖/4 := by
  let q := vertexJets f ![0,1] ![1,0] 4 0
  let A := (12*q 4+2*q 2)/4
  let B := (3*q 3+3*q 1)/4
  let C₀ := (2*q 2+12*q 0)/4
  have hd : (z 0) • (![1,0] : Fin 2 → ℝ) + (z 1) • ![0,1] = z := by
    funext i; fin_cases i <;> simp
  have hh (i : Fin 4) := elliptic_cubic_translation hf ![1,0] ![0,1] (z 0) (z 1) i
  simp only [hd] at hh
  have h₀ := abs_le.mp (hcoeff 0)
  have h₁ := abs_le.mp (hcoeff 1)
  have h₂ := abs_le.mp (hcoeff 2)
  have h₃ := abs_le.mp (hcoeff 3)
  have h₄ := abs_le.mp (hcoeff 4)
  norm_num [roundQuarticRow, coeff_monomial, ← show q = _ from rfl] at h₀ h₁ h₂ h₃ h₄
  have ha : |A-1| ≤ 1/8 := abs_le.mpr (by dsimp only [A]; constructor <;> linarith)
  have hb : |B| ≤ 1/8 := abs_le.mpr (by dsimp only [B]; constructor <;> linarith)
  have hc : |C₀-1| ≤ 1/8 := abs_le.mpr (by dsimp only [C₀]; constructor <;> linarith)
  have hprod {w : ℝ} (hw : |w| ≤ 1/8) (i : Fin 2) :
      |z i * w| ≤ ‖z‖/8 := (abs_mul ..).le.trans ((mul_le_mul (norm_le_pi_norm z i) hw
        (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring))
  have hs₀ := (abs_add_le ..).trans (add_le_add (hprod ha 0) (hprod hb 1))
  have hs₁ := (abs_add_le ..).trans (add_le_add (hprod hb 0) (hprod hc 1))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · change |(3 * _ + _) / 4 - z 0| ≤ _
    rw [hh 3, hh 1]
    convert hs₀ using 1 <;> norm_num [A,B,q] <;> ring
  · change |(_ + 3 * _) / 4 - z 1| ≤ _
    rw [hh 2, hh 0]
    convert hs₁ using 1 <;> norm_num [B,C₀,q] <;> ring

/-- The change of the cubic trace equals the center displacement up to the
fourth-jet error and the variation controlled by the fifth derivative. -/
theorem elliptic_center_field_increment {P M : ℝ} (hP : 0 ≤ P) (hM : 0 ≤ M)
    {f : (Fin 2 → ℝ) → ℝ} (hf : ∀ x ∈ closedBall 0 P, AnalyticAt ℝ f x)
    (h₅ : ∀ x ∈ closedBall 0 P, ‖iteratedFDeriv ℝ 5 f x‖ ≤ M)
    (hfour : ∀ i : Fin 5, |vertexJets f ![0,1] ![1,0] 4 0 i - roundQuarticRow.coeff i| ≤ 1/40) :
    ∀ x ∈ closedBall 0 P, ∀ y ∈ closedBall 0 P,
      ‖ellipticCenterField f x-ellipticCenterField f y-(x-y)‖ ≤ (M*P+1/4)*‖x-y‖ := by
  have hn (u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) : ‖(![u,v] : Fin 2 → ℝ)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i; fin_cases i <;> assumption
  have hx := hn 1 0 (by norm_num) (by norm_num)
  have hy := hn 0 1 (by norm_num) (by norm_num)
  intro x hx' y hy'
  let z := x-y
  let b := vertexJets f ![0,1] ![1,0] 3
  let L := vertexRows ![0,1] ![1,0] (fderiv ℝ (iteratedFDeriv ℝ 3 f) 0 z)
  have H : ‖b x-b y-L‖ ≤ M*P*‖z‖ := vertexJets_affine_error hP hM hf h₅ hy hx hx' hy'
  have Hr := (ellipticTraceRows_bound (b x-b y-L)).trans H
  rw [traceRows_sub, traceRows_sub] at Hr
  have Hf := round_trace_response (hf 0 (mem_closedBall_self hP)) hfour z
  change ‖ellipticTraceRows L-z‖ ≤ _ at Hf
  change ‖ellipticTraceRows (b x)-ellipticTraceRows (b y)-z‖ ≤ (M*P+1/4)*‖z‖
  calc _ = ‖(ellipticTraceRows (b x)-ellipticTraceRows (b y)-ellipticTraceRows L) + (ellipticTraceRows L-z)‖ := by congr 1; abel
       _ ≤ _ := (norm_add_le ..).trans (by linarith only [Hr,Hf])

/-- The actual analytic cubic trace vanishes at a unique bounded center. 
The fifth derivative controls the perturbation uniformly on its entire disk. -/
theorem actual_elliptic_trace_center {P M : ℝ} (hP : 0 ≤ P) (hM : 0 ≤ M) (hsmall : M*P ≤ 1/4)
    {f : (Fin 2 → ℝ) → ℝ} (hf : ∀ x ∈ closedBall 0 P, AnalyticAt ℝ f x)
    (h₅ : ∀ x ∈ closedBall 0 P, ‖iteratedFDeriv ℝ 5 f x‖ ≤ M)
    (hfour : ∀ i : Fin 5, |vertexJets f ![0,1] ![1,0] 4 0 i - roundQuarticRow.coeff i| ≤ 1/40)
    (hinit : ‖ellipticCenterField f 0‖ ≤ P/2) :
    ∃ x ∈ closedBall 0 P, ellipticCenterField f x = 0 ∧
      ∀ y ∈ closedBall 0 P, ellipticCenterField f y = 0 → y=x := by
  apply correct_vertex (LinearEquiv.refl ℝ _) (ellipticCenterField f) (I := 1) (δ := 1/2)
    hP zero_le_one (by simp) (by norm_num) hinit
  intro x hx y hy
  exact (elliptic_center_field_increment hP hM hf h₅ hfour x hx y hy).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hsmall] : M*P+1/4 ≤ 1/2) (norm_nonneg _))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
