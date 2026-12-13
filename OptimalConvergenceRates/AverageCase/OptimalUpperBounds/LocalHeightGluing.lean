import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ChartSquareGluing
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LocalSquareFactors
import OptimalConvergenceRates.AverageCase.SphereGapRegularity

/-! A common local height controls the actual hierarchy gap, with the
exponentially small error of polynomial gluing at the root degree. -/

noncomputable section

open Set Metric Complex Finset MvPolynomial
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def chartHeightsBounded {n d : ℕ} (G : Form (n+1) (2*d)) (r H B : ℝ) (N : ℕ) : Prop :=
  ∀ (j : Fin (n+1)) (x : Fin n → ℝ), ‖x‖ ≤ 1 →
    ∃ (h : ℝ) (m : ℕ), 0 ≤ h ∧ h ≤ H ∧ m ≤ N ∧
      LocalSquareFactors (translatedChart (permutedForm (pivotPermutation j) G) x) r h B m

theorem chartHeightsBounded.caps {n d N : ℕ} {G : Form (n+1) (2*d)} {r H B : ℝ} (hr : 0 < r)
    (hr₁ : r ≤ 1) (hB : 0 ≤ B) (hc : chartHeightsBounded G r H B N) :
    ∀ v : sphereSet (n+1), ∃ cap : AnalyticSquareCap
      (G.toMvPolynomial-C (spherePolyMin G.toMvPolynomial)+C H) v ⟨(1/((n:ℝ)+1))*r/4,by positivity⟩,
      ∑ i, (cap.amplitude i)^2 ≤ (N:ℝ)*B+H := by
  apply projective_atlas_caps G hr hr₁
  intro j x hx
  obtain ⟨h,m,hh,hH,hm,u,hu,he⟩ := hc j x hx
  refine ⟨h,m,u,fun _ ↦ Real.sqrt B,hh,hH,?_,?_,?_⟩
  · simp only [Real.sq_sqrt hB,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hB
  · intro i z hz
    exact ⟨(hu i z hz).1,Real.le_sqrt_of_sq_le (hu i z hz).2⟩
  · intro y hy
    obtain ⟨hur,heq⟩ := he y hy
    have H' := congrArg Complex.re heq
    have harg : (fun i ↦ (x i:ℂ)+realSlice y i)=(fun i ↦ ((x i+y i:ℝ):ℂ)) := by ext i; simp [realSlice]
    simp only [translatedChart,harg,Complex.add_re,ofReal_re,Complex.re_sum] at H'
    change _ = ∑ i, ((u i (realSlice y)).re)^2
    exact H'.trans (sum_congr rfl fun i _ ↦ by simp [sq,Complex.mul_re,hur i])

theorem gap_le_of_chart_heights {n : ℕ} (hn : 2 ≤ n) :
    ∃ (A : ℕ) (C₀ c : ℝ), 1 ≤ A ∧ 0 < C₀ ∧ 0 < c ∧
      ∀ {d s N : ℕ} (G : Form (n+1) (2*d)) {r H B : ℝ}, 0 < r → r ≤ 1 → 0 ≤ H → 0 ≤ B →
      let R := (1/((n:ℝ)+1))*r/4
      240*(A:ℝ) ≤ s*R → A*(2*d) ≤ s → chartHeightsBounded G r H B N →
      sphereSOSError G.toMvPolynomial s ≤ H+C₀*(8*(s:ℝ))^n*
        (2*G.coeffL1+H+3*((N:ℝ)*B+H))*Real.exp (-c*s*R) := by
  obtain ⟨A,C₀,c,hA,hC,hc,Hglue⟩ := analytic_sphere_certificate (show 3 ≤ n+1 by omega)
  refine ⟨A,C₀,c,hA,hC,hc,?_⟩
  intro d s N G r H B hr hr₁ hH hB R hs hd Hlocal
  let F := G.toMvPolynomial-C (spherePolyMin G.toMvPolynomial)+C H
  have hf : F.totalDegree ≤ 2*d :=
    (totalDegree_add ..).trans (max_le ((totalDegree_sub ..).trans (max_le G.toMvPolynomial_totalDegree_le (by simp))) (by simp))
  have hrR : 0 < R := by dsimp [R]; positivity
  have hrR₁ : R ≤ 1 := by
    have h : 1/((n:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg n (α := ℝ)])
    dsimp [R]
    linarith [mul_le_of_le_one_left hr.le h]
  have hb (x : sphereSet (n+1)) : |eval x.val F| ≤ 2*G.coeffL1+H := by
    obtain ⟨w,hw,hm⟩ := spherePolyMin_mem (Nat.zero_lt_succ n) G.toMvPolynomial
    simp only [F,map_add,map_sub,eval_C,← hm]
    calc _ ≤ (|eval x.val G.toMvPolynomial|+|eval w G.toMvPolynomial|)+|H| :=
            (abs_add_le ..).trans (add_le_add (abs_sub ..) le_rfl)
         _ ≤ _ := by rw [abs_of_nonneg hH]; linarith [G.abs_eval_toMvPolynomial_le_coeffL1 x.val x.property,
             G.abs_eval_toMvPolynomial_le_coeffL1 w hw]
  obtain ⟨η,hη,hη',hcert⟩ := Hglue (R := ⟨R,hrR.le⟩) F hrR hrR₁ hs ((Nat.mul_le_mul_left A hf).trans hd) hb
    (Hlocal.caps hr hr₁ hB)
  have hfeas : spherePolyMin G.toMvPolynomial-(H+η) ∈ sphereSOSFeasible G.toMvPolynomial s := by
    change SphereSOSMod _ s
    convert hcert using 1
    simp only [F,map_sub,map_add]
    ring
  have hsup := le_csSup (sphereSOSFeasible_bddAbove (sphereSet_nonempty (Nat.zero_lt_succ n)) _ _) hfeas
  rw [sphereSOSError]
  change η ≤ C₀*(8*(s:ℝ))^((n+1)-1)*(2*G.coeffL1+H+3*((N:ℝ)*B+H))*Real.exp (-c*s*R) at hη'
  rw [Nat.add_sub_cancel] at hη'
  linarith

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
