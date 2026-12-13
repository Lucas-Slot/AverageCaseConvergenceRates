import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FailedTransverseDepth
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShearedVertexContact

/-! The vertex and transverse tests with a single error series on the
larger bidisk. Its vertical restriction and bulk coefficient norm give
the two budgets used by the contact and matrix divisions. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem LocalSquareFactors.congr_real {n m : ℕ} {f g : (Fin n → ℂ) → ℂ} {r h B : ℝ}
    (H : LocalSquareFactors f r h B m) (he : ∀ x : Fin n → ℝ, ‖x‖ ≤ r → f (realSlice x) = g (realSlice x)) :
    LocalSquareFactors g r h B m := by
  obtain ⟨u,hu,hu'⟩ := H
  exact ⟨u,hu,fun x hx ↦ by rw [← he x hx]; exact hu' x hx⟩

theorem larger_vertex_error (E : BidiskWiener) :
    ∃ B : BidiskWiener, ‖B‖ ≤ ‖E‖ ∧ ∀ x y : ℂ, ‖x‖ ≤ 4 → ‖y‖ ≤ 4 →
      wienerEval E (x/4,y/4) = wienerEval (wienerVertical E) (x/4,y/4)+x*wienerEval B (x/4,y/4) := by
  let V := wienerBackward (1,0) E
  have H : wienerRemainder (1,0) = wienerVertical := by
    apply coefficientSeries_ext
    rintro ⟨i,j⟩
    rcases i with _|i <;> simp [Prod.le_def]
  have he := wiener_monomial_division (1,0) E
  rw [H] at he
  change wienerShift (1,0) V+wienerVertical E = E at he
  refine ⟨(1/4 : ℝ) • V,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/4)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
      (((wienerBackward (1,0)).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (wienerBackward_norm _)))
  · intro x y hx hy
    let z := (x/4,y/4)
    have hz : ‖z‖ ≤ 1 := by
      apply max_le <;> change ‖_/4‖ ≤ (1 : ℝ) <;> rw [norm_div] <;> norm_num <;> linarith
    have hh := congrArg (wienerCharacter z hz) he
    simp only [map_add,wienerCharacter_eval,wienerEval_shift _ _ hz,bidiskMonomial,pow_one,pow_zero,mul_one] at hh
    change wienerEval E z = wienerEval (wienerVertical E) z+x*wienerEval ((1/4 : ℝ) • V) z
    rw [← wienerCharacter_eval _ hz ((1/4 : ℝ) • V),map_smul,wienerCharacter_eval,Complex.real_smul,← hh]
    dsimp [z]
    push_cast
    ring

def vertexRemainderProfile (b δ : ℝ) (R E : BidiskWiener) (x y : ℂ) :=
  (x^2+(δ : ℂ))*y^2+2*(b : ℂ)*x*y+intervalPolyValue (horizontalQuartic R) x+wienerEval E (x/4,y/4)

private theorem real_pair_components (x : Fin 2 → ℝ) {r : ℝ} (hx : ‖x‖ ≤ r) :
    |x 0| ≤ r ∧ |x 1| ≤ r := ⟨(norm_le_pi_norm x 0).trans hx,(norm_le_pi_norm x 1).trans hx⟩

theorem vertex_remainder_contact :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ (N : ℕ) (b : ℝ) (R E : BidiskWiener), |b| ≤ c → ‖R‖ ≤ c →
      let F := vertexRemainderProfile b 0 R E
      (∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 2 → 0 ≤ (F x y).re) →
      (¬ ∃ (m : ℕ) (H : ℝ), m ≤ 4 ∧ 0 ≤ H ∧ H ≤ (3/4)^(N+3) ∧
        LocalSquareFactors (fun z : Fin 2 → ℂ ↦ F (z 0) (z 1)) (1/128) H 384 m) →
      b^2 ≤ K*(‖wienerVertical E‖+‖E‖^2) ∧ R (0,0) ≤ K*(N+2 : ℝ)^4*(‖wienerVertical E‖+‖E‖^2) := by
  obtain ⟨c,K,hc,hK,H⟩ := sheared_vertex_contact
  refine ⟨c,K,hc,hK,?_⟩
  intro N b R E hb hR F hn hfail
  obtain ⟨B,hB,he⟩ := larger_vertex_error E
  let f := shearedVertexProfile b R (wienerVertical E) B
  have hv (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 2) : f x y = F x y := by
    have hz : ‖((x : ℂ),(0 : ℂ))‖ ≤ 1 := max_le (by simpa using hx) (by simp)
    have hm : wienerCharacter ((x : ℂ),0) hz (seriesMonomial (0,0)) = 1 := by simp [wienerCharacter,bidiskMonomial]
    unfold f shearedVertexProfile conicPerturbation F vertexRemainderProfile
    dsimp only
    rw [← wienerCharacter_eval _ hz (vertexCutoff 4 R-b^2 • seriesMonomial (0,0)),map_sub,map_smul,hm,
      wienerCharacter_eval,show wienerEval (vertexCutoff 4 R) ((x : ℂ),0) = _ from by simpa using horizontalQuartic_real R x 0 (by simpa using hz),intervalPolyValue_real,
      he x y (by simpa using hx.trans (by norm_num : (1 : ℝ) ≤ 4)) (by simpa using hy.trans (by norm_num : (2 : ℝ) ≤ 4))]
    simp only [Complex.real_smul]; push_cast; ring
  obtain ⟨h₁,h₂⟩ := H N b R (wienerVertical E) B hb hR (fun x y hx hy ↦ by change 0 ≤ (f x y).re; rw [hv x y hx hy]; exact hn x y hx hy) (by
    rintro ⟨m,h,hm,hh,hh',hw⟩
    apply hfail
    refine ⟨m,h,hm,hh,hh',hw.congr_real (fun x hx ↦ ?_)⟩
    obtain ⟨hx',hy'⟩ := real_pair_components x hx
    exact hv _ _ (hx'.trans (by norm_num)) (hy'.trans (by norm_num)))
  have hh : ‖wienerVertical E‖+‖B‖^2 ≤ ‖wienerVertical E‖+‖E‖^2 :=
    add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hB 2)
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left hh hK.le),
    h₂.trans (mul_le_mul_of_nonneg_left hh (by positivity))⟩

theorem transverse_remainder_depth (N : ℕ) {δ : ℝ} (hd : δ ≤ 1/2) (R E : BidiskWiener) (hR : ‖R‖ ≤ 1/4096)
    (hn : ∀ x y : ℝ, ‖((x : ℂ),(y : ℂ))‖ ≤ 1/2 → 0 ≤ (vertexRemainderProfile 0 δ R E x y).re)
    (hfail : ¬ ∃ m ≤ 8*(N+5)+1, LocalSquareFactors
      (fun z : Fin 2 → ℂ ↦ vertexRemainderProfile 0 δ R E (z 0) (z 1))
      (1/16) ((3/4)^(N+3)) (384*9^(N+4)) m) :
    |δ| ≤ 2^40*(N+2 : ℝ)^2*(|R (0,0)|+(R (1,0))^2+‖wienerVertical E‖+‖E‖^2) := by
  obtain ⟨B,hB,he⟩ := larger_vertex_error E
  have hv (x y : ℝ) (hxy : ‖((x : ℂ),(y : ℂ))‖ ≤ 1/2) :
      transverseProfile δ R (wienerVertical E) B x y = vertexRemainderProfile 0 δ R E x y := by
    have hx : ‖(x : ℂ)‖ ≤ 4 := (le_max_left ..).trans (hxy.trans (by norm_num))
    have hy : ‖(y : ℂ)‖ ≤ 4 := (le_max_right ..).trans (hxy.trans (by norm_num))
    simp [transverseProfile,vertexRemainderProfile,he _ _ hx hy,add_assoc]
  have H := failed_transverse_depth N hd R (wienerVertical E) B hR (fun x y h ↦ (hv x y h) ▸ hn x y h) (by
    rintro ⟨m,hm,hw⟩
    apply hfail
    refine ⟨m,hm,hw.congr_real (fun x hx ↦ hv _ _ ?_)⟩
    apply max_le <;> rw [Complex.norm_real] <;> exact (norm_le_pi_norm x _).trans (hx.trans (by norm_num)))
  apply H.trans
  gcongr

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
