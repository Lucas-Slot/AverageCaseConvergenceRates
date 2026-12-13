import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveUnit

/-! A uniformly bounded real square decomposition of an analytic quadratic
form near the identity in any hard dimension. Pairing the two directions
`xᵢ ± xⱼ` gives positive units with a fixed holomorphic square-root branch. -/

noncomputable section
open Set Complex Finset
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem analytic_hard_matrix_squares {n : ℕ} (hn : 0 < n) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} {T : ℝ} (hT : 0 ≤ T)
    (A : Fin n → Fin n → E → ℂ) (v : Fin n → E → ℂ)
    (hA : ∀ i j, AnalyticOnNhd ℂ (A i j) U) (hv : ∀ i, AnalyticOnNhd ℂ (v i) U)
    (hnear : ∀ i j z, z ∈ U → ‖A i j z-(if i=j then 1 else 0)‖ ≤ 1/(2*(n:ℝ)))
    (hbound : ∀ i z, z ∈ U → ‖v i z‖ ≤ T) :
    ∃ p q : Fin n → Fin n → E → ℂ,
      (∀ i j, AnalyticOnNhd ℂ (p i j) U ∧ AnalyticOnNhd ℂ (q i j) U) ∧
      ∀ z ∈ U,
        (∑ i, ∑ j, ((p i j z)^2+(q i j z)^2)) = ∑ i, ∑ j, A i j z*v i z*v j z ∧
        (∀ i j, ‖p i j z‖^2 ≤ 2*T^2 ∧ ‖q i j z‖^2 ≤ 2*T^2) ∧
        ((∀ i j, (A i j z).im=0) → (∀ i, (v i z).im=0) →
          ∀ i j, (p i j z).im=0 ∧ (q i j z).im=0) := by
  classical
  let t : ℝ := 1/(4*(n:ℝ))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t ≤ 1/4 := by
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    dsimp [t]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  let b (i j : Fin n) (z : E) := (A i j z-(if i=j then 1 else 0))/4
  have hb (i j : Fin n) (z : E) (hz : z ∈ U) : ‖b i j z‖ ≤ t/2 := by
    simp only [b,norm_div]
    norm_num
    calc _ ≤ (1/(2*(n:ℝ)))/4 := by gcongr; exact hnear i j z hz
         _ = _ := by dsimp [t]; ring
  have hunit (w : ℂ) (hw : ‖w‖ ≤ t/2) : 0 < ((t:ℂ)+w).re ∧ ‖(t:ℂ)+w‖ ≤ 1/2 := by
    have h := abs_le.mp ((abs_re_le_norm w).trans hw)
    constructor
    · simp only [add_re,ofReal_re]; linarith
    · apply (norm_add_le ..).trans
      rw [Complex.norm_real,Real.norm_of_nonneg ht.le]
      linarith
  have hba (i j : Fin n) : AnalyticOnNhd ℂ (b i j) U :=
    fun z hz ↦ ((hA i j z hz).sub analyticAt_const).div_const
  have Hunit (i j : Fin n) (e : ℝ) (he : |e|=1) :
      ∃ w : E → ℂ, AnalyticOnNhd ℂ w U ∧ ∀ z ∈ U,
        (w z)^2=(t:ℂ)+(e:ℂ)*b i j z ∧ ‖w z‖^2 ≤ 1/2 ∧
        ((A i j z).im=0 → (w z).im=0) := by
    have H (z) (hz : z ∈ U) := hunit ((e:ℂ)*b i j z) (by
      simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs,he] using hb i j z hz)
    obtain ⟨w,hw,hs,hnorm,hre⟩ := analytic_sqrt_unit (f := fun z ↦ (t:ℂ)+(e:ℂ)*b i j z)
      (fun z hz ↦ analyticAt_const.add (analyticAt_const.mul (hba i j z hz)))
      (fun z hz ↦ (H z hz).1)
    refine ⟨w,hw,fun z hz ↦ ⟨hs z hz,(hnorm z hz).le.trans (H z hz).2,?_⟩⟩
    intro him
    apply hre z hz
    have hreal : (b i j z).im=0 := by
      by_cases hij : i=j
      · subst j; simp [b,Complex.sub_im,him]
      · simp [b,hij,him]
    simp [add_im,mul_im,hreal]
  choose up huPos using fun i j ↦ Hunit i j 1 (by norm_num)
  choose un huNeg using fun i j ↦ Hunit i j (-1) (by norm_num)
  let p (i j : Fin n) (z : E) := up i j z*(v i z+v j z)
  let q (i j : Fin n) (z : E) := un i j z*(v i z-v j z)
  refine ⟨p,q,fun i j ↦ ⟨fun z hz ↦ ((huPos i j).1 z hz).mul ((hv i z hz).add (hv j z hz)),
    fun z hz ↦ ((huNeg i j).1 z hz).mul ((hv i z hz).sub (hv j z hz))⟩,?_⟩
  intro z hz
  have he (i j : Fin n) : (p i j z)^2+(q i j z)^2 =
      (2*(t:ℂ)*(v i z)^2+2*(t:ℂ)*(v j z)^2) +
      (A i j z*v i z*v j z-(if i=j then (v i z)^2 else 0)) := by
    simp only [p,q,mul_pow,((huPos i j).2 z hz).1,((huNeg i j).2 z hz).1,b]
    by_cases h : i=j
    · subst j; simp; ring
    · simp [h]; ring
  have htN : (n:ℂ)*(4*(t:ℂ))=1 := by dsimp [t]; push_cast; field_simp
  constructor
  · simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    simp_rw [← Finset.mul_sum]
    linear_combination (∑ i, (v i z)^2)*htN
  constructor
  · intro i j
    have hn₁ := (norm_add_le (v i z) (v j z)).trans (add_le_add (hbound i z hz) (hbound j z hz))
    have hn₂ := (norm_sub_le (v i z) (v j z)).trans (add_le_add (hbound i z hz) (hbound j z hz))
    have H (w y : ℂ) (hw : ‖w‖^2 ≤ 1/2) (hy : ‖y‖ ≤ T+T) : ‖w*y‖^2 ≤ 2*T^2 := by
      rw [norm_mul,mul_pow]
      exact (mul_le_mul hw (pow_le_pow_left₀ (norm_nonneg _) hy 2) (sq_nonneg _) (by norm_num)).trans_eq (by ring)
    exact ⟨H _ _ ((huPos i j).2 z hz).2.1 hn₁,H _ _ ((huNeg i j).2 z hz).2.1 hn₂⟩
  · intro har hvr i j
    simp [p,q,mul_im,add_im,sub_im,((huPos i j).2 z hz).2.2 (har i j),
      ((huNeg i j).2 z hz).2.2 (har i j),hvr]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
