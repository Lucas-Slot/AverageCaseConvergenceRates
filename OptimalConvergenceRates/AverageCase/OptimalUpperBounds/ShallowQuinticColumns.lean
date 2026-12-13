import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShallowSyzygy

/-! Uniform and line-singular parts of all six quadratic preimages. -/

noncomputable section
open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem shallow_quintic_columns {m a b c η K : ℝ} (hK : 1 ≤ K) (hη : 0 < η) (ha : η ≤ a)
    (hell : 4*η^2 ≤ 4*a*c-b^2) (ha' : |a| ≤ K) (hb : |b| ≤ K) (hc : |c| ≤ K)
    (hm : 0 < m) (hm' : m ≤ 1) (hsmall : 2220*K^4*m ≤ η^5) :
    let J := ((Fintype.card (Equiv.Perm (Fin 5)):ℝ)*(4*K)^5)/η^5
    let D := (1+4*K/η)*(J+1)
    let Q := shallowQuartic m a b c
    ∃ (u v : Fin 6 → ℝ[X]) (s t : ℝ[X]), (∀ i, (u i).natDegree ≤ 1 ∧ (v i).natDegree ≤ 2) ∧
      s.natDegree ≤ 2 ∧ t.natDegree ≤ 1 ∧
      (∀ i j, |(u i).coeff j| ≤ D ∧ |(v i).coeff j| ≤ D) ∧
      (∀ j, |s.coeff j| ≤ D ∧ |t.coeff j| ≤ D) ∧
      ∀ i : Fin 6, Q.derivative*(u i+(if i.val=5 then C m⁻¹*s else 0)) +
        transverseQuarticDerivative Q*(v i+(if i.val=5 then C m⁻¹*t else 0))=X^i.val := by
  intro J D Q
  have H := shallow_line_division hK hη ha hell ha' hb hc hm.le hm' hsmall
  choose u v hdu hdv hv he using H
  let α := 3*b/(2*a)
  let β := 2*c/a
  let corr (w : Fin 5 → ℝ[X]) := -(C α*w 4+C β*w 3)
  let s := C ((8*a)⁻¹)*shallowSyzygyX a b c
  let t := C ((8*a)⁻¹)*shallowSyzygyY a b
  have ha₀ := hη.trans_le ha
  have hK₀ := zero_le_one.trans hK
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hKη : 0 ≤ K/η := div_nonneg hK₀ hη.le
  have hDe : D=(1+4*(K/η))*(J+1) := by dsimp [D]; ring
  have hDJ : J ≤ D := by rw [hDe]; nlinarith only [hJ,hKη,mul_nonneg hKη hJ]
  have hDη : K/η ≤ D := by rw [hDe]; nlinarith only [hJ,hKη,mul_nonneg hKη hJ]
  have haα : |α| ≤ 2*(K/η) := by
    rw [show |α|=3*|b|/(2*a) by simp [α,abs_div,abs_mul,abs_of_pos ha₀]]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (by positivity)).trans
    apply (div_le_div_of_nonneg_left (by positivity) (show 0 < 2*η by positivity)
      (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ)≤2))).trans
    apply (div_le_iff₀ (by positivity : 0 < 2*η)).mpr
    field_simp; linarith
  have hbβ : |β| ≤ 2*(K/η) := by
    rw [show |β|=2*|c|/a by simp [β,abs_div,abs_mul,abs_of_pos ha₀]]
    calc _ ≤ (2*K)/a := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) ha₀.le
         _ ≤ (2*K)/η := div_le_div_of_nonneg_left (by positivity) hη ha
         _ = _ := by ring
  have corr_bound (w : Fin 5 → ℝ[X]) (hw : ∀ i j, |(w i).coeff j| ≤ J) (j : ℕ) :
      |(corr w).coeff j| ≤ D := by
    simp only [corr,coeff_neg,coeff_add,coeff_C_mul,abs_neg]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    have h₁ := mul_le_mul haα (hw 4 j) (abs_nonneg _) (by positivity)
    have h₂ := mul_le_mul hbβ (hw 3 j) (abs_nonneg _) (by positivity)
    rw [hDe]
    nlinarith only [h₁,h₂,hJ,hKη]
  have corr_degree (w : Fin 5 → ℝ[X]) {d : ℕ} (hw : ∀ i, (w i).natDegree ≤ d) :
      (corr w).natDegree ≤ d := by
    dsimp only [corr]
    rw [natDegree_neg]
    exact (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans (hw 4)) ((natDegree_C_mul_le ..).trans (hw 3)))
  obtain ⟨hs,ht,hb'⟩ := shallow_syzygy_bounds hK hη ha ha' hb hc
  refine ⟨Fin.lastCases (corr u) u,Fin.lastCases (corr v) v,s,t,?_,hs,ht,?_,?_,?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.lastCases_last] using And.intro (corr_degree u hdu) (corr_degree v hdv)
    · simpa only [Fin.lastCases_castSucc] using And.intro (hdu j) (hdv j)
  · intro i
    refine Fin.lastCases (fun j ↦ ?_) (fun i j ↦ ?_) i
    · simpa only [Fin.lastCases_last] using And.intro (corr_bound u (fun i j ↦ (hv i j).1) j) (corr_bound v (fun i j ↦ (hv i j).2) j)
    · simpa only [Fin.lastCases_castSucc] using And.intro ((hv i j).1.trans hDJ) ((hv i j).2.trans hDJ)
  · intro j
    exact ⟨(hb' j).1.trans hDη,(hb' j).2.trans hDη⟩
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.lastCases_last,Fin.val_last,if_true] using
        shallow_pure_preimage ha₀.ne' hm.ne' (u 4) (v 4) (u 3) (v 3) (he 4) (he 3)
    · simpa only [Fin.lastCases_castSucc,Fin.val_castSucc,if_neg (by omega : j.val ≠ 5),add_zero] using he j

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
