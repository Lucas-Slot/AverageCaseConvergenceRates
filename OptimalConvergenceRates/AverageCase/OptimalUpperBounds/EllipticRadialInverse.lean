import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticPhysicalTrace

/-! A uniformly bounded real holomorphic right inverse for the stationary radial change. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_radial_inverse {L q : ℝ} (hL : 0 < L) (hq : q ≤ 1/16)
    {G : ℂ × ℂ → ℂ} (hG : AnalyticOnNhd ℂ G (ball 0 L))
    (hb : ∀ x ∈ ball (0 : ℂ × ℂ) L, ‖G x‖ ≤ q)
    (hr : ∀ x ∈ ball (0 : ℂ × ℂ) L, x.2=conj x.1 → (G x).im=0) :
    ∃ J : ℂ × ℂ → ℂ × ℂ, AnalyticOnNhd ℂ J (ball 0 (L/2)) ∧ ∀ y ∈ ball (0 : ℂ × ℂ) (L/2),
      ‖J y‖ ≤ 2*‖y‖ ∧ (y.2=conj y.1 → (J y).2=conj (J y).1) ∧ ellipticRadialMap G (J y) = y := by
  let W (p : (ℂ × ℂ) × ℂ) := (1+p.2)⁻¹ • p.1
  let T (p : (ℂ × ℂ) × ℂ) := G (W p)
  have hlo {t : ℂ} (ht : ‖t‖ ≤ 1/2) : 1/2 ≤ ‖1+t‖ := by
    have H := norm_sub_norm_le (1:ℂ) (-t)
    rw [norm_one,norm_neg,sub_neg_eq_add] at H
    linarith
  have hn {t : ℂ} (ht : ‖t‖ ≤ 1/2) : 1+t ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hlo ht))
  have hW (y : ℂ × ℂ) {t : ℂ} (ht : ‖t‖ ≤ 1/2) : ‖W (y,t)‖ ≤ 2*‖y‖ := by
    have hi : ‖(1+t)⁻¹‖ ≤ 2 := by
      rw [norm_inv,←one_div,div_le_iff₀ (norm_pos_iff.mpr (hn ht))]
      linarith only [hlo ht]
    exact (norm_smul _ _).le.trans (mul_le_mul_of_nonneg_right hi (norm_nonneg y))
  have hmem {y : ℂ × ℂ} (hy : y ∈ ball 0 (L/2)) {t : ℂ} (ht : ‖t‖ ≤ 1/2) : W (y,t) ∈ ball 0 L :=
    mem_ball_zero_iff.mpr ((hW y ht).trans_lt (by linarith only [mem_ball_zero_iff.mp hy]))
  have hreal {y : ℂ × ℂ} (hy : y.2=conj y.1) {t : ℂ} (ht : t.im=0) : (W (y,t)).2=conj (W (y,t)).1 := by
    simp only [W,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_mul,map_inv₀,map_add,map_one,
      Complex.conj_eq_iff_im.mpr ht,hy]
  have hA (y : ℂ × ℂ) (hy : y ∈ ball 0 (L/2)) (t : ℂ) (ht : ‖t‖ ≤ 1/2) : AnalyticAt ℂ T (y,t) ∧ ‖T (y,t)‖ ≤ q := by
    have hW' : AnalyticAt ℂ W (y,t) := ((analyticAt_const.add analyticAt_snd).inv (hn ht)).smul analyticAt_fst
    exact ⟨(hG _ (hmem hy ht)).comp hW', hb _ (hmem hy ht)⟩
  obtain ⟨s,hs⟩ := elliptic_scalar_fixed_point isOpen_ball hq hA
  let J (y : ℂ × ℂ) := W (y,s y)
  have hhalf {y : ℂ × ℂ} (hy : y ∈ ball 0 (L/2)) : ‖s y‖ ≤ 1/2 :=
    (hs y hy).1.trans (hq.trans (by norm_num))
  refine ⟨J,fun y hy ↦ ((analyticAt_const.add (hs y hy).2.2.1).inv (hn (hhalf hy))).smul analyticAt_id,?_⟩
  intro y hy
  obtain ⟨hbs,hfix,_,hunique⟩ := hs y hy
  refine ⟨hW y (hhalf hy),?_,?_⟩
  · intro hyr
    apply hreal hyr
    let f (z : ℂ) := 1+T (y,z)
    have hfa : AnalyticOnNhd ℂ f (ball 0 (1/2)) := fun z hz ↦
      analyticAt_const.add ((hA y hy z (mem_ball_zero_iff.mp hz).le).1.comp (analyticAt_const.prod analyticAt_id))
    have hfn : NonnegativeDiameter f (1/2) := by
      intro r hr'
      have ht := (mem_ball_zero_iff.mp hr').le
      have hre := hr _ (hmem hy ht) (hreal hyr (Complex.ofReal_im r))
      have ht' := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hA y hy (r:ℂ) ht).2)).1
      change 0 ≤ (1:ℂ)+T (y,r)
      rw [Complex.nonneg_iff,Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,zero_add]
      exact ⟨by linarith,hre.symm⟩
    have hc : conj (s y) ∈ ball (0:ℂ) (1/2) := mem_ball_zero_iff.mpr (by rw [norm_conj]; linarith)
    have he := diskReflect_eq (by norm_num : (0:ℝ) < 1/2) hfa hfn hc
    simp only [diskReflect,f,map_add,map_one,Complex.conj_conj,hfix,add_right_inj] at he
    exact Complex.conj_eq_iff_im.mp (hunique _ (by rw [norm_conj]; linarith) he.symm)
  · change (1+G (W (y,s y))) • ((1+s y)⁻¹ • y) = y
    change G (W (y,s y)) = s y at hfix
    rw [hfix,smul_smul,mul_inv_cancel₀ (hn (hhalf hy)),one_smul]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
