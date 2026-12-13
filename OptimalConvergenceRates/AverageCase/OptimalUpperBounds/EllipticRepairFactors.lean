import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticRepairQuartic
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticQuinticSquares
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticRadialMultiplier

/-! # Restoring the analytic objective after elliptic quartic repair

The globally nonnegative quartic supplies bounded quadratic squares. A positive
radial multiplier releases a sextic reserve, which pairs with the quartic
reserve in the fixed-disk factorization of the full analytic remainder. -/

noncomputable section

open Set Metric Complex MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

set_option maxHeartbeats 850000 in
theorem elliptic_repair_factors {f : (Fin 2 → ℂ) → ℂ} (p₂ p₃ p₄ : MvPolynomial (Fin 2) ℝ)
    (hd₂ : p₂.totalDegree ≤ 4) (hd₃ : p₃.totalDegree ≤ 4) (hd₄ : p₄.totalDegree ≤ 4)
    {c₀ curv shift a b t M : ℝ} (hc₀ : 0 ≤ c₀) (hcurv : 0 ≤ curv) (hshift : 0 ≤ shift)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (ht₁ : t ≤ 1) (hM : 1 ≤ M)
    (hval : c₀ ≤ M) (hcurvM : curv ≤ M) (hκ : shift ≤ M)
    (hjets : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → eval x p₂ ≤ M ∧ eval x p₃ ≤ M ∧ eval x p₄ ≤ M)
    (h₂ : ∀ x, curv/2*squaredDistance 0 x ≤ eval x p₂)
    (h₄ : ∀ x, (4*a+3*b/t)*(squaredDistance 0 x)^2 ≤ eval x p₄)
    (hpos : ∀ x, 0 ≤ eval x (ellipticRepairQuartic (p₂+p₃+p₄) curv (4*a) shift))
    (E : BidiskWiener) (h₀ : wienerLow E=0) (hE : ‖E‖ ≤ Real.sqrt a * Real.sqrt b/4)
    (hf : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1/2 → f (realSlice x) =
      ((c₀+eval x p₂+eval x p₃+eval x p₄-t*squaredDistance 0 x*eval x p₃ : ℝ):ℂ) +
        wienerEval E ((x 0:ℂ),(x 1:ℂ))) :
    ∃ m ≤ 37, LocalSquareFactors f (1/2) shift
      (max (2*(18*M)^2) (5*(Real.sqrt (8*a)+Real.sqrt (9*b))^2)) m := by
  let r := squaredDistancePolynomial 0
  let s := ellipticRepairQuartic (p₂+p₃+p₄) curv (4*a) shift
  let d := C shift + (p₂-C (curv/2)*r) + (p₄-C (4*a+3*b/t)*r^2)
  let c := C c₀ + C (curv/2)*r
  have hr : r.totalDegree ≤ 2 := squaredDistance_degree _
  have hr₂ : (r^2).totalDegree ≤ 4 := (totalDegree_pow ..).trans (by omega)
  have hc : c.totalDegree ≤ 4 := (totalDegree_add ..).trans (max_le (by simp) ((totalDegree_mul ..).trans
    (by simp only [totalDegree_C,zero_add]; omega)))
  have hd : d.totalDegree ≤ 4 := by
    apply (totalDegree_add ..).trans (max_le _ _)
    · apply (totalDegree_add ..).trans (max_le (by simp) _)
      apply (totalDegree_sub ..).trans (max_le hd₂ _)
      exact (totalDegree_mul ..).trans (by simp only [totalDegree_C,zero_add]; omega)
    · apply (totalDegree_sub ..).trans (max_le hd₄ _)
      exact (totalDegree_mul ..).trans (by simpa only [totalDegree_C,zero_add] using hr₂)
  have hs : s.totalDegree ≤ 4 := ellipticRepairQuartic_degree
    ((totalDegree_add ..).trans (max_le ((totalDegree_add ..).trans (max_le hd₂ hd₃)) hd₄)) ..
  have hdpos (x) : 0 ≤ eval x d := by
    simp only [d,r,map_add,map_sub,map_mul,map_pow,eval_C,eval_squaredDistance]
    exact add_nonneg (add_nonneg hshift (sub_nonneg.mpr (h₂ x))) (sub_nonneg.mpr (h₄ x))
  have hcpos (x) : 0 ≤ eval x c := by
    simp only [c,r,map_add,map_mul,eval_C,eval_squaredDistance]
    positivity [squaredDistance_nonneg 0 x]
  have hM₀ := zero_le_one.trans hM
  have hM₄ : 4*M ≤ (2*M)^2 := by nlinarith only [mul_nonneg hM₀ (sub_nonneg.mpr hM)]
  have hcap (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ 2*(1/2:ℝ)) :
      eval x s ≤ (2*M)^2 ∧ eval x d ≤ (2*M)^2 ∧ eval x c ≤ (2*M)^2 := by
    have hx₁ : ‖x‖ ≤ 1 := by linarith only [hx]
    obtain ⟨hb₂,hb₃,hb₄⟩ := hjets x hx₁
    have hrad := squaredDistance_nonneg 0 x
    have hs₀ : 0 ≤ curv/2*squaredDistance 0 x := by positivity
    have hs₁ : 0 ≤ 4*a*(squaredDistance 0 x)^2 := by positivity
    have hs₂ : 0 ≤ (4*a+3*b/t)*(squaredDistance 0 x)^2 := by positivity
    have hxq (i : Fin 2) : (x i)^2 ≤ 1 := by
      simpa only [Real.norm_eq_abs,sq_abs] using pow_le_one₀ (n := 2) (norm_nonneg _) ((norm_le_pi_norm x i).trans hx₁)
    have hr₂' : squaredDistance 0 x ≤ 2 := by
      simp only [squaredDistance,Pi.zero_apply,sub_zero]
      linarith only [hxq 0,hxq 1]
    have hcur := mul_le_mul_of_nonneg_left hr₂' (show 0 ≤ curv/2 by positivity)
    simp only [s,d,c,r,ellipticRepairQuartic,map_add,map_sub,map_mul,map_pow,eval_C,eval_squaredDistance]
    exact ⟨by linarith only [hM₄,hb₂,hb₃,hb₄,hs₀,hs₁,hκ],
      by linarith only [hM₄,hb₂,hb₄,hs₀,hs₂,hκ,hM₀],
      by linarith only [hM₄,hcur,hval,hcurvM,hM₀]⟩
  let V := (18*M)^2
  obtain ⟨ms,hms,Hs⟩ := quartic_polynomial_factors hs hpos (by norm_num : (0:ℝ) ≤ 1/2)
    (show 0 ≤ 2*M by positivity) (fun x hx ↦ (hcap x hx).1)
  obtain ⟨md,hmd,Hd⟩ := quartic_polynomial_factors hd hdpos (by norm_num : (0:ℝ) ≤ 1/2)
    (show 0 ≤ 2*M by positivity) (fun x hx ↦ (hcap x hx).2.1)
  obtain ⟨mc,hmc,Hc⟩ := quartic_polynomial_factors hc hcpos (by norm_num : (0:ℝ) ≤ 1/2)
    (show 0 ≤ 2*M by positivity) (fun x hx ↦ (hcap x hx).2.2)
  have hV : (9*(2*M))^2 = V := by dsimp only [V]; ring
  rw [hV] at Hs Hd Hc
  have Hs' := Hs.elliptic_radial_unit ht.le ht₁
  have Hd' := Hd.elliptic_radial_mul ht.le ht₁
  have Hsd := Hs'.combine Hd' (b := fun z ↦
    (1-(t:ℂ)*ellipticRadialPolynomial z)*complexPolynomialValue s z +
    (t:ℂ)*ellipticRadialPolynomial z*complexPolynomialValue d z) (fun _ _ ↦ rfl)
  have Hbase := Hsd.combine Hc (b := fun z ↦
    (1-(t:ℂ)*ellipticRadialPolynomial z)*complexPolynomialValue s z +
    (t:ℂ)*ellipticRadialPolynomial z*complexPolynomialValue d z + complexPolynomialValue c z)
    (fun _ _ ↦ rfl)
  have HE := elliptic_quintic_squares E h₀ ha hb hE (by norm_num : (1/2:ℝ)<1)
  have Hall := Hbase.combine HE (b := fun z ↦ f z+(shift:ℂ)) (by
    intro x hx
    rw [hf x hx]
    simp only [ellipticRadialPolynomial_real,complexPolynomialValue_real,s,d,c,r,ellipticRepairQuartic,
      map_add,map_sub,map_mul,map_pow,eval_C,eval_squaredDistance,realSlice,squaredDistance,Pi.zero_apply,sub_zero]
    push_cast
    field_simp [show (t:ℂ) ≠ 0 by exact_mod_cast ht.ne']
    <;> ring)
  have hVpos : 0 ≤ V := sq_nonneg _
  rw [max_eq_right hVpos,max_eq_left (show V ≤ 2*V by linarith),
    max_eq_left (show V ≤ 2*V by linarith)] at Hall
  obtain ⟨v,hv,he⟩ := Hall
  exact ⟨_,by omega,v,hv,fun x hx ↦ by simpa only [Complex.ofReal_zero,add_zero] using he x hx⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
