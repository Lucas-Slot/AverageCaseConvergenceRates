import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TwoLineQuintics
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TwoAxisWienerDivision

/-! Division of analytic series at two shallow angular minima. Transverse
velocities contain the ratio of the two depths only for the opposite line. -/

noncomputable section
open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

set_option maxHeartbeats 600000 in
theorem two_line_wiener_division {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) :
    ∃ ε C₀ : ℝ, 0 < ε ∧ 0 < C₀ ∧ ∀ {a b c α β : ℝ}, 0 < a → 0 < b → a+b ≤ ε →
      κ ≤ c → |c| ≤ K → |α| ≤ K → |β| ≤ K →
      let g := homogeneousGradient 4 (twoLineQuartic a b c α β)
      ∃ U V : BidiskWiener →L[ℝ] BidiskWiener, ∀ F,
        wienerMul g.1 (U F)+wienerMul g.2 (V F)+wienerLow F=F ∧
        (∀ W ∈ ({U,V}:Set (BidiskWiener →L[ℝ] BidiskWiener)),
          ‖W F‖ ≤ C₀*(‖F‖+a⁻¹*‖wienerLine F‖+b⁻¹*‖wienerVertical F‖)) ∧
        ‖wienerLine (V F)‖ ≤ C₀*(‖F‖+a/b*‖wienerVertical F‖) ∧
        ‖wienerVertical (U F)‖ ≤ C₀*(‖F‖+b/a*‖wienerLine F‖) := by
  obtain ⟨ε,D,hε,hD,H⟩ := two_line_quintics hκ hK
  let C₀ := max (3*D) (1/(2*κ))
  have hC : 0 < C₀ := (by positivity : 0 < 3*D).trans_le (le_max_left ..)
  refine ⟨ε,C₀,hε,hC,?_⟩
  intro a b c α β ha hb hsum hc hck hα hβ g
  let Q := twoLineQuartic a b c α β
  let S (e : Bool) := C ((8*c)⁻¹)*twoLineSyzygyX e a b c α β
  let T (e : Bool) := C ((8*c)⁻¹)*twoLineSyzygyY e a b c α β
  obtain ⟨u,v,hd,hb',hs,hcol⟩ := H ha hb hsum hc hck hα hβ
  have hc' := hκ.trans_le hc
  have hQ : Q.natDegree ≤ 4 := by
    dsimp [Q,twoLineQuartic]
    apply (natDegree_add_le ..).trans (max_le _ (by simp))
    apply (natDegree_add_le ..).trans (max_le _ ((natDegree_C_mul_le ..).trans (by simp)))
    apply (natDegree_add_le ..).trans (max_le _ ((natDegree_C_mul_le ..).trans (by simp)))
    apply (natDegree_add_le ..).trans (max_le _ _) <;> apply (natDegree_C_mul_le ..).trans <;> simp
  let w := homogeneousWiener 2
  have hw (p : ℝ[X]) (hp : p.natDegree ≤ 2) (hb : ∀ j, |p.coeff j| ≤ D) : ‖w p‖ ≤ 3*D := by
    simpa only [w,Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num] using (homogeneousWiener_estimate 2 p hp hD.le hb).1
  let x := fun i ↦ w (u i)
  let y := fun i ↦ w (v i)
  let s := fun e ↦ w (S e)
  let t := fun e ↦ w (T e)
  have hx i := hw (u i) (hd i).1 (fun j ↦ (hb' i j).1)
  have hy i := hw (v i) (hd i).2 (fun j ↦ (hb' i j).2)
  have hs' e := hw (S e) (hs e).1 (fun j ↦ ((hs e).2.2 j).1)
  have ht' e := hw (T e) (hs e).2.1 (fun j ↦ ((hs e).2.2 j).2)
  let col (p : Fin 6 → ℝ[X]) (r : Bool → ℝ[X]) (i : Fin 6) := p i+
    (if i.val=5 then C a⁻¹*r true else if i.val=0 then C b⁻¹*r false else 0)
  have he (p r i) : w (col p r i)=twoAxisColumn (fun j ↦ w (p j)) (fun e ↦ w (r e)) a⁻¹ b⁻¹ i := by
    unfold col twoAxisColumn; split_ifs <;> simp [w,← smul_eq_C_mul]
  have hcdeg (p r i) (hp : (p i : ℝ[X]).natDegree ≤ 2) (hr : ∀ e, (r e : ℝ[X]).natDegree ≤ 2) :
      (col p r i).natDegree ≤ 2 := by
    unfold col
    split_ifs <;> first | exact (natDegree_add_le ..).trans (max_le hp ((natDegree_C_mul_le ..).trans (hr _))) | simpa using hp
  have hcol' (i : Fin 6) : wienerMul g.1 (twoAxisColumn x s a⁻¹ b⁻¹ i)+
      wienerMul g.2 (twoAxisColumn y t a⁻¹ b⁻¹ i)=seriesMonomial (i.val,5-i.val) := by
    change wienerMul (homogeneousGradient 4 Q).1 _ + wienerMul (homogeneousGradient 4 Q).2 _ = _
    rw [homogeneousGradient_quartic Q hQ,← he u S,← he v T]
    rw [homogeneousWiener_mul _ _ _ _ ((natDegree_derivative_le ..).trans (by omega))
        (hcdeg u S i (hd i).1 (fun e ↦ (hs e).1)),
      homogeneousWiener_mul _ _ _ _ (transverseQuarticDerivative_degree hQ)
        (hcdeg v T i (hd i).2 (fun e ↦ (hs e).2.1)),← map_add,hcol,X_pow_eq_monomial,homogeneousWiener_monomial,one_smul]
  have h₃ : 0 ≤ 3*D := by positivity
  let U := twoAxisLift x s a⁻¹ b⁻¹ h₃ hx
  let V := twoAxisLift y t a⁻¹ b⁻¹ h₃ hy
  have hC₁ : 3*D ≤ C₀ := le_max_left .. 
  have hcross : |(8*c)⁻¹| * 4 ≤ C₀ := by
    rw [abs_inv,abs_of_pos (by positivity : 0 < 8*c)]
    apply le_trans _ (le_max_right ..)
    rw [mul_comm,← div_eq_mul_inv]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  have hbound {w' : Fin 6 → BidiskWiener} {r : Bool → BidiskWiener} (h : ∀ i, ‖w' i‖ ≤ 3*D)
      (hr : ∀ e, ‖r e‖ ≤ 3*D) (F : BidiskWiener) : ‖twoAxisLift w' r a⁻¹ b⁻¹ h₃ h F‖ ≤
      C₀*(‖F‖+a⁻¹*‖wienerLine F‖+b⁻¹*‖wienerVertical F‖) := by
    apply (twoAxisLift_bounds w' r (inv_nonneg.mpr ha.le) (inv_nonneg.mpr hb.le) h₃ h F).1.trans
    change 3*D*‖F‖+a⁻¹*‖r true‖*‖wienerLine F‖+b⁻¹*‖r false‖*‖wienerVertical F‖ ≤ _
    rw [mul_add,mul_add]
    apply add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC₁ (norm_nonneg _)) _) _
    · calc _ = ‖r true‖*(a⁻¹*‖wienerLine F‖) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right ((hr true).trans hC₁) (by positivity)
    · calc _ = ‖r false‖*(b⁻¹*‖wienerVertical F‖) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right ((hr false).trans hC₁) (by positivity)
  have hty : (twoLineSyzygyY true a b c α β).coeff 2=0 := by
    simpa using congrArg Prod.snd (twoLineSyzygy_values true a b c α β).1
  have hsx : (twoLineSyzygyX false a b c α β).coeff 0=0 := by
    simpa using congrArg Prod.fst (twoLineSyzygy_values false a b c α β).2
  have hty' : (twoLineSyzygyY false a b c α β).coeff 2=4*a := by
    simpa using congrArg Prod.snd (twoLineSyzygy_values false a b c α β).1
  have hsx' : (twoLineSyzygyX true a b c α β).coeff 0=4*b := by
    simpa using congrArg Prod.fst (twoLineSyzygy_values true a b c α β).2
  have ht₀ : wienerLine (t true)=0 := by
    rw [show t true=homogeneousWiener 2 (T true) from rfl,wienerLine_homogeneous _ (hs true).2.1]
    simp only [T,coeff_C_mul,hty,mul_zero,zero_smul]
  have hs₀ : wienerVertical (s false)=0 := by
    rw [show s false=homogeneousWiener 2 (S false) from rfl,wienerVertical_homogeneous]
    simp only [S,coeff_C_mul,hsx,mul_zero,zero_smul]
  have ht₁ : ‖wienerLine (t false)‖ ≤ C₀*a := by
    rw [show t false=homogeneousWiener 2 (T false) from rfl,wienerLine_homogeneous _ (hs false).2.1]
    rw [show (T false).coeff 2=(8*c)⁻¹*(4*a) by dsimp only [T]; rw [coeff_C_mul,hty'],norm_smul,Real.norm_eq_abs,abs_mul,
      abs_of_pos (mul_pos (by norm_num) ha)]
    simpa only [show ‖seriesMonomial (2,0)‖=1 by simp,mul_one,mul_assoc] using mul_le_mul_of_nonneg_right hcross ha.le
  have hs₁ : ‖wienerVertical (s true)‖ ≤ C₀*b := by
    rw [show s true=homogeneousWiener 2 (S true) from rfl,wienerVertical_homogeneous]
    rw [show (S true).coeff 0=(8*c)⁻¹*(4*b) by dsimp only [S]; rw [coeff_C_mul,hsx'],norm_smul,Real.norm_eq_abs,abs_mul,
      abs_of_pos (mul_pos (by norm_num) hb)]
    simpa only [show ‖seriesMonomial (0,2)‖=1 by simp,mul_one,mul_assoc] using mul_le_mul_of_nonneg_right hcross hb.le
  refine ⟨U,V,fun F ↦ ⟨twoAxisLift_divides g.1 g.2 x y s t a⁻¹ b⁻¹ h₃ hx hy hcol' F,?_,?_,?_⟩⟩
  · intro W hW
    rcases hW with rfl|h'
    · exact hbound hx hs' F
    · obtain rfl : W=V := h'; exact hbound hy ht' F
  · have H' := (twoAxisLift_bounds y t (inv_nonneg.mpr ha.le) (inv_nonneg.mpr hb.le) h₃ hy F).2 true
    change ‖wienerLine (V F)‖ ≤ 3*D*‖F‖+a⁻¹*‖wienerLine (t true)‖*‖wienerLine F‖+
      b⁻¹*‖wienerLine (t false)‖*‖wienerVertical F‖ at H'
    simp only [ht₀,norm_zero,mul_zero,zero_mul,add_zero] at H'
    apply H'.trans
    have hh := mul_le_mul_of_nonneg_right ht₁ (mul_nonneg (inv_nonneg.mpr hb.le) (norm_nonneg (wienerVertical F)))
    rw [div_eq_mul_inv]
    nlinarith only [hh,mul_le_mul_of_nonneg_right hC₁ (norm_nonneg F)]
  · have H' := (twoAxisLift_bounds x s (inv_nonneg.mpr ha.le) (inv_nonneg.mpr hb.le) h₃ hx F).2 false
    change ‖wienerVertical (U F)‖ ≤ 3*D*‖F‖+a⁻¹*‖wienerVertical (s true)‖*‖wienerLine F‖+
      b⁻¹*‖wienerVertical (s false)‖*‖wienerVertical F‖ at H'
    simp only [hs₀,norm_zero,mul_zero,zero_mul,add_zero] at H'
    apply H'.trans
    have hh := mul_le_mul_of_nonneg_right hs₁ (mul_nonneg (inv_nonneg.mpr ha.le) (norm_nonneg (wienerLine F)))
    rw [div_eq_mul_inv]
    nlinarith only [hh,mul_le_mul_of_nonneg_right hC₁ (norm_nonneg F)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
