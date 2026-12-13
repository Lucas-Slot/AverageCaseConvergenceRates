import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TwoLineSyzygies

/-! Uniform mixed columns and the two depth-dependent pure columns. The
expensive terms retain their exact quadratic coefficients on both axes. -/

noncomputable section
open Matrix Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem two_line_quintics {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ∀ {a b c α β : ℝ}, 0 < a → 0 < b → a+b ≤ ε →
      κ ≤ c → |c| ≤ K → |α| ≤ K → |β| ≤ K →
      let q := twoLineQuartic a b c α β
      let S (e : Bool) := C ((8*c)⁻¹)*twoLineSyzygyX e a b c α β
      let T (e : Bool) := C ((8*c)⁻¹)*twoLineSyzygyY e a b c α β
      ∃ U V : Fin 6 → ℝ[X], (∀ i, (U i).natDegree ≤ 2 ∧ (V i).natDegree ≤ 2) ∧
        (∀ i j, |(U i).coeff j| ≤ D ∧ |(V i).coeff j| ≤ D) ∧
        (∀ e, (S e).natDegree ≤ 2 ∧ (T e).natDegree ≤ 2 ∧
          ∀ j, |(S e).coeff j| ≤ D ∧ |(T e).coeff j| ≤ D) ∧
        ∀ i, q.derivative*(U i+(if i.val=5 then C a⁻¹*S true else if i.val=0 then C b⁻¹*S false else 0))+
          transverseQuarticDerivative q*(V i+(if i.val=5 then C a⁻¹*T true else if i.val=0 then C b⁻¹*T false else 0))=X^i.val := by
  obtain ⟨ε,J,hε,hJ,H⟩ := two_line_mixed_preimages hK hκ
  let B := 32*K^2
  let N := (8*κ)⁻¹
  let D := (1+N)*(J*B+4*K+1)
  have hK' := zero_lt_one.trans_le hK
  have hB : 0 < B := by dsimp [B]; positivity
  have hB₁ : 1 ≤ B := by dsimp [B]; nlinarith [one_le_pow₀ hK (n := 2)]
  have hN : 0 < N := by dsimp [N]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨min 1 ε,D,lt_min zero_lt_one hε,hD,?_⟩
  intro a b c α β ha hb hsum hc hck hα hβ q S T
  have hsmall := hsum.trans (min_le_left ..)
  have hc' := hκ.trans_le hc
  have hs := H ha.le hb.le (hsum.trans (min_le_right ..)) hc hck hα hβ hB
  have hbase (e) := twoLineSyzygy_bounds hK ha.le hb.le (by linarith : a ≤ 1) (by linarith : b ≤ 1) hck hα hβ e
  have hn : |(8*c)⁻¹| ≤ N := by
    rw [abs_inv,abs_of_pos (by positivity : 0 < 8*c)]
    exact inv_anti₀ (by positivity : 0 < 8*κ) (by linarith)
  have hD₁ : J*B ≤ D := by dsimp only [D]; nlinarith [mul_nonneg hN.le (by positivity : 0 ≤ J*B+4*K+1)]
  have hD₂ : N*(J*B) ≤ D := by dsimp only [D]; nlinarith only [hN,hK',mul_pos hN hK',mul_pos hJ hB]
  have hD₃ : N*(4*K) ≤ D := by dsimp only [D]; nlinarith only [hN,hK',mul_pos hJ hB,mul_pos hN (mul_pos hJ hB)]
  have hscale {p : ℝ[X]} {L : ℝ} (hp : ∀ j, |p.coeff j| ≤ L) (j : ℕ) :
      |(C ((8*c)⁻¹)*p).coeff j| ≤ N*L := by
    rw [coeff_C_mul,abs_mul]
    exact mul_le_mul hn (hp j) (abs_nonneg _) hN.le
  let target (i : Fin 6) : Fin 4 → ℝ := if i.val=5 then twoLineCorrection true a b c α β
    else if i.val=0 then twoLineCorrection false a b c α β else Pi.single ⟨min 3 (4-i.val),by omega⟩ 1
  have ht (i j) : |target i j| ≤ B := by
    unfold target
    split_ifs
    · exact (hbase true).2.2.2 j
    · exact (hbase false).2.2.2 j
    · simp [Pi.single_apply]; split_ifs <;> simp [hB₁,hB.le]
  choose u v hu hv hcoeff hid using fun i ↦ hs (target i) (ht i)
  let scale (i : Fin 6) := if i.val=5 ∨ i.val=0 then C ((8*c)⁻¹) else (1:ℝ[X])
  have hdg (i : Fin 6) (p : ℝ[X]) (h : p.natDegree ≤ 2) : (scale i*p).natDegree ≤ 2 := by
    unfold scale; split_ifs
    · exact (natDegree_C_mul_le ..).trans h
    · simpa using h
  have hcoef (i : Fin 6) (p : ℝ[X]) (h : ∀ j, |p.coeff j| ≤ J*B) (j) : |(scale i*p).coeff j| ≤ D := by
    unfold scale; split_ifs
    · exact (hscale h j).trans hD₂
    · simpa using (h j).trans hD₁
  refine ⟨fun i ↦ scale i*u i,fun i ↦ scale i*v i,fun i ↦ ⟨hdg i _ (hu i),hdg i _ (hv i)⟩,
    fun i j ↦ ⟨hcoef i _ (fun j ↦ (hcoeff i j).1) j,hcoef i _ (fun j ↦ (hcoeff i j).2) j⟩,?_,?_⟩
  · intro e
    exact ⟨(natDegree_C_mul_le ..).trans (hbase e).1,(natDegree_C_mul_le ..).trans (hbase e).2.1,
      fun j ↦ ⟨(hscale (fun j ↦ ((hbase e).2.2.1 j).1) j).trans hD₃,
        (hscale (fun j ↦ ((hbase e).2.2.1 j).2) j).trans hD₃⟩⟩
  · intro i
    have Hpure (e : Bool) (hj : i.val=(if e then 5 else 0)) (ht' : target i=twoLineCorrection e a b c α β) :
        q.derivative*(C ((8*c)⁻¹)*u i+C (if e then a else b)⁻¹*S e)+
        transverseQuarticDerivative q*(C ((8*c)⁻¹)*v i+C (if e then a else b)⁻¹*T e)=X^i.val := by
      have hh := hid i
      rw [ht'] at hh
      have hz : (if e then a else b) ≠ 0 := by cases e <;> simp [ha.ne',hb.ne']
      have h8 : 8*c ≠ 0 := by positivity
      calc _ = C ((8*c)⁻¹)*(q.derivative*u i+transverseQuarticDerivative q*v i)+
            C ((8*c)⁻¹)*C (if e then a else b)⁻¹*(q.derivative*twoLineSyzygyX e a b c α β+
              transverseQuarticDerivative q*twoLineSyzygyY e a b c α β) := by dsimp only [S,T]; ring
           _ = _ := by
             rw [hh,twoLineSyzygy_identity,← mul_assoc,← map_mul,← map_mul]
             simp only [inv_mul_cancel_right₀ hz,hj]
             rw [← mul_add,add_sub_cancel,← mul_assoc,← map_mul,inv_mul_cancel₀ h8,map_one,one_mul]
    by_cases h₅ : i.val=5
    · simpa only [scale,h₅,true_or,ite_true] using Hpure true h₅ (by simp [target,h₅])
    by_cases h₀ : i.val=0
    · simpa only [scale,h₀,h₅,show (0:ℕ)≠5 by decide,or_true,ite_true,ite_false,Bool.false_eq_true] using
        Hpure false h₀ (by unfold target; rw [if_neg h₅,if_pos h₀])
    simp only [scale,h₅,h₀,or_self,ite_false,add_zero,one_mul]
    exact (hid i).trans (by
      fin_cases i <;> first | exact (h₅ rfl).elim | exact (h₀ rfl).elim | norm_num [target,twoLineTarget,Pi.single_apply])

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
