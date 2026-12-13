import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellPacketSquares
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellAnalyticPackets
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LocalSquareFactors

/-! # Local square factors of the physical separated quadratic packets -/

noncomputable section

open Set Metric
open scoped ComplexOrder ComplexConjugate

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds


theorem horizontal_local_three_square_product {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {r B D : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hf : LocalSquareFactors f r 0 B 3)
    (hg : LocalSquareFactors g r 0 D 3) :
    LocalSquareFactors (fun z ↦ f z*g z) r 0 (9*B*D) 4 := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,hh⟩ := hg
  let P (z : Fin n → ℂ) (i : Fin 3) := p i z
  let Q (z : Fin n → ℂ) (i : Fin 3) := q i z
  refine ⟨fun i z ↦ horizontalPacketSquareProduct (P z) (Q z) i,?_,?_⟩
  · intro j z hz
    refine ⟨horizontalPacketSquareProduct_analytic (U:=closedBall 0 r) (p:=P) (q:=Q)
      (fun i w hw ↦ (hp i w (mem_closedBall_zero_iff.mp hw)).1)
      (fun i w hw ↦ (hq i w (mem_closedBall_zero_iff.mp hw)).1) j z (mem_closedBall_zero_iff.mpr hz),?_⟩
    have H := horizontalPacketSquareProduct_norm (p:=P z) (q:=Q z)
      (fun i ↦ Real.le_sqrt_of_sq_le ((hp i z hz).2))
      (fun i ↦ Real.le_sqrt_of_sq_le ((hq i z hz).2)) j
    apply (pow_le_pow_left₀ (norm_nonneg _) H 2).trans_eq
    rw [mul_pow,mul_pow,Real.sq_sqrt hB,Real.sq_sqrt hD]
    ring
  · intro x hx
    obtain ⟨hr,hs⟩ := he x hx
    obtain ⟨hr',hs'⟩ := hh x hx
    simp only [Complex.ofReal_zero,add_zero] at hs hs' ⊢
    refine ⟨fun i ↦ horizontalPacketSquareProduct_real hr hr' i,?_⟩
    rw [hs,hs']
    exact horizontalPacketSquareProduct_sum _ _


theorem horizontal_quadratic_local_factors {b c : ℂ → ℂ} {T : ℝ} (hT : 0 < T)
    (hb : AnalyticOnNhd ℂ b (ball 0 T)) (hc : AnalyticOnNhd ℂ c (ball 0 T))
    (hB : ∀ y ∈ ball (0:ℂ) T, ‖b y‖ ≤ 1 ∧ ‖c y‖ ≤ 1)
    (hreal : ∀ y : ℝ, (y:ℂ) ∈ ball 0 T → (b y).im = 0)
    (hn : NonnegativeDiameter (fun y ↦ c y-(b y/2)^2) T) :
    LocalSquareFactors (fun z : Fin 2 → ℂ ↦
      z 0^2+b ((T:ℂ)*z 1)*z 0+c ((T:ℂ)*z 1)) (1/4) 0 4 3 := by
  have hsub : closedBall (0:ℂ) (T/2) ⊆ ball 0 T := closedBall_subset_ball (by linarith)
  obtain ⟨p,q,hp,hq,hpq,he⟩ := horizontal_quadratic_three_squares (R:=T/2)
    (by positivity) (hb.mono hsub) (hc.mono hsub) (fun y hy ↦ hB y (hsub hy))
    (fun y hy ↦ hn y (ball_subset_ball (by linarith : T/2 ≤ T) hy))
  let Y (z : Fin 2 → ℂ) := (T:ℂ)*z 1
  let w (z : Fin 2 → ℂ) : Fin 3 → ℂ := ![z 0+b (Y z)/2,p (Y z),q (Y z)]
  have hY (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ 1/4) : Y z ∈ ball (0:ℂ) (T/2) := by
    rw [mem_ball_zero_iff,show ‖Y z‖ = T*‖z 1‖ by simp [Y,norm_mul,Real.norm_of_nonneg hT.le]]
    linarith [mul_le_mul_of_nonneg_left ((norm_le_pi_norm z 1).trans hz) hT.le]
  refine ⟨fun i z ↦ w z i,?_,?_⟩
  · intro i z hz
    have HY : AnalyticAt ℂ Y z := analyticAt_const.mul
      ((ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)
    have hm := hY z hz
    have hm' := hsub (ball_subset_closedBall hm)
    have H := hpq _ hm
    fin_cases i
    · refine ⟨((ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).add
        (((hb _ hm').comp (f:=Y) HY).div_const),?_⟩
      change ‖z 0+b (Y z)/2‖^2 ≤ 4
      have hh := norm_add_le (z 0) (b (Y z)/2)
      rw [norm_div,Complex.norm_ofNat] at hh
      have h' : ‖z 0+b (Y z)/2‖ ≤ 2 := by linarith [(norm_le_pi_norm z 0).trans hz,(hB _ hm').1]
      exact (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans_eq (by norm_num)
    · exact ⟨(hp _ hm).comp (f:=Y) HY,H.1.trans (by norm_num)⟩
    · exact ⟨(hq _ hm).comp (f:=Y) HY,H.2.trans (by norm_num)⟩
  · intro x hx
    let y : ℝ := T*x 1
    have hYr : Y (realSlice x) = (y:ℂ) := by simp [Y,realSlice,y]
    have hm := hY (realSlice x) ((norm_realSlice_le x).trans hx)
    rw [hYr] at hm
    obtain ⟨hp',hq',he'⟩ := he y hm
    have hb' := hreal y (hsub (ball_subset_closedBall hm))
    constructor
    · intro i; fin_cases i <;> simp [w,hYr,realSlice,hb',hp',hq',Complex.add_im,Complex.div_ofNat_im]
    · change _ + (0:ℂ) = _
      rw [add_zero,Fin.sum_univ_three]
      simpa [w,Y,y,realSlice] using he' (x 0)


theorem horizontal_local_square_multiplier {n m : ℕ} {f g : (Fin n → ℂ) → ℂ} {r B D : ℝ}
    (hg : LocalSquareFactors g r 0 B m) (k : (Fin n → ℂ) → ℂ)
    (hk : ∀ z, ‖z‖ ≤ r → AnalyticAt ℂ k z ∧ ‖k z‖^2 ≤ D)
    (hr : ∀ x : Fin n → ℝ, ‖x‖ ≤ r → (k (realSlice x)).im = 0 ∧
      f (realSlice x) = (k (realSlice x))^2*g (realSlice x)) :
    LocalSquareFactors f r 0 (D*B) m := by
  obtain ⟨u,hu,he⟩ := hg
  refine ⟨fun i z ↦ k z*u i z,?_,?_⟩
  · intro i z hz
    obtain ⟨ha,hb⟩ := hk z hz
    refine ⟨ha.mul (hu i z hz).1,?_⟩
    rw [norm_mul,mul_pow]
    exact mul_le_mul hb (hu i z hz).2 (sq_nonneg _) ((sq_nonneg _).trans hb)
  · intro x hx
    obtain ⟨hu',he'⟩ := he x hx
    obtain ⟨hr',hf⟩ := hr x hx
    simp only [Complex.ofReal_zero,add_zero] at he' ⊢
    refine ⟨fun i ↦ by simp [Complex.mul_im,hr',hu'],?_⟩
    rw [hf,he',Finset.mul_sum]
    simp only [mul_pow]


/-- Four bounded real analytic factors on the entire rescaled rectangle when reflection
fixes both quadratic packets. -/
theorem horizontal_real_packet_certificate {a : ℂ → Fin 4 → ℂ} {l r : ℂ → Fin 2 → ℂ} {T : ℝ}
    (hT : 0 < T) (hl : AnalyticOnNhd ℂ l (ball 0 T)) (hr : AnalyticOnNhd ℂ r (ball 0 T))
    (hsmall : ∀ y ∈ ball (0:ℂ) T, ∀ i, ‖a y i‖ ≤ 1/64)
    (hn : ∀ y : ℝ, (y:ℂ) ∈ ball 0 T → NonnegativeDiameter (horizontalMonicValue (a y)) (3/4))
    (hdata : ∀ y ∈ ball (0:ℂ) T, (∀ t, horizontalMonicValue (a y) t =
        (t^2+l y 1*t+l y 0)*(t^2+r y 1*t+r y 0)) ∧
      (∀ t : ℂ, t^2+l y 1*t+l y 0 = 0 → t^2+r y 1*t+r y 0 ≠ 0) ∧
      (‖l y 1‖ ≤ 1 ∧ ‖l y 0‖ ≤ 1/4) ∧ (‖r y 1‖ ≤ 1 ∧ ‖r y 0‖ ≤ 1/4))
    (hreal : ∀ y : ℝ, (y:ℂ) ∈ ball 0 T → ∀ i, (l y i).im = 0 ∧ (r y i).im = 0) :
    LocalSquareFactors (fun z : Fin 2 → ℂ ↦ horizontalMonicValue (a ((T:ℂ)*z 1)) (z 0))
      (1/4) 0 144 4 := by
  have H (y : ℝ) (hy : (y:ℂ) ∈ ball 0 T) :
      0 ≤ l y 0-(l y 1/2)^2 ∧ 0 ≤ r y 0-(r y 1/2)^2 := by
    have L (i : Fin 2) : ((l y i).re:ℂ) = l y i :=
      Complex.ext (by simp) (by simp [(hreal y hy i).1])
    have R (i : Fin 2) : ((r y i).re:ℂ) = r y i :=
      Complex.ext (by simp) (by simp [(hreal y hy i).2])
    have hh := horizontal_monic_packet_remainders (hsmall y hy) (hn y hy)
      (b:=(l y 1).re) (c:=(l y 0).re) (e:=(r y 1).re) (f:=(r y 0).re)
      (by simpa only [L,R] using (hdata y hy).1) (by simpa only [L,R] using (hdata y hy).2.1)
    have h₁ := Complex.zero_le_real.mpr hh.1
    have h₂ := Complex.zero_le_real.mpr hh.2
    push_cast at h₁ h₂
    simpa only [L,R] using And.intro h₁ h₂
  have L := horizontal_quadratic_local_factors (b:=fun y ↦ l y 1) (c:=fun y ↦ l y 0) hT
    (fun y hy ↦ analyticAt_pi_iff.mp (hl y hy) 1) (fun y hy ↦ analyticAt_pi_iff.mp (hl y hy) 0)
    (fun y hy ↦ ⟨(hdata y hy).2.2.1.1,((hdata y hy).2.2.1.2).trans (by norm_num)⟩)
    (fun y hy ↦ (hreal y hy 1).1) (fun y hy ↦ (H y hy).1)
  have R := horizontal_quadratic_local_factors (b:=fun y ↦ r y 1) (c:=fun y ↦ r y 0) hT
    (fun y hy ↦ analyticAt_pi_iff.mp (hr y hy) 1) (fun y hy ↦ analyticAt_pi_iff.mp (hr y hy) 0)
    (fun y hy ↦ ⟨(hdata y hy).2.2.2.1,((hdata y hy).2.2.2.2).trans (by norm_num)⟩)
    (fun y hy ↦ (hreal y hy 1).2) (fun y hy ↦ (H y hy).2)
  obtain ⟨u,hu,he⟩ := horizontal_local_three_square_product (by norm_num) (by norm_num) L R
  refine ⟨u,fun i z hz ↦ ⟨(hu i z hz).1,((hu i z hz).2).trans_eq (by norm_num)⟩,?_⟩
  intro x hx
  have hy : (T:ℂ)*(realSlice x) 1 ∈ ball (0:ℂ) T := by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hT.le]
    have H := (norm_le_pi_norm (realSlice x) 1).trans ((norm_realSlice_le x).trans hx)
    linarith [mul_le_mul_of_nonneg_left H hT.le]
  dsimp only
  rw [(hdata _ hy).1]
  exact he x hx


/-- Two mutually conjugate packets give a two-square local certificate on the rectangle. -/
theorem horizontal_local_conjugate_product {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {r B : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hg : AnalyticOnNhd ℂ g (closedBall 0 r))
    (hB : ∀ z ∈ closedBall (0 : Fin n → ℂ) r, ‖f z‖ ≤ B ∧ ‖g z‖ ≤ B)
    (hr : ∀ x : Fin n → ℝ, ‖x‖ ≤ r → g (realSlice x) = conj (f (realSlice x))) :
    LocalSquareFactors (fun z ↦ f z*g z) r 0 (B^2) 2 := by
  obtain ⟨p,q,hp,hq,he⟩ := horizontal_conjugate_two_squares hf hg hB
  refine ⟨fun i z ↦ ![p z,q z] i,?_,?_⟩
  · intro i z hz
    have H := he z (mem_closedBall_zero_iff.mpr hz)
    fin_cases i
    · exact ⟨hp z (mem_closedBall_zero_iff.mpr hz),pow_le_pow_left₀ (norm_nonneg _) H.1 2⟩
    · exact ⟨hq z (mem_closedBall_zero_iff.mpr hz),pow_le_pow_left₀ (norm_nonneg _) H.2.1 2⟩
  · intro x hx
    have H := he (realSlice x) (mem_closedBall_zero_iff.mpr ((norm_realSlice_le x).trans hx))
    have R := H.2.2.2 (hr x hx)
    exact ⟨fun i ↦ by fin_cases i <;> first | exact R.1 | exact R.2,
      by simpa [Fin.sum_univ_two] using H.2.2.1⟩


theorem horizontal_conjugate_packet_certificate {a : ℂ → Fin 4 → ℂ} {l r : ℂ → Fin 2 → ℂ}
    {T : ℝ} (hT : 0 < T) (hl : AnalyticOnNhd ℂ l (ball 0 T)) (hr : AnalyticOnNhd ℂ r (ball 0 T))
    (hdata : ∀ y ∈ ball (0:ℂ) T, (∀ t, horizontalMonicValue (a y) t =
        (t^2+l y 1*t+l y 0)*(t^2+r y 1*t+r y 0)) ∧
      (∀ t : ℂ, t^2+l y 1*t+l y 0 = 0 → t^2+r y 1*t+r y 0 ≠ 0) ∧
      (‖l y 1‖ ≤ 1 ∧ ‖l y 0‖ ≤ 1/4) ∧ (‖r y 1‖ ≤ 1 ∧ ‖r y 0‖ ≤ 1/4))
    (hreal : ∀ y : ℝ, (y:ℂ) ∈ ball 0 T → ∀ i, conj (l y i) = r y i) :
    LocalSquareFactors (fun z : Fin 2 → ℂ ↦ horizontalMonicValue (a ((T:ℂ)*z 1)) (z 0))
      (1/4) 0 1 2 := by
  let Y (z : Fin 2 → ℂ) := (T:ℂ)*z 1
  let Q (s : ℂ → Fin 2 → ℂ) (z : Fin 2 → ℂ) := z 0^2+s (Y z) 1*z 0+s (Y z) 0
  have hm (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ 1/4) : Y z ∈ ball (0:ℂ) T := by
    rw [mem_ball_zero_iff,show ‖Y z‖ = T*‖z 1‖ by simp [Y,norm_mul,Real.norm_of_nonneg hT.le]]
    linarith [mul_le_mul_of_nonneg_left ((norm_le_pi_norm z 1).trans hz) hT.le]
  have an (s : ℂ → Fin 2 → ℂ) (hs : AnalyticOnNhd ℂ s (ball 0 T)) :
      AnalyticOnNhd ℂ (Q s) (closedBall 0 (1/4)) := by
    intro z hz
    have X := (ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z
    have YY : AnalyticAt ℂ Y z := analyticAt_const.mul
      ((ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)
    have H (i : Fin 2) := (analyticAt_pi_iff.mp (hs _ (hm z (mem_closedBall_zero_iff.mp hz))) i).comp (f:=Y) YY
    exact ((X.pow 2).add ((H 1).mul X)).add (H 0)
  have bound (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ 1/4) (s : ℂ → Fin 2 → ℂ)
      (hs : ‖s (Y z) 1‖ ≤ 1 ∧ ‖s (Y z) 0‖ ≤ 1/4) : ‖Q s z‖ ≤ 1 := by
    have hx := (norm_le_pi_norm z 0).trans hz
    have hl := (norm_add_le (z 0^2) (s (Y z) 1*z 0)).trans
      (add_le_add (show ‖z 0^2‖ ≤ (1/4)^2 by rw [norm_pow]; gcongr)
        (show ‖s (Y z) 1*z 0‖ ≤ 1/4 by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hs.1).trans hx))
    exact (norm_add_le _ _).trans ((add_le_add hl hs.2).trans (by norm_num))
  obtain ⟨u,hu,he⟩ := horizontal_local_conjugate_product (an l hl) (an r hr)
    (fun z hz ↦ by
      have hz' := mem_closedBall_zero_iff.mp hz
      have H := (hdata _ (hm z hz')).2.2
      exact ⟨bound z hz' l H.1,bound z hz' r H.2⟩)
    (fun x hx ↦ by
      have hY : Y (realSlice x) = ((T*x 1:ℝ):ℂ) := by simp [Y,realSlice]
      have hxy := hm (realSlice x) ((norm_realSlice_le x).trans hx)
      rw [hY] at hxy
      change (x 0:ℂ)^2+r (Y (realSlice x)) 1*(x 0:ℂ)+r (Y (realSlice x)) 0 =
        conj ((x 0:ℂ)^2+l (Y (realSlice x)) 1*(x 0:ℂ)+l (Y (realSlice x)) 0)
      rw [hY]
      simp only [map_add,map_pow,map_mul,Complex.conj_ofReal,hreal _ hxy])
  refine ⟨u,fun i z hz ↦ ⟨(hu i z hz).1,((hu i z hz).2).trans_eq (by norm_num)⟩,?_⟩
  intro x hx
  have H := he x hx
  dsimp only
  rw [(hdata _ (hm (realSlice x) ((norm_realSlice_le x).trans hx))).1]
  exact H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
