import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellThinPreparation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalWienerModel
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealPolydiskIdentity
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexPhysicalTaylor

/-! # The Wiener series of the physical signed Taylor parent on a complex bidisk -/

noncomputable section

open Set Metric Polynomial
open scoped ComplexOrder

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- The actual scaled Taylor series in the real bidisk Wiener algebra. -/
def horizontalPhysicalWiener (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (S : ℝ) : BidiskWiener :=
  (smallTaylorPart p S).1 + principalWienerRow p + (tailTaylorPart p S).1

private theorem horizontalPhysicalWiener_value {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (S : ℝ) {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
    wienerEval (horizontalPhysicalWiener p S) z = physicalWienerModel p S z := by
  let e := wienerCharacter z hz
  have H := homogeneousWiener_low le_rfl (realBinaryRow p 4) (binaryRow_degree _)
  have he (f : BidiskWiener) : e f = wienerEval f z := wienerCharacter_eval _ _ _
  change e ((smallTaylorPart p S).1 + principalWienerRow p + (tailTaylorPart p S).1) = _
  rw [map_add,map_add,he,he,he]
  simp only [physicalWienerModel,perturbedQuarticValue,wienerQuarticValue_eval,
    ← wienerLow_eval _ hz,H,smallTaylorPart_low,principalWienerRow]
  ring

/-- Equality of the physical objective and its Wiener series throughout the complex
bidisk. The real-slice reconstruction extends by the several-variable identity theorem. -/
theorem TaylorParent.horizontalWiener_eq (T : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt T.f p 0)
    {S : ℝ} (hS : 0 < S) (hSL : S/(T.L:ℝ) ≤ 1/8) :
    ∀ z : Fin 2 → ℂ, ‖z‖ < 1 → T.f ((S:ℂ) • z) =
      (S:ℂ)^4 * wienerEval (horizontalPhysicalWiener p S) (z 0,z 1) := by
  have hL : 0 < (T.L:ℝ) := T.radius_pos
  have hSL' : S ≤ T.L := by have H := (div_le_iff₀ hL).mp hSL; linarith
  have hcoord {z : Fin 2 → ℂ} (hz : z ∈ ball 0 1) : (z 0,z 1) ∈ ball (0 : ℂ × ℂ) 1 :=
    mem_ball_zero_iff.mpr (max_lt ((norm_le_pi_norm z 0).trans_lt (mem_ball_zero_iff.mp hz))
      ((norm_le_pi_norm z 1).trans_lt (mem_ball_zero_iff.mp hz)))
  have H := eqOn_polydisk_of_real (n:=2) zero_lt_one
    (f := fun z ↦ T.f ((S:ℂ) • z))
    (g := fun z ↦ (S:ℂ)^4 * wienerEval (horizontalPhysicalWiener p S) (z 0,z 1)) (by
      intro z hz
      have hm : (S:ℂ) • z ∈ closedBall 0 T.L := by
        rw [mem_closedBall_zero_iff,norm_smul,Complex.norm_real,Real.norm_of_nonneg hS.le]
        exact (mul_le_of_le_one_right hS.le (mem_ball_zero_iff.mp hz).le).trans hSL'
      exact (T.family.analytic _ hm).comp (by fun_prop)) (by
      intro z hz
      exact analyticAt_const.mul ((wienerEval_analytic _ _ (hcoord hz)).comp
        (f := fun w : Fin 2 → ℂ ↦ (w 0,w 1))
        (((ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).prod
          ((ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)))) (by
      intro x hx
      have hz : ((x 0:ℂ),(x 1:ℂ)) ∈ ball (0:ℂ × ℂ) 1 :=
        hcoord (z:=realSlice x) (mem_ball_zero_iff.mpr (by simpa [norm_realSlice_eq] using hx))
      change T.f ((S:ℂ) • realSlice x) = (S:ℂ)^4 * wienerEval _ ((x 0:ℂ),(x 1:ℂ))
      rw [horizontalPhysicalWiener_value S (mem_ball_zero_iff.mp hz).le]
      exact (physicalWienerModel_value T hp hS hSL x hx.le).symm)
  exact fun z hz ↦ H (mem_ball_zero_iff.mpr hz)


/-- The non-principal rows of the physical Wiener model tend uniformly to zero after
the large horizontal radius and then the signed tail cutoff are chosen. -/
theorem TaylorParent.horizontalWiener_remainder (T : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt T.f p 0)
    {D D₆ τ S : ℝ} (hD : 0 ≤ D) (hτ : 0 ≤ τ) (hS : 0 < S) (hDS : (1+D)/S ≤ 1)
    (hSL : S/(T.L:ℝ) ≤ 1/8) (h₆ : T.K/(T.L:ℝ)^2 ≤ D₆*τ^2)
    (hlow : ∀ (i : Fin 4) (v : Fin 2 → ℝ), ‖v‖ ≤ 1 →
      |directionalCoeff p (realSlice v) i| ≤ D)
    (hfifth : ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) 5| ≤ D*τ) :
    ‖horizontalPhysicalWiener p S - principalWienerRow p‖ ≤
      1728*((1+D)/S) + 8748*D*τ*S + 8192*D₆*τ^2*S^2 := by
  let l := smallTaylorPart p S
  let t := tailTaylorPart p S
  let v := scaledTaylorTerm p S 5
  have h₁ : ∀ (i : Fin 4) (w : Fin 2 → ℝ), ‖w‖ ≤ 1 →
      |directionalCoeff p (realSlice w) i| ≤ (1+D)^(4-i.val) := by
    intro i w hw
    apply (hlow i w hw).trans
    have H := pow_le_pow_right₀ (a := 1+D) (by linarith : 1 ≤ 1+D)
      (show 1 ≤ 4-i.val by omega)
    rw [pow_one] at H
    linarith
  have hl := smallTaylorPart_estimate (by positivity : 0 ≤ 1+D) hS hDS h₁
  have h₅ := scaledTaylorTerm_bound p hS 5 (show 0 ≤ D*τ*3^5 by positivity)
    (realBinaryRow_inner (mul_nonneg hD hτ) hfifth)
  rw [show S^5/S^4 = S by field_simp] at h₅
  have hv : ‖v.1‖ ≤ 8748*D*τ*S := (le_max_left .. : ‖v.1‖ ≤ ‖v‖).trans
    (h₅.trans_eq (by norm_num; ring))
  have ht := physical_high_tail T hp hS hSL
  have hh : ‖(t-v).1‖ ≤ 8192*D₆*τ^2*S^2 := (le_max_left .. : ‖(t-v).1‖ ≤ ‖t-v‖).trans
    (by apply ht.trans; rw [div_pow]; calc
          8192*T.K*(S^2 / (T.L:ℝ)^2) = 8192*(T.K/(T.L:ℝ)^2)*S^2 := by ring
          _ ≤ 8192*D₆*τ^2*S^2 := by nlinarith only [mul_le_mul_of_nonneg_right h₆ (sq_nonneg S)])
  have he : horizontalPhysicalWiener p S - principalWienerRow p = l.1 + (v.1+(t-v).1) := by
    change l.1+principalWienerRow p+t.1-principalWienerRow p = l.1+(v.1+(t.1-v.1))
    abel
  rw [he]
  have hl' : ‖l.1‖ ≤ 1728*((1+D)/S) := (le_max_left .. : ‖l.1‖ ≤ ‖l‖).trans hl
  linarith [norm_add_le l.1 (v.1+(t-v).1),norm_add_le v.1 (t-v).1]


/-- Enlarging the horizontal coordinate leaves only the pure quartic on its axis. -/
theorem horizontal_principal_Wiener_axis (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) :
    wienerAxis true (principalWienerRow p) = directionalCoeff p (Pi.single 0 1) 4 •
      seriesMonomial (4,0) := by
  let q := realBinaryRow p 4
  have he : realSlice (Pi.single (0:Fin 2) (1:ℝ)) = Pi.single 0 (1:ℂ) := by
    ext i
    by_cases h : i = 0 <;> simp [realSlice,h]
  have hq : directionalCoeff p (Pi.single 0 1) 4 = q.coeff 4 := by
    rw [← he,directionalCoeff_vertexJets]
    norm_num [Finset.sum_range_succ,q,Pi.single_apply]
  rw [hq]
  exact wienerLine_homogeneous q (binaryRow_degree _)


open scoped ComplexConjugate in
/-- The normalized horizontal Wiener preparation on the entire indicated bidisk,
with a common holomorphic multiplier and four real holomorphic coefficient functions. -/
def HorizontalPreparedBidisk (f : (Fin 2 → ℂ) → ℂ) (S : ℝ) (r : DiskCompression) (a₄ : ℝ) : Prop :=
  ∃ (V : BidiskWiener) (a : ℂ → Fin 4 → ℂ), ‖V - seriesMonomial (0,0)‖ ≤ 1/64 ∧
    AnalyticOnNhd ℂ a (ball 0 1) ∧ (∀ y : ℂ, ‖y‖ ≤ 1 → (∀ i, ‖a y i‖ ≤ 1/64) ∧
      ∀ i, conj (a (conj y) i) = a y i) ∧ (∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 →
      f ((S:ℂ) • ![x,(r:ℂ)*y]) * wienerEval V (x,y) = (a₄:ℂ)*(S:ℂ)^4 *
        (x^4 + (a y 0 + x*a y 1 + x^2*a y 2 + x^3*a y 3))) ∧
    ∀ x y : ℝ, |x| < 1 → |y| < 1 →
      0 ≤ (x:ℂ)^4 + (a y 0 + (x:ℂ)*a y 1 + (x:ℂ)^2*a y 2 + (x:ℂ)^3*a y 3)


private theorem small_normalized_axis (F Q : BidiskWiener) {a E N : ℝ} (ha : 0 < a)
    (hQ : wienerAxis true Q = a • seriesMonomial (4,0)) (hE : ‖F-Q‖ ≤ E)
    (hF : ‖F‖ ≤ N) (r : DiskCompression) (hsmall : E+(r:ℝ)*N ≤ a/128) :
    ‖wienerAxis true (a⁻¹ • F) - seriesMonomial (4,0)‖ + (r:ℝ)*‖a⁻¹ • F‖ ≤ 1/128 := by
  have H := ((wienerAxis true).le_opNorm (F-Q)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (wienerAxis_norm true))
  have he : wienerAxis true (a⁻¹ • F) - seriesMonomial (4,0) = a⁻¹ • wienerAxis true (F-Q) := by
    rw [map_smul,map_sub,smul_sub,hQ,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
  rw [he,norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
  have hr : 0 ≤ (r:ℝ) := r.property.1
  calc _ ≤ a⁻¹*E+(r:ℝ)*(a⁻¹*N) := by gcongr; exact H.trans hE
       _ = (E+(r:ℝ)*N)/a := by ring
       _ ≤ _ := (div_le_iff₀ ha).mpr (by linarith)


private theorem physical_principal_norm {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} {W : ℝ}
    (hW : 0 ≤ W) (h : ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) 4| ≤ W) :
    ‖principalWienerRow p‖ ≤ 405*W := by
  have H := (homogeneousWiener_estimate 4 (realBinaryRow p 4) (binaryRow_degree _)
    (by positivity : 0 ≤ W*3^4) (realBinaryRow_inner hW h)).1
  norm_num at H
  exact H.trans_eq (by ring)


private theorem physical_thin_value (T : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt T.f p 0) {S a : ℝ} (hS : 0 < S) (hSL : S/(T.L:ℝ) ≤ 1/8)
    (ha : a ≠ 0) (r : DiskCompression) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    T.f ((S:ℂ) • ![x,(r:ℂ)*y]) = (a:ℂ)*(S:ℂ)^4 *
      wienerEval (wienerThin true r (a⁻¹ • horizontalPhysicalWiener p S)) (x,y) := by
  have hr : ‖(r:ℂ)*y‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg r.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) r.property.2).trans_lt hy
  have hz : ‖![x,(r:ℂ)*y]‖ < 1 :=
    (pi_norm_lt_iff zero_lt_one).mpr (fun i ↦ by fin_cases i <;> first | exact hx | exact hr)
  have he := T.horizontalWiener_eq hp hS hSL _ hz
  rw [horizontal_thin_eval r _ hx.le hy.le,he]
  let e := wienerCharacter (x,(r:ℂ)*y) (max_le hx.le hr.le)
  change (S:ℂ)^4 * e _ = (a:ℂ)*(S:ℂ)^4 * e (a⁻¹ • _)
  rw [map_smul,Complex.real_smul,Complex.ofReal_inv]
  field_simp [show (a:ℂ) ≠ 0 by exact_mod_cast ha]




/-- Nonnegativity of the Taylor parent transfers to its prepared monic quartic at
every real point of the physical bidisk. -/
theorem TaylorParent.horizontal_prepared_nonnegative (T : TaylorParent 2) {S a₄ : ℝ}
    (hS : 0 < S) (hL : S ≤ T.L) (ha : 0 < a₄) (r : DiskCompression)
    (V : BidiskWiener) (hV : ‖V-seriesMonomial (0,0)‖ ≤ 1/64) (W : ℂ → ℂ → ℂ)
    (hid : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 →
      T.f ((S:ℂ) • ![x,(r:ℂ)*y])*wienerEval V (x,y) = (a₄:ℂ)*(S:ℂ)^4*W x y)
    (x y : ℝ) (hx : |x| < 1) (hy : |y| < 1) : 0 ≤ W x y := by
  let v : Fin 2 → ℝ := S • ![x,(r:ℝ)*y]
  have hr : |(r:ℝ)*y| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg r.property.1]
    exact (mul_le_of_le_one_left (abs_nonneg y) r.property.2).trans hy.le
  have hn : ‖v‖ ≤ T.L := by
    calc ‖v‖ = S*‖(![x,(r:ℝ)*y] : Fin 2 → ℝ)‖ := by
           dsimp only [v]
           rw [norm_smul,Real.norm_of_nonneg hS.le]
         _ ≤ S := mul_le_of_le_one_right hS.le ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
           (fun i ↦ by fin_cases i <;> first | exact hx.le | exact hr))
         _ ≤ _ := hL
  have he : realSlice v = (S:ℂ) • ![(x:ℂ),(r:ℂ)*(y:ℂ)] := by
    ext i
    fin_cases i <;> simp [realSlice,v,smul_eq_mul]
  have H := T.family.nonnegative v hn
  change 0 ≤ T.f (realSlice v) at H
  rw [he] at H
  have hx' : ‖(x:ℂ)‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have hy' : ‖(y:ℂ)‖ < 1 := by simpa [Real.norm_eq_abs] using hy
  have hs := mul_nonneg H (horizontal_wiener_unit_real_pos V hV x y
    (mem_ball_zero_iff.mpr (max_lt hx' hy'))).le
  rw [hid _ _ hx' hy',← Complex.ofReal_pow,← Complex.ofReal_mul] at hs
  have H' := Complex.nonneg_iff.mp hs
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,add_zero] at H'
  have hk : 0 < a₄*S^4 := by positivity
  exact Complex.nonneg_iff.mpr ⟨nonneg_of_mul_nonneg_right H'.1 hk,
    ((mul_eq_zero.mp H'.2.symm).resolve_left hk.ne').symm⟩


theorem TaylorParent.horizontalWiener_prepared (T : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt T.f p 0)
    {S W E : ℝ} (hS : 0 < S) (hSL : S/(T.L:ℝ) ≤ 1/8) (hW : 0 ≤ W)
    (hfour : ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) 4| ≤ W)
    (hE : ‖horizontalPhysicalWiener p S - principalWienerRow p‖ ≤ E)
    (r : DiskCompression) :
    let a₄ := directionalCoeff p (Pi.single 0 1) 4
    0 < a₄ → E+(r:ℝ)*(405*W+E) ≤ a₄/128 → HorizontalPreparedBidisk T.f S r a₄ := by
  intro a₄ ha hsmall
  let G := horizontalPhysicalWiener p S
  let Q := principalWienerRow p
  have hQ : ‖Q‖ ≤ 405*W := physical_principal_norm hW hfour
  have hG : ‖G‖ ≤ 405*W+E := by
    have H := norm_sub_le_norm_sub_add_norm_sub G Q 0
    simp only [sub_zero] at H
    change ‖G-Q‖ ≤ E at hE
    linarith
  have hP := small_normalized_axis G Q ha (horizontal_principal_Wiener_axis p) hE hG r hsmall
  obtain ⟨V,a,hV,ha₀,hreal,hid⟩ := horizontal_thin_monic_preparation (a₄⁻¹ • G) r hP
  let q (x y : ℂ) := x^4 + (a y 0 + x*a y 1 + x^2*a y 2 + x^3*a y 3)
  have he (x y : ℂ) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
      T.f ((S:ℂ) • ![x,(r:ℂ)*y])*wienerEval V (x,y) = (a₄:ℂ)*(S:ℂ)^4*q x y := by
    rw [physical_thin_value T hp hS hSL ha.ne' r hx hy,mul_assoc ((a₄:ℂ)*(S:ℂ)^4)]
    exact congrArg (fun w : ℂ ↦ (a₄:ℂ)*(S:ℂ)^4*w) (hid x y hx.le hy.le)
  have hL : S ≤ T.L := by
    have H := (div_le_iff₀ (show 0 < (T.L:ℝ) from T.radius_pos)).mp hSL
    linarith
  exact ⟨V,a,hV,ha₀,hreal,he,T.horizontal_prepared_nonnegative hS hL ha r V hV q he⟩


open scoped ComplexConjugate in
theorem horizontal_axis_scale_product (p q z : ℂ) {S : ℂ} (hS : S ≠ 0) :
    S^4*((z/S-p)*(z/S-conj p)*(z/S-q)*(z/S-conj q)) =
      ∏ i : Fin 4, (z-S*(![p,conj p,q,conj q] i)) := by
  rw [Fin.prod_univ_four]
  dsimp
  field_simp


open scoped ComplexConjugate in
/-- In the original horizontal coordinate the four prepared roots have size scaled by
the outer radius. The bound on their analytic unit is independent of that radius. -/
theorem horizontal_prepared_axis_physical_roots {f : (Fin 2 → ℂ) → ℂ} {S a₄ : ℝ} {p q : ℂ}
    (hS : 0 < S) (h₄ : 0 ≤ a₄) (V : BidiskWiener) (hV : ‖V-seriesMonomial (0,0)‖ ≤ 1/64)
    (he : ∀ z : ℂ, ‖z‖ < 1 → f ((S:ℂ) • ![z,0])*wienerEval V (z,0) =
      ((a₄:ℂ)*(S:ℂ)^4)*((z-p)*(z-conj p)*(z-q)*(z-conj q))) :
    let roots := fun i ↦ (S:ℂ)*(![p,conj p,q,conj q] i)
    ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u (ball 0 S) ∧ ∀ z ∈ ball (0:ℂ) S,
      ‖u z‖ ≤ 2*a₄ ∧ f (Pi.single 0 z) = u z*∏ i, (z-roots i) := by
  intro roots
  obtain ⟨h,hh,hu⟩ := horizontal_reciprocal_unit_square V hV
  let w (z : ℂ) := z/(S:ℂ)
  have hew (z : ℂ) (hz : z ∈ ball 0 S) : ‖w z‖ < 1 := by
    rw [show ‖w z‖ = ‖z‖/S by simp [w,norm_div,Real.norm_of_nonneg hS.le],div_lt_one hS]
    exact mem_ball_zero_iff.mp hz
  have hw (z : ℂ) (hz : z ∈ ball 0 S) : (w z,0) ∈ ball (0:ℂ × ℂ) 1 :=
    mem_ball_zero_iff.mpr (max_lt (hew z hz) (by simp))
  refine ⟨fun z ↦ (a₄:ℂ)*(h (w z,0))^2,?_,?_⟩
  · intro z hz
    exact analyticAt_const.mul (((hh _ (hw _ hz)).comp
      (f:=fun t ↦ (w t,0)) ((analyticAt_id.div_const).prod analyticAt_const)).pow 2)
  · intro z hz
    obtain ⟨H₁,H₂,_⟩ := hu _ (hw z hz)
    constructor
    · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h₄,norm_pow]
      linarith only [mul_le_mul_of_nonneg_left H₂ h₄]
    · have hSz : (S:ℂ) ≠ 0 := by exact_mod_cast hS.ne'
      have hs : (S:ℂ) • ![w z,0] = (Pi.single 0 z : Fin 2 → ℂ) := by
        ext i; fin_cases i <;> simp [w,smul_eq_mul,Pi.single_apply,hSz] <;> field_simp
      have hF := he _ (hew z hz)
      rw [hs] at hF
      calc f (Pi.single 0 z) = (h (w z,0))^2*(f (Pi.single 0 z)*wienerEval V (w z,0)) := by
             rw [show (h (w z,0))^2*(f (Pi.single 0 z)*wienerEval V (w z,0)) =
               f (Pi.single 0 z)*((h (w z,0))^2*wienerEval V (w z,0)) by ring,H₁,mul_one]
           _ = _ := by
             rw [hF,show (h (w z,0))^2*((a₄:ℂ)*(S:ℂ)^4*((w z-p)*(w z-conj p)*(w z-q)*(w z-conj q))) =
               ((a₄:ℂ)*(h (w z,0))^2)*((S:ℂ)^4*((w z-p)*(w z-conj p)*(w z-q)*(w z-conj q))) by ring]
             exact congrArg (fun t ↦ ((a₄:ℂ)*(h (w z,0))^2)*t) (horizontal_axis_scale_product p q z hSz)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
