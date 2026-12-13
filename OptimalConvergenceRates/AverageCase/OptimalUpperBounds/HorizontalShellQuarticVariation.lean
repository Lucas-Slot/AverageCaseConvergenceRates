import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellRootContinuation

/-! # Perturbation of the coefficients of the monic horizontal quartic -/

noncomputable section

open Set Metric
open scoped Topology

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- A cubic perturbation is controlled coefficientwise by four point evaluations.
The cancellation of the two monic quartic terms is essential at the cluster scale. -/
theorem horizontal_cubic_coefficients {v : Fin 4 → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t : ℂ, ‖t‖ ≤ 2 → ‖v 0 + v 1*t + v 2*t^2 + v 3*t^3‖ ≤ B) :
    ‖v‖ ≤ 8*B := by
  let f (z : ℂ) := v 0 + v 1*z + v 2*z^2 + v 3*z^3
  have h₀ : ‖f 0‖ ≤ B := h 0 (by norm_num)
  have hp : ‖f 1‖ ≤ B := h 1 (by norm_num)
  have hm : ‖f (-1)‖ ≤ B := h (-1) (by norm_num)
  have h₂ : ‖f 2‖ ≤ B := h 2 (by norm_num)
  have h0 : ‖v 0‖ ≤ B := by simpa [f] using h₀
  have h1 : ‖v 1‖ ≤ 8*B := by
    have H : (6:ℂ)*v 1 = 6*f 1-2*f (-1)-3*f 0-f 2 := by dsimp [f]; ring
    have HH := norm_sub_le (6*f 1-2*f (-1)-3*f 0) (f 2)
    rw [← H, norm_mul, Complex.norm_ofNat] at HH
    have H' := norm_sub_le (6*f 1-2*f (-1)) (3*f 0)
    have H'' := norm_sub_le (6*f 1) (2*f (-1))
    simp only [norm_mul,Complex.norm_ofNat] at H' H''
    linarith
  have h2 : ‖v 2‖ ≤ 8*B := by
    have H : (2:ℂ)*v 2 = f 1+f (-1)-2*f 0 := by dsimp [f]; ring
    have HH := norm_sub_le (f 1+f (-1)) (2*f 0)
    rw [← H] at HH
    simp only [norm_mul,Complex.norm_ofNat] at HH
    linarith [norm_add_le (f 1) (f (-1))]
  have h3 : ‖v 3‖ ≤ 8*B := by
    have H : (6:ℂ)*v 3 = f 2-3*f 1+3*f 0-f (-1) := by dsimp [f]; ring
    have HH := norm_sub_le (f 2-3*f 1+3*f 0) (f (-1))
    rw [← H,norm_mul,Complex.norm_ofNat] at HH
    have H' := norm_add_le (f 2-3*f 1) (3*f 0)
    have H'' := norm_sub_le (f 2) (3*f 1)
    simp only [norm_mul,Complex.norm_ofNat] at H' H''
    linarith
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · exact h0.trans (by linarith)
  · exact h1
  · exact h2
  · exact h3

/-- The uniform continuation chart extends a given separated root pairing holomorphically
over an entire parameter disk if the normalized monic quartic changes sufficiently little.
Smallness is measured in value on the cluster disk, as in the analytic variation estimate. -/
theorem horizontal_quadratic_parameter_continuation {x : Fin 4 → ℂ} {ε B T : ℝ}
    (hchart : HorizontalQuadraticChart x ε) (hB : 0 ≤ B) (hsmall : 8*B < ε)
    (a : ℂ → Fin 4 → ℂ) (ha : AnalyticOnNhd ℂ a (ball 0 T))
    (h0 : a 0 = horizontalQuadraticProduct x)
    (hvar : ∀ y ∈ ball (0:ℂ) T, ∀ t : ℂ, ‖t‖ ≤ 2 →
      let v := a y - a 0
      ‖v 0 + v 1*t + v 2*t^2 + v 3*t^3‖ ≤ B) :
    ∃ b : ℂ → Fin 4 → ℂ, b 0 = x ∧ AnalyticOnNhd ℂ b (ball 0 T) ∧
      ∀ y ∈ ball (0:ℂ) T, horizontalQuadraticProduct (b y) = a y ∧
        dist (b y) x < 2 := by
  obtain ⟨g,U,_,hx,hl,hg,hr⟩ := hchart
  have he (y : ℂ) (hy : y ∈ ball 0 T) : a y ∈ ball (horizontalQuadraticProduct x) ε := by
    rw [← h0, mem_ball, dist_eq_norm]
    exact (horizontal_cubic_coefficients hB (hvar y hy)).trans_lt hsmall
  exact ⟨g ∘ a,by simpa [h0] using hl x hx,
    fun y hy ↦ (hg _ (he y hy)).comp (ha y hy),
    fun y hy ↦ (hr _ (he y hy)).2⟩


/-- A lift of the same polynomial family through the same base factorization is unique
on a connected parameter disk. This applies to reflected packet families as well. -/
theorem horizontal_quadratic_continuation_unique {x : Fin 4 → ℂ} {ε T : ℝ} (hT : 0 < T)
    (hchart : HorizontalQuadraticChart x ε) {b c : ℂ → Fin 4 → ℂ}
    (hb : AnalyticOnNhd ℂ b (ball 0 T)) (hc : AnalyticOnNhd ℂ c (ball 0 T))
    (hb₀ : b 0 = x) (hc₀ : c 0 = x) (he : ∀ y ∈ ball (0:ℂ) T,
      horizontalQuadraticProduct (b y) = horizontalQuadraticProduct (c y)) :
    EqOn b c (ball 0 T) := by
  obtain ⟨g,U,hU,hx,hl,_,_⟩ := hchart
  have h₀ : (0:ℂ) ∈ ball 0 T := mem_ball_self hT
  apply hb.eqOn_of_preconnected_of_eventuallyEq hc (convex_ball (0:ℂ) T).isPreconnected h₀
  have H := (hb 0 h₀).continuousAt.preimage_mem_nhds (hU.mem_nhds (hb₀ ▸ hx))
  have H' := (hc 0 h₀).continuousAt.preimage_mem_nhds (hU.mem_nhds (hc₀ ▸ hx))
  filter_upwards [H,H',isOpen_ball.mem_nhds h₀] with z hz hz' hzt
  exact (hl _ hz).symm.trans ((congrArg g (he z hzt)).trans (hl _ hz'))


/-- Evaluation of the monic quartic at a fixed horizontal coordinate. -/
def horizontalMonicValue (a : Fin 4 → ℂ) (t : ℂ) : ℂ :=
  t^4 + a 0 + a 1*t + a 2*t^2 + a 3*t^3

theorem horizontalMonicValue_product (x : Fin 4 → ℂ) (t : ℂ) :
    horizontalMonicValue (horizontalQuadraticProduct x) t =
      (t^2+x 1*t+x 0)*(t^2+x 3*t+x 2) := by
  change t^4+x 0*x 2+(x 0*x 3+x 1*x 2)*t+(x 0+x 2+x 1*x 3)*t^2+
    (x 1+x 3)*t^3 = _
  ring

theorem horizontalMonicValue_addConstant (a : Fin 4 → ℂ) (u t : ℂ) :
    horizontalMonicValue (a+Pi.single 0 u) t = horizontalMonicValue a t+u := by
  simp [horizontalMonicValue,Pi.single_apply]
  ring


/-- Over any open coefficient ball on which multiplication can be holomorphically
inverted, the returned two quadratic factors have disjoint roots. -/
theorem horizontal_quadratic_disjoint {g : (Fin 4 → ℂ) → (Fin 4 → ℂ)} {z : Fin 4 → ℂ}
    (hg : AnalyticAt ℂ g z) (hid : (horizontalQuadraticProduct ∘ g) =ᶠ[𝓝 z] id) (t : ℂ)
    (ht : t^2+g z 1*t+g z 0 = 0) : t^2+g z 3*t+g z 2 ≠ 0 := by
  intro ht'
  let L := ContinuousLinearMap.single ℂ (fun _ : Fin 4 ↦ ℂ) 0
  let w (u : ℂ) := z + L u
  have hw : AnalyticAt ℂ w 0 := analyticAt_const.add (L.analyticAt 0)
  have hw₀ : w 0 = z := by simp [w]
  have hgw := (hw₀ ▸ hg).comp hw
  have h (i : Fin 4) : AnalyticAt ℂ (fun u ↦ g (w u) i) 0 := analyticAt_pi_iff.mp hgw i
  let Q (i j : Fin 4) (u : ℂ) := t^2+g (w u) j*t+g (w u) i
  have hQ (i j : Fin 4) : AnalyticAt ℂ (Q i j) 0 :=
    (analyticAt_const.add ((h j).mul analyticAt_const)).add (h i)
  have hloc : (fun u ↦ (Q 0 1 u)*(Q 2 3 u)) =ᶠ[𝓝 0] fun u ↦ horizontalMonicValue z t+u := by
    have H := hid.comp_tendsto (hw₀ ▸ hw.continuousAt.tendsto)
    filter_upwards [H] with u hu
    change horizontalQuadraticProduct (g (w u)) = w u at hu
    rw [← horizontalMonicValue_product (g (w u)) t,hu]
    exact horizontalMonicValue_addConstant z u t
  have hp := ((hQ 0 1).differentiableAt.hasDerivAt.mul (hQ 2 3).differentiableAt.hasDerivAt)
  have hp' : HasDerivAt (fun u ↦ horizontalMonicValue z t+u) 0 0 := by
    have H := hp.congr_of_eventuallyEq hloc.symm
    simpa [Q,hw₀,ht,ht'] using H
  have hh := hp'.unique ((hasDerivAt_id (0:ℂ)).const_add (horizontalMonicValue z t))
  exact zero_ne_one hh


/-- For a continued pair of quadratics, the reflection relation determines the correct
packet on the entire disk. An open inverse chart also excludes a common root on every slice. -/
theorem horizontal_quadratic_family_disjoint {a b : ℂ → Fin 4 → ℂ} {x : Fin 4 → ℂ} {ε T : ℝ}
    (hT : 0 < T) (hchart : HorizontalQuadraticChart x ε)
    (ha : AnalyticOnNhd ℂ a (ball 0 T)) (hb : AnalyticOnNhd ℂ b (ball 0 T))
    (h₀ : b 0 = x) (hprod : ∀ y ∈ ball (0:ℂ) T, horizontalQuadraticProduct (b y) = a y)
    (hv : ∀ y ∈ ball (0:ℂ) T, a y ∈ ball (horizontalQuadraticProduct x) ε) :
    ∀ y ∈ ball (0:ℂ) T, ∀ t : ℂ, t^2+b y 1*t+b y 0 = 0 → t^2+b y 3*t+b y 2 ≠ 0 := by
  obtain ⟨g,U,ho,hx,hl,hg,hr⟩ := hchart
  have H := hprod 0 (mem_ball_self hT)
  have hc : g (a 0) = x := by rw [← H,h₀,hl _ hx]
  have hga : AnalyticOnNhd ℂ (g ∘ a) (ball 0 T) := fun y hy ↦ (hg _ (hv y hy)).comp (ha y hy)
  have he : EqOn b (g ∘ a) (ball 0 T) :=
    horizontal_quadratic_continuation_unique hT ⟨g,U,ho,hx,hl,hg,hr⟩ hb hga h₀ hc
      (fun y hy ↦ (hprod y hy).trans (hr _ (hv y hy)).2.1.symm)
  intro y hy t
  rw [he hy]
  apply horizontal_quadratic_disjoint (hg _ (hv y hy))
  filter_upwards [isOpen_ball.mem_nhds (hv y hy)] with w hw using (hr w hw).2.1


/-- The lower coefficients after translating the horizontal center and rescaling by
the root diameter. The resulting polynomial remains monic. -/
def horizontalClusterCoefficients (a : Fin 4 → ℂ) (c δ : ℂ) : Fin 4 → ℂ :=
  ![horizontalMonicValue a c/δ^4, (4*c^3+3*a 3*c^2+2*a 2*c+a 1)/δ^3,
    (6*c^2+3*a 3*c+a 2)/δ^2, (4*c+a 3)/δ]

theorem horizontalClusterCoefficients_value (a : Fin 4 → ℂ) (c δ t : ℂ) (hδ : δ ≠ 0) :
    horizontalMonicValue (horizontalClusterCoefficients a c δ) t =
      horizontalMonicValue a (c+δ*t)/δ^4 := by
  change _ + horizontalMonicValue a c/δ^4 + ((4*c^3+3*a 3*c^2+2*a 2*c+a 1)/δ^3)*t +
    ((6*c^2+3*a 3*c+a 2)/δ^2)*t^2 + ((4*c+a 3)/δ)*t^3 = _
  unfold horizontalMonicValue
  field_simp
  ring


/-- Control of the four normalized monic coefficients from a uniform value bound
on the entire translated cluster disk. This accounts for the fourth power of the diameter. -/
theorem horizontal_cluster_coefficient_estimate {a b : Fin 4 → ℂ} {c Δ B : ℝ}
    (hΔ : 0 < Δ) (hB : 0 ≤ B)
    (hv : ∀ x : ℂ, ‖x‖ ≤ Δ → ‖horizontalMonicValue a ((c:ℂ)+x) -
      horizontalMonicValue b ((c:ℂ)+x)‖ ≤ B) :
    dist (horizontalClusterCoefficients a c ((Δ:ℂ)/2))
      (horizontalClusterCoefficients b c ((Δ:ℂ)/2)) ≤ 128*B/Δ^4 := by
  let d : ℂ := (Δ:ℂ)/2
  have hd : d ≠ 0 := by dsimp [d]; exact div_ne_zero (by exact_mod_cast hΔ.ne') (by norm_num)
  have hdn : ‖d‖ = Δ/2 := by simp [d,Real.norm_of_nonneg hΔ.le,norm_div]
  let a' := horizontalClusterCoefficients a c d
  let b' := horizontalClusterCoefficients b c d
  rw [dist_eq_norm]
  change ‖a'-b'‖ ≤ _
  have H := horizontal_cubic_coefficients (v:=a'-b') (B:=B/(Δ/2)^4) (by positivity) (by
    intro t ht
    have H' := hv (d*t) (by rw [norm_mul,hdn]; nlinarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ Δ/2)])
    have eq : (a'-b') 0+(a'-b') 1*t+(a'-b') 2*t^2+(a'-b') 3*t^3 =
        horizontalMonicValue a' t - horizontalMonicValue b' t := by
      simp only [Pi.sub_apply,horizontalMonicValue]
      ring
    rw [eq,horizontalClusterCoefficients_value _ _ _ _ hd,horizontalClusterCoefficients_value _ _ _ _ hd,
      ← sub_div,norm_div,norm_pow,hdn]
    exact div_le_div_of_nonneg_right H' (by positivity))
  exact H.trans_eq (by ring)


theorem horizontalMonicValue_injective : Function.Injective horizontalMonicValue := by
  intro a b h
  have H := horizontal_cubic_coefficients (v := a-b) (B := 0) le_rfl (by
    intro t _
    have ht := congrFun h t
    change horizontalMonicValue a t = horizontalMonicValue b t at ht
    have e : (a-b) 0 + (a-b) 1*t + (a-b) 2*t^2 + (a-b) 3*t^3 =
        horizontalMonicValue a t - horizontalMonicValue b t := by
      simp only [Pi.sub_apply,horizontalMonicValue]
      ring
    rw [e,ht,sub_self,norm_zero])
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using H))

/-- Translating and rescaling every root gives exactly the normalized monic coefficients. -/
theorem horizontal_cluster_packet_coefficients {a : Fin 4 → ℂ} {r : Fin 4 → ℂ}
    (c d : ℂ) (hd : d ≠ 0) (he : ∀ t, horizontalMonicValue a t = ∏ i, (t-r i)) :
    horizontalClusterCoefficients a c d =
      horizontalQuadraticProduct (horizontalRootPacketCoeffs (fun i ↦ (r i-c)/d)) := by
  apply horizontalMonicValue_injective
  funext t
  rw [horizontalClusterCoefficients_value _ _ _ _ hd,he,Fin.prod_univ_four,
    horizontalMonicValue_product]
  dsimp [horizontalRootPacketCoeffs]
  field_simp
  ring


theorem horizontal_monic_root_norm {a : Fin 4 → ℂ} (ha : ∀ i, ‖a i‖ ≤ 1/64)
    {z : ℂ} (hz : horizontalMonicValue a z = 0) : ‖z‖ ≤ 1/2 := by
  let A (i : ℕ) := a (Fin.ofNat 4 i)
  apply small_quartic_root (a := A) (fun i ↦ ha _)
  change z^4+(a 0+z*a 1+z^2*a 2+z^3*a 3) = 0
  rw [← hz]
  unfold horizontalMonicValue
  ring


theorem horizontal_chart_factor_family {a : ℂ → Fin 4 → ℂ} {x : Fin 4 → ℂ} {ε T : ℝ}
    (hT : 0 < T) (hchart : HorizontalQuadraticChart x ε) (ha : AnalyticOnNhd ℂ a (ball 0 T))
    (h₀ : a 0 = horizontalQuadraticProduct x)
    (hv : ∀ y ∈ ball (0:ℂ) T, a y ∈ ball (a 0) ε) :
    ∃ b : ℂ → Fin 4 → ℂ, b 0 = x ∧ AnalyticOnNhd ℂ b (ball 0 T) ∧
      ∀ y ∈ ball (0:ℂ) T, horizontalQuadraticProduct (b y) = a y ∧ dist (b y) x < 2 ∧
        ∀ t : ℂ, t^2+b y 1*t+b y 0 = 0 → t^2+b y 3*t+b y 2 ≠ 0 := by
  rw [h₀] at hv
  obtain ⟨g,U,ho,hx,hl,hg,hg'⟩ := hchart
  let b := g ∘ a
  have hb : AnalyticOnNhd ℂ b (ball 0 T) := fun y hy ↦ (hg _ (hv y hy)).comp (ha y hy)
  have hbx : b 0 = x := by dsimp [b]; rw [h₀,hl x hx]
  have hp (y : ℂ) (hy : y ∈ ball 0 T) : horizontalQuadraticProduct (b y) = a y :=
    (hg' _ (hv y hy)).2.1
  refine ⟨b,hbx,hb,fun y hy ↦ ⟨hp y hy,(hg' _ (hv y hy)).2.2,?_⟩⟩
  exact horizontal_quadratic_family_disjoint hT ⟨g,U,ho,hx,hl,hg,hg'⟩ ha hb hbx hp hv y hy


/-- The constant and linear coefficients of the monic packet in the original horizontal
coordinate, after undoing the center and diameter normalization. -/
def horizontalOriginalQuadratic (C D B A : ℂ) : Fin 2 → ℂ :=
  ![C^2-D*B*C+D^2*A,D*B-2*C]

theorem horizontalOriginalQuadratic_value (C D B A t : ℂ) (hD : D ≠ 0) :
    t^2+horizontalOriginalQuadratic C D B A 1*t+horizontalOriginalQuadratic C D B A 0 =
      D^2*(((t-C)/D)^2+B*((t-C)/D)+A) := by
  dsimp [horizontalOriginalQuadratic]
  field_simp
  ring

theorem horizontal_original_packet_product {a b : Fin 4 → ℂ} (C D : ℂ) (hD : D ≠ 0)
    (he : horizontalQuadraticProduct b = horizontalClusterCoefficients a C D) (t : ℂ) :
    let l := horizontalOriginalQuadratic C D (b 1) (b 0)
    let r := horizontalOriginalQuadratic C D (b 3) (b 2)
    horizontalMonicValue a t = (t^2+l 1*t+l 0)*(t^2+r 1*t+r 0) := by
  dsimp only
  rw [horizontalOriginalQuadratic_value _ _ _ _ _ hD,horizontalOriginalQuadratic_value _ _ _ _ _ hD,
    show ∀ u v : ℂ, D^2*u*(D^2*v) = D^4*(u*v) from fun u v ↦ by ring,
    ← horizontalMonicValue_product,he,horizontalClusterCoefficients_value _ _ _ _ hD,
    show C+D*((t-C)/D) = t by field_simp; ring]
  field_simp


/-- Every physical monic quadratic factor of the prepared quartic has uniformly bounded
coefficients. The bounds follow from its two actual roots in the half disk. -/
theorem horizontal_monic_factor_coefficients {a : Fin 4 → ℂ} (ha : ∀ i, ‖a i‖ ≤ 1/64)
    {B A : ℂ} (hfac : ∀ z : ℂ, z^2+B*z+A = 0 → horizontalMonicValue a z = 0) :
    ‖B‖ ≤ 1 ∧ ‖A‖ ≤ 1/4 := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq ((B/2)^2-A) (by decide : 0 < 2)
  let u := -(B/2)+s
  let v := -(B/2)-s
  have hu : u^2+B*u+A = 0 := by dsimp [u]; linear_combination hs
  have hv : v^2+B*v+A = 0 := by dsimp [v]; linear_combination hs
  have hu' := horizontal_monic_root_norm ha (hfac u hu)
  have hv' := horizontal_monic_root_norm ha (hfac v hv)
  have hb : B = -(u+v) := by dsimp [u,v]; ring
  have hc : A = u*v := by dsimp [u,v]; linear_combination hs
  constructor
  · rw [hb,norm_neg]
    linarith only [norm_add_le u v,hu',hv']
  · rw [hc,norm_mul]
    exact (mul_le_mul hu' hv' (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)


theorem horizontal_original_packet_disjoint (b : Fin 4 → ℂ) (C D : ℂ) (hD : D ≠ 0)
    (hs : ∀ t : ℂ, t^2+b 1*t+b 0 = 0 → t^2+b 3*t+b 2 ≠ 0) (t : ℂ) :
    let l := horizontalOriginalQuadratic C D (b 1) (b 0)
    let r := horizontalOriginalQuadratic C D (b 3) (b 2)
    t^2+l 1*t+l 0 = 0 → t^2+r 1*t+r 0 ≠ 0 := by
  dsimp only
  rw [horizontalOriginalQuadratic_value _ _ _ _ _ hD,horizontalOriginalQuadratic_value _ _ _ _ _ hD]
  intro hl hr
  exact hs _ ((mul_eq_zero.mp hl).resolve_left (pow_ne_zero _ hD))
    ((mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ hD))


theorem horizontalMonicValue_axis_eq (a : Fin 4 → ℂ) (z : ℂ) :
    horizontalMonicValue a z = z^4+(a 0+z*a 1+z^2*a 2+z^3*a 3) := by
  unfold horizontalMonicValue
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
