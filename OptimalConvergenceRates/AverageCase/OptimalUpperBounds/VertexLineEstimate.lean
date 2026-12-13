import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexFrameBounds

/-! The effective weak-line conclusion in one vertex frame. The first contact
test and the retained matrix test are transferred to the same physical disk.
When that parent is too short for the line tests, its inverse squared radius
controls the bounded coefficients directly. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem chartCertificate.weaken_bounds {n m m' : ℕ} {f : (Fin n → ℂ) → ℂ} {r H H' A A' : ℝ}
    (h : chartCertificate f r H A m) (hh : H ≤ H') (ha : A ≤ A') (hm : m ≤ m') :
    chartCertificate f r H' A' m' := by
  obtain ⟨s,k,hs,hs',hk,hk'⟩ := h
  exact ⟨s,k,hs,hs'.trans hh,hk.trans hm,hk'.mono le_rfl ha⟩

def VertexTestFrame.lineJetSize {P : TaylorParent 2} (v : VertexTestFrame P) :=
  v.neck^2+(v.coeff 1 0)^2+v.coeff 0 0+
    (|v.coeff 0 1|+|v.coeff 0 3|+|v.coeff 0 5|)+|v.coeff 0 2|

theorem VertexFrameBounds.lineJetSize {P : TaylorParent 2} {v : VertexTestFrame P} {t τ M : ℝ}
    (h : VertexFrameBounds v t τ M) : v.lineJetSize ≤ M^4+M^2+5*M := by
  have ha := v.amplitude_pos
  have hm := zero_le_one.trans h.one_le
  have hneck : |v.neck| ≤ M^2 := by
    change |v.a*v.coeff 1 1/2| ≤ _
    rw [abs_div,abs_mul,abs_of_pos ha]
    have hh := mul_le_mul h.amplitude (h.coefficients 1 1 (by decide)) (abs_nonneg _) hm
    norm_num
    nlinarith only [hh,sq_nonneg M]
  have hneck₂ := pow_le_pow_left₀ (abs_nonneg _) hneck 2
  have hnormal := pow_le_pow_left₀ (abs_nonneg _) (h.coefficients 1 0 (by decide)) 2
  rw [sq_abs] at hneck₂ hnormal
  unfold VertexTestFrame.lineJetSize
  nlinarith only [hneck₂,hnormal,(le_abs_self _).trans (h.coefficients 0 0 (by decide)),
    h.coefficients 0 1 (by decide),h.coefficients 0 3 (by decide),h.coefficients 0 5 (by decide),
    h.coefficients 0 2 (by decide)]

private theorem bootstrap_line_le {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) :
    L+1 ≤ vertexBootstrapConstant M L := by
  dsimp only [vertexBootstrapConstant]
  linarith only [hM,mul_nonneg (by positivity : 0 ≤ 16*M) (by positivity : 0 ≤ L+4096)]

private theorem line_sum_le {b n m S q B L D : ℝ} (hB : 0 ≤ B)
    (hq : q ≤ B) (hfirst : b^2+m+S ≤ L*B) (hn : n^2 ≤ D*B) (hLD : L+1 ≤ D) :
    b^2+n^2+m+S+q ≤ 2*D*B := by
  linarith only [hq,hfirst,hn,mul_le_mul_of_nonneg_right hLD hB]

theorem vertex_parent_line_estimate :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ (P : TaylorParent 2) (v : VertexTestFrame P) (N : ℕ) {r t τ M : ℝ},
      VertexFrameBounds v t τ M → 0 ≤ r → v.covers r (1/128) →
      |v.γ*v.neck| ≤ c → ‖v.quartic‖ ≤ c → v.a*v.coeff 0 2 ≤ 1/2 →
      let A := v.contactConstant
      let J := A*(1+2*A*(4*M+1))
      let K₀ := 1+K*J*((v.γ^2)⁻¹+v.unscale)*(N+2 : ℝ)^4
      let L := 8*K₀*(1+4608*(4096*K₀)^5)
      let D := vertexBootstrapConstant M L
      let I := v.secondInverse N D
      let T := v.secondRadius N D
      let s := v.lineRadius N D
      let G := 1+4096*K₀+s
      let C := 2*(1+vertexPencilConstant N D v.a*T^12*(2048*s^3+2))
      let U := max v.unscale (I^2/v.a)
      chartCertificate P.f r (U*(3/4)^(N+3)) (U*(384*9^(N+4))) (8*(N+5)+1) ∨
        v.lineJetSize ≤ 2*D*C*t+4*(M^4+M^2+5*M)*G^2/(P.L : ℝ)^2 := by
  obtain ⟨c,K,hc,hK,H⟩ := vertex_parent_longitudinal
  refine ⟨c,K,hc,hK,?_⟩
  intro P v N r t τ M h hr hcov hneck hq hδ A J K₀ L D I T s G C U
  have hM := zero_le_one.trans h.one_le
  have hg := v.scale_pos
  have ha := v.amplitude_pos
  have hTr := v.radius_le
  have ht := (sq_nonneg _).trans h.ratio
  have hA : 0 ≤ A := by dsimp [A,VertexTestFrame.contactConstant]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hu := v.unscale_pos
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLD : L+1 ≤ D := bootstrap_line_le hM hL
  have hD₁ : 1 ≤ D := (le_add_of_nonneg_left hL).trans hLD
  have hD := zero_le_one.trans hD₁
  have hE := vertexPencilConstant_nonneg N hD ha.le
  have hS : 0 ≤ s := by
    have hW : 0 ≤ v.rectangleWidth := by unfold VertexTestFrame.rectangleWidth; positivity
    have hm : 0 ≤ v.horizontalMass := by unfold VertexTestFrame.horizontalMass; positivity
    have hi : 0 ≤ I := by dsimp only [I,VertexTestFrame.secondInverse]; positivity
    have hR : 0 ≤ v.secondRadius N D := mul_nonneg hW hi
    dsimp only [s,VertexTestFrame.lineRadius]
    positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpL : 0 < (P.L : ℝ) := P.radius_pos
  have hshort : 0 ≤ 4*(M^4+M^2+5*M)*G^2/(P.L : ℝ)^2 := by positivity
  by_cases hparent : G ≤ (P.L : ℝ)/2
  · have hL₁ : 4096*K₀ ≤ (P.L : ℝ)/2 := ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right hS) : 4096*K₀ ≤ G).trans hparent
    have hL₂ : s ≤ (P.L : ℝ)/2 := (le_add_of_nonneg_left (by positivity : 0 ≤ 1+4096*K₀) : s ≤ G).trans hparent
    rcases H P v N hcov hneck hq h.weak_quartic h.parent h.ratio h.mixed_cubic h.mixed_quartic h.mixed_fifth
      h.weak_mass with hstop | ⟨_,hline⟩
    · left
      apply hstop.weaken_bounds (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) _ (by omega)
      have hU₀ : 0 ≤ U := hu.le.trans (le_max_left ..)
      have H₁ : (384 : ℝ) ≤ 384*9^(N+4) := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
      exact mul_le_mul (le_max_left ..) H₁ (by norm_num) hU₀
    obtain ⟨hfirst,_⟩ := hline hL₁
    obtain ⟨w,hw,ha',hγ,hT,hγ₁,hW,hcover,hR,hγE,hs,hs'⟩ := v.second_rectangle N hD₁ hr hcov hL₂
    have Hc := h.depth_data hL hw ha' hγ₁ hW hfirst
    have hcoeff : w.coeff = v.coeff := congrArg vertexJetCoeff hw
    have hdepth := vertex_parent_small_quadratic N Hc hcover (by simpa only [ha',hcoeff] using hδ) hR
      (by simpa only [hcoeff] using h.weak_quartic) hs hL₂ (by simpa only [ha'] using hγE)
      (by simpa only [ha'] using hs')
    rcases hdepth with hstop|hweak
    · left
      have hh : w.unscale = I^2/v.a := by
        change (w.γ^2*w.a)⁻¹=_
        rw [hγ,ha']; simp [I,div_eq_mul_inv,mul_comm]
      rw [hh] at hstop
      exact hstop.weaken_bounds (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) le_rfl
    · right
      rw [hcoeff,ha',hT] at hweak
      let B := max |v.coeff 0 2| t
      change B ≤ C*t at hweak
      have hB := (abs_nonneg _).trans (le_max_left |v.coeff 0 2| t)
      have hN := Hc.normal
      rw [hcoeff] at hN
      have hh : v.lineJetSize ≤ 2*D*B := line_sum_le hB (le_max_left ..) hfirst hN hLD
      exact hh.trans ((mul_le_mul_of_nonneg_left hweak (by positivity : 0 ≤ 2*D)).trans
        ((by ring : 2*D*(C*t) = 2*D*C*t).le.trans (le_add_of_nonneg_right hshort)))
  · right
    let B := M^4+M^2+5*M
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hspan : (P.L : ℝ) ≤ 2*G := ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp (le_of_not_ge hparent)).trans_eq (mul_comm ..)
    have hpow := pow_le_pow_left₀ hpL.le hspan 2
    have hh : B ≤ 4*B*G^2/(P.L : ℝ)^2 := by
      rw [le_div_iff₀ (pow_pos hpL _)]
      exact (mul_le_mul_of_nonneg_left hpow hB).trans_eq (by ring)
    exact h.lineJetSize.trans (hh.trans (le_add_of_nonneg_left (by positivity)))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
