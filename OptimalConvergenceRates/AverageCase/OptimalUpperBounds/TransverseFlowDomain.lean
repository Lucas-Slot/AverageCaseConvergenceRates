import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransversePolynomialGradient
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ContactInverseRegularity

/-! The quantitative parameter domain for the transverse pencil. The
finite polynomial varies in a weighted coefficient norm. Its vertical
derivative on the axis has an additional factor of t. -/

noncomputable section

open Set
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

structure TransversePencilData where
  t : ℝ
  c₀ : ℝ
  c₁ : ℝ
  D : BidiskWiener
  C : BidiskWiener
  E : BidiskWiener
  Ex : BidiskWiener
  Ey : BidiskWiener

def TransversePencilData.core (d : TransversePencilData) : BidiskWiener :=
  seriesMonomial (2,2)+d.t^2 • seriesMonomial (0,2)+d.C

def TransversePencilData.current (d : TransversePencilData) {N : ℕ} (u : ℝ) (s : TransverseParameters N) :=
  d.core+transversePolynomial N d.t s+(1-u) • d.E

def TransversePencilData.errorX (d : TransversePencilData) {N : ℕ} (u : ℝ) (s : TransverseParameters N) :=
  (1/2 : ℝ) • (transverseRawX N s+(1-u) • d.Ex)

def TransversePencilData.errorY (d : TransversePencilData) {N : ℕ} (u : ℝ) (s : TransverseParameters N) :=
  (1/2 : ℝ) • (transverseParameterY N d.t s+(1-u) • d.Ey)

def TransversePencilData.velocity (d : TransversePencilData) {N : ℕ} (u : ℝ) (s : TransverseParameters N) :=
  transverseVelocity d.t d.c₀ d.c₁ d.D (d.errorX u s) (d.errorY u s) d.E

structure TransverseFlowDomain (d : TransversePencilData) (N : ℕ) (a : ℝ) : Prop where
  positive : 0 < d.t
  depth : d.t^2 ≤ 1/2
  quotient : ‖d.D‖ ≤ 1
  offset : |d.c₀| ≤ (1/1024)*d.t
  slope : |d.c₁| ≤ 1/1024
  gradient_x : ‖d.Ex‖ ≤ (1/1024)*d.t
  gradient_y : ‖d.Ey‖ ≤ (1/1024)*d.t
  vertical_y : ‖wienerVertical d.Ey‖ ≤ (1/1024)*d.t^2
  radius : (N+2 : ℝ)*a ≤ (1/1024)*d.t
  speed : 30*vertexWeight d.t d.E ≤ a

variable {d : TransversePencilData} {N : ℕ} {a : ℝ}

theorem TransverseFlowDomain.scale_le (h : TransverseFlowDomain d N a) : d.t ≤ 1 := by
  nlinarith only [h.depth,sq_nonneg (d.t-1)]

theorem TransverseFlowDomain.radius_nonneg (h : TransverseFlowDomain d N a) : 0 ≤ a :=
  (mul_nonneg (by norm_num) (vertexWeight_nonneg h.positive.le _)).trans h.speed

theorem TransverseFlowDomain.current_bounds (h : TransverseFlowDomain d N a)
    {u : ℝ} (hu : u ∈ Icc 0 1) {s : TransverseParameters N} (hs : ‖s‖ ≤ a) :
    ‖d.errorX u s‖ ≤ (1/1024)*d.t ∧ ‖d.errorY u s‖ ≤ (1/1024)*d.t ∧
    ‖wienerVertical (d.errorY u s)‖ ≤ (1/1024)*d.t^2 := by
  obtain ⟨_,hx,hy,_,hvy⟩ := transversePolynomial_bounds h.positive.le h.scale_le s
  have hN := mul_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ)) h.radius_nonneg
  have h₂ : 2*a ≤ (1/1024)*d.t := by linarith only [h.radius,hN]
  have h₃ : 2*d.t*a ≤ (1/1024)*d.t^2 := by
    linear_combination mul_le_mul_of_nonneg_left h₂ h.positive.le
  have he (f : BidiskWiener) : ‖(1-u) • f‖ ≤ ‖f‖ := by
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hu.1])
  have half (P E : BidiskWiener) (M : ℝ) (hp : ‖P‖ ≤ M) (he' : ‖E‖ ≤ M) :
      ‖(1/2 : ℝ) • (P+(1-u) • E)‖ ≤ M := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    linarith only [norm_add_le P ((1-u) • E),hp,(he E).trans he']
  refine ⟨half _ _ _ (hx.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans h.radius))
    h.gradient_x,half _ _ _ (hy.trans ((mul_le_mul_of_nonneg_left hs (by norm_num)).trans h₂))
    h.gradient_y,?_⟩
  simp only [TransversePencilData.errorY,map_smul,map_add]
  exact half _ _ _ (hvy.trans ((mul_le_mul_of_nonneg_left hs
    (mul_nonneg (by norm_num) h.positive.le)).trans h₃)) h.vertical_y

theorem TransverseFlowDomain.velocity_bounds (h : TransverseFlowDomain d N a)
    {u : ℝ} (hu : u ∈ Icc 0 1) {s : TransverseParameters N} (hs : ‖s‖ ≤ a) :
    let V := d.velocity u s
    let B := vertexWeight d.t d.E
    wienerMul (transverseHorizontalColumn d.t d.c₀ d.c₁ d.D+d.errorX u s) V.x +
      wienerMul (transverseVerticalColumn d.t+d.errorY u s) V.y + V.low = d.E ∧
    transverseLow V.low = V.low ∧ ‖V.x‖ ≤ 30*B/d.t ∧ ‖wienerVertical V.x‖ ≤ 12*B ∧
      ‖V.y‖ ≤ 78*B/d.t ∧ vertexWeight d.t V.low ≤ 30*B := by
  obtain ⟨hx,hy,hv⟩ := h.current_bounds hu hs
  simpa only [mul_one,TransversePencilData.velocity] using! transverse_perturbed_division (K := 1) (ε := 1/1024) (η := 1/1024)
    h.positive h.depth le_rfl (by norm_num) (by norm_num) (by norm_num) h.offset h.slope
    d.D _ _ d.E h.quotient hx hy hv (by norm_num)

structure TransverseVelocity.RegularAt {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (V : T → TransverseVelocity) (z : T) : Prop where
  x : ContDiffAt ℝ 1 (fun s ↦ (V s).x) z
  y : ContDiffAt ℝ 1 (fun s ↦ (V s).y) z
  low : ContDiffAt ℝ 1 (fun s ↦ (V s).low) z

theorem TransverseFlowDomain.velocity_regular (h : TransverseFlowDomain d N a)
    {z : ℝ × TransverseParameters N} (hu : z.1 ∈ Icc 0 1) (hs : ‖z.2‖ ≤ a) :
    TransverseVelocity.RegularAt (fun p : ℝ × TransverseParameters N ↦ d.velocity p.1 p.2) z := by
  let V := transverseDivision d.t d.c₀ d.c₁ d.D
  let J (p : ℝ × TransverseParameters N) := transverseColumnError V (d.errorX p.1 p.2) (d.errorY p.1 p.2)
  have hc : ContDiffAt ℝ 1 J z := by
    have Hx : ContDiffAt ℝ 1 (fun p : ℝ × TransverseParameters N ↦ d.errorX p.1 p.2) z := by
      unfold TransversePencilData.errorX
      fun_prop
    have Hy : ContDiffAt ℝ 1 (fun p : ℝ × TransverseParameters N ↦ d.errorY p.1 p.2) z := by
      unfold TransversePencilData.errorY
      fun_prop
    exact (contDiffAt_const.add ((wienerMul.contDiff.contDiffAt.comp z Hx).clm_comp contDiffAt_const)).add
      ((wienerMul.contDiff.contDiffAt.comp z Hy).clm_comp contDiffAt_const)
  obtain ⟨hx,hy,hv⟩ := h.current_bounds hu hs
  have hh := transverse_column_small (K := 1) (ε := 1/1024) (η := 1/1024) h.positive h.depth le_rfl
    (by norm_num) (by norm_num) (by norm_num) h.offset h.slope d.D _ _ h.quotient hx hy hv (by norm_num)
  have hg := ((vertexNeumann_contDiffAt h.positive h.scale_le (J z) hh).comp z hc).clm_apply
    (contDiffAt_const (c := d.E))
  exact ⟨V.x.contDiff.contDiffAt.comp z hg,V.y.contDiff.contDiffAt.comp z hg,V.low.contDiff.contDiffAt.comp z hg⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
