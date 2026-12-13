import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-! Quadratic growth outside a small set of planar linear tilts.
Minimize the objective with a concave quadratic subtracted, then translate the slope
by twice the curvature times a minimizer. The inverse slope map is nonexpanding. -/

noncomputable section

open MeasureTheory Set Metric
open scoped InnerProductSpace
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

abbrev TiltPlane := EuclideanSpace ℝ (Fin 2)

private theorem volume_image_nonexpanding {S : Set TiltPlane} {f : TiltPlane → TiltPlane} (hf : LipschitzOnWith 1 f S) :
    volume (f '' S) ≤ volume S := by
  have hh := hf.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ (2:ℕ))
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hh
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2, Measure.euclideanHausdorffMeasure_def]
  simpa only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] using
    mul_le_mul_of_nonneg_left hh (bot_le : 0 ≤ (↑(Measure.addHaarScalarFactor (volume : Measure TiltPlane) μH[(2:ℕ)]) : ENNReal))

def tiltedObjective (P : TiltPlane → ℝ) (a x : TiltPlane) := P x - ⟪a,x⟫_ℝ

/-- At a good slope a single point provides quadratic growth on the entire compact set. -/
def HasQuadraticGrowth (P : TiltPlane → ℝ) (K : Set TiltPlane) (curv : ℝ) (a : TiltPlane) : Prop :=
  ∃ x ∈ K, ∀ y ∈ K, curv * ‖y-x‖^2 ≤ tiltedObjective P a y - tiltedObjective P a x

private theorem strong_tilt {P : TiltPlane → ℝ} {K : Set TiltPlane} {curv : ℝ} {b x : TiltPlane} (hx : x ∈ K)
    (hmin : ∀ y ∈ K, tiltedObjective (fun u ↦ P u - curv*‖u‖^2) b x ≤
      tiltedObjective (fun u ↦ P u - curv*‖u‖^2) b y) : HasQuadraticGrowth P K curv (b+(2*curv) • x) := by
  refine ⟨x,hx,?_⟩
  intro y hy
  have h := hmin y hy
  simp only [tiltedObjective, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_sub_sq_real, real_inner_comm y x] at *
  linarith

private theorem expansive_slopes {Q : TiltPlane → ℝ} {K : Set TiltPlane} {t : ℝ} (ht : 0 ≤ t) {b b' x x' : TiltPlane}
    (hx : x ∈ K) (hx' : x' ∈ K) (hm : ∀ y ∈ K, tiltedObjective Q b x ≤ tiltedObjective Q b y)
    (hm' : ∀ y ∈ K, tiltedObjective Q b' x' ≤ tiltedObjective Q b' y) :
    dist b b' ≤ dist (b+t • x) (b'+t • x') := by
  have h1 := hm x' hx'
  have h2 := hm' x hx
  have hh : 0 ≤ ⟪b-b',x-x'⟫_ℝ := by
    simp only [tiltedObjective] at h1 h2
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    linarith
  rw [dist_eq_norm, dist_eq_norm, show (b+t • x)-(b'+t • x') = (b-b')+t • (x-x') by
    rw [smul_sub]; abel]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_add_sq_real, real_inner_smul_right]
  nlinarith [mul_nonneg ht hh, sq_nonneg ‖t • (x-x')‖]

private theorem area_disk {a : TiltPlane} {b : ℝ} (hb : 0 ≤ b) :
    volume.real (closedBall a b) = b^2 * Real.pi := by
  simp [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_ofReal hb,
    ENNReal.toReal_ofReal Real.pi_pos.le]

/-- On a slope disk of radius `b`, the exceptional area is at most `4πDλb`.
This holds for every continuous objective on a compact set of spatial radius `D`.
The good set supplied here is compact, so the exceptional majorant is measurable. -/
theorem planar_tilt_quadratic_growth {K : Set TiltPlane} (hK : IsCompact K) (hne : K.Nonempty)
    {P : TiltPlane → ℝ} (hP : ContinuousOn P K) {D b curv : ℝ} (hb : 0 ≤ b) (hcurv : 0 < curv)
    (hD : ∀ x ∈ K, ‖x‖ ≤ D) (a₀ : TiltPlane) :
    ∃ S : Set TiltPlane, IsCompact S ∧ S ⊆ closedBall a₀ b ∧
      (∀ a ∈ S, HasQuadraticGrowth P K curv a) ∧
      volume.real (closedBall a₀ b \ S) ≤ 4*Real.pi*D*curv*b := by
  classical
  have hD₀ : 0 ≤ D := let ⟨x,hx⟩ := hne; (norm_nonneg x).trans (hD x hx)
  by_cases hb' : 2*curv*D ≤ b
  swap
  · refine ⟨∅,isCompact_empty,empty_subset _,by simp,?_⟩
    rw [sdiff_empty, area_disk hb]
    have := mul_le_mul_of_nonneg_right (le_of_not_ge hb') hb
    nlinarith [mul_le_mul_of_nonneg_right this Real.pi_pos.le, mul_nonneg (mul_nonneg
      (mul_nonneg Real.pi_pos.le hD₀) hcurv.le) hb]
  let r := b - 2*curv*D
  let Q (x : TiltPlane) := P x - curv*‖x‖^2
  have hQ : ContinuousOn Q K := hP.sub (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  let Γ : Set (TiltPlane × K) := (closedBall a₀ r ×ˢ univ) ∩
    ⋂ y : K, {p : TiltPlane × K | tiltedObjective Q p.1 p.2.val ≤ tiltedObjective Q p.1 y.val}
  let T (p : TiltPlane × K) := p.1+(2*curv) • p.2.val
  have hcΓ : IsCompact Γ := by
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    apply ((isCompact_closedBall a₀ r).prod isCompact_univ).inter_right
    apply isClosed_iInter
    intro y
    apply isClosed_le
    · exact (hQ.restrict.comp continuous_snd).sub (continuous_fst.inner (continuous_subtype_val.comp continuous_snd))
    · exact continuous_const.sub (continuous_fst.inner continuous_const)
  have hcT : Continuous T := by dsimp [T]; fun_prop
  let S := T '' Γ
  have hS : IsCompact S := hcΓ.image hcT
  have hmin {p : TiltPlane × K} (hp : p ∈ Γ) (y : TiltPlane) (hy : y ∈ K) :
      tiltedObjective Q p.1 p.2.val ≤ tiltedObjective Q p.1 y := (mem_iInter.mp hp.2 ⟨y,hy⟩)
  have hsub : S ⊆ closedBall a₀ b := by
    rintro a ⟨p,hp,rfl⟩
    have hdist : dist p.1 a₀ ≤ r := hp.1.1
    have hnorm := hD _ p.2.property
    change dist (p.1+(2*curv) • p.2.val) a₀ ≤ b
    rw [dist_eq_norm, show p.1+(2*curv) • p.2.val-a₀ = (p.1-a₀)+(2*curv) • p.2.val by abel]
    apply (norm_add_le ..).trans
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
    dsimp [r] at hdist
    linarith [mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ 2*curv)]
  refine ⟨S,hS,hsub,?_,?_⟩
  · rintro a ⟨p,hp,rfl⟩
    exact strong_tilt p.2.property (hmin hp)
  let pick (a : TiltPlane) : TiltPlane × K := if ha : a ∈ S then ha.choose else (a₀,⟨hne.choose,hne.choose_spec⟩)
  have hspec {a : TiltPlane} (ha : a ∈ S) : pick a ∈ Γ ∧ T (pick a) = a := by
    simpa [pick,ha] using ha.choose_spec
  let f (a : TiltPlane) := (pick a).1
  have hdist {p q : TiltPlane × K} (hp : p ∈ Γ) (hq : q ∈ Γ) :
      dist p.1 q.1 ≤ dist (T p) (T q) :=
    expansive_slopes (by positivity) p.2.property q.2.property (hmin hp) (hmin hq)
  have hlip : LipschitzOnWith 1 f S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b' hb'
    simpa only [NNReal.coe_one, one_mul, f, (hspec ha).2, (hspec hb').2] using
      hdist (hspec ha).1 (hspec hb').1
  have hsurj : closedBall a₀ r ⊆ f '' S := by
    intro a ha
    obtain ⟨x,hx,hx'⟩ := hK.exists_isMinOn hne (hQ.sub (continuous_const.inner continuous_id).continuousOn)
    let p : TiltPlane × K := (a,⟨x,hx⟩)
    have hp : p ∈ Γ := ⟨⟨ha,mem_univ _⟩,mem_iInter.mpr fun y ↦ hx' y.property⟩
    have hTp : T p ∈ S := mem_image_of_mem T hp
    refine ⟨T p,hTp,?_⟩
    apply dist_le_zero.mp
    simpa only [(hspec hTp).2, dist_self] using hdist (hspec hTp).1 hp
  have hv := (measure_mono hsurj).trans (volume_image_nonexpanding hlip)
  have hv' : volume.real (closedBall a₀ r) ≤ volume.real S := ENNReal.toReal_mono hS.measure_ne_top hv
  rw [measureReal_sdiff hsub hS.measurableSet (isCompact_closedBall ..).measure_ne_top, area_disk hb]
  rw [area_disk (by dsimp [r]; linarith)] at hv'
  dsimp [r] at hv'
  nlinarith [mul_nonneg (sq_nonneg (2*curv*D)) Real.pi_pos.le]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
