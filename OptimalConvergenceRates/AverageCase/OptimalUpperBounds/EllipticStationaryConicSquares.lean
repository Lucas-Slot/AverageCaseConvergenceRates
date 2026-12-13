import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticPhysicalLaurentLifts
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticRadialNormalCorrection
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticStraightenedProfile
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticConicRemainderSquare
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticRadialInverse

/-! Bounded real analytic squares in physical coordinates from a stationary
radial graph and a uniformly controlled factor of its conic trace. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_stationary_conic_squares {b D τ R c₀ c e A : ℝ} (hb : 16 ≤ b) (hR : 0 < R)
    (hR₁ : R ≤ 1) (hgs : D*τ/R^4 ≤ 1/16) (hc₀ : |c₀-c| ≤ e) (hA₀ : 0 ≤ A)
    {P G : ℂ × ℂ → ℂ} {H : ℂ → ℂ}
    (hP : AnalyticOnNhd ℂ P (ball 0 (4*b))) (hbP : ∀ w ∈ ball (0 : ℂ × ℂ) (4*b), ‖P w‖ ≤ D*τ)
    (hpos : ∀ w ∈ ball (0 : ℂ × ℂ) (4*b), w.2=conj w.1 → 0 ≤ ellipticPhysicalProfile (R^2) c₀ P w)
    (hG : AnalyticOnNhd ℂ G (ball 0 (2*b)))
    (hg : ∀ x ∈ ball (0 : ℂ × ℂ) (2*b), ‖G x‖ ≤ D*τ/R^4 ∧
      (x.2=conj x.1 → (G x).im=0) ∧ (x.1*x.2 = ((R^2 : ℝ) : ℂ) →
        HasDerivAt (fun t : ℂ ↦ ellipticPhysicalProfile (R^2) c₀ P ((1+t) • x)) 0 (G x)))
    (hH : AnalyticOnNhd ℂ H (openAnnulus (R/(2*b)) (R/(2*b))⁻¹))
    (he : ∀ z ∈ openAnnulus (R/(2*b)) (R/(2*b))⁻¹,
      H z*ellipticCircleReflect H z = ellipticConicTrace R c₀ P G z-c)
    (hA : ∀ z : ℂ, ‖z‖=R/b ∨ ‖z‖=b/R → ‖H z‖ ≤ A)
    (hsmall : D*τ+3*(2*b)^2*(5*(2*b)^2+2)*(D*τ/R^4)+e+
      2*((1+((b/2)^2+R^2)/(2*R^2))*(4*A))^2 ≤ 1/2)
    (hM : (1+((b/2)^2+R^2)/(2*R^2))*(4*A) ≤ 1) :
    ∃ p q k : ℂ × ℂ → ℂ, ∀ y ∈ ball (0 : ℂ × ℂ) (b/16),
        (AnalyticAt ℂ p y ∧ AnalyticAt ℂ q y ∧ AnalyticAt ℂ k y) ∧
        (‖p y‖ ≤ 1 ∧ ‖q y‖ ≤ 1 ∧ ‖k y‖ ≤ 2*((b/8)^2+1)) ∧
        (y.2=conj y.1 → (p y).im=0 ∧ (q y).im=0 ∧ (k y).im=0) ∧
        ellipticPhysicalProfile (R^2) c₀ P y = c+(p y)^2+(q y)^2+(k y)^2 := by
  let a := R^2
  let M := (1+((b/2)^2+a)/(2*a))*(4*A)
  have ha := sq_pos_of_pos hR
  have ha₁ : a ≤ 1 := pow_le_one₀ hR.le hR₁
  have hb₀ : 0 < b := by linarith
  obtain ⟨f,g,hfg,hfb,hfr,hfe⟩ := elliptic_physical_laurent_lifts hR (by linarith only [hR₁,hb])
    hA₀ hH hA
  have hbb : ball (0 : ℂ × ℂ) (b/2) ⊆ ball 0 b := ball_subset_ball (by linarith)
  have inc (x : ℂ × ℂ) (hx : x ∈ ball 0 (b/4)) : x ∈ ball 0 (b/2/2) := by simpa only [show b/2/2 = b/4 by ring] using hx
  obtain ⟨hp,hp'⟩ := elliptic_normal_correction ha (half_pos hb₀) (f := f)
    (fun x hx ↦ (hfg x (hbb hx)).1) (fun x hx ↦ (hfb x (ball_subset_closedBall hx)).1)
    (fun x _ hx ↦ (hfr x hx).1)
  obtain ⟨hq,hq'⟩ := elliptic_normal_correction ha (half_pos hb₀) (f := g)
    (fun x hx ↦ (hfg x (hbb hx)).2) (fun x hx ↦ (hfb x (ball_subset_closedBall hx)).2)
    (fun x _ hx ↦ (hfr x hx).2)
  let F := ellipticStraightenedProfile a c₀ P G
  have h4 : 2*(2*b)=4*b := by ring
  obtain ⟨hF,hFx⟩ := elliptic_straightened_profile (by positivity : 0 < 2*b) ha.le ha₁
    (hgs.trans (by norm_num)) (h4.symm ▸ hP) (h4.symm ▸ hbP) (h4.symm ▸ hpos) hG hg
  have inc₁ : ball (0 : ℂ × ℂ) (b/4) ⊆ ball 0 (b/2) := ball_subset_ball (by linarith)
  have inc₂ : ball (0 : ℂ × ℂ) (b/2) ⊆ ball 0 (2*b) := ball_subset_ball (by linarith)
  have inc₃ : closedBall (0 : ℂ × ℂ) (b/8) ⊆ ball 0 (b/4) := closedBall_subset_ball (by linarith)
  have hr₈ : 1 ≤ (b/8)^2-a := by nlinarith only [ha₁,sq_nonneg (b/8-2),hb]
  let V := D*τ+3*(2*b)^2*(5*(2*b)^2+2)*(D*τ/R^4)+e
  have hbudget : V+2*M^2 ≤ ((b/8)^2-a)^2/2 :=
    hsmall.trans (by nlinarith only [hr₈,sq_nonneg ((b/8)^2-a-1)])
  obtain ⟨k,hk,hk'⟩ := elliptic_conic_remainder_square (b := b/8) (L := b/4)
    (by positivity) (by linarith) ha (by linarith only [hr₈]) hbudget
    (F := F) (c := c) (hF.mono (inc₁.trans inc₂)) (hp.mono inc₁) (hq.mono inc₁)
    (fun x hx ↦ by
      have hx' := inc₃ hx
      refine ⟨?_,(hp' x (inc x hx')).1,(hq' x (inc x hx')).1⟩
      have heq : F x-(x.1*x.2-a)^2-c = (F x-(x.1*x.2-a)^2-c₀)+((c₀-c:ℝ):ℂ) := by push_cast; ring
      rw [heq]
      apply (norm_add_le ..).trans
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact add_le_add (hFx x (inc₂ (inc₁ hx'))).1 hc₀)
    (fun x hx hxr ↦ by
      have hx' := inc₃ (ball_subset_closedBall hx)
      exact ⟨(hFx x (inc₂ (inc₁ hx'))).2.1 hxr,(hp' _ (inc _ hx')).2.1 hxr,
        (hq' _ (inc _ hx')).2.1 hxr⟩)
    (fun x hx hxy ↦ by
      obtain ⟨hfp,hdp⟩ := (hp' x (inc _ hx)).2.2 hxy
      obtain ⟨hfq,hdq⟩ := (hq' x (inc _ hx)).2.2 hxy
      have hxL := inc₂ (inc₁ hx)
      obtain ⟨hz,hparam⟩ := ellipticConicPoint_param hR (by positivity : 0 < 2*b) hxL hxy
      refine ⟨?_,(hFx x hxL).2.2 hxy,hdp,hdq⟩
      rw [hfp,hfq,hfe x (hbb (inc₁ hx)) hxy,he _ hz]
      simp only [ellipticConicTrace,hparam,F,ellipticStraightenedProfile,a])
  have inc₄ : ball (0 : ℂ × ℂ) (b/8) ⊆ ball 0 (2*b) := ball_subset_ball (by linarith)
  obtain ⟨J,hJ,hj⟩ := elliptic_radial_inverse (by positivity : 0 < b/8) hgs (hG.mono inc₄)
    (fun x hx ↦ (hg x (inc₄ hx)).1) (fun x hx ↦ (hg x (inc₄ hx)).2.1)
  refine ⟨ellipticNormalCorrection a f ∘ J,ellipticNormalCorrection a g ∘ J,k ∘ J,?_⟩
  intro y hy
  have hy' : y ∈ ball (0 : ℂ × ℂ) (b/8/2) := by simpa only [show b/8/2=b/16 by ring] using hy
  obtain ⟨hJy,hJr,hJi⟩ := hj y hy'
  have hx : J y ∈ ball (0 : ℂ × ℂ) (b/8) := mem_ball_zero_iff.mpr (hJy.trans_lt (by linarith only [mem_ball_zero_iff.mp hy]))
  have hx' := inc₃ (ball_subset_closedBall hx)
  obtain ⟨hpb,hpr,_⟩ := hp' _ (inc _ hx')
  obtain ⟨hqb,hqr,_⟩ := hq' _ (inc _ hx')
  obtain ⟨hkb,hkr,heq⟩ := hk' _ hx
  refine ⟨⟨(hp _ (inc₁ hx')).comp (hJ y hy'),(hq _ (inc₁ hx')).comp (hJ y hy'),(hk _ hx).comp (hJ y hy')⟩,
    ⟨hpb.trans hM,hqb.trans hM,hkb.trans (by linarith only [ha₁])⟩,
    fun hyr ↦ ⟨hpr (hJr hyr),hqr (hJr hyr),hkr (hJr hyr)⟩,?_⟩
  simpa only [F,ellipticStraightenedProfile,hJi,Function.comp_apply] using heq

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
