import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalBlockRows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealHardParabola
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HardParabolaComparison
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HardMetricComparison

/-! The sampled central hard axes, after undoing their dilation, are the
stationary axes of the real Gaussian Taylor polynomial in the fixed flag. -/

noncomputable section

open Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem realBlockSlice_hard {h : ℕ} (z : Fin (1+h) → ℝ) :
    realBlockSlice ((0,z) : RealFlagBlock h)=(0,realSlice z) := by
  apply Prod.ext _ rfl
  ext i
  simp [realBlockSlice,realSlice]

theorem physicalBlockScale_hard {h : ℕ} {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (N : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) (z : Fin (1+h) → ℝ) :
    physicalBlockScale ha hδ N (0,z)=(0,physicalHardScale hδ N z) := by
  refine Prod.ext ?_ ?_
  · change (δ*a) • (0 : Fin 2 → ℝ)=0
    rw [smul_zero]
  · rfl

theorem sampled_raw_hard_positive {h d : ℕ} (hd : 3 ≤ 2*d) {a δ c B R t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
    {P : StoppingInput (3+h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) :
    let g := packedFlagJet (fullProjectiveJet p U F).val
    ∀ z : Fin (1+h) → ℝ, z ≠ 0 → 0 < fderiv ℝ (fderiv ℝ g) 0 (0,z) (0,z) := by
  intro g z hz
  let K := physicalHardScale hδ.ne' S.N
  let q := K.symm z
  have he : K q=z := K.apply_symm_apply z
  have hn : q ≠ 0 := by intro hq; rw [hq,map_zero] at he; exact hz he.symm
  have HH := (sampled_packed_jet_rows hd S).1 (0,q) (0,q)
  rw [realBlockSlice_hard,physicalBlockScale_hard,show physicalHardScale hδ.ne' S.N q=z from he] at HH
  have hb := (hard_metric_bounds _ S.hessian_bound q).1
  change fiberHessian S.f 0 (realSlice q) (realSlice q)=((2/(δ^2*a^4)*fderiv ℝ (fderiv ℝ g) 0 (0,z) (0,z) : ℝ) : ℂ) at HH
  rw [HH,ofReal_re] at hb
  exact pos_of_mul_pos_right ((sq_pos_of_pos (norm_pos_iff.mpr hn)).trans_le hb) (by positivity)

theorem sampled_central_physical_axes {h d : ℕ} (hd : 3 ≤ 2*d) {a δ c B R t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
    {P : StoppingInput (3+h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) (u : Fin 2 → ℝ) :
    let g := packedFlagJet (fullProjectiveJet p U F).val
    let l := realHardTangent g u
    let w := realHardBend g l
    let T := physicalBlockMap ha.ne' hδ.ne' S.N
    let v := centralHardTangent S.f S.hessian_bound (realSlice u)
    let b := centralHardBend S.f S.hessian_bound v
    T v=realSlice ((δ*a) • flagRealPacking h l) ∧ T b=realSlice ((δ*a)^2 • flagRealPacking h w) := by
  intro g l w T v b
  let K := physicalHardScale hδ.ne' S.N
  let D := physicalBlockScale ha.ne' hδ.ne' S.N
  let m := 2/(δ^2*a^4)
  let s := δ*a
  let x : RealFlagBlock h := (u,K.symm (s • l.2))
  let y : RealFlagBlock h := (0,K.symm (s^2 • w.2))
  have hDx : D x=s • l := Prod.ext rfl (K.apply_symm_apply _)
  have hDy : D y=s^2 • w := by
    refine Prod.ext ?_ (K.apply_symm_apply _)
    change s • (0 : Fin 2 → ℝ)=s^2 • 0
    simp
  have hstat := real_hard_parabola_rows (realHardMatrix_invertible (sampled_raw_hard_positive hd S)) u
  obtain ⟨h₂,h₃⟩ := sampled_packed_jet_rows hd S
  let e (i : Fin (1+h)) : Fin (1+h) → ℝ := Pi.single i 1
  have htest (i) : realBlockSlice ((0,e i) : RealFlagBlock h)=(0,Pi.single i 1) := by
    rw [realBlockSlice_hard,realSlice_single_one]
  have htan : hardGradientEval (Fin 2 → ℂ) (1+h) (fderiv ℂ (fderiv ℂ S.f) 0 (realBlockSlice x))=0 := by
    ext1 i
    change fderiv ℂ (fderiv ℂ S.f) 0 (realBlockSlice x) (0,Pi.single i 1)=0
    rw [←htest,h₂,show physicalBlockScale ha.ne' hδ.ne' S.N x=_ from hDx,physicalBlockScale_hard]
    have hz : fderiv ℝ (fderiv ℝ g) 0 l (0,K (e i))=0 := (hstat _).1
    change ((m*fderiv ℝ (fderiv ℝ g) 0 (s • l) (0,K (e i)) : ℝ) : ℂ)=0
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,hz,mul_zero,ofReal_zero]
  have hbend : hardGradientEval (Fin 2 → ℂ) (1+h)
      (fderiv ℂ (fderiv ℂ (fderiv ℂ S.f)) 0 (realBlockSlice x) (realBlockSlice x)+
        (2:ℂ) • fderiv ℂ (fderiv ℂ S.f) 0 (realBlockSlice y))=0 := by
    ext1 i
    change fderiv ℂ (fderiv ℂ (fderiv ℂ S.f)) 0 (realBlockSlice x) (realBlockSlice x) (0,Pi.single i 1)+(2:ℂ)*fderiv ℂ (fderiv ℂ S.f) 0 (realBlockSlice y) (0,Pi.single i 1)=0
    rw [←htest,h₃,h₂,show physicalBlockScale ha.ne' hδ.ne' S.N x=_ from hDx,
      show physicalBlockScale ha.ne' hδ.ne' S.N y=_ from hDy,physicalBlockScale_hard]
    change ((m*fderiv ℝ (fderiv ℝ (fderiv ℝ g)) 0 (s • l) (s • l) (0,K (e i)):ℝ):ℂ)+
      2*((m*fderiv ℝ (fderiv ℝ g) 0 (s^2 • w) (0,K (e i)):ℝ):ℂ)=0
    norm_cast
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    have hz : fderiv ℝ (fderiv ℝ (fderiv ℝ g)) 0 l l (0,K (e i))+2*fderiv ℝ (fderiv ℝ g) 0 w (0,K (e i))=0 := (hstat _).2
    linear_combination m*s^2*hz
  have hx : realBlockSlice x=v := by
    have H := hard_tangent_comparison S.f S.hessian_bound 0 _ htan
    change ‖realBlockSlice x-v‖ ≤ _ at H
    simpa only [sub_self,norm_zero,zero_mul,norm_le_zero_iff,sub_eq_zero] using H
  have hy : realBlockSlice y=b := by
    have hy₀ : (realBlockSlice y).1=0 := congrArg Prod.fst (realBlockSlice_hard _)
    have H := hard_bend_comparison S.f S.hessian_bound 0 (realBlockSlice x) (realBlockSlice y) hy₀ hbend
    change 2*‖realBlockSlice y-b‖ ≤ _*‖realBlockSlice x-v‖+_+_ at H
    rw [hx] at H
    simp only [sub_self,norm_zero,zero_mul,mul_zero,add_zero] at H
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
  have ht (z : RealFlagBlock h) : T (realBlockSlice z)=realSlice (flagRealPacking h (D z)) :=
    (physicalBlockMap_real ha.ne' hδ.ne' S.N z.1 z.2).trans (congrArg realSlice (physical_packed_block ha.ne' hδ.ne' S.N z))
  rw [←hx,←hy,ht,ht,hDx,hDy,map_smul,map_smul]
  exact ⟨rfl,rfl⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
