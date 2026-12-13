import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TrueStoppedJetVolume
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FrozenPlanarSection

/-! Higher Taylor coefficients of the true stopped residual are constant when
the two original soft slopes vary. Comparisons allow different stopping
witnesses and comparable parent scales on the same slope fiber. -/

noncomputable section
open Set Metric Complex Filter Finset
open scoped Topology
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem iterated_jet_add_affine_of_germ {𝕜 : Type*} [RCLike 𝕜]
    {f g : (Fin 2 → 𝕜) → 𝕜} {z : Fin 2 → 𝕜} (A : (Fin 2 → 𝕜) →L[𝕜] 𝕜) (κ : 𝕜)
    (he : f =ᶠ[𝓝 z] fun u ↦ g u+(A u+κ)) (hg : AnalyticAt 𝕜 g z) {n : ℕ} (hk : 2 ≤ n) :
    iteratedFDeriv 𝕜 n f z = iteratedFDeriv 𝕜 n g z := by
  let g' := fun u ↦ A u+κ
  have hlin : iteratedFDeriv 𝕜 n g' z = 0 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hk
    have Hk : n = (k+1)+1 := by omega
    rw [Hk]
    ext1 v
    rw [iteratedFDeriv_succ_apply_right]
    have hder : (fun y ↦ fderiv 𝕜 g' y) = fun _ ↦ A :=
      funext fun _ ↦ (A.hasFDerivAt.add_const κ).fderiv
    rw [hder,iteratedFDeriv_succ_const]
    rfl
  have H := (he.iteratedFDeriv (𝕜 := 𝕜) n).eq_of_nhds
  change iteratedFDeriv 𝕜 n f z = iteratedFDeriv 𝕜 n (g+g') z at H
  rw [iteratedFDeriv_add_apply hg.contDiffAt (A.contDiff.contDiffAt.add contDiffAt_const),hlin,add_zero] at H
  exact H

theorem binaryComplexRow_add_affine_of_germ {f g : (Fin 2 → ℂ) → ℂ} {z : Fin 2 → ℂ}
    (A : (Fin 2 → ℂ) →L[ℂ] ℂ) (κ : ℂ)
    (he : f =ᶠ[𝓝 z] fun u ↦ g u+(A u+κ)) (hg : AnalyticAt ℂ g z) (i : Fin 12) :
    binaryComplexRow i f z = binaryComplexRow i g z := by
  let l := binaryJetAxes i
  have hk : 2 ≤ l.length := by
    simpa only [l,binaryJetAxes,binaryRowAxes,List.length_append,List.length_replicate,binaryJetDegree]
      using (binaryJetDegree_le i).1
  have H := iterated_jet_add_affine_of_germ A κ he hg hk
  unfold binaryComplexRow
  dsimp only
  rw [show iteratedFDeriv ℂ (binaryJetAxes i).length f z = _ from H]

theorem frozen_normalized_section (h : ℕ) {J R t H : ℝ} (hJ : 0 ≤ J) (hR : 0 < R)
    (ht : 0 < t) (hH : 0 < H) :
    ∃ ε : ℝ, 0 < ε ∧ 2*ε ≤ t ∧ ∀ {d : ℕ} (hd : 1 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
      (F G : Form ((3+h)+1) (2*d)) {P P' : StoppingInput (3+h)} {a b δ : ℝ}
      (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) {c B M Q V : ℝ}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      (S' : SampledPlanarResidual G p U P' b δ hb hδ c B R t H J M Q V),
      a ≤ 2*b → b ≤ 2*a → P.r/a ≤ ε → P'.r/b ≤ ε →
      let m : ℝ := 2/(δ^2*a^4)
      let m' : ℝ := 2/(δ^2*b^4)
      let L (F : Form ((3+h)+1) (2*d)) := splitTiltJet (slopeIndexEquiv hd (softFlagEmbedding h))
        (projectiveTaylorBlock le_rfl p U F)
      (L G).2 = (L F).2 → ∃ (A : (Fin 2 → ℂ) →L[ℂ] ℂ) (κ : ℂ),
        EqOn (fun z ↦ ((m' : ℂ)⁻¹)*S'.b (((a/b : ℝ) : ℂ) • z))
          (fun z ↦ ((m : ℂ)⁻¹)*S.b z+(A z+κ)) (ball 0 ε) := by
  obtain ⟨e,he,hfrozen⟩ := frozen_planar_section h hJ hR ht hH
  let ε := min e (t/4)
  have hε : 0 < ε := lt_min he (by positivity)
  have hεt : 2*ε < t := by linarith only [min_le_right e (t/4),ht]
  refine ⟨ε,hε,hεt.le,?_⟩
  intro d hd p U F G P P' a b δ ha hb hδ c B M Q V S S' hab hba hσ hσ' m m' L hL
  let l (i : Fin 2) := (L G).1 i-(L F).1 i
  let A : (Fin 2 → ℂ) →L[ℂ] ℂ := ∑ i, ((δ*a*l i : ℝ) : ℂ) • ContinuousLinearMap.proj i
  let K := spherePolyMin F.toMvPolynomial-spherePolyMin G.toMvPolynomial
  let v := a/b
  have hv : 0 < v := div_pos ha hb
  have hv' : v ≤ 2 := (div_le_iff₀ hb).mpr hab
  have he' : ε ≤ e := min_le_left .. 
  have Hreal := hfrozen hd p U F G ha hb hδ S S' hab hba (hσ.trans he') (hσ'.trans he') hL
  have harg {z : Fin 2 → ℂ} (hz : z ∈ ball 0 ε) : (v : ℂ) • z ∈ ball 0 t := by
    rw [mem_ball_zero_iff,norm_smul,Complex.norm_real,Real.norm_of_nonneg hv.le]
    exact (mul_le_mul hv' (mem_ball_zero_iff.mp hz).le (norm_nonneg _) (by norm_num)).trans_lt hεt
  have hsmall {z : Fin 2 → ℂ} (hz : z ∈ ball 0 ε) : z ∈ ball 0 t :=
    mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hz).trans (by linarith))
  refine ⟨A,(K : ℂ),eqOn_polydisk_of_real hε (fun z hz ↦ analyticAt_const.mul
    ((S'.analytic_section _ (harg hz)).comp ((((v : ℂ) • ContinuousLinearMap.id ℂ (Fin 2 → ℂ))).analyticAt _)))
    (fun z hz ↦ (analyticAt_const.mul (S.analytic_section _ (hsmall hz))).add ((A.analyticAt z).add analyticAt_const)) ?_⟩
  intro x hx
  have hzx : realSlice x ∈ ball 0 ε := mem_ball_zero_iff.mpr ((norm_realSlice_le x).trans_lt hx)
  have heq : (v : ℂ) • realSlice x = realSlice (v • x) := by ext i; simp [realSlice,smul_eq_mul]
  have hxt : ‖x‖ < t := by linarith
  have hxv := harg hzx
  rw [heq,mem_ball_zero_iff,norm_realSlice_eq] at hxv
  have him := (Complex.nonneg_iff.mp (S.nonnegative x hxt)).2
  have him' := (Complex.nonneg_iff.mp (S'.nonnegative (v • x) hxv)).2
  have hcomplex (w : ℂ) (hw : 0 = w.im) : w = (w.re : ℂ) := Complex.ext rfl hw.symm
  have hA : A (realSlice x) = ((δ*a*∑ i, l i*x i : ℝ) : ℂ) := by
    simp [A,realSlice,Finset.mul_sum,mul_assoc]
    ring
  change ((m' : ℂ)⁻¹)*S'.b ((v : ℂ) • realSlice x) = _
  rw [heq,hcomplex _ him',hcomplex _ him,hA]
  push_cast
  have hh := Hreal x (hx.le.trans he')
  change (S'.b (realSlice (v • x))).re = m'/m*(S.b (realSlice x)).re+m'*(δ*a*∑ i, l i*x i+spherePolyMin F.toMvPolynomial-spherePolyMin G.toMvPolynomial) at hh
  have hm : m ≠ 0 := by dsimp [m]; positivity
  have hm' : m' ≠ 0 := by dsimp [m']; positivity
  have eq : m'⁻¹*(S'.b (realSlice (v • x))).re = m⁻¹*(S.b (realSlice x)).re+(δ*a*∑ i, l i*x i+K) := by
    rw [hh]
    dsimp only [K]
    field_simp
    <;> ring
  exact_mod_cast eq

theorem frozen_target_germ (h : ℕ) {J R t H : ℝ} (hJ : 0 ≤ J) (hR : 0 < R)
    (ht : 0 < t) (hH : 0 < H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {d : ℕ} (hd : 1 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
      (F G : Form ((3+h)+1) (2*d)) {P P' : StoppingInput (3+h)} {a b δ : ℝ}
      (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) {c B M Q V : ℝ}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      (S' : SampledPlanarResidual G p U P' b δ hb hδ c B R t H J M Q V),
      a ≤ 2*b → b ≤ 2*a → P.r/a ≤ ε → P'.r/b ≤ ε →
      let L (F : Form ((3+h)+1) (2*d)) := splitTiltJet (slopeIndexEquiv hd (softFlagEmbedding h))
        (projectiveTaylorBlock le_rfl p U F)
      (L G).2 = (L F).2 → ∀ (T : ChartFrame 2) (aRef m : ℝ) (z : Fin 2 → ℂ),
        ‖((aRef/a : ℝ) : ℂ) • complexFrame T z‖ < ε → AnalyticAt ℂ (S.targetSection aRef T m) z ∧
          ∃ (A : (Fin 2 → ℂ) →L[ℂ] ℂ) (κ : ℂ), (S'.targetSection aRef T m) =ᶠ[𝓝 z]
            fun w ↦ S.targetSection aRef T m w+(A w+κ) := by
  obtain ⟨ε,hε,hεt,Hf⟩ := frozen_normalized_section h hJ hR ht hH
  refine ⟨ε,hε,?_⟩
  intro d hd p U F G P P' a b δ ha hb hδ c B M Q V S S' hab hba hσ hσ' L hL T aRef m z hz
  obtain ⟨A,κ,hf⟩ := Hf hd p U F G ha hb hδ S S' hab hba hσ hσ' hL
  let ψ : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := ((aRef/a : ℝ) : ℂ) • complexFrame T
  let μ : ℝ := 2/(δ^2*a^4)
  let μ' : ℝ := 2/(δ^2*b^4)
  have he (w : Fin 2 → ℂ) : ((a/b : ℝ) : ℂ) • ψ w = ((aRef/b : ℝ) : ℂ) • complexFrame T w := by
    change ((a/b : ℝ) : ℂ) • (((aRef/a : ℝ) : ℂ) • complexFrame T w) = _
    rw [smul_smul,←Complex.ofReal_mul,show a/b*(aRef/a) = aRef/b by field_simp]
  have hw : ψ z ∈ ball 0 ε := mem_ball_zero_iff.mpr hz
  have hg : AnalyticAt ℂ (S.targetSection aRef T m) z := analyticAt_const.mul
    ((S.analytic_section _ (mem_ball_zero_iff.mpr (hz.trans_le (by linarith)))).comp (f := ψ) (ψ.analyticAt _))
  refine ⟨hg, (m : ℂ) • A.comp ψ, (m : ℂ)*κ, ?_⟩
  filter_upwards [ψ.continuous.continuousAt (isOpen_ball.mem_nhds hw)] with w hw
  have eq := hf hw
  change (μ' : ℂ)⁻¹*S'.b (((a/b : ℝ) : ℂ) • ψ w) = (μ : ℂ)⁻¹*S.b (ψ w)+(A (ψ w)+κ) at eq
  rw [he] at eq
  change ((m/μ' : ℝ) : ℂ)*S'.b _ = ((m/μ : ℝ) : ℂ)*S.b (ψ w)+((m : ℂ)*A (ψ w)+(m : ℂ)*κ)
  have hcoef (u : ℝ) : ((m/u : ℝ) : ℂ) = (m : ℂ)*(u : ℂ)⁻¹ := by push_cast; ring
  rw [hcoef,hcoef,mul_assoc,mul_assoc,eq]
  ring

theorem frozen_stationary_jets (h : ℕ) {J R t H : ℝ} (hJ : 0 ≤ J) (hR : 0 < R)
    (ht : 0 < t) (hH : 0 < H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {d : ℕ} (hd : 1 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
      (F G : Form ((3+h)+1) (2*d)) {P P' : StoppingInput (3+h)} {a b δ : ℝ}
      (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) {c B M Q V : ℝ}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      (S' : SampledPlanarResidual G p U P' b δ hb hδ c B R t H J M Q V),
      a ≤ 2*b → b ≤ 2*a → P.r/a ≤ ε → P'.r/b ≤ ε →
      let L (F : Form ((3+h)+1) (2*d)) := splitTiltJet (slopeIndexEquiv hd (softFlagEmbedding h))
        (projectiveTaylorBlock le_rfl p U F)
      (L G).2 = (L F).2 → ∀ (T : ChartFrame 2) (aRef m : ℝ) (z : Fin 2 → ℂ),
        ‖((aRef/a : ℝ) : ℂ) • complexFrame T z‖ < ε → ∀ i,
          binaryComplexRow i (S'.targetSection aRef T m) z = binaryComplexRow i (S.targetSection aRef T m) z := by
  obtain ⟨ε, hε, H⟩ := frozen_target_germ h hJ hR ht hH
  refine ⟨ε, hε, ?_⟩
  intro d hd p U F G P P' a b δ ha hb hδ c B M Q V S S' hab hba hσ hσ' L hL T aRef m z hz i
  obtain ⟨hg, A, κ, he⟩ := H hd p U F G ha hb hδ S S' hab hba hσ hσ' hL T aRef m z hz
  exact binaryComplexRow_add_affine_of_germ A κ he hg i

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
