import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryAnalyticDivision
import Mathlib.Analysis.Analytic.OfScalars

/-! Division by each fiber coordinate in a family over a common parameter domain.
Telescoping preserves the full hard polydisk in every dimension. -/

noncomputable section
open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {n : ℕ}

structure HardDiskFamily (f : E × (Fin n → ℂ) → ℂ) (U X : Set E) (R M : ℝ) : Prop where
  analytic : ∀ x ∈ U, ∀ v, ‖v‖ < R → AnalyticAt ℂ f (x,v)
  bound : ∀ x ∈ U, ∀ v, ‖v‖ < R → ‖f (x,v)‖ ≤ M
  real : ∀ x ∈ U, x ∈ X → ∀ v, ‖v‖ < R → (∀ j, (v j).im=0) → (f (x,v)).im=0

def hardPrefix (k : ℕ) (v : Fin n → ℂ) (j : Fin n) : ℂ := if j.val < k then v j else 0
def hardAxis (i : Fin n) (v : Fin n → ℂ) (t : ℂ) (j : Fin n) : ℂ :=
  if j.val < i.val then v j else if j=i then t else 0

def hardAxisInput (i : Fin n) (p : (E × (Fin n → ℂ)) × ℂ) := (p.1.1,hardAxis i p.1.2 p.2)
def hardCoefficient (f : E × (Fin n → ℂ) → ℂ) (i : Fin n) (p : E × (Fin n → ℂ)) : ℂ :=
  axisSlope (f ∘ hardAxisInput i) (p,p.2 i)

private theorem analytic_hardAxisInput (i : Fin n) (p : (E × (Fin n → ℂ)) × ℂ) :
    AnalyticAt ℂ (hardAxisInput i) p := by
  apply AnalyticAt.prod (analyticAt_fst.comp analyticAt_fst)
  apply analyticAt_pi_iff.mpr
  intro j
  by_cases hj : j.val < i.val
  · simp only [hardAxis,hj,ite_true]
    let L := (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).comp
      ((ContinuousLinearMap.snd ℂ E (Fin n → ℂ)).comp (ContinuousLinearMap.fst ℂ (E × (Fin n → ℂ)) ℂ))
    exact L.analyticAt p
  · by_cases he : j=i
    · simpa only [hardAxis,hj,he,lt_irrefl,if_false,if_true] using (analyticAt_snd (𝕜 := ℂ) (p := p))
    · simpa only [hardAxis,hj,he,if_false] using (analyticAt_const (𝕜 := ℂ) (v := (0:ℂ)) (x := p))

private theorem hardAxis_norm (i : Fin n) {v : Fin n → ℂ} {t : ℂ} {R : ℝ}
    (hR : 0 < R) (hv : ‖v‖ < R) (ht : ‖t‖ < R) : ‖hardAxis i v t‖ < R := by
  apply (pi_norm_lt_iff hR).mpr
  intro j
  unfold hardAxis
  split_ifs
  · exact (norm_le_pi_norm ..).trans_lt hv
  · exact ht
  · simpa using hR

theorem HardDiskFamily.coefficient {f : E × (Fin n → ℂ) → ℂ} {U X : Set E} {R M : ℝ}
    (H : HardDiskFamily f U X R M) (hR : 0 < R) (i : Fin n) :
    HardDiskFamily (hardCoefficient f i) U X R (2*M/R) := by
  let F := f ∘ hardAxisInput i
  have ha (x) (hx : x ∈ U) (v : Fin n → ℂ) (hv : ‖v‖ < R) (t : ℂ) (ht : ‖t‖ < R) :
      AnalyticAt ℂ F ((x,v),t) :=
    (H.analytic x hx _ (hardAxis_norm i hR hv ht)).comp (f := hardAxisInput i) (analytic_hardAxisInput i _)
  have hzero : ‖(0:ℂ)‖ < R := by simpa using hR
  constructor
  · intro x hx v hv
    have hs := analytic_axisSlope (ha x hx v hv (v i) ((norm_le_pi_norm ..).trans_lt hv))
      (ha x hx v hv 0 hzero)
    exact hs.comp (f := fun z : E × (Fin n → ℂ) ↦ (z,z.2 i)) (analyticAt_id.prod (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticAt _).comp analyticAt_snd))
  · intro x hx v hv
    apply Complex.norm_dslope_le_div_of_mapsTo_ball (fun t ht ↦
      ((ha x hx v hv t (mem_ball_zero_iff.mp ht)).comp (f := fun z : ℂ ↦ ((x,v),z))
        (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt) _
      (mem_ball_zero_iff.mpr ((norm_le_pi_norm v i).trans_lt hv))
    intro t ht
    rw [mem_closedBall,dist_eq_norm]
    apply (norm_sub_le ..).trans
    change ‖f (x,hardAxis i v t)‖+‖f (x,hardAxis i v 0)‖ ≤ 2*M
    linarith [H.bound x hx _ (hardAxis_norm i hR hv (mem_ball_zero_iff.mp ht)),
      H.bound x hx _ (hardAxis_norm i hR hv hzero)]
  · intro x hx hX v hv hr
    let g (p : ℂ × ℂ) := F ((x,v),p.2)
    have hg : BinaryDiskFamily g R M := by
      have hh (p : ℂ × ℂ) (hp : p ∈ ball 0 R) : ‖p.2‖ < R :=
        (le_max_right ..).trans_lt (mem_ball_zero_iff.mp hp)
      refine ⟨fun p hp ↦ (ha x hx v hv _ (hh p hp)).comp (f := fun z : ℂ × ℂ ↦ ((x,v),z.2))
        (analyticAt_const.prod analyticAt_snd),fun p hp ↦ H.bound x hx _ (hardAxis_norm i hR hv (hh p hp)),?_⟩
      intro a t hp
      apply H.real x hx hX _ (hardAxis_norm i hR hv (hh _ hp))
      intro j
      simp only [hardAxis]
      split_ifs <;> simp [hr]
    have he : ((v i).re:ℂ)=v i := by apply Complex.ext <;> simp [hr]
    have H' := (hg.slope hR).real 0 (v i).re (by
      rw [he]; apply mem_ball_zero_iff.mpr
      change max ‖((0:ℝ):ℂ)‖ ‖v i‖ < R
      exact max_lt (by simpa using hR) ((norm_le_pi_norm v i).trans_lt hv))
    rw [he] at H'
    exact H'

theorem hardCoefficient_identity (f : E × (Fin n → ℂ) → ℂ) (x : E) (v : Fin n → ℂ) :
    f (x,v)-f (x,0)=∑ i, v i*hardCoefficient f i (x,v) := by
  have he (i : Fin n) : v i*hardCoefficient f i (x,v) =
      f (x,hardPrefix (i.val+1) v)-f (x,hardPrefix i.val v) := by
    have h₁ : hardAxis i v (v i)=hardPrefix (i.val+1) v := by
      funext j
      by_cases hj : j=i
      · subst j; simp [hardAxis,hardPrefix]
      · have : j.val ≠ i.val := fun h ↦ hj (Fin.ext h)
        simp only [hardAxis,hardPrefix,hj,if_false,show (j.val < i.val+1) ↔ j.val < i.val by omega]
    have h₀ : hardAxis i v 0=hardPrefix i.val v := by funext j; simp [hardAxis,hardPrefix]
    simpa only [hardCoefficient,Function.comp_apply,hardAxisInput,h₁,h₀] using
      axisSlope_mul (f ∘ hardAxisInput i) ((x,v),v i)
  rw [Finset.sum_congr rfl (fun i _ ↦ he i)]
  let F (k : ℕ) := f (x,hardPrefix k v)
  change _=∑ i : Fin n, (F (i.val+1)-F i.val)
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ F (j+1)-F j),Finset.sum_range_sub]
  have h₀ : hardPrefix 0 v=0 := by funext j; simp [hardPrefix]
  have hn : hardPrefix n v=v := by ext j; simp [hardPrefix,j.isLt]
  simp [F,hn,h₀]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
