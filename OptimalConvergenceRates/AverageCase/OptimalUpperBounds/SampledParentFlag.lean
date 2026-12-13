import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledParentDisks
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampleDomainBounds

/-! The displacements used on the soft disk are those of every actual
sampled flag box in the original stationary frame. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem flagAxis_stopWeight {h : ℕ} (r s : ℝ) (i : FlagAxis h) :
    stopWeight r s (flagAxisEquiv h i)=axisWeight r s i := by
  rcases i with t | (_ | t)
  · fin_cases t <;> rfl
  · rfl
  · change stopWeight r s (Fin.natAdd 3 t)=1
    simp [stopWeight,Fin.natAdd,show ¬ 3+t.val ≤ 1 by omega,show 3+t.val ≠ 2 by omega]

theorem sampled_parent_flag {h : ℕ} {P : StoppingInput (3+h)} {T : StoppingInput 2}
    {x : Fin (3+h) → ℝ} {W : RealFrame (3+h)} {c L A r s δ η : ℝ}
    (hc : 0 < c) (hA : 0 ≤ A) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : 0 < s) (hs' : s ≤ 1) (hδ : 0 < δ)
    (H : StoppedFlagAt P x W L A r s) (Hhard : HardBlockAt P T x W c)
    (hη : 0 ≤ η) (hη' : η ≤ 1/2) (hdim : (Fintype.card (FlagAxis h):ℝ)*η ≤ 1/4)
    {u : PhysicalFlagSample h} (hu : u ∈ flagSamplingBox h η r s) :
    let a : ℝ := T.L
    let d := parentWidth a (fun i ↦ frameJet P x W (secondAxes i i))
    let σ := r/a
    let o := realSlice (fun i ↦ (reindexFlag h (u none) i/d i)/δ)
    let D := 2+δ⁻¹+2*Real.sqrt A*(1+δ⁻¹)
    σ ≤ 1 → ∃ K : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ),
      (∀ j, K (Pi.single j 1)=(1/2:ℝ) • Pi.single j 1+u (some j)) ∧
      (∀ v, ‖K v‖ ≤ ‖v‖) ∧ (∀ v, ‖K.symm v‖ ≤ 4*‖v‖) ∧
      let S := rectangularFrame (fun i j ↦ a*reindexFlag h (K (Pi.single (.inl j) 1)) i/d i)
      (∀ v : Fin 2 → ℂ, ‖o+S v‖ ≤ D*(σ+‖v‖)) ∧
      (∀ (v : Fin 2 → ℂ) (i : Fin (3+h)), 2 ≤ i.val → ‖(o+S v) i‖ ≤ D*(σ+‖v‖)^2) ∧ ‖S‖ ≤ D := by
  intro a d σ o D hσ
  let I := LinearEquiv.refl ℝ (FlagAxis h → ℝ)
  obtain ⟨hv,K,hk,hn,hi,hb,hw⟩ := sample_box_properties 0 I hη hη' hdim hr hrs hs hs' hu
  refine ⟨K,fun j ↦ (hk j).symm,hn,hi,?_⟩
  let v := reindexFlag h (u none)
  let C (i : Fin (3+h)) (j : Fin 2) := reindexFlag h (K (Pi.single (.inl j) 1)) i
  have h₁ (i : Fin (3+h)) : |v i| ≤ r ∧ stopWeight r s i*|v i| ≤ r^2 := by
    obtain ⟨k,rfl⟩ := (flagAxisEquiv h).surjective i
    simpa only [v,reindexFlag,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
      Equiv.symm_apply_apply,flagAxis_stopWeight] using hv k
  have h₂ (i : Fin (3+h)) (j : Fin 2) : |C i j| ≤ 1 ∧ stopWeight r s i*|C i j| ≤ r := by
    obtain ⟨k,rfl⟩ := (flagAxisEquiv h).surjective i
    simpa only [C,reindexFlag,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
      Equiv.symm_apply_apply,flagAxis_stopWeight,axisWeight] using And.intro (hb k (.inl j)) (hw k (.inl j))
  exact sampled_parent_disks hc hA hr hrs hs' hδ H Hhard v C h₁ h₂ hσ

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
