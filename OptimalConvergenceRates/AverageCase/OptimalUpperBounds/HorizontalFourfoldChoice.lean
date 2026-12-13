import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalCubicRotation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareAxisJets
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalQuadraticSquareStability

/-! A single choice of cubic representatives is nondegenerate on the entire
thin transverse disk, whenever its data are close to the horizontal jets
and those jets have small moment error. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

variable {ι : Type*} [Fintype ι]

def complexRow (v : ι → ℝ) : ι → ℂ := fun i ↦ (v i : ℂ)

def referenceData (g : FiniteAxisJets ι) : FiniteCoefficients ι :=
  (0, fun k ↦ complexRow (g (k.castLE (by decide : 4 ≤ 6))))

def selectedData (e : Bool) (z : Coefficients) : Coefficients := (z.1,chosenRows e z.1 z.2)

theorem reference_continuous : Continuous (referenceData (ι := ι)) := by
  apply Continuous.prodMk continuous_const
  apply continuous_pi
  intro k
  apply continuous_pi
  intro i
  exact Complex.continuous_ofReal.comp ((continuous_apply i).comp (continuous_apply _))

theorem referenceData_norm (g : FiniteAxisJets ι) : ‖referenceData g‖ ≤ ‖g‖ := by
  apply max_le (by simpa [referenceData] using norm_nonneg g)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro k
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  simpa [referenceData,complexRow] using (norm_le_pi_norm (g (k.castLE (by decide : 4 ≤ 6))) i).trans
    (norm_le_pi_norm g _)

theorem selectedData_analytic (e : Bool) (z : Coefficients) : AnalyticAt ℂ (selectedData e) z :=
  ((ContinuousLinearMap.fst ℂ (Fin 4 → ℂ) (Fin 4 → Fin 4 → ℂ)).analyticAt z).prod
    (analytic_chosenRows e z)

private theorem selected_continuous (e : Bool) : Continuous (selectedData e) :=
  continuous_iff_continuousAt.mpr fun z ↦ (selectedData_analytic e z).continuousAt

private def leadSize (e : Bool) (z : Coefficients) := ‖leading (selectedData e z).2‖

private theorem leadSize_continuous (e : Bool) : Continuous (leadSize e) :=
  (continuous_iff_continuousAt.mpr (fun z : Coefficients ↦ (leading_analytic z).continuousAt)).norm.comp
    (selected_continuous e)

private theorem complexRow_dot (v w : Fin 4 → ℝ) : complexRow v ⬝ᵥ complexRow w = ((v ⬝ᵥ w : ℝ):ℂ) := by
  simp [complexRow,dotProduct,Fin.sum_univ_four]

private def modelRows (w v : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℂ :=
  ![0,0,complexRow w,complexRow v]

private theorem model_reference {g : AxisJets} (h : axisMomentError g=0) :
    referenceData g=(0,modelRows (g 2) (g 3)) := by
  obtain ⟨h₀,h₁,_,_⟩ := jets_of_zero_moment_error h
  refine Prod.ext ?_ ?_
  · rfl
  funext k i
  fin_cases k
  · change ((g 0 i : ℝ):ℂ)=0
    simp [h₀]
  · change ((g 1 i : ℝ):ℂ)=0
    simp [h₁]
  · rfl
  · rfl

private theorem turn_complexRow (w : Fin 4 → ℝ) : quarterTurn (complexRow w)=complexRow (quarterTurn w) := by
  funext i
  fin_cases i <;> simp [complexRow,quarterTurn,Matrix.vecHead,Matrix.vecTail]

private theorem chosen_model (e : Bool) (w v : Fin 4 → ℝ) : chosenRows e 0 (modelRows w v) =
    modelRows w (if e then v+quarterTurn w else v) := by
  cases e
  · rfl
  · funext k i
    fin_cases k <;> simp [chosenRows,turnRows,modelRows,quarterTurn,complexRow,Matrix.vecHead,Matrix.vecTail]
      <;> fin_cases i <;> simp [Matrix.vecHead,Matrix.vecTail]

private theorem self_nonneg (v : Fin 4 → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private theorem model_size (e : Bool) (w v : Fin 4 → ℝ) :
    leadSize e (0,modelRows w v) =
      let u := if e then v+quarterTurn w else v
      u ⬝ᵥ u := by
  let u := if e then v+quarterTurn w else v
  change ‖chosenRows e 0 (modelRows w v) 3 ⬝ᵥ chosenRows e 0 (modelRows w v) 3‖ = _
  rw [chosen_model]
  change ‖complexRow u ⬝ᵥ complexRow u‖ = u ⬝ᵥ u
  rw [complexRow_dot,Complex.norm_real,Real.norm_of_nonneg (self_nonneg u)]

private theorem model_properties {g : AxisJets} (h : axisMomentError g=0) (e : Bool) :
    cancellationDefect (selectedData e (referenceData g))=0 ∧
    1/4 ≤ max (leadSize false (referenceData g)) (leadSize true (referenceData g)) := by
  obtain ⟨_,_,hw,hvw⟩ := jets_of_zero_moment_error h
  rw [model_reference h]
  let w := g 2
  let v := g 3
  have ht := quarterTurn_dot_self w
  have hT := quarterTurn_dot_turn w
  change w ⬝ᵥ w=1 at hw
  change v ⬝ᵥ w=0 at hvw
  constructor
  · simp only [selectedData,chosen_model,cancellationDefect]
    change ‖(0 : Fin 4 → ℂ)‖+‖(0 : Fin 4 → ℂ)‖+‖complexRow w ⬝ᵥ complexRow w-1‖+
      ‖complexRow (if e then v+quarterTurn w else v) ⬝ᵥ complexRow w‖=0
    rw [complexRow_dot,complexRow_dot,hw]
    cases e <;> simp [add_dotProduct,ht,hvw]
  · rw [model_size,model_size]
    change 1/4 ≤ max (v ⬝ᵥ v) ((v+quarterTurn w) ⬝ᵥ (v+quarterTurn w))
    let t := quarterTurn w
    have H : 2*(v ⬝ᵥ v+(v+t) ⬝ᵥ (v+t)) = (2 • v+t) ⬝ᵥ (2 • v+t)+t ⬝ᵥ t := by
      simp [dotProduct,Fin.sum_univ_four,two_smul]
      ring
    nlinarith only [H,self_nonneg (2 • v+t),hT,hw, le_max_left (v ⬝ᵥ v) ((v+t) ⬝ᵥ (v+t)),
      le_max_right (v ⬝ᵥ v) ((v+t) ⬝ᵥ (v+t))]

set_option maxHeartbeats 850000 in
/-- The selected representative depends on the real axis jets alone. The
same selection works for every nearby complex transverse data vector. -/
theorem uniform_fourfold_choice {M : ℝ} (hM : 0 ≤ M) :
    ∃ L > 0, ∀ {ε : ℝ}, 0 < ε → ∃ η > 0, η ≤ 1 ∧ ∀ g : AxisJets, ‖g‖ ≤ M → ∃ e : Bool,
      ∀ z : Coefficients, axisMomentError g+‖z-referenceData g‖ ≤ η →
        ‖selectedData e z‖ ≤ L ∧ 1/8 ≤ ‖leading (selectedData e z).2‖ ∧
        cancellationDefect (selectedData e z) ≤ ε := by
  let A := closedBall (0:Coefficients) (M+1)
  have ha : IsCompact A := isCompact_closedBall _ _
  obtain ⟨L₀,h₀⟩ := ha.exists_bound_of_continuousOn (selected_continuous false).continuousOn
  obtain ⟨L₁,h₁⟩ := ha.exists_bound_of_continuousOn (selected_continuous true).continuousOn
  let L := max 1 (max L₀ L₁)
  have hL (e : Bool) {z : Coefficients} (hz : z ∈ A) : ‖selectedData e z‖ ≤ L := by
    cases e
    · exact (h₀ z hz).trans ((le_max_left ..).trans (le_max_right ..))
    · exact (h₁ z hz).trans ((le_max_right ..).trans (le_max_right ..))
  refine ⟨L,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro ε hε
  let d (u : AxisJets × Coefficients) := axisMomentError u.1+‖u.2-referenceData u.1‖
  have hc : Continuous d := (axisMomentError_continuous.comp continuous_fst).add
    (continuous_snd.sub (reference_continuous.comp continuous_fst)).norm
  have hn (g : AxisJets) : 0 ≤ axisMomentError g := norm_nonneg _
  let goodChoice (e : Bool) (g : AxisJets) := leadSize (!e) (referenceData g) ≤ leadSize e (referenceData g)
  have H (e : Bool) : ∃ η > 0, ∀ u : AxisJets × Coefficients, ‖u‖ ≤ M+1 →
      goodChoice e u.1 → d u ≤ η → 1/8 ≤ leadSize e u.2 ∧ cancellationDefect (selectedData e u.2) ≤ ε := by
    let bad : Set (AxisJets × Coefficients) := closedBall 0 (M+1) ∩
      ({u | goodChoice e u.1} ∩ ({u | leadSize e u.2 ≤ 1/8} ∪ {u | ε ≤ cancellationDefect (selectedData e u.2)}))
    have hb : IsCompact bad := (isCompact_closedBall _ _).inter_right
      ((isClosed_le ((leadSize_continuous _).comp (reference_continuous.comp continuous_fst))
        ((leadSize_continuous _).comp (reference_continuous.comp continuous_fst))).inter
        ((isClosed_le ((leadSize_continuous e).comp continuous_snd) continuous_const).union
        (isClosed_le continuous_const (cancellationDefect_continuous.comp ((selected_continuous e).comp continuous_snd)))))
    have hpos (u : AxisJets × Coefficients) (hu : u ∈ bad) : 0 < d u := by
      by_contra! h
      have hd : axisMomentError u.1=0 := by
        have hN := norm_nonneg (u.2-referenceData u.1)
        dsimp only [d] at h
        linarith [hn u.1]
      have he : u.2=referenceData u.1 := sub_eq_zero.mp (norm_eq_zero.mp (by
        dsimp only [d] at h
        linarith [norm_nonneg (u.2-referenceData u.1),hn u.1]))
      obtain ⟨hdef,hmax⟩ := model_properties hd e
      have hbest : 1/4 ≤ leadSize e (referenceData u.1) := by
        have hch := hu.2.1
        cases e
        · exact hmax.trans (max_le le_rfl hch)
        · exact hmax.trans (max_le hch le_rfl)
      rcases hu.2.2 with hh | hh
      · change leadSize e u.2 ≤ 1/8 at hh
        rw [he] at hh
        linarith
      · change ε ≤ cancellationDefect (selectedData e u.2) at hh
        rw [he,hdef] at hh
        linarith
    obtain ⟨η,hη,hsep⟩ : ∃ η > 0, ∀ u ∈ bad, η < d u := by
      by_cases h : bad.Nonempty
      · obtain ⟨u,hu,hm⟩ := hb.exists_isMinOn h hc.continuousOn
        exact ⟨d u/2, by linarith [hpos u hu],fun w hw ↦
          (by linarith [hpos u hu] : d u/2 < d u).trans_le (hm hw)⟩
      · exact ⟨1,zero_lt_one,fun u hu ↦ (h ⟨u,hu⟩).elim⟩
    refine ⟨η,hη,fun u hnorm hch hd ↦ ?_⟩
    have hx : u ∉ bad := fun h ↦ (not_lt_of_ge hd) (hsep u h)
    constructor
    · by_contra! h
      exact hx ⟨mem_closedBall_zero_iff.mpr hnorm,hch,Or.inl h.le⟩
    · by_contra! h
      exact hx ⟨mem_closedBall_zero_iff.mpr hnorm,hch,Or.inr h.le⟩
  obtain ⟨η₀,hp₀,H₀⟩ := H false
  obtain ⟨η₁,hp₁,H₁⟩ := H true
  let η := min 1 (min η₀ η₁)
  refine ⟨η,lt_min zero_lt_one (lt_min hp₀ hp₁),min_le_left ..,fun g hg ↦ ?_⟩
  have hnorm (z : Coefficients) (hd : d (g,z) ≤ η) : ‖z‖ ≤ M+1 := by
    have H := norm_sub_le_norm_sub_add_norm_sub z (referenceData g) 0
    simp only [sub_zero] at H
    change axisMomentError g+‖z-referenceData g‖ ≤ η at hd
    linarith [referenceData_norm g, hn g,(min_le_left 1 (min η₀ η₁))]
  have hh (e : Bool) (hb : goodChoice e g) (z : Coefficients) (hz : d (g,z) ≤ η) :
      1/8 ≤ leadSize e z ∧ cancellationDefect (selectedData e z) ≤ ε := by
    have hm : ‖(g,z)‖ ≤ M+1 := max_le (by linarith) (hnorm z hz)
    cases e
    · exact H₀ (g,z) hm hb (hz.trans ((min_le_right 1 _).trans (min_le_left η₀ η₁)))
    · exact H₁ (g,z) hm hb (hz.trans ((min_le_right 1 _).trans (min_le_right η₀ η₁)))
  obtain ⟨e,he⟩ : ∃ e : Bool, goodChoice e g :=
    (le_total (leadSize true (referenceData g)) (leadSize false (referenceData g))).elim
      (fun h ↦ ⟨false,h⟩) (fun h ↦ ⟨true,h⟩)
  exact ⟨e,fun z hz ↦ ⟨hL e (mem_closedBall_zero_iff.mpr (hnorm z hz)),hh e he z hz⟩⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
