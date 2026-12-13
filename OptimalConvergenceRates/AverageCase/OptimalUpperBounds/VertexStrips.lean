import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TrueJetBlockVolume

/-! Area of the center projection and the independent mixed cubic strip at
one well. Their two thickness factors are in distinct integration variables. -/

noncomputable section
open Set Metric Matrix Finset MeasureTheory
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexStrip (P δ x y : ℝ) : Set (Fin 2 → ℝ) :=
  {z | ‖z‖ ≤ P ∧ |x*z 0+y*z 1| ≤ δ}

theorem measurableSet_vertexStrip (P δ x y : ℝ) : MeasurableSet (vertexStrip P δ x y) :=
  (measurableSet_le measurable_norm measurable_const).inter
    (measurableSet_le (show Measurable (fun z : Fin 2 → ℝ ↦ |x*z 0+y*z 1|) by fun_prop) measurable_const)

theorem vertexStrip_volume {P δ x y : ℝ} (hP : 0 ≤ P) (hδ : 0 ≤ δ) (he : x^2+y^2=1) :
    volume (vertexStrip P δ x y) ≤ ENNReal.ofReal (8*P*δ) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![x,y;-y,x]
  let L := A.toLin'
  let w : Fin 2 → ℝ := ![δ,2*P]
  have hw (i) : 0 ≤ w i := by fin_cases i <;> simp [w,hδ,hP]
  have hd : L.det = 1 := by rw [LinearMap.det_toLin',Matrix.det_fin_two]; change x*x-y*(-y)=1; linarith only [he]
  have hx : |x| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (x+1),sq_nonneg y],by nlinarith [sq_nonneg (x-1),sq_nonneg y]⟩
  have hy : |y| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (y+1),sq_nonneg x],by nlinarith [sq_nonneg (y-1),sq_nonneg x]⟩
  have hsub : vertexStrip P δ x y ⊆ L ⁻¹' rectangularBox w := by
    intro z hz
    obtain ⟨hzP,hzδ⟩ := hz
    have H (i : Fin 2) : |z i| ≤ P := (norm_le_pi_norm z i).trans hzP
    have h₀ : |L z 0| ≤ w 0 := by simpa [L,A,Matrix.mulVec,dotProduct,Fin.sum_univ_two,w] using hzδ
    have h₁ : |L z 1| ≤ w 1 := by
      change |A.mulVec z 1| ≤ 2*P
      simp only [A,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.cons_val_fin_one,Matrix.of_apply]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul,abs_neg]
      have hY := mul_le_mul hy (H 0) (abs_nonneg _) zero_le_one
      have hX := mul_le_mul hx (H 1) (abs_nonneg _) zero_le_one
      linarith
    have hb (i : Fin 2) : |L z i| ≤ w i := by fin_cases i <;> assumption
    exact ⟨fun i ↦ (abs_le.mp (hb i)).1,fun i ↦ (abs_le.mp (hb i)).2⟩
  apply (measure_mono hsub).trans
  rw [Measure.addHaar_preimage_linearMap volume (show L.det ≠ 0 from hd ▸ one_ne_zero),hd,inv_one,abs_one,ENNReal.ofReal_one,one_mul]
  have hbox : volume (rectangularBox w) = ENNReal.ofReal (∏ i, 2*w i) := by
    rw [←rectangularBox_volume w hw]
    exact (ofReal_measureReal (by exact measure_Icc_lt_top.ne)).symm
  rw [hbox]
  apply ENNReal.ofReal_le_ofReal
  simp only [Fin.prod_univ_two,w,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  exact (by ring : _ = _).le

theorem one_well_vertex_window (E : Set ((Fin 2 → ℝ) × BinaryJetBlocks)) (q : Fin 5 → ℝ)
    {x y P δ a b : ℝ} (hdir : x^2+y^2=1) (hP : 0 ≤ P) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (B : ℝ≥0∞) (hquad : ∀ z c, volume ((fun u : Fin 3 → ℝ ↦ (z,u,c,q)) ⁻¹' E) ≤ B)
    (hstrip : ∀ z u c, (z,u,c,q) ∈ E → z ∈ vertexStrip P δ x y ∧
      (cubicHermiteMatrix x y (-y) x).mulVec c ∈ rectangularBox ![a,δ,b,b]) :
    (∫⁻ z : Fin 2 → ℝ, ∫⁻ c : Fin 4 → ℝ, volume ((fun u : Fin 3 → ℝ ↦ (z,u,c,q)) ⁻¹' E)) ≤
      B*ENNReal.ofReal (128*P*a*b^2*δ^2) := by
  let D := vertexStrip P δ x y
  let w : Fin 4 → ℝ := ![a,δ,b,b]
  let cost := B*ENNReal.ofReal (16*a*δ*b^2)
  have hw (i) : 0 ≤ w i := by fin_cases i <;> simp [w,ha,hδ,hb]
  have hdet : x*x-y*(-y) = 1 := by linarith only [hdir]
  have hm (z : Fin 2 → ℝ) : (∫⁻ c : Fin 4 → ℝ, volume ((fun u : Fin 3 → ℝ ↦ (z,u,c,q)) ⁻¹' E)) ≤
      D.indicator (fun _ ↦ cost) z := by
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]
      have hc := hermite_cubic_section (Prod.mk z ⁻¹' E) q x y (-y) x hdir (by linarith only [hdir])
        (hdet ▸ one_ne_zero) (rectangularBox w) measurableSet_Icc B (hquad z)
        (fun u c h ↦ (hstrip z u c h).2)
      have hbox : volume (rectangularBox w) = ENNReal.ofReal (∏ i, 2*w i) := by
        rw [←rectangularBox_volume w hw]
        exact (ofReal_measureReal (by exact measure_Icc_lt_top.ne)).symm
      apply hc.trans_eq
      rw [hdet,one_pow,inv_one,ENNReal.ofReal_one,one_mul,hbox]
      dsimp only [cost]
      congr 2
      simp [Fin.prod_univ_four,w]
      <;> ring
    · rw [indicator_of_notMem hz]
      have hem (c : Fin 4 → ℝ) : (fun u : Fin 3 → ℝ ↦ (z,u,c,q)) ⁻¹' E = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun u hu ↦ hz (hstrip z u c hu).1)
      simp [hem]
  apply (lintegral_mono hm).trans
  rw [lintegral_indicator (measurableSet_vertexStrip ..),setLIntegral_const]
  apply (mul_le_mul_of_nonneg_left (vertexStrip_volume hP hδ hdir) (bot_le : 0 ≤ cost)).trans_eq
  rw [mul_assoc,←ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
