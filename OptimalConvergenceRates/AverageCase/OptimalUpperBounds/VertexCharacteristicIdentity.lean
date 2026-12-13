import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexParameterFlow
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexPencilGradient
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ContactCharacteristicFlow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The exact derivative along a contact characteristic consists of the
discarded horizontal tail times the scalar integrating factor. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def VertexVelocity.characteristic (v : VertexVelocity) : WienerFlowState := (v.factor,v.x,v.y)

def VertexPencilData.series (D : VertexPencilData) := vertexPencil D.b D.C D.E

theorem vertex_characteristic_derivative {N : ℕ} {d : VertexPencilData} {K η a : ℝ}
    (h : VertexFlowDomain d N K η a) (hC : HasWienerGradient (wienerEval d.C) (d.Cx,0))
    (hE : HasWienerGradient (wienerEval d.E) (d.Ex,d.Ey)) (γ : ℝ → VertexParameters N)
    (G : ℝ → WienerFlowState) {t : ℝ} (ht : t ∈ Icc 0 1) (hs : ‖γ t‖ ≤ a) (hG : ‖(G t).2‖ < 1)
    (hγ : HasDerivWithinAt γ (vertexParameterField d N t (γ t)) (Icc 0 1) t)
    (hdG : let V := (d.current t (γ t)).velocity d.E
      HasDerivWithinAt G (contactCharacteristicField V.characteristic (G t)) (Icc 0 1) t)
    (z : ℂ × ℂ) (hz : ‖z‖ ≤ 1) :
    let y u := pairCharacter z hz (G u).2
    let A u := wienerEval (G u).1 z
    let F u := (d.current u (γ u)).series
    let V := (d.current t (γ t)).velocity d.E
    HasDerivWithinAt (fun u ↦ Complex.exp (A u)*wienerEval (F u) (y u))
      (-(Complex.exp (A t))*wienerEval (V.pure-vertexCutoff (N+2) V.pure) (y t)) (Icc 0 1) t := by
  intro y A F V
  let D := d.current t (γ t)
  let vx := wienerEval V.x (y t)
  let vy := wienerEval V.y (y t)
  have hn := (pairCharacter_norm hz (G t).2).trans_lt hG
  change ‖y t‖ < 1 at hn
  have ha : HasDerivWithinAt A (wienerEval V.factor (y t)) (Icc 0 1) t := by
    have hh := ((wienerCharacter z hz).comp (ContinuousLinearMap.fst ℝ BidiskWiener WienerPair)).hasFDerivAt.comp_hasDerivWithinAt t hdG
    change HasDerivWithinAt A (wienerEval (wienerSubst V.factor (G t).2) z) _ _ at hh
    rwa [wienerSubst_eval _ hG.le hz] at hh
  have hy : HasDerivWithinAt y (vx,vy) (Icc 0 1) t := by
    have hh := ((pairCharacter z hz).comp (ContinuousLinearMap.snd ℝ BidiskWiener WienerPair)).hasFDerivAt.comp_hasDerivWithinAt t hdG
    change HasDerivWithinAt y (wienerEval (wienerSubst V.x (G t).2) z,
      wienerEval (wienerSubst V.y (G t).2) z) _ _ at hh
    rwa [wienerSubst_eval _ hG.le hz,wienerSubst_eval _ hG.le hz] at hh
  obtain ⟨hdiv,_,hp,_,_,_,_,_,_,_⟩ := h.velocity_bounds ht hs
  have hF := vertexCurrent_time_derivative d h.height_pos V hp hγ
  let gx := vertexPencilX D.b D.Cx D.Ex
  let gy := vertexPencilY D.b D.Ey
  have hg : HasWienerGradient (wienerEval (F t)) (gx,gy) := vertexCurrent_gradient t (γ t) hC hE
  have H := ha.cexp.mul (wiener_moving_path (P := F) hF hy hn (gx,gy) hg)
  let e := wienerCharacter (y t) hn.le
  change wienerMul (F t) V.factor + wienerMul gx V.x + wienerMul gy V.y +
    V.pure + V.mixed • seriesMonomial (1,1) = d.E at hdiv
  have hh := congrArg e hdiv
  have hm (p q : BidiskWiener) : e (wienerMul p q) = e p*e q := wienerEval_mul _ _ hn.le
  simp only [map_add,hm] at hh
  change HasDerivWithinAt _ (Complex.exp (A t)*e V.factor*e (F t)+
    Complex.exp (A t)*(e (V.mixed • seriesMonomial (1,1)+vertexCutoff (N+2) V.pure-d.E) +
      (e gx*e V.x+e gy*e V.y))) (Icc 0 1) t at H
  convert! H using 1
  change -(Complex.exp (A t))*e (V.pure-vertexCutoff (N+2) V.pure) = _
  simp only [map_sub,map_add]
  linear_combination -(Complex.exp (A t))*hh

theorem vertex_characteristic_error {N : ℕ} {d : VertexPencilData} {K η a : ℝ}
    (h : VertexFlowDomain d N K η a) (hC : HasWienerGradient (wienerEval d.C) (d.Cx,0))
    (hE : HasWienerGradient (wienerEval d.E) (d.Ex,d.Ey)) (γ : ℝ → VertexParameters N)
    (G : ℝ → WienerFlowState)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ a ∧
      HasDerivWithinAt γ (vertexParameterField d N t (γ t)) (Icc 0 1) t)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, ‖(G t).1‖ ≤ 1 ∧ ‖(G t).2‖ ≤ 3/4 ∧
      let V := (d.current t (γ t)).velocity d.E
      HasDerivWithinAt G (contactCharacteristicField V.characteristic (G t)) (Icc 0 1) t)
    (z : ℂ × ℂ) (hz : ‖z‖ ≤ 1) :
    let value t := Complex.exp (wienerEval (G t).1 z)*
      wienerEval (d.current t (γ t)).series (pairCharacter z hz (G t).2)
    ‖value 1-value 0‖ ≤ Real.exp 1*(3/4)^(N+3)*a := by
  intro value
  let v t := (d.current t (γ t)).velocity d.E
  let rate t := -(Complex.exp (wienerEval (G t).1 z)) *
    wienerEval ((v t).pure-vertexCutoff (N+2) (v t).pure) (pairCharacter z hz (G t).2)
  have hd (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt value (rate t) (Icc 0 1) t :=
    vertex_characteristic_derivative h hC hE γ G ht (hγ t ht).1 ((hG t ht).2.1.trans_lt (by norm_num))
      (hγ t ht).2 (hG t ht).2.2 z hz
  apply norm_image_sub_le_of_norm_deriv_le_segment_01' hd
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1,ht.2.le⟩
  obtain ⟨_,hp,_,_,_,_,_,_,_,hn⟩ := h.velocity_bounds ht' (hγ t ht').1
  have hP : ‖(v t).pure‖ ≤ a := hn.trans h.speed
  have hZ := (hG t ht').2.1
  let T := (v t).pure-vertexCutoff (N+2) (v t).pure
  have htail := vertex_cutoff_tail (N+2) (v t).pure hp (hZ.trans (by norm_num))
    ((le_max_left ..).trans hZ) (by norm_num)
  have hEval : ‖wienerEval T (pairCharacter z hz (G t).2)‖ ≤ (3/4)^(N+3)*a := by
    change ‖wienerEval T (wienerEval (G t).2.1 z,wienerEval (G t).2.2 z)‖ ≤ _
    rw [← wienerSubst_eval T (hZ.trans (by norm_num)) hz]
    exact (wienerEval_norm _ hz).trans (htail.trans (mul_le_mul_of_nonneg_left hP (by positivity)))
  have he : ‖Complex.exp (wienerEval (G t).1 z)‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp,Real.exp_le_exp]
    exact (Complex.re_le_norm _).trans ((wienerEval_norm _ hz).trans (hG t ht').1)
  change ‖-(Complex.exp (wienerEval (G t).1 z))*_‖ ≤ _
  rw [norm_mul,norm_neg,mul_assoc]
  exact mul_le_mul he hEval (norm_nonneg _) (Real.exp_pos _).le

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
