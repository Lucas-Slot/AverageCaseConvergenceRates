import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticMeasuredNormalRows

/-! A true common center for the quartic normal frame and the two cubic
trace equations. The center is obtained from the measured Taylor rows on
a fixed disk. Both trace components grow at most linearly away from it. -/

noncomputable section

open Set Metric Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- A common center for the normal quartic frame and its cubic trace on a disk.
The inverse of the coordinate map also controls both traces at nearby points. -/
structure EllipticNormalCenter (g : (Fin 5 → ℝ) → Fin 5 → ℝ) (P θ : ℝ)
    (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : Prop where
  center_norm : ‖x‖ ≤ P/2
  frame (z : Fin 2 → ℝ) (hz : z ∈ closedBall (0 : Fin 2 → ℝ) P) :
    let r := ellipticMeasuredRows f z
    let q := g (ellipticRawQuartic r)
    let w := ellipticDecodeRows q r
    ‖q-ellipticRoundParameters‖ < θ ∧ 1/2 < q 2 ∧ ellipticNonlinearJetChart w=r ∧
    AnalyticAt ℝ (fun u ↦ ellipticDecodeRows (g (ellipticRawQuartic u)) u) r ∧
    |w 7| ≤ 2*‖z-x‖ ∧ |w 8| ≤ 2*‖z-x‖

private theorem varying_trace_increment {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (A B L : E →L[ℝ] V) (x y : E) :
    ‖A x-B y-(L x-L y)‖ ≤ ‖A-L‖*‖x-y‖+‖A-B‖*‖y‖ := by
  rw [show A x-B y-(L x-L y)=(A-L) (x-y)+(A-B) y by simp only [map_sub,ContinuousLinearMap.sub_apply]; abel]
  exact (norm_add_le ..).trans (add_le_add ((A-L).le_opNorm _) ((A-B).le_opNorm _))

theorem elliptic_moving_normal_center {P D θ : ℝ} (hP : 1 ≤ P) (hD : 1 ≤ D) (hθ : 0 < θ) :
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ ∃ g : (Fin 5 → ℝ) → Fin 5 → ℝ,
      ∀ f : (Fin 2 → ℝ) → ℝ, (∀ x ∈ closedBall 0 P, AnalyticAt ℝ f x) →
      (∀ x ∈ closedBall (0 : Fin 2 → ℝ) P, ‖iteratedFDeriv ℝ 3 f x‖ ≤ D) →
      (∀ x ∈ closedBall (0 : Fin 2 → ℝ) P, ‖iteratedFDeriv ℝ 4 f x‖ ≤ D) →
      (∀ x ∈ closedBall (0 : Fin 2 → ℝ) P, ‖iteratedFDeriv ℝ 5 f x‖ ≤ δ) →
      ‖iteratedFDeriv ℝ 3 f 0‖ ≤ P/8 →
      ‖ellipticRawQuartic (ellipticMeasuredRows f 0)-ellipticQuarticChart ellipticRoundParameters‖ ≤ η →
      ∃ x : Fin 2 → ℝ, EllipticNormalCenter g P θ f x := by
  have hD₀ := zero_lt_one.trans_le hD
  have hP₀ := zero_lt_one.trans_le hP
  let ζ := 1/(16*(1+D))
  have hζ : 0 < ζ := by dsimp only [ζ]; positivity
  have hζD : ζ*D ≤ 1/16 := by
    have H : ζ*(16*(1+D))=1 := one_div_mul_cancel (by positivity)
    linarith only [H,hζ.le]
  have hζ₁ : ζ ≤ 1 := (le_mul_of_one_le_right hζ.le hD).trans (hζD.trans (by norm_num))
  obtain ⟨ε,K,hε,hK,g,hg,ha,hA,hLip,hdecode⟩ := elliptic_varying_cubic_trace hζ
  let ref := ellipticQuarticChart ellipticRoundParameters
  have hc : ContinuousAt g ref := (ha ref (mem_ball_self hε)).continuousAt
  obtain ⟨ε',hε',hnear⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (ball_mem_nhds ref hε) (hc.preimage_mem_nhds
      (show ball ellipticRoundParameters θ ∈ 𝓝 (g ref) by rw [show g ref=ellipticRoundParameters from hg]; exact ball_mem_nhds _ hθ)))
  let η := min (1/40) (ε'/4)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hK₀ := zero_lt_one.trans_le hK
  let δ := min (η/(1+P)) (min (1/(16*(1+P))) (1/(16*(1+K*D))))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδη : δ*P ≤ η := by
    have HH := (le_div_iff₀ (by positivity : 0<1+P)).mp (min_le_left (η/(1+P)) (min (1/(16*(1+P))) (1/(16*(1+K*D)))))
    change δ*(1+P) ≤ η at HH
    linarith only [HH,hδ.le]
  have hδP : δ*P ≤ 1/16 := by
    have HH := (le_div_iff₀ (by positivity : 0<16*(1+P))).mp
      (show δ ≤ 1/(16*(1+P)) from (min_le_right ..).trans (min_le_left ..))
    linarith only [HH,hδ.le]
  have hδD : K*δ*D ≤ 1/16 := by
    have HH := (le_div_iff₀ (by positivity : 0<16*(1+K*D))).mp
      (show δ ≤ 1/(16*(1+K*D)) from (min_le_right ..).trans (min_le_right ..))
    linarith only [HH,hδ.le]
  refine ⟨η,δ,hη,hδ,g,?_⟩
  intro f hf h₃ h₄ h₅ h₀ hnear₀
  let B := closedBall (0 : Fin 2 → ℝ) P
  let b (y : Fin 2 → ℝ) := ellipticRawCubic (ellipticMeasuredRows f y)
  let q (y : Fin 2 → ℝ) := ellipticRawQuartic (ellipticMeasuredRows f y)
  let A (y : Fin 2 → ℝ) := ellipticNormalTraceOperator (g (q y) 1) (g (q y) 2)
  let L := ellipticNormalTraceOperator 0 1
  let F (y : Fin 2 → ℝ) := (A y) (b y)
  have hz : (0 : Fin 2 → ℝ) ∈ B := mem_closedBall_self hP₀.le
  have he : ‖(![1,0] : Fin 2 → ℝ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (by intro i; fin_cases i <;> norm_num)
  have hn : ‖(![0,1] : Fin 2 → ℝ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (by intro i; fin_cases i <;> norm_num)
  have hb (y : Fin 2 → ℝ) : ‖b y‖ ≤ ‖iteratedFDeriv ℝ 3 f y‖ := by
    rw [show b y=vertexJets f ![1,0] ![0,1] 3 y from (elliptic_measured_vertex_rows _ _).1]
    exact vertexRows_norm he hn _
  have hbLip {x y : Fin 2 → ℝ} (hx : x ∈ B) (hy : y ∈ B) : ‖b x-b y‖ ≤ D*‖x-y‖ := by
    dsimp only [b]; rw [(elliptic_measured_vertex_rows f x).1,(elliptic_measured_vertex_rows f y).1]
    exact vertexJets_lipschitz (convex_closedBall _ _) hf h₄ he hn hx hy
  have hqLip {x y : Fin 2 → ℝ} (hx : x ∈ B) (hy : y ∈ B) : ‖q x-q y‖ ≤ δ*‖x-y‖ := by
    dsimp only [q]; rw [(elliptic_measured_vertex_rows f x).2,(elliptic_measured_vertex_rows f y).2]
    exact vertexJets_lipschitz (convex_closedBall _ _) hf h₅ he hn hx hy
  have localFrame {x : Fin 2 → ℝ} (hx : x ∈ B) : q x ∈ ball ref ε ∧ ‖g (q x)-ellipticRoundParameters‖ < θ := by
    have hv : ‖q x-q 0‖ ≤ η := by
      have hh := hqLip hx hz
      rw [sub_zero] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hδ.le).trans hδη)
    have hinc : q x ∈ ball ref ε' := by
      rw [mem_ball,dist_eq_norm]
      have ht := norm_sub_le_norm_sub_add_norm_sub (q x) (q 0) ref
      linarith only [ht,hv,hnear₀,(min_le_right (1/40:ℝ) (ε'/4)),hε']
    exact ⟨(hnear hinc).1,by simpa only [mem_preimage,mem_ball,dist_eq_norm] using (hnear hinc).2⟩
  have hL (x : Fin 2 → ℝ) (hx : x ∈ B) : L (b x)=ellipticCenterField f x := elliptic_fixed_measured_trace (hf x hx)
  have hAb {x : Fin 2 → ℝ} (hx : x ∈ B) : ‖A x-L‖ ≤ ζ := hA _ (localFrame hx).1
  have hALip {x y : Fin 2 → ℝ} (hx : x ∈ B) (hy : y ∈ B) : ‖A x-A y‖ ≤ K*δ*‖x-y‖ :=
    (hLip _ (localFrame hx).1 _ (localFrame hy).1).trans
      ((mul_le_mul_of_nonneg_left (hqLip hx hy) hK₀.le).trans_eq (mul_assoc ..).symm)
  have hfour := elliptic_measured_quartic_closeness (hf 0 hz) (hnear₀.trans (min_le_left ..))
  have herr {x y : Fin 2 → ℝ} (hx : x ∈ B) (hy : y ∈ B) : ‖F x-F y-(x-y)‖ ≤ (1/2)*‖x-y‖ := by
    have hbnd := (varying_trace_increment (A x) (A y) L (b x) (b y)).trans (add_le_add
      (mul_le_mul (hAb hx) (hbLip hx hy) (norm_nonneg _) hζ.le)
      (mul_le_mul (hALip hx hy) ((hb y).trans (h₃ y hy)) (norm_nonneg _) (by positivity)))
    have hfix := elliptic_center_field_increment hP₀.le hδ.le hf h₅ hfour x hx y hy
    rw [←hL x hx,←hL y hy] at hfix
    have H := norm_add_le (F x-F y-(L (b x)-L (b y))) (L (b x)-L (b y)-(x-y))
    rw [show F x-F y-(L (b x)-L (b y))+(L (b x)-L (b y)-(x-y))=F x-F y-(x-y) by abel] at H
    change ‖F x-F y-(L (b x)-L (b y))‖ ≤ _ at hbnd
    exact H.trans ((add_le_add hbnd hfix).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right hζD (norm_nonneg (x-y)),
        mul_le_mul_of_nonneg_right hδD (norm_nonneg (x-y)),mul_le_mul_of_nonneg_right hδP (norm_nonneg (x-y)),
        norm_nonneg (x-y)]))
  have hinit : ‖F 0‖ ≤ P/4 := by
    have hbase : ‖L (b 0)‖ ≤ P/8 := by
      rw [hL 0 hz]
      exact (ellipticTraceRows_bound _).trans ((vertexRows_norm hn he _).trans h₀)
    have H : (A 0-L) (b 0)+L (b 0)=F 0 := by simp [F,ContinuousLinearMap.sub_apply]
    rw [←H]
    apply (norm_add_le ..).trans
    have ha₀ := ((A 0-L).le_opNorm (b 0)).trans
      ((mul_le_mul (hAb hz) ((hb 0).trans h₀) (norm_nonneg _) hζ.le).trans (mul_le_of_le_one_left (by positivity) hζ₁))
    linarith only [ha₀,hbase]
  obtain ⟨x,hx,hzero,_⟩ := correct_vertex (LinearEquiv.refl ℝ _) F (x₀:=0) (I:=1) (δ:=1/2)
    hP₀.le zero_le_one (by simp) (by norm_num) (by simpa using hinit.trans (by linarith : P/4 ≤ P/2))
    (fun x hx y hy ↦ herr hx hy)
  have hxhalf : ‖x‖ ≤ P/2 := by
    have H := herr hx hz
    rw [hzero,zero_sub,sub_zero] at H
    have H' := norm_sub_le_norm_sub_add_norm_sub x (-F 0) 0
    rw [sub_zero,sub_zero,norm_neg] at H'
    rw [norm_sub_rev] at H
    linarith only [H,H',hinit]
  refine ⟨x,hxhalf,?_⟩
  intro z hz' r p w
  obtain ⟨hd,hdec,hinv⟩ := hdecode r (localFrame hz').1
  have hfl : ‖F z‖ ≤ 2*‖z-x‖ := by
    have hh := herr hz' hx
    rw [hzero,sub_zero] at hh
    have htri := norm_sub_le_norm_sub_add_norm_sub (F z) (z-x) 0
    rw [sub_zero,sub_zero] at htri
    linarith only [hh,htri,norm_nonneg (z-x)]
  have component (i : Fin 2) := (norm_le_pi_norm (F z) i).trans hfl
  refine ⟨(localFrame hz').2,hd,hinv,hdec,?_,?_⟩
  · rw [show w 7 = F z 0 from ellipticDecodeRows_trace p r 0]
    exact component 0
  · rw [show w 8 = F z 1 from ellipticDecodeRows_trace p r 1]
    exact component 1

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
