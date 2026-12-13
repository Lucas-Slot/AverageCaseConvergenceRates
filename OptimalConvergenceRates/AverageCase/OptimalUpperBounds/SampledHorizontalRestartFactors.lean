import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalGridShiftedHeight
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledHorizontalCurvatureRestart
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledWellParent

/-! The grid witness on a narrow horizontal sample carries the measured jets,
its analytic parent, and a transfer of local squares to the original cap. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sampled_horizontal_restart_factors_controlled {M t Q G Z W η A₀ δ B H : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 < W) (hη : 0 < η) (hA₀ : 0 < A₀) (hδ : 0 < δ) :
    ∃ X D C : ℝ, 0 ≤ X ∧ 1 ≤ D ∧ 0 < C ∧
    ∃ cost : ℝ → ℝ, (∀ {ι : Type} {N : ι → ℕ} {f : ι → ℝ}, CutoffPolynomialBound N f →
      CutoffPolynomialBound N (fun i ↦ cost (f i))) ∧
    ∀ (m : ℕ) {E : ℝ}, 0 ≤ E → let bound := cost (horizontalRectangleCost m (η⁻¹*E))
    ∃ J₀ V₀ j₀ ε η₀ : ℝ, 1 ≤ J₀ ∧ 0 < j₀ ∧ 0 < ε ∧ 0 < η₀ ∧ J₀*j₀ ≤ 1 ∧
      J₀ ≤ bound ∧ V₀ ≤ bound ∧ j₀⁻¹ ≤ bound ∧ ε⁻¹ ≤ bound ∧ η₀⁻¹ ≤ bound ∧
      ∀ {h d : ℕ} {a c R J V : ℝ} {ha : 0 < a} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
      {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ),
      P.r = r → r ≤ a → a ≤ 1 → A ≤ A₀ → j ≤ j₀ → 1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
      (r/a)/(Real.sqrt A*j^3) ≤ ε → ∀ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile hr hj A e) q 0 →
      (∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 → |directionalCoeff q (realSlice y) 4| ≤ W) →
      η ≤ directionalCoeff q (Pi.single 0 1) 4 →
      let τ := C*(r/a)/(Real.sqrt A*j^3)
      let F₀ := S.signedProfile hr hj A e
      let N := (2+(2*(m+1))^2+1)+2*(1+h)^2+((3+h)-2)
      ∀ {ℓ : ℝ}, j ≤ ℓ → ℓ ≤ 1 →
      chartCertificate P.f (pathRadiusFraction c (3+h)*r) 0 V₀ N ∨
        ∃ g ∈ horizontalShellGrid X j, |g| ≤ X ∧ ∃ T : TaylorParent 2, T.f = F₀ ∧
          ‖(Pi.single 0 g : Fin 2 → ℝ)‖ ≤ (T.L : ℝ)/2 ∧
          1/(T.L : ℝ)^2 ≤ D*τ^2 ∧ T.K/(T.L : ℝ)^2 ≤ D*τ^2 ∧
          (∀ k ≤ 4, ‖iteratedFDeriv ℝ k (microProfile (realChartValue F₀) (Pi.single 0 g) ℓ) 0‖ ≤ D) ∧
          ‖iteratedFDeriv ℝ 5 (microProfile (realChartValue F₀) (Pi.single 0 g) ℓ) 0‖ ≤ D*(ℓ*τ) ∧
          ∀ {v : ℝ} {k : ℕ}, 0 ≤ v → v ≤ η₀ → k ≤ m →
            LocalSquareFactors (complexMicroProfile F₀ (Pi.single 0 g) (J₀*j)) 8 v E k →
            chartCertificate P.f (pathRadiusFraction c (3+h)*r)
              ((δ^2/2)*(A*r^4)*(4*(J₀*j)^4*v)) V₀ N := by
  obtain ⟨B₁,C₁,S₀,ε₁,j₁,K,L,d₀,hB₁,hC₁,hS,hε₁,hj₁,hK,hL,hd,hspan,H₁⟩ :=
    signed_horizontal_curvature_controlled_with_span hM ht hQ hG hZ hW.le hη
  obtain ⟨B₂,C₂,K₂,ε₂,j₂,hB₂,hC₂,hK₂,hε₂,hj₂,H₂⟩ :=
    signed_horizontal_low_curvature_restart hM ht hQ hG hZ hW.le (le_refl 0) hS hd hK.le hL.le
  obtain ⟨B₃,C₃,ε₃,D₃,hB₃,hC₃,hε₃,_,hD₃,H₃⟩ :=
    sampled_well_parent hM ht hQ hG hZ hW.le (show 0 ≤ S₀/2 by positivity)
  let Aτ := max C₁ (max C₂ C₃)
  have hτ₁ : C₁ ≤ Aτ := le_max_left ..
  have hτ₂ : C₂ ≤ Aτ := (le_max_left ..).trans (le_max_right ..)
  have hτ₃ : C₃ ≤ Aτ := (le_max_right ..).trans (le_max_right ..)
  have hAτ := hC₁.trans_le hτ₁
  let D := max D₃ K₂

  let ε' := min ε₁ (min ε₂ ε₃)
  let jf (x : ℝ) := max 1 (max ((S₀*max 1 (K*(1+L))+1)*(256*x))
    ((4*(1+Q)/(d₀ : ℝ))*(256*x)))
  let vf (x : ℝ) := max (2*B) ((δ^2/2)*max (max B₁ (max (M*B₂)
    (max (M*B₃) (A₀*((W*S₀^4)*(2*max 2 ((3*x)^2))))))) (2*H^2))
  let jmin := min 1 (S₀/32)
  let cost (x : ℝ) := max (max (jf x) (vf x))
    (max (max j₁⁻¹ (max j₂⁻¹ (jf x*jmin⁻¹))) (max ((ε'/Aτ)⁻¹) ((256*x)*η⁻¹)))
  refine ⟨S₀/2,D,Aτ,by positivity,hD₃.trans (le_max_left ..),hAτ,cost,?_,?_⟩
  · intro ι N f hf
    dsimp only [cost,vf,jf]
    repeat' first | exact hf | apply CutoffPolynomialBound.const | apply CutoffPolynomialBound.max |
      apply CutoffPolynomialBound.add | apply CutoffPolynomialBound.mul | apply CutoffPolynomialBound.pow
  intro m E hE bound
  let cE := horizontalRectangleCost m (η⁻¹*E)
  obtain ⟨J₀,B₄,j₄,η₀,hJ,hB₄,hj₄,hη₀,hJj,hJ₄eq,hB₄eq,hj₄eq,hηeq,H₄⟩ :=
    horizontal_grid_restarted_rectangle_controlled m (d := d₀) hS hQ hη hW
      (zero_le_one.trans (le_max_left 1 (K*(1+L)))) hE hd
  let V₁ := max B₁ (max (M*B₂) (max (M*B₃) (A₀*B₄)))
  let V₀ := max (2*B) ((δ^2/2)*max V₁ (2*H^2))
  have hε' : 0 < ε' := lt_min hε₁ (lt_min hε₂ hε₃)
  have hδj : min j₁ (min j₂ j₄) ≤ j₄ := (min_le_right ..).trans (min_le_right ..)
  have hwJ : J₀ = jf cE := hJ₄eq
  have hwV : V₀ = vf cE := by dsimp only [V₀,V₁,vf]; rw [hB₄eq]
  have invmin {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : (min u v)⁻¹ = max u⁻¹ v⁻¹ := by
    rcases le_total u v with h|h
    · rw [min_eq_left h,max_eq_left (by simpa only [one_div] using one_div_le_one_div_of_le hu h)]
    · rw [min_eq_right h,max_eq_right (by simpa only [one_div] using one_div_le_one_div_of_le hv h)]
  have hwj : (min j₁ (min j₂ j₄))⁻¹ = max j₁⁻¹ (max j₂⁻¹ (jf cE*jmin⁻¹)) := by
    rw [invmin hj₁ (lt_min hj₂ hj₄), invmin hj₂ hj₄, hj₄eq, inv_div, div_eq_mul_inv, hwJ]
  have hwη : η₀⁻¹ = (256*cE)*η⁻¹ := by rw [hηeq,inv_div,div_eq_mul_inv]
  refine ⟨J₀,V₀,min j₁ (min j₂ j₄),ε'/Aτ,η₀,hJ,lt_min hj₁ (lt_min hj₂ hj₄),div_pos hε' hAτ,
    hη₀,(mul_le_mul_of_nonneg_left hδj (zero_le_one.trans hJ)).trans hJj,?_,?_,?_,?_,?_,?_⟩
  · rw [hwJ]; exact (le_max_left ..).trans (le_max_left ..)
  · rw [hwV]; exact (le_max_right ..).trans (le_max_left ..)
  · rw [hwj]; exact (le_max_left ..).trans (le_max_right ..)
  · exact (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  · rw [hwη]; exact (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  intro h d a c R J V ha p U F P S r j A hr hj hA e hPr hra ha₁ hA₁ hj₀ he hZ' hratio q hq hfour h₄ τ F₀ N ℓ hjℓ hℓ₁
  have htau : 0 < τ := by dsimp only [τ]; positivity
  have hcut : τ ≤ ε' := by
    have H' := (le_div_iff₀ hAτ).mp hratio
    convert H' using 1 <;> dsimp only [τ] <;> ring
  have hm {u : ℝ} (hu : u ≤ Aτ) : u*(r/a)/(Real.sqrt A*j^3) ≤ τ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by positivity)) (by positivity)
  have hcut₂ := hcut.trans (min_le_right .. : ε' ≤ min ε₂ ε₃)
  have hcut₃ := hcut₂.trans (min_le_right ..)
  have hδa := signed_parent_factor_bound (δ := δ) ha ha₁
  have hbound {v : ℝ} (hv : v ≤ V₁) :
      max (2*B) ((2/(δ^2*a^4))⁻¹*max v (2*H^2)) ≤ V₀ := by
    apply max_le_max_left
    exact mul_le_mul hδa (max_le_max_right _ hv) ((by positivity : 0 ≤ 2*H^2).trans (le_max_right ..)) (by positivity)
  have hearly {E' : ℝ} (hE' : M*E' ≤ V₁) (hs : ∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3+h)*r) 0
      (max (2*B) ((2/(δ^2*a^4))⁻¹*max (M*E') (2*H^2))) (k+2*(1+h)^2+((3+h)-2))) :
      chartCertificate P.f (pathRadiusFraction c (3+h)*r) 0 V₀ N := by
    obtain ⟨i,hi,hu⟩ := hs
    exact ⟨0,_,le_rfl,le_rfl,by dsimp only [N]; omega,hu.mono le_rfl (hbound hE')⟩
  rcases H₁ S hr hj hA e hPr ha₁ (hj₀.trans (min_le_left ..)) he hZ'
    ((hm hτ₁).trans (hcut.trans (min_le_left ..))) q hq hfour h₄ with ⟨P₄,hroots,hcurv⟩ | hcap
  · rcases H₃ S hr hj hA e hPr he hZ' ((hm hτ₃).trans hcut₃) q hq hfour with
      ⟨T,hT,hTL,hrad,htail,_,_⟩ | hs
    · rcases H₂ S hr hj hA e hPr (hj₀.trans ((min_le_right ..).trans (min_le_left ..))) he hZ'
        ((hm hτ₂).trans (hcut₂.trans (min_le_left ..))) q hq hfour (hη.le.trans h₄) P₄ hroots hcurv with
        hs | hgrid
      · exact Or.inl (hearly ((le_max_left ..).trans (le_max_right ..)) hs)
      · have hjJ := hj₀.trans ((min_le_right ..).trans (min_le_right ..))
        have hℓ : 0 < ℓ := hj.trans_le hjℓ
        obtain ⟨g,hg,hgx,hnear,hder⟩ := hgrid hjℓ hℓ₁
        obtain ⟨hlow,hh⟩ := hder 0 (by simp)
        have hτ₃' := pow_le_pow_left₀ (by positivity : 0 ≤ C₃*(r/a)/(Real.sqrt A*j^3)) (hm hτ₃) 2
        have hcost : D₃*(C₃*(r/a)/(Real.sqrt A*j^3))^2 ≤ D*τ^2 :=
          mul_le_mul (le_max_left ..) hτ₃' (sq_nonneg _) (zero_le_one.trans (hD₃.trans (le_max_left ..)))
        have hT' : S₀ ≤ (T.L : ℝ) := by linarith only [hTL]
        have hroot := horizontal_radius_of_small_curvature P₄.rootRadius_nonneg hj hK.le hL.le hcurv hroots
        have hcenter : ‖(Pi.single 0 g : Fin 2 → ℝ)‖ ≤ (T.L : ℝ)/2 := by
          rw [Pi.norm_single,Real.norm_eq_abs]
          linarith only [hgx,hT']
        refine Or.inr ⟨g,hg,hgx,T,hT,hcenter,hrad.trans hcost,htail.trans hcost,
          fun i hi ↦ (hlow i hi).trans (le_max_right ..),
          hh.trans (mul_le_mul (le_max_right ..) (mul_le_mul_of_nonneg_left (hm hτ₂) hℓ.le)
            (by positivity) (hK₂.le.trans (le_max_right ..))),?_⟩
        intro v k hv₀ hv hk hf
        have hrect := H₄ P₄ h₄ (horizontal_fourth_axis_le hfour) hj hjJ hgx hnear hroot hv₀ hv hk hf
        have hx : 4*(1+|e|)*Q ≤ S₀ := by
          apply le_trans _ hspan
          apply mul_le_mul_of_nonneg_right _ hQ
          linarith only [he,hj]
        have hcert := S.lift_shifted_horizontal_certificate hr hj hA hS
          (show 0 < 4*(1+Q)*j by positivity) e _ hPr hx (by nlinarith only [hj.le])
          (show 0 ≤ 4*(J₀*j)^4*v by positivity) hrect
        have hν : (a^4/(A*r^4))⁻¹ ≤ A₀ := by
          rw [inv_div,show A*r^4/a^4 = A*(r/a)^4 by ring]
          exact (mul_le_of_le_one_right hA.le (pow_le_one₀ (by positivity) ((div_le_one ha).mpr hra))).trans hA₁
        have hv : (a^4/(A*r^4))⁻¹*B₄ ≤ V₁ := (mul_le_mul_of_nonneg_right hν hB₄.le).trans
          ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
        have hheight : (2/(δ^2*a^4))⁻¹*((a^4/(A*r^4))⁻¹*(4*(J₀*j)^4*v)) =
            (δ^2/2)*(A*r^4)*(4*(J₀*j)^4*v) := by field_simp <;> ring
        obtain ⟨v',k',hv',hz,hk',hf'⟩ := hcert
        exact ⟨v',k',hv',hz.trans_eq hheight,hk',hf'.mono (by rw [hPr]) (hbound hv)⟩
    · exact Or.inl (hearly ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))) hs)
  · obtain ⟨v,k,hv₀,hv',hk,hf⟩ := hcap
    have hcount : 0 < (2*(m+1))^2 := by positivity
    exact Or.inl ⟨v,k,hv₀,hv',by dsimp only [N]; omega,hf.mono le_rfl
      (max_le_max_left _ (mul_le_mul_of_nonneg_left (max_le_max_right _ (le_max_left ..)) (by positivity)))⟩

theorem sampled_horizontal_restart_factors {M t Q G Z W η A₀ δ B H : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 < W) (hη : 0 < η) (hA₀ : 0 < A₀) (hδ : 0 < δ) :
    ∃ X D C : ℝ, 0 ≤ X ∧ 1 ≤ D ∧ 0 < C ∧ ∀ (m : ℕ) {E : ℝ}, 0 ≤ E →
    ∃ J₀ V₀ j₀ ε η₀ : ℝ, 1 ≤ J₀ ∧ 0 < j₀ ∧ 0 < ε ∧ 0 < η₀ ∧ J₀*j₀ ≤ 1 ∧
      ∀ {h d : ℕ} {a c R J V : ℝ} {ha : 0 < a} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
      {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ),
      P.r = r → r ≤ a → a ≤ 1 → A ≤ A₀ → j ≤ j₀ → 1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
      (r/a)/(Real.sqrt A*j^3) ≤ ε → ∀ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile hr hj A e) q 0 →
      (∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 → |directionalCoeff q (realSlice y) 4| ≤ W) →
      η ≤ directionalCoeff q (Pi.single 0 1) 4 →
      let τ := C*(r/a)/(Real.sqrt A*j^3)
      let ℓ := J₀*j
      let F₀ := S.signedProfile hr hj A e
      let N := (2+(2*(m+1))^2+1)+2*(1+h)^2+((3+h)-2)
      chartCertificate P.f (pathRadiusFraction c (3+h)*r) 0 V₀ N ∨
        ∃ g ∈ horizontalShellGrid X j, |g| ≤ X ∧ ∃ T : TaylorParent 2, T.f = F₀ ∧
          ‖(Pi.single 0 g : Fin 2 → ℝ)‖ ≤ (T.L : ℝ)/2 ∧
          1/(T.L : ℝ)^2 ≤ D*τ^2 ∧ T.K/(T.L : ℝ)^2 ≤ D*τ^2 ∧
          (∀ k ≤ 4, ‖iteratedFDeriv ℝ k (microProfile (realChartValue F₀) (Pi.single 0 g) ℓ) 0‖ ≤ D) ∧
          ‖iteratedFDeriv ℝ 5 (microProfile (realChartValue F₀) (Pi.single 0 g) ℓ) 0‖ ≤ D*(ℓ*τ) ∧
          ∀ {v : ℝ} {k : ℕ}, 0 ≤ v → v ≤ η₀ → k ≤ m →
            LocalSquareFactors (complexMicroProfile F₀ (Pi.single 0 g) ℓ) 8 v E k →
            chartCertificate P.f (pathRadiusFraction c (3+h)*r)
              ((δ^2/2)*(A*r^4)*(4*ℓ^4*v)) V₀ N := by
  obtain ⟨X,D,C,hX,hD,hC,_,_,Hf⟩ := sampled_horizontal_restart_factors_controlled (B := B) (H := H)
    hM ht hQ hG hZ hW hη hA₀ hδ
  refine ⟨X,D,C,hX,hD,hC,?_⟩
  intro m E hE
  obtain ⟨J₀,V₀,j₀,ε,η₀,hJ,hj₀,hε,hη₀,hJj,_,_,_,_,_,Hgrid⟩ := Hf m hE
  refine ⟨J₀,V₀,j₀,ε,η₀,hJ,hj₀,hε,hη₀,hJj,?_⟩
  intro h d a c R J V ha p U F P S r j A hr hj hA e hPr hra ha₁ hA₁ hj₁ he hZ' hratio q hq hfour h₄
  exact Hgrid S hr hj hA e hPr hra ha₁ hA₁ hj₁ he hZ' hratio q hq hfour h₄
    (le_mul_of_one_le_left hj.le hJ) ((mul_le_mul_of_nonneg_left hj₁ (zero_le_one.trans hJ)).trans hJj)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
