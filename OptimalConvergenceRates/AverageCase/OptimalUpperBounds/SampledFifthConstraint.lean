import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalSoftCorrection
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalTangentBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFlagFifthWidths
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledPhysicalParabola
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedFifthTransport

/-! A sampled physical fifth imposes a strip on the fixed mixed complement.
The tolerance involves just the two measured stationary derivatives and
the uniform errors from moving the center and removing the pure lower rows. -/

noncomputable section

open Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem fifth_absolute_bound {a δ D G C σ r β γ x q₄ q₅ W₄ W₅ : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hδ : 0 < δ)
    (hD : 0 ≤ D) (hG : 0 ≤ G) (hC : 0 ≤ C) (hr : 0 ≤ r) (h₄ : 0 ≤ W₄) (h₅ : 0 ≤ W₅)
    (hb : |β| ≤ D) (hg : |γ| ≤ G*r) (hq : |q₄| ≤ W₄+C*σ^2) (hf : |q₅| ≤ W₅+C*σ^2)
    (he : q₅+(δ*a)*β*q₄=2*δ^3*a*(x+γ)) :
    |a*x| ≤ ((1+C+δ*D+δ*D*C)/(2*δ^3)+G)*(W₅+a*W₄+σ^2+a*r) := by
  let W := W₅+a*W₄+σ^2+a*r
  have h₁ : W₅ ≤ W := by dsimp [W]; linarith only [mul_nonneg ha.le h₄,mul_nonneg ha.le hr,sq_nonneg σ,h₅]
  have h₂ : a*W₄ ≤ W := by dsimp [W]; linarith only [mul_nonneg ha.le h₄,mul_nonneg ha.le hr,sq_nonneg σ,h₅]
  have h₃ : σ^2 ≤ W := by dsimp [W]; linarith only [mul_nonneg ha.le h₄,mul_nonneg ha.le hr,sq_nonneg σ,h₅]
  have h₄' : a*r ≤ W := by dsimp [W]; linarith only [mul_nonneg ha.le h₄,mul_nonneg ha.le hr,sq_nonneg σ,h₅]
  have hs : a*σ^2 ≤ W := (mul_le_of_le_one_left (sq_nonneg _) ha₁).trans h₃
  have hx : a*x=(q₅+δ*a*β*q₄)/(2*δ^3)-a*γ := by field_simp; linarith only [he]
  have hnum : W₅+C*σ^2+δ*a*D*(W₄+C*σ^2) ≤ (1+C+δ*D+δ*D*C)*W := by
    calc _ = W₅+C*σ^2+δ*D*(a*W₄)+δ*D*C*(a*σ^2) := by ring
         _ ≤ W+C*W+δ*D*W+δ*D*C*W := by gcongr
         _ = _ := by ring
  rw [hx]
  apply (abs_sub ..).trans
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*δ^3),abs_mul,abs_of_pos ha]
  have hn : |q₅+δ*a*β*q₄| ≤ W₅+C*σ^2+δ*a*D*(W₄+C*σ^2) := by
    apply (abs_add_le ..).trans
    simp only [abs_mul,abs_of_pos hδ,abs_of_pos ha]
    gcongr
  calc _ ≤ (1+C+δ*D+δ*D*C)*W/(2*δ^3)+a*(G*r) := by gcongr; exact hn.trans hnum
       _ = (1+C+δ*D+δ*D*C)/(2*δ^3)*W+G*(a*r) := by ring
       _ ≤ (1+C+δ*D+δ*D*C)/(2*δ^3)*W+G*W := by gcongr
       _ = _ := by ring

theorem sampled_fifth_box_constraint (h d : ℕ) (hd : 2 ≤ d) {R t J M V U₀ Z C₀ c δ : ℝ}
    (hR : 0 < R) (ht : 0 < t) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hV : 0 ≤ V) (hU : 0 ≤ U₀)
    (hZ : 0 ≤ Z) (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a B H Q : ℝ} {ha : 0 < a} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
      {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) (u : Fin 2 → ℝ) (i : Fin 2),
      ‖frameParameters p U‖ ≤ Z → ‖u‖ ≤ U₀ → a ≤ 1 →
      let σ := P.r/a
      σ ≤ 1 → σ ≤ t/4 → J*σ^2 ≤ min R (t/8)/4 →
      (∀ s : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) p U F (derivativeSlotEmbedding (by omega) s)| ≤
        C₀*jetWidth P.r a (slotKind s)) →
      let e := softFlagEmbedding h
      let j := middleHardIndex h
      let b := packedHardAxis h j
      let hd' : 4 ≤ 2*d := by omega
      let Y := splitSlopeJetBlocks hd' e (projectiveTaylorBlock le_rfl p U F)
      let Z' := splitMixedPair hd' e i b (packedHardAxis_outside j) Y.2.2
      let J₀ := mixedComplementPolynomial hd' e i b (packedHardAxis_outside j) Z'.2
      let D := rationalDenominator d p U
      |a*(mixedFifthSection d D J₀ i j u (Z'.1 0) (Z'.1 1)).re| ≤ C*
        (|unitWellCoeff (realChartValue S.b) 0 u 0 5|+a*|unitWellCoeff (realChartValue S.b) 0 u 0 4|+σ^2+a*P.r) := by
  let n : ℝ := 3+h
  let K := max 1 (Real.sqrt ((3/4:ℝ)*c))⁻¹
  let T := max 1 U₀
  let B₀ := n*Z*(δ*(4*K))
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left ..)
  have hT : 1 ≤ T := le_max_left .. 
  have hB : 0 ≤ B₀ := by dsimp [B₀]; positivity
  obtain ⟨C,K₀,hC,hK₀,H⟩ := sampled_physical_parabolic_jets h hR ht hJ hM hV hU hB
  let W := n*Z*(n*4*K*K₀)
  let A := (2+2*n*W^2)^d
  let G := 3*A*(14*C₀*T^3)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hG : 0 ≤ G := by dsimp [G,T]; positivity
  refine ⟨(1+C+δ*A+δ*A*C)/(2*δ^3)+G,by positivity,?_⟩
  intro a B H' Q ha p U F P S u i hp hu ha₁ σ hσ hσt hsep hbox e j b hd' Y Z' J₀ D
  let E := coordinateFlagFrame (sampledBlockFrame a δ ha.ne' hδ.ne' S.N)
  have hf (i k) : |E.trans U (Pi.single k 1) i| ≤ B₀ := by
    change ‖U (E (Pi.single k 1)) i‖ ≤ B₀
    apply (norm_le_pi_norm (U (E (Pi.single k 1))) i).trans
    apply (real_frame_parameter_bound p U hp _).trans
    have hh := sampled_real_block_norm S (Pi.single k 1)
    change ‖E (Pi.single k 1)‖ ≤ δ*(4*K*a)*‖(Pi.single k 1 : Fin (3+h) → ℝ)‖ at hh
    rw [Pi.norm_single,norm_one,mul_one] at hh
    push_cast
    change n*Z*‖E (Pi.single k 1)‖ ≤ n*Z*(δ*(4*K))
    gcongr
    exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) ha₁) hδ.le)
  obtain ⟨hℓ,_,hq,hf'⟩ := H hd S u hf hu hσ hσt hsep
  let Q₀ := softFlagPolynomial (fun s ↦ Y.1 s) Y.2.1
  let g := packedFlagJet J₀
  let l := realHardTangent g u
  let v := flagRealPacking h l
  let β := if d=2 then (realParabolaPolynomial v 0 D).coeff 1/(realParabolaPolynomial v 0 D).coeff 0 else 0
  let L := realParabolaPolynomial v 0 (MvPolynomial.rename e Q₀)
  let D' := realParabolaPolynomial v 0 D
  let γ := if d=2 then -(D'.coeff 2*L.coeff 3+D'.coeff 3*L.coeff 2+D'.coeff 4*L.coeff 1)/D'.coeff 0 else 0
  have he := sampled_jet_polynomial_split hd' p U F e i b (packedHardAxis_outside j)
  change (fullProjectiveJet p U F).val=mixedSlicePolynomial e i b J₀ Q₀ _ _ at he
  have hv := sampled_raw_tangent_bound (by omega) S u hp hℓ
  have hl : realHardTangent (packedFlagJet (fullProjectiveJet p U F).val) u=l := by
    rw [he]
    exact (packed_mixed_axes i j J₀ Q₀ _ _ u).2.1
  change ‖U (flagRealPacking h (realHardTangent (packedFlagJet (fullProjectiveJet p U F).val) u))‖ ≤ W at hv
  rw [hl] at hv
  change ‖U v‖ ≤ W at hv
  have hr₁ : P.r ≤ 1 := ((div_le_one ha).mp hσ).trans ha₁
  obtain ⟨hsl,hpure,_,_⟩ := sampled_fifth_flag_widths hd' p U F hC₀ P.threshold_pos.le hr₁ hbox i
  have hv' (s : Fin 2) : |v (e s)| ≤ T := by
    rw [show v (e s)=u s from flagRealPacking_soft l s]
    exact (norm_le_pi_norm u s).trans (hu.trans (le_max_right ..))
  have hγ := physical_pure_correction_bound d p U e v (fun s ↦ Y.1 s) Y.2.1 hT
    (mul_nonneg hC₀ P.threshold_pos.le) hv hv' hsl hpure
  simp only [Nat.cast_add,Nat.cast_ofNat] at hγ
  change |γ| ≤ 3*A*(14*(C₀*P.r)*T^3) at hγ
  have hβ : |β| ≤ A := by
    by_cases h₂ : d=2
    · simpa only [β,D,A,n,if_pos h₂,Nat.cast_add,Nat.cast_ofNat] using physical_denominator_coeff_bound d p U v hv 1
    · simpa only [β,if_neg h₂,abs_zero] using hA
  have heq := sampled_fifth_section_identity hd S u i j
  let l' := centralHardTangent S.f S.hessian_bound (realSlice u)
  let w' := centralHardBend S.f S.hessian_bound l'
  let q₄ := (parabolaQuarticValue S.f 0 l' w').re
  let q₅ := (parabolaFifthValue S.f 0 l' w').re
  let W₄ := |unitWellCoeff (realChartValue S.b) 0 u 0 4|
  let W₅ := |unitWellCoeff (realChartValue S.b) 0 u 0 5|
  apply fifth_absolute_bound ha ha₁ hδ hA hG hC.le P.threshold_pos.le (abs_nonneg _) (abs_nonneg _) hβ
    (hγ.trans_eq (by dsimp only [G]; ring)) (q₄ := q₄) (q₅ := q₅) _ _ heq
  · have hh := (abs_abs_sub_abs_le_abs_sub _ _).trans hq
    have hl := (abs_le.mp hh).1
    change |q₄| ≤ W₄+C*σ^2
    dsimp only [W₄]
    rw [unitWellCoeff_pure]
    change |q₄| ≤ |iteratedFDeriv ℝ 4 (realChartValue S.b) 0 (fun _ ↦ u)/24|+C*σ^2
    linarith only [hl]
  · have hh := (abs_abs_sub_abs_le_abs_sub _ _).trans hf'
    have hl := (abs_le.mp hh).1
    change |q₅| ≤ W₅+C*σ^2
    dsimp only [W₅]
    rw [unitWellCoeff_pure]
    change |q₅| ≤ |iteratedFDeriv ℝ 5 (realChartValue S.b) 0 (fun _ ↦ u)/120|+C*σ^2
    linarith only [hl]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
