import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PackedFifthSection

/-! The tested fifth of a stopped sample as a scalar function on the two
free mixed coordinates and an explicit correction from pure rows below four. -/

noncomputable section

open Complex Polynomial
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def realParabolaPolynomial {n : ℕ} (v w : Fin n → ℝ) : MvPolynomial (Fin n) ℝ →+* ℝ[X] :=
  MvPolynomial.eval₂Hom C (fun i ↦ X*(C (v i)+X*C (w i)))

theorem realParabolaPolynomial_eval {n : ℕ} (v w : Fin n → ℝ) (P : MvPolynomial (Fin n) ℝ) (x : ℝ) :
    (realParabolaPolynomial v w P).eval x=MvPolynomial.eval (x • v+x^2 • w) P := by
  have he : (Polynomial.evalRingHom x).comp (realParabolaPolynomial v w)=MvPolynomial.eval (x • v+x^2 • w) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [realParabolaPolynomial]
    · intro i; simp [realParabolaPolynomial,smul_eq_mul]; ring
  exact RingHom.congr_fun he P

theorem realParabolaPolynomial_coeff {n : ℕ} (v w : Fin n → ℝ) (P : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    (projectiveParabolaPolynomial (realSlice v) (realSlice w) P).coeff k=
      ((realParabolaPolynomial v w P).coeff k : ℂ) := by
  have he : projectiveParabolaPolynomial (realSlice v) (realSlice w)=
      (Polynomial.mapRingHom ofRealHom).comp (realParabolaPolynomial v w) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [projectiveParabolaPolynomial,realParabolaPolynomial]
    · intro i; simp [projectiveParabolaPolynomial,realParabolaPolynomial,realSlice]
  rw [he]
  simp

theorem physical_fifth_correction_real {n : ℕ} (d : ℕ) (D : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) :
    physicalFifthCorrection d D (realSlice v)=((if d=2 then (realParabolaPolynomial v 0 D).coeff 1/
      (realParabolaPolynomial v 0 D).coeff 0 else 0 : ℝ) : ℂ) := by
  have hz : realSlice (0 : Fin n → ℝ)=0 := by ext i; simp [realSlice]
  have h (k : ℕ) := realParabolaPolynomial_coeff v 0 D k
  rw [hz] at h
  by_cases hd : d=2 <;> simp [physicalFifthCorrection,hd,h]

theorem sampled_fifth_section_identity {h d : ℕ} (hd : 2 ≤ d) {a δ c B R t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
    {P : StoppingInput (3+h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    (u : Fin 2 → ℝ) (i : Fin 2) (j : Fin (1+h)) :
    let hd' : 4 ≤ 2*d := by omega
    let e := softFlagEmbedding h
    let b := packedHardAxis h j
    let hbe := packedHardAxis_outside j
    let Y := splitSlopeJetBlocks hd' e (projectiveTaylorBlock le_rfl p U F)
    let Z := splitMixedPair hd' e i b hbe Y.2.2
    let J₀ := mixedComplementPolynomial hd' e i b hbe Z.2
    let Q₀ := softFlagPolynomial (fun s ↦ Y.1 s) Y.2.1
    let l := realHardTangent (packedFlagJet J₀) u
    let v := flagRealPacking h l
    let D := rationalDenominator d p U
    let A := realParabolaPolynomial v 0 D
    let L := realParabolaPolynomial v 0 (MvPolynomial.rename e Q₀)
    let β := if d=2 then A.coeff 1/A.coeff 0 else 0
    let γ := if d=2 then -(A.coeff 2*L.coeff 3+A.coeff 3*L.coeff 2+A.coeff 4*L.coeff 1)/A.coeff 0 else 0
    let l' := centralHardTangent S.f S.hessian_bound (realSlice u)
    let w' := centralHardBend S.f S.hessian_bound l'
    (parabolaFifthValue S.f 0 l' w').re+(δ*a)*β*(parabolaQuarticValue S.f 0 l' w').re=
      2*δ^3*a*((mixedFifthSection d D J₀ i j u (Z.1 0) (Z.1 1)).re+γ) := by
  intro hd' e b hbe Y Z J₀ Q₀ l v D A L β γ l' w'
  let J' := mixedSlicePolynomial e i b J₀ Q₀ (Z.1 0) (Z.1 1)
  have he : (fullProjectiveJet p U F).val=J' := sampled_jet_polynomial_split hd' p U F e i b hbe
  have hx : realHardTangent (packedFlagJet J') u=l :=
    (packed_mixed_axes i j J₀ Q₀ (Z.1 0) (Z.1 1) u).2.1
  let w := flagRealPacking h (realHardBend (packedFlagJet J') l)
  have hw (s : Fin 2) : realSlice w (e s)=0 :=
    congrArg (fun r : ℝ ↦ (r:ℂ)) (flagRealPacking_soft (realHardBend (packedFlagJet J') l) s)
  have hl := (sampled_unscaled_parabola hd S u).2
  rw [he,hx] at hl
  have hsplit := mixed_slice_fifth_decomposition d D J₀ Q₀ i j u (Z.1 0) (Z.1 1)
  change physicalFifthTest d D (realSlice (flagRealPacking h (realHardTangent (packedFlagJet J') u)))
    (realSlice (flagRealPacking h (realHardBend (packedFlagJet J') (realHardTangent (packedFlagJet J') u)))) J'=_ at hsplit
  rw [hx] at hsplit
  change physicalFifthTest d D (realSlice v) (realSlice w) J'=mixedFifthSection d D J₀ i j u _ _+
    physicalFifthTest d D (realSlice v) (realSlice w) (MvPolynomial.rename e Q₀) at hsplit
  have hγ : physicalFifthTest d D (realSlice v) (realSlice w) (MvPolynomial.rename e Q₀)=(γ:ℂ) := by
    rw [physicalFifthTest_pure d D e (realSlice v) (realSlice w) hw Q₀ (softFlagPolynomial_degree ..)]
    have hz : realSlice (0 : Fin (3+h) → ℝ)=0 := by ext k; simp [realSlice]
    have hL (P : MvPolynomial (Fin (3+h)) ℝ) (k : ℕ) := realParabolaPolynomial_coeff v 0 P k
    simp only [hz] at hL
    by_cases hd₂ : d=2 <;> simp [γ,A,L,hd₂,hL]
  change parabolaFifthValue S.f 0 l' w'+(δ*a:ℂ)*physicalFifthCorrection d D (realSlice v)*parabolaQuarticValue S.f 0 l' w'=
    2*(δ:ℂ)^3*a*physicalFifthTest d D (realSlice v) (realSlice w) J' at hl
  rw [hsplit,hγ,show physicalFifthCorrection d D (realSlice v)=(β:ℂ) from physical_fifth_correction_real d D v] at hl
  have hβ : (δ*a:ℂ)*(β:ℂ)=((δ*a*β : ℝ):ℂ) := by push_cast; rfl
  have hδa : 2*(δ:ℂ)^3*a=((2*δ^3*a:ℝ):ℂ) := by push_cast; rfl
  rw [hβ,hδa] at hl
  simpa only [add_re,re_ofReal_mul,ofReal_re] using congrArg Complex.re hl

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
