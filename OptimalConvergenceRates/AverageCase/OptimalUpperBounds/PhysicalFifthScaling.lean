import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledRawHardAxes
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticPhysicalCorrection

/-! Removing the sampled dilation gives the physical parabolic fourth with
multiplier (2δ²) and its fifth with multiplier (2δ³a), in both degree regimes. -/

noncomputable section

open Complex Polynomial
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem projective_parabola_dilate {n : ℕ} (s : ℂ) (v w : Fin n → ℂ) (P : MvPolynomial (Fin n) ℝ) :
    projectiveParabolaPolynomial (s • v) (s^2 • w) P=
      (projectiveParabolaPolynomial v w P).comp (C s*X) := by
  apply Polynomial.funext
  intro z
  rw [eval_comp,eval_mul,eval_C,eval_X,projectiveParabolaPolynomial_eval,projectiveParabolaPolynomial_eval]
  apply congrArg (fun y ↦ evalComplex y P)
  ext1 i
  simp [smul_eq_mul]
  ring

theorem projective_parabola_dilate_coeff {n : ℕ} (s : ℂ) (v w : Fin n → ℂ) (P : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    (projectiveParabolaPolynomial (s • v) (s^2 • w) P).coeff k=
      (projectiveParabolaPolynomial v w P).coeff k*s^k := by
  rw [projective_parabola_dilate,comp_C_mul_X_coeff]

theorem quarticPhysicalTest_dilate {n : ℕ} (s : ℂ) (D : ℂ[X]) (v w : Fin n → ℂ) (P : MvPolynomial (Fin n) ℝ) :
    quarticPhysicalTest (D.comp (C s*X)) (s • v) (s^2 • w) P=quarticPhysicalTest D v w P*s^5 := by
  have hL (k : ℕ) : (projectiveParabolaPolynomial (s • v) 0 P).coeff k=
      (projectiveParabolaPolynomial v 0 P).coeff k*s^k := by
    simpa only [smul_zero] using projective_parabola_dilate_coeff s v 0 P k
  simp only [quarticPhysicalTest,projective_parabola_dilate_coeff,hL,comp_C_mul_X_coeff,pow_zero,mul_one]
  ring

def physicalFifthCorrection {n : ℕ} (d : ℕ) (D : MvPolynomial (Fin n) ℝ) (v : Fin n → ℂ) : ℂ :=
  let L := projectiveParabolaPolynomial v 0 D
  if d=2 then L.coeff 1/L.coeff 0 else 0

def physicalFifthTest {n : ℕ} (d : ℕ) (D : MvPolynomial (Fin n) ℝ) (v w : Fin n → ℂ) (P : MvPolynomial (Fin n) ℝ) : ℂ :=
  if d=2 then quarticPhysicalTest (projectiveParabolaPolynomial v 0 D) v w P
  else (projectiveParabolaPolynomial v w P).coeff 5

theorem sampled_unscaled_parabola {h d : ℕ} (hd : 2 ≤ d) {a δ c B R t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
    {P : StoppingInput (3+h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) (u : Fin 2 → ℝ) :
    let J₀ := (fullProjectiveJet p U F).val
    let g := packedFlagJet J₀
    let l := realHardTangent g u
    let v := realSlice (flagRealPacking h l)
    let w := realSlice (flagRealPacking h (realHardBend g l))
    let l' := centralHardTangent S.f S.hessian_bound (realSlice u)
    let w' := centralHardBend S.f S.hessian_bound l'
    let D := rationalDenominator d p U
    let q := parabolaQuarticValue S.f 0 l' w'
    q=2*(δ:ℂ)^2*(projectiveParabolaPolynomial v w J₀).coeff 4 ∧
      parabolaFifthValue S.f 0 l' w'+(δ*a:ℂ)*physicalFifthCorrection d D v*q=
        2*(δ:ℂ)^3*a*physicalFifthTest d D v w J₀ := by
  intro J₀ g l v w l' w' D q
  let T := physicalBlockMap ha.ne' hδ.ne' S.N
  let s := (δ*a:ℂ)
  let m : ℂ := ((2/(δ^2*a^4):ℝ):ℂ)
  have he (k : ℕ) (z : Fin (3+h) → ℝ) : realSlice ((δ*a)^k • z)=s^k • realSlice z := by
    ext1 j
    simp [realSlice,s,smul_eq_mul]
  obtain ⟨hl,hw⟩ := sampled_central_physical_axes (by omega : 3 ≤ 2*d) S u
  have h₁ : T l'=s • v := hl.trans (by simpa only [pow_one] using he 1 _)
  have h₂ : T w'=s^2 • w := hw.trans (he 2 _)
  have hδ' : (δ:ℂ) ≠ 0 := ofReal_ne_zero.mpr hδ.ne'
  have ha' : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hm₄ : m*s^4=2*(δ:ℂ)^2 := by dsimp [m,s]; push_cast; field_simp <;> ring
  have hm₅ : m*s^5=2*(δ:ℂ)^3*a := by dsimp [m,s]; push_cast; field_simp <;> ring
  obtain ⟨hq,hf⟩ := sampled_raw_parabola_coefficients (by omega : 4 ≤ 2*d) S l' w'
  change q=m*(projectiveParabolaPolynomial (T l') (T w') J₀).coeff 4 at hq
  rw [h₁,h₂,projective_parabola_dilate_coeff] at hq
  constructor
  · rw [hq,←hm₄]; ring
  · by_cases hd₂ : d=2
    · subst d
      have hh := sampled_quartic_physical_test S l' w'
      let L := projectiveParabolaPolynomial v 0 D
      have hD : projectiveParabolaPolynomial (T l') 0 D=L.comp (C s*X) := by
        simpa only [h₁,smul_zero] using projective_parabola_dilate s v 0 D
      change parabolaFifthValue S.f 0 l' w'+
        ((projectiveParabolaPolynomial (T l') 0 D).coeff 1/(projectiveParabolaPolynomial (T l') 0 D).coeff 0)*q=
        m*quarticPhysicalTest (projectiveParabolaPolynomial (T l') 0 D) (T l') (T w') J₀ at hh
      rw [hD,h₁,h₂,quarticPhysicalTest_dilate,comp_C_mul_X_coeff,comp_C_mul_X_coeff,pow_one,pow_zero,mul_one] at hh
      change parabolaFifthValue S.f 0 l' w'+s*(L.coeff 1/L.coeff 0)*q=2*(δ:ℂ)^3*a*quarticPhysicalTest L v w J₀
      rw [←hm₅]
      linear_combination hh
    · have h₅ := projectiveJetDefect_fifth_of_degree (by omega : 5 ≤ 2*d) p U F (T l')
      change parabolaFifthValue S.f 0 l' w'=m*((projectiveParabolaPolynomial (T l') (T w') J₀).coeff 5+_/_) at hf
      rw [h₅,zero_div,add_zero,h₁,h₂,projective_parabola_dilate_coeff] at hf
      simp only [physicalFifthCorrection,physicalFifthTest,if_neg hd₂,mul_zero,zero_mul,add_zero]
      rw [hf,←hm₅]; ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
