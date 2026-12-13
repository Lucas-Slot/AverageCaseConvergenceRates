import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalHighTail
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ThinCoordinates

/-! Directional derivative budgets for Taylor monomials. The coefficient
weight measures the value in the bulk and on both thin disks. -/

noncomputable section
open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem thinSize_monomial (r t : DiskCompression) (i : ℕ × ℕ) (c : ℝ) :
    thinSize r t (c • seriesMonomial i)=thinWeight r t i*|c| := by
  dsimp only [thinSize,thinWeight]
  simp only [map_smul,wienerThin_monomial,norm_smul,norm_seriesMonomial,mul_one,Real.norm_eq_abs,abs_pow,
    abs_of_nonneg r.property.1,abs_of_nonneg t.property.1]
  ring

theorem compressed_monomial_gradient (e : Bool) (p : DiskCompression) (i : ℕ × ℕ) (c : ℝ) :
    let G := monomialGradient i c
    let a := (i.1+i.2:ℝ)
    let w := |c| *(p:ℝ)^(normalDegree e i)
    ‖wienerThin e p (tangentComponent e G)‖ ≤ a*w ∧
      (p:ℝ)*‖wienerThin e p (normalComponent e G)‖ ≤ a*w := by
  let w := |c| *(p:ℝ)^(normalDegree e i)
  have hw : 0 ≤ w := mul_nonneg (abs_nonneg _) (pow_nonneg p.property.1 _)
  have h₁ : ‖wienerThin e p (tangentComponent e (monomialGradient i c))‖=
      ((if e then i.1 else i.2 : ℕ):ℝ)*w := by
    rcases i with ⟨a,b⟩
    cases e <;> simp [tangentComponent,monomialGradient,w,norm_smul,norm_mul,Real.norm_eq_abs,abs_of_nonneg p.property.1,abs_pow,normalDegree,abs_mul] <;> ring
  have hs (n : ℕ) : |(n:ℝ)+1|=(n:ℝ)+1 := abs_of_nonneg (by positivity)
  have h₂ : (p:ℝ)*‖wienerThin e p (normalComponent e (monomialGradient i c))‖=
      ((normalDegree e i:ℕ):ℝ)*w := by
    rcases i with ⟨a,b⟩
    cases e
    · cases a <;> simp [normalComponent,monomialGradient,w,norm_smul,norm_mul,Real.norm_eq_abs,abs_of_nonneg p.property.1,abs_pow,normalDegree,pow_succ,abs_mul,hs] <;> ring
    · cases b <;> simp [normalComponent,monomialGradient,w,norm_smul,norm_mul,Real.norm_eq_abs,abs_of_nonneg p.property.1,abs_pow,normalDegree,pow_succ,abs_mul,hs] <;> ring
  change _ ≤ (i.1+i.2:ℝ)*w ∧ _ ≤ (i.1+i.2:ℝ)*w
  rw [h₁,h₂]
  constructor <;> apply mul_le_mul_of_nonneg_right _ hw <;> cases e <;> simp [normalDegree]

theorem thin_monomial_gradient {r t : DiskCompression} (hr : 0 < (r:ℝ)) (ht : 0 < (t:ℝ))
    (i : ℕ × ℕ) (c : ℝ) :
    ThinGradientBound r t (monomialGradient i c) (2*(i.1+i.2:ℝ)*thinSize r t (c • seriesMonomial i)) := by
  let k := (i.1+i.2:ℝ)
  let X := c • seriesMonomial i
  let G := monomialGradient i c
  let M := thinSize r t X
  have hk : 0 ≤ k := by dsimp [k]; positivity
  obtain ⟨ha,hx,hy⟩ := thinSize_controls r t hr ht X
  have hc : |c| ≤ M := by simpa [X,norm_smul,Real.norm_eq_abs] using ha
  have hM : 0 ≤ M := (abs_nonneg c).trans hc
  have hG : ‖G‖ ≤ k*M := (monomialGradient_norm i c).trans ((mul_le_mul_of_nonneg_right hc hk).trans_eq (mul_comm ..))
  have H (e : Bool) (p : DiskCompression) (hp : 0 < (p:ℝ)) (hb : ‖wienerThin e p X‖ ≤ (p:ℝ)^2*M) :
      ‖wienerThin e p (tangentComponent e G)‖ ≤ 2*k*M*(p:ℝ)^2 ∧
      ‖wienerThin e p (normalComponent e G)‖ ≤ 2*k*M*(p:ℝ) := by
    have H' : |c| *(p:ℝ)^(normalDegree e i) ≤ (p:ℝ)^2*M := by
      simpa only [X,map_smul,wienerThin_monomial,norm_smul,norm_seriesMonomial,mul_one,Real.norm_eq_abs,
        abs_pow,abs_of_nonneg hp.le] using hb
    obtain ⟨h₁,h₂⟩ := compressed_monomial_gradient e p i c
    have H'' := mul_le_mul_of_nonneg_left H' hk
    have hpos := mul_nonneg (mul_nonneg hk (sq_nonneg (p:ℝ))) hM
    change ‖wienerThin e p (tangentComponent e G)‖ ≤ k*(|c| *(p:ℝ)^(normalDegree e i)) at h₁
    change (p:ℝ)*‖wienerThin e p (normalComponent e G)‖ ≤ k*(|c| *(p:ℝ)^(normalDegree e i)) at h₂
    exact ⟨by nlinarith only [h₁,H'',hpos],le_of_mul_le_mul_left (a := (p:ℝ)) (by nlinarith only [h₂,H'',hpos]) hp⟩
  exact ⟨by change ‖G.1‖+‖G.2‖ ≤ 2*k*M; exact (add_le_add ((le_max_left .. : ‖G.1‖ ≤ ‖G‖).trans hG) ((le_max_right .. : ‖G.2‖ ≤ ‖G‖).trans hG)).trans_eq (by ring),
    (H true r hr hx).1,(H true r hr hx).2,(H false t ht hy).2,(H false t ht hy).1⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
