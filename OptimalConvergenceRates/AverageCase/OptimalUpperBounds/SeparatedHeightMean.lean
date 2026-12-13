import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnnularSeparatedReduction
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ResolutionKernel
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnnularMean

/-! Conversion of the remaining separated planar height estimate into the
sharp annular mean. Radius, numbers of squares, and amplitudes may all
vary with the order. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan OptimalConvergenceRates.AverageCase.OptimalBounds
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def SeparatedHeightBound (n d : ℕ) (K c B D : ℝ) : Prop :=
  ∃ (q T : ℝ) (b j k : ℕ), 0 < q ∧ 1 ≤ T ∧ ∀ P : ℕ, ∀ᶠ s : ℕ in atTop,
    let r := resolution P s
    let l := orderLog s
    ∃ (R V S : ℝ) (N : ℕ), q*r/l^b ≤ R ∧ R ≤ c*r ∧ B ≤ V ∧ n+7 ≤ N ∧
      (N:ℝ)*V ≤ exp (T*l^j) ∧ S ≤ T*l^k ∧
      (∫⁻ t in Ioo (0:ℝ) (D*r^4), law (n+1) (2*d) (separatedPlanarFailureEvent K c B r R t V S N)) ≤
        ENNReal.ofReal (T*l^k*r^32)

theorem annular_upper_of_separated_height {k d : ℕ} (hd : 3 ≤ 2*d)
    (hplanar : ∀ {K c B D : ℝ}, 0 < K → 0 < c → c ≤ 1 → 1 ≤ B → 0 < D →
      SeparatedHeightBound (3+k) d K c B D) :
    ∃ (C : ℝ) (L : ℕ), 0 < C ∧ ∀ᶠ s : ℕ in atTop,
      annularMeanGap (3+k+1) (2*d) s ≤ C*(orderLog s)^L/((s:ℝ)+1)^32 := by
  let n := 3+k
  obtain ⟨L,K,c,B,D,C,J,γ,s₀,A,hL,hL',hK,hc,hc',hB,hD,hC,hJ,hγ,hA,H⟩ :=
    annular_separated_reduction (k := k) hd
  obtain ⟨q,T,b,j,m,hq,hT,h⟩ := hplanar hK hc hc' hB hD
  let P := b+j+2
  let u := (1/((n:ℝ)+1))*q/4
  let F := Form.coefficientRadiusBound (n+1) (2*d)
  let W := 4*F+4*D+3
  let M := max 1 (2/c*T)
  have hF : 0 < F := Form.coefficientRadiusBound_pos ..
  have hW : 0 < W := by dsimp [W]; positivity
  have hM : 1 ≤ M := le_max_left ..
  have hu : 0 < u := by dsimp [u]; positivity
  have hT₀ := zero_lt_one.trans_le hT
  let D₀ := J*W*(8:ℝ)^n
  refine ⟨D₀+C*M^14+T,m*14+P*32,by dsimp only [D₀]; positivity [zero_le_one.trans hM],?_⟩
  have hL₀ : (0:ℝ) < L := hL
  filter_upwards [h P,(resolution_tendsto_zero P).eventually_le_const (by positivity : 0 < (L:ℝ)/2),
    resolution_kernel hu hγ hT₀.le b j n (240*(A:ℝ)),eventually_ge_atTop (max s₀ (A*(2*d)))] with s hloc hrL hker hs
  let r := resolution P s
  let l := orderLog s
  let x := (s:ℝ)+1
  obtain ⟨R,V,S,N,hRlo,hRhi,hV,hN,hNV,hS,hI⟩ := hloc
  have hl : 1 ≤ l := one_le_orderLog s
  have hl₀ := zero_lt_one.trans_le hl
  have hr : 0 < r := resolution_pos ..
  have hR : 0 < R := (by positivity : 0 < q*r/l^b).trans_le hRlo
  let δ := (1/((n:ℝ)+1))*R/4
  have hδ : u*r/l^b ≤ δ := by
    calc _ = (1/((n:ℝ)+1))*(q*r/l^b)/4 := by dsimp only [u]; ring
         _ ≤ _ := by dsimp only [δ]; gcongr
  obtain ⟨hres,hkernel⟩ := hker δ hδ
  have H' := H (S := S) hr hrL hR hRhi hV hN (by omega : s₀ ≤ s) (by omega : A*(2*d) ≤ s) hres
  let e := exp (T*l^j)
  have he : 1 ≤ e := one_le_exp (by positivity)
  have hW' : 4*F+D+3*((N:ℝ)*V+D) ≤ W*e := by
    have hh := le_mul_of_one_le_right (show 0 ≤ 4*F+4*D by positivity) he
    dsimp only [W]
    nlinarith only [hh,hNV]
  let E := J*(8*(s:ℝ))^n*(4*F+D+3*((N:ℝ)*V+D))*exp (-γ*s*δ)
  have hE : E ≤ D₀/x^32 := by
    calc E ≤ J*(8*(s:ℝ))^n*(W*e)*exp (-γ*s*δ) := by dsimp only [E]; gcongr
         _ = J*W*((8*(s:ℝ))^n*e*exp (-γ*s*δ)) := by ring
         _ ≤ J*W*((8:ℝ)^n/x^32) := mul_le_mul_of_nonneg_left hkernel (mul_nonneg hJ.le hW.le)
         _ = _ := by dsimp only [D₀]; ring
  have hx : 0 < x := by dsimp [x]; positivity
  have hm₁ : 1 ≤ l^m := one_le_pow₀ hl
  have hMS : max 1 (2/c*S) ≤ M*l^m := max_le (one_le_mul_of_one_le_of_one_le hM hm₁)
    ((mul_le_mul_of_nonneg_left hS (by positivity)).trans (by rw [← mul_assoc]; gcongr; exact le_max_right ..))
  let p := m*14+P*32
  have htpos : 0 ≤ T*l^m*r^32 := by positivity
  have hraw : annularMeanGap (n+1) (2*d) s ≤ E+C*(max 1 (2/c*S))^14*r^32+T*l^m*r^32 := by
    have H'' := H'.trans (add_le_add le_rfl hI)
    have hV₀ := (zero_le_one.trans hB).trans hV
    have hg : 0 ≤ E+C*(max 1 (2/c*S))^14*r^32 := by dsimp only [E]; positivity
    rw [← ENNReal.ofReal_add hg htpos] at H''
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hg htpos)).mp H''
  have hp : l^m ≤ l^(m*14) := pow_le_pow_right₀ hl (by omega)
  have hscaled : l^(m*14)*r^32 = l^p/x^32 := by
    change l^(m*14)*(l^P/x)^32=_
    rw [div_pow,← pow_mul,← mul_div_assoc,← pow_add]
  have hmain : (max 1 (2/c*S))^14*r^32 ≤ M^14*(l^p/x^32) := by
    rw [← hscaled]
    calc _ ≤ (M*l^m)^14*r^32 := mul_le_mul_of_nonneg_right
           (pow_le_pow_left₀ (zero_le_one.trans (le_max_left ..)) hMS _) (by positivity)
         _ = _ := by rw [mul_pow,← pow_mul]; ring
  have htail := mul_le_mul_of_nonneg_right hp (pow_nonneg hr.le 32)
  rw [hscaled] at htail
  have hbas : D₀/x^32 ≤ D₀*(l^p/x^32) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by dsimp only [D₀]; positivity) (one_le_pow₀ hl)) (by positivity)
  change _ ≤ (D₀+C*M^14+T)*l^p/x^32
  calc _ ≤ E+C*((max 1 (2/c*S))^14*r^32)+T*(l^m*r^32) := hraw.trans_eq (by ring)
       _ ≤ D₀*(l^p/x^32)+C*(M^14*(l^p/x^32))+T*(l^p/x^32) :=
         add_le_add (add_le_add (hE.trans hbas) (mul_le_mul_of_nonneg_left hmain hC.le)) (mul_le_mul_of_nonneg_left htail hT₀.le)
       _ = _ := by ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
