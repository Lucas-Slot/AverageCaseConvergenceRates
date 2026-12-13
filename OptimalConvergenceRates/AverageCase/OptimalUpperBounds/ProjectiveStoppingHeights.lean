import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StoppingCertificates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PlanarShellScale
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LocalHeightGluing

/-! Local height alternatives for an actual translated Kostlan objective
on the Bombieri annulus, at a uniform radius for every projective pivot. -/

noncomputable section
open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def chartCertificate {n : ℕ} (f : (Fin n → ℂ) → ℂ) (R H B : ℝ) (N : ℕ) : Prop :=
  ∃ (h : ℝ) (m : ℕ), 0 ≤ h ∧ h ≤ H ∧ m ≤ N ∧ LocalSquareFactors f R h B m

theorem chartCertificate.mono {n N : ℕ} {f : (Fin n → ℂ) → ℂ} {r H D B : ℝ}
    (hc : chartCertificate f r H B N) (hHD : H ≤ D) : chartCertificate f r D B N := by
  obtain ⟨h,m,h₀,hh,hm,hf⟩ := hc
  exact ⟨h,m,h₀,hh.trans hHD,hm,hf⟩

theorem projective_stopping_heights (n d : ℕ) (hn : 0 < n) :
    ∃ (L : NNReal) (K c B D : ℝ), 0 < L ∧ L ≤ 1 ∧ 0 < K ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ B ∧ 0 < D ∧
      ∀ {r : ℝ}, 0 < r → r ≤ (L:ℝ)/2 → ∀ G : Form (n+1) (2*d), G.bwNorm ≤ 2 →
        ∀ x : Fin n → ℝ, ‖x‖ ≤ 1 → ∃ P : StoppingInput n,
          P.f=translatedChart G x ∧ P.K=K ∧ P.r=r ∧
          (chartCertificate P.f (c*r) 0 B (n+7) ∨
          (∃ T : StoppingInput 2, ReachesStoppedResidual c B P T ∧
            chartCertificate P.f (c*r) (D*r^5/planarShellScale P T c) B (n+7)) ∨
          (∃ (k : ℕ) (T : StoppingInput k), 3 ≤ k ∧ ReachesStoppedResidual c B P T ∧
            chartCertificate P.f (c*r) (B*r^4) B (n+7))) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨L,K,hL,hL₁,hK,hstart⟩ := projective_stopping_family (n+1) d
  obtain ⟨c₀,B₀,C,hc₀,hB₀,hC,hstop⟩ := stopped_path_certificates n hK.le
  let c := min c₀ 1
  let B := max B₀ 1
  let M := max (((min 1 (c/4))^(n+1))⁻¹) (2/c)
  have hc : 0 < c := lt_min hc₀ zero_lt_one
  have hM : 0 < M := (by positivity : 0 < 2/c).trans_le (le_max_right ..)
  have hBc : B₀ ≤ B := le_max_left ..
  have hcc : c ≤ c₀ := min_le_left ..
  refine ⟨L,K,c,B,C*M,hL,hL₁,hK,hc,min_le_right ..,le_max_right ..,mul_pos hC hM,?_⟩
  intro r hr hrL G hG x hx
  let P : StoppingInput (n+1) := ⟨translatedChart G x,L,K,r,hr,hrL,hL₁,hK.le,hstart G hG x hx⟩
  refine ⟨P,rfl,rfl,rfl,?_⟩
  have hr' : c*r ≤ c₀*P.r := mul_le_mul_of_nonneg_right hcc hr.le
  rcases hstop P rfl with ⟨m,hm,hu⟩ | ⟨T,m,hm,ht,hu⟩ | ⟨k,T,h,m,hk,hm,ht,h₀,hh,hu⟩
  · exact Or.inl ⟨0,m,le_rfl,le_rfl,by omega,hu.mono hr' hBc⟩
  · have htail := ht.weaken hcc hBc hB₀.le
    have hs := (planarShellScale_bounds htail hc).2.2.2.2
    have hTL : 0 < (T.L:ℝ) := T.radius_pos
    refine Or.inr (Or.inl ⟨T,htail,C*T.r^5/T.L,m,by have := T.threshold_pos; positivity,?_,by omega,hu.mono hr' hBc⟩)
    calc C*T.r^5/T.L = C*(T.r^5/T.L) := by ring
         _ ≤ C*(M*r^5/planarShellScale P T c) := mul_le_mul_of_nonneg_left hs hC.le
         _ = _ := by ring
  · exact Or.inr (Or.inr ⟨k,T,hk,ht.weaken hcc hBc hB₀.le,h,m,h₀,
      hh.trans (mul_le_mul_of_nonneg_right hBc (pow_nonneg hr.le _)),by omega,hu.mono hr' hBc⟩)

def localHeightFails {n d : ℕ} (G : Form (n+1) (2*d)) (R H B : ℝ) (N : ℕ) : Prop :=
  ∃ x : Fin n → ℝ, ‖x‖ ≤ 1 ∧ ¬chartCertificate (translatedChart G x) R H B N

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
