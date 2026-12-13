import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellQuarticVariation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskReflection

/-! # Conjugation of the continued quadratic root packets -/

noncomputable section

open Set Metric Filter
open scoped ComplexConjugate Topology

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- Reflection either preserves both quadratic factors or interchanges them. -/
def horizontalPacketReflect (swap : Bool) (x : Fin 4 → ℂ) : Fin 4 → ℂ :=
  if swap then ![conj (x 2),conj (x 3),conj (x 0),conj (x 1)] else fun i ↦ conj (x i)


private theorem horizontalPacketReflect_product (swap : Bool) (x : Fin 4 → ℂ) :
    horizontalQuadraticProduct (horizontalPacketReflect swap x) =
      fun i ↦ conj (horizontalQuadraticProduct x i) := by
  ext i
  cases swap <;> fin_cases i <;>
    dsimp [horizontalPacketReflect,horizontalQuadraticProduct] <;> simp <;> ring


private theorem horizontalPacketReflect_analytic {b : ℂ → Fin 4 → ℂ} {T : ℝ} (swap : Bool)
    (hb : AnalyticOnNhd ℂ b (ball 0 T)) :
    AnalyticOnNhd ℂ (fun z ↦ horizontalPacketReflect swap (b (conj z))) (ball 0 T) := by
  intro z hz
  have H (i : Fin 4) : AnalyticAt ℂ (diskReflect (fun y ↦ b y i)) z :=
    diskReflect_analyticAt (analyticAt_pi_iff.mp
      (hb (conj z) (by simpa [mem_ball_zero_iff] using hz)) i)
  apply analyticAt_pi_iff.mpr
  intro i
  cases swap
  · exact H i
  · fin_cases i <;> first | exact H 0 | exact H 1 | exact H 2 | exact H 3


theorem horizontal_packet_reflection_eq {b : ℂ → Fin 4 → ℂ} {x : Fin 4 → ℂ} {ε T : ℝ}
    (hT : 0 < T) (swap : Bool) (hx : horizontalPacketReflect swap x = x)
    (hchart : HorizontalQuadraticChart x ε) (hb : AnalyticOnNhd ℂ b (ball 0 T))
    (h₀ : b 0 = x) (hreal : ∀ y ∈ ball (0:ℂ) T,
      (fun i ↦ conj (horizontalQuadraticProduct (b (conj y)) i)) = horizontalQuadraticProduct (b y)) :
    EqOn (fun y ↦ horizontalPacketReflect swap (b (conj y))) b (ball 0 T) := by
  apply horizontal_quadratic_continuation_unique hT hchart
    (horizontalPacketReflect_analytic swap hb) hb (by simpa [h₀] using hx) h₀
  intro y hy
  rw [horizontalPacketReflect_product]
  exact hreal y hy


theorem horizontal_cluster_conjugate {a b : Fin 4 → ℂ} (h : ∀ i, conj (a i) = b i)
    (c d : ℝ) (i : Fin 4) :
    conj (horizontalClusterCoefficients a c d i) = horizontalClusterCoefficients b c d i := by
  have hn (n : ℕ) : conj (n : ℂ) = n := map_natCast _ _
  fin_cases i <;> simp [horizontalClusterCoefficients,horizontalMonicValue,h,map_ofNat,hn]


theorem horizontalPacketReflect_real_pair (p q : ℂ) :
    let x := horizontalRootPacketCoeffs ![p,conj p,q,conj q]
    horizontalPacketReflect false x = x := by
  intro x
  ext i
  fin_cases i <;> simp [x,horizontalRootPacketCoeffs,horizontalPacketReflect] <;> ring

theorem horizontalPacketReflect_conjugate_pair (p q : ℂ) :
    let x := horizontalRootPacketCoeffs ![p,q,conj p,conj q]
    horizontalPacketReflect true x = x := by
  intro x
  ext i
  fin_cases i <;> simp [x,horizontalRootPacketCoeffs,horizontalPacketReflect] <;> ring


theorem horizontal_normalized_packet_reflection {a b : ℂ → Fin 4 → ℂ} {x : Fin 4 → ℂ}
    {ε T : ℝ} (hT : 0 < T) (swap : Bool) (C D : ℝ) (hx : horizontalPacketReflect swap x = x)
    (hchart : HorizontalQuadraticChart x ε) (hb : AnalyticOnNhd ℂ b (ball 0 T)) (h₀ : b 0 = x)
    (he : ∀ y ∈ ball (0:ℂ) T, horizontalQuadraticProduct (b y) = horizontalClusterCoefficients (a y) C D)
    (hr : ∀ y ∈ ball (0:ℂ) T, ∀ i, conj (a (conj y) i) = a y i) :
    EqOn (fun y ↦ horizontalPacketReflect swap (b (conj y))) b (ball 0 T) := by
  apply horizontal_packet_reflection_eq hT swap hx hchart hb h₀
  intro y hy
  rw [he _ (by simpa [mem_ball_zero_iff] using hy : conj y ∈ ball (0:ℂ) T),he _ hy]
  exact funext (horizontal_cluster_conjugate (hr y hy) C D)

theorem horizontalOriginalQuadratic_conjugate (c d : ℝ) (B A : ℂ) (i : Fin 2) :
    conj (horizontalOriginalQuadratic c d B A i) =
      horizontalOriginalQuadratic c d (conj B) (conj A) i := by
  fin_cases i <;> simp [horizontalOriginalQuadratic,map_ofNat]


theorem horizontal_physical_pair_base (p q : ℂ) (c Δ : ℝ) (swap : Bool) :
    let roots := if swap then ![p,q,conj p,conj q] else ![p,conj p,q,conj q]
    let x := horizontalRootPacketCoeffs (fun i ↦ (roots i-(c:ℂ))/((Δ:ℂ)/2))
    horizontalPacketReflect swap x = x := by
  intro roots x
  ext i
  cases swap <;> fin_cases i <;>
    simp [x,roots,horizontalPacketReflect,horizontalRootPacketCoeffs,map_ofNat] <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
