import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveSquareShell
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveSquareRotatedBinMean

/-! The finite quartic cover gives a sharp estimate for every separated
planar shell at the prescribed truncation, width and separation scales. -/

noncomputable section

open Set Metric MeasureTheory Real Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sharp_planar_shell_mean (h d : ℕ) (hd : 2 ≤ d) {K c B Y : ℝ}
    (hK : 0 ≤ K) (hc : 0 < c) (hB : 1 ≤ B) (hY : 0 ≤ Y) :
    ∃ (τ ε j₀ D E C G A v : ℝ) (u n₀ : ℕ), 0 < τ ∧ 0 < ε ∧ 0 < j₀ ∧ 0 ≤ D ∧ 0 ≤ E ∧
      1 ≤ C ∧ 1 ≤ G ∧ 1 ≤ A ∧ 0 < v ∧
    ∀ {l r S R' V' L : ℝ} {N : ℕ}, 0 < l → 2*l ≤ 1 → 0 < r → r ≤ 1/2 → r/l ≤ ε → τ⁻¹ ≤ S →
      let k := quarticShellTruncation h r
      n₀ ≤ k → A*(k+2:ℝ)^u ≤ L → 800*L^2*(r/l) ≤ min 1 (j₀^6/256) →
      R' ≤ pathRadiusFraction c (3+h)*r → A*(k+2:ℝ)^u*9^(k+4) ≤ V' →
      327+(2+(2*(8*(k+5)+1+1))^2+1)+2*(1+h)^2+((3+h)-2) ≤ N →
      (∫⁻ y in Ioo (0:ℝ) (Y*r^4), law ((3+h)+1) (2*d) (separatedShellFailure K c B r R' y V' S (2*l) N)) ≤
        ENNReal.ofReal ((D+5*((((3+h)+1:ℕ):ℝ)/v)*(1+2*((|log (r/l)|+log C)/log 2))^2*(C+2*G)*
          (A*(1+|log r|)^2+E*(16*L)^12*(1+|log r|)+A*((k+2:ℝ)^u*(1+|log r|)^2)))*r^32) := by
  classical
  obtain ⟨Z,Z',C₀,v,δ,τ,R,t,H,J,M,Q,V,hZ,hZ',hC₀,hv,hδ,hτ,hR,ht,hH,hJ,hM,hQ,hV,
    hframes,C,G,A₀,ε,D,j₀,E,hC,hG,hA₀,hε,hD,hj₀,hE,shell⟩ :=
    shell_mean_near_positive_quadratic_squares h d hd hK hc hB hY
  let good (q : Fin 5 → ℝ) := q ∈ quarticNonfloorSet ∧ IsPositiveQuadraticSquare q
  let Model := {q : Fin 5 → ℝ // good q}
  choose rad cap hrad hcap bins using fun p : Model ↦ positive_square_rotated_bin_mean h d hd
    (zero_lt_one.trans_le p.property.1.1) p.property.2 (c:=c) (B:=B) hδ hR ht hH hJ hM.le hQ.le hV hG hZ'.le hC₀ hA₀ hframes
  let W (q : Fin 5 → ℝ) := if hq : good q then ball q (rad ⟨q,hq⟩) else univ
  obtain ⟨I,A₁,u,n₀,hA₁,hI,main⟩ := shell W (by
    intro q hq hn hfour hs
    have hg : good q := ⟨hq,hs⟩
    exact ⟨rad ⟨q,hg⟩,hrad _,by simp only [W,dif_pos hg]; exact Set.Subset.rfl⟩)
  let model (p : ↥I) : Model := ⟨p.val.val,p.val.property,(hI p.val p.property).2.2⟩
  let coeff (p : ↥I) := cap (model p)
  let total := ∑ p : ↥I, coeff p
  let A := max A₁ total
  have hA : 1 ≤ A := hA₁.trans (le_max_left ..)
  have hc₀ (p : ↥I) : 0 ≤ coeff p := zero_le_one.trans (hcap _)
  have hcap' (p : ↥I) : coeff p ≤ A := (single_le_sum (f:=coeff) (fun v _ ↦ hc₀ v) (mem_univ p)).trans (le_max_right ..)
  refine ⟨τ,min ε 1,j₀,D,E,C,G,A,v,u,n₀,hτ,lt_min hε zero_lt_one,hj₀,hD,hE,hC,hG,hA,hv,?_⟩
  intro l r S R' V' L N hl hl₁ hr hr₁ hεr hS k hn hL hwidth hR' hV' hN
  have hrl := (div_le_one hl).mp (hεr.trans (min_le_right ..))
  have hk : 1 ≤ (k+2:ℝ) := by linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have hA' := le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ hk (n:=u))
  have hL₀ := (zero_lt_one.trans_le hA).trans_le (hA'.trans hL)
  have hVA := hA'.trans ((le_mul_of_one_le_right (by positivity [zero_le_one.trans hA]) (one_le_pow₀ (by norm_num))).trans hV')
  have hA₁' : A₁*(k+2:ℝ)^u ≤ A*(k+2:ℝ)^u := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  choose gs hgs hvol Hcover using fun (p : ↥I) (i : Fin 5) (m n z : ℤ) ↦
    bins (model p) hl hl₁ hr hr₁ hrl ((hcap' p).trans (hA'.trans hL)) i m n z
  let fac := (1+|log r|)^2
  have hf : 0 ≤ fac := sq_nonneg _
  let major i m n z v := ∑ p : ↥I, gs p i m n z v
  have hm := main (N:=N) hl hl₁ hr hr₁ (hεr.trans (min_le_left ..)) hS hn (hA₁'.trans hL) hwidth hR'
    ((mul_le_mul_of_nonneg_right hA₁' (by positivity)).trans hV') hN (X:=A*fac) (mul_nonneg (zero_le_one.trans hA) hf)
    major (fun i m n z ↦ measurable_fun_sum _ (fun p _ ↦ hgs p i m n z))
  apply (hm ?_ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro i m hm n hn z hz
    let j := (2:ℝ)^n
    let sh := (r^(6+4*h)*l^h/l^3)*r^32
    have hj : 0 < j := by dsimp only [j]; positivity
    have hsh : 0 ≤ sh := by dsimp only [sh]; positivity
    let μ := (law ((3+h)+1) (2*d)).prod (volume (α:=PhysicalFlagSample h))
    have HB (p : ↥I) : (∫⁻ x, gs p i m n z x ∂μ) ≤ ENNReal.ofReal ((j*sh)*fac*coeff p) :=
      (hvol p i m n z).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by dsimp only [j,sh,fac,coeff]; ring)))
    have Hsum := lintegral_add_finset_budget (g:=fun _ ↦ 0) μ coeff (mul_nonneg hj.le hsh)
      (le_rfl : (0:ℝ) ≤ 0) hf hc₀ measurable_const (fun p ↦ hgs p i m n z) (by simp) HB
    simp only [zero_add] at Hsum
    apply Hsum.trans (ENNReal.ofReal_le_ofReal ?_)
    change j*sh*(fac*total) ≤ j*(sh*(A*fac))
    rw [mul_assoc,mul_comm A fac]
    gcongr; exact le_max_right ..
  · intro i F θ U P a ha x hθ hF hx hU hPr hla hal hbox S₀ m n z Aφ j e ρ raw q hlow hhigh he hbin
      hlead hhi hnorm hρ hcase y hy hfail
    obtain ⟨p,hp,hnear⟩ := hcase
    let pp : ↥I := ⟨p,hp⟩
    have hgood : good p.val := (model pp).property
    have hd' : ‖q-p.val‖ < rad (model pp) := by simpa only [W,dif_pos hgood,mem_ball,dist_eq_norm] using hnear
    have hρ' := hρ.trans (div_le_div_of_nonneg_left zero_le_one hL₀ (by linarith only [hL₀] : L ≤ 16*L))
    have hnum : 37+1 ≤ 8*(k+5)+1+1 := by omega
    have hcount := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hnum) 2
    have hpaid := Hcover pp i m n z hθ hF hx hU hPr hla hal hbox S₀ hhigh he hρ' hd'
      hR' ((hcap' pp).trans hVA) (by omega) hy.1.le hfail
    exact hpaid.trans (single_le_sum (f:=fun v ↦ gs v i m n z (F,θ)) (fun _ _ ↦ bot_le) (mem_univ pp))
  · dsimp only [fac]
    have hAA : A₁ ≤ A := le_max_left ..
    gcongr

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
