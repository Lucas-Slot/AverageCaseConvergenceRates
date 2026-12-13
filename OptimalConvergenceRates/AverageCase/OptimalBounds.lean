import OptimalConvergenceRates.AverageCase.OptimalLowerBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.Corollaries

/-! Sharp two-sided bounds and exponent corollaries for the raw and
BW-normalized Kostlan sphere SOS gaps. -/

noncomputable section

open Filter Asymptotics MeasureTheory Real
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalBounds
open Kostlan OptimalLowerBounds OptimalUpperBounds

/-- Both means satisfy the sharp two-sided estimate with common constants
and a common threshold in the square-root degree. -/
theorem kostlan_raw_and_normalized_meanGap_sharp_thirtyTwo {n D : ℕ}
    (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    ∃ (c C : ℝ) (L : ℕ), 0 < c ∧ 0 < C ∧ ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ s ≥ s₀,
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      Integrable (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      c/((s:ℝ)+1)^32 ≤ rawMeanGap n D s ∧ rawMeanGap n D s ≤ C*(orderLog s)^L/((s:ℝ)+1)^32 ∧
      c/((s:ℝ)+1)^32 ≤ normalizedMeanGap n D s ∧ normalizedMeanGap n D s ≤ C*(orderLog s)^L/((s:ℝ)+1)^32 := by
  obtain ⟨a,ha,i,_,Hraw⟩ := kostlan_meanGap_lower_thirtyTwo hn hD hev
  obtain ⟨b,hb,j,_,Hnorm⟩ := normalizedKostlan_meanGap_lower_thirtyTwo hn hD hev
  obtain ⟨C,L,hC,m,hm,H⟩ := kostlan_raw_and_normalized_meanGap_upper_thirtyTwo hn hD hev
  refine ⟨min a b,C,L,lt_min ha hb,hC,max i (max j m),by omega,?_⟩
  intro s hs
  obtain ⟨hi,hz,hr,hn'⟩ := H s (by omega)
  exact ⟨hi,hz,(div_le_div_of_nonneg_right (min_le_left ..) (by positivity)).trans (Hraw s (by omega)).2,hr,
    (div_le_div_of_nonneg_right (min_le_right ..) (by positivity)).trans (Hnorm s (by omega)).2,hn'⟩

/-- The same inequalities at full certificate degree, for even and odd orders. -/
theorem fullDegree_raw_and_normalized_meanGap_sharp_thirtyTwo {n D : ℕ}
    (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    ∃ (c C : ℝ) (L : ℕ), 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀,
      Integrable (fun G : Form n D ↦ fullDegreeGap G.toMvPolynomial k) (law n D) ∧
      Integrable (fun G : Form n D ↦ fullDegreeGap G.bwNormalize.toMvPolynomial k) (law n D) ∧
      c/((k:ℝ)+1)^32 ≤ rawFullDegreeMeanGap n D k ∧ rawFullDegreeMeanGap n D k ≤ C*(orderLog k)^L/((k:ℝ)+1)^32 ∧
      c/((k:ℝ)+1)^32 ≤ normalizedFullDegreeMeanGap n D k ∧ normalizedFullDegreeMeanGap n D k ≤ C*(orderLog k)^L/((k:ℝ)+1)^32 := by
  obtain ⟨c,hc,i,Hl⟩ := fullDegree_meanGap_lower_thirtyTwo hn hD hev
  obtain ⟨C,L,hC,j,hj,Hu⟩ := fullDegree_meanGap_upper_thirtyTwo hn hD hev
  refine ⟨c,C,L,hc,hC,max i j,by omega,?_⟩
  intro k hk
  obtain ⟨hr,hn'⟩ := Hl k (by omega)
  obtain ⟨hi,hz,hr',hz'⟩ := Hu k (by omega)
  exact ⟨hi,hz,hr,hr',hn',hz'⟩

private def MeanExponentBounds (f : ℕ → ℝ) : Prop :=
  ∃ (c C : ℝ) (L : ℕ), 0 < c ∧ 0 < C ∧
    (∀ᶠ s : ℕ in atTop, c/((s:ℝ)+1)^32 ≤ f s) ∧
    ∀ᶠ s : ℕ in atTop, f s ≤ C*(orderLog s)^L/((s:ℝ)+1)^32

private theorem mean_exponent_bounds {n D : ℕ} (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    MeanExponentBounds (rawMeanGap n D) ∧ MeanExponentBounds (normalizedMeanGap n D) := by
  obtain ⟨c,C,L,hc,hC,s₀,_,H⟩ := kostlan_raw_and_normalized_meanGap_sharp_thirtyTwo hn hD hev
  have E := (eventually_ge_atTop s₀).mono fun s hs ↦ (H s hs).2.2
  exact ⟨⟨c,C,L,hc,hC,E.mono (fun _ h ↦ h.1),E.mono (fun _ h ↦ h.2.1)⟩,
    ⟨c,C,L,hc,hC,E.mono (fun _ h ↦ h.2.2.1),E.mono (fun _ h ↦ h.2.2.2)⟩⟩

private theorem mean_log_limit {f : ℕ → ℝ} (H : MeanExponentBounds f) :
    Tendsto (fun s : ℕ ↦ -log (f s)/log ((s:ℝ)+1)) atTop (𝓝 32) := by
  obtain ⟨c,C,L,hc,hC,hl,hu⟩ := H
  exact logExponent_of_bounds (a:=32) hc hC L hl hu

private theorem mean_below {f : ℕ → ℝ} (H : MeanExponentBounds f) {p : ℝ} (hp : p < 32) :
    f =O[atTop] (fun s : ℕ ↦ ((s:ℝ)+1)^(-p)) := by
  obtain ⟨c,C,L,hc,hC,hl,hu⟩ := H
  exact isBigO_of_below_exponent (a:=32) hC L (hl.mono fun s hs ↦ (by positivity : 0 ≤ c/((s:ℝ)+1)^32).trans hs) hu hp

private theorem mean_supremum {f : ℕ → ℝ} (H : MeanExponentBounds f) :
    sSup {p : ℝ | f =O[atTop] (fun s : ℕ ↦ ((s:ℝ)+1)^(-p))}=32 := by
  obtain ⟨c,C,L,hc,hC,hl,hu⟩ := H
  exact supremumExponent_of_bounds (a:=32) hc hC L hl hu

theorem kostlan_meanGap_logExponent {n D : ℕ} (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    Tendsto (fun s : ℕ ↦ -log (rawMeanGap n D s)/log ((s:ℝ)+1)) atTop (𝓝 32) :=
  mean_log_limit (mean_exponent_bounds hn hD hev).1

theorem normalizedKostlan_meanGap_logExponent {n D : ℕ} (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    Tendsto (fun s : ℕ ↦ -log (normalizedMeanGap n D s)/log ((s:ℝ)+1)) atTop (𝓝 32) :=
  mean_log_limit (mean_exponent_bounds hn hD hev).2

theorem meanGaps_isBigO_of_lt_thirtyTwo {n D : ℕ} (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D)
    {p : ℝ} (hp : p < 32) :
    rawMeanGap n D =O[atTop] (fun s : ℕ ↦ ((s:ℝ)+1)^(-p)) ∧
    normalizedMeanGap n D =O[atTop] (fun s : ℕ ↦ ((s:ℝ)+1)^(-p)) := by
  obtain ⟨hr,hz⟩ := mean_exponent_bounds hn hD hev
  exact ⟨mean_below hr hp,mean_below hz hp⟩

theorem meanGaps_supremumExponent {n D : ℕ} (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    sSup {p : ℝ | rawMeanGap n D =O[atTop] (fun s : ℕ ↦ ((s:ℝ)+1)^(-p))}=32 ∧
    sSup {p : ℝ | normalizedMeanGap n D =O[atTop] (fun s : ℕ ↦ ((s:ℝ)+1)^(-p))}=32 := by
  obtain ⟨hr,hz⟩ := mean_exponent_bounds hn hD hev
  exact ⟨mean_supremum hr,mean_supremum hz⟩

private theorem manuscript_bounds_at {c C x : ℝ} {k L : ℕ}
    (hc : 0 < c) (hC : 0 < C) (hk : 2 ≤ k)
    (hl : c/((k:ℝ)+1)^32 ≤ x) (hu : x ≤ C*(orderLog k)^L/((k:ℝ)+1)^32) :
    (c/2^32)/(k:ℝ)^32 ≤ x ∧ x ≤ (C*2^L)*(1+log (k:ℝ))^(L+1)/(k:ℝ)^32 := by
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : 0 < (k:ℝ) := by linarith
  have hklog : 0 ≤ log (k:ℝ) := log_nonneg (by linarith)
  have hsquare : (k:ℝ)+2 ≤ (k:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hk2) (by positivity : 0 ≤ (k:ℝ)+1)]
  have hlog := log_le_log (by positivity) hsquare
  rw [log_pow] at hlog
  have horder : orderLog k ≤ 2*(1+log (k:ℝ)) := by
    unfold orderLog
    norm_num at hlog
    linarith
  have horder0 : 0 ≤ orderLog k := by
    unfold orderLog
    have := log_nonneg (by linarith : 1 ≤ (k:ℝ)+2)
    linarith
  constructor
  · refine le_trans ?_ hl
    calc
      (c/2^32)/(k:ℝ)^32 = c/(2*(k:ℝ))^32 := by rw [div_div, mul_pow]
      _ ≤ c/((k:ℝ)+1)^32 := div_le_div_of_nonneg_left hc.le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith only [hk2] : (k:ℝ)+1 ≤ 2*k) 32)
  · refine hu.trans ?_
    have hnum : C*(orderLog k)^L ≤ (C*2^L)*(1+log (k:ℝ))^(L+1) := by
      calc
        C*(orderLog k)^L ≤ C*(2*(1+log (k:ℝ)))^L :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ horder0 horder L) hC.le
        _ = (C*2^L)*(1+log (k:ℝ))^L := by rw [mul_pow, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith) (Nat.le_succ L)) (by positivity)
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hkpos.le (by linarith : (k:ℝ) ≤ k+1) 32))

/-- The two-sided estimate in the manuscript's full-degree convention, with a
positive logarithmic power and uniform constants for both ensembles. -/
theorem fullDegree_meanGaps_manuscript {n D : ℕ} (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    ∃ (c C : ℝ) (L : ℕ), 0 < c ∧ 0 < C ∧ 0 < L ∧ ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀,
      (c/(k:ℝ)^32 ≤ rawFullDegreeMeanGap n D k ∧
        rawFullDegreeMeanGap n D k ≤ C*(1+log (k:ℝ))^L/(k:ℝ)^32) ∧
      (c/(k:ℝ)^32 ≤ normalizedFullDegreeMeanGap n D k ∧
        normalizedFullDegreeMeanGap n D k ≤ C*(1+log (k:ℝ))^L/(k:ℝ)^32) := by
  obtain ⟨c,C,L,hc,hC,i,_,H⟩ := fullDegree_raw_and_normalized_meanGap_sharp_thirtyTwo hn hD hev
  refine ⟨c/2^32,C*2^L,L+1,by positivity,by positivity,by omega,max 2 i,by omega,?_⟩
  intro k hk
  obtain ⟨_,_,hl,hu,hln,hun⟩ := H k (by omega)
  exact ⟨manuscript_bounds_at hc hC (by omega) hl hu,
    manuscript_bounds_at hc hC (by omega) hln hun⟩

private theorem fullDegree_exponent_bounds {n D : ℕ} (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    MeanExponentBounds (fun s : ℕ ↦ rawFullDegreeMeanGap n D (s+1)) ∧
    MeanExponentBounds (fun s : ℕ ↦ normalizedFullDegreeMeanGap n D (s+1)) := by
  obtain ⟨c,C,L,hc,hC,_,i,_,H⟩ := fullDegree_meanGaps_manuscript hn hD hev
  have est (f : ℕ → ℝ)
      (hf : ∀ k ≥ i, c/(k:ℝ)^32 ≤ f k ∧ f k ≤ C*(1+log (k:ℝ))^L/(k:ℝ)^32) :
      MeanExponentBounds (fun s : ℕ ↦ f (s+1)) := by
    refine ⟨c,C,L,hc,hC,?_⟩
    have he := (eventually_ge_atTop i).mono fun s hs ↦ hf (s+1) (by omega)
    simp only [Nat.cast_add,Nat.cast_one] at he
    refine ⟨he.mono fun _ h ↦ h.1,?_⟩
    filter_upwards [he] with s h
    apply h.2.trans
    have hlog := log_le_log (by positivity : 0 < (s:ℝ)+1) (by linarith : (s:ℝ)+1 ≤ s+2)
    have hlog0 := log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) s] : 1 ≤ (s:ℝ)+1)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith)
      (by unfold orderLog; linarith) L) hC.le
  exact ⟨est _ (fun k hk ↦ (H k hk).1),est _ (fun k hk ↦ (H k hk).2)⟩

private theorem fullDegree_log_limit {f : ℕ → ℝ}
    (H : MeanExponentBounds (fun s : ℕ ↦ f (s+1))) :
    Tendsto (fun k : ℕ ↦ -log (f k)/log (k:ℝ)) atTop (𝓝 32) := by
  apply (tendsto_add_atTop_iff_nat 1).1
  simpa only [Nat.cast_add,Nat.cast_one] using mean_log_limit H

/-- The logarithmic exponent in full certificate degree equals 32 for both means. -/
theorem fullDegree_meanGaps_logExponent {n D : ℕ} (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    Tendsto (fun k : ℕ ↦ -log (rawFullDegreeMeanGap n D k)/log (k:ℝ)) atTop (𝓝 32) ∧
    Tendsto (fun k : ℕ ↦ -log (normalizedFullDegreeMeanGap n D k)/log (k:ℝ)) atTop (𝓝 32) := by
  obtain ⟨hr,hz⟩ := fullDegree_exponent_bounds hn hD hev
  exact ⟨fullDegree_log_limit hr,fullDegree_log_limit hz⟩

private theorem fullDegree_bigO_iff {f : ℕ → ℝ} {p : ℝ} :
    f =O[atTop] (fun k : ℕ ↦ (k:ℝ)^(-p)) ↔
      (fun s : ℕ ↦ f (s+1)) =O[atTop] (fun s : ℕ ↦ ((s:ℝ)+1)^(-p)) := by
  constructor
  · intro h
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using h.comp_tendsto (tendsto_add_atTop_nat 1)
  · intro h
    obtain ⟨C,_,hC⟩ := h.exists_pos
    apply IsBigO.of_bound C
    obtain ⟨j,hj⟩ := eventually_atTop.mp hC.bound
    apply eventually_atTop.mpr
    refine ⟨j+1,?_⟩
    rintro (_|k) hk
    · omega
    · simpa only [Nat.cast_succ] using hj k (by omega)

private theorem fullDegree_supremum {f : ℕ → ℝ} (H : MeanExponentBounds (fun s : ℕ ↦ f (s+1))) :
    sSup {p : ℝ | f =O[atTop] (fun k : ℕ ↦ (k:ℝ)^(-p))} = 32 := by
  have he : {p : ℝ | f =O[atTop] (fun k : ℕ ↦ (k:ℝ)^(-p))} =
      {p : ℝ | (fun s : ℕ ↦ f (s+1)) =O[atTop] (fun s : ℕ ↦ ((s:ℝ)+1)^(-p))} :=
    Set.ext fun _ ↦ fullDegree_bigO_iff
  rw [he]
  exact mean_supremum H

/-- Supremum of all decay exponents in the manuscript's degree convention. -/
theorem fullDegree_meanGaps_supremumExponent {n D : ℕ}
    (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    sSup {p : ℝ | rawFullDegreeMeanGap n D =O[atTop] (fun k : ℕ ↦ (k:ℝ)^(-p))} = 32 ∧
    sSup {p : ℝ | normalizedFullDegreeMeanGap n D =O[atTop] (fun k : ℕ ↦ (k:ℝ)^(-p))} = 32 := by
  obtain ⟨hr,hz⟩ := fullDegree_exponent_bounds hn hD hev
  exact ⟨fullDegree_supremum hr,fullDegree_supremum hz⟩

private theorem mean_above {f : ℕ → ℝ} (H : MeanExponentBounds f) {p : ℝ} (hp : 32 < p) :
    ¬ f =O[atTop] (fun s : ℕ ↦ ((s:ℝ)+1)^(-p)) := by
  obtain ⟨c,C,L,hc,_,hl,_⟩ := H
  exact not_isBigO_of_above_exponent (a:=32) hc hl hp

theorem fullDegree_meanGaps_isBigO_of_lt_thirtyTwo {n D : ℕ}
    (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) {p : ℝ} (hp : p < 32) :
    rawFullDegreeMeanGap n D =O[atTop] (fun k : ℕ ↦ (k:ℝ)^(-p)) ∧
    normalizedFullDegreeMeanGap n D =O[atTop] (fun k : ℕ ↦ (k:ℝ)^(-p)) := by
  obtain ⟨hr,hz⟩ := fullDegree_exponent_bounds hn hD hev
  exact ⟨fullDegree_bigO_iff.2 (mean_below hr hp),fullDegree_bigO_iff.2 (mean_below hz hp)⟩

theorem fullDegree_meanGaps_not_isBigO_of_thirtyTwo_lt {n D : ℕ}
    (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) {p : ℝ} (hp : 32 < p) :
    (¬ rawFullDegreeMeanGap n D =O[atTop] (fun k : ℕ ↦ (k:ℝ)^(-p))) ∧
    (¬ normalizedFullDegreeMeanGap n D =O[atTop] (fun k : ℕ ↦ (k:ℝ)^(-p))) := by
  obtain ⟨hr,hz⟩ := fullDegree_exponent_bounds hn hD hev
  exact ⟨fun h ↦ mean_above hr hp (fullDegree_bigO_iff.1 h),
    fun h ↦ mean_above hz hp (fullDegree_bigO_iff.1 h)⟩

end OptimalConvergenceRates.AverageCase.OptimalBounds
