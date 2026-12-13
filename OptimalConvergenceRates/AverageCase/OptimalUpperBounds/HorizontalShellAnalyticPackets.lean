import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellDisk
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellRootSeparation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellQuarticVariation

/-! # Conjugate quadratic packets of the actual nonnegative horizontal section -/

noncomputable section

open Set Metric Filter
open scoped ComplexConjugate ComplexOrder Topology

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- After removing a linear factor, its conjugate is still a zero. A real root
contributes a second factor at the same point by nonnegativity on the diameter. -/
private theorem conjugate_zero_after_linear {f q : ℂ → ℂ} {a : ℂ} {R : ℝ}
    (ha : a ∈ ball 0 R) (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hq : AnalyticOnNhd ℂ q (ball 0 R)) (hn : NonnegativeDiameter f R)
    (he : ∀ z ∈ ball 0 R, f z = (z-a)*q z) : q (conj a) = 0 := by
  have hc : conj a ∈ ball 0 R := by simpa [mem_ball_zero_iff] using ha
  have hfa : f a = 0 := by simp [he a ha]
  by_cases heq : conj a = a
  · have hr := Complex.conj_eq_iff_re.mp heq
    have H := deriv_zero_on_diameter (x := a.re) (hr ▸ ha) (hr ▸ hf a ha) hn (hr ▸ hfa)
    rw [hr] at H
    have hloc : f =ᶠ[𝓝 a] fun z ↦ (z-a)*q z := by
      filter_upwards [isOpen_ball.mem_nhds ha] with z hz using he z hz
    have hd := ((hasDerivAt_id a).sub_const a).mul (hq a ha).differentiableAt.hasDerivAt
    have hd' : deriv (fun z : ℂ ↦ (z-a)*q z) a = q a := by
      change deriv ((fun z : ℂ ↦ id z-a)*q) a = q a
      simpa only [id_eq, one_mul, sub_self, zero_mul, add_zero] using hd.deriv
    rw [hloc.deriv_eq,hd'] at H
    simpa [heq] using H
  · have H := diskReflect_eq (pos_of_mem_ball ha) hf hn hc
    change conj (f (conj (conj a))) = f (conj a) at H
    rw [Complex.conj_conj,hfa,map_zero,he _ hc] at H
    exact (mul_eq_zero.mp H.symm).resolve_left (sub_ne_zero.mpr heq)

private theorem nonnegative_after_pair {f q : ℂ → ℂ} {a : ℂ} {R : ℝ}
    (hq : AnalyticOnNhd ℂ q (ball 0 R)) (hn : NonnegativeDiameter f R)
    (he : ∀ z ∈ ball 0 R, f z = (z-a)*(z-conj a)*q z) : NonnegativeDiameter q R := by
  intro x hx
  have hcont : Tendsto (fun t : ℝ ↦ q t) (𝓝[≠] x) (𝓝 (q x)) :=
    (((hq _ hx).continuousAt.comp Complex.continuous_ofReal.continuousAt).tendsto).mono_left
      nhdsWithin_le_nhds
  apply ge_of_tendsto hcont
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] x, t ≠ a.re := by
    by_cases h : x = a.re
    · rw [← h]
      exact self_mem_nhdsWithin
    · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h)
  have hv : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ ball 0 R :=
    (Complex.continuous_ofReal.tendsto x) (isOpen_ball.mem_nhds hx)
  filter_upwards [hne,mem_nhdsWithin_of_mem_nhds hv] with t hne' ht
  have hpos : 0 < ‖(t : ℂ)-a‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
    (fun h ↦ hne' (congrArg Complex.re h))))
  have heq : (t : ℂ)-conj a = conj ((t : ℂ)-a) := by simp
  have he' := he t ht
  rw [heq,Complex.mul_conj',← Complex.ofReal_pow] at he'
  have H := Complex.nonneg_iff.mp (hn t ht)
  rw [he'] at H
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,add_zero] at H
  exact Complex.nonneg_iff.mpr ⟨nonneg_of_mul_nonneg_right H.1 hpos,
    ((mul_eq_zero.mp H.2.symm).resolve_left hpos.ne').symm⟩

private theorem next_pair_conjugate {f u : ℂ → ℂ} {a b c : ℂ} {R : ℝ}
    (hb : b ∈ ball 0 R) (hu : AnalyticOnNhd ℂ u (ball 0 R))
    (hunit : ∀ z ∈ ball 0 R, u z ≠ 0) (hn : NonnegativeDiameter f R)
    (he : ∀ z ∈ ball 0 R, f z = (z-a)*(z-conj a)*(u z*(z-b)*(z-c))) : conj b = c := by
  let q (z : ℂ) := u z*(z-b)*(z-c)
  have hq : AnalyticOnNhd ℂ q (ball 0 R) := fun z hz ↦
    ((hu z hz).mul (by fun_prop)).mul (by fun_prop)
  have hq' : AnalyticOnNhd ℂ (fun z ↦ u z*(z-c)) (ball 0 R) :=
    fun z hz ↦ (hu z hz).mul (by fun_prop)
  have H := conjugate_zero_after_linear (a := b) hb hq hq' (nonnegative_after_pair hq hn he)
    (fun z _ ↦ by dsimp [q]; ring)
  have hcb : conj b ∈ ball 0 R := by simpa [mem_ball_zero_iff] using hb
  exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (hunit _ hcb))

/-- The four prepared roots of a nonnegative analytic section form two conjugate
quadratics with multiplicity. The unit is allowed to be any nonvanishing analytic function. -/
theorem horizontal_conjugate_quadratic_pairs {f u : ℂ → ℂ} {r : Fin 4 → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hu : AnalyticOnNhd ℂ u (ball 0 R))
    (hunit : ∀ z ∈ ball 0 R, u z ≠ 0) (hn : NonnegativeDiameter f R)
    (hr : ∀ i, r i ∈ ball 0 R) (he : ∀ z ∈ ball 0 R, f z = u z * ∏ i, (z-r i)) :
    ∃ a b : ℂ, 0 ≤ a.im ∧ 0 ≤ b.im ∧
      ∀ z : ℂ, (∏ i, (z-r i)) = (z-a)*(z-conj a)*(z-b)*(z-conj b) := by
  have regroup (a b : ℂ) (h : ∀ z : ℂ, (∏ i, (z-r i)) = (z-a)*(z-conj a)*(z-b)*(z-conj b)) :
      ∃ s t : ℂ, 0 ≤ s.im ∧ 0 ≤ t.im ∧
        ∀ z : ℂ, (∏ i, (z-r i)) = (z-s)*(z-conj s)*(z-t)*(z-conj t) := by
    have chooseUpper (k : ℂ) : ∃ t : ℂ, 0 ≤ t.im ∧
        ∀ z : ℂ, (z-k)*(z-conj k) = (z-t)*(z-conj t) := by
      by_cases hk : 0 ≤ k.im
      · exact ⟨k,hk,fun _ ↦ rfl⟩
      · exact ⟨conj k,by simp [Complex.conj_im]; linarith,fun z ↦ by simp [mul_comm]⟩
    obtain ⟨s,hs,hs'⟩ := chooseUpper a
    obtain ⟨t,ht,ht'⟩ := chooseUpper b
    refine ⟨s,t,hs,ht,fun z ↦ ?_⟩
    rw [h z,mul_assoc ((z-a)*(z-conj a)),hs' z,ht' z,mul_assoc ((z-s)*(z-conj s))]
  have he' (z : ℂ) (hz : z ∈ ball 0 R) :
      f z = (z-r 0)*(u z*(z-r 1)*(z-r 2)*(z-r 3)) := by
    rw [he z hz,Fin.prod_univ_four]; ring
  have hq : AnalyticOnNhd ℂ (fun z ↦ u z*(z-r 1)*(z-r 2)*(z-r 3)) (ball 0 R) :=
    fun z hz ↦ (((hu z hz).mul (by fun_prop)).mul (by fun_prop)).mul (by fun_prop)
  have h₀ := conjugate_zero_after_linear (hr 0) hf hq hn he'
  have hc : conj (r 0) ∈ ball 0 R := by simpa [mem_ball_zero_iff] using hr 0
  simp only [mul_eq_zero, sub_eq_zero, hunit _ hc, false_or] at h₀
  rcases h₀ with (h₁ | h₂) | h₃
  · have H := next_pair_conjugate (a := r 0) (c := r 3) (hr 2) hu hunit hn (by
      intro z hz; rw [he' z hz,h₁]; ring)
    apply regroup (r 0) (r 2)
    intro z; rw [Fin.prod_univ_four,h₁,H]
  · have H := next_pair_conjugate (a := r 0) (c := r 3) (hr 1) hu hunit hn (by
      intro z hz; rw [he' z hz,h₂]; ring)
    apply regroup (r 0) (r 1)
    intro z; rw [Fin.prod_univ_four,h₂,H]; ring
  · have H := next_pair_conjugate (a := r 0) (c := r 2) (hr 1) hu hunit hn (by
      intro z hz; rw [he' z hz,h₃]; ring)
    apply regroup (r 0) (r 1)
    intro z; rw [Fin.prod_univ_four,h₃,H]; ring


/-- A real quadratic packet of a nonnegative analytic section completes to a square
with nonnegative remainder. Any negative remainder would create a simple real zero,
since the other analytic factors do not vanish on its roots. -/
theorem horizontal_real_packet_remainder {f v : ℂ → ℂ} {b c R : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hn : NonnegativeDiameter f R)
    (hv : AnalyticOnNhd ℂ v (ball 0 R))
    (hroot : ∀ t : ℝ, t^2+b*t+c = 0 → (t:ℂ) ∈ ball 0 R ∧ v t ≠ 0)
    (he : ∀ z ∈ ball 0 R, f z = v z*(z^2+(b:ℂ)*z+(c:ℂ))) :
    0 ≤ c-(b/2)^2 := by
  by_contra! h
  let s := Real.sqrt ((b/2)^2-c)
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hsq : s^2 = (b/2)^2-c := Real.sq_sqrt (by linarith)
  let t := -(b/2)+s
  have ht : t^2+b*t+c = 0 := by dsimp [t]; nlinarith only [hsq]
  obtain ⟨hm,hv₀⟩ := hroot t ht
  have htc : (t:ℂ)^2+(b:ℂ)*t+(c:ℂ) = 0 := by exact_mod_cast ht
  have hz : f t = 0 := by rw [he _ hm,htc,mul_zero]
  have hzero := deriv_zero_on_diameter hm (hf _ hm) hn hz
  have hd : HasDerivAt (fun z : ℂ ↦ z^2+(b:ℂ)*z+(c:ℂ)) (2*t+b) (t:ℂ) := by
    convert (((hasDerivAt_pow 2 (t:ℂ)).add ((hasDerivAt_id (t:ℂ)).const_mul (b:ℂ))).add_const (c:ℂ)) using 1 <;> simp
  have H := (hv _ hm).differentiableAt.hasDerivAt.mul hd
  have hevt : f =ᶠ[𝓝 (t:ℂ)] fun z ↦ v z*(z^2+(b:ℂ)*z+(c:ℂ)) := by
    filter_upwards [isOpen_ball.mem_nhds hm] with z hzb using he z hzb
  have H' := (H.congr_of_eventuallyEq hevt).deriv
  simp only [hzero,htc,mul_zero,zero_add] at H'
  have H'' := (mul_eq_zero.mp H'.symm).resolve_left hv₀
  have hr : 2*t+b = 0 := by exact_mod_cast H''
  dsimp only [t] at hr; linarith


/-- The nonnegative horizontal slice has two conjugate root pairs in the half disk. -/
theorem horizontal_monic_conjugates {a : Fin 4 → ℂ} (ha : ∀ i, ‖a i‖ ≤ 1/64)
    (hn : NonnegativeDiameter (horizontalMonicValue a) (3/4)) :
    ∃ p q : ℂ, 0 ≤ p.im ∧ 0 ≤ q.im ∧ ‖p‖ ≤ 1/2 ∧ ‖q‖ ≤ 1/2 ∧
      ∀ z, horizontalMonicValue a z = (z-p)*(z-conj p)*(z-q)*(z-conj q) := by
  obtain ⟨r,hpoly⟩ := horizontal_quartic_roots (fun i ↦ a (Fin.ofNat 4 i))
  have hr (z : ℂ) : horizontalMonicValue a z = ∏ i, (z-r i) := by
    rw [← hpoly]
    change horizontalMonicValue a z = z^4+(a 0+z*a 1+z^2*a 2+z^3*a 3)
    unfold horizontalMonicValue
    ring
  have H (i : Fin 4) : r i ∈ ball (0:ℂ) (3/4) := mem_ball_zero_iff.mpr
    ((horizontal_monic_root_norm ha ((hr _).trans
      (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)))).trans_lt (by norm_num))
  have an : AnalyticOnNhd ℂ (horizontalMonicValue a) (ball 0 (3/4)) := by
    intro x _
    unfold horizontalMonicValue
    fun_prop
  obtain ⟨p,q,hp,hq,he⟩ := horizontal_conjugate_quadratic_pairs
    (u := fun _ ↦ 1) an analyticOnNhd_const (fun _ _ ↦ one_ne_zero) hn H
    (fun z _ ↦ by simpa using hr z)
  have he' (z : ℂ) := (hr z).trans (he z)
  exact ⟨p,q,hp,hq,horizontal_monic_root_norm ha (by simp [he']),
    horizontal_monic_root_norm ha (by simp [he']),he'⟩


/-- Both quadratic remainders of a real separated packet are nonnegative for the
actual prepared monic quartic. Its half-disk root bound supplies the horizontal domain. -/
theorem horizontal_monic_packet_remainders {a : Fin 4 → ℂ} (ha : ∀ i, ‖a i‖ ≤ 1/64)
    (hn : NonnegativeDiameter (horizontalMonicValue a) (3/4)) {b c e f : ℝ}
    (he : ∀ z : ℂ, horizontalMonicValue a z =
      (z^2+(b:ℂ)*z+c)*(z^2+(e:ℂ)*z+f))
    (hd : ∀ z : ℂ, z^2+(b:ℂ)*z+c = 0 → z^2+(e:ℂ)*z+f ≠ 0) :
    0 ≤ c-(b/2)^2 ∧ 0 ≤ f-(e/2)^2 := by
  have H (b c e f : ℝ) (hid : ∀ z : ℂ, horizontalMonicValue a z =
      (z^2+(b:ℂ)*z+c)*(z^2+(e:ℂ)*z+f))
      (hs : ∀ z : ℂ, z^2+(b:ℂ)*z+c = 0 → z^2+(e:ℂ)*z+f ≠ 0) : 0 ≤ c-(b/2)^2 := by
    apply horizontal_real_packet_remainder (f := horizontalMonicValue a) (v := fun z ↦ z^2+(e:ℂ)*z+f)
      (by intro z hz; unfold horizontalMonicValue; fun_prop) hn (by intro z hz; fun_prop)
    · intro t ht
      have ht' : (t:ℂ)^2+(b:ℂ)*t+c = 0 := by exact_mod_cast ht
      have hh := horizontal_monic_root_norm ha (by rw [hid (t:ℂ),ht',zero_mul])
      exact ⟨mem_ball_zero_iff.mpr (hh.trans_lt (by norm_num)),hs _ ht'⟩
    · intro z hz
      rw [hid z,mul_comm]
  exact ⟨H b c e f he hd,H e f b c (fun z ↦ (he z).trans (mul_comm ..))
    (fun z hz h ↦ hd z h hz)⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
