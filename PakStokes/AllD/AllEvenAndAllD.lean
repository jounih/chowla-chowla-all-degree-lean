module

public import PakStokes.AllD.AllDThetaDTrans
public import PakStokes.AllD.ContourIdentity
import all PakStokes.AllD.ContourIdentity
import all PakStokes.AllD.UniversalThimble
import all PakStokes.AllD.BesicovitchCore
import all PakStokes.AllD.ExtremeRayProjection
import all PakStokes.WaveProducts
import all PakStokes.LaplaceWaveJets
import all PakStokes.PhysicalParity
import all PakStokes.PhysicalAiry
import all PakStokes.AllD.AllDFormalTransfer

/-! Unconditional even-degree theta differential transcendence. For odd degrees,
the half-line contour leaves one explicit endpoint background. Its normalized
Laplace representation suffices for the same conclusion. -/

public section
namespace CubicTheta.AllD
open Complex Set Filter MeasureTheory
open scoped Topology Interval

private theorem sheet_deriv_bound {n : ℕ} (hn : 3 ≤ n) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {z | z.re < 0})
    (hi : ∀ z : ℂ, z.re < 0 → universalPoly n (g z) = z)
    {z : ℂ} (hz : z.re < 0) (hlarge : 2^n + 3*(n : ℝ) ≤ ‖z‖) : ‖deriv g z‖ ≤ 1 := by
  let w := g z
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : ((n-1 : ℕ) : ℝ) = n-1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hw : 2 ≤ ‖w‖ := by
    by_contra! small
    have hb := norm_add_le (w^n-(n : ℂ)*w) ((n-1 : ℕ) : ℂ)
    have hs := norm_sub_le (w^n) ((n : ℂ)*w)
    change ‖universalPoly n w‖ ≤ _ at hb
    rw [show universalPoly n w = z from hi z hz] at hb
    simp only [norm_pow, norm_mul, Complex.norm_natCast, hp] at hb hs
    linarith [pow_le_pow_left₀ (norm_nonneg w) small.le n,
      mul_le_mul_of_nonneg_left small.le (Nat.cast_nonneg (α := ℝ) n)]
  have e := ((hasDerivAt_universalPoly (d := n) (by omega) w).comp z
    (hg z hz).differentiableAt.hasDerivAt)
  have same : (universalPoly n) ∘ g =ᶠ[𝓝 z] id :=
    Filter.mem_of_superset (Complex.continuous_re.continuousAt.eventually (gt_mem_nhds hz))
      (fun y hy ↦ hi y hy)
  have en := congrArg norm ((e.congr_of_eventuallyEq same.symm).unique (hasDerivAt_id z))
  simp only [norm_mul, Complex.norm_natCast, norm_one] at en
  have low := norm_sub_norm_le (w^(n-1)) (1 : ℂ)
  rw [norm_pow,norm_one] at low
  have hpow : ‖w‖ ^ 1 ≤ ‖w‖ ^ (n-1) := pow_le_pow_right₀ (by linarith) (by omega)
  rw [pow_one] at hpow
  have hden : 1 ≤ (n : ℝ) * ‖w^(n-1)-1‖ := one_le_mul_of_one_le_of_one_le hn' (by linarith)
  calc ‖deriv g z‖ = 1 * ‖deriv g z‖ := (one_mul _).symm
       _ ≤ _ := mul_le_mul_of_nonneg_right hden (norm_nonneg _)
       _ = 1 := en

/-- Each inverse sheet can be rotated between the normalized and physical rays. -/
theorem universalPoly_sheet_rotate {n : ℕ} (hn₃ : 3 ≤ n) {A : ℂ} (hA : A.re < 0) {g F : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {z | z.re < 0})
    (hi : ∀ z : ℂ, z.re < 0 → universalPoly n (g z) = z)
    (hF : ∀ w, HasDerivAt F (Complex.exp (-A*universalPoly n w)) w) :
    Tendsto (fun R : ℝ ↦ F (g ((R : ℂ)/A))-F (g (-(R : ℂ)))) atTop (𝓝 0) := by
  have hn : A ≠ 0 := fun h ↦ by simp [h] at hA
  have hA' : A⁻¹.re < 0 := by rw [Complex.inv_re]; exact div_neg_of_neg_of_pos hA (Complex.normSq_pos.mpr hn)
  let a := min 1 (-(A⁻¹.re))
  let b := min (-A.re) 1
  have ha : 0 < a := lt_min zero_lt_one (neg_pos.mpr hA')
  have hb : 0 < b := lt_min (neg_pos.mpr hA) zero_lt_one
  let d := 1+A⁻¹
  have decay : Tendsto (fun R : ℝ ↦ R*‖d‖*Real.exp (-(b*R))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hb)).const_mul (‖d‖/b)
    simpa only [mul_zero] using h.congr (fun R ↦ by dsimp; field_simp)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ decay
  filter_upwards [(tendsto_id.atTop_mul_const ha).eventually (eventually_ge_atTop ((2^n + 3*(n : ℝ)) : ℝ)),
    eventually_gt_atTop (0 : ℝ)] with R hR hpos
  change (2^n + 3*(n : ℝ)) ≤ R*a at hR
  let z (t : ℝ) := (R : ℂ)*(-1+(t : ℂ)*d)
  have hre (t : ℝ) (ht : t ∈ Icc 0 1) :
      (z t).re ≤ -(R*a) ∧ R*b ≤ (A*z t).re := by
    have c₁ := mul_le_mul_of_nonneg_right (min_le_left 1 (-(A⁻¹.re))) (sub_nonneg.mpr ht.2)
    have c₂ := mul_le_mul_of_nonneg_right (min_le_right 1 (-(A⁻¹.re))) ht.1
    have c₃ := mul_le_mul_of_nonneg_right (min_le_left (-A.re) 1) (sub_nonneg.mpr ht.2)
    have c₄ := mul_le_mul_of_nonneg_right (min_le_right (-A.re) 1) ht.1
    have hz : (z t).re = R*(-1+t*(1+A⁻¹.re)) := by simp [z,d,Complex.add_re,Complex.mul_re]
    have hp : A*z t = (R : ℂ)*(-A+(t : ℂ)*(A+1)) := by
      unfold z d; field_simp
    rw [hz,hp,Complex.re_ofReal_mul,Complex.add_re,Complex.neg_re,Complex.re_ofReal_mul,Complex.add_re,Complex.one_re]
    constructor
    · rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by dsimp [a]; linarith) hpos.le
    · exact mul_le_mul_of_nonneg_left (by dsimp [b]; linarith) hpos.le
  have dz (t : ℝ) : HasDerivAt z ((R : ℂ)*d) t := by
    simpa [z] using (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const d).const_add (-1)).const_mul (R : ℂ)
  have left (t : ℝ) (ht : t ∈ Icc 0 1) : (z t).re < 0 := by linarith [(hre t ht).1, mul_pos hpos ha]
  have est := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := (F ∘ g) ∘ z) (C := R*‖d‖*Real.exp (-(b*R)))
    (fun t ht ↦ (((hF (g (z t))).comp (z t) (hg _ (left t ht)).differentiableAt.hasDerivAt).scomp t
      (dz t)).hasDerivWithinAt) (by
      intro t h
      have ht := Ico_subset_Icc_self h
      have hl := left t ht
      have hsize : (2^n + 3*(n : ℝ)) ≤ ‖z t‖ := by
        have := Complex.re_le_norm (-(z t)); simp only [Complex.neg_re,norm_neg] at this
        linarith [(hre t ht).1]
      have small := sheet_deriv_bound hn₃ hg hi hl hsize
      simp only [smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos,
        hi _ hl,Complex.norm_exp,neg_mul,Complex.neg_re]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (mul_le_of_le_one_right (Real.exp_pos _).le small).trans
      exact Real.exp_le_exp.mpr (by linarith [(hre t ht).2]))
  simpa [z,d,div_eq_mul_inv] using est

set_option backward.isDefEq.respectTransparency false in
theorem even_primitive_reflection {d : ℕ} (he : Even d) {a ω : ℝ} {F : ℂ → ℂ}
    (hF : ∀ z, HasDerivAt F (Complex.exp (-(a : ℂ)*z^d + (ω : ℂ)*I*z)) z) (z w : ℂ) :
    F (-star w) - F (-star z) = star (F z - F w) := by
  have refl (v : ℂ) : F (-star v)+star (F v) = F 0+star (F 0) := by
    let H (t : ℝ) := F (-((t : ℂ)*star v))+star (F ((t : ℂ)*v))
    have dH (t : ℝ) : HasDerivAt H 0 t := by
      have dr := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v
      have dl := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (star v)).neg
      have hh := ((hF _).scomp t dl).add ((hF _).scomp t dr).star
      convert hh using 1
      · rfl
      · simp [Pi.neg_apply,smul_eq_mul,← Complex.exp_conj,he.neg_pow]
    have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H) (a := 0) (b := 1)
      (fun t _ ↦ dH t) (intervalIntegrable_const (c := (0 : ℂ)))
    simpa [H,sub_eq_zero] using eqn.symm
  rw [star_sub]
  linear_combination refl w - refl z

theorem fourier_mode_scale {d : ℕ} (hd : 3 ≤ d) (p : ℝ) (n : ℕ+) :
    let s := (n : ℝ) ^ ((d : ℝ)/(d-1 : ℕ))
    (∫ x : ℝ, Complex.exp (-((1/p^(d-1) : ℝ) : ℂ)*(x : ℂ)^d +
      ((2*Real.pi*(n : ℝ) : ℝ) : ℂ)*I*x)) =
      (n : ℝ)⁻¹ • ∫ y : ℝ, Complex.exp (-((1/(s*p)^(d-1) : ℝ) : ℂ)*(y : ℂ)^d +
        ((2*Real.pi : ℝ) : ℂ)*I*y) := by
  intro s
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.property
  have hs : s^(d-1) = (n : ℝ)^d := by
    unfold s
    rw [← Real.rpow_mul_natCast hn.le, div_mul_cancel₀ _ (by exact_mod_cast (show d-1 ≠ 0 by omega)), Real.rpow_natCast]
  let f (y : ℝ) := Complex.exp (-((1/(s*p)^(d-1) : ℝ) : ℂ)*(y : ℂ)^d + ((2*Real.pi : ℝ) : ℂ)*I*y)
  have h := Measure.integral_comp_mul_left f (n : ℝ)
  rw [abs_of_pos (inv_pos.mpr hn)] at h
  rw [← h]
  apply integral_congr_ae
  apply ae_of_all; intro x
  unfold f
  rw [mul_pow,hs]
  push_cast
  congr 1
  rw [mul_pow]
  have hnC : ((n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast at hnC
  field_simp


open scoped FourierTransform
private noncomputable def evenProfile (d : ℕ) (a x : ℝ) : ℂ := Real.exp (-a*x^d)

private theorem abs_moment {d : ℕ} (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun x : ℝ ↦ |x|^k * Real.exp (-a*|x|^d)) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  apply Integrable.of_integral_ne_zero
  change (∫ x : ℝ, (fun y : ℝ ↦ y^k*Real.exp (-a*y^d)) |x|) ≠ 0
  rw [integral_comp_abs (f := fun y : ℝ ↦ y^k*Real.exp (-a*y^d))]
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := (d : ℝ)) (q := k) (by exact_mod_cast (show 0 < d by omega))
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1 : ℝ) < (k : ℝ)) ha
  simp only [Real.rpow_natCast] at h
  rw [h]
  have := Real.Gamma_pos_of_pos (show 0 < ((k : ℝ)+1)/d by positivity)
  positivity

private theorem even_moment {d : ℕ} (hd : 3 ≤ d) (he : Even d) {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x^k * Real.exp (-a*x^d)) := by
  have h := abs_moment hd ha k
  apply h.mono' (by fun_prop)
  exact ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs,he.pow_abs,abs_of_pos (Real.exp_pos _)]

private theorem evenProfile_decay {d : ℕ} (hd : 3 ≤ d) (he : Even d) {a : ℝ} (ha : 0 < a) :
    Asymptotics.IsBigO (cocompact ℝ) (evenProfile d a) (fun x : ℝ ↦ |x| ^ (-(2 : ℝ))) := by
  apply Physical.decay_of_bound (C := 2+1/a)
  intro x
  simp only [evenProfile,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-a*x^d) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha.le (he.pow_nonneg x)])
  by_cases hx : x^2 ≤ 1
  · nlinarith [mul_le_mul_of_nonneg_right hx (Real.exp_pos (-a*x^d)).le,one_div_pos.mpr ha]
  · have h₁ : x^2 ≤ x^d := by
      rw [← he.pow_abs, ← (show Even 2 by decide).pow_abs]
      apply pow_le_pow_right₀ _ (by omega)
      by_contra! h
      exact hx (by nlinarith [sq_abs x, mul_self_le_mul_self (abs_nonneg x) h.le])
    have h₂ : x^2*Real.exp (-a*x^d) ≤ 1/a := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) ha]
      nlinarith [mul_le_mul_of_nonneg_left h₁ ha.le, Real.add_one_le_exp (a*x^d)]
    linarith

private theorem evenProfile_fourier_decay {d : ℕ} (hd : 3 ≤ d) (he : Even d) {a : ℝ} (ha : 0 < a) :
    Asymptotics.IsBigO (cocompact ℝ) (𝓕 (evenProfile d a)) (fun x : ℝ ↦ |x| ^ (-(2 : ℝ))) := by
  let f (x : ℝ) := Real.exp (-a*x^d)
  let c := -a*(d : ℝ)
  have df (x : ℝ) : HasDerivAt f (c*x^(d-1)*f x) x := by
    convert ((hasDerivAt_pow d x).const_mul (-a)).exp using 1
    dsimp [c,f]; ring
  have ddf (x : ℝ) : HasDerivAt (fun y ↦ c*y^(d-1)*f y)
      ((c^2*x^((d-1)+(d-1)) + c*((d-1 : ℕ) : ℝ)*x^(d-1-1))*f x) x := by
    convert ((hasDerivAt_pow (d-1) x).const_mul c).mul (df x) using 1
    rw [pow_add]; ring
  have d1 : deriv (evenProfile d a) = fun x ↦ ((c*x^(d-1)*f x : ℝ) : ℂ) :=
    funext fun x ↦ (df x).ofReal_comp.deriv
  apply Physical.decay_of_bound
  apply Real.one_add_sq_mul_norm_fourier_le
  · exact Complex.ofRealCLM.contDiff.comp (by dsimp [f]; fun_prop : ContDiff ℝ 2 f)
  · intro k hk
    interval_cases k
    · rw [iteratedDeriv_zero]
      apply ((even_moment hd he ha 0).ofReal (𝕜 := ℂ)).congr
      exact ae_of_all _ fun x ↦ by simp [evenProfile]
    · rw [iteratedDeriv_one,d1]
      simpa [f,mul_assoc] using ((even_moment hd he ha (d-1)).const_mul c).ofReal (𝕜 := ℂ)
    · rw [iteratedDeriv_succ,iteratedDeriv_one,d1]
      have h := (((even_moment hd he ha ((d-1)+(d-1))).const_mul (c^2)).add
        ((even_moment hd he ha (d-1-1)).const_mul (c*((d-1 : ℕ) : ℝ)))).ofReal (𝕜 := ℂ)
      apply h.congr
      apply ae_of_all
      intro x
      rw [(ddf x).ofReal_comp.deriv]
      simp [f,add_mul,mul_assoc]

private theorem evenProfile_fourier (d : ℕ) (a w : ℝ) :
    𝓕 (evenProfile d a) w =
      ∫ x : ℝ, Complex.exp (-(a : ℂ)*(x : ℂ)^d + ((-2*Real.pi*w : ℝ) : ℂ)*I*x) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  apply ae_of_all; intro x
  simp only [evenProfile,Complex.ofReal_exp,smul_eq_mul,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The regularized even-degree theta series is exactly the sum of the nonzero
whole-line Fourier modes, with one representative per frequency pair. -/
theorem even_regular_fourier {d : ℕ} (hd : 3 ≤ d) (he : Even d) {p : ℝ} (hp : 0 < p) :
    regularThetaD d p = ∑' n : ℕ+, ∫ x : ℝ, Complex.exp
      (-((1/p^(d-1) : ℝ) : ℂ)*(x : ℂ)^d + ((2*Real.pi*(n : ℝ) : ℝ) : ℂ)*I*x) := by
  let a := 1/p^(d-1)
  have ha : 0 < a := by unfold a; positivity
  let f := evenProfile d a
  have hf : Continuous f := by unfold f evenProfile; fun_prop
  have h₁ := evenProfile_decay hd he ha
  have h₂ := evenProfile_fourier_decay hd he ha
  have hsum (g : ℝ → ℂ) (h : Asymptotics.IsBigO (cocompact ℝ) g (fun x : ℝ ↦ |x| ^ (-(2 : ℝ)))) :
      Summable (fun n : ℤ ↦ g n) := summable_of_isBigO
    (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2)) (h.comp_tendsto Int.tendsto_coe_cofinite)
  have hpoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay hf (by norm_num : (1:ℝ)<2) h₁ h₂ 0
  simp only [zero_add,QuotientAddGroup.mk_zero,fourier_eval_zero,mul_one] at hpoisson
  have evenF (w : ℝ) : 𝓕 f (-w) = 𝓕 f w := by
    rw [evenProfile_fourier,evenProfile_fourier,← integral_neg_eq_self]
    apply integral_congr_ae
    apply ae_of_all; intro x; simp [he.neg_pow]
  have ep : (fun n : ℤ ↦ f n).Even := by intro n; simp [f,evenProfile,he.neg_pow]
  have ef : (fun n : ℤ ↦ 𝓕 f n).Even := fun n ↦ by simpa only [Int.cast_neg] using evenF n
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat ep (hsum f h₁),
      tsum_int_eq_zero_add_two_mul_tsum_pnat ef (hsum _ h₂)] at hpoisson
  have hnat := tsum_zero_pnat_eq_tsum_nat (summable_int_iff_summable_nat_and_neg.mp (hsum f h₁)).1
  have hz : 𝓕 f 0 = 2*(((a ^ (-(1:ℝ)/d) * Real.Gamma (1+1/d) : ℝ) : ℂ)) := by
    rw [evenProfile_fourier]
    simp only [mul_zero,Complex.ofReal_zero,zero_mul,add_zero]
    have hg := _root_.integral_exp_neg_mul_rpow (p := (d : ℝ)) (by exact_mod_cast (show 0 < d by omega)) ha
    simp only [Real.rpow_natCast] at hg
    have hh := integral_comp_abs (f := fun x : ℝ ↦ Real.exp (-a*x^d))
    simp only [he.pow_abs, hg, add_comm (1/d : ℝ) 1] at hh
    have hc := congrArg (fun y : ℝ ↦ (y : ℂ)) hh
    rw [← integral_complex_ofReal] at hc
    simpa only [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_add, two_mul] using hc
  have hm (n : ℕ+) : 𝓕 f ((n : ℕ) : ℝ) = ∫ x : ℝ, Complex.exp
      (-(a : ℂ)*(x : ℂ)^d + ((2*Real.pi*(n : ℝ) : ℝ) : ℂ)*I*x) := by
    rw [← evenF,evenProfile_fourier]; simp
  simp only [Int.cast_natCast,Int.cast_zero,Nat.cast_zero,hz,hm,two_nsmul] at hnat hpoisson
  have hf0 : f 0 = 1 := by simp [f,evenProfile, show d ≠ 0 by omega]
  rw [hf0] at hnat hpoisson
  change (∑' n : ℕ, f n) - (1/2+_) = _
  rw [← hnat]
  norm_num [a] at hpoisson ⊢
  linear_combination hpoisson/2

/-- Only two global inverse sheets can approach the double root 1 from the
left half-plane, even when different approach rays are used. -/
theorem incident_sheet_labels {d : ℕ} (hd : 3 ≤ d) :
    ∃ G J : ℂ → ℂ, ∀ (f : ℂ → ℂ) (u : ℂ), u.re < 0 →
      ContinuousOn f {z | z.re < 0} → (∀ z : ℂ, z.re < 0 → universalPoly d (f z) = z) →
      Tendsto (fun r : ℝ ↦ f ((r : ℂ)*u)) (𝓝[>] 0) (𝓝 1) →
      EqOn f G {z | z.re < 0} ∨ EqOn f J {z | z.re < 0} := by
  obtain ⟨v,hv,h0,dv,hchart⟩ := universalPoly_square_chart hd
  obtain ⟨ε,hε,ball⟩ := Metric.mem_nhds_iff.mp (hchart.and hv.eventually_analyticAt)
  let S := Metric.ball (0 : ℂ) ε ∩ {z : ℂ | z.re < z.im} ∩ {z : ℂ | -z.re < z.im}
  have hconv : Convex ℝ S := by
    apply Convex.inter (Convex.inter (convex_ball _ _) _) _
    · intro x hx y hy a b ha hb hab
      change x.re < x.im at hx
      change y.re < y.im at hy
      change (a • x + b • y).re < (a • x + b • y).im
      simp only [Complex.add_re,Complex.add_im,Complex.real_smul,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
      rcases lt_or_eq_of_le ha with hap | hap
      · nlinarith [mul_pos hap (sub_pos.mpr hx),mul_nonneg hb (sub_nonneg.mpr hy.le)]
      · subst a; simp_all
    · intro x hx y hy a b ha hb hab
      change -x.re < x.im at hx
      change -y.re < y.im at hy
      change -(a • x + b • y).re < (a • x + b • y).im
      simp only [Complex.add_re,Complex.add_im,Complex.real_smul,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
      rcases lt_or_eq_of_le ha with hap | hap
      · nlinarith [mul_pos hap (by linarith : 0 < x.im+x.re),mul_nonneg hb (by linarith : 0 ≤ y.im+y.re)]
      · subst a; simp_all
  let : PreconnectedSpace S := Subtype.preconnectedSpace hconv.isPreconnected
  let a : S := ⟨(ε/2 : ℝ)*I, by
    simp [S,Metric.mem_ball,Real.norm_eq_abs,abs_of_pos hε,hε]⟩
  have make (sign : Bool) :
      ∃ g : ℂ → ℂ, ContinuousOn g {z | z.re < 0} ∧
        (∀ z : ℂ, z.re < 0 → universalPoly d (g z) = z) ∧
        ∀ q ∈ S, g (q^2) = v (if sign then q else -q) := by
    let y (s : S) := if sign then s.val else -s.val
    have cy : Continuous y := by unfold y; split <;> fun_prop
    have small (s : S) : y s ∈ Metric.ball 0 ε := by
      have h := s.property.1.1
      cases sign <;> simpa [y,Metric.mem_ball] using h
    have phase (s : S) : universalPoly d (v (y s)) = s.val^2 := by
      rw [(ball (small s)).1]
      cases sign <;> simp [y]
    have left (s : S) : (s.val^2).re < 0 := by
      have h₁ : s.val.re < s.val.im := s.property.1.2
      have h₂ : -s.val.re < s.val.im := s.property.2
      rw [pow_two,Complex.mul_re]
      nlinarith [mul_pos (sub_pos.mpr h₁) (by linarith : 0 < s.val.im+s.val.re)]
    have cv : Continuous (fun s : S ↦ v (y s)) := continuous_iff_continuousAt.mpr
      fun s ↦ (ball (small s)).2.continuousAt.comp cy.continuousAt
    obtain ⟨g,hg,hi,_,matchg⟩ := universalPoly_continue_path hd _ cv a (fun s ↦ (phase s) ▸ left s)
    exact ⟨g,hg.continuousOn,hi,fun q hq ↦ (phase ⟨q,hq⟩) ▸ matchg ⟨q,hq⟩⟩
  obtain ⟨G,cG,iG,eG⟩ := make true
  obtain ⟨J,cJ,iJ,eJ⟩ := make false
  refine ⟨G,J,fun f u hu cf hi hf ↦ ?_⟩
  let inv := hv.hasStrictDerivAt.localInverse _ _ _ dv
  have at0 : inv (v 0) = 0 := HasStrictFDerivAt.localInverse_apply_image ..
  have to0 : Tendsto inv (𝓝 1) (𝓝 0) := by
    have h : Tendsto inv (𝓝 (v 0)) (𝓝 (inv (v 0))) := (hv.analyticAt_localInverse dv).continuousAt
    rwa [at0,h0] at h
  have back := hv.hasStrictDerivAt.eventually_right_inverse dv
  rw [h0] at back
  have near := (to0.comp hf).eventually (Metric.ball_mem_nhds _ hε)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, small, eqn⟩ := (pos.and (near.and (hf.eventually back))).exists
  let z := (t : ℂ)*u
  let q := inv (f z)
  have hz : z.re < 0 := by rw [show z = (t : ℂ)*u from rfl,Complex.re_ofReal_mul]; exact mul_neg_of_pos_of_neg ht hu
  have eqv : v q = f z := eqn
  have eqp : q^2 = z := (ball small).1.symm.trans (eqv ▸ hi z hz)
  have sq := hz
  rw [← eqp,pow_two,Complex.mul_re] at sq
  rcases le_or_gt 0 q.im with s | s
  · have hq : q ∈ S := by
      refine ⟨⟨small, ?_⟩, ?_⟩ <;> change _ < q.im <;> nlinarith [sq_nonneg (q.re-q.im),sq_nonneg (q.re+q.im)]
    left
    apply sheet_unique hd cf cG hi iG hz
    simpa [eqp,eqv] using (eG q hq).symm
  · have hq : -q ∈ S := by
      refine ⟨⟨by simpa [Metric.mem_ball] using small, ?_⟩, ?_⟩ <;>
        simp only [Set.mem_ofPred_eq,Complex.neg_re,Complex.neg_im,neg_neg] <;>
        nlinarith [sq_nonneg (q.re-q.im),sq_nonneg (q.re+q.im)]
    right
    apply sheet_unique hd cf cJ hi iJ hz
    simpa [eqp,eqv] using (eJ (-q) hq).symm

private theorem no_upper_boundary {d : ℕ} (hd : 3 ≤ d) {z : ℂ} (hz : z ≠ 0)
    (hi : (universalPoly d z).im = 0) : z.arg ≠ Real.pi/d := by
  intro e
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [e, mul_comm _ I] at h
  have hn := universalPoly_ray_im_neg (d := d) hd (norm_pos_iff.mpr hz)
  rw [h, hi] at hn
  exact lt_irrefl _ hn

/-- On the negative phase ray, every lift issuing from the saddle
stays strictly between the two barriers, with nonzero imaginary part. -/
theorem incident_sector {d : ℕ} (hd : 3 ≤ d) {w : ℝ → ℂ}
    (hc : ContinuousOn w (Ioi 0)) (h₀ : Tendsto w (𝓝[>] 0) (𝓝 1))
    (hP : ∀ t, 0 < t → universalPoly d (w t) = -(t : ℂ)) {r : ℝ} (hr : 0 < r) :
    |(w r).arg| < Real.pi/d ∧ (w r).im ≠ 0 := by
  have nonzero (t : ℝ) (ht : 0 < t) : w t ≠ 0 := by
    intro eqn
    have h := congrArg Complex.re (hP t ht)
    simp [eqn, universalPoly, show d ≠ 0 by omega] at h
    linarith [Nat.cast_nonneg (α := ℝ) (d-1)]
  have avoid (t : ℝ) (ht : 0 < t) : |(w t).arg| ≠ Real.pi/d := by
    have hn := nonzero t ht
    have hi : (universalPoly d (w t)).im = 0 := by simp [hP t ht]
    rcases le_or_gt 0 (w t).arg with h | h
    · rw [abs_of_nonneg h]
      exact no_upper_boundary hd hn hi
    · rw [abs_of_neg h, ← show (star (w t)).arg = -(w t).arg by
        rw [Complex.star_def]
        rw [Complex.arg_conj, ite_eq_right (by linarith [Real.pi_pos])] ]
      apply no_upper_boundary hd (by simpa using hn)
      have eqn : universalPoly d (star (w t)) = star (universalPoly d (w t)) := by simp [universalPoly]
      rw [eqn]
      simpa using hi
  have ha : ContinuousOn (fun t ↦ |(w t).arg|) (Ioi 0) := by
    apply (Real.continuous_arccos.comp_continuousOn
      ((Complex.continuous_re.comp_continuousOn hc).div hc.norm
        (fun t ht ↦ norm_ne_zero_iff.mpr (nonzero t ht)))).congr
    intro t ht
    dsimp
    rw [← Complex.cos_arg (nonzero t ht), ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _)]
  have hlim := (Complex.continuousAt_arg (x := 1) (Or.inl (by norm_num))).tendsto.comp h₀
  have hab : Tendsto (fun t ↦ |(w t).arg|) (𝓝[>] 0) (𝓝 0) := by simpa using hlim.abs
  have hp : 0 < Real.pi/(d : ℝ) := div_pos Real.pi_pos (by exact_mod_cast (show 0 < d by omega))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨t, ht, hsmall⟩ := (hpos.and (hab.eventually (gt_mem_nhds hp))).exists
  have angle : |(w r).arg| < Real.pi/d := by
    by_contra! h
    obtain ⟨s, hs, eqn⟩ := isPreconnected_Ioi.intermediate_value ht hr ha ⟨le_of_lt hsmall, h⟩
    exact avoid s hs eqn
  refine ⟨angle, fun him ↦ ?_⟩
  have hrp : 0 < (w r).re := by
    apply (Complex.abs_arg_lt_pi_div_two_iff.mp (angle.trans_le _)).resolve_right (nonzero r hr)
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast (show 2 ≤ d by omega))
  have hrℂ : w r = ((w r).re : ℂ) := Complex.ext rfl (by simpa using him)
  have eqn := congrArg Complex.re (hP r hr)
  conv at eqn => lhs; arg 1; arg 2; rw [hrℂ]
  simp only [universalPoly, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.ofReal_re, Complex.neg_re] at eqn
  linarith [universalPoly_real_nonneg (by omega : 1 ≤ d) hrp.le]

private theorem inverse_ray_escapes (d : ℕ) {w : ℝ → ℂ}
    (hP : ∀ t, 0 < t → universalPoly d (w t) = -(t : ℂ)) :
    Tendsto w atTop (Bornology.cobounded ℂ) := by
  have hphase : Tendsto (fun t ↦ universalPoly d (w t)) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    apply tendsto_id.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp [hP t ht, Real.norm_eq_abs, abs_of_pos ht]
  have hw : Tendsto w atTop (Bornology.cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact]
    exact le_trans (Filter.map_le_iff_le_comap.mp (by
      simpa only [Filter.map_map,Filter.Tendsto,Function.comp_def] using hphase : Filter.map (universalPoly d) (Filter.map w atTop) ≤ _))
      (Filter.comap_cocompact_le (by unfold universalPoly; fun_prop))
  exact hw

/-- Negative-phase lifts meeting the saddle reach one of the two boundary
directions at infinity. The absolute value leaves the common sign unspecified. -/
theorem incident_angle_limit {d : ℕ} (hd : 3 ≤ d) {w : ℝ → ℂ}
    (hc : ContinuousOn w (Ioi 0)) (h₀ : Tendsto w (𝓝[>] 0) (𝓝 1))
    (hP : ∀ t, 0 < t → universalPoly d (w t) = -(t : ℂ)) :
    Tendsto (fun t ↦ |(w t).arg|) atTop (𝓝 (Real.pi/d)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hw := inverse_ray_escapes d hP
  let Q : Polynomial ℂ := Polynomial.C (d : ℂ)*Polynomial.X - Polynomial.C ((d-1 : ℕ) : ℂ)
  have hdeg : Q.degree < (Polynomial.X ^ d : Polynomial ℂ).degree := by
    apply lt_of_le_of_lt Polynomial.degree_le_natDegree
    rw [Polynomial.degree_X_pow]
    have : Q.natDegree ≤ 1 := by unfold Q; compute_degree
    exact_mod_cast (show Q.natDegree < d by omega)
  have h := (Polynomial.isLittleO_cobounded_of_degree_lt hdeg).tendsto_div_nhds_zero.comp hw
  have hq : Tendsto (fun t ↦ ((d : ℂ)*w t-((d-1 : ℕ) : ℂ))/(w t)^d) atTop (𝓝 0) := by
    simpa [Q,Function.comp_def] using h
  let v (t : ℝ) := (w t)^d / (t : ℂ)
  have hv : Tendsto v atTop (𝓝 (-1)) := by
    have ht := ((tendsto_const_nhds (x := (1 : ℂ))).sub hq).inv₀ (by simp)
    simp only [sub_zero,inv_one] at ht
    apply ht.neg.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hn : w t ≠ 0 := fun e ↦ (incident_sector hd hc h₀ hP ht).2 (by simp [e])
    have eqn := hP t ht
    unfold universalPoly at eqn
    dsimp [v]
    rw [show 1 - ((d : ℂ)*w t-((d-1 : ℕ) : ℂ))/(w t)^d = -(t : ℂ)/(w t)^d by
      field_simp [hn]; linear_combination eqn]
    simp [div_neg]
  have hcos : Tendsto (fun t ↦ Real.cos ((d : ℝ)*|(w t).arg|)) atTop (𝓝 (-1)) := by
    have hl := (Complex.continuous_re.continuousAt.tendsto.comp hv).div hv.norm (by simp)
    apply (show Tendsto _ _ (𝓝 (-1 : ℝ)) by simpa using hl).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hn : w t ≠ 0 := fun e ↦ (incident_sector hd hc h₀ hP ht).2 (by simp [e])
    have harg := congrArg Real.Angle.cos (Complex.arg_pow_coe_angle (w t) d)
    rw [← Real.Angle.coe_nsmul,Real.Angle.cos_coe,Real.Angle.cos_coe,nsmul_eq_mul] at harg
    rw [← abs_of_pos hd', ← abs_mul, Real.cos_abs, ← harg, Complex.cos_arg (pow_ne_zero _ hn)]
    simp [v,div_eq_mul_inv,Complex.mul_re,Real.norm_eq_abs,abs_of_pos ht]
    field_simp
  have hlim := (Real.continuous_arccos.continuousAt.tendsto.comp hcos).div_const (d : ℝ)
  apply (show Tendsto _ _ (𝓝 (Real.pi/d)) by simpa using hlim).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.arccos_cos (mul_nonneg hd'.le (abs_nonneg _)) (by
    have h := (lt_div_iff₀ hd').mp (incident_sector hd hc h₀ hP ht).1
    linarith)]
  field_simp

/-- There exists an upper incident lift with signed endpoint angle π/d. Its
complex conjugate gives the lower lift, including the opposite signed angle. -/
theorem universalPoly_oriented_incident_lifts {d : ℕ} (hd : 3 ≤ d) :
    ∃ w : ℝ → ℂ, ContinuousOn w (Ioi 0) ∧ Tendsto w (𝓝[>] 0) (𝓝 1) ∧
      (∀ r, 0 < r → universalPoly d (w r) = -(r : ℂ) ∧
        universalPoly d (star (w r)) = -(r : ℂ) ∧ 0 < (w r).im) ∧
      Tendsto (fun r ↦ (w r).arg) atTop (𝓝 (Real.pi/d)) ∧
      Tendsto (fun r ↦ (star (w r)).arg) atTop (𝓝 (-(Real.pi/d))) := by
  obtain ⟨g,j,G,hg,_,_,_,_⟩ := universalPoly_ray_density (d := d) hd (u := I) (by simp)
  obtain ⟨hga,hgi,hgo⟩ := hg g (by simp)
  let f (r : ℝ) := g (-(r : ℂ))
  have hfc : ContinuousOn f (Ioi 0) := by
    intro t ht
    exact ((hga _ (by simpa using ht)).continuousAt.comp
      (by fun_prop : ContinuousAt (fun r : ℝ ↦ -(r : ℂ)) t)).continuousWithinAt
  have hfo : Tendsto f (𝓝[>] 0) (𝓝 1) := by simpa [f] using hgo
  have hfp (t : ℝ) (ht : 0 < t) : universalPoly d (f t) = -(t : ℂ) :=
    hgi _ (by simpa using ht)
  have nonzero (t : ℝ) (ht : 0 < t) := (incident_sector hd hfc hfo hfp ht).2
  have constantSign (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (h : (f s).im < 0) : (f t).im < 0 := by
    by_contra! h'
    obtain ⟨r, hr, eqn⟩ := isPreconnected_Ioi.intermediate_value hs ht
      (Complex.continuous_im.comp_continuousOn hfc) ⟨h.le,h'⟩
    exact nonzero r hr eqn
  let w (r : ℝ) := if (f 1).im < 0 then star (f r) else f r
  have wc : ContinuousOn w (Ioi 0) := by unfold w; split <;> fun_prop
  have wo : Tendsto w (𝓝[>] 0) (𝓝 1) := by
    unfold w; split
    · simpa using hfo.star
    · exact hfo
  have wp (t : ℝ) (ht : 0 < t) : universalPoly d (w t) = -(t : ℂ) := by
    unfold w; split
    · simpa [universalPoly] using congrArg star (hfp t ht)
    · exact hfp t ht
  have upper (t : ℝ) (ht : 0 < t) : 0 < (w t).im := by
    unfold w; split_ifs with h
    · simpa using constantSign 1 t one_pos ht h
    · exact lt_of_le_of_ne (le_of_not_gt (fun e ↦ h (constantSign t 1 ht one_pos e))) (nonzero t ht).symm
  refine ⟨w, wc, wo, fun t ht ↦ ⟨wp t ht, ?_, upper t ht⟩, ?_⟩
  · simpa [universalPoly] using congrArg star (wp t ht)
  have angle := incident_angle_limit hd wc wo wp
  have ha : Tendsto (fun t ↦ (w t).arg) atTop (𝓝 (Real.pi/d)) := by
    apply angle.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact abs_of_nonneg (Complex.arg_nonneg_iff.mpr (upper t ht).le)
  refine ⟨ha, ha.neg.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Complex.star_def,Complex.arg_conj,ite_eq_right]
  intro eqn
  exact (upper t ht).ne' (Complex.arg_eq_pi_iff.mp eqn).2

private theorem incident_oriented_kernel {d : ℕ} (hd : 3 ≤ d) {w : ℝ → ℂ}
    (wc : ContinuousOn w (Ioi 0)) (wo : Tendsto w (𝓝[>] 0) (𝓝 1))
    (wp : ∀ r, 0 < r → universalPoly d (w r) = -(r : ℂ) ∧
      universalPoly d (star (w r)) = -(r : ℂ) ∧ 0 < (w r).im)
    {u : ℂ} (hu : (u^2).re < 0) :
    ∃ (K : ℝ → ℂ) (c : ℂ), AnalyticOnNhd ℝ K (Ici 0) ∧ K 0 ≠ 0 ∧
      (∀ t, 0 ≤ t → ‖K t‖ ≤ 1) ∧ c ≠ 0 ∧ ∀ (p : ℝ), 0 < p → ∀ F : ℂ → ℂ,
      (∀ z, HasDerivAt F (cexp (-((p : ℂ)/u^2)*universalPoly d z)) z) →
      Tendsto (fun r ↦ F (star (w r))-F (w r)) atTop
        (𝓝 (c/(Real.sqrt p : ℂ)*raySum K p)) := by
  obtain ⟨g,j,G,K,M,sheets,hD,hG,hG0,dec,hM,hMK,hK,hK0,hKb⟩ := universalPoly_normalized_kernel hd hu
  let U := {z : ℂ | z.re < 0}
  obtain ⟨X,Y,lab⟩ := incident_sheet_labels hd
  have labw (v : ℝ → ℂ) (cv : ContinuousOn v (Ioi 0)) (vo : Tendsto v (𝓝[>] 0) (𝓝 1))
      (vp : ∀ r, 0 < r → universalPoly d (v r) = -(r : ℂ)) :
      ∃ f : ℂ → ℂ, (U.domRestrict f = U.domRestrict X ∨ U.domRestrict f = U.domRestrict Y) ∧
        ∀ r : ℝ, 0 < r → f (-(r : ℂ)) = v r := by
    let : PreconnectedSpace (Ioi (0 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ioi
    obtain ⟨f,cf,fi,_,hf⟩ := universalPoly_continue_path hd _ (continuousOn_iff_continuous_domRestrict.mp cv)
      ⟨1,one_pos⟩ (fun t ↦ by change (universalPoly d (v t.val)).re < 0; simpa [vp _ t.property] using (show 0 < t.val from t.property))
    have eqn (r : ℝ) (hr : 0 < r) : f (-(r : ℂ)) = v r := by simpa [vp r hr] using hf ⟨r,hr⟩
    have ho : Tendsto (fun t : ℝ ↦ f ((t : ℂ)*(-1))) (𝓝[>] 0) (𝓝 1) := by
      apply vo.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      simpa using (eqn r hr).symm
    exact ⟨f,(lab f (-1) (by norm_num) cf.continuousOn fi ho).imp
      Set.domRestrict_eq_domRestrict_iff.mpr Set.domRestrict_eq_domRestrict_iff.mpr,eqn⟩
  obtain ⟨upper,lu,eu⟩ := labw w wc wo (fun t ht ↦ (wp t ht).1)
  obtain ⟨lower,ll,el⟩ := labw (fun r ↦ star (w r)) wc.star (by simpa using wo.star) (fun t ht ↦ (wp t ht).2.1)
  have ul : U.domRestrict upper ≠ U.domRestrict lower := by
    intro eqn
    have e := Set.domRestrict_eq_domRestrict_iff.mp eqn (x := -(1 : ℂ)) (by norm_num [U])
    rw [← Complex.ofReal_one] at e
    rw [eu 1 one_pos,el 1 one_pos] at e
    have := congrArg Complex.im e
    simp at this
    linarith [(wp 1 one_pos).2.2]
  have flab (f : ℂ → ℂ) (hf : f ∈ ({g,j} : Set (ℂ → ℂ))) :=
    (lab f (u^2) hu (sheets f hf).1.continuousOn (sheets f hf).2.1 (sheets f hf).2.2).imp
      Set.domRestrict_eq_domRestrict_iff.mpr Set.domRestrict_eq_domRestrict_iff.mpr
  have lg := flab g (by simp)
  have lj := flab j (by simp)
  have gj : U.domRestrict g ≠ U.domRestrict j := by
    intro eqn
    have same := Set.domRestrict_eq_domRestrict_iff.mp eqn
    have zero (r : ℝ) (hr : 0 < r) : G r = 0 := by
      have hl : ((r : ℂ)*u^2).re < 0 := by rw [Complex.re_ofReal_mul]; exact mul_neg_of_pos_of_neg hr hu
      have eqv : g =ᶠ[𝓝 ((r : ℂ)*u^2)] j := Filter.mem_of_superset
        (Complex.continuous_re.continuousAt.eventually (gt_mem_nhds hl)) (fun _ h ↦ same h)
      rw [hD r hr,eqv.deriv_eq,sub_self,mul_zero]
    have hz : Tendsto G (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.congr'
      (Filter.mem_of_superset self_mem_nhdsWithin (fun r hr ↦ (zero r hr).symm))
    exact hG0 (tendsto_nhds_unique ((hG.continuousOn 0 (by simp)).mono Ioi_subset_Ici_self) hz)
  have flip : (U.domRestrict lower = U.domRestrict g ∧ U.domRestrict upper = U.domRestrict j) ∨
      (U.domRestrict lower = U.domRestrict j ∧ U.domRestrict upper = U.domRestrict g) := by grind
  have orient : ∃ σ : ℂ, σ ≠ 0 ∧ ∀ F : ℂ → ℂ, ∀ r : ℝ, 0 < r →
      F (star (w r))-F (w r) = σ*(F (g (-(r : ℂ)))-F (j (-(r : ℂ)))) := by
    rcases flip with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
    · refine ⟨1,one_ne_zero, fun F r hr ↦ ?_⟩
      have h : -(r : ℂ) ∈ U := by simpa [U] using hr
      rw [← el r hr,← eu r hr,Set.domRestrict_eq_domRestrict_iff.mp e₁ h,Set.domRestrict_eq_domRestrict_iff.mp e₂ h,one_mul]
    · refine ⟨-1,by norm_num, fun F r hr ↦ ?_⟩
      have h : -(r : ℂ) ∈ U := by simpa [U] using hr
      rw [← el r hr,← eu r hr,Set.domRestrict_eq_domRestrict_iff.mp e₁ h,Set.domRestrict_eq_domRestrict_iff.mp e₂ h]
      ring
  obtain ⟨σ,hσ,hs⟩ := orient
  have un : u ≠ 0 := fun e ↦ by simp [e] at hu
  refine ⟨K,σ*u*M/2,hK,hK0,hKb,by exact div_ne_zero (mul_ne_zero (mul_ne_zero hσ un) (Complex.ofReal_ne_zero.mpr hM.ne')) (by norm_num),?_⟩
  intro p hp F hF
  obtain ⟨L,hL⟩ := eventually_atTop.1 (dec.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1)))
  obtain ⟨N,hN⟩ := isCompact_Icc.bddAbove_image (hG.continuousOn.norm.mono (Icc_subset_Ici_self : Icc (0 : ℝ) L ⊆ Ici 0))
  have hb (r : ℝ) (hr : 0 < r) : ‖G r‖ ≤ max 1 N := by
    rcases le_total r L with h | h
    · exact (hN ⟨r,⟨hr.le,h⟩,rfl⟩).trans (le_max_right ..)
    · exact (hL r h).le.trans (le_max_left ..)
  have lap := incident_primitive_laplace hu hp sheets hD (hG.continuousOn.mono Ioi_subset_Ici_self) hb hF
  let A := (p : ℂ)/u^2
  have hA : A.re < 0 := by
    dsimp [A]; rw [div_eq_mul_inv,Complex.re_ofReal_mul,Complex.inv_re]
    exact mul_neg_of_pos_of_neg hp (div_neg_of_neg_of_pos hu (Complex.normSq_pos.mpr (pow_ne_zero 2 un)))
  have rot (f : ℂ → ℂ) (hf : f ∈ ({g,j} : Set (ℂ → ℂ))) := universalPoly_sheet_rotate hd hA
    (sheets f hf).1 (sheets f hf).2.1 hF
  have rr := (lap.sub (rot g (by simp))).add (rot j (by simp))
  have e (r : ℝ) : (r : ℂ)/A = (r : ℂ)/p*u^2 := by dsimp [A]; rw [div_div_eq_mul_div]; ring
  simp only [e,sub_zero,add_zero] at rr
  have avg : raySum (betaAverage G) p = (M : ℂ)*raySum K p := by
    unfold raySum
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only
    rw [← hMK]
    simp only [Complex.real_smul]
    ring
  have endlim := rr.const_mul σ
  rw [avg,show σ*(u/(2*(Real.sqrt p : ℂ)) * ((M : ℂ)*raySum K p)) =
    σ*u*M/2/(Real.sqrt p : ℂ)*raySum K p by ring] at endlim
  apply endlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [hs F r hr]
  congr 1
  abel

/-- The limiting directions α ± π/d are strictly inside the consecutive
decay sectors centered at 2πℓ/d and 2π(ℓ+1)/d, respectively. -/
theorem saddle_sector_labels {d ℓ : ℕ} (hd : 3 ≤ d) (hℓ : ℓ < d / 2) :
    |saddleAngle d ℓ - Real.pi/d - 2*Real.pi*ℓ/d| < Real.pi/(2*d) ∧
    |saddleAngle d ℓ + Real.pi/d - 2*Real.pi*(ℓ+1)/d| < Real.pi/(2*d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have pred : ((d-1 : ℕ) : ℝ) = d-1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have e : (d-1 : ℝ)*saddleAngle d ℓ = Real.pi*(4*ℓ+1)/2 := by
    unfold saddleAngle
    rw [pred]
    have : (d : ℝ)-1 ≠ 0 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    field_simp
  obtain ⟨hα,hπ⟩ := saddleAngle_pos_lt_pi hd hℓ
  constructor <;> rw [abs_lt] <;> constructor <;>
    field_simp [hd'.ne'] <;> nlinarith

/-- A circular connector from the center of a decay sector to any ray in a
closed subsector has vanishing primitive increment at infinity. -/
theorem sector_arc_connector {d : ℕ} (hd : 3 ≤ d) {a δ : ℝ} (ha : 0 < a)
    (hδ : 0 ≤ δ) (hwidth : (d : ℝ)*δ < Real.pi/2) (ω : ℝ) {η : ℂ} (hη : η^d = 1)
    {F : ℂ → ℂ} (hF : ∀ z, HasDerivAt F (Complex.exp (-(a : ℂ)*z^d + (ω : ℂ)*I*z)) z)
    {R θ : ℝ → ℝ} (hR : Tendsto R atTop atTop) (hθ : ∀ᶠ t in atTop, |θ t| ≤ δ) :
    Tendsto (fun t ↦ F (η*(R t : ℂ)*cexp ((θ t : ℂ)*I)) - F (η*(R t : ℂ))) atTop (𝓝 0) := by
  let c := Real.cos ((d : ℝ)*δ)
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hδ
    linarith [Real.pi_pos], hwidth⟩
  have grow := (((tendsto_pow_atTop (α := ℝ) (show d-1 ≠ 0 by omega)).atTop_mul_const
    (mul_pos ha hc)).comp hR).eventually (eventually_ge_atTop (|ω|+1))
  have decay := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hR).const_mul δ
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (g := fun t ↦ δ*(R t * Real.exp (-R t))) _ (by simpa using decay)
  filter_upwards [grow,hθ,hR.eventually (eventually_gt_atTop (0 : ℝ))] with t hg hθ hr
  let r := R t
  let b := θ t
  let γ (s : ℝ) := η*(r : ℂ)*cexp (((s*b : ℝ) : ℂ)*I)
  have dγ (s : ℝ) : HasDerivAt γ (γ s*(b : ℂ)*I) s := by
    convert (((hasDerivAt_id s).mul_const b).ofReal_comp.mul_const I).cexp.const_mul (η*(r : ℂ)) using 1
    all_goals simp [γ]
    ring
  have ηn := Complex.norm_eq_one_of_pow_eq_one hη (show d ≠ 0 by omega)
  have normγ (s : ℝ) : ‖γ s‖ = r := by simp [γ,ηn,Real.norm_eq_abs,abs_of_pos (show 0 < r from hr),Complex.norm_exp]
  have lower (s : ℝ) (hs : s ∈ Ico 0 1) : r^d*c ≤ ((γ s)^d).re := by
    have heq : (γ s)^d = (r^d : ℝ)*cexp ((((d : ℝ)*(s*b) : ℝ) : ℂ)*I) := by
      simp only [γ,mul_pow,hη,one_mul,← Complex.exp_nat_mul]
      push_cast; ring_nf
    rw [heq,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.le _)
    rw [← Real.cos_abs ((d : ℝ)*(s*b))]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_mul,abs_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg b) hs.2.le).trans hθ) (Nat.cast_nonneg _)
  have v := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := F ∘ γ) (C := δ*(r*Real.exp (-r)))
    (fun s _ ↦ ((hF (γ s)).scomp s (dγ s)).hasDerivWithinAt) (by
      intro s hs
      have freq := (Complex.re_le_norm ((ω : ℂ)*I*γ s)).trans_eq (by
        rw [norm_mul,norm_mul,Complex.norm_I,mul_one,normγ,Complex.norm_real,Real.norm_eq_abs])
      have damp : ‖cexp (-(a : ℂ)*γ s^d + (ω : ℂ)*I*γ s)‖ ≤ Real.exp (-r) := by
        rw [Complex.norm_exp,Real.exp_le_exp,Complex.add_re,neg_mul,Complex.neg_re,Complex.re_ofReal_mul]
        have hg' : |ω|+1 ≤ r^(d-1)*(a*c) := hg
        have power : r^d = r^(d-1)*r := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        nlinarith [mul_le_mul_of_nonneg_left (lower s hs) ha.le,
          mul_le_mul_of_nonneg_right hg' hr.le, congrArg (fun x : ℝ ↦ a*(x*c)) power]
      simp only [smul_eq_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,normγ]
      calc r * |b| * _ ≤ r*δ*Real.exp (-r) := mul_le_mul (mul_le_mul_of_nonneg_left hθ hr.le) damp (norm_nonneg _) (mul_nonneg hr.le hδ)
           _ = _ := by ring)
  simpa [γ,b,r] using v

/-- Interior sector primitive limits cancel when the saddles are oriented
from sector ℓ+1 to sector ℓ. -/
theorem even_contour_telescope {d : ℕ} (V : ℕ → ℂ) :
    ∑ ℓ ∈ Finset.range (d/2), (V ℓ - V (ℓ+1)) = V 0 - V (d/2) :=
  Finset.sum_range_sub' V _

private noncomputable def sectorRay (r θ : ℝ) : ℂ := (r : ℂ)*cexp ((θ : ℂ)*I)

private theorem sector_ray_approx {d : ℕ} (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) (ω : ℝ)
    {F : ℂ → ℂ} (hF : ∀ z, HasDerivAt F (Complex.exp (-(a : ℂ)*z^d + (ω : ℂ)*I*z)) z)
    {R θ : ℝ → ℝ} (hR : Tendsto R atTop atTop) {b : ℝ} (hb : Tendsto θ atTop (𝓝 b))
    (k : ℕ) (h : |b-2*Real.pi*k/d| < Real.pi/(2*d)) :
    Tendsto (fun t ↦ F (sectorRay (R t) (θ t)) - F (sectorRay (R t) (2*Real.pi*k/d))) atTop (𝓝 0) := by
  let β := 2*Real.pi*k/d
  let η := cexp ((β : ℂ)*I)
  have dn : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have dC : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have ep : η^d = 1 := by
    unfold η β
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul_two_pi_mul_I k]
    congr 1
    push_cast
    field_simp
  obtain ⟨δ,h₁,h₂⟩ := exists_between h
  have hdpos : (0 : ℝ) < d := by positivity
  have width : (d : ℝ)*δ < Real.pi/2 := by
    rw [div_mul_eq_div_div] at h₂
    linarith [(lt_div_iff₀ hdpos).mp h₂]
  have v := sector_arc_connector hd ha ((abs_nonneg _).trans h₁.le) width ω ep hF hR
    (((hb.sub_const β).abs.eventually (gt_mem_nhds h₁)).mono fun _ hx ↦ hx.le)
  apply v.congr
  intro t
  dsimp [η, sectorRay]
  congr 1
  · congr 1
    rw [mul_right_comm, ← Complex.exp_add]
    push_cast
    ring_nf
  · rw [mul_comm]

/-- For even degree the oriented saddle arcs recover the whole real Fourier
integral. The radius is common to all rotated copies of the normalized pair. -/
theorem even_fourier_from_sectors {d : ℕ} (hd : 3 ≤ d) (he : Even d) {a : ℝ} (ha : 0 < a) (ω : ℝ)
    {F : ℂ → ℂ} (hF : ∀ z, HasDerivAt F (Complex.exp (-(a : ℂ)*z^d + (ω : ℂ)*I*z)) z)
    {R θ : ℝ → ℝ} (hR : Tendsto R atTop atTop) (hθ : Tendsto θ atTop (𝓝 (Real.pi/d))) :
    Tendsto (fun t ↦ ∑ k ∈ Finset.range (d/2),
      (F ((R t : ℂ)*cexp (((saddleAngle d k-θ t : ℝ) : ℂ)*I)) -
       F ((R t : ℂ)*cexp (((saddleAngle d k+θ t : ℝ) : ℂ)*I))))
      atTop (𝓝 (∫ x : ℝ, Complex.exp (-(a : ℂ)*(x : ℂ)^d+(ω : ℂ)*I*x))) := by
  let V (t : ℝ) (k : ℕ) := F (sectorRay (R t) (2*Real.pi*k/d))
  let D (t : ℝ) (k : ℕ) := F (sectorRay (R t) (saddleAngle d k-θ t)) -
    F (sectorRay (R t) (saddleAngle d k+θ t))
  have err (k : ℕ) (hk : k ∈ Finset.range (d/2)) :
      Tendsto (fun t ↦ D t k - (V t k - V t (k+1))) atTop (𝓝 0) := by
    obtain ⟨lo,hi⟩ := saddle_sector_labels hd (Finset.mem_range.mp hk)
    have l := sector_ray_approx hd ha ω hF hR (tendsto_const_nhds.sub hθ) k lo
    have u := sector_ray_approx hd ha ω hF hR (tendsto_const_nhds.add hθ) (k+1) (by simpa using hi)
    apply (show Tendsto _ _ (𝓝 (0 : ℂ)) by simpa only [sub_zero] using l.sub u).congr
    intro t
    dsimp [D,V]
    abel
  have sumErr := tendsto_finsetSum (Finset.range (d/2)) err
  have hf : Integrable (fun x : ℝ ↦ Complex.exp (-(a : ℂ)*(x : ℂ)^d+(ω : ℂ)*I*x)) := by
    apply (even_moment hd he ha 0).mono' (by fun_prop)
    apply ae_of_all
    intro x
    simp [Complex.norm_exp,← Complex.ofReal_pow, Complex.mul_re,Complex.mul_im]
  have ri := intervalIntegral_tendsto_integral hf (tendsto_neg_atTop_atBot.comp hR) hR
  have axis (t : ℝ) : (∫ x in -R t..R t, Complex.exp (-(a : ℂ)*(x : ℂ)^d+(ω : ℂ)*I*x)) =
      V t 0 - V t (d/2) := by
    have dh : 2*((d/2 : ℕ) : ℝ) = d := by exact_mod_cast (Nat.mul_div_cancel' (even_iff_two_dvd.mp he))
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have e : 2*Real.pi*((d/2 : ℕ) : ℝ)/d = Real.pi := by field_simp; linarith [congrArg (Real.pi * ·) dh]
    simp only [V,sectorRay,Nat.cast_zero,mul_zero,zero_div,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,e,Complex.exp_pi_mul_I,mul_neg_one]
    rw [← Complex.ofReal_neg (R t)]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ F x)
    · exact fun x _ ↦ (hF x).comp_ofReal
    · exact (by fun_prop : Continuous (fun x : ℝ ↦ Complex.exp (-(a : ℂ)*(x : ℂ)^d+(ω : ℂ)*I*x))).intervalIntegrable ..
  have lim := sumErr.add (ri.congr axis)
  simp only [Finset.sum_const_zero,zero_add] at lim
  apply lim.congr
  intro t
  change (∑ k ∈ Finset.range (d/2), (D t k - (V t k - V t (k+1)))) +
    (V t 0 - V t (d/2)) = ∑ k ∈ Finset.range (d/2), D t k
  rw [Finset.sum_sub_distrib, even_contour_telescope, sub_add_cancel]

private theorem even_dir_mem {d : ℕ} (he : Even d) (s : Fin (d/2)) : saddleAction d s.val ∈ activeSaddles d := by
  classical
  simp only [activeSaddles, he, ↓reduceIte]
  exact Finset.mem_image.mpr ⟨s.val,Finset.mem_range.mpr s.isLt,rfl⟩

/-- A normalized real Laplace formula for each nonzero Fourier mode suffices
for the even-degree profile. Poisson, the zero mode and the exchange of the finitely many
saddle terms with the frequency sum are discharged in this constructor. -/
noncomputable def evenProfileOfFourierKernels {d : ℕ} (hd : 3 ≤ d) (he : Even d)
    (K : Fin (d/2) → ℕ+ → ℝ → ℂ) (A : Fin (d/2) → ℕ+ → ℂ) (B : ℝ)
    (hK : ∀ s n, AnalyticOnNhd ℝ (K s n) (Ici 0))
    (hb : ∀ s n u, 0 ≤ u → ‖K s n u‖ ≤ 1) (hn : ∀ n, K ⟨0, by omega⟩ n 0 ≠ 0)
    (hB : 0 ≤ B) (hA : ∀ s n, ‖A s n‖ ≤ B) (hA₀ : ∀ n, A ⟨0, by omega⟩ n ≠ 0)
    (hm : ∀ᶠ p : ℝ in atTop, ∀ n : ℕ+,
      (∫ x : ℝ, Complex.exp (-((1/p^(d-1) : ℝ) : ℂ)*(x : ℂ)^d +
        ((2*Real.pi*(n : ℝ) : ℝ) : ℂ)*I*x)) =
      ∑ s : Fin (d/2), Complex.exp (-allDRate d ((modeScale d : ℂ)*saddleAction d s.val) n*p) *
        (A s n * (p^(3/2 : ℝ) • LaplaceWave.moment (K s n) 0 p))) :
    AllDStokesProfile d hd := by
  have hr (s : Fin (d/2)) : 0 < ((modeScale d : ℂ)*saddleAction d s.val).re := by
    rw [Complex.re_ofReal_mul]
    exact mul_pos (modeScale_pos hd) (activeSaddles_re_pos hd (even_dir_mem he s))
  let W (s : Fin (d/2)) := allDWaveJet d hd _ (hr s) (K s)
    (fun n u hu ↦ hb s n u hu.le) (A s) B hB (hA s) 0
  have hz (j : ℕ) : iteratedDeriv j (fun _ : ℝ ↦ (0 : ℂ)) = fun _ ↦ 0 := by ext; simp
  refine {
    Saddle := Fin (d/2), principal := ⟨0, by omega⟩, saddleDir := fun s ↦ saddleAction d s.val
    saddleDir_mem := even_dir_mem he, saddleDir_principal := rfl
    saddleDir_ne_principal := fun s hs he ↦ hs (Fin.ext (saddleAction_im_inj (d := d)
      hd (by have := s.isLt; omega) (by omega) (congrArg Complex.im he)))
    kernel := K, kernel_analytic := hK, kernel_bound := hb, kernel_principal_zero := hn
    pref := A, prefBound := B, prefBound_nonneg := hB, pref_bound := hA, pref_principal_ne_zero := hA₀
    bg := fun _ ↦ 0
    bg_diff := fun j ↦ by rw [hz]; exact Eventually.of_forall (fun _ ↦ differentiableAt_const _)
    bg_bound := fun j ↦ ⟨0,0,le_rfl,by rw [hz]; simp⟩
    bg_powerClass := fun j ↦ by rw [hz]; exact PowerClass.zero _
    regular_eq := ?_ }
  have hall := (Filter.eventually_all.mpr fun s : Fin (d/2) ↦ (W s).norm_summable)
  filter_upwards [eventually_gt_atTop (0 : ℝ),hm,hall] with p hp hmode hsum
  rw [even_regular_fourier hd he hp,zero_add]
  change _ = ∑ s, ∑' n, (W s).term p n
  rw [← Summable.tsum_finsetSum (fun s _ ↦ (hsum s).of_norm)]
  apply tsum_congr
  intro n
  simpa only [W,WaveExpansion.term,allDWaveJet,LaplaceWave.amplitude] using hmode n

/-- Only the unit-frequency integral needs a Laplace evaluation. Scaling builds
all other kernels and prefactors, including the uniform frequency bound. -/
noncomputable def evenProfileOfUnitMode {d : ℕ} (hd : 3 ≤ d) (he : Even d) (K : Fin (d/2) → ℝ → ℂ) (A : Fin (d/2) → ℂ)
    (hK : ∀ s, AnalyticOnNhd ℝ (K s) (Ici 0))
    (hb : ∀ s u, 0 ≤ u → ‖K s u‖ ≤ 1) (hn : K ⟨0, by omega⟩ 0 ≠ 0) (hA : A ⟨0, by omega⟩ ≠ 0)
    (hm : ∀ᶠ y : ℝ in atTop,
      (∫ x : ℝ, Complex.exp (-((1/y^(d-1) : ℝ) : ℂ)*(x : ℂ)^d +
        ((2*Real.pi : ℝ) : ℂ)*I*x)) =
      ∑ s : Fin (d/2), Complex.exp (-((modeScale d : ℂ)*saddleAction d s.val)*y) *
        (A s * ((Real.sqrt y : ℂ) * raySum (K s) y))) :
    AllDStokesProfile d hd := by
  let scale (n : ℕ+) := (n : ℝ) ^ ((d : ℝ)/(d-1 : ℕ))
  have hp : (0 : ℝ) < (d-1 : ℕ) := by exact_mod_cast (show 0 < d-1 by omega)
  have hn₁ (n : ℕ+) : 1 ≤ (n : ℝ) := by exact_mod_cast n.property
  have hs₁ (n : ℕ+) : 1 ≤ scale n := Real.one_le_rpow (hn₁ n) (by positivity)
  have hs (n : ℕ+) : 0 < scale n := lt_of_lt_of_le zero_lt_one (hs₁ n)
  let κ (s : Fin (d/2)) (n : ℕ+) (u : ℝ) := K s (u/scale n)
  let c (n : ℕ+) := Real.sqrt (scale n)/(n : ℝ)
  have hc (n : ℕ+) : 0 < c n := div_pos (Real.sqrt_pos.mpr (hs n)) ((zero_lt_one.trans_le (hn₁ n)))
  have hc₁ (n : ℕ+) : c n ≤ 1 := by
    apply (div_le_one (zero_lt_one.trans_le (hn₁ n))).2
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    have hratio : (d : ℝ)/(d-1 : ℕ) ≤ 2 := by
      apply (div_le_iff₀ hp).mpr
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le (hn₁ n) hratio
  apply evenProfileOfFourierKernels hd he κ (fun s n ↦ (c n : ℂ)*A s) (∑ s, ‖A s‖)
  · intro s n u hu
    exact (hK s (u/scale n) (div_nonneg hu (hs n).le)).comp (f := fun y : ℝ ↦ y/scale n)
      (show AnalyticAt ℝ (fun y : ℝ ↦ y/scale n) u from analyticAt_id.div analyticAt_const (hs n).ne')
  · exact fun s n u hu ↦ hb s _ (div_nonneg hu (hs n).le)
  · simpa [κ] using hn
  · positivity
  · intro s n
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hc n)]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hc₁ n)).trans
    exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (A i)) (Finset.mem_univ s)
  · exact fun n ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr (hc n).ne') hA
  obtain ⟨L,hL⟩ := eventually_atTop.1 hm
  filter_upwards [eventually_ge_atTop L,eventually_gt_atTop (0 : ℝ)] with p hp hp₀ n
  have hscale := hL (scale n*p) (hp.trans (le_mul_of_one_le_left hp₀.le (hs₁ n)))
  rw [fourier_mode_scale hd p n,hscale,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hsum : raySum (K s) (scale n*p) = raySum (κ s n) p := by
    unfold raySum κ
    congr 1
    funext u
    rw [div_div, mul_comm p]
  have hmom : raySum (κ s n) p = p • LaplaceWave.moment (κ s n) 0 p := by
    rw [raySum_eq_weighted _ hp₀]; simp [LaplaceWave.moment]
  have hpow : p^(3/2 : ℝ) = Real.sqrt p*p := by
    rw [Real.sqrt_eq_rpow,show (3/2 : ℝ) = 1/2+1 by norm_num,Real.rpow_add hp₀,Real.rpow_one]
  have hrate : allDRate d ((modeScale d : ℂ)*saddleAction d s.val) n =
      (scale n : ℂ)*((modeScale d : ℂ)*saddleAction d s.val) := by
    simp [allDRate, rAction, scale]
  rw [hsum,hmom,hrate,hpow,Real.sqrt_mul (hs n).le]
  simp only [Complex.real_smul,c,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_div]
  ring_nf

private noncomputable def unitRadius (d : ℕ) : ℝ := (2*Real.pi/d)^(1/((d-1 : ℕ) : ℝ))

private theorem unit_saddle_kernel {d : ℕ} (hd : 3 ≤ d) (s : Fin (d/2)) {w : ℝ → ℂ}
    (wc : ContinuousOn w (Ioi 0)) (wo : Tendsto w (𝓝[>] 0) (𝓝 1))
    (wp : ∀ r, 0 < r → universalPoly d (w r) = -(r : ℂ) ∧
      universalPoly d (star (w r)) = -(r : ℂ) ∧ 0 < (w r).im) :
    ∃ (K : ℝ → ℂ) (a : ℂ), AnalyticOnNhd ℝ K (Ici 0) ∧ K 0 ≠ 0 ∧
      (∀ t, 0 ≤ t → ‖K t‖ ≤ 1) ∧ a ≠ 0 ∧ ∀ p : ℝ, 0 < p → ∀ Q : ℂ → ℂ,
      (∀ z, HasDerivAt Q (cexp (-((1/p^(d-1) : ℝ) : ℂ)*z^d + ((2*Real.pi : ℝ) : ℂ)*I*z)) z) →
      let B := (p : ℂ)*(unitRadius d : ℂ)*saddlePoint d s.val
      Tendsto (fun t ↦ Q (B*star (w t)) - Q (B*w t)) atTop
        (𝓝 (cexp (-((modeScale d : ℂ)*saddleAction d s.val)*p)*(a*((Real.sqrt p : ℂ)*raySum K p)))) := by
  let c := (unitRadius d : ℂ)*saddlePoint d s.val
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd₁ : ((d-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show d-1 ≠ 0 by omega)
  have rad : 0 < unitRadius d := by unfold unitRadius; positivity
  have cn : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr rad.ne') (Complex.exp_ne_zero _)
  have pd : (unitRadius d)^d = modeScale d := by
    unfold unitRadius modeScale
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1; ring
  have pred : (unitRadius d)^(d-1) = 2*Real.pi/d := by
    unfold unitRadius
    rw [← Real.rpow_mul_natCast (by positivity),one_div_mul_cancel hd₁,Real.rpow_one]
  have rate : (modeScale d : ℂ)*saddleAction d s.val = -((d-1 : ℕ) : ℂ)*c^d := by
    rw [← pd, saddleAction_eq hd]
    simp only [c,mul_pow,saddlePoint_pow hd,Complex.ofReal_pow]
    ring
  have neg : (c^d).re < 0 := by
    have pos := mul_pos (modeScale_pos hd) (uhp_saddle_re_pos hd s.isLt)
    rw [← Complex.re_ofReal_mul, rate, neg_mul, Complex.neg_re,← Complex.ofReal_natCast, Complex.re_ofReal_mul] at pos
    by_contra! h
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (d-1)) h]
  obtain ⟨u,eu⟩ := IsAlgClosed.exists_pow_nat_eq ((c^d)⁻¹) zero_lt_two
  have hu : (u^2).re < 0 := by rw [eu, Complex.inv_re]; exact div_neg_of_neg_of_pos neg (Complex.normSq_pos.mpr (pow_ne_zero _ cn))
  have crit : (d : ℂ)*c^(d-1) = ((2*Real.pi : ℝ) : ℂ)*I := by
    simp only [c,mul_pow,saddlePoint_pow_pred hd,← Complex.ofReal_pow,pred]
    push_cast
    field_simp [show (d : ℂ) ≠ 0 by exact_mod_cast hd'.ne']
  obtain ⟨K,k,ak,k0,bk,nk,lim⟩ := incident_oriented_kernel hd wc wo wp hu
  refine ⟨K,c*k,ak,k0,bk,mul_ne_zero cn nk,?_⟩
  intro p hp Q dQ
  let B := (p : ℂ)*c
  let A := (p : ℂ)*c^d
  let E := cexp (((d-1 : ℕ) : ℂ)*A)
  have bn : B ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') cn
  have en : E ≠ 0 := Complex.exp_ne_zero _
  have pn : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have powp : (p : ℂ)^d = (p : ℂ)^(d-1)*p := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have phase (z : ℂ) : -((1/p^(d-1) : ℝ) : ℂ)*(B*z)^d + ((2*Real.pi : ℝ) : ℂ)*I*(B*z) =
      ((d-1 : ℕ) : ℂ)*A + (-((p : ℂ)/u^2)*universalPoly d z) := by
    rw [← crit,eu,div_inv_eq_mul]
    simp only [B,A,universalPoly,mul_pow,powp,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow]
    have powc : c^(d-1)*c = c^d := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    field_simp [pn]
    linear_combination (d : ℂ)*z*powc
  let F (z : ℂ) := Q (B*z)/(B*E)
  have dF (z : ℂ) : HasDerivAt F (cexp (-((p : ℂ)/u^2)*universalPoly d z)) z := by
    convert (((dQ _).comp z ((hasDerivAt_id z).const_mul B)).div_const (B*E)) using 1
    · rfl
    · simp only [id_eq,mul_one]
      rw [phase,Complex.exp_add]; dsimp [E]; field_simp
  have h := (lim p hp F dF).const_mul (B*E)
  have sqp : (Real.sqrt p : ℂ)^2 = (p : ℂ) := by exact_mod_cast Real.sq_sqrt hp.le
  have fac : B*E*(k/(Real.sqrt p : ℂ)*raySum K p) =
      cexp (-((modeScale d : ℂ)*saddleAction d s.val)*p)*((c*k)*((Real.sqrt p : ℂ)*raySum K p)) := by
    rw [rate]
    have re : -(-((d-1 : ℕ) : ℂ)*c^d)*(p : ℂ) = ((d-1 : ℕ) : ℂ)*A := by dsimp [A]; ring
    rw [re]
    dsimp [B,E]; field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne']
    rw [← sqp]
  rw [fac] at h
  apply h.congr
  intro t
  change B*E*(Q (B*star (w t))/(B*E)-Q (B*w t)/(B*E)) = _
  rw [mul_sub,mul_div_cancel₀ _ (mul_ne_zero bn en),mul_div_cancel₀ _ (mul_ne_zero bn en)]
  simp [B,c,mul_assoc]

/-- The physical Stokes profile for every even degree at least four. -/
noncomputable def stokesProfileEven (d : ℕ) (hd : 4 ≤ d) (he : Even d) :
    AllDStokesProfile d (by omega) := by
  have hd₃ : 3 ≤ d := by omega
  classical
  apply Classical.choice
  obtain ⟨w,wc,wo,wp,wa,_⟩ := universalPoly_oriented_incident_lifts hd₃
  choose K A hK hK0 hKb hA modes using fun s : Fin (d/2) ↦ unit_saddle_kernel hd₃ s wc wo wp
  refine ⟨evenProfileOfUnitMode hd₃ he K A hK hKb (hK0 _) (hA _) ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  let a := 1/p^(d-1)
  let ω := 2*Real.pi
  have hf : Differentiable ℂ (fun z : ℂ ↦ cexp (-(a : ℂ)*z^d+(ω : ℂ)*I*z)) := by fun_prop
  obtain ⟨Q,hQ⟩ := hf.isExactOn_univ
  have dQ (z : ℂ) := hQ z trivial
  let b := p*unitRadius d
  have hb : 0 < b := mul_pos hp (by unfold unitRadius; positivity)
  let R (t : ℝ) := b*‖w t‖
  have hR : Tendsto R atTop atTop := (tendsto_norm_atTop_iff_cobounded.mpr
    (inverse_ray_escapes d (fun t ht ↦ (wp t ht).1))).const_mul_atTop hb
  have full := even_fourier_from_sectors hd₃ he (a := a) (by dsimp [a]; positivity) ω dQ hR wa
  have limit := tendsto_finsetSum Finset.univ (fun s (_ : s ∈ (Finset.univ : Finset (Fin (d/2)))) ↦ modes s p hp Q dQ)
  apply tendsto_nhds_unique full
  apply limit.congr
  intro t
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro s _
  let α := saddleAngle d s.val
  have polar := Complex.norm_mul_exp_arg_mul_I (w t)
  have lower : (‖w t‖ : ℂ)*cexp (-(↑(w t).arg : ℂ)*I) = star (w t) := by
    simpa only [Complex.star_def,map_mul,Complex.conj_ofReal, ← Complex.exp_conj,Complex.conj_I,mul_neg,neg_mul] using congrArg (starRingEnd ℂ) polar
  have upEq : ((p : ℂ)*(unitRadius d : ℂ)*saddlePoint d s.val)*w t =
      (R t : ℂ)*cexp (((α+(w t).arg : ℝ) : ℂ)*I) := by
    conv_lhs => arg 2; rw [← polar]
    simp only [R,b,Complex.ofReal_mul,Complex.ofReal_add,add_mul,Complex.exp_add,saddlePoint,α]
    ring_nf
  have loEq : ((p : ℂ)*(unitRadius d : ℂ)*saddlePoint d s.val)*star (w t) =
      (R t : ℂ)*cexp (((α-(w t).arg : ℝ) : ℂ)*I) := by
    rw [← lower]
    push_cast
    simp only [R,b,Complex.ofReal_mul,sub_mul,Complex.exp_sub,neg_mul,Complex.exp_neg,saddlePoint,α]
    ring_nf
  change Q (_*star (w t))-Q (_*w t) = _
  rw [upEq,loEq]

/-- Differential transcendence for the theta series of every even degree at least four. -/
theorem theta_even_non_ade (d : ℕ) (hd : 4 ≤ d) (he : Even d) :
    AlgebraicIndependent ℂ (thetaDCoordinates d) :=
  theta_d_marked_wave_non_ade (by omega) (stokesProfileEven d hd he)

/-- Unit-frequency endpoint phase after putting the oscillation on the positive
imaginary axis. Frequencies are restored by real dilation. -/
noncomputable def endpointPhase (d : ℕ) (z : ℂ) := z - I*z^d

private theorem endpoint_derivative (d : ℕ) (z : ℂ) :
    HasDerivAt (endpointPhase d) (1-I*((d : ℂ)*z^(d-1))) z :=
  (hasDerivAt_id z).sub ((hasDerivAt_pow d z).const_mul I)

private theorem endpoint_regular {d : ℕ} (hd : 3 ≤ d) {z : ℂ}
    (hr : (endpointPhase d z).im = 0) : deriv (endpointPhase d) z ≠ 0 := by
  rw [(endpoint_derivative d z).deriv]
  intro eqn
  have eq1 := sub_eq_zero.mp eqn
  have power : z^(d-1)*z = z^d := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have critical : (d : ℂ)*endpointPhase d z = ((d : ℂ)-1)*z := by
    unfold endpointPhase
    linear_combination z*eqn - I*(d : ℂ)*power.symm
  have him := congrArg Complex.im critical
  simp [Complex.mul_im,Complex.sub_re,Complex.sub_im,hr] at him
  have hz : z.im = 0 := by
    have hn : (d : ℝ)-1 ≠ 0 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    simpa [hn] using him
  have hreal : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz)
  rw [hreal] at eq1
  have h := congrArg Complex.re eq1
  simp [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,Complex.mul_re] at h

/-- The endpoint sheet starting at zero exists along the whole real phase axis.
Its Jacobian has an exact rational expression and equals one at the origin. -/
theorem endpoint_inverse_on_real {d : ℕ} (hd : 3 ≤ d) :
    ∃ g : ℝ → ℂ, g 0 = 0 ∧ AnalyticOnNhd ℝ g univ ∧
      (∀ v : ℝ, endpointPhase d (g v) = v) ∧
      ∀ v : ℝ, HasDerivAt g (1-I*((d : ℂ)*(g v)^(d-1)))⁻¹ v := by
  let P : Polynomial ℂ := Polynomial.X - Polynomial.C I * Polynomial.X ^ d
  have he : P.eval = endpointPhase d := by ext z : 1; simp [P,endpointPhase]
  have hz : endpointPhase d 0 = 0 := by simp [endpointPhase, show d ≠ 0 by omega]
  let incl : C(ℝ,ℂ) := ⟨Complex.ofReal, Complex.continuous_ofReal⟩
  obtain ⟨g,⟨g0,hg⟩,_⟩ := P.isCoveringMapOn_eval.existsUnique_continuousMap_lifts incl
    (a₀ := 0) (e₀ := 0) (by change P.eval 0 = (0 : ℂ); exact (congrFun he 0).trans hz) (by
      intro r
      rintro ⟨w,hw,ew⟩
      have ep : endpointPhase d w = r := by exact (congrFun he w).symm.trans ew
      apply endpoint_regular hd (z := w) (by simp [ep])
      rw [← he,(P.hasDerivAt w).deriv]
      exact hw)
  have inv (v : ℝ) : endpointPhase d (g v) = v := by simpa [he,incl] using congrFun hg v
  have ag (v : ℝ) : AnalyticAt ℝ (⇑g) v := by
    have ha : AnalyticAt ℂ (endpointPhase d) (g v) := by unfold endpointPhase; fun_prop
    have hn := endpoint_regular hd (z := g v) (by simp [inv])
    have hl := ha.analyticAt_localInverse hn
    rw [inv] at hl
    apply (hl.restrictScalars.comp (Complex.ofRealCLM.analyticAt v)).congr
    have near := g.continuous.continuousAt.eventually (ha.hasStrictDerivAt.eventually_left_inverse hn)
    filter_upwards [near] with t ht
    simpa only [inv,Function.comp_apply] using ht
  refine ⟨g,g0,fun v _ ↦ ag v,inv,fun v ↦ ?_⟩
  have hg' := (ag v).differentiableAt.hasDerivAt
  have comp := (endpoint_derivative d (g v)).scomp v hg'
  have eqn : endpointPhase d ∘ g = Complex.ofReal := funext inv
  rw [eqn] at comp
  have mul := comp.unique (Complex.ofRealCLM.hasDerivAt (x := v))
  change deriv (⇑g) v * (1-I*((d : ℂ)*(g v)^(d-1))) = 1 at mul
  have hn := endpoint_regular hd (z := g v) (by simp [inv])
  rw [(endpoint_derivative d _).deriv] at hn
  exact (eq_inv_of_mul_eq_one_left mul) ▸ hg'

/-- A half-line mode on any of the upper decay-sector center rays. The
direction factor is the complex Jacobian of the parametrization. -/
noncomputable def valleyMode (d : ℕ) (a ω : ℝ) (j : ℕ) : ℂ :=
  let η := cexp (((2*Real.pi*j/d : ℝ) : ℂ)*I)
  ∫ x in Ioi (0 : ℝ), η * cexp (-(a : ℂ)*(η*x)^d + (ω : ℂ)*I*(η*x))

private theorem valley_primitive_limit {d : ℕ} (hd : 3 ≤ d) {a ω : ℝ} (ha : 0 < a) (hω : 0 ≤ ω)
    (j : ℕ) (hj : j ≤ d/2) {F : ℂ → ℂ}
    (hF : ∀ z, HasDerivAt F (cexp (-(a : ℂ)*z^d+(ω : ℂ)*I*z)) z)
    {R : ℝ → ℝ} (hR : Tendsto R atTop atTop) :
    Tendsto (fun t ↦ F (sectorRay (R t) (2*Real.pi*j/d)) - F 0) atTop (𝓝 (valleyMode d a ω j)) := by
  let β := 2*Real.pi*j/d
  let η := cexp ((β : ℂ)*I)
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hp : η^d = 1 := by
    unfold η β
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul_two_pi_mul_I j]
    congr 1
    push_cast
    field_simp [show (d : ℂ) ≠ 0 by exact_mod_cast hd'.ne']
  have hn := Complex.norm_eq_one_of_pow_eq_one hp (show d ≠ 0 by omega)
  have him : 0 ≤ η.im := by
    rw [show η = cexp ((β : ℂ)*I) by rfl,Complex.exp_ofReal_mul_I_im]
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [β]; positivity)
    apply (div_le_iff₀ hd').mpr
    have : 2*(j : ℝ) ≤ d := by exact_mod_cast (show 2*j ≤ d by omega)
    nlinarith [mul_le_mul_of_nonneg_left this Real.pi_pos.le]
  let f (x : ℝ) := η * cexp (-(a : ℂ)*(η*x)^d + (ω : ℂ)*I*(η*x))
  have hg : IntegrableOn (fun x : ℝ ↦ Real.exp (-a*x^d)) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    have h := _root_.integral_exp_neg_mul_rpow (p := (d : ℝ)) hd' ha
    simp only [Real.rpow_natCast] at h
    rw [h]
    exact (mul_pos (Real.rpow_pos_of_pos ha _) (Real.Gamma_pos_of_pos (by positivity))).ne'
  have hi : IntegrableOn f (Ioi 0) := by
    apply hg.mono' (by dsimp [f]; fun_prop)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    change 0 < x at hx
    simp only [f,norm_mul,hn,one_mul,Complex.norm_exp,Real.exp_le_exp,Complex.add_re,
      neg_mul,Complex.neg_re,mul_pow,hp,one_mul,← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.ofReal_re]
    simp [Complex.mul_re,Complex.mul_im]
    exact mul_nonneg hω (mul_nonneg him hx.le)
  have lim := intervalIntegral_tendsto_integral_Ioi 0 hi hR
  apply lim.congr
  intro t
  have eqn : (∫ x in 0..R t, f x) = F (η*(R t : ℂ)) - F (η*(0 : ℝ)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ F (η*x))
    · intro x _
      simpa [f,smul_eq_mul,Function.comp_def] using (hF (η*x)).scomp x ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul η)
    · exact (by dsimp [f]; fun_prop : Continuous f).intervalIntegrable ..
  simpa [sectorRay,η,β,mul_comm] using eqn

/-- For an odd degree the saddle chain leaves exactly one sector-center
half-line integral. This formula is for the physical unit-frequency mode. -/
theorem odd_unit_mode_with_endpoint {d : ℕ} (hd : 3 ≤ d) (_ho : Odd d) :
    ∃ (K : Fin ((d+1)/4) → ℝ → ℂ) (A : Fin ((d+1)/4) → ℂ),
      (∀ s, AnalyticOnNhd ℝ (K s) (Ici 0) ∧ K s 0 ≠ 0 ∧ (∀ t, 0 ≤ t → ‖K s t‖ ≤ 1) ∧ A s ≠ 0) ∧
      ∀ p : ℝ, 0 < p →
        valleyMode d (1/p^(d-1)) (2*Real.pi) 0 =
          valleyMode d (1/p^(d-1)) (2*Real.pi) ((d+1)/4) +
          ∑ s, cexp (-((modeScale d : ℂ)*saddleAction d s.val)*p) *
            (A s * ((Real.sqrt p : ℂ)*raySum (K s) p)) := by
  classical
  let m := (d+1)/4
  have hm : m ≤ d/2 := by dsimp [m]; omega
  obtain ⟨w,wc,wo,wp,wa,_⟩ := universalPoly_oriented_incident_lifts hd
  choose K A hK hK0 hKb hA modes using fun s : Fin m ↦
    unit_saddle_kernel hd (⟨s.val,s.isLt.trans_le hm⟩ : Fin (d/2)) wc wo wp
  refine ⟨K,A,fun s ↦ ⟨hK s,hK0 s,hKb s,hA s⟩, fun p hp ↦ ?_⟩
  let a := 1/p^(d-1)
  let ω := 2*Real.pi
  have hω : 0 ≤ ω := by dsimp [ω]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hf : Differentiable ℂ (fun z : ℂ ↦ cexp (-(a : ℂ)*z^d+(ω : ℂ)*I*z)) := by fun_prop
  obtain ⟨Q,hQ⟩ := hf.isExactOn_univ
  have dQ (z : ℂ) := hQ z trivial
  let b := p*unitRadius d
  let R (t : ℝ) := b*‖w t‖
  have hb : 0 < b := mul_pos hp (by unfold unitRadius; positivity)
  have hR : Tendsto R atTop atTop := (tendsto_norm_atTop_iff_cobounded.mpr
    (inverse_ray_escapes d (fun t ht ↦ (wp t ht).1))).const_mul_atTop hb
  let V (t : ℝ) (k : ℕ) := Q (sectorRay (R t) (2*Real.pi*k/d))
  have oneTerm (s : Fin m) : Tendsto (fun t ↦ V t s.val - V t (s.val+1)) atTop
      (𝓝 (cexp (-((modeScale d : ℂ)*saddleAction d s.val)*p)*(A s*((Real.sqrt p : ℂ)*raySum (K s) p)))) := by
    obtain ⟨lo,hi⟩ := saddle_sector_labels hd (s.isLt.trans_le hm)
    have l := sector_ray_approx hd ha ω dQ hR (tendsto_const_nhds.sub wa) s.val lo
    have u := sector_ray_approx hd ha ω dQ hR (tendsto_const_nhds.add wa) (s.val+1) (by simpa using hi)
    have h := ((modes s p hp Q dQ).sub l).add u
    simp only [sub_zero,add_zero] at h
    apply h.congr
    intro t
    let α := saddleAngle d s.val
    have polar := Complex.norm_mul_exp_arg_mul_I (w t)
    have lower : (‖w t‖ : ℂ)*cexp (-(↑(w t).arg : ℂ)*I) = star (w t) := by
      simpa only [Complex.star_def,map_mul,Complex.conj_ofReal, ← Complex.exp_conj,Complex.conj_I,mul_neg,neg_mul] using congrArg (starRingEnd ℂ) polar
    have upEq : ((p : ℂ)*(unitRadius d : ℂ)*saddlePoint d s.val)*w t =
        sectorRay (R t) (α+(w t).arg) := by
      conv_lhs => arg 2; rw [← polar]
      simp only [sectorRay,R,b,Complex.ofReal_mul,Complex.ofReal_add,add_mul,Complex.exp_add,saddlePoint,α]
      ring_nf
    have loEq : ((p : ℂ)*(unitRadius d : ℂ)*saddlePoint d s.val)*star (w t) =
        sectorRay (R t) (α-(w t).arg) := by
      rw [← lower]
      dsimp only [sectorRay]; push_cast
      simp only [R,b,Complex.ofReal_mul,sub_mul,Complex.exp_sub,neg_mul,Complex.exp_neg,saddlePoint,α]
      ring_nf
    rw [upEq,loEq]
    dsimp [α,V]
    abel
  have total := tendsto_finsetSum Finset.univ (fun s _ ↦ oneTerm s)
  have end0 := valley_primitive_limit hd ha hω 0 (by omega) dQ hR
  have endm := valley_primitive_limit hd ha hω m hm dQ hR
  have phys := endm.add total
  apply tendsto_nhds_unique end0
  apply phys.congr
  intro t
  change _ + (∑ s : Fin m, (V t s.val-V t (s.val+1))) = _
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ V t k - V t (k+1)), Finset.sum_range_sub']
  change (V t m-Q 0)+(V t 0-V t m) = V t 0-Q 0
  abel

private noncomputable def absProfile (d : ℕ) (a x : ℝ) : ℂ := Real.exp (-a*|x|^d)

private theorem absProfile_smooth {d : ℕ} (hd : 3 ≤ d) (ho : Odd d) (a : ℝ) :
    ContDiff ℝ 2 (absProfile d a) := by
  have h₁ : deriv (fun x : ℝ ↦ |x|^3) = fun x ↦ 3*(x*|x|) := funext fun x ↦ by simpa [mul_assoc] using (Physical.deriv_abs_cube x).deriv
  have h₂ (x : ℝ) := (Physical.deriv_signed_sq x).const_mul 3
  have cube : ContDiff ℝ 2 (fun x : ℝ ↦ |x|^3) := by
    rw [show (2 : WithTop ℕ∞) = 1+1 by rfl,contDiff_succ_iff_deriv,h₁,contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (Physical.deriv_abs_cube x).differentiableAt,by simp,
      fun x ↦ (h₂ x).differentiableAt,?_⟩
    have e : deriv (fun x : ℝ ↦ 3*(x*|x|)) = fun x ↦ 3*(2*|x|) := funext fun x ↦ (h₂ x).deriv
    rw [e]; fun_prop
  have e : (fun x : ℝ ↦ |x|^d) = fun x ↦ x^(d-3)*|x|^3 := by
    have he : Even (d-3) := by rcases ho with ⟨m,hm⟩; exact ⟨(d-3)/2,by omega⟩
    funext x
    rw [← he.pow_abs,← pow_add,Nat.sub_add_cancel hd]
  have h : ContDiff ℝ 2 (fun x : ℝ ↦ |x|^d) := e ▸ (contDiff_id.pow _).mul cube
  exact Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul h).exp)

private theorem absProfile_fourier_decay {d : ℕ} (hd : 3 ≤ d) (ho : Odd d) {a : ℝ} (ha : 0 < a) :
    Asymptotics.IsBigO (cocompact ℝ) (𝓕 (absProfile d a)) (fun x : ℝ ↦ |x| ^ (-(2 : ℝ))) := by
  let f (x : ℝ) := Real.exp (-a*x^d)
  let c := -a*(d : ℝ)
  have df (x : ℝ) : HasDerivAt f (c*x^(d-1)*f x) x := by
    convert ((hasDerivAt_pow d x).const_mul (-a)).exp using 1
    dsimp [c,f]; ring
  have ddf (x : ℝ) : HasDerivAt (fun y ↦ c*y^(d-1)*f y)
      ((c^2*x^((d-1)+(d-1)) + c*((d-1 : ℕ) : ℝ)*x^(d-1-1))*f x) x := by
    convert ((hasDerivAt_pow (d-1) x).const_mul c).mul (df x) using 1
    rw [pow_add]; ring
  have d1 : deriv (evenProfile d a) = fun x ↦ ((c*x^(d-1)*f x : ℝ) : ℂ) :=
    funext fun x ↦ (df x).ofReal_comp.deriv
  have der (x : ℝ) (hx : 0 < x) (k : ℕ) :
      iteratedDeriv k (absProfile d a) x = iteratedDeriv k (evenProfile d a) x :=
    Filter.EventuallyEq.iteratedDeriv_eq k ((lt_mem_nhds hx).mono fun y hy ↦ by simp [absProfile,evenProfile,abs_of_pos hy])
  have refl (k : ℕ) (x : ℝ) : ‖iteratedDeriv k (absProfile d a) x‖ =
      ‖iteratedDeriv k (absProfile d a) |x|‖ := by
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]
    have e : (fun y ↦ absProfile d a (-y)) = absProfile d a := by ext y; simp [absProfile]
    have eqn := iteratedDeriv_comp_neg k (absProfile d a) x
    rw [e] at eqn
    rw [eqn,norm_smul,abs_of_neg h]
    simp
  have smooth := absProfile_smooth hd ho a
  apply Physical.decay_of_bound
  apply Real.one_add_sq_mul_norm_fourier_le smooth
  intro k hk
  have meas : AEStronglyMeasurable (iteratedDeriv k (absProfile d a)) volume := (smooth.continuous_iteratedDeriv k (by exact_mod_cast hk : (k : WithTop ℕ∞) ≤ 2)).aestronglyMeasurable
  have ae : ∀ᵐ x : ℝ, x ≠ 0 := volume.ae_ne 0
  interval_cases k
  · rw [iteratedDeriv_zero]
    apply ((abs_moment hd ha 0).ofReal (𝕜 := ℂ)).congr
    exact ae_of_all _ fun x ↦ by simp [absProfile]
  · apply ((abs_moment hd ha (d-1)).const_mul |c|).mono' meas
    filter_upwards [ae] with x hx
    rw [refl,der _ (abs_pos.mpr hx),iteratedDeriv_one,d1]
    simp only [f,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow,abs_abs,abs_of_pos (Real.exp_pos _),mul_assoc,le_refl]
  · apply (((abs_moment hd ha ((d-1)+(d-1))).const_mul (c^2)).add
      ((abs_moment hd ha (d-1-1)).const_mul |c*((d-1 : ℕ) : ℝ)|)).mono' meas
    filter_upwards [ae] with x hx
    rw [refl,der _ (abs_pos.mpr hx),iteratedDeriv_succ,iteratedDeriv_one,d1,(ddf _).ofReal_comp.deriv]
    simp only [f,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    have h := abs_add_le (c^2*|x|^((d-1)+(d-1))) (c*((d-1 : ℕ) : ℝ)*|x|^(d-1-1))
    simp only [abs_mul,abs_pow,abs_abs,sq_abs] at h
    simp only [Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_right h (Real.exp_pos (-a*|x|^d)).le]

private theorem absProfile_fourier (d : ℕ) (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) (w : ℝ) :
    𝓕 (absProfile d a) w = valleyMode d a (2*Real.pi*w) 0 + valleyMode d a (-2*Real.pi*w) 0 := by
  let f (x : ℝ) := Complex.exp (↑(-2*Real.pi*x*w)*I) * absProfile d a x
  have hi : Integrable f := by
    apply (abs_moment hd ha 0).mono' (by dsimp [f,absProfile]; fun_prop)
    exact ae_of_all _ fun x ↦ by simp [f,absProfile,Complex.norm_exp,-Complex.ofReal_pow]
  rw [Real.fourier_real_eq_integral_exp_smul]
  change ∫ x, f x = _
  rw [← integral_add_compl (s := Iic (0:ℝ)) measurableSet_Iic hi,compl_Iic,
    ← show (∫ x in Ioi (0:ℝ), f (-x)) = ∫ x in Iic 0, f x by simp]
  congr 1 <;> apply setIntegral_congr_fun measurableSet_Ioi <;> intro x hx <;>
    simp only [f,absProfile,Nat.cast_zero,mul_zero,zero_div,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,
      abs_neg,abs_of_pos (show 0 < x from hx),Complex.ofReal_exp,← Complex.exp_add] <;> congr 1 <;> push_cast <;> ring

/-- Poisson summation for odd degrees pairs the two half-line Fourier modes;
the regularization cancels their zero-frequency term exactly. -/
theorem odd_regular_fourier {d : ℕ} (hd : 3 ≤ d) (ho : Odd d) {p : ℝ} (hp : 0 < p) :
    regularThetaD d p = ∑' n : ℕ+, (valleyMode d (1/p^(d-1)) (2*Real.pi*n) 0 +
      valleyMode d (1/p^(d-1)) (-2*Real.pi*n) 0) := by
  let a := 1/p^(d-1)
  have ha : 0 < a := by dsimp [a]; positivity
  let f := absProfile d a
  have hf := (absProfile_smooth hd ho a).continuous
  have h₁ : Asymptotics.IsBigO (cocompact ℝ) f (fun x : ℝ ↦ |x| ^ (-(2 : ℝ))) := by
    apply Physical.decay_of_bound (C := 2+1/a)
    intro x
    simp only [f,absProfile,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-a*|x|^d) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha.le (pow_nonneg (abs_nonneg x) d)])
    by_cases hx : |x| ≤ 1
    · have hx' := pow_le_one₀ (n := 2) (abs_nonneg x) hx
      rw [sq_abs] at hx'
      nlinarith [mul_le_mul_of_nonneg_right hx' (Real.exp_pos (-a*|x|^d)).le,one_div_pos.mpr ha]
    · have h₁ : x^2 ≤ |x|^d := by rw [← sq_abs]; exact pow_le_pow_right₀ (le_of_not_ge hx) (by omega)
      have h₂ : x^2*Real.exp (-a*|x|^d) ≤ 1/a := by
        rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) ha]
        nlinarith [mul_le_mul_of_nonneg_left h₁ ha.le,Real.add_one_le_exp (a*|x|^d)]
      linarith
  have h₂ := absProfile_fourier_decay hd ho ha
  have hsum (g : ℝ → ℂ) (h : Asymptotics.IsBigO (cocompact ℝ) g (fun x : ℝ ↦ |x| ^ (-(2 : ℝ)))) :
      Summable (fun n : ℤ ↦ g n) := summable_of_isBigO
    (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2)) (h.comp_tendsto Int.tendsto_coe_cofinite)
  have hpoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay hf (by norm_num : (1:ℝ)<2) h₁ h₂ 0
  simp only [zero_add,QuotientAddGroup.mk_zero,fourier_eval_zero,mul_one] at hpoisson
  have ep : (fun n : ℤ ↦ f n).Even := by intro n; simp [f,absProfile]
  have ef : (fun n : ℤ ↦ 𝓕 f n).Even := by intro n; simp [f,absProfile_fourier d hd ha,add_comm]
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat ep (hsum f h₁),
      tsum_int_eq_zero_add_two_mul_tsum_pnat ef (hsum _ h₂)] at hpoisson
  have hnat := tsum_zero_pnat_eq_tsum_nat (summable_int_iff_summable_nat_and_neg.mp (hsum f h₁)).1
  have hz : valleyMode d a 0 0 = ((a ^ (-(1:ℝ)/d) * Real.Gamma (1+1/d) : ℝ) : ℂ) := by
    have h := _root_.integral_exp_neg_mul_rpow (p := (d : ℝ)) (by exact_mod_cast (show 0 < d by omega)) ha
    simp only [Real.rpow_natCast] at h
    rw [← add_comm (1/d : ℝ) 1,← h,← integral_complex_ofReal]
    simp [valleyMode]
  have hf0 : f 0 = 1 := by simp [f,absProfile,show d ≠ 0 by omega]
  have transform (w : ℝ) : 𝓕 f w = _ := absProfile_fourier d hd ha w
  simp only [Int.cast_natCast,Int.cast_zero,transform,mul_zero,hz,two_nsmul] at hpoisson
  simp only [Int.cast_natCast,Int.cast_zero,Nat.cast_zero] at hnat
  rw [hf0] at hnat hpoisson
  have fn (n : ℕ) : f n = (Real.exp (-a*(n:ℝ)^d) : ℂ) := by simp [f,absProfile]
  change (∑' n : ℕ, (Real.exp (-a*(n:ℝ)^d) : ℂ)) - (1/2+_) = _
  simp_rw [← fn]
  rw [← hnat]
  change _ = ∑' n : ℕ+, (valleyMode d a (2*Real.pi*n) 0 + valleyMode d a (-2*Real.pi*n) 0)
  linear_combination hpoisson/2

/-- The odd-degree background is the sum of the paired physical endpoint
integrals. Pairing occurs inside the series, before the frequency sum. -/
noncomputable def oddEndpointBackground (d : ℕ) (p : ℝ) : ℂ :=
  ∑' n : ℕ+, let e := valleyMode d (1/p^(d-1)) (2*Real.pi*n) ((d+1)/4)
             e + star e

private theorem valley_mode_scale {d : ℕ} (hd : 3 ≤ d) (p : ℝ) (n : ℕ+) (j : ℕ) :
    let s := rAction d n
    valleyMode d (1/p^(d-1)) (2*Real.pi*n) j =
      (n : ℝ)⁻¹ • valleyMode d (1/(s*p)^(d-1)) (2*Real.pi) j := by
  intro s
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.property
  have hs : s^(d-1) = (n : ℝ)^d := by
    dsimp [s,rAction]
    rw [← Real.rpow_mul_natCast hn.le, div_mul_cancel₀ _ (by exact_mod_cast (show d-1 ≠ 0 by omega)), Real.rpow_natCast]
  let η := cexp (((2*Real.pi*j/d : ℝ) : ℂ)*I)
  let f (y : ℝ) := η*cexp (-((1/(s*p)^(d-1) : ℝ) : ℂ)*(η*y)^d+((2*Real.pi : ℝ) : ℂ)*I*(η*y))
  have h := integral_comp_mul_left_Ioi' f 0 hn
  simp only [mul_zero] at h
  change _ = (n : ℝ)⁻¹ • ∫ x in Ioi (0:ℝ), f x
  rw [← h,inv_smul_smul₀ hn.ne']
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  dsimp only [f,valleyMode]
  change η * _ = η * _
  congr 2
  rw [mul_pow s p,hs]
  dsimp [η]
  push_cast
  have hnC : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  push_cast at hnC
  simp only [mul_pow]
  field_simp

private theorem valley_zero_conj (d : ℕ) (a ω : ℝ) :
    valleyMode d a (-ω) 0 = star (valleyMode d a ω 0) := by
  unfold valleyMode
  change _ = (starRingEnd ℂ) _
  rw [← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  simp [← Complex.exp_conj]

/-- A physical endpoint with these three jet properties is exactly the
background accepted by the marked-wave theorem. -/
def EndpointJets (B : ℝ → ℂ) : Prop :=
  (∀ j, ∀ᶠ p : ℝ in atTop, DifferentiableAt ℝ (iteratedDeriv j B) p) ∧
  (∀ j, ∃ (C : ℝ) (L : ℕ), 0 ≤ C ∧ ∀ᶠ p : ℝ in atTop, ‖iteratedDeriv j B p‖ ≤ C*p^L) ∧
  ∀ j, PowerClass 0 (iteratedDeriv j B)

/-- The sole assumption concerns the explicitly defined physical endpoint
background. All saddle kernels and the physical reconstruction are supplied. -/
theorem theta_odd_non_ade_of_endpoint {d : ℕ} (hd : 3 ≤ d) (ho : Odd d)
    (hbg : EndpointJets (oddEndpointBackground d)) : AlgebraicIndependent ℂ (thetaDCoordinates d) := by
  classical
  let m := (d+1)/4
  let S := Fin m × Bool
  let first : S := (⟨0,by dsimp [m]; omega⟩,false)
  let dir (s : S) := if s.2 then star (saddleAction d s.1.val) else saddleAction d s.1.val
  have member (s : S) : dir s ∈ activeSaddles d := by
    simp only [activeSaddles,Nat.not_even_iff_odd.mpr ho,ite_false,Finset.mem_union]
    unfold dir; split
    · exact Or.inr (Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr s.1.isLt,rfl⟩)
    · exact Or.inl (Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr s.1.isLt,rfl⟩)
  have principal (s : S) (hs : s ≠ first) : dir s ≠ principalSaddle d := by
    rintro eqn
    obtain ⟨s,b⟩ := s
    have neg (k : Fin m) : (saddleAction d k.val).im < 0 := by
      obtain ⟨hpos,hlt⟩ := odd_active_angle_lt_pi_div_two hd ho k.isLt
      rw [saddleAction_im hd]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast (show 0 < d-1 by omega)))
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hlt⟩)
    cases b
    · change saddleAction d s.val = saddleAction d 0 at eqn
      have e := saddleAction_im_inj hd (ℓ₁ := s.val) (ℓ₂ := 0) (by have := s.isLt; dsimp [m] at this; omega) (by omega) (congrArg Complex.im eqn)
      exact hs (Prod.ext (Fin.ext e) rfl)
    · have im := congrArg Complex.im eqn
      change (star (saddleAction d s.val)).im = (saddleAction d first.1.val).im at im
      rw [Complex.star_def,Complex.conj_im] at im
      linarith [neg s,neg first.1]
  obtain ⟨K,A,props,unit⟩ := odd_unit_mode_with_endpoint hd ho
  let k₀ (s : S) (u : ℝ) := if s.2 then star (K s.1 u) else K s.1 u
  let a₀ (s : S) := if s.2 then star (A s.1) else A s.1
  let scale (n : ℕ+) := rAction d n
  have hd₁ : (0 : ℝ) < (d-1 : ℕ) := by exact_mod_cast (show 0 < d-1 by omega)
  have hn₁ (n : ℕ+) : 1 ≤ (n : ℝ) := by exact_mod_cast n.property
  have hs₁ (n : ℕ+) : 1 ≤ scale n := Real.one_le_rpow (hn₁ n) (by positivity)
  have hs (n : ℕ+) : 0 < scale n := zero_lt_one.trans_le (hs₁ n)
  let factor (n : ℕ+) := Real.sqrt (scale n)/(n : ℝ)
  have fc (n : ℕ+) : 0 < factor n := div_pos (Real.sqrt_pos.mpr (hs n)) (zero_lt_one.trans_le (hn₁ n))
  have fle (n : ℕ+) : factor n ≤ 1 := by
    apply (div_le_one (zero_lt_one.trans_le (hn₁ n))).mpr
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    have hratio : (d : ℝ)/(d-1 : ℕ) ≤ 2 := by
      apply (div_le_iff₀ hd₁).mpr
      rw [Nat.cast_sub (by omega),Nat.cast_one]
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    simpa [scale,rAction] using Real.rpow_le_rpow_of_exponent_le (hn₁ n) hratio
  let κ (s : S) (n : ℕ+) (u : ℝ) := k₀ s (u/scale n)
  let coef (s : S) (n : ℕ+) := (factor n : ℂ)*a₀ s
  let budget := ∑ s : S, ‖a₀ s‖
  have bp : 0 ≤ budget := Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
  have cb (s : S) (n : ℕ+) : ‖coef s n‖ ≤ budget := by
    simp only [coef,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (fc n)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (fle n)).trans (Finset.single_le_sum (fun i _ ↦ norm_nonneg (a₀ i)) (Finset.mem_univ s))
  have kb (s : S) (n : ℕ+) (u : ℝ) (hu : 0 ≤ u) : ‖κ s n u‖ ≤ 1 := by
    have h := (props s.1).2.2.1 _ (div_nonneg hu (hs n).le)
    dsimp [κ,k₀]; split <;> simpa using h
  have an (s : S) (n : ℕ+) : AnalyticOnNhd ℝ (κ s n) (Ici 0) := by
    intro x hx
    have h := ((props s.1).1 _ (div_nonneg hx (hs n).le)).comp (f := fun y : ℝ ↦ y/scale n)
      (show AnalyticAt ℝ (fun y : ℝ ↦ y/scale n) x from analyticAt_id.div analyticAt_const (hs n).ne')
    dsimp [κ,k₀]; split
    · exact (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp h
    · exact h
  have ratePos (s : S) : 0 < ((modeScale d : ℂ)*dir s).re := by
    rw [Complex.re_ofReal_mul]; exact mul_pos (modeScale_pos hd) (activeSaddles_re_pos hd (member s))
  let W (s : S) := allDWaveJet d hd _ (ratePos s) (κ s) (fun n u hu ↦ kb s n u hu.le) (coef s) budget bp (cb s) 0
  apply theta_d_marked_wave_non_ade hd
  refine { Saddle := S, principal := first, saddleDir := dir, saddleDir_mem := member,
           saddleDir_principal := rfl, saddleDir_ne_principal := principal,
           kernel := κ, kernel_analytic := an, kernel_bound := kb,
           kernel_principal_zero := fun n ↦ by simpa [κ,k₀,first] using (props first.1).2.1,
           pref := coef, prefBound := budget, prefBound_nonneg := bp, pref_bound := cb,
           pref_principal_ne_zero := fun n ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr (fc n).ne') (by simpa [a₀,first] using (props first.1).2.2.2),
           bg := oddEndpointBackground d, bg_diff := hbg.1, bg_bound := hbg.2.1, bg_powerClass := hbg.2.2, regular_eq := ?_ }
  have hall := Filter.eventually_all.mpr fun s : S ↦ (W s).norm_summable
  filter_upwards [eventually_gt_atTop (0 : ℝ),hall] with p hp hw
  let a := 1/p^(d-1)
  let θ (n : ℕ+) := 2*Real.pi*(n : ℝ)
  let e (n : ℕ+) := valleyMode d a (θ n) m
  let f (n : ℕ+) := valleyMode d a (θ n) 0
  let unitW (s : Fin m) (y : ℝ) := cexp (-((modeScale d : ℂ)*saddleAction d s.val)*y)*
    (A s*((Real.sqrt y : ℂ)*raySum (K s) y))
  have paired (n : ℕ+) : f n = e n + ∑ s : Fin m, (n : ℝ)⁻¹ • unitW s (scale n*p) := by
    have hx := unit (scale n*p) (mul_pos (hs n) hp)
    dsimp [f,e,a,θ]
    rw [valley_mode_scale hd p n 0,valley_mode_scale hd p n m]
    change _ • valleyMode d _ _ _ = _ • valleyMode d _ _ _ + _
    rw [hx,smul_add,Finset.smul_sum]
    rfl
  have term (s : S) (n : ℕ+) : (W s).term p n = (n : ℝ)⁻¹ •
      (if s.2 then star (unitW s.1 (scale n*p)) else unitW s.1 (scale n*p)) := by
    have sumEq : raySum (k₀ s) (scale n*p) = raySum (κ s n) p := by
      unfold raySum κ
      congr 1
      funext u
      rw [div_div,mul_comm p]
    have mom : raySum (κ s n) p = p • LaplaceWave.moment (κ s n) 0 p := by
      rw [raySum_eq_weighted _ hp]; simp [LaplaceWave.moment]
    have powp : p^(3/2 : ℝ) = Real.sqrt p*p := by
      rw [Real.sqrt_eq_rpow,show (3/2 : ℝ) = 1/2+1 by norm_num,Real.rpow_add hp,Real.rpow_one]
    have conjRay (v : ℝ) : star (raySum (K s.1) v) = raySum (fun t ↦ star (K s.1 t)) v := by
      change (starRingEnd ℂ) (∫ t in Ioi (0:ℝ), Real.exp (-t) • K s.1 (t/v)) = _
      rw [← integral_conj]; unfold raySum; congr 1; funext t; exact star_smul _ _
    have base : (W s).term p n = (n : ℝ)⁻¹ •
      (cexp (-((modeScale d : ℂ)*dir s)*(scale n*p))*(a₀ s*((Real.sqrt (scale n*p) : ℂ)*raySum (k₀ s) (scale n*p)))) := by
      rw [sumEq,mom]
      change cexp (-allDRate d _ n*p)*(coef s n*(p^(3/2 : ℝ) • LaplaceWave.moment _ 0 p)) = _
      rw [powp,Real.sqrt_mul (hs n).le]
      simp only [coef,factor,allDRate,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_div,scale]
      ring_nf
    rw [base]
    congr 1
    cases s with
    | mk i b =>
      cases b
      · simp [dir,a₀,k₀,unitW]
      · simp only [dir,a₀,k₀,unitW,ite_true,star_mul',Complex.star_def,
          Complex.conj_ofReal,← Complex.exp_conj,map_mul,map_neg]
        rw [← Complex.star_def,conjRay,Complex.ofReal_mul]
  have mode (n : ℕ+) : f n + star (f n) = (e n+star (e n)) + ∑ s : S, (W s).term p n := by
    change _ = _ + ∑ s : Fin m × Bool, (W s).term p n
    rw [paired]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool,term,ite_true,ite_false,Bool.false_eq_true,
      star_add,star_sum,star_smul,star_trivial,Finset.sum_add_distrib]
    abel
  have hsum : Summable (fun n : ℕ+ ↦ f n + star (f n)) := by
    have decay := absProfile_fourier_decay hd ho (a := a) (by dsimp [a]; positivity)
    have hint : Summable (fun n : ℤ ↦ 𝓕 (absProfile d a) n) := summable_of_isBigO
      (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2)) (decay.comp_tendsto Int.tendsto_coe_cofinite)
    have inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : ℤ)) := fun x y h ↦ PNat.coe_injective (Int.ofNat_inj.mp h)
    apply (hint.comp_injective inj).congr
    intro n
    simp only [Function.comp_apply,Int.cast_natCast,absProfile_fourier d hd (show 0 < a by dsimp [a]; positivity)]
    apply congrArg₂ (· + ·) rfl
    simpa only [f,θ,neg_mul] using valley_zero_conj d a (θ n)
  have waveSum := summable_sum (s := Finset.univ) (fun (s : S) _ ↦ (hw s).of_norm)
  have endpointSum : Summable (fun n ↦ e n + star (e n)) := (hsum.sub waveSum).congr
    (fun n ↦ by change f n + star (f n) - _ = _; rw [mode]; abel)
  rw [odd_regular_fourier hd ho hp]
  change _ = (∑' n, (e n + star (e n))) + ∑ s : S, ∑' n, (W s).term p n
  rw [← Summable.tsum_finsetSum (fun s _ ↦ (hw s).of_norm),← endpointSum.tsum_add waveSum]
  apply tsum_congr
  intro n
  rw [← mode]
  apply congrArg₂ (· + ·) rfl
  simpa only [f,θ,a,neg_mul] using valley_zero_conj d a (θ n)

/-- A single bounded analytic Laplace density supplies all endpoint derivative
bounds and integer power classes. The scalar absorbs normalization. -/
theorem endpointJets_of_raySum {B F : ℝ → ℂ} {C : ℂ}
    (ha : AnalyticOnNhd ℝ F (Ici 0)) (hb : ∀ u, 0 ≤ u → ‖F u‖ ≤ 1)
    (eqn : B =ᶠ[atTop] fun p ↦ C*raySum F p) : EndpointJets B := by
  let W (j : ℕ) := LaplaceWave.wave F 0 j 1 0
  have derivW (j : ℕ) {p : ℝ} (hp : 2 < p) : HasDerivAt (W j) (W (j+1) p) p :=
    LaplaceWave.deriv_wave (ha.continuousOn.mono Ioi_subset_Ici_self) (fun u hu ↦ hb u hu.le) _ _ _ _ hp
  have localize {f g : ℝ → ℂ} (h : f =ᶠ[atTop] g) : ∀ᶠ p : ℝ in atTop, f =ᶠ[𝓝 p] g := by
    obtain ⟨L,hL⟩ := eventually_atTop.1 h
    exact (eventually_gt_atTop L).mono fun p hp ↦ (lt_mem_nhds hp).mono fun y hy ↦ hL y hy.le
  have jet (j : ℕ) : iteratedDeriv j B =ᶠ[atTop] fun p ↦ C*W j p := by
    induction j with
    | zero =>
      filter_upwards [eqn,eventually_gt_atTop (0 : ℝ)] with p he hp
      simp [W,he,raySum_eq_weighted _ hp,LaplaceWave.wave,LaplaceWave.amplitude,LaplaceWave.moment,Complex.real_smul]
    | succ j ih =>
      filter_upwards [localize ih,eventually_gt_atTop (2 : ℝ)] with p he hp
      rw [iteratedDeriv_succ,he.deriv_eq,((derivW j hp).const_mul C).deriv]
  have amp (j : ℕ) (p : ℝ) : W j p = LaplaceWave.amplitude F 0 j 1 0 p := by simp [W,LaplaceWave.wave]
  refine ⟨fun j ↦ ?_,fun j ↦ ?_,fun j ↦ ?_⟩
  · filter_upwards [localize (jet j),eventually_gt_atTop (2 : ℝ)] with p h hp
    exact ((derivW j hp).const_mul C).differentiableAt.congr_of_eventuallyEq h
  · refine ⟨‖C‖*LaplaceWave.boundConst j 1 0,1,mul_nonneg (norm_nonneg _) (LaplaceWave.bound_nonneg ..),?_⟩
    filter_upwards [jet j,eventually_ge_atTop (1 : ℝ)] with p h hp
    rw [h,amp,norm_mul,pow_one,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa using LaplaceWave.amplitude_bound (fun u hu ↦ hb u hu.le) 0 j 1 0 hp
  · have density : RayDensity F := ⟨ha,1,0,zero_le_one,le_rfl,by simpa using hb⟩
    have pw := (wave_class density 0 j 1 0).reindex (t := 0) 1 (by norm_num)
    apply (class_scale C pw).congr
    filter_upwards [jet j] with p h
    rw [h,amp]

/-- For an odd degree it suffices to normalize its explicit paired endpoint
series as one Laplace transform, at order zero only. -/
theorem theta_odd_non_ade_of_endpoint_laplace {d : ℕ} (hd : 3 ≤ d) (ho : Odd d)
    (h : ∃ (C : ℂ) (F : ℝ → ℂ), AnalyticOnNhd ℝ F (Ici 0) ∧
      (∀ u, 0 ≤ u → ‖F u‖ ≤ 1) ∧ oddEndpointBackground d =ᶠ[atTop] fun p ↦ C*raySum F p) :
    AlgebraicIndependent ℂ (thetaDCoordinates d) := by
  obtain ⟨_,_,ha,hb,eqn⟩ := h
  exact theta_odd_non_ade_of_endpoint hd ho (endpointJets_of_raySum ha hb eqn)

end CubicTheta.AllD
