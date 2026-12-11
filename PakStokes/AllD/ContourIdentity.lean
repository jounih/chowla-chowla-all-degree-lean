module

public import Mathlib.Analysis.Calculus.Deriv.Star
import all PakStokes.AllD.UniversalThimble
import all PakStokes.BetaGammaTransport
import all PakStokes.PhysicalAiry
import all PakStokes.AllD.AllDFormalTransfer
public import PakStokes.AllD.TrackedWaves
import all PakStokes.AllD.BesicovitchCore
import all PakStokes.AllD.ExtremeRayProjection
import all PakStokes.WaveProducts
import all PakStokes.LaplaceWaveJets
public import PakStokes.AllD.GeneralDegreeInstance
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Finite contour deformation for the Fourier phase, and explicit incident sheets
of the quartic on the negative real ray of the normalized critical-value plane. -/

public section
namespace CubicTheta.AllD
open Complex Set Filter MeasureTheory
open scoped Topology Interval

/-- All finite smooth pieces of a Fourier contour use the same primitive.
The endpoints occur in traversal order, so adjacent pieces telescope. -/
theorem fourierContour_primitive (d : ℕ) (a ω : ℝ) :
    ∃ F : ℂ → ℂ, ∀ (γ γ' : ℝ → ℂ) (l r : ℝ),
      (∀ t ∈ uIcc l r, HasDerivAt γ (γ' t) t) →
      ContinuousOn γ' (uIcc l r) →
      (∫ t in l..r, Complex.exp (-(a : ℂ) * γ t ^ d + (ω : ℂ) * I * γ t) * γ' t) =
        F (γ r) - F (γ l) := by
  let f (z : ℂ) := Complex.exp (-(a : ℂ) * z ^ d + (ω : ℂ) * I * z)
  have hf : Differentiable ℂ f := by unfold f; fun_prop
  obtain ⟨F, hF⟩ := hf.isExactOn_univ
  refine ⟨F, fun γ γ' l r hγ hc ↦ ?_⟩
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F ∘ γ)
  · intro t ht
    simpa [f, smul_eq_mul, mul_comm] using (hF (γ t) trivial).scomp t (hγ t ht)
  · exact ((hf.continuous.comp_continuousOn (HasDerivAt.continuousOn hγ)).mul hc).intervalIntegrable

/-- The upper incident quartic sheet in the source plane, parametrized by its
real part x ≥ 1. Complex conjugation gives the lower incident sheet. -/
noncomputable def quarticUpper (x : ℝ) : ℂ :=
  (x : ℂ) + I * ((Real.sqrt (x^2 - 1/x) : ℝ) : ℂ)

private theorem quartic_radicand_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ x^2 - 1/x := by
  have hx0 : 0 < x := by linarith
  have h := one_le_pow₀ hx (n := 3)
  apply sub_nonneg.mpr
  apply (div_le_iff₀ hx0).2
  nlinarith

/-- Both sheets have the same explicitly oriented real phase coordinate. -/
theorem quarticUpper_phase {x : ℝ} (hx : 1 ≤ x) :
    universalPoly 4 (quarticUpper x) = ((3 - 4*x^4 + 1/x^2 : ℝ) : ℂ) := by
  let y := Real.sqrt (x^2 - 1/x)
  have hx0 : x ≠ 0 := by linarith
  have hy : y^2 = x^2 - 1/x := Real.sq_sqrt (quartic_radicand_nonneg hx)
  change universalPoly 4 ((x : ℂ) + I * (y : ℂ)) = _
  unfold universalPoly
  norm_num
  apply Complex.ext
  · simp [pow_succ, Complex.mul_re, Complex.mul_im]
    field_simp [hx0] at hy ⊢
    linear_combination (x*y^2 - 5*x^3 - 1) * hy
  · simp [pow_succ, Complex.mul_re, Complex.mul_im]
    field_simp [hx0] at hy
    linear_combination -4*y * hy

theorem quarticLower_phase {x : ℝ} (hx : 1 ≤ x) :
    universalPoly 4 (star (quarticUpper x)) = ((3 - 4*x^4 + 1/x^2 : ℝ) : ℂ) := by
  simpa [universalPoly] using congrArg (star : ℂ → ℂ) (quarticUpper_phase hx)

/-- A continuous choice of inverse roots on a connected parameter space selects
one holomorphic sheet throughout the open left half-plane. -/
theorem universalPoly_continue_path {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {d : ℕ} (hd : 3 ≤ d) (w : A → ℂ) (hw : Continuous w) (a : A)
    (hleft : ∀ t, (universalPoly d (w t)).re < 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g {z | z.re < 0} ∧
      (∀ z : ℂ, z.re < 0 → universalPoly d (g z) = z) ∧
      Tendsto (fun z ↦ z*(deriv g z)^2) (cocompact ℂ ⊓ 𝓟 {z : ℂ | z.re < 0}) (𝓝 0) ∧
      ∀ t, g (universalPoly d (w t)) = w t := by
  let U := {z : ℂ | z.re < 0}
  let P := universalPoly d
  have hP : Continuous P := by unfold P universalPoly; fun_prop
  obtain ⟨g, hg, hbase, hinv, decay⟩ := universalPoly_branch_weight_decay hd (hleft a)
  refine ⟨g, hg, hinv, decay, ?_⟩
  let f₁ (t : A) : P ⁻¹' U := ⟨g (P (w t)), by
    change (universalPoly d (g (P (w t)))).re < 0
    rw [hinv _ (hleft t)]; exact hleft t⟩
  let f₂ (t : A) : P ⁻¹' U := ⟨w t, hleft t⟩
  have h₁ : Continuous f₁ := Continuous.subtype_mk
    (hg.continuousOn.comp_continuous (hP.comp hw) hleft) _
  have h₂ : Continuous f₂ := hw.subtype_mk _
  have e := (universalPoly_cover_left hd).isCoveringMap_restrictPreimage.eq_of_comp_eq h₁ h₂
    (funext fun t ↦ Subtype.ext (hinv _ (hleft t))) a (Subtype.ext hbase)
  exact fun t ↦ congrArg Subtype.val (congrFun e t)

private theorem continue_chart_ray {d : ℕ} (hd : 3 ≤ d) {v : ℂ → ℂ}
    (hv : AnalyticAt ℂ v 0) (he : ∀ᶠ t in 𝓝 (0 : ℂ), universalPoly d (v t) = t^2)
    (u : ℂ) (hu : (u^2).re < 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g {z | z.re < 0} ∧
      (∀ z : ℂ, z.re < 0 → universalPoly d (g z) = z) ∧
      Tendsto (fun z ↦ z*(deriv g z)^2) (cocompact ℂ ⊓ 𝓟 {z : ℂ | z.re < 0}) (𝓝 0) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, g (((t : ℂ)*u)^2) = v ((t : ℂ)*u) := by
  let ray (t : ℝ) := (t : ℂ)*u
  have hc : Continuous ray := by unfold ray; fun_prop
  have ht : Tendsto ray (𝓝[>] 0) (𝓝 0) := by
    simpa [ray] using ((hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  obtain ⟨b, hb, h⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp
    (ht.eventually (he.and hv.eventually_analyticAt))
  let S := Ioo (0 : ℝ) b
  let : PreconnectedSpace S := Subtype.preconnectedSpace isPreconnected_Ioo
  let w (t : S) := v (ray t)
  have hw : Continuous w := continuous_iff_continuousAt.2 fun t ↦
    ((h t.property).2.continuousAt.comp hc.continuousAt).comp continuous_subtype_val.continuousAt
  have hp (t : S) : universalPoly d (w t) = (ray t)^2 := (h t.property).1
  obtain ⟨g, hg, hi, decay, hm⟩ := universalPoly_continue_path hd w hw
    ⟨b/2, by constructor <;> linarith⟩ (by
      intro t
      rw [hp]
      change (((t.val : ℂ)*u)^2).re < 0
      rw [mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      exact mul_neg_of_pos_of_neg (pow_pos t.property.1 _) hu)
  refine ⟨g, hg, hi, decay, (nhdsGT_basis (0 : ℝ)).eventually_iff.mpr ⟨b, hb, ?_⟩⟩
  intro t ht
  exact (hp ⟨t,ht⟩) ▸ hm ⟨t,ht⟩

/-- One square chart selects inverse branches for every incident ray. Applying
this to u and -u retains the common signed coordinate at the double point. -/
theorem universalPoly_incident_rays {d : ℕ} (hd : 3 ≤ d) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ v 0 = 1 ∧ deriv v 0 ≠ 0 ∧
      ∀ u : ℂ, (u^2).re < 0 →
      ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g {z | z.re < 0} ∧
        (∀ z : ℂ, z.re < 0 → universalPoly d (g z) = z) ∧
        ∀ᶠ t : ℝ in 𝓝[>] 0, g (((t : ℂ)*u)^2) = v ((t : ℂ)*u) := by
  obtain ⟨v,hv,h0,hdv,he⟩ := universalPoly_square_chart hd
  refine ⟨v,hv,h0,hdv,fun u hu ↦ ?_⟩
  obtain ⟨g,hg,hi,_,hm⟩ := continue_chart_ray hd hv he u hu
  exact ⟨g,hg,hi,hm⟩

/-- An even analytic germ descends through the square map. Local inverses off
zero are interchangeable by evenness, and the singularity at zero is removable. -/
private theorem even_analytic_square {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (he : Function.Even f) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ w, H (w^2) = f w := by
  let root (z : ℂ) := z ^ (1/2 : ℂ)
  have hr (z : ℂ) : (root z)^2 = z := by unfold root; rw [← Complex.cpow_mul_nat]; norm_num
  have hr0 : root 0 = 0 := by simp [root]
  have hc : ContinuousAt root 0 :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)
  let H := f ∘ root
  have lift (w s : ℂ) (hs : s^2 = w) : H w = f s := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hr w).trans hs.symm) with h | h
    · exact congrArg f h
    · exact (congrArg f h).trans (he s)
  refine ⟨H, ?_, fun w ↦ lift _ w rfl⟩
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · have near : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ f (root z) :=
      hc.tendsto.eventually (by rw [hr0]; exact hf.eventually_analyticAt)
    filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hfz hn
    have hn' : root z ≠ 0 := fun h ↦ hn (by simpa [h] using (hr z).symm)
    let q (w : ℂ) := w^2
    have hq : AnalyticAt ℂ q (root z) := by unfold q; fun_prop
    have dq : deriv q (root z) ≠ 0 := by simp [q,deriv_fun_pow,hn']
    let g := hq.hasStrictDerivAt.localInverse _ _ _ dq
    have hg : AnalyticAt ℂ g z := hr z ▸ hq.analyticAt_localInverse dq
    have hg0 : g z = root z := by
      simpa only [q,hr] using (HasStrictFDerivAt.localInverse_apply_image .. : g (q (root z)) = root z)
    have inv := hq.hasStrictDerivAt.eventually_right_inverse dq
    change ∀ᶠ w in 𝓝 ((root z)^2), (g w)^2 = w at inv
    rw [hr] at inv
    apply ((hg0 ▸ hfz : AnalyticAt ℂ f (g z)).comp hg).differentiableAt.congr_of_eventuallyEq
    filter_upwards [inv] with w hw
    exact lift w (g w) hw
  · exact (hr0 ▸ hf.continuousAt).comp hc

/-- Removing the square-root Jacobian yields an analytic density at the saddle.
The two oriented half-branches add their signed-coordinate derivatives. -/
theorem universalPoly_density_germ {d : ℕ} (hd : 3 ≤ d) :
    ∃ v H : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ v 0 = 1 ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), universalPoly d (v t) = t^2) ∧
      AnalyticAt ℂ H 0 ∧ H 0 ≠ 0 ∧
      ∀ t, H (t^2) = deriv v t + deriv v (-t) := by
  obtain ⟨v,hv,h0,hdv,he⟩ := universalPoly_square_chart hd
  have hn : AnalyticAt ℂ (fun t ↦ deriv v (-t)) 0 := by
    simpa only [Function.comp_def, id_eq, Pi.neg_apply] using (show AnalyticAt ℂ (deriv v) (-(0 : ℂ)) by simpa using hv.deriv).comp analyticAt_id.neg
  obtain ⟨H,hH,h⟩ := even_analytic_square (hv.deriv.add hn)
    (fun t ↦ by simp [add_comm])
  refine ⟨v,H,hv,h0,he,hH,?_,h⟩
  simpa [← two_mul, hdv] using h 0 |>.trans_ne (by simpa [← two_mul] using mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hdv)

private theorem incident_derivative {v g : ℂ → ℂ} {u : ℂ} (hu : (u^2).re < 0)
    (hv : AnalyticAt ℂ v 0) (hg : AnalyticOnNhd ℂ g {z | z.re < 0})
    (hm : ∀ᶠ t : ℝ in 𝓝[>] 0, g (((t : ℂ)*u)^2) = v ((t : ℂ)*u)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (2*(t : ℂ)*u^2)*deriv g (((t : ℂ)*u)^2) = u*deriv v ((t : ℂ)*u) := by
  let r (t : ℝ) := (t : ℂ)*u
  have hc : Continuous r := by unfold r; fun_prop
  have ht : Tendsto r (𝓝[>] 0) (𝓝 0) := by
    simpa [r] using ((hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  obtain ⟨b,hb,hb'⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hm
  filter_upwards [(nhdsGT_basis 0).mem_of_mem hb,ht.eventually hv.eventually_analyticAt] with t htb hv'
  have hpos := htb.1
  have hl : ((r t)^2).re < 0 := by
    simp only [r,mul_pow,← Complex.ofReal_pow,Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg (pow_pos hpos _) hu
  have hr : HasDerivAt r u t := by simpa [r] using Complex.ofRealCLM.hasDerivAt.mul_const u (x := t)
  have hrg := (hg _ hl).differentiableAt.hasDerivAt.scomp t (hr.pow 2)
  have hrv := hv'.differentiableAt.hasDerivAt.scomp t hr
  have eqn : (fun y ↦ g ((r y)^2)) =ᶠ[𝓝 t] fun y ↦ v (r y) :=
    Filter.mem_of_superset (Ioo_mem_nhds htb.1 htb.2) (fun y hy ↦ hb' hy)
  have e := (hrg.congr_of_eventuallyEq eqn.symm).unique hrv
  simp only [smul_eq_mul,r] at e
  norm_num only [Nat.reduceSub,pow_one,Nat.cast_ofNat] at e
  linear_combination e

private theorem sheet_origin {g v : ℂ → ℂ} (u : ℂ) (hv : ContinuousAt v 0) (h₀ : v 0 = 1)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, g (((t : ℂ)*u)^2) = v ((t : ℂ)*u)) :
    Tendsto (fun r : ℝ ↦ g ((r : ℂ)*u^2)) (𝓝[>] 0) (𝓝 1) := by
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Filter.mem_of_superset (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)
      (fun t ht ↦ Real.sqrt_pos.mpr ht)⟩
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hc : Tendsto (fun r : ℝ ↦ (Real.sqrt r : ℂ)*u) (𝓝[>] 0) (𝓝 0) := by
    have H := (show Continuous (fun t : ℝ ↦ (Real.sqrt t : ℂ)*u) by fun_prop).tendsto (0 : ℝ)
    simpa using H.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply ((h₀ ▸ hv.tendsto).comp hc).congr'
  filter_upwards [hs.eventually h, self_mem_nhdsWithin] with t he ht
  rwa [mul_pow,← Complex.ofReal_pow,Real.sq_sqrt (le_of_lt ht),eq_comm] at he

/-- The weighted difference of the two continued sheet derivatives extends
real analytically across the endpoint of any descent ray. -/
theorem universalPoly_ray_density {d : ℕ} (hd : 3 ≤ d) {u : ℂ} (hu : (u^2).re < 0) :
    ∃ (gPlus gMinus : ℂ → ℂ) (G : ℝ → ℂ),
      (∀ g ∈ ({gPlus,gMinus} : Set (ℂ → ℂ)), AnalyticOnNhd ℂ g {z | z.re < 0} ∧
        (∀ z : ℂ, z.re < 0 → universalPoly d (g z) = z) ∧
        Tendsto (fun r : ℝ ↦ g ((r : ℂ)*u^2)) (𝓝[>] 0) (𝓝 1)) ∧
      AnalyticOnNhd ℝ G (Ici 0) ∧ G 0 ≠ 0 ∧ Tendsto G atTop (𝓝 0) ∧
      ∀ r : ℝ, 0 < r → G r = (2*u*(Real.sqrt r : ℂ)) *
        (deriv gPlus ((r : ℂ)*u^2) - deriv gMinus ((r : ℂ)*u^2)) := by
  classical
  obtain ⟨v,H,hv,hv₀,he,hH,h₀,hs⟩ := universalPoly_density_germ hd
  obtain ⟨g,hg,hi,dg,hm⟩ := continue_chart_ray hd hv he u hu
  have hneg : ((-u)^2).re < 0 := by simpa using hu
  obtain ⟨j,hj,hjinv,dj,hjm⟩ := continue_chart_ray hd hv he (-u) hneg
  let D (r : ℝ) := (2*u*(Real.sqrt r : ℂ))*(deriv g ((r : ℂ)*u^2)-deriv j ((r : ℂ)*u^2))
  let G (r : ℝ) := if 0 < r then D r else H ((r : ℂ)*u^2)
  have hbase : G =ᶠ[𝓝 0] fun r ↦ H ((r : ℂ)*u^2) := by
    have hp := incident_derivative hu hv hg hm
    have hn := incident_derivative hneg hv hj hjm
    obtain ⟨b,hb,h⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp (hp.and hn)
    filter_upwards [gt_mem_nhds (show 0 < b^2 by positivity)] with r hr
    by_cases hr₀ : 0 < r
    · let t := Real.sqrt r
      have ht : t^2 = r := Real.sq_sqrt hr₀.le
      have ht' : (t : ℂ)^2 = (r : ℂ) := by exact_mod_cast ht
      have hh := h (show t ∈ Ioo 0 b from ⟨Real.sqrt_pos.mpr hr₀, by nlinarith⟩)
      have Ht := hs ((t : ℂ)*u)
      rw [mul_pow,ht'] at Ht
      simp only [mul_pow,ht',neg_sq,mul_neg] at hh
      have hun : u ≠ 0 := by intro hz; simp [hz] at hu
      rw [show G r = D r from ite_eq_left hr₀,Ht]
      unfold D
      apply mul_left_cancel₀ hun
      linear_combination hh.1 - hh.2
    · exact ite_eq_right hr₀
  have harg (r : ℝ) : AnalyticAt ℝ (fun s : ℝ ↦ (s : ℂ)*u^2) r :=
    (Complex.ofRealCLM.analyticAt r).mul analyticAt_const
  refine ⟨g,j,G,?_,?_,?_,?_,fun r hr ↦ ite_eq_left hr⟩
  · intro f hf
    rcases hf with rfl | hf
    · exact ⟨hg,hi,sheet_origin u hv.continuousAt hv₀ hm⟩
    · rw [Set.mem_singleton_iff] at hf; subst f
      exact ⟨hj,hjinv,by simpa using sheet_origin (-u) hv.continuousAt hv₀ hjm⟩
  · intro r hr
    rcases hr.eq_or_lt with rfl | hpos
    · apply AnalyticAt.congr _ hbase.symm
      exact (show AnalyticAt ℝ H ((0 : ℂ)*u^2) by simpa using hH.restrictScalars (𝕜 := ℝ)).comp
        (f := fun s : ℝ ↦ (s : ℂ)*u^2) (harg 0)
    · have hl : ((r : ℂ)*u^2).re < 0 := by rw [Complex.re_ofReal_mul]; exact mul_neg_of_pos_of_neg hpos hu
      have hsqrt : AnalyticAt ℝ (fun y : ℝ ↦ (Real.sqrt y : ℂ)) r  := by
        have hh : AnalyticAt ℂ (fun z : ℂ ↦ z^((1/2 : ℝ) : ℂ)) (r : ℂ) :=
          analyticAt_id.cpow analyticAt_const (Or.inl hpos)
        apply (hh.restrictScalars.comp (Complex.ofRealCLM.analyticAt r)).congr
        filter_upwards [lt_mem_nhds hpos] with y hy
        exact (Real.sqrt_eq_rpow y ▸ Complex.ofReal_cpow hy.le (1/2)).symm
      have hD : AnalyticAt ℝ D r :=
        (analyticAt_const.mul hsqrt).mul
          ((((hg _ hl).deriv.restrictScalars (𝕜 := ℝ)).comp (f := fun s : ℝ ↦ (s : ℂ)*u^2) (harg r)).sub
           (((hj _ hl).deriv.restrictScalars (𝕜 := ℝ)).comp (f := fun s : ℝ ↦ (s : ℂ)*u^2) (harg r)))
      exact hD.congr (Filter.mem_of_superset (lt_mem_nhds hpos) fun y hy ↦ (ite_eq_left hy).symm)
  · simpa [G] using h₀

  · have hun : u ≠ 0 := by intro hz; simp [hz] at hu
    let ray (r : ℝ) := (r : ℂ)*u^2
    have escape : Tendsto ray atTop (cocompact ℂ ⊓ 𝓟 {z : ℂ | z.re < 0}) := by
      apply tendsto_inf.mpr
      constructor
      · rw [← Metric.cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
        apply (tendsto_id.atTop_mul_const (norm_pos_iff.mpr (pow_ne_zero 2 hun))).congr'
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        simp [ray,Real.norm_eq_abs,abs_of_nonneg ht]
      · apply tendsto_principal.mpr
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        change ((t : ℂ)*u^2).re < 0
        rw [Complex.re_ofReal_mul]; exact mul_neg_of_pos_of_neg ht hu
    have weight (f : ℂ → ℂ)
        (hf : Tendsto (fun z ↦ z*(deriv f z)^2) (cocompact ℂ ⊓ 𝓟 {z : ℂ | z.re < 0}) (𝓝 0)) :
        Tendsto (fun r : ℝ ↦ u*(Real.sqrt r : ℂ)*deriv f (ray r)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have h := Real.continuous_sqrt.continuousAt.tendsto.comp (hf.comp escape).norm
      simp only [norm_zero,Real.sqrt_zero] at h
      apply h.congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      dsimp only [Function.comp_apply]
      rw [← Real.sqrt_sq (norm_nonneg (u*(Real.sqrt r : ℂ)*deriv f (ray r)))]
      congr 1
      simp [ray,norm_pow,Real.norm_eq_abs,abs_of_nonneg hr,Real.sq_sqrt hr,mul_pow]
      ring_nf
      simp
    have h := ((weight g dg).sub (weight j dj)).const_mul 2
    simp only [sub_zero,mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [G,hr,↓reduceIte,D,ray]
    ring

/-- Beta averaging preserves real analyticity all the way to zero. The
trigonometric coordinate makes the parameter interval compact with no endpoint
singularity. -/
theorem betaAverage_analytic {G : ℝ → ℂ} (hG : AnalyticOnNhd ℝ G (Ici 0)) :
    AnalyticOnNhd ℝ (betaAverage G) (Ici 0) := by
  obtain ⟨g,U,hU,hg,hr,hs,he⟩ := real_ray_extension hG
  let a (t : ℝ) := Real.sin t ^ 2
  have ha (t : ℝ) : a t ∈ Icc (0 : ℝ) 1 := by
    exact ⟨sq_nonneg _, by dsimp [a]; nlinarith [Real.sin_sq_add_cos_sq t,sq_nonneg (Real.cos t)]⟩
  let f (z : ℂ) (t : ℝ) := g ((a t : ℂ)*z)
  let T := Icc (0 : ℝ) (Real.pi/2)
  let S := U ×ˢ T
  have maps : MapsTo (fun q : ℂ × ℝ ↦ (a q.2 : ℂ)*q.1) S U := fun q hq ↦ hs _ hq.1 _ (ha _)
  have cc : Continuous (fun q : ℂ × ℝ ↦ (a q.2 : ℂ)*q.1) := by dsimp [a]; fun_prop
  have cf : ContinuousOn f.uncurry S := hg.continuousOn.comp cc.continuousOn maps
  have cd : ContinuousOn (fun q : ℂ × ℝ ↦ deriv g ((a q.2 : ℂ)*q.1)*(a q.2 : ℂ)) S :=
    (hg.deriv.continuousOn.comp cc.continuousOn maps).mul
      (by dsimp [a]; fun_prop : Continuous (fun q : ℂ × ℝ ↦ (a q.2 : ℂ))).continuousOn
  have der (z : ℂ) (hz : z ∈ U) (t : ℝ) :
      HasDerivAt (f · t) (deriv g ((a t : ℂ)*z)*(a t : ℂ)) z := by
    simpa only [f,Function.comp_def,id_eq,mul_one] using!
      (hg _ (hs z hz _ (ha t))).differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).const_mul (a t : ℂ))
  let H (z : ℂ) := ∫ t in Ioc (0 : ℝ) (Real.pi/2), f z t
  have hH : AnalyticOnNhd ℂ H U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply HasFDerivAt.differentiableAt
    apply hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℂ) (F := f)
      (hU.mem_nhds hz) isCompact_Icc measurableSet_Ioc (by simp) Ioc_subset_Icc_self cf
      (fun t _ y hy ↦ (der y hy t).differentiableAt.differentiableWithinAt)
    apply ((ContinuousLinearMap.mul ℂ ℂ).continuous.comp_continuousOn cd).congr
    intro p hp
    apply ContinuousLinearMap.ext
    intro y
    rw [fderiv_eq_deriv_mul,(der p.1 hp.1 p.2).deriv]
    rfl
  have identity (r : ℝ) : betaAverage G r = ((2/Real.sqrt Real.pi : ℝ) : ℂ)*H r := by
    unfold betaAverage H
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t _
    simp only [f,← Complex.ofReal_mul,he,a,mul_comm]
  rw [show betaAverage G = _ from funext identity]
  intro r hr₀
  exact analyticAt_const.mul ((hH _ (hr r hr₀)).restrictScalars.comp (Complex.ofRealCLM.analyticAt r))

/-- For the analytically continued incident sheets, the beta-averaged Jacobian
can be normalized by a positive constant to satisfy the Stokes kernel bounds. -/
theorem universalPoly_normalized_kernel {d : ℕ} (hd : 3 ≤ d) {u : ℂ} (hu : (u^2).re < 0) :
    ∃ (g j : ℂ → ℂ) (G K : ℝ → ℂ) (M : ℝ),
      (∀ f ∈ ({g,j} : Set (ℂ → ℂ)), AnalyticOnNhd ℂ f {z | z.re < 0} ∧
        (∀ z : ℂ, z.re < 0 → universalPoly d (f z) = z) ∧
        Tendsto (fun r : ℝ ↦ f ((r : ℂ)*u^2)) (𝓝[>] 0) (𝓝 1)) ∧
      (∀ r : ℝ, 0 < r → G r = (2*u*(Real.sqrt r : ℂ)) *
        (deriv g ((r : ℂ)*u^2) - deriv j ((r : ℂ)*u^2))) ∧
      AnalyticOnNhd ℝ G (Ici 0) ∧ G 0 ≠ 0 ∧ Tendsto G atTop (𝓝 0) ∧ 0 < M ∧
      (∀ r, (M : ℂ)*K r = betaAverage G r) ∧ AnalyticOnNhd ℝ K (Ici 0) ∧
      K 0 ≠ 0 ∧ ∀ r : ℝ, 0 ≤ r → ‖K r‖ ≤ 1 := by
  obtain ⟨g,j,G,hg,hG,h₀,hdecay,hD⟩ := universalPoly_ray_density hd hu
  obtain ⟨L,hL⟩ := eventually_atTop.1 (hdecay.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1)))
  obtain ⟨N,hN⟩ := isCompact_Icc.bddAbove_image
    (hG.continuousOn.norm.mono (Icc_subset_Ici_self : Icc (0 : ℝ) L ⊆ Ici 0))
  let B := max 1 N
  have hb (r : ℝ) (hr : 0 ≤ r) : ‖G r‖ ≤ B := by
    rcases le_total r L with h | h
    · exact (hN ⟨r,⟨hr,h⟩,rfl⟩).trans (le_max_right ..)
    · exact (hL r h).le.trans (le_max_left ..)
  let M := Real.sqrt Real.pi * B
  have bpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have mpos : 0 < M := mul_pos (Real.sqrt_pos.mpr Real.pi_pos) bpos
  have mn : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr mpos.ne'
  refine ⟨g,j,G,(fun r ↦ betaAverage G r / (M : ℂ)),M,hg,hD,hG,h₀,hdecay,mpos,
    fun r ↦ by field_simp, fun r hr ↦ (betaAverage_analytic hG r hr).div analyticAt_const mn, ?_, ?_⟩
  · change betaAverage G 0 / (M : ℂ) ≠ 0
    rw [betaAverage_zero]
    exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne') h₀) mn
  · intro r hr
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mpos]
    exact (div_le_one mpos).2 (betaAverage_bound bpos.le hb hr)

private theorem half_cpow {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ)^((1/2 : ℂ)-1) = ((Real.sqrt x : ℂ))⁻¹ := by
  rw [show (1/2 : ℂ)-1 = -(1/2) by norm_num, Complex.cpow_neg, Real.sqrt_eq_rpow,
    Complex.ofReal_cpow hx]
  norm_num

/-- The trigonometric average used by the Stokes profile equals the Euler
average used by the convolution theorem, with its exact normalization. -/
theorem betaAverage_half_euler (G : ℝ → ℂ) (w : ℝ) :
    CubicTheta.betaAverage (1/2) (1/2) G w =
      (Real.sqrt Real.pi : ℂ)*betaAverage G w := by
  let b := Real.pi/2
  let f (t : ℝ) := Real.sin t^2
  have hb : 0 < b := Real.pi_div_two_pos
  have hs (t : ℝ) (ht : t ∈ Icc 0 b) : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (by dsimp [b]; linarith [Real.pi_pos]))
  have hm : StrictMonoOn f (Icc 0 b) := by
    intro x hx y hy hxy
    exact pow_lt_pow_left₀ (Real.strictMonoOn_sin ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans hx.1,hx.2⟩
      ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans hy.1,hy.2⟩ hxy) (hs x hx) (by decide)
  have image : f '' Ioo 0 b = Ioo 0 1 := by
    simpa [f,b] using (show Continuous f by dsimp [f]; fun_prop).continuousOn.image_Ioo_of_strictMonoOn hb.le hm
  let k (x : ℝ) := (x : ℂ)^((1/2 : ℂ)-1)*(1-(x : ℂ))^((1/2 : ℂ)-1)*G (w*x)
  have hd (t : ℝ) : HasDerivAt f (2*Real.sin t*Real.cos t) t := by
    simpa [f,Pi.pow_def] using (Real.hasDerivAt_sin t).pow 2
  have ch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t (_ : t ∈ Ioo 0 b) ↦ (hd t).hasDerivWithinAt) (hm.injOn.mono Ioo_subset_Icc_self) k
  rw [image] at ch
  have hval (t : ℝ) (ht : t ∈ Ioo 0 b) :
      |2*Real.sin t*Real.cos t| • k (f t) = (2 : ℂ)*G (w*Real.sin t^2) := by
    have st := Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (by dsimp [b]; linarith [Real.pi_pos]))
    have ct := Real.cos_pos_of_mem_Ioo (show t ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans_lt ht.1,ht.2⟩)
    have hcos : 1 - (f t : ℂ) = ((Real.cos t^2 : ℝ) : ℂ) := by
      exact_mod_cast (show 1-f t = Real.cos t^2 by dsimp [f]; linarith [Real.sin_sq_add_cos_sq t])
    simp only [k,hcos,half_cpow (sq_nonneg _),f, Real.sqrt_sq st.le,Real.sqrt_sq ct.le,
      abs_of_pos (by positivity : 0 < 2*Real.sin t*Real.cos t), Complex.real_smul]
    simp only [Complex.ofReal_mul,Complex.ofReal_ofNat]
    have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr st.ne') (Complex.ofReal_ne_zero.mpr ct.ne')
    field_simp [hn,Complex.ofReal_ne_zero.mpr st.ne',Complex.ofReal_ne_zero.mpr ct.ne']
    exact (div_eq_iff hn).2 (mul_comm _ _)
  have hc := setIntegral_congr_fun (μ := volume) measurableSet_Ioo hval
  rw [hc,integral_const_mul] at ch
  unfold CubicTheta.betaAverage betaAverage
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  change (∫ x in Ioo (0 : ℝ) 1, k x) = _
  rw [ch,← mul_assoc,← Complex.ofReal_mul]
  have hp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [show Real.sqrt Real.pi*(2/Real.sqrt Real.pi) = 2 by field_simp]
  norm_num [b]

/-- Exact real Laplace transform of the beta-averaged density. -/
theorem raySum_betaAverage_half (G : ℝ → ℂ) {p : ℝ} (hp : 0 < p)
    (hG : ContinuousOn G (Ioi 0)) {B : ℝ} (hb : ∀ x > 0, ‖G x‖ ≤ B) :
    raySum (betaAverage G) p =
      ∫ v in Ioi (0 : ℝ), (Real.exp (-v) : ℂ)*(Real.sqrt v : ℂ)⁻¹*G (v/p) := by
  let f (v : ℝ) := G (v/p)
  have hgam := Complex.GammaIntegral_convergent (s := (1/2 : ℂ)) (by norm_num)
  have hi : IntegrableOn (fun y : ℝ ↦ (Real.exp (-y) : ℂ)*(y : ℂ)^((1/2 : ℂ)-1)*f y) (Ioi 0) := by
    have hf : ContinuousOn f (Ioi 0) :=
      hG.comp (by fun_prop : Continuous (fun y : ℝ ↦ y/p)).continuousOn (fun _ hy ↦ div_pos hy hp)
    apply (hgam.norm.const_mul B).mono'
    · exact hgam.aestronglyMeasurable.mul (hf.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    rw [norm_mul,mul_comm B]
    exact mul_le_mul_of_nonneg_left (hb _ (div_pos hy hp)) (norm_nonneg _)
  have e := beta_gamma_transport (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) f hi
  have eqn (v : ℝ) : CubicTheta.betaAverage (1/2) (1/2) f v =
      (Real.sqrt Real.pi : ℂ)*betaAverage G (v/p) := by
    rw [← betaAverage_half_euler]
    unfold CubicTheta.betaAverage
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [f]
    rw [show v*t/p = v/p*t by ring]
  simp only [eqn,Complex.Gamma_one_half_eq] at e
  simp_rw [mul_left_comm (b := (Real.sqrt Real.pi : ℂ))] at e
  have hpi : (Real.pi : ℂ)^(1/2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow Real.pi_pos.le]; norm_num
  rw [integral_const_mul,hpi,mul_comm _ (Real.sqrt Real.pi : ℂ)] at e
  apply (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'))
  rw [raySum]
  simp only [Complex.real_smul]
  rw [e]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only [f]
  rw [half_cpow ht.le]

/-- FTC on the positive physical phase ray for the *difference* of the
two inverse branches. The two primitive values agree at their common saddle. -/
theorem incident_primitive_laplace {d : ℕ} {u : ℂ} (hu : (u^2).re < 0)
    {g j F : ℂ → ℂ} {G : ℝ → ℂ} {p : ℝ} (hp : 0 < p)
    (sheets : ∀ f ∈ ({g,j} : Set (ℂ → ℂ)), AnalyticOnNhd ℂ f {z | z.re < 0} ∧
      (∀ z : ℂ, z.re < 0 → universalPoly d (f z) = z) ∧
      Tendsto (fun r : ℝ ↦ f ((r : ℂ)*u^2)) (𝓝[>] 0) (𝓝 1))
    (hD : ∀ r : ℝ, 0 < r → G r = (2*u*(Real.sqrt r : ℂ)) *
      (deriv g ((r : ℂ)*u^2) - deriv j ((r : ℂ)*u^2)))
    (hG : ContinuousOn G (Ioi 0)) {B : ℝ} (hb : ∀ r > 0, ‖G r‖ ≤ B)
    (hF : ∀ w, HasDerivAt F (Complex.exp (-((p : ℂ)/u^2)*universalPoly d w)) w) :
    Tendsto (fun v : ℝ ↦ F (g ((v : ℂ)/p*u^2)) - F (j ((v : ℂ)/p*u^2))) atTop
      (𝓝 (u/(2*(Real.sqrt p : ℂ))*raySum (betaAverage G) p)) := by
  have hun : u ≠ 0 := fun h ↦ by simp [h] at hu
  have pn : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  let z (v : ℝ) := (v : ℂ)/p*u^2
  let Q (v : ℝ) := F (g (z v))-F (j (z v))
  let J (v : ℝ) := if v = 0 then 0 else Q v
  let C := u/(2*(Real.sqrt p : ℂ))
  let D (v : ℝ) := (Real.exp (-v) : ℂ)*(Real.sqrt v : ℂ)⁻¹*G (v/p)
  have hg := sheets g (by simp)
  have hj := sheets j (by simp)
  have pos (v : ℝ) (hv : 0 < v) : (z v).re < 0 := by
    simp only [z,← Complex.ofReal_div,Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg (div_pos hv hp) hu
  have der (v : ℝ) (hv : 0 < v) : HasDerivAt J (C*D v) v := by
    have dz : HasDerivAt z ((p : ℂ)⁻¹*u^2) v := by
      simpa [z] using ((Complex.ofRealCLM.hasDerivAt (x := v)).div_const (p : ℂ)).mul_const (u^2)
    have fder (f : ℂ → ℂ) (h : f ∈ ({g,j} : Set (ℂ → ℂ))) :
        HasDerivAt (fun y ↦ F (f (z y)))
          (((p : ℂ)⁻¹*u^2)*((Real.exp (-v) : ℂ)*deriv f (z v))) v := by
      have h₁ := sheets f h
      have hh := ((hF _).comp _ (h₁.1 _ (pos v hv)).differentiableAt.hasDerivAt).scomp v dz
      rw [h₁.2.1 _ (pos v hv),show -((p : ℂ)/u^2)*z v = -(v : ℂ) by unfold z; field_simp] at hh
      simpa only [Complex.ofReal_exp,Complex.ofReal_neg,smul_eq_mul, Function.comp_def] using hh
    have eqJ : J =ᶠ[𝓝 v] Q := Filter.mem_of_superset (lt_mem_nhds hv) fun y hy ↦ ite_eq_right hy.ne'
    apply HasDerivAt.congr_of_eventuallyEq _ eqJ
    convert (fder g (by simp)).sub (fder j (by simp)) using 1
    unfold C D
    rw [hD _ (div_pos hv hp),Real.sqrt_div hv.le,Complex.ofReal_div]
    dsimp only [z]
    simp only [Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hv).ne',
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne']
    ring_nf
    rw [← Complex.ofReal_pow,Real.sq_sqrt hp.le]
    ring
  have hi : IntegrableOn D (Ioi 0) := by
    have h := Complex.GammaIntegral_convergent (s := (1/2 : ℂ)) (by norm_num)
    apply (h.norm.const_mul B).mono'
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      apply ContinuousOn.mul _ (hG.comp (by fun_prop : Continuous (fun v : ℝ ↦ v/p)).continuousOn
        (fun _ hv ↦ div_pos hv hp))
      apply ContinuousOn.mul (by fun_prop)
      exact (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousOn.inv₀
        (fun _ hv ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hv).ne')
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    dsimp only [D]
    rw [half_cpow hv.le,norm_mul,mul_comm B]
    exact mul_le_mul_of_nonneg_left (hb _ (div_pos hv hp)) (norm_nonneg _)
  have hlim := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi der (hi.const_mul C)
  have hor : Tendsto (fun v : ℝ ↦ v/p) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Filter.mem_of_superset self_mem_nhdsWithin fun v hv ↦ div_pos hv hp⟩
    simpa using ((continuous_id.div_const p).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have cont : ContinuousWithinAt J (Ici 0) 0 := by
    rw [← insert_Ioi,continuousWithinAt_insert_self]
    change Tendsto J (𝓝[>] 0) (𝓝 (J 0))
    simp only [J,ite_true]
    have h := (((hF 1).continuousAt.tendsto.comp hg.2.2).comp hor).sub
      ((((hF 1).continuousAt.tendsto.comp hj.2.2).comp hor))
    rw [sub_self] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with v hv
    simp [Q,z,ne_of_gt (show 0 < v from hv)]
  have e := integral_Ioi_of_hasDerivAt_of_tendsto cont der (hi.const_mul C) hlim
  simp only [J,ite_true,sub_zero,integral_const_mul] at e
  rw [raySum_betaAverage_half G hp hG hb]
  apply (e ▸ hlim).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
  exact ite_eq_right hv.ne'

#print axioms incident_primitive_laplace

#print axioms betaAverage_half_euler
#print axioms raySum_betaAverage_half
#print axioms universalPoly_normalized_kernel
#print axioms betaAverage_analytic

/-- Each sign describes an entire incident sheet on x > 1. The parameter
starts at the double root and runs towards infinity. -/
theorem quartic_continued_sheet (upper : Bool) :
    let w := fun x ↦ if upper then quarticUpper x else star (quarticUpper x)
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g {z | z.re < 0} ∧
      (∀ z : ℂ, z.re < 0 → universalPoly 4 (g z) = z) ∧
      ∀ x : ℝ, 1 < x → g ((3 - 4*x^4 + 1/x^2 : ℝ) : ℂ) = w x := by
  intro w
  have ph (x : ℝ) (hx : 1 ≤ x) :
      universalPoly 4 (w x) = ((3 - 4*x^4 + 1/x^2 : ℝ) : ℂ) := by
    cases upper
    · exact quarticLower_phase hx
    · exact quarticUpper_phase hx
  let v (x : Ioi (1 : ℝ)) := w x.val
  have hc : Continuous v := by
    have hn (x : Ioi (1 : ℝ)) : x.val ≠ 0 := ne_of_gt (lt_trans zero_lt_one x.property)
    cases upper <;> dsimp [v,w,quarticUpper] <;> fun_prop (disch := exact hn _)
  let : PreconnectedSpace (Ioi (1 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ioi
  obtain ⟨g, hg, hi, _, he⟩ := universalPoly_continue_path (d := 4) (by decide) v hc
    ⟨2, by norm_num⟩ (by
      intro t
      rw [show v t = w t from rfl, ph _ t.property.le, Complex.ofReal_re]
      have ht : 1 < t.val := t.property
      have h₁ := one_lt_pow₀ ht (by decide : 4 ≠ 0)
      have h₂ := one_le_pow₀ ht.le (n := 2)
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) h₂])
  refine ⟨g, hg, hi, fun x hx ↦ ?_⟩
  simpa only [v, ph x hx.le] using he ⟨x,hx⟩

/-- Neither coordinate axis meets a quartic fiber over the left half-plane. -/
theorem quartic_axes {w : ℂ} (h : (universalPoly 4 w).re < 0) :
    w.re ≠ 0 ∧ w.im ≠ 0 := by
  have he : (universalPoly 4 w).re =
      w.re^4 - 6*w.re^2*w.im^2 + w.im^4 - 4*w.re + 3 := by
    simp [universalPoly, pow_succ, Complex.mul_re, Complex.mul_im]
    ring
  rw [he] at h
  constructor
  · intro hz
    rw [hz] at h
    nlinarith [pow_nonneg (sq_nonneg w.im) 2]
  · intro hz
    rw [hz] at h
    have hfac : 0 ≤ (w.re-1)^2 * ((w.re+1)^2 + 2) := by positivity
    nlinarith

/-- Rotating the target ray anywhere in the left half-plane preserves both
coordinate signs of a quartic inverse. This labels the sheets without choosing
a moving fourth root. -/
theorem quartic_sheet_quadrant {g : ℂ → ℂ}
    (hg : ContinuousOn g {z | z.re < 0})
    (hi : ∀ z : ℂ, z.re < 0 → universalPoly 4 (g z) = z)
    {z b : ℂ} (hz : z.re < 0) (hb : b.re < 0) :
    (0 < (g z).re ↔ 0 < (g b).re) ∧ (0 < (g z).im ↔ 0 < (g b).im) := by
  let U := {z : ℂ | z.re < 0}
  have conn : IsPreconnected U := (convex_halfSpace_re_lt 0).isPreconnected
  have axes (x : ℂ) (hx : x ∈ U) := quartic_axes (w := g x) (by rwa [hi x hx])
  have sign {f : ℂ → ℝ} (hc : ContinuousOn f U) (hn : ∀ x ∈ U, f x ≠ 0)
      {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) (hp : 0 < f x) : 0 < f y := by
    by_contra! h
    obtain ⟨t,ht,he⟩ := conn.intermediate_value hy hx hc (show 0 ∈ Icc (f y) (f x) from ⟨h,hp.le⟩)
    exact hn t ht he
  have hr := @sign (fun z ↦ (g z).re) (Complex.continuous_re.comp_continuousOn hg)
    (fun x hx ↦ (axes x hx).1)
  have hm := @sign (fun z ↦ (g z).im) (Complex.continuous_im.comp_continuousOn hg)
    (fun x hx ↦ (axes x hx).2)
  exact ⟨⟨hr hz hb,hr hb hz⟩,⟨hm hz hb,hm hb hz⟩⟩

private theorem sheet_unique {d : ℕ} (hd : 3 ≤ d) {g j : ℂ → ℂ}
    (hg : ContinuousOn g {z | z.re < 0}) (hj : ContinuousOn j {z | z.re < 0})
    (hi : ∀ z : ℂ, z.re < 0 → universalPoly d (g z) = z)
    (hk : ∀ z : ℂ, z.re < 0 → universalPoly d (j z) = z)
    {b : ℂ} (hb : b.re < 0) (h : g b = j b) : EqOn g j {z | z.re < 0} := by
  let U := {z : ℂ | z.re < 0}
  let P := universalPoly d
  let : PreconnectedSpace U := Subtype.preconnectedSpace (convex_halfSpace_re_lt 0).isPreconnected
  let g' (z : U) : P ⁻¹' U := ⟨g z, by change (universalPoly d (g z)).re < 0; rw [hi z z.property]; exact z.property⟩
  let j' (z : U) : P ⁻¹' U := ⟨j z, by change (universalPoly d (j z)).re < 0; rw [hk z z.property]; exact z.property⟩
  have e := (universalPoly_cover_left hd).isCoveringMap_restrictPreimage.eq_of_comp_eq
    (show Continuous g' from (continuousOn_iff_continuous_domRestrict.mp hg).subtype_mk _)
    (show Continuous j' from (continuousOn_iff_continuous_domRestrict.mp hj).subtype_mk _)
    (funext fun z ↦ Subtype.ext ((hi z z.property).trans (hk z z.property).symm))
    ⟨b,hb⟩ (Subtype.ext h)
  exact fun z hz ↦ congrArg Subtype.val (congrFun e ⟨z,hz⟩)

/-- A sheet in the right half of the source plane has one of exactly two
explicit labels on the negative real target ray. The real coordinate x=2
gives a rational base fiber where the quartic factors into two quadratics. -/
private theorem quartic_sheet_label {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {z | z.re < 0})
    (hi : ∀ z : ℂ, z.re < 0 → universalPoly 4 (g z) = z)
    (hr : 0 < (g (-243/4)).re) :
    ∃ upper : Bool, ∀ x : ℝ, 1 < x →
      g ((3-4*x^4+1/x^2 : ℝ) : ℂ) = if upper then quarticUpper x else star (quarticUpper x) := by
  let z : ℂ := -243/4
  let w := g z
  have hz : z.re < 0 := by norm_num [z,Complex.div_ofNat_re]
  have ep := hi z hz
  change universalPoly 4 w = z at ep
  norm_num [universalPoly,z] at ep
  have prod : (w^2-4*w+15/2)*(w^2+4*w+17/2) = 0 := by linear_combination ep
  have haxis := (quartic_axes (w := w) (by rw [show universalPoly 4 w = z from hi z hz]; exact hz)).2
  have eq₁ : w^2-4*w+15/2 = 0  := (mul_eq_zero.mp prod).resolve_right (by
    intro h
    have he := congrArg Complex.im h
    norm_num [pow_two,Complex.mul_im,Complex.sub_im,Complex.add_im,Complex.div_ofNat_im] at he
    change 0 < w.re at hr
    have hfactor : (2*w.re+4)*w.im = 0 := by linarith
    exact haxis ((mul_eq_zero.mp hfactor).resolve_left (by positivity)))
  let y := Real.sqrt (2^2-1/2 : ℝ)
  have hy : (y : ℂ)^2 = 7/2 := by
    rw [← Complex.ofReal_pow,show y^2 = (7/2 : ℝ) by dsimp [y]; rw [Real.sq_sqrt (by norm_num)]; norm_num]
    push_cast; rfl
  have e : (w-quarticUpper 2)*(w-star (quarticUpper 2)) = 0 := by
    change (w-(2+I*(y : ℂ)))*(w-star (2+I*(y : ℂ))) = 0
    simp only [star_add,star_ofNat,star_mul',Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
    linear_combination eq₁ + hy - (y : ℂ)^2*Complex.I_sq
  obtain ⟨s,h⟩ : ∃ s : Bool, w = (if s then quarticUpper 2 else star (quarticUpper 2)) := by
    rcases mul_eq_zero.mp e with h | h
    · exact ⟨true,sub_eq_zero.mp h⟩
    · exact ⟨false,sub_eq_zero.mp h⟩
  obtain ⟨j,hj,hk,hm⟩ := quartic_continued_sheet s
  have hjz := hm 2 (by norm_num)
  norm_num at hjz
  have same := sheet_unique (by decide : 3 ≤ 4) hg.continuousOn hj.continuousOn hi hk hz
    (h.trans (by simpa [z,neg_div] using hjz.symm))
  refine ⟨s,fun x hx ↦ (same ?_).trans (hm x hx)⟩
  change (3-4*x^4+1/x^2) < 0
  have h₁ := one_lt_pow₀ hx (by decide : 4 ≠ 0)
  have h₂ := one_le_pow₀ hx.le (n := 2)
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) h₂]

private theorem quartic_oriented_pair {g j : ℂ → ℂ} {G : ℝ → ℂ} {u : ℂ} (hu : (u^2).re < 0)
    (sheets : ∀ f ∈ ({g,j} : Set (ℂ → ℂ)), AnalyticOnNhd ℂ f {z | z.re < 0} ∧
      (∀ z : ℂ, z.re < 0 → universalPoly 4 (f z) = z) ∧
      Tendsto (fun r : ℝ ↦ f ((r : ℂ)*u^2)) (𝓝[>] 0) (𝓝 1))
    (hD : ∀ r : ℝ, 0 < r → G r = (2*u*(Real.sqrt r : ℂ)) *
      (deriv g ((r : ℂ)*u^2) - deriv j ((r : ℂ)*u^2)))
    (hG : ContinuousWithinAt G (Ici 0) 0) (h₀ : G 0 ≠ 0) :
    ∃ σ : ℂ, σ ≠ 0 ∧ ∀ (F : ℂ → ℂ) (x : ℝ), 1 < x →
      let z := ((3-4*x^4+1/x^2 : ℝ) : ℂ)
      F (star (quarticUpper x)) - F (quarticUpper x) = σ*(F (g z)-F (j z)) := by
  let b : ℂ := -243/4
  have hb : b.re < 0 := by norm_num [b,Complex.div_ofNat_re]
  have label (f : ℂ → ℂ) (hf : f ∈ ({g,j} : Set (ℂ → ℂ))) :
      ∃ s : Bool, ∀ x : ℝ, 1 < x → f ((3-4*x^4+1/x^2 : ℝ) : ℂ) =
        if s then quarticUpper x else star (quarticUpper x) := by
    have h := sheets f hf
    have near := ((Complex.continuous_re.tendsto 1).comp h.2.2).eventually
      (lt_mem_nhds (show 0 < (1 : ℂ).re by norm_num))
    obtain ⟨r,hr,hpos⟩ := (near.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0)).exists
    have hl : ((r : ℂ)*u^2).re < 0 := by rw [Complex.re_ofReal_mul]; exact mul_neg_of_pos_of_neg hpos hu
    exact quartic_sheet_label h.1 h.2.1 ((quartic_sheet_quadrant h.1.continuousOn h.2.1 hl hb).1.mp hr)
  obtain ⟨sg,hg⟩ := label g (by simp)
  obtain ⟨sj,hj⟩ := label j (by simp)
  have distinct : sg ≠ sj := by
    rintro rfl
    have e := (hg 2 (by norm_num)).trans (hj 2 (by norm_num)).symm
    norm_num at e
    have same := sheet_unique (by decide : 3 ≤ 4) (sheets g (by simp)).1.continuousOn
      (sheets j (by simp)).1.continuousOn (sheets g (by simp)).2.1 (sheets j (by simp)).2.1 hb
      (by simpa [b,neg_div] using e)
    have zero (r : ℝ) (hr : 0 < r) : G r = 0 := by
      have hl : ((r : ℂ)*u^2).re < 0 := by rw [Complex.re_ofReal_mul]; exact mul_neg_of_pos_of_neg hr hu
      have eqv : g =ᶠ[𝓝 ((r : ℂ)*u^2)] j := Filter.mem_of_superset
        (Complex.continuous_re.continuousAt.eventually (gt_mem_nhds hl)) (fun _ h ↦ same h)
      rw [hD r hr,eqv.deriv_eq,sub_self,mul_zero]
    have hz : Tendsto G (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.congr'
      (Filter.mem_of_superset self_mem_nhdsWithin (fun r hr ↦ (zero r hr).symm))
    exact h₀ (tendsto_nhds_unique (hG.mono Ioi_subset_Ici_self) hz)
  cases sg <;> cases sj <;> simp_all only [ne_eq,not_true_eq_false,↓reduceIte,Bool.false_eq_true]
  · exact ⟨1,one_ne_zero,fun F x hx ↦ by simp⟩
  · exact ⟨-1,by norm_num,fun F x hx ↦ by simp⟩

/-- On any of the four quartic decay valleys, a transverse connector from the
axis to a point of slope at most 1/3 has vanishing integral at infinity. -/
theorem quartic_valley_connector {a : ℝ} (ha : 0 < a) (ω : ℝ) {η : ℂ} (hη : η^4 = 1)
    {F : ℂ → ℂ} (hF : ∀ z, HasDerivAt F (Complex.exp (-(a : ℂ)*z^4 + (ω : ℂ)*I*z)) z)
    {A : Type*} {l : Filter A} {X Y : A → ℝ} (hX : Tendsto X l atTop)
    (hy : ∀ᶠ t in l, |Y t| ≤ X t/3) :
    Tendsto (fun t ↦ F (η*((X t : ℂ)+I*(Y t : ℂ))) - F (η*(X t : ℂ))) l (𝓝 0) := by
  have hnorm := Complex.norm_eq_one_of_pow_eq_one hη (by decide)
  have grow := ((tendsto_pow_atTop (α := ℝ) (by decide : 3 ≠ 0)).atTop_mul_const ha).eventually
    (eventually_ge_atTop (3*(2*|ω|+1)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (g := fun t ↦ (X t)^1 * Real.exp (-(X t))) _ ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hX)
  filter_upwards [hy, hX.eventually grow, hX.eventually (eventually_ge_atTop (0 : ℝ))] with i hxy hxg hx
  generalize Hx : X i = x at *
  generalize Hy : Y i = y at *
  change 3*(2*|ω|+1) ≤ x^3*a at hxg
  let γ (t : ℝ) := η*((x : ℂ) + I*((y : ℂ)*(t : ℂ)))
  let v := η*(I*(y : ℂ))
  have dγ (t : ℝ) : HasDerivAt γ v t := by
    simpa [γ,v] using ((((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (y : ℂ)).const_mul I
      |>.const_add (x : ℂ)).const_mul η)
  have hn : ‖v‖ ≤ x := by
    simp [v, hnorm, Real.norm_eq_abs]
    linarith
  let f (z : ℂ) := Complex.exp (-(a : ℂ)*z^4 + (ω : ℂ)*I*z)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := F ∘ γ) (f' := fun t ↦ v * f (γ t))
    (fun t _ ↦ by simpa [smul_eq_mul,f] using ((hF (γ t)).scomp t (dγ t)).hasDerivWithinAt)
    (C := x * Real.exp (-x)) (by
      intro t ht
      have ht' : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2.le
      let b := y*t
      have hb : |b| ≤ x/3 :=
        (abs_mul y t).le.trans ((mul_le_of_le_one_right (abs_nonneg _) ht').trans hxy)
      have hb2 : 9*b^2 ≤ x^2 := by
        nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ 3*|b|) (by linarith : 3*|b| ≤ x),sq_abs b]
      have h4 : x^4/3 ≤ ((γ t)^4).re := by
        change _ ≤ ((η*((x : ℂ)+I*((y : ℂ)*(t : ℂ))))^4).re
        rw [mul_pow,hη,one_mul,← Complex.ofReal_mul]
        change _ ≤ (((x : ℂ)+I*(b : ℂ))^4).re
        simp [pow_succ,Complex.mul_re,Complex.mul_im]
        nlinarith [mul_le_mul_of_nonneg_right hb2 (sq_nonneg x), sq_nonneg (b*b)]
      have gn : ‖γ t‖ ≤ 2*x := by
        simp only [γ,norm_mul,hnorm,one_mul,← Complex.ofReal_mul]
        apply (norm_add_le ..).trans
        simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
        rw [← abs_mul]
        linarith
      have hfq : (((ω : ℂ)*I*γ t)).re ≤ |ω| * (2*x) := by
        apply (Complex.re_le_norm _).trans
        simpa [norm_mul,Real.norm_eq_abs] using mul_le_mul_of_nonneg_left gn (abs_nonneg ω)
      have expo : ‖f (γ t)‖ ≤ Real.exp (-x) := by
        change ‖Complex.exp _‖ ≤ _
        rw [Complex.norm_exp,Real.exp_le_exp,Complex.add_re,neg_mul,Complex.neg_re,Complex.re_ofReal_mul]
        nlinarith [mul_le_mul_of_nonneg_left h4 ha.le,mul_le_mul_of_nonneg_right hxg hx]
      rw [norm_mul]
      exact mul_le_mul hn expo (norm_nonneg _) hx)
  simpa [γ] using h

private theorem quartic_sheet_deriv_bound {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {z | z.re < 0})
    (hi : ∀ z : ℂ, z.re < 0 → universalPoly 4 (g z) = z)
    {z : ℂ} (hz : z.re < 0) (hlarge : 30 ≤ ‖z‖) : ‖deriv g z‖ ≤ 1 := by
  let w := g z
  have hw : 2 ≤ ‖w‖ := by
    by_contra! small
    have hb : ‖universalPoly 4 w‖ ≤ ‖w‖^4+4*‖w‖+3 := by
      unfold universalPoly
      norm_num
      calc _ ≤ ‖w^4-4*w‖+‖(3 : ℂ)‖ := norm_add_le .. 
           _ ≤ _ := by
             have := norm_sub_le (w^4) (4*w)
             simp only [norm_pow,norm_mul,Complex.norm_ofNat] at *
             linarith
    rw [show universalPoly 4 w = z from hi z hz] at hb
    have h4 := pow_le_pow_left₀ (norm_nonneg w) small.le 4
    linarith
  have hder := (hasDerivAt_universalPoly (d := 4) (by decide) w).comp z (hg z hz).differentiableAt.hasDerivAt
  have same : (universalPoly 4) ∘ g =ᶠ[𝓝 z] id :=
    Filter.mem_of_superset (Complex.continuous_re.continuousAt.eventually (gt_mem_nhds hz))
      (fun y hy ↦ hi y hy)
  have e := (hder.congr_of_eventuallyEq same.symm).unique (hasDerivAt_id z)
  have en := congrArg norm e
  norm_num [norm_mul] at en
  have low := norm_sub_norm_le (w^3) (1 : ℂ)
  rw [norm_pow,norm_one] at low
  have h₃ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hw 3
  by_contra! high
  nlinarith [mul_nonneg (by linarith : 0 ≤ ‖w^3-1‖-1) (norm_nonneg (deriv g z))]

/-- Rotating an individual quartic sheet from the negative normalized ray to
the positive physical Laplace ray leaves its primitive limit unchanged.
The connecting segment stays inside the domain of the same inverse. -/
theorem quartic_sheet_rotate {A : ℂ} (hA : A.re < 0) {g F : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {z | z.re < 0})
    (hi : ∀ z : ℂ, z.re < 0 → universalPoly 4 (g z) = z)
    (hF : ∀ w, HasDerivAt F (Complex.exp (-A*universalPoly 4 w)) w) :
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
  filter_upwards [(tendsto_id.atTop_mul_const ha).eventually (eventually_ge_atTop (30 : ℝ)),
    eventually_gt_atTop (0 : ℝ)] with R hR hpos
  change 30 ≤ R*a at hR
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
  have left (t : ℝ) (ht : t ∈ Icc 0 1) : (z t).re < 0 := by linarith [(hre t ht).1]
  have est := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := (F ∘ g) ∘ z) (C := R*‖d‖*Real.exp (-(b*R)))
    (fun t ht ↦ (((hF (g (z t))).comp (z t) (hg _ (left t ht)).differentiableAt.hasDerivAt).scomp t
      (dz t)).hasDerivWithinAt) (by
      intro t h
      have ht := Ico_subset_Icc_self h
      have hl := left t ht
      have hsize : 30 ≤ ‖z t‖ := by
        have := Complex.re_le_norm (-(z t)); simp only [Complex.neg_re,norm_neg] at this
        linarith [(hre t ht).1]
      have small := quartic_sheet_deriv_bound hg hi hl hsize
      simp only [smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos,
        hi _ hl,Complex.norm_exp,neg_mul,Complex.neg_re]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (mul_le_of_le_one_right (Real.exp_pos _).le small).trans
      exact Real.exp_le_exp.mpr (by linarith [(hre t ht).2]))
  simpa [z,d,div_eq_mul_inv] using est

#print axioms quartic_sheet_rotate

private theorem quartic_fourier_integrable {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (-(a : ℂ)*(x : ℂ)^4 + (ω : ℂ)*I*x)) := by
  apply ((integrable_exp_neg_mul_sq ha).const_mul (Real.exp a)).mono'
  · exact (by fun_prop : Continuous (fun x : ℝ ↦ Complex.exp (-(a : ℂ)*(x : ℂ)^4 + (ω : ℂ)*I*x))).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Complex.norm_exp,← Real.exp_add,Real.exp_le_exp]
  simp [← Complex.ofReal_pow,Complex.mul_re,Complex.mul_im]
  nlinarith [mul_nonneg ha.le (sq_nonneg (x^2-1)),mul_nonneg ha.le (sq_nonneg x)]

/-- When the right contour runs from the real valley to the imaginary valley,
the reflected contour runs from the left real valley to the same imaginary
valley. The difference of primitive increments recovers the full Fourier mode. -/
theorem quartic_fourier_from_valleys {a : ℝ} (ha : 0 < a) (ω : ℝ)
    {F : ℂ → ℂ} (hF : ∀ z, HasDerivAt F (Complex.exp (-(a : ℂ)*z^4 + (ω : ℂ)*I*z)) z)
    {R U : ℝ → ℂ} (hR : Tendsto (fun t ↦ (R t).re) atTop atTop)
    (hU : Tendsto (fun t ↦ (U t).im) atTop atTop)
    (hr : ∀ᶠ t in atTop, |(R t).im| ≤ (R t).re/3)
    (hu : ∀ᶠ t in atTop, |(U t).re| ≤ (U t).im/3) :
    Tendsto (fun t ↦ (F (R t) - F (U t)) + (F (-star (U t)) - F (-star (R t))))
      atTop (𝓝 (∫ x : ℝ, Complex.exp (-(a : ℂ)*(x : ℂ)^4 + (ω : ℂ)*I*x))) := by
  let r (t : ℝ) := (R t).re
  have e₁ := quartic_valley_connector ha ω (η := 1) (by norm_num) hF hR hr
  have e₂ := quartic_valley_connector ha ω (η := (-1)) (by norm_num) hF hR
    (Y := fun t ↦ -(R t).im) (by simpa using hr)
  have e₃ := quartic_valley_connector ha ω (η := I) (by norm_num [pow_succ]) hF hU
    (Y := fun t ↦ -(U t).re) (by simpa using hu)
  have e₄ := quartic_valley_connector ha ω (η := I) (by norm_num [pow_succ]) hF hU hu
  have h₁ : ∀ z : ℂ, (z.re : ℂ)+I*(z.im : ℂ) = z := by intro z; apply Complex.ext <;> simp
  have h₂ : ∀ z : ℂ, -((z.re : ℂ)+I*(-z.im : ℝ)) = -star z := by intro z; apply Complex.ext <;> simp
  have h₃ : ∀ z : ℂ, I*((z.im : ℂ)+I*(-z.re : ℝ)) = z := by intro z; apply Complex.ext <;> simp
  have h₄ : ∀ z : ℂ, I*((z.im : ℂ)+I*(z.re : ℂ)) = -star z := by intro z; apply Complex.ext <;> simp
  simp only [one_mul,h₁] at e₁
  simp only [neg_one_mul,h₂] at e₂
  simp only [h₃] at e₃
  simp only [h₄] at e₄
  have he := intervalIntegral_tendsto_integral (quartic_fourier_integrable ha ω)
    (tendsto_neg_atTop_atBot.comp hR) hR
  have hreal (t : ℝ) :
      (∫ x in -(r t)..r t, Complex.exp (-(a : ℂ)*(x : ℂ)^4 + (ω : ℂ)*I*x)) =
        F (r t : ℂ) - F (-(r t : ℂ)) := by
    rw [← Complex.ofReal_neg (r t)]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ F x)
    · intro x _; exact (hF x).comp_ofReal
    · exact (by fun_prop : Continuous (fun x : ℝ ↦ Complex.exp (-(a : ℂ)*(x : ℂ)^4 + (ω : ℂ)*I*x))).intervalIntegrable ..
  have he' := he.congr (fun t ↦ hreal t)
  convert (((he'.add e₁).sub e₂).sub e₃).add e₄ using 2
  · rename_i t
    dsimp [r]
    abel
  · simp

set_option backward.isDefEq.respectTransparency false in
private theorem quartic_primitive_reflection {a ω : ℝ} {F : ℂ → ℂ}
    (hF : ∀ z, HasDerivAt F (Complex.exp (-(a : ℂ)*z^4 + (ω : ℂ)*I*z)) z) (z w : ℂ) :
    F (-star w) - F (-star z) = star (F z - F w) := by
  have refl (v : ℂ) : F (-star v)+star (F v) = F 0+star (F 0) := by
    let H (t : ℝ) := F (-((t : ℂ)*star v))+star (F ((t : ℂ)*v))
    have dH (t : ℝ) : HasDerivAt H 0 t := by
      have dr := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v
      have dl := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (star v)).neg
      have hh := ((hF _).scomp t dl).add ((hF _).scomp t dr).star
      convert hh using 1
      · rfl
      · simp [Pi.neg_apply,smul_eq_mul,← Complex.exp_conj,Even.neg_pow (by decide : Even 4)]
    have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H) (a := 0) (b := 1)
      (fun t _ ↦ dH t) (intervalIntegrable_const (c := (0 : ℂ)))
    simpa [H,sub_eq_zero] using eqn.symm
  rw [star_sub]
  linear_combination refl w - refl z

private theorem quartic_constants :
    ∃ k : ℝ, 0 < k ∧
      let c := (k : ℂ)*((Real.sqrt 3 : ℂ)+I)
      c^3 = (Real.pi : ℂ)/2*I ∧ (c^4).re < 0 ∧
      (modeScale 4 : ℂ)*saddleAction 4 0 = -3*c^4 ∧
      (modeScale 4 : ℂ)*saddleAction 4 1 = star (-3*c^4) := by
  let b := (Real.pi/2)^(1/3 : ℝ)
  have hb : 0 < b := Real.rpow_pos_of_pos Real.pi_div_two_pos _
  have hb3 : b^3 = Real.pi/2 := by unfold b; rw [← Real.rpow_mul_natCast Real.pi_div_two_pos.le]; norm_num
  have hmode : modeScale 4 = b^4 := by
    unfold modeScale b
    norm_num [← Real.rpow_mul_natCast Real.pi_div_two_pos.le]
    rw [show 2*Real.pi/4 = Real.pi/2 by ring]
  let c := ((b/2 : ℝ) : ℂ)*((Real.sqrt 3 : ℂ)+I)
  have hs : (Real.sqrt 3 : ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hb' : (b : ℂ)^3 = (Real.pi : ℂ)/2 := by rw [← Complex.ofReal_pow,hb3]; push_cast; rfl
  have hc : c^3 = (Real.pi : ℂ)/2*I := by
    unfold c
    rw [Complex.ofReal_div,mul_pow,div_pow,hb']
    push_cast
    linear_combination ((Real.pi : ℂ)/16)*((Real.sqrt 3 : ℂ)+3*I)*hs +
      ((Real.pi : ℂ)/16)*(3*(Real.sqrt 3 : ℂ)+I)*Complex.I_sq
  have c4 : c^4 = (Real.pi : ℂ)/2*I*c := by rw [← hc]; ring
  have angle₀ : saddleAngle 4 0 = Real.pi/6 := by norm_num [saddleAngle]
  have angle₁ : saddleAngle 4 1 = Real.pi - Real.pi/6 := by norm_num [saddleAngle]; ring
  have point (i : ℕ) : saddlePoint 4 i = (Real.cos (saddleAngle 4 i) : ℂ) +
      (Real.sin (saddleAngle 4 i) : ℂ)*I := by
    rw [saddlePoint,mul_comm,Complex.exp_ofReal_mul_I]
  refine ⟨b/2,by positivity,hc,?_,?_,?_⟩
  · change (c^4).re < 0
    rw [c4]
    simp [c,Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
    positivity
  · change _ = -3*c^4
    rw [c4,hmode,saddleAction_eq (by decide),point,angle₀,Real.cos_pi_div_six,Real.sin_pi_div_six]
    unfold c; push_cast
    rw [show (b : ℂ)^4 = (b : ℂ)^3*b by ring,hb']
    norm_num; ring
  · change _ = star (-3*c^4)
    rw [c4,hmode,saddleAction_eq (by decide),point,angle₁,Real.sin_pi_sub,Real.cos_pi_sub,
      Real.cos_pi_div_six,Real.sin_pi_div_six]
    unfold c
    push_cast
    rw [show (b : ℂ)^4 = (b : ℂ)^3*b by ring,hb']
    simp; ring

/-- Signed parametrization, smooth through the saddle. Its real part before
rotation is x = 1+t² and its imaginary part squared is x²-1/x. -/
noncomputable def quarticContour (k t : ℝ) : ℂ :=
  let x := 1+t^2
  let y := t*Real.sqrt (x+1+1/x)
  (k : ℂ)*((Real.sqrt 3 : ℂ)+I)*((x : ℂ)+I*(y : ℂ))

/-- The two ends of the smooth contour use precisely the explicit incident roots. -/
theorem quarticContour_halves (k : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let c := (k : ℂ)*((Real.sqrt 3 : ℂ)+I)
    quarticContour k t = c * quarticUpper (1+t^2) ∧
    quarticContour k (-t) = c * star (quarticUpper (1+t^2)) := by
  let X := 1+t^2
  have hx : 0 < X := by unfold X; positivity
  have hy : t * Real.sqrt (X+1+1/X) = Real.sqrt (X^2-1/X) := by
    rw [← Real.sqrt_sq (mul_nonneg ht (Real.sqrt_nonneg _)), mul_pow,Real.sq_sqrt (by positivity)]
    congr 1
    rw [show t^2 = X-1 by unfold X; ring]
    field_simp; ring
  dsimp only
  unfold quarticContour quarticUpper
  simp only [even_two.neg_pow,neg_mul, ← show X = 1+t^2 from rfl,hy]
  constructor
  · trivial
  · simp

/-- At the physical saddle scale, the phase along the right contour is affine
in the explicit normalized quartic phase. -/
theorem quarticContour_physical_phase (a k t : ℝ) :
    let c := (k : ℂ)*((Real.sqrt 3 : ℂ)+I)
    let x := 1+t^2
    (a : ℂ)*quarticContour k t^4 - ((32*a*k^3 : ℝ) : ℂ)*I*quarticContour k t =
      (a : ℂ)*c^4*(((-4*x^4+1/x^2 : ℝ) : ℂ)) := by
  intro c x
  have hr : (Real.sqrt 3 : ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hc : c^3 = 8*I*(k : ℂ)^3 := by
    unfold c
    rw [mul_pow]
    linear_combination (k : ℂ)^3*((Real.sqrt 3 : ℂ)+3*I)*hr +
      (k : ℂ)^3*(3*(Real.sqrt 3 : ℂ)+I)*Complex.I_sq
  let w (t : ℝ) := if 0 ≤ t then quarticUpper (1+t^2) else star (quarticUpper (1+t^2))
  have hw : quarticContour k t = c*w t := by
    by_cases ht : 0 ≤ t
    · simpa [w,ht,c] using (quarticContour_halves k ht).1
    · simpa [w,ht,c,even_two.neg_pow] using (quarticContour_halves k (t := -t) (by linarith)).2
  have phase : universalPoly 4 (w t) = ((3-4*x^4+1/x^2 : ℝ) : ℂ) := by
    have hx : 1 ≤ x := by unfold x; nlinarith [sq_nonneg t]
    change universalPoly 4 (if 0 ≤ t then quarticUpper x else star (quarticUpper x)) = _
    split
    · exact quarticUpper_phase hx
    · exact quarticLower_phase hx
  simp only [universalPoly] at phase
  norm_num at phase
  push_cast at phase ⊢
  rw [hw,mul_pow]
  linear_combination (a : ℂ)*c^4*phase + 4*(a : ℂ)*c*w t*hc

private theorem quarticContour_smooth (k : ℝ) : ContDiff ℝ 1 (quarticContour k) := by
  let X (t : ℝ) := 1+t^2
  have hx : ContDiff ℝ 1 X := by unfold X; fun_prop
  have hn (t : ℝ) : X t ≠ 0 := by unfold X; positivity
  have hy : ContDiff ℝ 1 (fun t : ℝ ↦ t*Real.sqrt (X t+1+1/X t)) :=
    contDiff_id.mul (((hx.add contDiff_const).add (contDiff_const.div hx hn)).sqrt
      (fun t ↦ by change 1+t^2+1+1/(1+t^2) ≠ 0; positivity))
  exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp hx).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hy)))

private theorem quarticContour_valleys {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t ↦ (quarticContour k (-t)).re) atTop atTop ∧
    Tendsto (fun t ↦ (quarticContour k t).im) atTop atTop ∧
    (∀ᶠ t in atTop, |(quarticContour k (-t)).im| ≤ (quarticContour k (-t)).re/3) ∧
    (∀ᶠ t in atTop, |(quarticContour k t).re| ≤ (quarticContour k t).im/3) := by
  let x (t : ℝ) := 1+t^2
  have hx : Tendsto x atTop atTop :=
    tendsto_atTop_mono (fun t ↦ by dsimp [x]; linarith : ∀ t : ℝ, t^2 ≤ x t) (tendsto_pow_atTop (by decide))
  have big := (hx.atTop_mul_const hk)
  have h : ∀ᶠ t : ℝ in atTop,
      x t*k ≤ (quarticContour k (-t)).re ∧ x t*k ≤ (quarticContour k t).im ∧
      |(quarticContour k (-t)).im| ≤ (quarticContour k (-t)).re/3 ∧
      |(quarticContour k t).re| ≤ (quarticContour k t).im/3 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    let X := x t
    let Y := t*Real.sqrt (X+1+1/X)
    have hX : 4 ≤ X := by dsimp [X,x]; nlinarith
    have hpos : 0 < X := by linarith
    have hy : 0 ≤ Y := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hsq : Y^2 = X^2-1/X := by
      dsimp only [Y]; rw [mul_pow,Real.sq_sqrt (by positivity)]
      rw [show t^2 = X-1 by dsimp [X,x]; ring]
      field_simp; ring
    have low : 19*X/20 ≤ Y := by
      have hsmall : 1/X ≤ 1 := (div_le_one hpos).2 (by linarith)
      nlinarith [sq_nonneg (X-4)]
    have high : Y ≤ X := by nlinarith [one_div_pos.mpr hpos]
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hs0 := Real.sqrt_nonneg 3
    have hsl : 17/10 ≤ Real.sqrt 3 := by nlinarith
    have hsu : Real.sqrt 3 ≤ 7/4 := by nlinarith
    have a₁ := mul_le_mul_of_nonneg_right hsl hpos.le
    have a₂ := mul_le_mul_of_nonneg_right hsu hpos.le
    have b₁ := mul_le_mul_of_nonneg_right hsl hy
    have b₂ := mul_le_mul_of_nonneg_right hsu hy
    simp only [quarticContour,even_two.neg_pow,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      zero_mul,mul_zero,one_mul,zero_add,add_zero,sub_zero,neg_mul]
    change X*k ≤ _ ∧ X*k ≤ _ ∧ _ ∧ _
    simp only [← show x t = 1+t^2 from rfl, ← show X = x t from rfl]
    simp only [← show Y = t*Real.sqrt (X+1+1/X) from rfl]
    rw [abs_le,abs_le]
    constructor
    · nlinarith [mul_nonneg hk.le (show 0 ≤ Real.sqrt 3*X+Y-X by linarith)]
    constructor
    · nlinarith [mul_nonneg hk.le (show 0 ≤ Real.sqrt 3*Y by positivity)]
    constructor <;> constructor <;>
      nlinarith [mul_nonneg hk.le (show 0 ≤ Real.sqrt 3*X+Y+3*(X-Real.sqrt 3*Y) by linarith)]
  exact ⟨tendsto_atTop_mono' _ (h.mono fun _ ht ↦ ht.1) big,
    tendsto_atTop_mono' _ (h.mono fun _ ht ↦ ht.2.1) big,
    h.mono (fun _ ht ↦ ht.2.2.1), h.mono (fun _ ht ↦ ht.2.2.2)⟩

/-- The whole-line Fourier integral is the limit of the two oriented contour
integrals. For positive frequency the physical saddle scale is chosen by
32*a*k³ = ω. The contour formula itself holds for every positive scale. -/
theorem quartic_fourier_contour {a k : ℝ} (ha : 0 < a) (hk : 0 < k) (ω : ℝ) :
    let f := fun z : ℂ ↦ Complex.exp (-(a : ℂ)*z^4 + (ω : ℂ)*I*z)
    let γ := quarticContour k
    let δ := fun t ↦ -star (γ t)
    Tendsto (fun T : ℝ ↦ (∫ t in -T..T, f (δ t)*deriv δ t) -
      (∫ t in -T..T, f (γ t)*deriv γ t)) atTop (𝓝 (∫ x : ℝ, f x)) := by
  intro f γ δ
  have hf : Differentiable ℂ f := by unfold f; fun_prop
  obtain ⟨F,hF⟩ := hf.isExactOn_univ
  have hγ : ContDiff ℝ 1 γ := quarticContour_smooth k
  have hδ : ContDiff ℝ 1 δ := (Complex.conjCLE.contDiff.comp hγ).neg
  have int (c : ℝ → ℂ) (hc : ContDiff ℝ 1 c) (T : ℝ) :
      (∫ t in -T..T, f (c t)*deriv c t) = F (c T)-F (c (-T)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F ∘ c)
    · intro t _
      simpa [smul_eq_mul,mul_comm] using (hF (c t) trivial).scomp t ((hc.differentiable one_ne_zero t).hasDerivAt)
    · exact ((hf.continuous.comp hc.continuous).mul (hc.continuous_deriv le_rfl)).intervalIntegrable ..
  obtain ⟨hR,hU,hr,hu⟩ := quarticContour_valleys hk
  apply (quartic_fourier_from_valleys ha ω (fun z ↦ hF z trivial) (R := fun t ↦ γ (-t))
    (U := γ) hR hU hr hu).congr
  intro T
  rw [int γ hγ,int δ hδ]
  dsimp only [δ]
  abel

open scoped FourierTransform
private noncomputable def quarticProfile (a x : ℝ) : ℂ := Real.exp (-a*x^4)

private theorem quartic_moment {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x^k * Real.exp (-a*x^4)) := by
  have h : Integrable (fun x : ℝ ↦ |x|^k * Real.exp (-a*|x|^4)) := by
    apply Integrable.of_integral_ne_zero
    change (∫ x : ℝ, (fun y : ℝ ↦ y^k*Real.exp (-a*y^4)) |x|) ≠ 0
    rw [integral_comp_abs (f := fun y : ℝ ↦ y^k*Real.exp (-a*y^4))]
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 4) (q := k) (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1 : ℝ) < (k : ℝ)) ha
    simp only [Real.rpow_natCast,Real.rpow_ofNat] at h
    rw [h]
    have := Real.Gamma_pos_of_pos (show 0 < ((k : ℝ)+1)/4 by positivity)
    positivity
  apply h.mono' (by fun_prop)
  exact ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs,Even.pow_abs (by decide : Even 4),abs_of_pos (Real.exp_pos _)]

private theorem quarticProfile_decay {a : ℝ} (ha : 0 < a) :
    Asymptotics.IsBigO (cocompact ℝ) (quarticProfile a) (fun x : ℝ ↦ |x| ^ (-(2 : ℝ))) := by
  apply Physical.decay_of_bound (C := 2+1/a)
  intro x
  simp only [quarticProfile,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-a*x^4) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha.le (pow_nonneg (sq_nonneg x) 2)])
  by_cases hx : x^2 ≤ 1
  · nlinarith [mul_le_mul_of_nonneg_right hx (Real.exp_pos (-a*x^4)).le,one_div_pos.mpr ha]
  · have h₁ : x^2 ≤ x^4 := by nlinarith [sq_nonneg (x^2-1)]
    have h₂ : x^2*Real.exp (-a*x^4) ≤ 1/a := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) ha]
      nlinarith [mul_le_mul_of_nonneg_left h₁ ha.le, Real.add_one_le_exp (a*x^4)]
    linarith

private theorem quarticProfile_fourier_decay {a : ℝ} (ha : 0 < a) :
    Asymptotics.IsBigO (cocompact ℝ) (𝓕 (quarticProfile a)) (fun x : ℝ ↦ |x| ^ (-(2 : ℝ))) := by
  let f (x : ℝ) := Real.exp (-a*x^4)
  have df (x : ℝ) : HasDerivAt f ((-4*a)*x^3*f x) x := by
    convert ((hasDerivAt_pow 4 x).const_mul (-a)).exp using 1
    dsimp [f]; ring
  have ddf (x : ℝ) : HasDerivAt (fun y ↦ (-4*a)*y^3*f y)
      ((16*a^2*x^6-12*a*x^2)*f x) x := by
    convert ((hasDerivAt_pow 3 x).const_mul (-4*a)).mul (df x) using 1
    norm_num; ring
  have d1 : deriv (quarticProfile a) = fun x ↦ (((-4*a)*x^3*f x : ℝ) : ℂ) :=
    funext fun x ↦ (df x).ofReal_comp.deriv
  apply Physical.decay_of_bound
  apply Real.one_add_sq_mul_norm_fourier_le
  · exact Complex.ofRealCLM.contDiff.comp (by dsimp [f]; fun_prop : ContDiff ℝ 2 f)
  · intro k hk
    interval_cases k
    · rw [iteratedDeriv_zero]
      apply (quartic_fourier_integrable ha 0).congr
      exact ae_of_all _ fun x ↦ by simp [quarticProfile]
    · rw [iteratedDeriv_one,d1]
      simpa [f,mul_assoc] using ((quartic_moment ha 3).const_mul (-4*a)).ofReal (𝕜 := ℂ)
    · rw [iteratedDeriv_succ,iteratedDeriv_one,d1]
      have h := (((quartic_moment ha 6).const_mul (16*a^2)).sub
        ((quartic_moment ha 2).const_mul (12*a))).ofReal (𝕜 := ℂ)
      apply h.congr
      apply ae_of_all
      intro x
      rw [(ddf x).ofReal_comp.deriv]
      simp [f,sub_mul,mul_assoc]

private theorem quarticProfile_fourier (a w : ℝ) :
    𝓕 (quarticProfile a) w =
      ∫ x : ℝ, Complex.exp (-(a : ℂ)*(x : ℂ)^4 + ((-2*Real.pi*w : ℝ) : ℂ)*I*x) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  apply ae_of_all; intro x
  simp only [quarticProfile,Complex.ofReal_exp,smul_eq_mul,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The regularized quartic theta series is exactly the sum of the nonzero
whole-line Fourier modes, with one representative per frequency pair. -/
theorem quartic_regular_fourier {p : ℝ} (hp : 0 < p) :
    regularThetaD 4 p = ∑' n : ℕ+, ∫ x : ℝ, Complex.exp
      (-((1/p^3 : ℝ) : ℂ)*(x : ℂ)^4 + ((2*Real.pi*(n : ℝ) : ℝ) : ℂ)*I*x) := by
  let a := 1/p^3
  have ha : 0 < a := by unfold a; positivity
  let f := quarticProfile a
  have hf : Continuous f := by unfold f quarticProfile; fun_prop
  have h₁ := quarticProfile_decay ha
  have h₂ := quarticProfile_fourier_decay ha
  have hsum (g : ℝ → ℂ) (h : Asymptotics.IsBigO (cocompact ℝ) g (fun x : ℝ ↦ |x| ^ (-(2 : ℝ)))) :
      Summable (fun n : ℤ ↦ g n) := summable_of_isBigO
    (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2)) (h.comp_tendsto Int.tendsto_coe_cofinite)
  have hpoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay hf (by norm_num : (1:ℝ)<2) h₁ h₂ 0
  simp only [zero_add,QuotientAddGroup.mk_zero,fourier_eval_zero,mul_one] at hpoisson
  have evenF (w : ℝ) : 𝓕 f (-w) = 𝓕 f w := by
    rw [quarticProfile_fourier,quarticProfile_fourier,← integral_neg_eq_self]
    apply integral_congr_ae
    apply ae_of_all; intro x; simp [Even.neg_pow (by decide : Even 4)]
  have ep : (fun n : ℤ ↦ f n).Even := by intro n; simp [f,quarticProfile,Even.neg_pow (by decide : Even 4)]
  have ef : (fun n : ℤ ↦ 𝓕 f n).Even := fun n ↦ by simpa only [Int.cast_neg] using evenF n
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat ep (hsum f h₁),
      tsum_int_eq_zero_add_two_mul_tsum_pnat ef (hsum _ h₂)] at hpoisson
  have hnat := tsum_zero_pnat_eq_tsum_nat (summable_int_iff_summable_nat_and_neg.mp (hsum f h₁)).1
  have hz : 𝓕 f 0 = 2*(((a ^ (-(1:ℝ)/4) * Real.Gamma (1+1/4) : ℝ) : ℂ)) := by
    rw [quarticProfile_fourier]
    simp only [mul_zero,Complex.ofReal_zero,zero_mul,add_zero]
    have hg := _root_.integral_exp_neg_mul_rpow (p := 4) (by norm_num) ha
    simp only [Real.rpow_ofNat] at hg
    have hh := integral_comp_abs (f := fun x : ℝ ↦ Real.exp (-a*x^4))
    simp only [Even.pow_abs (by decide : Even 4), hg, add_comm (1/4 : ℝ) 1] at hh
    have hc := congrArg (fun y : ℝ ↦ (y : ℂ)) hh
    rw [← integral_complex_ofReal] at hc
    simpa only [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_add, two_mul] using hc
  have hm (n : ℕ+) : 𝓕 f ((n : ℕ) : ℝ) = ∫ x : ℝ, Complex.exp
      (-(a : ℂ)*(x : ℂ)^4 + ((2*Real.pi*(n : ℝ) : ℝ) : ℂ)*I*x) := by
    rw [← evenF,quarticProfile_fourier]; simp
  simp only [Int.cast_natCast,Int.cast_zero,Nat.cast_zero,hz,hm,two_nsmul] at hnat hpoisson
  have hf0 : f 0 = 1 := by simp [f,quarticProfile]
  rw [hf0] at hnat hpoisson
  change (∑' n : ℕ, f n) - (1/2+_) = _
  rw [← hnat]
  norm_num [a] at hpoisson ⊢
  linear_combination hpoisson/2

/-- All quartic frequencies evaluate the same physical integral at a dilated
temperature parameter. The factor n⁻¹ is the real Jacobian. -/
theorem quartic_fourier_mode_scale (p : ℝ) (n : ℕ+) :
    let s := (n : ℝ) ^ (4/3 : ℝ)
    (∫ x : ℝ, Complex.exp (-((1/p^3 : ℝ) : ℂ)*(x : ℂ)^4 +
      ((2*Real.pi*(n : ℝ) : ℝ) : ℂ)*I*x)) =
      (n : ℝ)⁻¹ • ∫ y : ℝ, Complex.exp (-((1/(s*p)^3 : ℝ) : ℂ)*(y : ℂ)^4 +
        ((2*Real.pi : ℝ) : ℂ)*I*y) := by
  intro s
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.property
  have hs : s^3 = (n : ℝ)^4 := by
    unfold s
    rw [← Real.rpow_mul_natCast hn.le]; norm_num
  let f (y : ℝ) := Complex.exp (-((1/(s*p)^3 : ℝ) : ℂ)*(y : ℂ)^4 + ((2*Real.pi : ℝ) : ℂ)*I*y)
  have h := Measure.integral_comp_mul_left f (n : ℝ)
  rw [abs_of_pos (inv_pos.mpr hn)] at h
  rw [← h]
  apply integral_congr_ae
  apply ae_of_all; intro x
  unfold f
  rw [mul_pow,hs]
  push_cast
  field_simp

private theorem quartic_dir_mem (s : Fin 2) : saddleAction 4 s.val ∈ activeSaddles 4 := by
  classical
  simp only [activeSaddles, show Even 4 by decide, ↓reduceIte]
  exact Finset.mem_image.mpr ⟨s.val,Finset.mem_range.mpr s.isLt,rfl⟩

/-- A normalized real Laplace formula for each nonzero Fourier mode suffices
for the quartic profile. Poisson, the zero mode and the exchange of the two
saddle terms with the frequency sum are discharged in this constructor. -/
noncomputable def quarticProfileOfFourierKernels
    (K : Fin 2 → ℕ+ → ℝ → ℂ) (A : Fin 2 → ℕ+ → ℂ) (B : ℝ)
    (hK : ∀ s n, AnalyticOnNhd ℝ (K s n) (Ici 0))
    (hb : ∀ s n u, 0 ≤ u → ‖K s n u‖ ≤ 1) (hn : ∀ n, K 0 n 0 ≠ 0)
    (hB : 0 ≤ B) (hA : ∀ s n, ‖A s n‖ ≤ B) (hA₀ : ∀ n, A 0 n ≠ 0)
    (hm : ∀ᶠ p : ℝ in atTop, ∀ n : ℕ+,
      (∫ x : ℝ, Complex.exp (-((1/p^3 : ℝ) : ℂ)*(x : ℂ)^4 +
        ((2*Real.pi*(n : ℝ) : ℝ) : ℂ)*I*x)) =
      ∑ s : Fin 2, Complex.exp (-allDRate 4 ((modeScale 4 : ℂ)*saddleAction 4 s.val) n*p) *
        (A s n * (p^(3/2 : ℝ) • LaplaceWave.moment (K s n) 0 p))) :
    AllDStokesProfile 4 (by decide) := by
  have hr (s : Fin 2) : 0 < ((modeScale 4 : ℂ)*saddleAction 4 s.val).re := by
    rw [Complex.re_ofReal_mul]
    exact mul_pos (modeScale_pos (by decide)) (activeSaddles_re_pos (by decide) (quartic_dir_mem s))
  let W (s : Fin 2) := allDWaveJet 4 (by decide) _ (hr s) (K s)
    (fun n u hu ↦ hb s n u hu.le) (A s) B hB (hA s) 0
  have hz (j : ℕ) : iteratedDeriv j (fun _ : ℝ ↦ (0 : ℂ)) = fun _ ↦ 0 := by ext; simp
  refine {
    Saddle := Fin 2, principal := 0, saddleDir := fun s ↦ saddleAction 4 s.val
    saddleDir_mem := quartic_dir_mem, saddleDir_principal := rfl
    saddleDir_ne_principal := fun s hs he ↦ hs (Fin.ext (saddleAction_im_inj (d := 4)
      (by decide) (by omega) (by decide) (congrArg Complex.im he)))
    kernel := K, kernel_analytic := hK, kernel_bound := hb, kernel_principal_zero := hn
    pref := A, prefBound := B, prefBound_nonneg := hB, pref_bound := hA, pref_principal_ne_zero := hA₀
    bg := fun _ ↦ 0
    bg_diff := fun j ↦ by rw [hz]; exact Eventually.of_forall (fun _ ↦ differentiableAt_const _)
    bg_bound := fun j ↦ ⟨0,0,le_rfl,by rw [hz]; simp⟩
    bg_powerClass := fun j ↦ by rw [hz]; exact PowerClass.zero _
    regular_eq := ?_ }
  filter_upwards [eventually_gt_atTop (0 : ℝ),hm,(W 0).norm_summable,(W 1).norm_summable]
    with p hp hm h₀ h₁
  rw [quartic_regular_fourier hp]
  simp only [zero_add,Fin.sum_univ_two]
  change _ = (W 0).value p + (W 1).value p
  rw [WaveExpansion.value,WaveExpansion.value,← h₀.of_norm.tsum_add h₁.of_norm]
  apply tsum_congr
  intro n
  simpa only [Fin.sum_univ_two,W,WaveExpansion.term,allDWaveJet,LaplaceWave.amplitude] using hm n

/-- Only the unit-frequency integral needs a Laplace evaluation. Scaling builds
all other kernels and prefactors, including the uniform frequency bound. -/
noncomputable def quarticProfileOfUnitMode (K : Fin 2 → ℝ → ℂ) (A : Fin 2 → ℂ)
    (hK : ∀ s, AnalyticOnNhd ℝ (K s) (Ici 0))
    (hb : ∀ s u, 0 ≤ u → ‖K s u‖ ≤ 1) (hn : K 0 0 ≠ 0) (hA : A 0 ≠ 0)
    (hm : ∀ᶠ y : ℝ in atTop,
      (∫ x : ℝ, Complex.exp (-((1/y^3 : ℝ) : ℂ)*(x : ℂ)^4 +
        ((2*Real.pi : ℝ) : ℂ)*I*x)) =
      ∑ s : Fin 2, Complex.exp (-((modeScale 4 : ℂ)*saddleAction 4 s.val)*y) *
        (A s * ((Real.sqrt y : ℂ) * raySum (K s) y))) :
    AllDStokesProfile 4 (by decide) := by
  let scale (n : ℕ+) := (n : ℝ) ^ (4/3 : ℝ)
  have hn₁ (n : ℕ+) : 1 ≤ (n : ℝ) := by exact_mod_cast n.property
  have hs₁ (n : ℕ+) : 1 ≤ scale n := Real.one_le_rpow (hn₁ n) (by norm_num)
  have hs (n : ℕ+) : 0 < scale n := lt_of_lt_of_le zero_lt_one (hs₁ n)
  let κ (s : Fin 2) (n : ℕ+) (u : ℝ) := K s (u/scale n)
  let c (n : ℕ+) := Real.sqrt (scale n)/(n : ℝ)
  have hc (n : ℕ+) : 0 < c n := div_pos (Real.sqrt_pos.mpr (hs n)) ((zero_lt_one.trans_le (hn₁ n)))
  have hc₁ (n : ℕ+) : c n ≤ 1 := by
    apply (div_le_one (zero_lt_one.trans_le (hn₁ n))).2
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    simpa only [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_le (hn₁ n) (by norm_num : (4/3 : ℝ) ≤ 2)
  apply quarticProfileOfFourierKernels κ (fun s n ↦ (c n : ℂ)*A s) (‖A 0‖+‖A 1‖)
  · intro s n u hu
    exact (hK s (u/scale n) (div_nonneg hu (hs n).le)).comp (f := fun y : ℝ ↦ y/scale n)
      (show AnalyticAt ℝ (fun y : ℝ ↦ y/scale n) u from analyticAt_id.div analyticAt_const (hs n).ne')
  · exact fun s n u hu ↦ hb s _ (div_nonneg hu (hs n).le)
  · simpa [κ] using hn
  · positivity
  · intro s n
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hc n)]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hc₁ n)).trans
    fin_cases s
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  · exact fun n ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr (hc n).ne') hA
  obtain ⟨L,hL⟩ := eventually_atTop.1 hm
  filter_upwards [eventually_ge_atTop L,eventually_gt_atTop (0 : ℝ)] with p hp hp₀ n
  have hscale := hL (scale n*p) (hp.trans (le_mul_of_one_le_left hp₀.le (hs₁ n)))
  rw [quartic_fourier_mode_scale p n,hscale,Finset.smul_sum]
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
  have hrate : allDRate 4 ((modeScale 4 : ℂ)*saddleAction 4 s.val) n =
      (scale n : ℂ)*((modeScale 4 : ℂ)*saddleAction 4 s.val) := by
    simp [allDRate, rAction, scale]
  rw [hsum,hmom,hrate,hpow,Real.sqrt_mul (hs n).le]
  simp only [Complex.real_smul,c,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_div]
  ring_nf

private theorem quartic_ray_to_contour {A u : ℂ} {p : ℝ} {g j F : ℂ → ℂ} {L σ : ℂ}
    (hA : A.re < 0) (ea : A = (p : ℂ)/u^2)
    (sheets : ∀ f ∈ ({g,j} : Set (ℂ → ℂ)), AnalyticOnNhd ℂ f {z | z.re < 0} ∧
      (∀ z : ℂ, z.re < 0 → universalPoly 4 (f z) = z) ∧
      Tendsto (fun r : ℝ ↦ f ((r : ℂ)*u^2)) (𝓝[>] 0) (𝓝 1))
    (hF : ∀ w, HasDerivAt F (Complex.exp (-A*universalPoly 4 w)) w)
    (orient : ∀ x : ℝ, 1 < x →
      let z := ((3-4*x^4+1/x^2 : ℝ) : ℂ)
      F (star (quarticUpper x)) - F (quarticUpper x) = σ*(F (g z)-F (j z)))
    (hL : Tendsto (fun v : ℝ ↦ F (g ((v : ℂ)/p*u^2))-F (j ((v : ℂ)/p*u^2))) atTop (𝓝 L)) :
    Tendsto (fun t : ℝ ↦ F (star (quarticUpper (1+t^2)))-F (quarticUpper (1+t^2))) atTop (𝓝 (σ*L)) := by
  have rot (f : ℂ → ℂ) (hf : f ∈ ({g,j} : Set (ℂ → ℂ))) := quartic_sheet_rotate hA
    (sheets f hf).1 (sheets f hf).2.1 hF
  have e (v : ℝ) : (v : ℂ)/A = (v : ℂ)/p*u^2 := by rw [ea,div_div_eq_mul_div]; ring
  have rl := (hL.sub (rot g (by simp))).add (rot j (by simp))
  simp only [sub_zero,add_zero,e] at rl
  have negLim : Tendsto (fun r : ℝ ↦ F (g (-(r : ℂ)))-F (j (-(r : ℂ)))) atTop (𝓝 L) := by
    apply rl.congr
    intro r
    abel
  let X (t : ℝ) := 1+t^2
  let v (t : ℝ) := 4*(X t)^4-3-1/(X t)^2
  have big : Tendsto v atTop atTop := by
    apply tendsto_atTop_mono' _ _ (tendsto_id (α := ℝ))
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    have h : 1 ≤ X t := by unfold X; nlinarith [sq_nonneg t]
    have hx : t ≤ X t := by unfold X; nlinarith [sq_nonneg (t-1)]
    have h4 := le_self_pow₀ h (by decide : 4 ≠ 0)
    have h2 := one_le_pow₀ h (n := 2)
    have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<1) h2
    change t ≤ 4*(X t)^4-3-1/(X t)^2
    linarith
  apply (tendsto_const_nhds.mul (negLim.comp big)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have eqv : -(v t : ℂ) = ((3-4*(X t)^4+1/(X t)^2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg]; congr 1; unfold v; ring
  change σ*(F (g (-(v t : ℂ)))-F (j (-(v t : ℂ)))) = _
  rw [eqv]
  exact (orient (X t) (by unfold X; nlinarith [sq_pos_of_pos ht])).symm

private theorem quartic_scaled_primitive {p : ℝ} (hp : 0 < p) {c : ℂ} (cn : c ≠ 0)
    (hc : c^3 = (Real.pi : ℂ)/2*I) {F : ℂ → ℂ}
    (hF : ∀ w, HasDerivAt F (cexp (-((p : ℂ)*c^4)*universalPoly 4 w)) w) :
    let B := (p : ℂ)*c
    let C := B*cexp (3*((p : ℂ)*c^4))
    ∀ z : ℂ, HasDerivAt (fun z ↦ C*F (z/B))
      (cexp (-((1/p^3 : ℝ) : ℂ)*z^4 + ((2*Real.pi : ℝ) : ℂ)*I*z)) z := by
  intro B C z
  have pn : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have bn : B ≠ 0 := mul_ne_zero pn cn
  have phase : 3*((p : ℂ)*c^4)-((p : ℂ)*c^4)*universalPoly 4 (z/B) =
      -((1/p^3 : ℝ) : ℂ)*z^4+((2*Real.pi : ℝ) : ℂ)*I*z := by
    calc
      _ = -z^4/(p : ℂ)^3+4*c^3*z := by
        dsimp [universalPoly,B]; field_simp; ring
      _ = _ := by rw [hc]; push_cast; ring
  have hh := ((hF (z/B)).comp z ((hasDerivAt_id z).div_const B)).const_mul C
  convert hh using 1
  dsimp [C]
  rw [← phase,sub_eq_add_neg,Complex.exp_add]
  simp only [neg_mul]
  field_simp
  dsimp [C]; ring


private theorem quartic_profile_exists : Nonempty (AllDStokesProfile 4 (by decide)) := by
  obtain ⟨k,hk,hc,hneg,h₀,h₁⟩ := quartic_constants
  let c := (k : ℂ)*((Real.sqrt 3 : ℂ)+I)
  change c^3 = _ at hc
  change (c^4).re < 0 at hneg
  change _ = -3*c^4 at h₀
  change _ = star (-3*c^4) at h₁
  have cn : c ≠ 0 := fun h ↦ by simp [h] at hneg
  let u := (c^2)⁻¹
  have un : u ≠ 0 := inv_ne_zero (pow_ne_zero _ cn)
  have eu : u^2 = (c^4)⁻¹ := by dsimp [u]; rw [inv_pow,← pow_mul]
  have hu : (u^2).re < 0 := by rw [eu,Complex.inv_re]; exact div_neg_of_neg_of_pos hneg (Complex.normSq_pos.mpr (pow_ne_zero _ cn))
  obtain ⟨g,j,G,K,M,sheets,hD,hG,hG0,hdecay,hM,hMK,hK,hK0,hKb⟩ :=
    universalPoly_normalized_kernel (d := 4) (by decide) hu
  obtain ⟨σ,hσ,orient⟩ := quartic_oriented_pair hu sheets hD (hG.continuousOn 0 (by simp)) hG0
  obtain ⟨L,hL⟩ := eventually_atTop.1 (hdecay.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1)))
  obtain ⟨N,hN⟩ := isCompact_Icc.bddAbove_image
    (hG.continuousOn.norm.mono (Icc_subset_Ici_self : Icc (0 : ℝ) L ⊆ Ici 0))
  have hb (r : ℝ) (hr : 0 < r) : ‖G r‖ ≤ max 1 N := by
    rcases le_total r L with h | h
    · exact (hN ⟨r,⟨hr.le,h⟩,rfl⟩).trans (le_max_right ..)
    · exact (hL r h).le.trans (le_max_left ..)
  let a := c*σ*u*(M : ℂ)/2
  let kernels (s : Fin 2) := if s = 0 then K else fun t ↦ star (K t)
  let coeff (s : Fin 2) := if s = 0 then a else star a
  refine ⟨quarticProfileOfUnitMode kernels coeff ?_ ?_ (by simpa [kernels] using hK0) ?_ ?_⟩
  · intro s
    fin_cases s
    · simpa [kernels] using hK
    · intro t ht
      change AnalyticAt ℝ (fun t ↦ star (K t)) t
      exact (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (hK t ht)
  · intro s t ht
    fin_cases s <;> simpa [kernels] using hKb t ht
  · simp only [coeff,ite_eq_left rfl]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero cn hσ) un) (Complex.ofReal_ne_zero.mpr hM.ne')) (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  let A := (p : ℂ)*c^4
  let B := (p : ℂ)*c
  let C := B*cexp (3*A)
  have bn : B ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') cn
  have ea : A = (p : ℂ)/u^2 := by rw [eu,div_inv_eq_mul]
  have ha : A.re < 0 := by change ((p : ℂ)*c^4).re < 0; rw [Complex.re_ofReal_mul]; exact mul_neg_of_pos_of_neg hp hneg
  have hf : Differentiable ℂ (fun w ↦ cexp (-A*universalPoly 4 w)) := by unfold universalPoly; fun_prop
  obtain ⟨F,hF⟩ := hf.isExactOn_univ
  have dF (w : ℂ) := hF w trivial
  have lap := incident_primitive_laplace hu hp sheets hD (hG.continuousOn.mono Ioi_subset_Ici_self) hb
    (F := F) (fun w ↦ by rw [← ea]; exact dF w)
  have right := quartic_ray_to_contour ha ea sheets dF (orient F) lap
  let Q (z : ℂ) := C*F (z/B)
  have dQ := quartic_scaled_primitive hp cn hc dF
  obtain ⟨hR,hU,hr,htop⟩ := quarticContour_valleys (mul_pos hp hk)
  let R (t : ℝ) := quarticContour (p*k) (-t)
  let U := quarticContour (p*k)
  have full := quartic_fourier_from_valleys (a := 1/p^3) (by positivity) (2*Real.pi)
    (F := Q) dQ (R := R) (U := U) hR hU hr htop
  let W := cexp (-((modeScale 4 : ℂ)*saddleAction 4 0)*p)*(a*((Real.sqrt p : ℂ)*raySum K p))
  have avg : raySum (betaAverage G) p = (M : ℂ)*raySum K p := by
    unfold raySum
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only
    rw [← hMK]
    simp only [Complex.real_smul]
    ring
  have hs : (Real.sqrt p : ℂ)^2 = (p : ℂ) := by exact_mod_cast Real.sq_sqrt hp.le
  have lim : Tendsto (fun t ↦ Q (R t)-Q (U t)) atTop (𝓝 W) := by
    have ht := (tendsto_const_nhds (x := C)).mul right
    have factor : C*(σ*(u/(2*(Real.sqrt p : ℂ))*raySum (betaAverage G) p)) = W := by
      dsimp [W,C,B,A,a]
      rw [avg,h₀,show -(-3*c^4)*(p : ℂ) = 3*((p : ℂ)*c^4) by ring]
      have sn : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
      field_simp
      rw [← hs]
    rw [factor] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t h
    have halves := quarticContour_halves (p*k) h
    have bval : ((p*k : ℝ) : ℂ)*((Real.sqrt 3 : ℂ)+I) = B := by dsimp [B,c]; push_cast; ring
    dsimp only at halves
    rw [bval] at halves
    dsimp only [R,U,Q]
    rw [halves.1,halves.2,mul_div_cancel_left₀ _ bn,mul_div_cancel_left₀ _ bn]
    ring
  have refLim := (continuous_star.tendsto W).comp lim
  have eval : (∫ x : ℝ, cexp (-((1/p^3 : ℝ) : ℂ)*(x : ℂ)^4+((2*Real.pi : ℝ) : ℂ)*I*x)) =
      W + star W := by
    apply tendsto_nhds_unique full
    apply (lim.add refLim).congr
    intro t
    change _ + star (Q (R t)-Q (U t)) = _
    rw [← quartic_primitive_reflection dQ]
  have conjRay : star (raySum K p) = raySum (fun t ↦ star (K t)) p := by
    change (starRingEnd ℂ) (∫ v in Ioi (0:ℝ), Real.exp (-v) • K (v/p)) = _
    rw [← integral_conj]; unfold raySum; congr 1; funext v; exact star_smul _ _
  rw [eval,Fin.sum_univ_two]
  simp only [kernels,coeff,ite_eq_left rfl,Fin.val_zero,Fin.val_one,one_ne_zero,ite_false]
  congr 1
  simp [W,h₀,h₁,star_mul,conjRay,← Complex.exp_conj]
  rw [show (starRingEnd ℂ) (3 : ℂ) = 3 from star_ofNat 3]
  ring_nf

/-- The unconditional quartic Stokes profile obtained by contour deformation. -/
noncomputable def stokesProfileFour : AllDStokesProfile 4 (by decide) :=
  Classical.choice quartic_profile_exists

#print axioms stokesProfileFour

#print axioms quarticProfileOfUnitMode
#print axioms quarticProfileOfFourierKernels
#print axioms quartic_fourier_mode_scale
#print axioms universalPoly_ray_density
#print axioms universalPoly_density_germ
#print axioms quarticContour_physical_phase
#print axioms quarticContour_halves
#print axioms quartic_regular_fourier
#print axioms quartic_fourier_contour
#print axioms quartic_fourier_from_valleys
#print axioms quartic_valley_connector
#print axioms quartic_axes
#print axioms quartic_sheet_quadrant
#print axioms universalPoly_incident_rays
#print axioms universalPoly_continue_path
#print axioms quartic_continued_sheet
#print axioms fourierContour_primitive
#print axioms quarticUpper_phase
#print axioms quarticLower_phase
end CubicTheta.AllD
