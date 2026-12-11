module

public import PakStokes.AllD.AllEvenAndAllD
import all PakStokes.AllD.AllEvenAndAllD

/-! The odd Fourier endpoint is the normalized Laplace transform of a bounded
analytic density. The inverse of the polynomial phase identifies the physical
contour. Pairing conjugate frequencies removes the constant part of its
Jacobian. The remaining dilated kernels converge analytically at zero and
obey a uniform bound on the entire positive ray. -/
public section
namespace CubicTheta.AllD
open Complex Filter Set MeasureTheory
open scoped Topology Interval

private theorem endpoint_inverse_escapes {d : ℕ} {g : ℝ → ℂ}
    (hi : ∀ v : ℝ, endpointPhase d (g v) = v) :
    Tendsto (fun v ↦ ‖g v‖) atTop atTop := by
  rw [tendsto_norm_atTop_iff_cobounded,Metric.cobounded_eq_cocompact]
  have hphase : Tendsto (fun v ↦ endpointPhase d (g v)) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
    apply tendsto_id.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
    simp [hi,Real.norm_eq_abs,abs_of_pos hv]
  exact le_trans (Filter.map_le_iff_le_comap.mp (by
    simpa only [Filter.map_map,Filter.Tendsto,Function.comp_def] using hphase :
      Filter.map (endpointPhase d) (Filter.map g atTop) ≤ _))
    (Filter.comap_cocompact_le (by unfold endpointPhase; fun_prop))

/-- The inverse issuing from zero approaches the central direction of its
decay sector. The sign is fixed by the imaginary part of the phase equation. -/
theorem endpoint_inverse_direction {d : ℕ} (hd : 3 ≤ d) {g : ℝ → ℂ}
    (h0 : g 0 = 0) (hc : Continuous g) (hi : ∀ v : ℝ, endpointPhase d (g v) = v) :
    (∀ v > 0, 0 < (g v).arg ∧ (g v).arg < Real.pi / (2*d)) ∧
    Tendsto (fun v ↦ (g v).arg) atTop (𝓝 (Real.pi / (2*d))) := by
  have dn : d ≠ 0 := by omega
  have dp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let θ := Real.pi / (2*d)
  have θp : 0 < θ := by dsimp [θ]; positivity
  have dθ : (d:ℝ)*θ = Real.pi/2 := by dsimp [θ]; field_simp
  have nz (v : ℝ) (hv : 0 < v) : g v ≠ 0 := by
    intro e
    exact (Complex.ofReal_ne_zero.mpr hv.ne') (by simpa [endpointPhase,e,dn] using (hi v).symm)
  have eqpow (v : ℝ) : (g v)^d = I*((v:ℂ)-g v) := by
    have h := hi v
    unfold endpointPhase at h
    linear_combination (norm := (ring_nf; simp [I_sq])) I*h
  have polar (v : ℝ) (hv : 0 < v) :
      (g v).im = ‖g v‖^d * Real.cos ((d:ℝ)*(g v).arg) := by
    have h := congrArg Real.Angle.cos (Complex.arg_pow_coe_angle (g v) d)
    rw [← Real.Angle.coe_nsmul,Real.Angle.cos_coe,Real.Angle.cos_coe,nsmul_eq_mul,
      Complex.cos_arg (pow_ne_zero _ (nz v hv)),norm_pow] at h
    rw [← h,eqpow,Complex.I_mul_re,Complex.sub_im,Complex.ofReal_im]
    field_simp [nz v hv]; ring
  have barrier (v : ℝ) (hv : 0 < v) : |(g v).arg| ≠ θ := by
    intro e
    have q := polar v hv
    rw [← Real.cos_abs,abs_mul,abs_of_pos dp,e,dθ,Real.cos_pi_div_two,mul_zero] at q
    have re_pos := (Complex.abs_arg_lt_pi_div_two_iff.mp (show |(g v).arg| < Real.pi/2 by
      rw [e]; dsimp [θ]; exact div_lt_div_of_pos_left Real.pi_pos two_pos (by
        have : (3:ℝ) ≤ d := by exact_mod_cast hd
        linarith))).resolve_right (nz v hv)
    have harg := Complex.arg_eq_zero_iff.mpr ⟨re_pos.le,q⟩
    rw [harg,abs_zero] at e
    exact θp.ne' e.symm
  let a (v : ℝ) := (1-I*(g v)^(d-1))⁻¹
  have d1 : d-1 ≠ 0 := by omega
  have ca : ContinuousAt a 0 := by
    unfold a
    apply ContinuousAt.inv₀
    · fun_prop
    · simp [h0,d1]
  have near := (Complex.continuousAt_arg (x := 1) (Or.inl (by norm_num))).tendsto
  have a0 : a 0 = 1 := by simp [a,h0,d1]
  have lim := (near.comp (a0 ▸ ca.tendsto)).abs
  have sm : ∀ᶠ v : ℝ in 𝓝[>] 0, |(a v).arg| < θ :=
    ((show Tendsto (fun v ↦ |(a v).arg|) (𝓝 0) (𝓝 0) by simpa using lim).eventually
      (gt_mem_nhds θp)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hs⟩ := ((show ∀ᶠ v : ℝ in 𝓝[>] 0, v ∈ Ioi 0 from self_mem_nhdsWithin).and sm).exists
  have fact : g t * (1-I*(g t)^(d-1)) = (t:ℂ) := by
    have h := hi t
    unfold endpointPhase at h
    rw [show d = (d-1)+1 by omega,pow_succ] at h
    linear_combination h
  have tn : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  have den : 1-I*(g t)^(d-1) ≠ 0 := fun e ↦ tn (by simpa [e] using fact.symm)
  have gt_eq : g t = (t:ℂ)*a t := by dsimp [a]; rw [← fact]; field_simp
  have small : |(g t).arg| < θ := by rwa [gt_eq,Complex.arg_real_mul _ ht]
  have ca' : ContinuousOn (fun v ↦ |(g v).arg|) (Ioi 0) := by
    apply (Real.continuous_arccos.comp_continuousOn
      ((Complex.continuous_re.comp hc).continuousOn.div hc.norm.continuousOn
        (fun v hv ↦ norm_ne_zero_iff.mpr (nz v hv)))).congr
    intro v hv
    dsimp
    rw [← Complex.cos_arg (nz v hv),← Real.cos_abs,Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _)]
  have angle (v : ℝ) (hv : 0 < v) : 0 < (g v).arg ∧ (g v).arg < θ := by
    have hab : |(g v).arg| < θ := by
      by_contra! h
      obtain ⟨s,hs,e⟩ := isPreconnected_Ioi.intermediate_value ht hv ca' ⟨small.le,h⟩
      exact barrier s hs e
    have hcos : 0 < Real.cos ((d:ℝ)*(g v).arg) := by
      rw [← Real.cos_abs,abs_mul,abs_of_pos dp]
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · linarith [mul_nonneg dp.le (abs_nonneg (g v).arg),Real.pi_pos]
      · exact (mul_lt_mul_of_pos_left hab dp).trans_eq dθ
    have him : 0 < (g v).im := by rw [polar v hv]; exact mul_pos (pow_pos (norm_pos_iff.mpr (nz v hv)) _) hcos
    exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le) (fun e ↦ him.ne' (Complex.arg_eq_zero_iff.mp e.symm).2),
      (le_abs_self _).trans_lt hab⟩
  refine ⟨angle,?_⟩
  have escape := endpoint_inverse_escapes hi
  have decay := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (α := ℝ) d1).comp escape)
  have hcos : Tendsto (fun v ↦ Real.cos ((d:ℝ)*(g v).arg)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ decay
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
      apply Real.cos_nonneg_of_mem_Icc
      constructor
      · linarith [mul_pos dp (angle v hv).1,Real.pi_pos]
      · exact ((mul_lt_mul_of_pos_left (angle v hv).2 dp).trans_eq dθ).le
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
      have est := (polar v hv).symm.trans_le (Complex.im_le_norm (g v))
      have hp := norm_pos_iff.mpr (nz v hv)
      change _ ≤ (‖g v‖^(d-1))⁻¹
      rw [← one_div,le_div_iff₀ (pow_pos hp _)]
      apply (mul_le_mul_iff_left₀ hp).mp
      rw [one_mul,mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega),mul_comm]
      exact est
  have hl := (Real.continuous_arccos.continuousAt.tendsto.comp hcos).div_const (d:ℝ)
  apply (show Tendsto _ _ (𝓝 θ) by simpa [θ,div_div,mul_comm] using hl).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
  rw [mul_comm (g v).arg,Real.arccos_cos (mul_nonneg dp.le (angle v hv).1.le) (by
    linarith [(mul_lt_mul_of_pos_left (angle v hv).2 dp).trans_eq dθ, Real.pi_pos])]
  field_simp

/-- A summably weighted series of dilates inherits the common complex germ
of its tail. Finitely many low frequencies only require real analyticity. -/
private theorem dilated_sum_analytic {H : ℝ → ℂ} (ha : AnalyticOnNhd ℝ H (Ici 0))
    {A : ℂ → ℂ} (hA : AnalyticAt ℂ A 0) (agree : ∀ᶠ x : ℝ in 𝓝 0, A x = H x)
    {w s : ℕ+ → ℝ} (hw : Summable (fun n ↦ |w n|)) (hs : ∀ n : ℕ+, (n:ℝ) ≤ s n) :
    AnalyticOnNhd ℝ (fun u : ℝ ↦ ∑' n, (w n : ℂ)*H (u/s n)) (Ici 0) := by
  classical
  intro x hx
  let M := ‖A 0‖+1
  have hsmall := hA.eventually_analyticAt.and (hA.continuousAt.norm.eventually
    (gt_mem_nhds (show ‖A 0‖ < M by simp [M])))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hsmall
  obtain ⟨d,hd,hdisk⟩ := Metric.mem_nhds_iff.mp agree
  let δ := min r d
  have hδ : 0<δ := lt_min hr hd
  let R := |x|+1
  have hrx : |x|<R := by simp [R]
  obtain ⟨N,hN⟩ := exists_nat_gt (R/δ)
  let S : Set ℕ+ := {n | (n:ℕ) ≤ N}
  have finiteS : S.Finite := (Set.finite_le_nat N).preimage PNat.coe_injective.injOn
  let : Fintype S := finiteS.fintype
  have sp (n : ℕ+) : 0 < s n := (show 0 < (n:ℝ) by exact_mod_cast n.property).trans_le (hs n)
  have small (n : ↑Sᶜ) {z : ℂ} (hz : z ∈ Metric.ball 0 R) : ‖z/(s n:ℂ)‖ < δ := by
    have hn : R/δ < s n := hN.trans_le ((show (N:ℝ) ≤ (n.val:ℝ) by
      exact_mod_cast (show N ≤ (n.val:ℕ) from (lt_of_not_ge n.property).le)).trans (hs n))
    rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos (sp _),div_lt_iff₀ (sp _)]
    rw [Metric.mem_ball,dist_zero_right] at hz
    exact hz.trans (by simpa [mul_comm] using (div_lt_iff₀ hδ).mp hn)
  let f (n : ↑Sᶜ) (z : ℂ) := (w n:ℂ)*A (z/(s n:ℂ))
  have regular (n : ↑Sᶜ) (z : ℂ) (hz : z ∈ Metric.ball 0 R) :=
    hball (show z/(s n:ℂ) ∈ Metric.ball 0 r by
      simpa using (small n hz).trans_le (min_le_left r d))
  have terms (n : ↑Sᶜ) : DifferentiableOn ℂ (f n) (Metric.ball 0 R) := by
    intro z hz
    exact (((regular n z hz).1.differentiableAt.comp z
      (differentiableAt_id.div_const _)).const_mul _).differentiableWithinAt
  have bound (n : ↑Sᶜ) (z : ℂ) (hz : z ∈ Metric.ball 0 R) : ‖f n z‖ ≤ |w n| * M := by
    simpa [f,norm_mul,Real.norm_eq_abs] using mul_le_mul_of_nonneg_left
      (regular n z hz).2.le (abs_nonneg (w n))
  have budgets := (hw.subtype (· ∈ Sᶜ)).mul_right M
  have holo := Complex.differentiableOn_tsum_of_summable_norm budgets terms Metric.isOpen_ball bound
  have xball : (x:ℂ) ∈ Metric.ball 0 R := by simpa [Real.norm_eq_abs] using hrx
  have tail := (holo.analyticOnNhd Metric.isOpen_ball _ xball).restrictScalars.comp (Complex.ofRealCLM.analyticAt x)
  have finitePart : AnalyticAt ℝ (fun u ↦ ∑ n : S, (w n:ℂ)*H (u/s n)) x :=
    Finset.analyticAt_fun_sum _ (fun n _ ↦ analyticAt_const.mul ((ha (x/s n) (div_nonneg hx (sp _).le)).comp (f := fun u : ℝ ↦ u/s n)
      (show AnalyticAt ℝ (fun u : ℝ ↦ u/s n) x from analyticAt_id.div analyticAt_const (sp _).ne')))
  apply (finitePart.add tail).congr
  have neigh : ∀ᶠ u : ℝ in 𝓝 x, (u:ℂ) ∈ Metric.ball 0 R :=
    Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds xball)
  filter_upwards [neigh] with u hu
  have E (n : ↑Sᶜ) : f n u = (w n:ℂ)*H (u/s n) := by
    have dist : u/s n ∈ Metric.ball (0:ℝ) d := by
      simpa [← Complex.ofReal_div,Real.norm_eq_abs] using (small n hu).trans_le (min_le_right r d)
    simpa [f] using congrArg (fun z : ℂ ↦ (w n:ℂ)*z) (hdisk dist)
  have st := ((Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ bound n u hu) budgets).of_norm).congr E
  have front := (hasSum_fintype (fun n : S ↦ (w n:ℂ)*H (u/s n))).summable
  change (∑ n : S, _) + (∑' n : ↑Sᶜ, f n u) = _
  rw [tsum_congr E]
  simpa only [tsum_fintype] using Summable.tsum_add_tsum_compl (s := S)
    (f := fun n ↦ (w n:ℂ)*H (u/s n)) front st

/-- The divided difference of the inverse Jacobian extends across zero. Its
complex germ controls the infinitely many dilated kernels near each real point. -/
private theorem endpoint_slope_data {d : ℕ} (hd : 3 ≤ d) {g : ℝ → ℂ}
    (h0 : g 0 = 0) (hg : AnalyticOnNhd ℝ g univ) (hi : ∀ v : ℝ, endpointPhase d (g v) = v)
    (dj : ∀ v : ℝ, HasDerivAt g (1-I*((d:ℂ)*(g v)^(d-1)))⁻¹ v) :
    let H := dslope (deriv g) 0
    AnalyticOnNhd ℝ H univ ∧ (∃ M : ℝ, 0 ≤ M ∧ ∀ v ≥ 0, ‖H v‖ ≤ M) ∧
    (∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ ∀ᶠ v : ℝ in 𝓝 0, A v = H v) := by
  intro H
  have ag (v : ℝ) := hg v (mem_univ _)
  have ah : AnalyticOnNhd ℝ H univ := fun v _ ↦ (ag v).deriv.dslope 0
  refine ⟨ah,?_,?_⟩
  · have big := ((tendsto_pow_atTop (α := ℝ) (show d-1 ≠ 0 by omega)).comp
      (endpoint_inverse_escapes hi)).const_mul_atTop (show (0:ℝ)<d by exact_mod_cast (show 0<d by omega))
    have small : Tendsto (fun v ↦ ‖deriv g v‖) atTop (𝓝 0) := by
      simp_rw [(dj _).deriv,norm_inv]
      apply tendsto_inv_atTop_zero.comp
      apply tendsto_atTop.2
      intro B
      filter_upwards [big.eventually (eventually_ge_atTop (B+1))] with v hv
      change B+1 ≤ (d:ℝ)*‖g v‖^(d-1) at hv
      have h := norm_sub_norm_le (I*((d:ℂ)*(g v)^(d-1))) (1:ℂ)
      simp [norm_sub_rev] at h
      linarith
    have decay : Tendsto (deriv g) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr small
    have sh := (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul (decay.sub_const (deriv g 0))
    have lim : Tendsto H atTop (𝓝 0) := by
      apply (show Tendsto _ _ (𝓝 (0:ℂ)) by simpa using sh).congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
      simp [H,dslope_of_ne _ hv.ne',slope_def_module]
    obtain ⟨L,hL⟩ := eventually_atTop.1 (lim.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℂ)‖ < 1)))
    obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image ((ah.continuousOn.mono (subset_univ (Icc 0 L))).norm)
    refine ⟨max 1 M,zero_le_one.trans (le_max_left ..),fun v hv ↦ ?_⟩
    rcases le_total v L with h | h
    · exact (hM ⟨v,⟨hv,h⟩,rfl⟩).trans (le_max_right ..)
    · exact (hL v h).le.trans (le_max_left ..)
  · let P := endpointPhase d
    have poly : AnalyticAt ℂ P 0 := by unfold P endpointPhase; fun_prop
    have pn : deriv P 0 ≠ 0 := by simp [P,(endpoint_derivative d 0).deriv,show d-1 ≠ 0 by omega]
    have pz : P 0 = 0 := by simp [P,endpointPhase,show d ≠ 0 by omega]
    let G := poly.hasStrictDerivAt.localInverse P _ 0 pn
    have aG : AnalyticAt ℂ G 0 := pz ▸ poly.analyticAt_localInverse pn
    have eg : (fun v : ℝ ↦ G v) =ᶠ[𝓝 0] g := by
      have l := poly.hasStrictDerivAt.eventually_left_inverse pn
      have ct := (ag 0).continuousAt.tendsto
      rw [h0] at ct
      filter_upwards [ct.eventually l] with v hv
      change G (P (g v)) = g v at hv
      rwa [show P (g v) = v from hi v] at hv
    have aj : ∀ᶠ v : ℝ in 𝓝 0, AnalyticAt ℂ G (v:ℂ) :=
      (show Tendsto Complex.ofReal (𝓝 (0:ℝ)) (𝓝 (0:ℂ)) by simpa using Complex.continuous_ofReal.tendsto (0:ℝ)).eventually aG.eventually_analyticAt
    have ej : (fun v : ℝ ↦ deriv G v) =ᶠ[𝓝 0] deriv g := by
      filter_upwards [eventually_eventually_nhds.mpr eg,aj] with v eq reg
      change (fun x : ℝ ↦ G x) =ᶠ[𝓝 v] g at eq
      exact (reg.differentiableAt.hasDerivAt.comp_ofReal.congr_of_eventuallyEq eq.symm).deriv.symm
    refine ⟨dslope (deriv G) 0,aG.deriv.dslope 0,?_⟩
    filter_upwards [ej] with v hv
    by_cases z : v = 0
    · subst v
      simp only [Complex.ofReal_zero,H,dslope_same]
      exact (aG.deriv.differentiableAt.hasDerivAt.comp_ofReal.congr_of_eventuallyEq ej.symm).deriv.symm
    · simp only [H,dslope_of_ne _ z,dslope_of_ne _ (Complex.ofReal_ne_zero.mpr z),slope_def_module,
        sub_zero,Complex.real_smul,Complex.ofReal_inv,smul_eq_mul,hv]
      rw [← ej.self_of_nhds]; simp

/-- Pairing removes J(0) = 1. The divided difference H supplies a factor
1/s in each frequency weight and permits termwise Laplace integration. -/
private theorem sum_endpoint_modes {J H : ℝ → ℂ} (cJ : Continuous J)
    (aH : AnalyticOnNhd ℝ H univ) {M : ℝ} (bd : ∀ x ≥ 0, ‖H x‖ ≤ M)
    (fac : ∀ x : ℝ, x • H x = J x-1)
    {A : ℂ → ℂ} (aA : AnalyticAt ℂ A 0) (eg : ∀ᶠ v : ℝ in 𝓝 0, A v = H v)
    (L : ℂ →L[ℝ] ℂ) (l0 : L 1 = 0) {b s : ℕ+ → ℝ}
    (bp : ∀ n, 0 < b n) (hs : ∀ n : ℕ+, (n:ℝ) ≤ s n)
    (hsum : Summable (fun n ↦ ((b n)*(s n))⁻¹)) {bg : ℝ → ℂ}
    {D : ℝ} (bound : ∀ u ≥ 0, ‖u • L (∑' n, (((b n*s n)⁻¹:ℝ):ℂ)*H (u/s n))‖ ≤ D)
    (physical : ∀ p > 0, bg p = ∑' n, (b n)⁻¹ • L (raySum (fun x ↦ J (x/s n)) p)) :
    ∃ (C : ℂ) (F : ℝ → ℂ), AnalyticOnNhd ℝ F (Ici 0) ∧
      (∀ u, 0 ≤ u → ‖F u‖ ≤ 1) ∧ ∀ p > 0, bg p = C*raySum F p := by
  let w (n : ℕ+) := (b n*s n)⁻¹
  have sp (n : ℕ+) : 0 < s n := (show 0 < (n:ℝ) by exact_mod_cast n.property).trans_le (hs n)
  have wp (n) : 0 ≤ w n := (inv_pos.mpr (mul_pos (bp n) (sp n))).le
  have aw : Summable (fun n ↦ |w n|) := by simpa only [abs_of_nonneg (wp _)] using hsum
  let T (x : ℝ) := ∑' n, (w n:ℂ)*H (x/s n)
  have aT := dilated_sum_analytic (aH.mono (subset_univ _)) aA eg aw hs
  let C := max 1 D
  have cp : 0 < C := zero_lt_one.trans_le (le_max_left ..)
  let F (x : ℝ) := C⁻¹ • (x • L (T x))
  have aF : AnalyticOnNhd ℝ F (Ici 0) := fun x hx ↦
    (analyticAt_const (v := C⁻¹)).smul (analyticAt_id.smul ((L.analyticAt _).comp (aT x hx)))
  refine ⟨C,F,aF,fun u hu ↦ ?_,fun p hp ↦ ?_⟩
  · change ‖C⁻¹ • (u • L (T u))‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr cp),inv_mul_le_iff₀ cp,mul_one]
    exact (bound u hu).trans (le_max_right ..)
  rw [physical p hp]
  let f (n : ℕ+) (u : ℝ) := (Real.exp (-u)*(u/p)*w n) • L (H (u/p/s n))
  let B (u : ℝ) := Real.exp (-u)*u*(‖L‖*M/p)
  have i1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)*u) (Ioi 0) := by
    simpa only [IntegrableOn,show (2:ℝ)-1=1 by norm_num,Real.rpow_one] using
      Real.GammaIntegral_convergent (s := 2) (by norm_num)
  have iB : IntegrableOn B (Ioi 0) := i1.mul_const _
  have hcont : Continuous H := continuousOn_univ.mp aH.continuousOn
  have major (n : ℕ+) (u : ℝ) (hu : 0 < u) : ‖f n u‖ ≤ w n*B u := by
    have wn := wp n
    have sn := sp n
    have coef : 0 ≤ Real.exp (-u)*(u/p)*w n := by positivity
    have lbound : ‖L (H (u/p/s n))‖ ≤ ‖L‖*M := (L.le_opNorm (H (u/p/s n))).trans
      (mul_le_mul_of_nonneg_left (bd _ (by positivity)) (norm_nonneg _))
    rw [show f n u = _ • L (H (u/p/s n)) by rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg coef]
    exact (mul_le_mul_of_nonneg_left lbound coef).trans_eq (by dsimp [B]; ring)
  have fi (n : ℕ+) : IntegrableOn (f n) (Ioi 0) :=
    (iB.const_mul (w n)).mono' (by dsimp [f]; fun_prop)
      ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono (major n))
  have sums := hasSum_integral_of_summable_integral_norm fi (by
    apply Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) _
      (hsum.mul_right (∫ u in Ioi 0, B u))
    intro n
    rw [← integral_const_mul]
    exact integral_mono_ae (fi n).norm (iB.const_mul _) ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono (major n)))
  have mode (n : ℕ+) : (b n)⁻¹ • L (raySum (fun x ↦ J (x/s n)) p) = ∫ u in Ioi 0, f n u := by
    let j (u : ℝ) := Real.exp (-u) • J (u/p/s n)
    have ij : IntegrableOn j (Ioi 0) := by
      apply ((integrableOn_exp_neg_Ioi 0).add (i1.mul_const (M/(p*s n)))).mono' (by dsimp [j]; fun_prop)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      have pos : 0 < u/p/s n := div_pos (div_pos hu hp) (sp n)
      have h := fac (u/p/s n)
      have e := norm_add_le ((u/p/s n) • H (u/p/s n)) (1:ℂ)
      rw [h,sub_add_cancel] at e
      rw [← h,norm_smul,Real.norm_eq_abs,abs_of_pos pos,norm_one] at e
      have up := e.trans (add_le_add (mul_le_mul_of_nonneg_left (bd _ pos.le) pos.le) (le_refl 1))
      change ‖Real.exp (-u) • J (u/p/s n)‖ ≤ Real.exp (-u) + Real.exp (-u)*u*(M/(p*s n))
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left up (Real.exp_pos _).le).trans_eq (by ring)
    change _ • L (∫ u in Ioi 0, j u) = _
    rw [← L.integral_comp_comm ij,← integral_smul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    have e := congrArg L (fac (u/p/s n))
    simp only [map_smul,map_sub,l0,sub_zero] at e
    simp only [j,map_smul,← e,smul_smul,f]
    congr 1
    dsimp [w]; ring
  rw [tsum_congr mode,sums.tsum_eq]
  unfold raySum
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu' : 0 < u := hu
  have eqt (n : ℕ+) : f n u = (Real.exp (-u)*(u/p)) • L ((w n:ℂ)*H (u/p/s n)) := by
    rw [← Complex.real_smul,map_smul,smul_smul]
  have su : Summable (fun n ↦ (w n:ℂ)*H (u/p/s n)) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) _ (hsum.mul_right M)
    intro n
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (wp _)]
    exact mul_le_mul_of_nonneg_left (bd _ (div_nonneg (div_nonneg hu'.le hp.le) (sp n).le)) (wp _)
  change (∑' n, f n u) = _
  rw [tsum_congr eqt,tsum_const_smul'',← L.map_tsum su]
  simp [F,T,Complex.real_smul]; field_simp [Complex.ofReal_ne_zero.mpr cp.ne']

private theorem raySum_star (J : ℝ → ℂ) (p : ℝ) :
    raySum (fun u ↦ star (J u)) p = star (raySum J p) := by
  unfold raySum
  rw [Complex.star_def,← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  change _ = star (Real.exp (-u) • J (u/p))
  rw [star_smul,star_trivial]
  rfl

/-- Follow the inverse contour up to finite radius. Its limiting direction
identifies the primitive with the physical valley integral. -/
private theorem oriented_endpoint_laplace {d k : ℕ} (hd : 3 ≤ d) (ed : k+1 = d) {w J : ℝ → ℂ}
    (w0 : w 0 = 0) (dw : ∀ x, HasDerivAt w (J x) x) (cJ : Continuous J)
    (hi : ∀ x : ℝ, w x + I^d*(w x)^d = x)
    (hr : Tendsto (fun x ↦ ‖w x‖) atTop atTop)
    (ha : Tendsto (fun x ↦ Real.pi/2+(w x).arg) atTop (𝓝 (2*Real.pi*(((d+1)/4:ℕ):ℝ)/d)))
    (jb : ∃ M : ℝ, ∀ x ≥ 0, ‖J x‖ ≤ M)
    {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    valleyMode d (1/p^k) (c^k) ((d+1)/4) =
      (I/(c:ℂ)^k)*raySum (fun u ↦ J (u/c^d)) p := by
  let b := p*c
  let γ (x : ℝ) := (b:ℂ)*I*w (x/c^d)
  let K (x : ℝ) := J (x/c^d)
  have bp : 0 < b := mul_pos hp hc
  have cn : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have pn : (p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have dγ (x : ℝ) : HasDerivAt γ ((p:ℂ)*I/(c:ℂ)^k*K x) x := by
    convert (((dw (x/c^d)).scomp x ((hasDerivAt_id x).div_const (c^d))).const_mul ((b:ℂ)*I)) using 1
    · rfl
    · simp only [K,b,Complex.ofReal_mul,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow]
      rw [← ed,pow_succ]; field_simp; ring
  have phase (x : ℝ) : -((1/p^k:ℝ):ℂ)*(γ x)^d+((c^k:ℝ):ℂ)*I*(γ x) = -((p*x:ℝ):ℂ) := by
    let z := w (x/c^d)
    have inv : z + I^d*z^d = (x:ℂ)/(c:ℂ)^d := by simpa only [Complex.ofReal_div,Complex.ofReal_pow] using hi (x/c^d)
    change -((1/p^k:ℝ):ℂ)*((b:ℂ)*I*z)^d+((c^k:ℝ):ℂ)*I*((b:ℂ)*I*z) = _
    have pp : (p:ℂ)^d = (p:ℂ)^k*p := ed ▸ pow_succ _ _
    have cc : (c:ℂ)^d = (c:ℂ)^k*c := ed ▸ pow_succ _ _
    have ex := (eq_div_iff (pow_ne_zero d cn)).mp inv
    simp only [b,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,mul_pow,pp]
    rw [← ex,cc]
    field_simp
    ring_nf
    simp [I_sq]; ring
  obtain ⟨F,hF⟩ := (show Differentiable ℂ (fun z : ℂ ↦ cexp (-((1/p^k:ℝ):ℂ)*z^d+((c^k:ℝ):ℂ)*I*z)) by fun_prop).isExactOn_univ
  have dF (z : ℂ) := hF z trivial
  have tsc : Tendsto (fun t : ℝ ↦ t/c^d) atTop atTop := tendsto_id.atTop_div_const (pow_pos hc _)
  let R (t : ℝ) := b*‖w (t/c^d)‖
  let θ (t : ℝ) := Real.pi/2 + (w (t/c^d)).arg
  have hR : Tendsto R atTop atTop := (hr.comp tsc).const_mul_atTop bp
  have hθ : Tendsto θ atTop (𝓝 (2*Real.pi*(((d+1)/4:ℕ):ℝ)/d)) := ha.comp tsc
  have dp : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have approx := sector_ray_approx hd (a := 1/p^k) (by positivity) (c^k) dF hR hθ ((d+1)/4)
    (by rw [sub_self,abs_zero]; positivity)
  have straight := valley_primitive_limit hd (a := 1/p^k) (by positivity)
    (pow_nonneg hc.le k) ((d+1)/4) (by omega) dF hR
  have rep (t : ℝ) : sectorRay (R t) (θ t) = γ t := by
    let z := w (t/c^d)
    change ((b*‖z‖:ℝ):ℂ)*cexp (((Real.pi/2+z.arg:ℝ):ℂ)*I) = (b:ℂ)*I*z
    push_cast
    rw [add_mul,Complex.exp_add,Complex.exp_pi_div_two_mul_I]
    linear_combination (b:ℂ)*I*(Complex.norm_mul_exp_arg_mul_I z)
  have lim : Tendsto (fun t ↦ F (γ t)-F 0) atTop (𝓝 (valleyMode d (1/p^k) (c^k) ((d+1)/4))) := by
    simpa only [rep,sub_add_sub_cancel,zero_add] using approx.add straight
  obtain ⟨M,hM⟩ := jb
  have cK : Continuous K := cJ.comp (continuous_id.div_const _)
  have intK : IntegrableOn (weighted p K) (Ioi 0) :=
    weighted_integrable cK.continuousOn (C := M) (D := 0) (fun u hu ↦ by simpa [K] using hM (u/c^d) (by positivity)) hp
  let A := (p:ℂ)*I/(c:ℂ)^k
  have line := intervalIntegral_tendsto_integral_Ioi 0 (intK.const_mul A) tendsto_id
  have eqn (t : ℝ) : (∫ x in 0..t, A * weighted p K x) = F (γ t)-F 0 := by
    have gz : γ 0 = 0 := by simp [γ,w0]
    rw [← gz]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F ∘ γ)
    · intro x _
      have h := (dF (γ x)).scomp x (dγ x)
      convert h using 1
      change _ = (A*K x)*cexp _
      rw [phase,← Complex.ofReal_neg,← Complex.ofReal_exp]
      simp [weighted,A,Complex.real_smul]; ring
    · exact (by unfold weighted; fun_prop : Continuous (fun x ↦ A*weighted p K x)).intervalIntegrable ..
  have eq := tendsto_nhds_unique lim (line.congr eqn)
  rw [eq,integral_const_mul,raySum_eq_weighted _ hp,Complex.real_smul]
  dsimp [A,K]; ring

private theorem inverse_jac_bound {d : ℕ} (hd : 3 ≤ d) {g : ℝ → ℂ} (ag : AnalyticOnNhd ℝ g univ)
    (hi : ∀ v : ℝ, endpointPhase d (g v) = v)
    (dj : ∀ v : ℝ, HasDerivAt g (1-I*((d:ℂ)*(g v)^(d-1)))⁻¹ v) :
    ∃ M : ℝ, ∀ x ≥ 0, ‖deriv g x‖ ≤ M := by
  have big := ((tendsto_pow_atTop (α := ℝ) (show d-1 ≠ 0 by omega)).comp
    (endpoint_inverse_escapes hi)).const_mul_atTop (show (0:ℝ)<d by exact_mod_cast (show 0<d by omega))
  obtain ⟨R,hR⟩ := eventually_atTop.1 (big.eventually (eventually_ge_atTop (2:ℝ)))
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image ((ag.deriv.continuousOn.mono (subset_univ (Icc 0 R))).norm)
  refine ⟨max 1 M,fun x hx ↦ ?_⟩
  rcases le_total x R with h | h
  · exact (hM ⟨_,⟨hx,h⟩,rfl⟩).trans (le_max_right ..)
  · have hv : 2 ≤ (d:ℝ)*‖g x‖^(d-1) := hR x h
    have e := norm_sub_norm_le (I*((d:ℂ)*(g x)^(d-1))) (1:ℂ)
    simp [norm_sub_rev] at e
    rw [(dj x).deriv,norm_inv]
    exact (inv_le_one_of_one_le₀ (by linarith)).trans (le_max_left ..)

/-- Degrees congruent to one modulo four use the conjugate inverse sheet.
Degrees congruent to three use the inverse sheet itself. -/
private theorem odd_valley_paired {d : ℕ} (hd : 3 ≤ d) (ho : Odd d) {g : ℝ → ℂ}
    (h0 : g 0 = 0) (ag : AnalyticOnNhd ℝ g univ) (hi : ∀ v : ℝ, endpointPhase d (g v) = v)
    (dj : ∀ v : ℝ, HasDerivAt g (1-I*((d:ℂ)*(g v)^(d-1)))⁻¹ v) :
    ∃ L : ℂ →L[ℝ] ℂ, L 1 = 0 ∧ ∀ p c : ℝ, 0 < p → 0 < c →
      let e := valleyMode d (1/p^(d-1)) (c^(d-1)) ((d+1)/4)
      e + star e = (c^(d-1))⁻¹ • L (raySum (fun u ↦ deriv g (u/c^d)) p) := by
  let m := (d+1)/4
  let P := (2:ℝ) • Complex.ofRealCLM.comp Complex.imCLM
  have proj (z : ℂ) : P z = ((2*z.im:ℝ):ℂ) := by simp [P,Complex.real_smul]
  have cg := continuousOn_univ.mp ag.continuousOn
  have cd := continuousOn_univ.mp ag.deriv.continuousOn
  have dg (x : ℝ) := (ag x trivial).differentiableAt.hasDerivAt
  have esc := endpoint_inverse_escapes hi
  obtain ⟨sector,ang⟩ := endpoint_inverse_direction hd h0 cg hi
  have jb := inverse_jac_bound hd ag hi dj
  have dp : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have parity := Nat.odd_iff.mp ho
  by_cases rem : d%4=1
  · refine ⟨P,by simp [proj],fun p c hp hc ↦ ?_⟩
    have pw : I^d = I := by rw [I_pow_eq_pow_mod,rem,pow_one]
    have phase (x : ℝ) : star (g x)+I^d*(star (g x))^d = x := by
      have h := congrArg (starRingEnd ℂ) (hi x)
      simpa only [endpointPhase,map_sub,map_mul,map_pow,Complex.conj_I,neg_mul,sub_neg_eq_add,
        Complex.conj_ofReal,pw,Complex.star_def] using h
    have he : Real.pi/2 - Real.pi/(2*d) = 2*Real.pi*(m:ℝ)/d := by
      have hn : 4*m+1=d := by dsimp [m]; omega
      have hr : 4*(m:ℝ)+1=d := by exact_mod_cast hn
      field_simp; linarith
    have angle : Tendsto (fun x ↦ Real.pi/2+(star (g x)).arg) atTop (𝓝 (2*Real.pi*(m:ℝ)/d)) := by
      rw [← he]
      apply (tendsto_const_nhds.sub ang).congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      have ltpi : (g x).arg < Real.pi := (sector x hx).2.trans (div_lt_self Real.pi_pos (by
        have : (3:ℝ) ≤ d := by exact_mod_cast hd
        linarith))
      simp [Complex.arg_conj,ltpi.ne,sub_eq_add_neg]
    have v := oriented_endpoint_laplace hd (Nat.sub_add_cancel (by omega) : d-1+1=d)
      (w := fun x ↦ star (g x)) (by simp [h0]) (fun x ↦ (dg x).star) cd.star phase
      (by simpa using esc) angle (by simpa using jb) hp hc
    dsimp only
    rw [v,raySum_star]
    let z := raySum (fun u ↦ deriv g (u/c^d)) p
    change I/(c:ℂ)^(d-1)*star z+star (I/(c:ℂ)^(d-1)*star z) = _ • P z
    rw [← Complex.ofReal_pow,proj,Complex.real_smul]
    have nz := (pow_pos hc (d-1)).ne'
    apply Complex.ext <;> simp [Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im,
      Complex.normSq_apply] <;> field_simp [nz] <;> ring
  · refine ⟨-P,by simp [proj],fun p c hp hc ↦ ?_⟩
    have pw : I^d = -I := by rw [I_pow_eq_pow_mod,show d%4=3 by omega,I_pow_three]
    have phase (x : ℝ) : g x+I^d*(g x)^d=x := by simpa [pw,endpointPhase,sub_eq_add_neg] using hi x
    have he : Real.pi/2+Real.pi/(2*d) = 2*Real.pi*(m:ℝ)/d := by
      have hn : 4*m=d+1 := by dsimp [m]; omega
      have hr : 4*(m:ℝ)=(d:ℝ)+1 := by exact_mod_cast hn
      field_simp; linarith
    have v := oriented_endpoint_laplace hd (Nat.sub_add_cancel (by omega) : d-1+1=d)
      h0 dg cd phase esc (he ▸ tendsto_const_nhds.add ang) jb hp hc
    dsimp only
    rw [v]
    let z := raySum (fun u ↦ deriv g (u/c^d)) p
    change I/(c:ℂ)^(d-1)*z+star (I/(c:ℂ)^(d-1)*z) = _ • (-P) z
    rw [← Complex.ofReal_pow,neg_apply,proj,Complex.real_smul]
    have nz := (pow_pos hc (d-1)).ne'
    apply Complex.ext <;> simp [Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im,
      Complex.normSq_apply] <;> field_simp [nz] <;> ring

/-- The polynomial phase gives a uniform bound for the inverse Jacobian
after multiplication by the power x^((d-1)/d). -/
private theorem jacobian_tail {d : ℕ} (hd : 3 ≤ d) {g : ℝ → ℂ}
    (hi : ∀ v : ℝ, endpointPhase d (g v) = v)
    (dj : ∀ v : ℝ, HasDerivAt g (1-I*((d:ℂ)*(g v)^(d-1)))⁻¹ v)
    (ag : AnalyticOnNhd ℝ g univ) :
    let h := ((d-1:ℕ):ℝ)/d
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x > 0, x^h*‖deriv g x‖ ≤ B := by
  intro h
  have dp : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hp : 0 ≤ h := by dsimp [h]; positivity
  have h1 : h ≤ 1 := (div_le_one dp).mpr (by exact_mod_cast Nat.sub_le d 1)
  have dh : (d:ℝ)*h = (d-1:ℕ) := by dsimp [h]; field_simp
  obtain ⟨B,bb⟩ := inverse_jac_bound hd ag hi dj
  refine ⟨max 2 (2*B),by linarith [le_max_left (2:ℝ) (2*B)],fun x hx ↦ ?_⟩
  let r := ‖g x‖
  have up : x ≤ r+r^d := by
    have e := norm_sub_le (g x) (I*(g x)^d)
    change ‖endpointPhase d (g x)‖ ≤ _ at e
    simpa [hi,norm_mul,Real.norm_eq_abs,abs_of_pos hx,r] using e
  by_cases large : 1 ≤ r
  · have powd : r ≤ r^d := by simpa using pow_le_pow_right₀ large (show 1 ≤ d by omega)
    have xh : x^h ≤ 2*r^(d-1) := calc
      _ ≤ (2*r^d)^h := Real.rpow_le_rpow hx.le (by linarith) hp
      _ = (2:ℝ)^h*r^(d-1) := by
        rw [Real.mul_rpow (by norm_num) (by positivity : 0 ≤ r^d),← Real.rpow_natCast_mul (by dsimp [r]; positivity),dh,Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) h1) (by positivity)
    have den : r^(d-1) ≤ ‖1-I*((d:ℂ)*(g x)^(d-1))‖ := by
      have lower := norm_sub_norm_le (I*((d:ℂ)*(g x)^(d-1))) (1:ℂ)
      simp [norm_sub_rev] at lower
      change (d:ℝ)*r^(d-1) ≤ _ at lower
      have e := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ d by exact_mod_cast (show 2≤d by omega))
        (pow_nonneg (zero_le_one.trans large) (d-1))
      linarith [one_le_pow₀ large (n := d-1)]
    apply le_trans _ (le_max_left ..)
    rw [(dj x).deriv,norm_inv,← div_eq_mul_inv,div_le_iff₀ ((pow_pos (zero_lt_one.trans_le large) _).trans_le den)]
    linarith
  · have rpos : 0 ≤ r := norm_nonneg _
    have powd := pow_le_one₀ rpos (le_of_not_ge large) (n := d)
    have xh : x^h ≤ 2 := (Real.rpow_le_rpow hx.le (show x ≤ 2 by linarith) hp).trans
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) h1)
    exact (mul_le_mul xh (bb x hx.le) (norm_nonneg _) (by norm_num)).trans (le_max_right ..)

/-- Combine linear vanishing at zero and inverse-Jacobian decay at infinity
into a single bound compatible with frequency dilation. -/
private theorem rational_majorant {h : ℝ} (hp : 0 ≤ h) (h1 : h ≤ 1)
    {J H : ℝ → ℂ} {L : ℂ →L[ℝ] ℂ} (l0 : L 1 = 0)
    (fac : ∀ x : ℝ, x • H x = J x-1) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (bd : ∀ x ≥ 0, ‖H x‖ ≤ M) (bt : ∀ x > 0, x^h*‖J x‖ ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x > 0, ‖L (J x)‖ ≤ D*x^h/(1+x^h)^2 := by
  let C := ‖L‖*(M+B)
  have cp : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨4*C,by positivity,fun x hx ↦ ?_⟩
  let t := x^h
  have tp : 0 < t := Real.rpow_pos_of_pos hx _
  have est1 : t*‖L (J x)‖ ≤ C := calc
    _ ≤ t*(‖L‖*‖J x‖) := mul_le_mul_of_nonneg_left (L.le_opNorm _) tp.le
    _ = ‖L‖*(t*‖J x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((bt x hx).trans (by linarith)) (norm_nonneg _)
  change ‖L (J x)‖ ≤ 4*C*t/(1+t)^2
  rw [le_div_iff₀ (by positivity)]
  rcases le_total x 1 with xt | xt
  · have t1 : t ≤ 1 := Real.rpow_le_one hx.le xt hp
    have tx : x ≤ t := by simpa using Real.rpow_le_rpow_of_exponent_ge hx xt h1
    have eqn : x • L (H x) = L (J x) := by simpa only [map_smul,map_sub,l0,sub_zero] using congrArg L (fac x)
    have est : ‖L (J x)‖ ≤ C*t := by
      rw [← eqn,norm_smul,Real.norm_eq_abs,abs_of_pos hx]
      calc x*‖L (H x)‖ ≤ t*(‖L‖*M) := mul_le_mul tx
             ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (bd _ hx.le) (norm_nonneg _))) (norm_nonneg _) tp.le
           _ ≤ _ := by dsimp [C]; nlinarith [mul_nonneg (mul_nonneg (norm_nonneg L) hB) tp.le]
    exact (mul_le_mul est (by nlinarith [mul_nonneg (sub_nonneg.mpr t1) (show 0≤3+t by linarith)] : (1+t)^2 ≤ 4)
      (sq_nonneg _) (mul_nonneg cp tp.le)).trans_eq (by ring)
  · have t1 : 1 ≤ t := Real.one_le_rpow xt hp
    have b : (1+t)^2 ≤ 4*t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr t1) (show 0≤3*t+1 by linarith)]
    calc _ ≤ ‖L (J x)‖*(4*t^2) := mul_le_mul_of_nonneg_left b (norm_nonneg _)
         _ = (t*‖L (J x)‖)*(4*t) := by ring
         _ ≤ C*(4*t) := mul_le_mul_of_nonneg_right est1 (by positivity)
         _ = _ := by ring

/-- Compare each term with y/(y+n-1) - y/(y+n) and telescope. -/
private theorem reciprocal_sum_le {y : ℝ} (hy : 0 < y) :
    (∑' n : ℕ+, y/(y+(n:ℝ))^2) ≤ 1 := by
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ y/(y+(n:ℝ))^2)]
  apply Real.tsum_le_of_sum_range_le (fun n ↦ by positivity)
  intro N
  let f (n : ℕ) := y/(y+n)
  have est (n : ℕ) : y/(y+((n+1:ℕ):ℝ))^2 ≤ f n - f (n+1) := by
    dsimp [f]; push_cast
    have a : 0 < y+(n:ℝ) := by positivity
    have b : 0 < y+((n:ℝ)+1) := by positivity
    field_simp
    nlinarith
  calc _ ≤ ∑ n ∈ Finset.range N, (f n-f (n+1)) := Finset.sum_le_sum fun n _ ↦ est n
       _ = f 0 - f N := Finset.sum_range_sub' f N
       _ ≤ 1 := by dsimp [f]; simp [hy.ne']; positivity

/-- Writing y = u^h turns the bound for the nth paired density into
D*y/(y+n)^2. Its sum is bounded independently of u. -/
private theorem summed_density_bound {J H : ℝ → ℂ} (L : ℂ →L[ℝ] ℂ) (l0 : L 1 = 0)
    (fac : ∀ x : ℝ, x • H x = J x-1) {M : ℝ} (bd : ∀ x ≥ 0, ‖H x‖ ≤ M)
    {b s : ℕ+ → ℝ} (bn : ∀ n : ℕ+, (n:ℝ) ≤ b n) (sp : ∀ n, 0 < s n)
    (hsum : Summable (fun n ↦ (b n*s n)⁻¹))
    {h D : ℝ} (hD : 0 ≤ D) (sc : ∀ n, s n^h = b n)
    (est : ∀ x > 0, ‖L (J x)‖ ≤ D*x^h/(1+x^h)^2) (u : ℝ) (hu : 0 ≤ u) :
    ‖u • L (∑' n, (((b n*s n)⁻¹:ℝ):ℂ)*H (u/s n))‖ ≤ D := by
  rcases hu.eq_or_lt with rfl|hu
  · simpa using hD
  let y := u^h
  have yp : 0 < y := Real.rpow_pos_of_pos hu _
  have np (n : ℕ+) : 0 < (n:ℝ) := by exact_mod_cast n.property
  have bp (n : ℕ+) := (np n).trans_le (bn n)
  let a (n : ℕ+) := (((b n*s n)⁻¹:ℝ):ℂ)*H (u/s n)
  have sa : Summable a := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) _ (hsum.mul_right M)
    intro n
    have hp := inv_pos.mpr (mul_pos (bp n) (sp n))
    simp only [a,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (bd _ (div_nonneg hu.le (sp _).le)) hp.le
  have term (n : ℕ+) : ‖u • L (a n)‖ ≤ D*(y/(y+(n:ℝ))^2) := by
    have e := congrArg L (fac (u/s n))
    simp only [map_smul,map_sub,l0,sub_zero] at e
    have iden : u • L (a n) = (b n)⁻¹ • L (J (u/s n)) := by
      dsimp only [a]
      rw [← Complex.real_smul,map_smul,← e,smul_smul,smul_smul]
      congr 1; rw [mul_inv_rev]; ring
    rw [iden,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (bp _))]
    have scale : (u/s n)^h = y/b n := by rw [Real.div_rpow hu.le (sp _).le,sc]
    have v := mul_le_mul_of_nonneg_left (est (u/s n) (div_pos hu (sp _))) (inv_pos.mpr (bp n)).le
    rw [scale] at v
    apply v.trans
    calc _ = D*(y/(y+b n)^2) := by
           rw [show 1 + y/b n = (y+b n)/b n by field_simp [(bp n).ne']; ring,div_pow]
           field_simp [(bp n).ne',(add_pos yp (bp n)).ne']
         _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left yp.le
           (pow_pos (add_pos yp (np n)) _) (pow_le_pow_left₀ (add_pos yp (np n)).le (by linarith [bn n]) _)) hD
  have ref := (Real.summable_nat_pow_inv.mpr (by decide : 1<2)).subtype (fun n ↦ 0<n)
  have sr : Summable (fun n : ℕ+ ↦ y/(y+(n:ℝ))^2) := by
    apply Summable.of_nonneg_of_le (fun n ↦ by positivity) _ (ref.mul_left y)
    intro n
    change y/(y+(n:ℝ))^2 ≤ y*((n:ℝ)^2)⁻¹
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left yp.le (pow_pos (np n) _) (pow_le_pow_left₀ (np n).le (le_add_of_nonneg_left yp.le) _)
  have major := sr.mul_left D
  have st := Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) term major
  change ‖u • L (∑' n, a n)‖ ≤ D
  rw [L.map_tsum sa,← tsum_const_smul'']
  calc _ ≤ _ := norm_tsum_le_tsum_norm st
       _ ≤ _ := st.tsum_le_tsum term major
       _ = D*(∑' n : ℕ+, y/(y+(n:ℝ))^2) := tsum_mul_left
       _ ≤ D := mul_le_of_le_one_right hD (reciprocal_sum_le yp)
/-- The physical paired endpoint has a bounded analytic density on the closed
positive ray. The identity holds for every positive Laplace parameter. -/
theorem odd_endpoint_laplace_pos {d : ℕ} (hd : 3 ≤ d) (ho : Odd d) :
    ∃ (C : ℂ) (F : ℝ → ℂ), AnalyticOnNhd ℝ F (Ici 0) ∧
      (∀ u, 0 ≤ u → ‖F u‖ ≤ 1) ∧ ∀ p > 0, oddEndpointBackground d p = C*raySum F p := by
  obtain ⟨g,h0,ag,hi,dj⟩ := endpoint_inverse_on_real hd
  obtain ⟨aH,⟨M,hM,bd⟩,A,aA,agree⟩ := endpoint_slope_data hd h0 ag hi dj
  obtain ⟨L,l0,mode⟩ := odd_valley_paired hd ho h0 ag hi dj
  let b (n : ℕ+) := 2*Real.pi*(n:ℝ)
  let c (n : ℕ+) := (b n)^((1:ℝ)/(d-1:ℕ))
  let s (n : ℕ+) := (c n)^d
  have bp (n : ℕ+) : 0 < b n := by dsimp [b]; positivity
  have bn (n : ℕ+) : (n:ℝ) ≤ b n := by
    exact le_mul_of_one_le_left (by positivity) (by linarith [Real.two_le_pi])
  have cp (n : ℕ+) : 0 < c n := Real.rpow_pos_of_pos (bp n) _
  have dk : (0:ℝ) < (d-1:ℕ) := by exact_mod_cast (show 0 < d-1 by omega)
  have cb (n : ℕ+) : c n^(d-1) = b n := by
    dsimp [c]; rw [← Real.rpow_mul_natCast (bp n).le]; simp [dk.ne']
  have sn (n : ℕ+) : (n:ℝ) ≤ s n := by
    have one : 1 ≤ b n := (show 1 ≤ (n:ℝ) by exact_mod_cast n.property).trans (bn n)
    have hc : 1 ≤ c n := Real.one_le_rpow one (by positivity)
    exact (bn n).trans (by dsimp [s]; rw [show d = (d-1)+1 by omega,pow_succ,cb]; exact le_mul_of_one_le_right (bp _).le hc)
  have hs : Summable (fun n ↦ (b n*s n)⁻¹) := by
    have ref := (Real.summable_nat_pow_inv.mpr (by decide : 1<2)).subtype (fun n ↦ 0<n)
    apply Summable.of_nonneg_of_le (fun n ↦ by have := sn n; have := bp n; positivity) _ ref
    intro n
    apply inv_anti₀ (pow_pos (show 0 < (n:ℝ) by exact_mod_cast n.property) 2)
    rw [sq]; exact mul_le_mul (bn n) (sn n) (by positivity) (bp n).le
  have j0 : deriv g 0 = 1 := by simp [(dj 0).deriv,h0,show d-1 ≠ 0 by omega]
  let h := ((d-1:ℕ):ℝ)/d
  have dp : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hp : 0 ≤ h := div_nonneg dk.le dp.le
  have h1 : h ≤ 1 := (div_le_one dp).mpr (by exact_mod_cast Nat.sub_le d 1)
  have sc (n : ℕ+) : s n^h = b n := by
    dsimp [s,h]
    rw [← Real.rpow_natCast_mul (cp _).le, show (d:ℝ)*(((d-1:ℕ):ℝ)/d) = (d-1:ℕ) by field_simp,Real.rpow_natCast,cb]
  have fac (x : ℝ) : x • dslope (deriv g) 0 x = deriv g x-1 := by
    simpa [j0] using sub_smul_dslope (deriv g) 0 x
  obtain ⟨B,hB,bt⟩ := jacobian_tail hd hi dj ag
  obtain ⟨D,hD,est⟩ := rational_majorant hp h1 l0 fac hM hB bd bt
  have sp (n : ℕ+) : 0 < s n := pow_pos (cp n) _
  apply sum_endpoint_modes (continuous_iff_continuousAt.mpr fun x ↦ (ag x trivial).deriv.continuousAt)
    aH bd fac aA agree L l0 bp sn hs (summed_density_bound L l0 fac bd bn sp hs hD sc est)
  intro p hp
  unfold oddEndpointBackground
  apply tsum_congr
  intro n
  simpa only [cb,s,b] using mode p (c n) hp (cp n)

/-- The exact sufficient hypothesis of the odd-degree marked-wave reduction. -/
theorem odd_endpoint_laplace {d : ℕ} (hd : 3 ≤ d) (ho : Odd d) :
    ∃ (C : ℂ) (F : ℝ → ℂ), AnalyticOnNhd ℝ F (Ici 0) ∧
      (∀ u, 0 ≤ u → ‖F u‖ ≤ 1) ∧ oddEndpointBackground d =ᶠ[atTop] fun p ↦ C*raySum F p := by
  obtain ⟨C,F,ha,hb,eqn⟩ := odd_endpoint_laplace_pos hd ho
  exact ⟨C,F,ha,hb,(eventually_gt_atTop (0:ℝ)).mono fun p hp ↦ eqn p hp⟩

end CubicTheta.AllD
