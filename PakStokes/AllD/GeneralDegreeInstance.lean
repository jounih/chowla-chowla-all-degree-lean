module

import all PakStokes.AllD.UniversalThimble
public import PakStokes.AllD.UniversalThimble
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Data.Nat.Prime.Nth

/-! Global inverse branches at regular base points of the normalized saddle polynomial. -/

public section
namespace CubicTheta.AllD
open Set Complex Filter Polynomial
open scoped Topology

/-- Physical saddle for the negative exponent phase a*x^d - 2π i k*x.
The frequency and temperature are explicit, with no branch choice in the real radius. -/
theorem physical_saddle {d : ℕ} (hd : 3 ≤ d) (k : ℕ+) (a : ℝ) (ha : 0 < a) (ℓ : ℕ) :
    let b := (2 * Real.pi * (k : ℝ) / ((d : ℝ) * a)) ^ (1 / ((d - 1 : ℕ) : ℝ))
    let z := (b : ℂ) * saddlePoint d ℓ
    let ω := (2 * Real.pi * (k : ℝ) : ℝ)
    HasDerivAt (fun x : ℂ ↦ (a : ℂ) * x ^ d - (ω : ℂ) * I * x) 0 z ∧
      (a : ℂ) * z ^ d - (ω : ℂ) * I * z = (a : ℂ) * (b : ℂ) ^ d * saddleAction d ℓ := by
  dsimp only
  let ω : ℝ := 2 * Real.pi * (k : ℝ)
  let b : ℝ := (ω / ((d : ℝ) * a)) ^ (1 / ((d - 1 : ℕ) : ℝ))
  have hr : ((d - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show d-1 ≠ 0 by omega)
  have hdp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hb : b ^ (d-1) = ω / ((d : ℝ) * a) := by
    unfold b
    rw [← Real.rpow_mul_natCast (by dsimp [ω]; positivity), one_div_mul_cancel hr, Real.rpow_one]
  have hω : (ω : ℂ) = (d : ℂ) * (a : ℂ) * (b : ℂ) ^ (d-1) := by
    exact_mod_cast (show ω = (d : ℝ) * a * b ^ (d-1) by rw [hb]; field_simp)
  change HasDerivAt _ 0 ((b : ℂ) * saddlePoint d ℓ) ∧
    (a : ℂ) * ((b : ℂ) * saddlePoint d ℓ)^d - (ω : ℂ) * I * ((b : ℂ) * saddlePoint d ℓ) = _
  constructor
  · convert (((hasDerivAt_pow d ((b : ℂ) * saddlePoint d ℓ)).const_mul (a : ℂ)).fun_sub
      ((hasDerivAt_id ((b : ℂ) * saddlePoint d ℓ)).const_mul ((ω : ℂ) * I))) using 1
    · funext x; rfl
    · rw [mul_pow, saddlePoint_pow_pred hd, hω]; ring
  · have hbd : (b : ℂ)^d = (b : ℂ)^(d-1) * b := by
      conv_lhs => rw [show d = d-1+1 by omega, pow_succ]
    rw [mul_pow, saddlePoint_pow hd, saddleAction_eq hd, hω, hbd]
    have he : (d : ℂ) = ((d-1 : ℕ) : ℂ) + 1 := by exact_mod_cast (show d = d-1+1 by omega)
    linear_combination -(a : ℂ) * (b : ℂ)^(d-1) * I * ((b : ℂ) * saddlePoint d ℓ) * he

#print axioms physical_saddle

theorem finite_prime_actions (d : ℕ) (hd : 3 ≤ d) (J : ℕ) :
    ∃ p : Fin J → ℕ, (∀ j, (p j).Prime) ∧ Function.Injective p ∧
      LinearIndependent ℚ (fun j ↦ rAction d (p j)) := by
  let p (j : Fin J) := Nat.nth Nat.Prime j
  have hp (j) : (p j).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hi : Function.Injective p :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.comp Fin.val_injective
  let c (j : Fin J) : Core (d - 1) := ⟨p j, rfree_of_prime (by omega) (hp j)⟩
  exact ⟨p, hp, hi, (rAction_linearIndependent d hd).comp c
    (fun _ _ h ↦ hi (congrArg Subtype.val h))⟩

theorem universalPoly_cover_left {d : ℕ} (hd : 3 ≤ d) :
    IsCoveringMapOn (universalPoly d) {z : ℂ | z.re < 0} := by
  let P : ℂ[X] := X ^ d - C (d : ℂ) * X + C ((d - 1 : ℕ) : ℂ)
  have he : P.eval = universalPoly d := by ext w : 1; simp [P, universalPoly]
  rw [← he]
  apply P.isCoveringMapOn_eval.mono
  rintro z hz ⟨w, hw, rfl⟩
  have hc : deriv (universalPoly d) w = 0 := by rw [← he, (P.hasDerivAt w).deriv]; exact hw
  rw [he] at hz
  exact universalPoly_no_nonzero_critValue_in_LHP hd hz.le
    (fun h ↦ by simp [h] at hz) ⟨w, hc, rfl⟩

/-- Any chosen sheet extends holomorphically throughout the open left half-plane. -/
theorem universalPoly_analytic_branch {d : ℕ} (hd : 3 ≤ d) {w₀ : ℂ}
    (h₀ : (universalPoly d w₀).re < 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g {z | z.re < 0} ∧ g (universalPoly d w₀) = w₀ ∧
      ∀ z : ℂ, z.re < 0 → universalPoly d (g z) = z := by
  classical
  let U := {z : ℂ | z.re < 0}
  have ho : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  let := (convex_halfSpace_re_lt 0).contractibleSpace ⟨_, h₀⟩
  let := ho.locallyPathConnectedSpace
  let incl : C(U, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  let base : U := ⟨_, h₀⟩
  obtain ⟨f, ⟨hb, hf⟩, _⟩ := (universalPoly_cover_left hd).existsUnique_continuousMap_lifts
    incl (a₀ := base) (e₀ := w₀) rfl (fun z ↦ z.property)
  let g (z : ℂ) := if h : z ∈ U then f ⟨z,h⟩ else 0
  have hg (z : U) : g z = f z := by simp [g]
  have cont : ContinuousOn g U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact f.continuous.congr (fun z ↦ (hg z).symm)
  have inv (z : ℂ) (hz : z ∈ U) : universalPoly d (g z) = z := by
    rw [show g z = f ⟨z,hz⟩ from hg ⟨z,hz⟩]
    exact congrFun hf ⟨z,hz⟩
  refine ⟨g, ?_, (hg base).trans hb, inv⟩
  intro z hz
  have ha : AnalyticAt ℂ (universalPoly d) (g z) := by unfold universalPoly; fun_prop
  have hn : deriv (universalPoly d) (g z) ≠ 0 := fun h ↦
    universalPoly_no_nonzero_critValue_in_LHP hd hz.le
      (fun h ↦ by change z.re < 0 at hz; simp [h] at hz) ⟨_, h, inv z hz⟩
  have hl := ha.analyticAt_localInverse hn
  rw [inv z hz] at hl
  apply hl.congr
  have near := (cont.continuousAt (ho.mem_nhds hz)).eventually
    (ha.hasStrictDerivAt.eventually_left_inverse hn)
  filter_upwards [near, ho.mem_nhds hz] with y hy hyU
  simpa only [inv y hyU] using hy

/-- The quadratic quotient of the phase after translating its double zero to zero. -/
private noncomputable def quad : ℕ → ℂ[X]
  | 0 => 1
  | n + 1 => (1 + X) * quad n + C (n + 2 : ℂ)

private theorem quad_factor (n : ℕ) (x : ℂ) :
    (1 + x) ^ (n + 2) = 1 + (n + 2 : ℂ) * x + x ^ 2 * (quad n).eval x := by
  induction n with
  | zero => simp [quad]; ring
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ, ih]
    simp [quad]; ring

private theorem quad_pos (n : ℕ) : 0 < ((quad n).eval 0).re := by
  induction n with
  | zero => simp [quad]
  | succ n ih =>
    simp [quad]
    positivity

/-- A holomorphic parametrization of the two incident sheets by the signed square root
of the critical value. Its derivative at the branch point is nonzero. -/
theorem universalPoly_square_chart {d : ℕ} (hd : 3 ≤ d) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ v 0 = 1 ∧ deriv v 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), universalPoly d (v t) = t ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  let Q := quad n
  let h (x : ℂ) := Q.eval x ^ (1 / 2 : ℂ)
  have hQ : AnalyticAt ℂ Q.eval 0 := Q.differentiable.analyticAt _
  have ha : AnalyticAt ℂ h 0 :=
    hQ.cpow analyticAt_const (Or.inl (quad_pos n))
  have hn : h 0 ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (fun e ↦ by
    have := quad_pos n; change Q.eval 0 = 0 at e; change 0 < (Q.eval 0).re at this
    simp [e] at this))
  let f (x : ℂ) := x * h x
  have hf : AnalyticAt ℂ f 0 := analyticAt_id.mul ha
  have hf0 : f 0 = 0 := zero_mul _
  have hdf : deriv f 0 = h 0 := by
    simpa [f] using ((hasDerivAt_id (0 : ℂ)).fun_mul ha.differentiableAt.hasDerivAt).deriv
  have nz : deriv f 0 ≠ 0 := hdf.trans_ne hn
  let u := hf.hasStrictDerivAt.localInverse _ _ _ nz
  have hu : AnalyticAt ℂ u 0 := hf0 ▸ hf.analyticAt_localInverse nz
  have hu0 : u 0 = 0 := by simpa only [hf0] using (HasStrictFDerivAt.localInverse_apply_image .. : u (f 0) = 0)
  have hdu : HasDerivAt u (deriv f 0)⁻¹ 0 := by simpa only [hf0] using (hf.hasStrictDerivAt.to_localInverse nz).hasDerivAt
  refine ⟨fun t ↦ 1 + u t, analyticAt_const.add hu, by simp [hu0], ?_, ?_⟩
  · rw [(hdu.const_add 1).deriv]; exact inv_ne_zero nz
  · have hr := hf.hasStrictDerivAt.eventually_right_inverse nz
    rw [hf0] at hr
    filter_upwards [hr] with t ht
    change f (u t) = t at ht
    conv_rhs => rw [← ht]
    change universalPoly (n+2) (1 + u t) = (u t * h (u t)) ^ 2
    have hs : h (u t) ^ 2 = Q.eval (u t) := by
      unfold h
      rw [← Complex.cpow_mul_nat]; norm_num
    rw [mul_pow, hs]
    unfold universalPoly
    rw [quad_factor]
    simp [Q]; ring

/-- Squared magnitude of the square-root-weighted inverse derivative decays at
infinity. This formulation controls every sheet with one estimate. -/
theorem universalPoly_weight_decay {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun w : ℂ ↦ universalPoly d w / (deriv (universalPoly d) w)^2)
      (Bornology.cobounded ℂ) (𝓝 0) := by
  let P : ℂ[X] := X ^ d - C (d : ℂ) * X + C ((d - 1 : ℕ) : ℂ)
  let D : ℂ[X] := C (d : ℂ) * (X ^ (d - 1) - 1)
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hD : D.natDegree = d - 1 := by
    unfold D
    rw [natDegree_C_mul hd0, natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp; omega
  have hDn : D ≠ 0 := fun e ↦ by simp [e] at hD; omega
  have hP : P.natDegree ≤ d := by unfold P; compute_degree; omega
  have hdeg : P.degree < (D ^ 2).degree := by
    apply lt_of_le_of_lt degree_le_natDegree
    rw [degree_eq_natDegree (pow_ne_zero _ hDn), natDegree_pow, hD]
    exact_mod_cast (show P.natDegree < 2 * (d - 1) by omega)
  have h := (Polynomial.isLittleO_cobounded_of_degree_lt hdeg).tendsto_div_nhds_zero
  simpa only [P, D, universalPoly, (hasDerivAt_universalPoly (by omega : 1 ≤ d) _).deriv,
    eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one] using h

/-- On every continued sheet, the square-root-weighted derivative tends to zero
in squared form, along every escape to infinity in the open left half-plane. -/
theorem universalPoly_branch_weight_decay {d : ℕ} (hd : 3 ≤ d) {w₀ : ℂ}
    (h₀ : (universalPoly d w₀).re < 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g {z | z.re < 0} ∧ g (universalPoly d w₀) = w₀ ∧
      (∀ z : ℂ, z.re < 0 → universalPoly d (g z) = z) ∧
      Tendsto (fun z ↦ z * (deriv g z)^2)
        (cocompact ℂ ⊓ 𝓟 {z : ℂ | z.re < 0}) (𝓝 0) := by
  obtain ⟨g, ha, hb, hi⟩ := universalPoly_analytic_branch hd h₀
  refine ⟨g, ha, hb, hi, ?_⟩
  let U := {z : ℂ | z.re < 0}
  let L := cocompact ℂ ⊓ 𝓟 U
  have hU : ∀ᶠ z in L, z ∈ U := mem_inf_of_right (by simp)
  have hc : Continuous (universalPoly d) := by unfold universalPoly; fun_prop
  have hg : Tendsto g L (cocompact ℂ) := by
    apply hasBasis_cocompact.tendsto_right_iff.mpr
    intro K hK
    have hK' : (universalPoly d '' K)ᶜ ∈ L := mem_inf_of_left (hK.image hc).compl_mem_cocompact
    filter_upwards [hK', hU] with z hz hzU
    exact fun h ↦ hz ⟨g z, h, hi z hzU⟩
  rw [← Metric.cobounded_eq_cocompact] at hg
  apply ((universalPoly_weight_decay hd).comp hg).congr'
  filter_upwards [hU] with z hz
  have ho : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  have hid : (universalPoly d) ∘ g =ᶠ[𝓝 z] id :=
    Filter.mem_of_superset (ho.mem_nhds hz) (fun y hy ↦ hi y hy)
  have hmul := hid.deriv_eq
  rw [deriv_comp _ (hasDerivAt_universalPoly (by omega : 1 ≤ d) _).differentiableAt
    (ha z hz).differentiableAt, deriv_id] at hmul
  change universalPoly d (g z) / deriv (universalPoly d) (g z) ^ 2 = _
  rw [hi z hz]
  have hn : deriv (universalPoly d) (g z) ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  field_simp [hn]
  linear_combination -z * (deriv (universalPoly d) (g z) * deriv g z + 1) * hmul

#print axioms universalPoly_branch_weight_decay

#print axioms universalPoly_weight_decay

#print axioms universalPoly_square_chart
#print axioms finite_prime_actions
#print axioms universalPoly_cover_left
#print axioms universalPoly_analytic_branch
end CubicTheta.AllD
