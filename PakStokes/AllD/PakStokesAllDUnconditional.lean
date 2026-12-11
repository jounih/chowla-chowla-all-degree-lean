module

public import PakStokes.AllD.OddEndpointLaplace
public import PakStokes.AllD.AllDThetaDTrans

/-! Differential transcendence of the power theta series in every integer degree at least three. -/

namespace CubicTheta.AllD

/-- The quartic theta series is differentially transcendental over ℂ(q). -/
public theorem theta_4_non_ade_via_allD :
    AlgebraicIndependent ℂ (thetaDCoordinates 4) :=
  theta_d_marked_wave_non_ade (by decide) stokesProfileFour

/-- The Chowla–Chowla conclusion for all integer degrees at least three. -/
public theorem chowla_chowla_all_degrees (d : ℕ) (hd : 3 ≤ d) :
    AlgebraicIndependent ℂ (thetaDCoordinates d) := by
  rcases Nat.even_or_odd d with he | ho
  · exact theta_even_non_ade d (by obtain ⟨k,hk⟩ := he; omega) he
  · exact theta_odd_non_ade_of_endpoint_laplace hd ho (odd_endpoint_laplace hd ho)

end CubicTheta.AllD

#print axioms CubicTheta.AllD.odd_endpoint_laplace_pos
#print axioms CubicTheta.AllD.odd_endpoint_laplace
#print axioms CubicTheta.AllD.chowla_chowla_all_degrees

#print axioms CubicTheta.AllD.stokesProfileFour
#print axioms CubicTheta.AllD.theta_4_non_ade_via_allD
#print axioms CubicTheta.AllD.physical_saddle
#print axioms CubicTheta.AllD.finite_prime_actions
#print axioms CubicTheta.AllD.universalPoly_square_chart
#print axioms CubicTheta.AllD.universalPoly_analytic_branch
#print axioms CubicTheta.AllD.universalPoly_branch_weight_decay
#print axioms CubicTheta.AllD.theta_3_non_ade_via_allD
#print axioms CubicTheta.AllD.quartic_fourier_contour
#print axioms CubicTheta.AllD.quartic_regular_fourier
#print axioms CubicTheta.AllD.quarticProfileOfUnitMode

#print axioms CubicTheta.AllD.universalPoly_sheet_rotate
#print axioms CubicTheta.AllD.even_primitive_reflection
#print axioms CubicTheta.AllD.fourier_mode_scale
#print axioms CubicTheta.AllD.even_regular_fourier
#print axioms CubicTheta.AllD.incident_sheet_labels
#print axioms CubicTheta.AllD.incident_sector
#print axioms CubicTheta.AllD.incident_angle_limit
#print axioms CubicTheta.AllD.universalPoly_oriented_incident_lifts
#print axioms CubicTheta.AllD.saddle_sector_labels
#print axioms CubicTheta.AllD.sector_arc_connector
#print axioms CubicTheta.AllD.even_contour_telescope
#print axioms CubicTheta.AllD.even_fourier_from_sectors
#print axioms CubicTheta.AllD.evenProfileOfFourierKernels
#print axioms CubicTheta.AllD.evenProfileOfUnitMode
#print axioms CubicTheta.AllD.stokesProfileEven
#print axioms CubicTheta.AllD.theta_even_non_ade
#print axioms CubicTheta.AllD.endpointPhase
#print axioms CubicTheta.AllD.endpoint_inverse_on_real
#print axioms CubicTheta.AllD.valleyMode
#print axioms CubicTheta.AllD.odd_unit_mode_with_endpoint
#print axioms CubicTheta.AllD.odd_regular_fourier
#print axioms CubicTheta.AllD.oddEndpointBackground
#print axioms CubicTheta.AllD.EndpointJets
#print axioms CubicTheta.AllD.theta_odd_non_ade_of_endpoint
#print axioms CubicTheta.AllD.endpointJets_of_raySum
#print axioms CubicTheta.AllD.theta_odd_non_ade_of_endpoint_laplace
