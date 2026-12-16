module

public import UniqueCFT.Conformal.ObservationBoundDose
public import UniqueCFT.Observation.SpatialFamily

/-! A finite-dimensional realization in spatial L² supplies the three
projection identities for the microscopic cosine quotient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Sampling
open scoped Topology RealInnerProductSpace

abbrev ProfileSpace := Lp ℝ 2 (volume : Measure (Point 2))

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : E →ₗᵢ[ℝ] ProfileSpace} {v : E} {a Δ h N R : ℝ} {f : RealTest}
    {ν : CriticalState} {p : NormalizationTest} {P : Grid a} {S : Finset Site}
    {dose : Point 2 → ℝ} {u : ↥S → E}

/-- Agreement in the common spatial coordinates, modulo null boundaries. -/
def TestVector (Δ N : ℝ) (f : RealTest) (L : E →ₗᵢ[ℝ] ProfileSpace) (v : E) : Prop :=
  (L v : Point 2 → ℝ) =ᵐ[volume] testProfile Δ N f

/-- The site vectors encode the deformed spin field in the report. -/
def SignalVectors (ν : CriticalState) (p : NormalizationTest) (P : Grid a)
    (dose : Point 2 → ℝ) (Δ h : ℝ) (L : E →ₗᵢ[ℝ] ProfileSpace) (u : ↥S → E) : Prop :=
  ∀ z : ↥S, (L (u z) : Point 2 → ℝ) =ᵐ[volume] siteProfile ν p P dose Δ h z.val

theorem inner_of_profiles {U V : Point 2 → ℝ} {x y : E}
    (hx : (L x : Point 2 → ℝ) =ᵐ[volume] U) (hy : (L y : Point 2 → ℝ) =ᵐ[volume] V) :
    ⟪x, y⟫ = ∫ z, U z * V z := by
  rw [← L.inner_map_map, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx, hy] with z hz hz'
  rw [Real.inner_apply, hz, hz']

theorem TestVector.norm_sq (hv : TestVector Δ N f L v) (hN : 0 < N) :
    ‖v‖ ^ 2 = N ^ (2 * Δ - 3) * testVariance f := by
  rw [← real_inner_self_eq_norm_sq, inner_of_profiles (L := L) hv hv,
    integral_testProfile_sq hN]

theorem SignalVectors.inner (hu : SignalVectors ν p P dose Δ h L u)
    (hv : TestVector Δ N f L v) (hN : 0 < N) (hr : RegularStep Δ f R h)
    (hd : ∀ x, f x ≠ 0 → dose x = N ^ (3/2 - Δ)) (z : ↥S) :
    ⟪u z, v⟫ = cellWeight ν p P R (timePullback Δ f h) z.val :=
  (inner_of_profiles (L := L) (hu z) hv).trans (hr.integral_siteProfile hN hd ν p P z.val)

/-- Within each deformation, distinct spins have disjoint readout profiles.
This also permits a site with zero dose. -/
theorem SignalVectors.orthogonal (hu : SignalVectors ν p P dose Δ h L u) :
    Signal.Orthogonal u := by
  intro i j hij
  rw [inner_of_profiles (hu i) (hu j)]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  unfold siteProfile
  by_cases hi : P.site (specialMap (timeParameter h) x) = i.val
  · have hj : P.site (specialMap (timeParameter h) x) ≠ j.val :=
      fun he => hij (Subtype.ext (hi.symm.trans he))
    simp [hj]
  · simp [hi]

end Projection

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R Δ h N : ℝ} {f : RealTest}
    {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {P : ∀ n, Grid (mesh n)} {S : ι → Finset Site}

/-- The two expectations are taken under the actual finite Gaussian
mixtures. Only agreement with the spatial profiles is assumed, and the
variance is computed from the original compactly supported test. -/
theorem tendsto_report_quotient (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (hm : Tendsto m l atTop)
    (hR : 0 < R) (hN : 0 < N) (hp : RegularStep Δ f R h) (hn : RegularStep Δ f R (-h))
    (hS : ∀ᶠ i in l, (P (m i)).Cover R (S i))
    (u w : ∀ i, ↥(S i) → E i) (v : ∀ i, E i)
    (dose : Point 2 → ℝ) (hd : ∀ x, f x ≠ 0 → dose x = N ^ (3/2 - Δ))
    (L : ∀ i, E i →ₗᵢ[ℝ] ProfileSpace)
    (hu : ∀ᶠ i in l, SignalVectors ν p (P (m i)) dose Δ h (L i) (u i))
    (hw : ∀ᶠ i in l, SignalVectors ν p (P (m i)) dose Δ (-h) (L i) (w i))
    (hv : ∀ᶠ i in l, TestVector Δ N f (L i) (v i)) :
    Tendsto (fun i =>
      (expectation (stdGaussian (E i)) (Mixture.density (mass ν (S i)) (Signal.linear (u i) value))
        (Real.cos ∘ fun y => ⟪v i, y⟫) -
      expectation (stdGaussian (E i)) (Mixture.density (mass ν (S i)) (Signal.linear (w i) value))
        (Real.cos ∘ fun y => ⟪v i, y⟫)) / (2 * h)) l
      (𝓝 (observationAttenuation Δ (testVariance f) N * cosineVariation Δ μ f h)) := by
  apply tendsto_cosine_quotient (ν := ν) hμ hK hm hR hp.inside hn.inside hS u w v
  · exact (hu.and hv).mono fun _ hi => hi.1.inner hi.2 hN hp hd
  · exact (hw.and hv).mono fun _ hi => hi.1.inner hi.2 hN hn hd
  · exact tendsto_const_nhds.congr' (hv.mono fun _ hi => (hi.norm_sq hN).symm)

end UniqueCFT.Observation.Spin
end
