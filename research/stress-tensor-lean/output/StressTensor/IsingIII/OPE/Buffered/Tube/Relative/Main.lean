module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Relative.Ray
public import StressTensor.IsingIII.OPE.Buffered.Tube.Relative.Damping
public import StressTensor.IsingIII.OPE.Buffered.Tube.Rotation
public import StressTensor.IsingIII.OPE.Buffered.Tube.Exchange

/-! The partial boundary of two neighboring slots. Smear the real
displacement, leaving all other variables strictly inside the tube.
Taking the boundary in the inner gap gives the same function as
smearing the original real distribution and continuing the outer word. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace ComplexConjugate

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open QFTInfra.Foundation.Tube

theorem continuous_insertPoint (b : Bool) (i : Fin n) (z : Position n) (ε : ℝ) :
    Continuous (insertPoint b i z ε) := by
  apply continuous_pi
  intro k
  cases k using Fin.succAboveCases (slot b i) with
  | x =>
    simp only [insertPoint, Fin.insertNth_apply_same]
    unfold offset
    fun_prop
  | p k =>
    simp only [insertPoint, Fin.insertNth_apply_succAbove]
    exact continuous_const

theorem eventually_insertPoint (b : Bool) (i : Fin n) {z : Position n}
    (hz : z ∈ forwardTube 2 n) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w, insertPoint b i z ε w ∈ forwardTube 2 (n+1) := by
  obtain ⟨δ,hδ,h⟩ := exists_insert b i hz
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
    with ε hε hεδ using h ε hε (le_of_lt hεδ)

theorem relative_integrable {F : Position (n+1) → ℂ}
    (hF : ContinuousOn F (forwardTube 2 (n+1))) (b : Bool) (i : Fin n)
    (g : SchwartzMap (Point 2) ℂ) (hg : HasCompactSupport (⇑g))
    {z : Position n} (hz : z ∈ forwardTube 2 n) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (fun w => F (insertPoint b i z ε w) * g w) := by
  filter_upwards [eventually_insertPoint b i hz] with ε he
  have hc := hF.comp_continuous (continuous_insertPoint b i z ε) he
  exact (hc.mul g.continuous).integrable_of_hasCompactSupport hg.mul_left

variable {D : Test 2 (n+1) →L[ℂ] ℂ}

/-- The relative window is arbitrary and can include time weights.
The same formula holds on either side of the other insertion. -/
theorem relative_limit (hD : HasFourierSupportIn (section43WightmanSpectralRegion 2 (n+1))
    (osiiCanonicalFrequencyDistribution D)) (b : Bool) (i : Fin n)
    (g : SchwartzMap (Point 2) ℂ) (hg : HasCompactSupport (⇑g))
    {z : Position n} (hz : z ∈ forwardTube 2 n) :
    Tendsto (fun ε : ℝ => ∫ w : Point 2, point D (insertPoint b i z ε w) * g w)
      (𝓝[>] 0) (𝓝 (point (relative D b i g) z)) := by
  obtain ⟨δ,hδ,hi⟩ := exists_insert b i hz
  have hη : insertionDirection b i z δ ∈ ForwardConeFlat 2 (n+1) :=
    insertionDirection_mem (hi δ hδ le_rfl 0)
  let T := osiiCanonicalFrequencyDistribution D
  let G := fun t => liftTest b i g (packet (lower z t))
  have hG : Tendsto G (𝓝[>] 0) (𝓝 (liftTest b i g (packet z))) :=
    ((liftTest b i g).continuous.tendsto _).comp
      ((packet_continuousAt hz).tendsto.comp (lower_tendsto z))
  obtain ⟨L,Φ,hL,hΦ,hlim⟩ := exists_damping_of_tendsto _ _ hη G _ hG
  have he : T L = point (relative D b i g) z := by
    rw [point_relative]
    exact hasFourierSupportIn_eqOn hD fun p hp => hL p hp.1
  have hq : Tendsto (fun ε => ε / δ) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((tendsto_id.div_const δ).mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0)))
    filter_upwards [self_mem_nhdsWithin] with ε hε using div_pos hε hδ
  rw [← he]
  refine ((T.continuous.tendsto _).comp (hlim.comp hq)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_insertPoint b i hz,
    ((lower_tendsto z).comp hq).eventually ((UniqueCFT.Tube.isOpen_tube n).mem_nhds hz)]
    with ε hε hw hlow
  let K := fun w => packet (insertPoint b i z ε w)
  have hc (w : Point 2) (_ : w ∈ tsupport (⇑g)) : ContinuousAt K w :=
    (packet_continuousAt (hw w)).comp (continuous_insertPoint b i z ε).continuousAt
  obtain ⟨ψ,hψ,ht⟩ := compact_exchange T g hg K hc
  change T (Φ (ε / δ)) = ∫ w, T (K w) * g w
  refine Eq.trans ?_ ht
  apply hasFourierSupportIn_eqOn hD
  intro p hp
  rw [hΦ _ (div_pos hε hδ) p hp.1, hψ]
  have hs : δ * (ε / δ) = ε := mul_div_cancel₀ ε hδ.ne'
  have hu : ∀ w, insertPoint b i z (δ * (ε / δ)) w ∈ forwardTube 2 (n+1) := hs.symm ▸ hw
  have hlow' : lower z (ε / δ) ∈ forwardTube 2 n := hlow
  have htest := integral_packet_insert hlow' hu hp g
  rw [hs] at htest
  exact htest.symm

/-- Any holomorphic continuation with the given compact boundary data
can replace the canonical Fourier representative. -/
theorem relative_limit_of_boundary
    (hD : HasFourierSupportIn (section43WightmanSpectralRegion 2 (n+1))
      (osiiCanonicalFrequencyDistribution D))
    {F : Position (n+1) → ℂ} (hF : UniqueCFT.Tube.Boundary F D)
    (b : Bool) (i : Fin n) (g : SchwartzMap (Point 2) ℂ) (hg : HasCompactSupport (⇑g))
    {z : Position n} (hz : z ∈ forwardTube 2 n) :
    Tendsto (fun ε : ℝ => ∫ w : Point 2, F (insertPoint b i z ε w) * g w)
      (𝓝[>] 0) (𝓝 (point (relative D b i g) z)) := by
  refine (relative_limit hD b i g hg hz).congr' ?_
  filter_upwards [eventually_insertPoint b i hz] with ε hw
  apply integral_congr_ae
  filter_upwards with w
  rw [eq_of_boundary (point_boundary hD) hF (hw w)]

#check @eventually_insertPoint
#print axioms eventually_insertPoint
#check @relative_integrable
#print axioms relative_integrable
#check @relative_limit
#print axioms relative_limit
#check @relative_limit_of_boundary
#print axioms relative_limit_of_boundary

end StressTensor.IsingIII.OPE.Buffered.Tube
end
