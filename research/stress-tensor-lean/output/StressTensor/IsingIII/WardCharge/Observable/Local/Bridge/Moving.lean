module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Bridge.Basic

/-! The relative boundary with a moving test. Joint continuity of the
tensor product lets the displacement test vary together with the
spectator packet before damping on the dual cone. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Bridge

open Filter MeasureTheory OSReconstruction OPE.Buffered.Tube
open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open scoped Topology

variable {n : ℕ} {D : Test 2 (n+1) →L[ℂ] ℂ}

private theorem lift_continuous (b : Bool) (i : Fin n) :
    Continuous (fun p : SchwartzMap (Momentum n) ℂ × Current.Test =>
      liftTest b i p.2 p.1) := by
  let A := physicsFourierFlatCLM.comp
    (OSReconstruction.flattenSchwartzNPoint (d := 2) (n := n+1))
  exact A.continuous.comp ((continuous_splitTest (slot b i) i).comp
    (((test n).continuous.comp continuous_fst).prodMk continuous_snd))

private theorem pair_tendsto {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (K : X → Y → Z) (hK : Continuous (fun p : X × Y => K p.1 p.2))
    {f : ℝ → X} {f₀ : X} {g : ℝ → Y} {g₀ : Y}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 f₀)) (hg : Tendsto g (𝓝[>] 0) (𝓝 g₀)) :
    Tendsto (fun t => K (f t) (g t)) (𝓝[>] 0) (𝓝 (K f₀ g₀)) :=
  (hK.tendsto (f₀,g₀)).comp (hf.prodMk_nhds hg)

private theorem lift_tendsto (b : Bool) (i : Fin n)
    {g : ℝ → Current.Test} {g₀ : Current.Test}
    (hg : Tendsto g (𝓝[>] 0) (𝓝 g₀))
    {z : Position n} (hz : z ∈ forwardTube 2 n) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t => liftTest b i (g (δ * t)) (packet (lower z t)))
      (𝓝[>] 0) (𝓝 (liftTest b i g₀ (packet z))) := by
  have hs : Tendsto (fun t => δ * t) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((tendsto_id.const_mul δ).mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0)))
    filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos hδ ht
  have hx : Tendsto (fun t => packet (lower z t)) (𝓝[>] 0) (𝓝 (packet z)) :=
    (packet_continuousAt hz).tendsto.comp (lower_tendsto z)
  have hy : Tendsto (fun t => g (δ * t)) (𝓝[>] 0) (𝓝 g₀) := hg.comp hs
  exact pair_tendsto (fun f u => liftTest b i u f) (lift_continuous b i) hx hy

/-- Take the relative boundary with any compact tests converging in the
Schwartz topology. A common compact support is unnecessary. -/
theorem moving_limit
    (hD : HasFourierSupportIn (section43WightmanSpectralRegion 2 (n+1))
      (osiiCanonicalFrequencyDistribution D)) (b : Bool) (i : Fin n)
    {g : ℝ → Current.Test} {g₀ : Current.Test}
    (hg : Tendsto g (𝓝[>] 0) (𝓝 g₀))
    (hc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), HasCompactSupport ⇑(g ε))
    {z : Position n} (hz : z ∈ forwardTube 2 n) :
    Tendsto (fun ε : ℝ => ∫ w : Point 2, point D (insertPoint b i z ε w) * g ε w)
      (𝓝[>] 0) (𝓝 (point (relative D b i g₀) z)) := by
  obtain ⟨δ,hδ,hi⟩ := exists_insert b i hz
  have hη : insertionDirection b i z δ ∈ ForwardConeFlat 2 (n+1) :=
    insertionDirection_mem (hi δ hδ le_rfl 0)
  let T := osiiCanonicalFrequencyDistribution D
  let G := fun t => liftTest b i (g (δ * t)) (packet (lower z t))
  have hG : Tendsto G (𝓝[>] 0) (𝓝 (liftTest b i g₀ (packet z))) :=
    lift_tendsto b i hg hz hδ
  obtain ⟨L,Φ,hL,hΦ,hlim⟩ := exists_damping_of_tendsto _ _ hη G _ hG
  have he : T L = point (relative D b i g₀) z := by
    rw [point_relative]
    exact hasFourierSupportIn_eqOn hD fun p hp => hL p hp.1
  have hq : Tendsto (fun ε => ε / δ) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((tendsto_id.div_const δ).mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0)))
    filter_upwards [self_mem_nhdsWithin] with ε hε using div_pos hε hδ
  rw [← he]
  refine ((T.continuous.tendsto _).comp (hlim.comp hq)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hc, eventually_insertPoint b i hz,
    ((lower_tendsto z).comp hq).eventually ((UniqueCFT.Tube.isOpen_tube n).mem_nhds hz)]
    with ε hε hgc hw hlow
  let K := fun w => packet (insertPoint b i z ε w)
  have hK (w : Point 2) (_ : w ∈ tsupport ⇑(g ε)) : ContinuousAt K w :=
    (packet_continuousAt (hw w)).comp (continuous_insertPoint b i z ε).continuousAt
  obtain ⟨ψ,hψ,ht⟩ := compact_exchange T (g ε) hgc K hK
  change T (Φ (ε / δ)) = ∫ w, T (K w) * g ε w
  refine Eq.trans ?_ ht
  apply hasFourierSupportIn_eqOn hD
  intro p hp
  have hscale : δ * (ε / δ) = ε := mul_div_cancel₀ ε hδ.ne'
  have hu : ∀ w, insertPoint b i z (δ * (ε / δ)) w ∈ forwardTube 2 (n+1) :=
    hscale.symm ▸ hw
  have hlow' : lower z (ε / δ) ∈ forwardTube 2 n := hlow
  have htest := integral_packet_insert hlow' hu hp (g ε)
  rw [hscale] at htest
  rw [hΦ _ (div_pos hε hδ) p hp.1, hψ]
  unfold G
  rw [hscale]
  exact htest.symm

#check @moving_limit
#print axioms moving_limit

end StressTensor.IsingIII.WardCharge.Observable.Local.Bridge
end
