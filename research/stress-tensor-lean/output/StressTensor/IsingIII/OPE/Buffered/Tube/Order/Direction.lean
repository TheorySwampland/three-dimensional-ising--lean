module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Edge
import Mathlib.Tactic.Ring

/-! Relative boundary values along arbitrary interior directions.
One positive displacement supplies the full spectral ray. Subtracting
the same fraction of the outer heights leaves the outer packet inside
its original tube as the displacement tends to zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTInfra.Foundation.Tube
open scoped Topology

variable {n : ℕ}

/-- A small positive imaginary displacement is allowed simultaneously
for every real displacement of the inserted slot. -/
theorem eventually_insertComplex_ray (b : Bool) (i : Fin n) {z : Position n}
    (hz : z ∈ forwardTube 2 n) (η : Point 2) (hη : η ∈ edgeCone b) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ x : Point 2,
      insertComplex b i z (fun k => (x k : ℂ) + (ε : ℂ) * (η k : ℂ) * Complex.I) ∈
        forwardTube 2 (n+1) := by
  let v := fun (ε : ℝ) k => (ε : ℂ) * (η k : ℂ) * Complex.I
  have hv : Tendsto (fun ε => (z, v ε)) (𝓝[>] 0) (𝓝 (z, 0)) := by
    have hc : Continuous (fun ε => (z, v ε)) := by unfold v; fun_prop
    have h0 : v 0 = 0 := by funext k; simp [v]
    simpa only [h0] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin, hv.eventually (insertComplex_mem b i hz)]
    with ε hε hin
  have hmem : v ε ∈ SCV.TubeDomain (edgeCone b) := by
    simpa only [v, Pi.zero_apply, Complex.ofReal_zero, zero_add] using
      realPlusIEpsEta_mem_tubeDomain _ (cone_edgeCone b) 0 η hη ε hε
  intro x
  have he : (fun k => (x k : ℂ) + (ε : ℂ) * (η k : ℂ) * Complex.I) =
      v ε + SCV.realEmbed x := by
    funext k
    exact add_comm _ _
  rw [he, insertComplex_add_real_iff]
  exact hin hmem

private def rayInsert (b : Bool) (i : Fin n) (z : Position n) (η : Point 2)
    (ε : ℝ) (x : Point 2) : Position (n+1) :=
  insertComplex b i z (fun k => (x k : ℂ) + (ε : ℂ) * (η k : ℂ) * Complex.I)

private def rayDirection (b : Bool) (i : Fin n) (z : Position n) (η : Point 2)
    (δ : ℝ) : Momentum (n+1) :=
  fun a => (flattenCLEquiv (n+1) 3 (rayInsert b i z η δ 0) a).im

private theorem entry_ray (b : Bool) (i : Fin n) (z : Position n)
    (η : Point 2) (δ t : ℝ) (x : Point 2) (k : Fin (n+1)) (a : Fin 3) :
    rayInsert b i z η (δ*t) x k a =
      insertComplex b i (lower z t) (fun j => (x j : ℂ)) k a +
        (t : ℂ) * ((rayInsert b i z η δ 0 k a).im : ℂ) * Complex.I := by
  cases k using Fin.succAboveCases (slot b i) with
  | x =>
    simp [rayInsert, insertComplex, lower]
    ring
  | p k =>
    simp only [rayInsert, insertComplex, Fin.insertNth_apply_succAbove, lower, sub_add_cancel]

private theorem phase_ray (b : Bool) (i : Fin n) (z : Position n)
    (η : Point 2) (δ t : ℝ) (x : Point 2) (p : Momentum (n+1)) :
    Complex.I * (∑ a, flattenCLEquiv (n+1) 3 (rayInsert b i z η (δ*t) x) a * (p a : ℂ)) =
      -(t : ℂ) * (etaPairingCLM (rayDirection b i z η δ) p : ℂ) +
        Complex.I * (∑ a, flattenCLEquiv (n+1) 3
          (insertComplex b i (lower z t) (fun j => (x j : ℂ))) a * (p a : ℂ)) := by
  simp only [etaPairingCLM_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [flattenCLEquiv_apply, rayDirection]
  rw [entry_ray]
  ring_nf
  simp [Complex.I_sq, sub_eq_add_neg]

private theorem integral_packet_ray {b : Bool} {i : Fin n} {z : Position n}
    {η : Point 2} {δ t : ℝ}
    (hz : lower z t ∈ forwardTube 2 n)
    (hw : ∀ x, rayInsert b i z η (δ*t) x ∈ forwardTube 2 (n+1))
    {p : Momentum (n+1)} (hp : p ∈ section43WightmanSpectralRegion 2 (n+1))
    (g : SchwartzMap (Point 2) ℂ) :
    (∫ x, packet (rayInsert b i z η (δ*t) x) p * g x) =
      Complex.exp (-(t : ℂ) * (etaPairingCLM (rayDirection b i z η δ) p : ℂ)) *
        liftTest b i g (packet (lower z t)) p := by
  rw [liftTest_apply, ← physicsFourierFlatCLM_integral, ← integral_const_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [packet_apply (hw x) hp.1, packet_apply hz (merge_spectrum b i hp).1, phase_ray,
    Complex.exp_add, insertComplex, pair_insert, mul_add Complex.I, Complex.exp_add,
    mul_assoc, mul_assoc]

variable {D : Test 2 (n+1) →L[ℂ] ℂ}

/-- Every interior direction of either relative cone gives the same
compactly smeared boundary value in the untouched variables. -/
theorem relative_ray_limit
    (hD : HasFourierSupportIn (section43WightmanSpectralRegion 2 (n+1))
      (osiiCanonicalFrequencyDistribution D)) (b : Bool) (i : Fin n)
    (g : SchwartzMap (Point 2) ℂ) (hg : HasCompactSupport (⇑g))
    {z : Position n} (hz : z ∈ forwardTube 2 n) (η : Point 2) (hη : η ∈ edgeCone b) :
    Tendsto (fun ε : ℝ => ∫ x : Point 2, point D
      (insertComplex b i z (fun k => (x k : ℂ) + (ε : ℂ) * (η k : ℂ) * Complex.I)) * g x)
      (𝓝[>] 0) (𝓝 (point (relative D b i g) z)) := by
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ x, rayInsert b i z η ε x ∈ forwardTube 2 (n+1) :=
    eventually_insertComplex_ray b i hz η hη
  obtain ⟨δ, hδ, hi⟩ := (eventually_mem_nhdsWithin.and hsmall).exists
  change 0 < δ at hδ
  have hdir : rayDirection b i z η δ ∈ ForwardConeFlat 2 (n+1) := flatten_mem (hi 0)
  let T := osiiCanonicalFrequencyDistribution D
  let G := fun t => liftTest b i g (packet (lower z t))
  have hG : Tendsto G (𝓝[>] 0) (𝓝 (liftTest b i g (packet z))) :=
    ((liftTest b i g).continuous.tendsto _).comp
      ((packet_continuousAt hz).tendsto.comp (lower_tendsto z))
  obtain ⟨L, Φ, hL, hΦ, hlim⟩ := exists_damping_of_tendsto _ _ hdir G _ hG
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
  filter_upwards [self_mem_nhdsWithin, hsmall,
    ((lower_tendsto z).comp hq).eventually ((UniqueCFT.Tube.isOpen_tube n).mem_nhds hz)]
    with ε hε hw hlow
  let K := fun x => packet (rayInsert b i z η ε x)
  have hcont : Continuous (rayInsert b i z η ε) := by
    let u := fun (x : Point 2) k => (x k : ℂ) + (ε : ℂ) * (η k : ℂ) * Complex.I
    have hu : Continuous (fun x => (z, u x)) := by unfold u; fun_prop
    exact (insertComplex_diff b i).continuous.comp hu
  have hc (x : Point 2) (_ : x ∈ tsupport (⇑g)) : ContinuousAt K x :=
    (packet_continuousAt (hw x)).comp hcont.continuousAt
  obtain ⟨ψ, hψ, ht⟩ := compact_exchange T g hg K hc
  change T (Φ (ε / δ)) = ∫ x, T (K x) * g x
  refine Eq.trans ?_ ht
  apply hasFourierSupportIn_eqOn hD
  intro p hp
  rw [hΦ _ (div_pos hε hδ) p hp.1, hψ]
  have hs : δ * (ε / δ) = ε := mul_div_cancel₀ ε hδ.ne'
  have hu : ∀ x, rayInsert b i z η (δ * (ε / δ)) x ∈ forwardTube 2 (n+1) := hs.symm ▸ hw
  have hlow' : lower z (ε / δ) ∈ forwardTube 2 n := hlow
  have htest := integral_packet_ray hlow' hu hp g
  rw [hs] at htest
  exact htest.symm

#check @eventually_insertComplex_ray
#print axioms eventually_insertComplex_ray
#check @relative_ray_limit
#print axioms relative_ray_limit

end StressTensor.IsingIII.OPE.Buffered.Tube
end
