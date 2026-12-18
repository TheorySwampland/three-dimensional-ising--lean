module

public import StressTensor.Agreement.Removal

/-! Construction of the single-insertion functional from the exterior
kernel. The near-region estimate only concerns the signed error after
integration. It is never promoted to pointwise absolute domination. -/

@[expose] public section
noncomputable section
namespace StressTensor.Agreement

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {m : ℕ} {H : Point 2 → Tensor} {f : Fin m → RealTest}

/-- A fixed cutoff gives a convergent approximation to the uncut lattice
reading. The cutoff can depend on accuracy, and the mesh threshold can
depend on the cutoff. Both limiting operations are full filter limits. -/
theorem remove_cut {F : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {B : ℝ → ℝ}
    (he : ∀ ρ : ℝ, 0 < ρ → Tendsto (G ρ) (𝓝[>] 0) (𝓝 (B ρ)))
    (hn : ∀ ε : ℝ, 0 < ε → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
      |F a - G ρ a| ≤ ε) :
    Tendsto F (𝓝[>] 0) (𝓝 (limUnder (𝓝[>] 0) B)) ∧
    Tendsto B (𝓝[>] 0) (𝓝 (limUnder (𝓝[>] 0) B)) := by
  have hc : Cauchy (Filter.map F (𝓝[>] 0)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    have hq : 0 < ε / 4 := by positivity
    obtain ⟨ρ, hnear, hρ⟩ := ((hn _ hq).and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin)).exists
    have hb : ∀ᶠ a in 𝓝[>] (0 : ℝ), dist (F a) (B ρ) < ε / 2 := by
      filter_upwards [hnear, Metric.tendsto_nhds.mp (he ρ hρ) _ hq] with a hn' ht
      rw [← Real.dist_eq] at hn'
      exact (dist_triangle _ (G ρ a) _).trans_lt (by linarith only [hn', ht])
    refine ⟨Metric.ball (B ρ) (ε/2), hb, ?_⟩
    intro x hx y hy
    exact (dist_triangle_right x y (B ρ)).trans_lt
      ((add_lt_add (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hy)).trans_eq (add_halves ε))
  obtain ⟨L, hL⟩ := cauchy_map_iff_exists_tendsto.mp hc
  have hB : Tendsto B (𝓝[>] 0) (𝓝 L) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [self_mem_nhdsWithin, hn _ (half_pos hε)] with ρ hρ hnear
    rw [dist_comm, Real.dist_eq]
    exact (le_of_tendsto (hL.sub (he ρ hρ)).abs hnear).trans_lt (half_lt_self hε)
  rw [hB.limUnder_eq]
  exact ⟨hL, hB⟩

/-- The response is fixed by the kernel in the traceless contact
convention. Its value on the test class is proved to be a genuine
exterior limit in `limits`. -/
def insertion (K : MixedKernel) : StressInsertion where
  kernel := K
  smeared := fun _ H f => limUnder (𝓝[>] (0 : ℝ))
    (fun ρ => ∫ p in outside ρ, integrand K H f p)

theorem limits (he : ExteriorLimit ν z ℓ K) (hn : NearRemoval ν z ℓ)
    (hH : IsTensorTest H) (hf : IsCompactFamily f) :
    Tendsto (fun a => smearedMoment ν z ℓ a H f) (𝓝[>] 0) (𝓝 ((insertion K).smeared m H f)) ∧
    Tendsto (fun ρ => ∫ p in outside ρ, integrand K H f p)
      (𝓝[>] 0) (𝓝 ((insertion K).smeared m H f)) :=
  remove_cut (G := fun ρ a => ∫ p, cutStep ν z ℓ H f ρ a p)
    (fun ρ hρ => (he m f hf H hH ρ hρ).2) (hn m f hf H hH)

/-- A positive buffer exists whenever all magnetic factors avoid the
stress site. No magnetic-magnetic separation is needed. -/
theorem window_outside (hH : IsTensorTest H) (hf : IsCompactFamily f)
    (hs : ∀ p ∈ window H f, ∀ i, p.2 i ≠ p.1) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), window H f ⊆ outside ρ := by
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hi (i : Fin m) :
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ p ∈ window H f, ρ ≤ ‖p.2 i - p.1‖ := by
    have hc : Continuous (fun p : Position m => ‖p.2 i - p.1‖) := by fun_prop
    obtain ⟨r, hr, hb⟩ := (compact_window hH hf).exists_forall_le' hc.continuousOn
      (fun p hp => norm_sub_pos_iff.mpr (hs p hp i))
    exact (ht.eventually_le_const hr).mono fun _ h p hp => h.trans (hb p hp)
  exact (eventually_all.mpr hi).mono fun _ h p hp i => h i p hp

theorem integrand_support (K : MixedKernel) (H : Point 2 → Tensor) (f : Fin m → RealTest) :
    Function.support (integrand K H f) ⊆ window H f := by
  intro p hp
  change K 1 m ![p.1] p.2 ![H p.1] * (∏ i, f i (p.2 i)) ≠ 0 at hp
  constructor
  · refine subset_tsupport H ?_
    intro h
    exact hp (mul_eq_zero_of_left ((K 1 m ![p.1] p.2).map_coord_zero 0 h) _)
  · intro i
    exact subset_tsupport (f i) (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hp) i
      (Finset.mem_univ i))

/-- Even when magnetic tests overlap, the exterior integral is the
whole pairing if only the stress window stays away from them. -/
theorem insertion_exterior (he : ExteriorLimit ν z ℓ K)
    (hH : IsTensorTest H) (hf : IsCompactFamily f)
    (hs : ∀ p ∈ window H f, ∀ i, p.2 i ≠ p.1) :
    Integrable (integrand K H f) volume ∧
    (insertion K).smeared m H f = ∫ p, integrand K H f p := by
  have hs' : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Function.support (integrand K H f) ⊆ outside ρ :=
    (window_outside hH hf hs).mono fun _ h => (integrand_support K H f).trans h
  obtain ⟨ρ, h, hρ⟩ := (hs'.and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin)).exists
  refine ⟨(integrableOn_iff_integrable_of_support_subset h).mp (he m f hf H hH ρ hρ).1, ?_⟩
  refine Tendsto.limUnder_eq ?_
  exact tendsto_const_nhds.congr' (hs'.mono fun _ h =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hp => by_contra fun hn => hp (h hn)).symm)

theorem insertion_agrees (he : ExteriorLimit ν z ℓ K) : AgreesAtSeparation (insertion K) := by
  intro m f hf H hH hs
  exact insertion_exterior he hH hf fun p hp i =>
    (separated_iff.mp (hs p.1 hp.1 p.2 hp.2)).2.2 0 i |>.symm

/-- A single choice of the continuum functional realizes all orders,
overlapping supports and the required restriction to separated tests. -/
theorem realize (he : ExteriorLimit ν z ℓ K) (hn : NearRemoval ν z ℓ) :
    HasSmearedLimit ν z ℓ (insertion K) ∧ AgreesAtSeparation (insertion K) :=
  ⟨fun _ _ hf _ hH => (limits he hn hH hf).1, insertion_agrees he⟩

end StressTensor.Agreement
end
