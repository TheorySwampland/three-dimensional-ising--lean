module

public import StressTensor.Experiment.Cover.Move
public import StressTensor.Experiment.Sum
public import StressTensor.Experiment.Readout

/-! The partition is chosen once, before the cutoff parameters. Hence
the sum of the local limits is one common limit for every allowed pair
of cutoff parameters, with the original order of the two mesh filters. -/

@[expose] public section
noncomputable section
namespace StressTensor.Experiment.Cover

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {m n : ℕ} {f : Fin m → RealTest} {H : Point 2 → Tensor}
    {ν : CriticalState} {z : ℝ → NormalizationFactor}

theorem sweep_sum (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (hf : IsCompactFamily f) (F : Fin n → Point 2 → Tensor)
    (hF : ∀ i, IsTensorTest (F i)) (b ω : ℝ) :
    ∀ᶠ q in Ward.scales,
      sweep ν z (∑ i, F i) f b ω q = ∑ i, sweep ν z (F i) f b ω q := by
  refine eventually_curry_iff.mpr (Eventually.of_forall fun h => ?_)
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact raw_sum ν z hf (Contact.coarseSide h a⁻¹) (b * Contact.coarseCutoff ω h) ha F hF

theorem limit_of_patch (hf : IsCompactFamily f) (hH : IsTensorTest H) (hs : Separated H f)
    (hp : ∀ P : Patch f, ∃ L : ℝ, ∀ b ω : ℝ, 0 < b → 0 < ω → ω < 1 →
      Tendsto (sweep ν z P.test f b ω) Ward.scales (𝓝 L)) :
    ∃ L : ℝ, ∀ b ω : ℝ, 0 < b → 0 < ω → ω < 1 →
      Tendsto (sweep ν z H f b ω) Ward.scales (𝓝 L) := by
  obtain ⟨n,g,he⟩ := split hH hs
  choose L hL using fun i => hp (g i)
  refine ⟨∑ i, L i,fun b ω hb hω hω' => ?_⟩
  have ht := tendsto_finsetSum Finset.univ fun i _ => hL i b ω hb hω hω'
  rw [he]
  exact ht.congr' ((sweep_sum ν z hf (fun i => (g i).test) (fun i => (g i).valid) b ω).mono
    fun _ h => h.symm)

theorem reading_of_patch (hf : IsCompactFamily f) (hH : IsTensorTest H)
    (hs : Separated H f)
    (hp : ∀ P : Patch f, ∃ L : ℝ, ∀ b ω : ℝ, 0 < b → 0 < ω → ω < 1 →
      Tendsto (sweep ν z P.test f b ω) Ward.scales (𝓝 L)) :
    ∀ b ω : ℝ, 0 < b → 0 < ω → ω < 1 →
      Tendsto (sweep ν z (Ward.project H) f b ω) Ward.scales (𝓝 (reading ν z m H f)) := by
  have he : Separated (Ward.project H) f := fun x hx => hs x (project_support H hx)
  obtain ⟨L,hL⟩ := limit_of_patch hf (Ward.project_test hH) he hp
  have hn : NeBot Ward.scales := by
    refine ⟨fun hu => ?_⟩
    have h : ∀ᶠ _ in Ward.scales, False := by rw [hu]; simp
    obtain ⟨_,h'⟩ := (eventually_curry_iff.mp h).exists
    obtain ⟨_,h''⟩ := h'.exists
    exact h''
  rw [reading,(hL 1 (1/2) one_pos (by norm_num) (by norm_num)).limUnder_eq]
  exact hL

end StressTensor.Experiment.Cover
end
