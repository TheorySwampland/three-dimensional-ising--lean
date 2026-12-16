module

public import UniqueCFT.Model.Loop.Arm
public import UniqueCFT.Model.Loop.AxialDual
public import UniqueCFT.Lattice.Curve.RegularScale

/-! A single subsequence of a fixed magnetic limit supplies allowed
contact radii arbitrarily close to zero. The same subsequence is
used for every member of every finite cover. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep.Inner.Saturation GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Filter MeasureTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R}

theorem frequent_subsequence (h : FixedArmLimit hμ hR α t) (hα : 0 < α) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ᶠ r : ℝ in 𝓝[>] 0,
      AtRadius ν (t ∘ φ) (GNS.unitContact hμ hR) r := by
  obtain ⟨φ,hφ,hg⟩ := h.extract hα
  refine ⟨φ,hφ,?_⟩
  intro hn
  obtain ⟨b,hb,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  have hh : (volume : Measure ℝ) (Ioo 0 b) ≠ 0 :=
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hb)).ne'
  have : NeZero ((volume : Measure ℝ).restrict (Ioo 0 b)) :=
    ⟨mt Measure.restrict_eq_zero.mp hh⟩
  obtain ⟨x,hx,hg'⟩ := ((ae_restrict_mem measurableSet_Ioo).and
    (ae_restrict_of_ae_restrict_of_subset (show Ioo 0 b ⊆ Ioi 0 from Ioo_subset_Ioi_self) hg)).exists
  exact he hx hg'

end UniqueCFT.FixedArmLimit
end
