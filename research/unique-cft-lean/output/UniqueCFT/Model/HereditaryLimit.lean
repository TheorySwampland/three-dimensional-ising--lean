module

public import UniqueCFT.Model.Conclusion
public import UniqueCFT.Selection.HereditaryLimit

/-! Selection on the actual magnetic orbit with relative rigidity
on every nonempty subfamily. Only the selected stable states enter
the comparison of the two limiting loop measurements. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Selection MeasureTheory
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest}
    {M : ℕ → ℝ → ℝ} {T L : ℕ → ℕ} {e : ℕ → ℝ}

theorem full_limit_of_hereditary
    (hc : PotentialControl M T L e)
    (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    (hf : FixedOn p (equalitySet (magneticOrbit ν p) M T))
    (hl : HereditaryRigidity (magneticOrbit ν p) (equalitySet (magneticOrbit ν p) M T))
    (hv : EndpointDifference (magneticOrbit ν p) M T L) :
    ∃ μ : FieldLaw, IsFullScalingLimit ν p μ ∧
      lawProfile μ ∈ equalitySet (magneticOrbit ν p) M T := by
  have hs := hf.stable (ν := ν) equalitySet_subset_clusterSet
  obtain ⟨x,hx,hlim⟩ := hc.tendsto_hereditary (magneticOrbit_compactTail ν p) hb hs hl hv
  obtain ⟨_,μ,_,rfl⟩ := mem_clusterSet_magneticOrbit_iff.mp (equalitySet_subset_clusterSet hx)
  exact ⟨μ,isFullScalingLimit_iff_magneticOrbit.mpr hlim,hx⟩

namespace AngularSelection

variable (s : AngularSelection ν) {Ω : Type*} [MeasurableSpace Ω] (Q : AngularProbe s.P Ω)

theorem hereditary_full (hf : FixedOn p (s.equality p))
    (hl : HereditaryRigidity (magneticOrbit ν p) (s.equality p))
    (he : Q.Comparison (magneticOrbit ν p) s.T s.Z) :
    ∃ μ : FieldLaw, IsFullScalingLimit ν p μ ∧ lawProfile μ ∈ s.equality p :=
  full_limit_of_hereditary s.motion.potential s.cofinal hf hl (s.loops Q he).difference

theorem hereditary_cft (hf : FixedOn p (s.equality p))
    (hl : HereditaryRigidity (magneticOrbit ν p) (s.equality p))
    (he : Q.Comparison (magneticOrbit ν p) s.T s.Z) :
    HasUniqueCFTLimit ν :=
  unique_cft_of_selected_limit (s.hereditary_full Q hf hl he)

end AngularSelection
end UniqueCFT
end
