module

public import UniqueCFT.Model.OrbitFixed
public import UniqueCFT.Model.Reduction
public import UniqueCFT.Limit.OrbitDense
public import UniqueCFT.Selection.PotentialEquality

/-! Selection by a family of real potentials on the logarithmic mesh.
Only states approached with vanishing potential derivatives have to be
fixed under changes of resolution. The passage from a full limit to the
unique conformal theory is independent of this selection argument. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Selection
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest}
    {M : ℕ → ℝ → ℝ} {T L : ℕ → ℕ} {e : ℕ → ℝ} {c : LawProfile → ℝ}

/-- The state has to be fixed for two measurements of resolution. The
condition is imposed only on actual limiting laws in the given set. -/
def FixedOn (p : NormalizationTest) (G : Set LawProfile) : Prop :=
  ∀ μ : FieldLaw, lawProfile μ ∈ G →
    transportLaw p μ 2 (by norm_num) = μ ∧ transportLaw p μ 3 (by norm_num) = μ

/-- Two dilation factors force stability even under a bounded sequence
of positive or negative shifts of logarithmic time. -/
theorem FixedOn.stable {G : Set LawProfile} (hf : FixedOn p G)
    (hg : G ⊆ clusterSet (magneticOrbit ν p)) : StableOn (magneticOrbit ν p) G := by
  apply magneticOrbit_stableOn
  intro x hx
  obtain ⟨a, μ, ht, rfl⟩ := mem_clusterSet_magneticOrbit_iff.mp (hg hx)
  have hu := (fixed_iff_two_three (ν := ν) ht).mpr (hf μ hx)
  obtain ⟨Δ, hs⟩ := (fixed_iff_scale_covariant (ν := ν) ht).mp hu
  exact ⟨μ, Δ, rfl, hs⟩

/-- Lyapunov selection on the actual critical orbit. The scale fixedness,
local rigidity and agreement of potential values
along two quiet sequences are independent inputs. No starting limit is specified. -/
theorem full_limit_of_endpoint_difference
    (hc : PotentialControl M T L e)
    (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    (hf : FixedOn p (equalitySet (magneticOrbit ν p) M T))
    (hl : LocalRigidity (magneticOrbit ν p) (equalitySet (magneticOrbit ν p) M T))
    (hv : EndpointDifference (magneticOrbit ν p) M T L) :
    ∃ μ : FieldLaw, IsFullScalingLimit ν p μ ∧
      lawProfile μ ∈ equalitySet (magneticOrbit ν p) M T := by
  have hs := hf.stable (ν := ν) equalitySet_subset_clusterSet
  obtain ⟨x, hx, hlim⟩ := hc.tendsto_of_differences (magneticOrbit_compactTail ν p) hb hs hl hv
  obtain ⟨a, μ, _, rfl⟩ := mem_clusterSet_magneticOrbit_iff.mp (equalitySet_subset_clusterSet hx)
  exact ⟨μ, isFullScalingLimit_iff_magneticOrbit.mpr hlim, hx⟩

/-- Lyapunov selection on the actual critical orbit. The scale fixedness,
the local comparison of endpoints and the value of the potential at a
quiet observation are independent inputs. No starting limit is specified. -/
theorem full_limit_of_potential
    (hc : PotentialControl M T L e)
    (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    (hf : FixedOn p (equalitySet (magneticOrbit ν p) M T))
    (hl : LocalRigidity (magneticOrbit ν p) (equalitySet (magneticOrbit ν p) M T))
    (hv : EndpointValue (magneticOrbit ν p) M T L c) :
    ∃ μ : FieldLaw, IsFullScalingLimit ν p μ ∧
      lawProfile μ ∈ equalitySet (magneticOrbit ν p) M T := by
  exact full_limit_of_endpoint_difference hc hb hf hl hv.identifies.difference

end UniqueCFT
end
