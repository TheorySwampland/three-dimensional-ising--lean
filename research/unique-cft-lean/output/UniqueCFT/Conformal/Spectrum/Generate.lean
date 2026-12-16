module

public import UniqueCFT.Conformal.Spectrum.Essential
public import UniqueCFT.Conformal.Spectrum.LocalCover
public import UniqueCFT.Conformal.Diamond.NullFrame

/-! Local generation for the magnetic net. Essential self-adjointness
allows the closed-graph commutant to be tested weakly on words, where
a finite partition of a test gives the required additivity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Edge

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open UniqueCFT.Geometry
open scoped InnerProductSpace

variable {R : WightmanFamily 2} {O : Set (Point 2)} {M : VonNeumannAlgebra (space R)}

theorem weak_sum {ι : Type*} [Fintype ι] {B : space R →L[ℂ] space R}
    {g : ι → RealTest} (hg : ∀ i, Weak R (g i) B) : Weak R (∑ i, g i) B := by
  intro u v
  rw [← insertion_apply, ← insertion_apply R v, map_sum, map_sum, map_sum, inner_sum, sum_inner]
  exact Finset.sum_congr rfl fun i _ => hg i u v

theorem localAlg_generate (he : EssentialFields R)
    (h : ∀ x ∈ O, ∃ V, IsOpen V ∧ x ∈ V ∧ localAlg R V ≤ M) : localAlg R O ≤ M := by
  choose V ho hm ha using fun x : ↥O => h x x.property
  apply localAlg_le he
  intro B hB f hf
  obtain ⟨s,g,rfl,hg⟩ := split_test hf.1 hf.2 V ho hm
  apply weak_sum
  intro i
  have hb : B ∈ (localAlg R (V i.val)).commutant :=
    Entropy.PulseWord.Algebra.anti (ha i.val) hB
  exact move_letter R hb (hg i)

def net (R : WightmanFamily 2) (he : EssentialFields R) : Wedge.Net (space R) where
  alg O := localAlg R (Diamond.nullFrame ⁻¹' O)
  mono := fun _ _ h => localAlg_mono R (Set.preimage_mono h)
  generate := by
    intro S M _ h
    apply localAlg_generate he
    intro x hx
    obtain ⟨T,ho,hm,ha⟩ := h (Diamond.nullFrame x) hx
    exact ⟨Diamond.nullFrame ⁻¹' T,ho.preimage Diamond.nullFrame.continuous,hm,ha⟩

theorem net_alg (R : WightmanFamily 2) (he : EssentialFields R) (O : Set Wedge.Point) :
    (net R he).alg O = localAlg R (Diamond.nullFrame ⁻¹' O) := rfl

end UniqueCFT.GNS.Spectrum.Edge
end
