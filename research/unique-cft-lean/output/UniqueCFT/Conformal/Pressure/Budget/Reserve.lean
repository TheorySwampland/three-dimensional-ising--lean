module

public import UniqueCFT.Conformal.Pressure.Opening.Result
public import UniqueCFT.Geometry.Pulse.Short.Rest
public import UniqueCFT.Entropy.Pulse.Reserve

/-! The part of a remote cut outside the fixed opening admits interior
tests. Its commutant contains the exterior of the full cut, while an
unbounded sequence of points of the section supplies a reserve for
each compact test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short Pulse PulseWord.Algebra Set
open UniqueCFT.Modular.Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {w : ℝ} {g : Profile}

theorem remote_test
    (hct : ∀ {V : Set Point}, IsOpen V → ∀ σ : Slice,
      (∀ p ∈ V, ∀ q ∈ σ.graph, ¬spacelike p q → q ∈ V) → Nonempty (CompactTests G.net V))
    (hg : Remote w g) :
    (spatialGain G.vacuum).test (G.net.alg (leftover w g)) := by
  obtain ⟨σ,hs⟩ := hg.rest_on_section
  obtain ⟨C⟩ := hct (leftover_open w g) σ hs
  obtain ⟨M,hM⟩ := hg.bounded
  have ha : Allowed g := Allowed.bounded (k := -M) (M := M) (fun x => abs_le.mp (hM x))
  exact C.test G.locality G.cyclic (leftover_open w g)
    (PulseWord.Algebra.Cyclic.mono (P := (G.net.cut g).commutant) (G.standardCut ha).2
      (anti (G.net.mono inter_subset_left))) hg.reserve.spare

theorem commutant_opposite {K : Kinematics G} (D : CutData K.system)
    (hc : Continuous g) (hs : Subquadratic g) :
    (oppositeCut G.net g).commutant = G.net.cut g := by
  have hd : (G.net.cut g).commutant = oppositeCut G.net g := D.dual hc hs
  rw [← hd, VonNeumannAlgebra.commutant_commutant]

end UniqueCFT.Entropy.Pressure.Budget
end
