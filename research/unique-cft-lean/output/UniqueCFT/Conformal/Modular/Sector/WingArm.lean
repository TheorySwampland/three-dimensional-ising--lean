module

public import UniqueCFT.Conformal.Modular.Sector.Arm
public import UniqueCFT.Entropy.Sector.Wing

/-! One pair of swept wings supplies a common exterior and interior
for every intermediate angular profile, including the two one-sided
openings and the unmodified disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Sector

open Geometry.Wedge Geometry.Pulse Geometry.Sector Geometry.Sector.Wing
open Entropy.Pulse Entropy.PulseWord.Algebra UniqueCFT.Modular.Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {R L k : ℝ} {F J : Profile} {f : Slice}

theorem armPair_of_wings (hp : Propagates G.net) (hf : Fits 1 1 0 F)
    (hk : |k| * R < 1) (hg : f.graph ∩ domain R F ⊆ patch R k F)
    (ha : ∀ i, wing R k F i ⊆ constantArm R L k i)
    (hm : ∀ i, Approximable (armAlg G.net R f F i)) :
    ArmPair G R L k (armAlg G.net R f F true) (armAlg G.net R f F false) :=
  ⟨hk, arm_subset hp hf hg true (ha true), arm_subset hp hf hg false (ha false),
    hm true, hm false⟩

theorem body_anti (N : Net H) (R : ℝ) (f : Slice) (hle : F ≤ J) :
    body N R f J ≤ body N R f F := by
  have hi (i : Bool) : armAlg N R f J i ≤ armAlg N R f F i :=
    N.mono (dev_mono f (fun _ h => ⟨domain_anti R hle h.1,h.2⟩))
  exact join_mono (join_mono le_rfl (hi true)) (hi false)

theorem ArmPair.standard_body
    (h : ArmPair G R L k (armAlg G.net R f F true) (armAlg G.net R f F false))
    (hR : 0 < R) (hL : 0 ≤ L) (hle : F ≤ J) :
    StandardAt (body G.net R f J) G.vacuum := by
  refine ⟨Cyclic.mono (G.cyclic _ (isOpen_disk _) (disk_nonempty hR)) (disk_le _ _ _ _), ?_⟩
  exact Cyclic.mono (G.cyclic _ (reserve_open _ _) (reserve_nonempty hR L))
    ((h.outside hR hL).trans (anti (body_anti _ _ _ hle)))

end UniqueCFT.Modular.Sector
end
