module

public import UniqueCFT.Conformal.Pressure.Budget.LocalTest
public import UniqueCFT.Geometry.Pulse.Short.LocalClear

/-! The same pressure estimate is available when the detector also
contains the two fixed arms. Only their closures at the single marked
point enter the choice of the platform. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short Pulse Set
open UniqueCFT.Modular.Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {a L x : ℝ} {i : Rails a L} {U : Set Point}

theorem LocalTest.arm (d : LocalTest G a) (hg : i.Guarded) (hx : x ∈ Ioo 0 L)
    (ho : IsOpen U) (ht : CompactTests G.net ((i.lower ∪ tails a L) ∪ U))
    (hi : U ⊆ region i.g) (hc : IsCompact (closure U))
    (hs : ∀ q ∈ closure U, spacelike q (0,x,i.g x)) :
    LocalRoom G (G.net.alg ((i.lower ∪ tails a L) ∪ U)) i.g x := by
  obtain ⟨ρ,s,p,hsep,hsub⟩ := guarded_platform_near hg hx ho hi hc hs
  refine d p _ ((i.open_lower.union (open_tails _ _)).union ho) ht ?_
    (fun f hf _ hu hm => union_subset (p.inside hu hm) (hsub f hf.nonneg hu hm))
  rw [image_union]
  refine union_subset (outside_platform p) ?_
  have hw := W_pos p.room.width
  have hd : W ρ ≤ ρ := by
    have ht := (depth_width p.room.constant).trans (width_one p.room.constant)
    have he := mul_le_of_le_one_left p.room.width.le ht
    rw [← W_depth] at he
    linarith only [he,hw]
  intro q hq z hz he
  rw [Short.box_closed hw] at he
  exact mem_shadow.mp hz (hsep _ hq _ (he.1.trans hd) ⟨he.2.1,he.2.2.trans hd⟩)

end UniqueCFT.Entropy.Pressure.Budget
end
