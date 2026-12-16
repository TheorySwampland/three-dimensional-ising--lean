module

public import UniqueCFT.Lattice.Loop.ContactRefinedRegion
public import UniqueCFT.Lattice.Loop.ContactTightGate

/-!
The regular decomposition at the angular cut, retaining only the
shortened concave wings. Each gate passed to the algebraic recovery
is the explicit gate for the indicated domain.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Board

open Set Curve Narrow

variable (p : Board) {allowed : ℝ → Prop}
    {admit : Gate → Set ℂ → Set ℂ → Set ℂ → Prop} {r : ℝ}

theorem refined_regular (s : Reverse.Size p.L p.ρ r) (ha : allowed p.ρ) (hb : allowed r)
    (he : CurveCover (frontier p.E)) (hu : CurveCover (frontier p.U))
    (hv : CurveCover (frontier p.V))
    (h₁ : admit p.tightRail.gate p.E p.U p.V)
    (h₂ : ∀ o, p.active o → admit (s.tightGate p.m o) (closure (tightWhole p.m p.L p.ρ o))ᶜ
      (tightPiece p.m p.L p.ρ o false) (tightPiece p.m p.L p.ρ o true)) :
    RegularBridge allowed admit p.E p.U p.V := by
  refine .split p.tightRail.gate p.tight_valid.cuts p.tight_valid.opens p.seam
    (p.refined_regions he hu hv) h₁ ?_
  intro k hk
  change RegularBridge allowed admit (p.base k) (p.refined false k) (p.refined true k)
  unfold base refined
  split
  · exact tight_regular s hb _ (h₂ _ (p.active_ray hk))
  exact outer_regular p.pos ha

end UniqueCFT.Entropy.Sweep.ArcLoop.Board
end
