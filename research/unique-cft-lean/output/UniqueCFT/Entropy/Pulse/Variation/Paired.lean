module

public import UniqueCFT.Entropy.Pulse.Variation.Window
public import UniqueCFT.Entropy.Pulse.Variation.Split

/-! A single choice of rectangular opening width works in both
placements. The common rise and the two different background profiles
are the ones in the physical charts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge PulseWord Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R h τ k : ℝ}

def Paired (N : Net H) (Ω : H) (s : Speed R h τ k) : Prop :=
  ∀ {l p q r l' r' : Path} {he : Path.endpoint p = Path.endpoint q}
    {hw : Path.Straight (l++p++r)} {hw' : Path.Straight (l'++p++r')}
    {m n : Index s p q} {i : Bool} {x c w t : ℝ},
    m ≤ n → m.val (!i) = n.val (!i) →
    Chart he hw m n i x c w t → Chart he hw' m n i x c w t →
    ∃ w' ∈ Ioo w (2*w),
      Sliced N Ω w' (skyline s l p r m.val i x c t) (rise m.val n.val i x t)
        (view p m.val R h τ k i x c t) (view p n.val R h τ k i x c t)
        (screen he hw m i x c t) ∧
      Sliced N Ω w' (skyline s l' p r' m.val i x c t) (rise m.val n.val i x t)
        (view p m.val R h τ k i x c t) (view p n.val R h τ k i x c t)
        (screen he hw' m i x c t)

end UniqueCFT.Entropy.Pulse.Variation
end
