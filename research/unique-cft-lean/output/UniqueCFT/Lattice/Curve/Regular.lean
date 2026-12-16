module

public import UniqueCFT.Lattice.Curve.Decomposition
public import UniqueCFT.Lattice.Curve.Region

/-! Decomposition with geometric control at every intermediate cut.
The extra condition on each splitting step can be supplied after the
geometry has fixed all the windows. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set Metric

inductive RegularBridge (allowed : ℝ → Prop) (admit : Gate → Set ℂ → Set ℂ → Set ℂ → Prop) :
    Set ℂ → Set ℂ → Set ℂ → Prop
  | terminal {B U V : Set ℂ} (θ : Circle) (d : ℂ) {r : ℝ} (hr : 0 < r) (ha : allowed r)
      (base : B = frame θ d ⁻¹' ball 0 r)
      (left : U ⊆ frame θ d ⁻¹' leftArm r (3*r))
      (right : V ⊆ frame θ d ⁻¹' rightArm r (3*r)) :
      RegularBridge allowed admit B U V
  | swap {B U V : Set ℂ} (h : RegularBridge allowed admit B V U) :
      RegularBridge allowed admit B U V
  | turn {B U V : Set ℂ} (left : Disjoint U B) (right : Disjoint V B) (gap : Disjoint U V)
      (seam : Narrow.CurveCover (frontier (U ∪ B ∪ V)))
      (h : RegularBridge allowed admit (closure (U ∪ B ∪ V))ᶜ U V) :
      RegularBridge allowed admit B U V
  | split {B U V : Set ℂ} (g : Gate) (k : g.Cuts ∅) (h : g.Opens ∅ B U V)
      (seam : Narrow.CurveCover g.seam) (hopen : g.Regions) (ha : admit g B U V)
      (child : ∀ i < g.count, RegularBridge allowed admit (g.base i) (g.piece false i)
        (g.piece true i)) :
      RegularBridge allowed admit B U V

theorem RegularBridge.mono {allowed admissible : ℝ → Prop}
    {admit accept : Gate → Set ℂ → Set ℂ → Set ℂ → Prop} {B U V : Set ℂ}
    (h : RegularBridge allowed admit B U V)
    (hr : ∀ r, allowed r → admissible r)
    (hg : ∀ g B U V, admit g B U V → accept g B U V) :
    RegularBridge admissible accept B U V := by
  induction h with
  | terminal θ d hp ha hb hl hq => exact .terminal θ d hp (hr _ ha) hb hl hq
  | swap _ ih => exact .swap ih
  | turn hl hr hg hs _ ih => exact .turn hl hr hg hs ih
  | split g k h hs ho ha _ ih => exact .split g k h hs ho (hg _ _ _ _ ha) ih

end UniqueCFT.Entropy.Sweep.Curve
end
