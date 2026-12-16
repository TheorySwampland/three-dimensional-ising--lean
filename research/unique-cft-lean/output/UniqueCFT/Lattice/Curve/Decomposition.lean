module

public import UniqueCFT.Entropy.Curve.Frame
public import UniqueCFT.Entropy.Curve.Gate
public import UniqueCFT.Lattice.Narrow.Family
import Mathlib.Tactic.Positivity

/-! A finite geometric decomposition of a conditional information
into disk contacts. Reversal uses the full unmeasured exterior in
finite volume. Null seams permit the use of open exteriors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set Metric

def Gate.price (g : Gate) (w : ℝ) : ℝ :=
  (14+g.count)*(1+(g.R + 2000*g.δ)/g.δ)^2 + g.count*w

theorem Gate.price_nonneg (g : Gate) {w : ℝ} (hw : 0 ≤ w) : 0 ≤ g.price w := by
  unfold price
  positivity

inductive Bridge (allowed : ℝ → Prop) : ℝ → Set ℂ → Set ℂ → Set ℂ → Set ℂ → Prop
  | terminal {B U V : Set ℂ} (θ : Circle) (d : ℂ) {r : ℝ} (hr : 0 < r) (ha : allowed r)
      (base : B = frame θ d ⁻¹' ball 0 r)
      (left : U ⊆ frame θ d ⁻¹' leftArm r (3*r))
      (right : V ⊆ frame θ d ⁻¹' rightArm r (3*r)) :
      Bridge allowed 1 ∅ B U V
  | swap {w : ℝ} {P B U V : Set ℂ} (h : Bridge allowed w P B V U) :
      Bridge allowed w P B U V
  | turn {w : ℝ} {B U V D : Set ℂ} (left : Disjoint U B) (right : Disjoint V B)
      (gap : Disjoint U V) (outside : D ⊆ (U ∪ B ∪ V)ᶜ)
      (seam : Narrow.CurveCover ((U ∪ B ∪ V)ᶜ \ D)) (h : Bridge allowed w ∅ D U V) :
      Bridge allowed w ∅ B U V
  | split {w : ℝ} {P B U V : Set ℂ} (g : Gate) (k : g.Cuts P) (h : g.Opens P B U V)
      (seam : Narrow.CurveCover g.seam)
      (child : ∀ i < g.count, Bridge allowed w ∅ (g.base i) (g.piece false i) (g.piece true i)) :
      Bridge allowed (g.price w) P B U V
  | weaken {w v : ℝ} {P B U V : Set ℂ} (h : Bridge allowed w P B U V) (hw : w ≤ v) :
      Bridge allowed v P B U V

theorem Bridge.reverse {allowed : ℝ → Prop} {w : ℝ} {B U V : Set ℂ}
    (left : Disjoint U B) (right : Disjoint V B) (gap : Disjoint U V)
    (seam : Narrow.CurveCover (frontier (U ∪ B ∪ V)))
    (h : Bridge allowed w ∅ (closure (U ∪ B ∪ V))ᶜ U V) :
    Bridge allowed w ∅ B U V := by
  refine .turn left right gap (compl_subset_compl.mpr subset_closure) (seam.mono ?_) h
  intro z hz
  exact ⟨by_contra hz.2,fun hi => hz.1 (interior_subset hi)⟩

end UniqueCFT.Entropy.Sweep.Curve
end
