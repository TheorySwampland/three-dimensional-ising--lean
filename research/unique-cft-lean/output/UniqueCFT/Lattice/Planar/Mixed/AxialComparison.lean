module

public import UniqueCFT.Lattice.Planar.Mixed.Fresh
public import UniqueCFT.Lattice.Curve.AxialTube
public import UniqueCFT.Lattice.Curve.Inversion
public import UniqueCFT.Lattice.Curve.Decomposition
import Mathlib.Tactic.Linarith

/-! A comparison chart consists of one axial tube and an inversion
whose pole is strictly outside it. The probe is the complete target
side in a small ball, allowing all smaller additions at that point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.PlanePartition

open Set Narrow Metric Geometry.Kelvin Sweep

def AxialComparison (allowed : ℝ → Prop) (U W V : Set ℂ) (q e : ℂ) (l κ ρ : ℝ) : Prop :=
  ∃ r d s w : ℝ, 0 < r ∧ r ≤ l ∧ 0 < d ∧ d ≤ r ∧ d < κ*(r/2) ∧ ρ ≤ d ∧ 2*r < s ∧
    let G := axialTube q e r d
    let p := q - s • e
    Curve.Bridge allowed w (punctured p (W ∩ G)) (punctured p (U ∩ G))
      (punctured p (V ∩ ball q ρ)) (punctured p (closure G)ᶜ)

variable {U W V : Set ℂ} {q e : ℂ} {l κ ρ : ℝ} {c : Cutoff} {allowed : ℝ → Prop}

theorem AxialComparison.support (ha : AxialComparison allowed U W V q e l κ ρ) : ρ ≤ l := by
  obtain ⟨_,_,_,_,_,hr,_,hd,_,hρ,_⟩ := ha
  exact (hρ.trans hd).trans hr

theorem AxialComparison.fresh (ha : AxialComparison allowed U W V q e (l/8) κ ρ)
    (h : PlanePartition U W V) (hn : U.Nonempty) (he : ‖e‖ = 1)
    (hz : ∀ z ∈ ball q l, c.val z = 0) (t : ℝ) :
    AxialComparison allowed (grow U V (c.width t)) W (rest U V (c.width t)) q e (l/8) κ ρ := by
  obtain ⟨r,d,s,w,hr,hl,hd,hd',hk,hρ,hs,ht⟩ := ha
  refine ⟨r,d,s,w,hr,hl,hd,hd',hk,hρ,hs,?_⟩
  have hi : axialTube q e r d ⊆ ball q l :=
    (axialTube.subset he).trans (ball_subset_ball (by linarith only [hd',hl,hr]))
  have hj : ball q ρ ⊆ ball q l := ball_subset_ball (by linarith only [hρ,hd',hl,hr])
  dsimp only
  rw [Cutoff.grow_agrees hz hi,Cutoff.rest_agrees h hn hz hj]
  exact ht

end UniqueCFT.Entropy.Planar.PlanePartition
end
