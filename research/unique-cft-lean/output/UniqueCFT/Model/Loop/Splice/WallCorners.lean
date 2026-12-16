module

public import UniqueCFT.Model.Loop.StateMark
public import UniqueCFT.Model.Loop.Regular
public import UniqueCFT.Lattice.Loop.Splice.Series
import Mathlib.Tactic.Linarith

/-! Four corners of the two enlarged quantum regions. The sets are
only required to grow after filling the rectifiable seams. Both wings
and their union use the same scale parameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse GNS.Spectrum
open Geometry.Collar.Band (levels)
open Set Metric Narrow
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α l r b L c : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {f : ℝ → ℝ} {g : Anchor.Bend}

theorem FixedArmLimit.countable_filled (h : FixedArmLimit hμ hR α t) (hlr : l < r)
    (hf : ∀ x ∈ Icc l r, 0 < f x) (A : ∀ x, x ∈ Icc l r → Set ℂ)
    (ha : ∀ x hx, Region (A x hx))
    (hm : ∀ x hx y hy, x < y → ∀ z ∈ closure (A x hx),
      (f x / f y) • z ∈ interior (closure (A y hy))) :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ x, ∀ hx : x ∈ Ioo l r, x ∉ Z →
      Exact (planeNet (completedGround hμ hR).net) (A x (Ioo_subset_Icc_self hx)) := by
  classical
  obtain ⟨_,hs⟩ := h.scale
  let B (x : ℝ) := if hx : x ∈ Icc l r then A x hx else ∅
  have he x (hx : x ∈ Icc l r) : B x = A x hx := dite_eq_left hx
  have h₁ (x : ℝ) (hx : x ∈ Icc l r) : Region (B x) := by rw [he x hx]; exact ha x hx
  have h₂ (x : ℝ) (hx : x ∈ Icc l r) (y : ℝ) (hy : y ∈ Icc l r) (hxy : x < y) :
      ∀ z ∈ closure (B x), (f x / f y) • z ∈ interior (closure (B y)) := by
    rw [he x hx,he y hy]
    exact hm x hx y hy hxy
  refine ⟨_,GNS.countable_surface hμ hR hs hlr hf h₁ h₂ Region.empty,?_⟩
  intro x hx hn
  have hh := not_not.mp (fun he => hn ⟨hx,he⟩)
  rw [he x (Ioo_subset_Icc_self hx),preimage_empty,empty_sdiff,MixedExact,union_empty,
    GNS.join_diagonal_empty,GNS.join_diagonal_empty] at hh
  exact hh

namespace Entropy.Sweep.Splice.Series

variable (q : Series g r b L c)

def corner (ρ : ℝ) (hρ : ρ ∈ levels c) (i : Bool) :=
  ball 0 r ∪ (if i then (q.wall ρ hρ).V else (q.wall ρ hρ).U)

def total (ρ : ℝ) (hρ : ρ ∈ levels c) :=
  ball 0 r ∪ (q.wall ρ hρ).U ∪ (q.wall ρ hρ).V

theorem disk_region (r : ℝ) : Region (ball 0 r) :=
  ⟨isOpen_ball,isBounded_ball,(CurveCover.sphere 0 r).mono frontier_ball_subset_sphere⟩

theorem corner_region (ρ : ℝ) (hρ : ρ ∈ levels c) (i : Bool) : Region (q.corner ρ hρ i) := by
  let w := q.wall ρ hρ
  cases i
  · exact (disk_region r).union ⟨w.windows.left,w.windows.left_bound,w.left_curve⟩
  · exact (disk_region r).union ⟨w.windows.right,w.windows.right_bound,w.right_curve⟩

theorem total_region (ρ : ℝ) (hρ : ρ ∈ levels c) : Region (q.total ρ hρ) :=
  (q.corner_region ρ hρ false).union ⟨(q.wall ρ hρ).windows.right,
    (q.wall ρ hρ).windows.right_bound,(q.wall ρ hρ).right_curve⟩

theorem grow_total (ρ : ℝ) (hρ : ρ ∈ levels c) (σ : ℝ) (hσ : σ ∈ levels c) (hlt : ρ < σ)
    (z : ℂ) (hz : z ∈ closure (q.total ρ hρ)) :
    ((r+ρ)/(r+σ)) • z ∈ interior (closure (q.total σ hσ)) := by
  rw [total,closure_union] at hz
  rcases hz with hz|hz
  · exact interior_mono (closure_mono subset_union_left) (q.grow ρ hρ σ hσ hlt false z hz)
  exact interior_mono (closure_mono (union_subset_union subset_union_left Subset.rfl))
    (q.grow ρ hρ σ hσ hlt true z (closure_mono subset_union_right hz))

theorem corners (h : FixedArmLimit hμ hR α t) :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ ρ, ∀ hρ : ρ ∈ Ioo c ((1+1/128)*c), ρ ∉ Z →
      ExactUnions (planeNet (completedGround hμ hR).net) (ball 0 r)
        (q.wall ρ (Ioo_subset_Icc_self hρ)).U (q.wall ρ (Ioo_subset_Icc_self hρ)).V := by
  have hl : c < (1+1/128)*c := by linarith only [q.pos]
  have hr : 0 < r := by linarith only [q.small,q.pos]
  have hf : ∀ ρ ∈ levels c, 0 < r+ρ := fun _ h => add_pos hr (q.pos.trans_le h.1)
  have hg (i : Bool) := h.countable_filled (f := fun ρ => r+ρ) hl hf
    (fun x hx => q.corner x hx i) (fun x hx => q.corner_region x hx i)
    (fun x hx y hy hxy => q.grow x hx y hy hxy i)
  obtain ⟨X,hX,h₁⟩ := hg false
  obtain ⟨Y,hY,h₂⟩ := hg true
  obtain ⟨W,hW,h₃⟩ := h.countable_filled (f := fun ρ => r+ρ) hl hf q.total q.total_region
    q.grow_total
  refine ⟨_,(hX.union hY).union hW,?_⟩
  intro ρ hρ hn
  exact ⟨h.exact_inset isOpen_ball isBounded_ball (nonempty_ball.mpr hr) (Inset.disk hr),
    h₁ ρ hρ (fun hx => hn (.inl (.inl hx))),h₂ ρ hρ (fun hy => hn (.inl (.inr hy))),
    h₃ ρ hρ (fun hw => hn (.inr hw))⟩

end Entropy.Sweep.Splice.Series
end UniqueCFT
end
