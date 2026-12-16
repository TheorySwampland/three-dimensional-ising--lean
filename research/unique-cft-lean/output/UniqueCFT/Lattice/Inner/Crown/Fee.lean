module

public import UniqueCFT.Lattice.Inner.Crown.Disk
public import UniqueCFT.Geometry.Crown.Net
public import UniqueCFT.Entropy.Inner.Crown.Read
public import UniqueCFT.Entropy.Inner.Rectangle.Clip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same quadratic information budget works for each pair of
separated regions, including unbounded exteriors. It is uniform in the
observation frame, the finite free volume and all common records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Entropy Entropy.Partition Entropy.Sweep Entropy.Sweep.Inner.Polygon
open QFTModel.Ising3D

theorem Separated.budget {g : Layout} {P Q : Set ℂ} (h : g.Separated P Q)
    {ι : Type*} [DecidableEq ι] {U : Finset ι} {S : Finset ι → Finset ι → ℝ}
    {p : ι → ℂ} {e : ℝ} (he : 0 ≤ e) (hl : Law U S)
    (hp : Half.DiskBudget U S p e (g.δ/5)) :
    Budget U S (Rectangle.clip U p P) (Rectangle.clip U p Q)
      ((1600 * (3*e)) * (1+g.R/g.δ)^2) := by
  have hP (i) (hi : i ∈ Rectangle.clip U p P) := h _ ((Rectangle.mem_clip U p).mp hi).2
  obtain ⟨J,hc,hz,hi⟩ := g.disk_cover p (Rectangle.clip U p P) (fun i hk => (hP i hk).1)
  have hq (z) (h₁ : z ∈ J) (j) (h₂ : j ∈ Rectangle.clip U p Q) :
      4*z.2 ≤ ‖p j - z.1‖ := by
    obtain ⟨hr,i,h₃,hu⟩ := hz z h₁
    have hd := (hP i h₃).2 _ ((Rectangle.mem_clip U p).mp h₂).2
    have ht := dist_triangle_right (p i) (p j) z.1
    simp only [dist_eq_norm] at hd ht
    linarith only [ht,hd,hu,hr]
  have hb := hp.cover hl (div_nonneg g.positive.le (by norm_num))
    (Rectangle.sub _ _ _) (Rectangle.sub _ _ _) (Rectangle.disjoint _ _ h.disjoint)
    (fun z hj => (hz z hj).1.ge) hq hi
  refine ⟨hb.disjoint,fun Z hZ => (hb.bound Z hZ).trans ?_⟩
  exact (mul_le_mul_of_nonneg_right hc (show 0 ≤ 3*e by positivity)).trans_eq (by ring)

theorem exists_fee (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Layout) (n : ℕ) (ω : Circle × ℂ) {P Q : Set ℂ},
      g.Separated P Q →
      Budget (planeBox n) (Pinned.profile (planeBoxLaw n) (planeBox n))
        (Rectangle.clip (planeBox n) (position ω) P)
        (Rectangle.clip (planeBox n) (position ω) Q) (C*(1+g.R/g.δ)^2) := by
  obtain ⟨e,he,h⟩ := Half.exists_disk_budget ν
  exact ⟨1600*(3*e), by positivity, fun g n ω _ _ hs =>
    hs.budget he.le (Pinned.law _ _) (h n ω _ (div_pos g.positive (by norm_num)))⟩

end UniqueCFT.Geometry.Crown.Layout
end
