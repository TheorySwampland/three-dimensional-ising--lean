module

public import UniqueCFT.Lattice.Strip.Window.GermVolume
public import UniqueCFT.Lattice.Strip.Window.Margin

/-! Ordinary exterior separation implies eventual finite inclusion.
The same geometric margin gives the reverse containment for interior
tests. Both statements are stable under passage to a cofinal mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Likelihood

namespace Germ

/-- All observed lattice points lie inside the prescribed larger region. -/
def Within (a : ℕ → ℝ) (S : ℕ → Finset PlaneSite) (U : Set ℂ) : Prop :=
  ∀ᶠ n in atTop, ∀ i ∈ S n, planarPoint (a n) i ∈ U

/-- Every lattice point of the prescribed smaller region is observed. -/
def Contains (a : ℕ → ℝ) (S : ℕ → Finset PlaneSite) (U : Set ℂ) : Prop :=
  ∀ᶠ n in atTop, ∀ i, planarPoint (a n) i ∈ U → i ∈ S n

variable {a N : ℕ → ℝ} {V S : ℕ → Finset PlaneSite} {U : Set ℂ}

theorem Within.comp (h : Within a S U) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Within (a ∘ k) (S ∘ k) U := hk.eventually h

theorem Contains.comp (h : Contains a S U) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Contains (a ∘ k) (S ∘ k) U := hk.eventually h

theorem Within.exterior (h : Within a S U) (ha : IsVanishingMesh a) (hv : Exhausts a V)
    (w : Planar.Patch) (hw : Disjoint w.window U) :
    ∀ᶠ n in atTop, w.windowSites ha n ⊆ V n \ S n := by
  filter_upwards [h, hv.contains (w.window_regular ha)] with n hn he
  intro i hi
  exact Finset.mem_sdiff.mpr ⟨he hi, fun hs =>
    Set.disjoint_left.mp hw ((w.mem_windowSites ha n i).mp hi) (hn i hs)⟩

theorem Contains.interior (h : Contains a S U) (ha : IsVanishingMesh a)
    (w : Planar.Patch) (hw : w.window ⊆ U) :
    ∀ᶠ n in atTop, w.windowSites ha n ⊆ S n := by
  filter_upwards [h] with n hn
  exact fun i hi => hn i (hw ((w.mem_windowSites ha n i).mp hi))

theorem planarPoint_eq (x : ℝ) (i : PlaneSite) : planarPoint x i = x • Sweep.embed i := by
  have he : Sweep.position (1, 0) i = Sweep.embed i := by
    change ((1 : Circle) : ℂ) * (Sweep.embed i + 0) = _
    simp
  rw [planarPoint, he]

end Germ

namespace Panels.Inside

variable {p q : Panels} {a N : ℕ → ℝ} {ω : Circle × ℂ}

/-- The physical locations tested by the shrinking-mesh chart are
those of the original unshifted spins. -/
theorem sampled (h : p.Inside q) (hN : Tendsto N atTop atTop)
    (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹) (hω : ω.2 ∈ Sweep.cell) :
    Germ.Within a (fun n => (p.sample ω (N n)).first) (q.left ω.1) ∧
    Germ.Within a (fun n => (p.sample ω (N n)).second) (q.right ω.1) ∧
    Germ.Contains a (fun n => (q.sample ω (N n)).first) (p.left ω.1) ∧
    Germ.Contains a (fun n => (q.sample ω (N n)).second) (p.right ω.1) := by
  obtain ⟨δ, hδ, he⟩ := h.sample_clearance hN
  have hv := (he.and ha).mono fun n hh i =>
    hh.1 ω hω i (planarPoint (a n) i) (by rw [Germ.planarPoint_eq, hh.2, dist_self]; exact hδ.le)
  exact ⟨hv.mono fun _ hn i => (hn i).1, hv.mono fun _ hn i => (hn i).2.1,
    hv.mono fun _ hn i => (hn i).2.2.1, hv.mono fun _ hn i => (hn i).2.2.2⟩

end Panels.Inside

end UniqueCFT.StripWindow
end
