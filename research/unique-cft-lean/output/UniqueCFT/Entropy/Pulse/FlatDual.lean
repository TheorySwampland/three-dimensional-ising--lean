module

public import UniqueCFT.Geometry.Pulse.CapWindow
public import UniqueCFT.Entropy.Pulse.CappedNet
public import UniqueCFT.Entropy.Pulse.FlatSeam
public import UniqueCFT.Entropy.Pulse.Net

/-! The straight capped channel reduces to a single planar tube.
Removal of the two horizontal lines is used only on its open exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {a L : ℝ}

def FlatDual (M : Set ℂ → VonNeumannAlgebra H) (a L : ℝ) : Prop :=
  (M (capWindow a L)).commutant ≤ M (closure (capWindow a L))ᶜ

private theorem local_plane {U : Set ℂ} {T : VonNeumannAlgebra H}
    (hU : IsOpen U) (h : N.alg (develop U) ≤ T) {z : ℂ} (hz : z ∈ U) :
    plane z ∈ N.localRegion T := by
  refine ⟨_,isOpen_develop hU,?_,h⟩
  change z ∈ plane ⁻¹' develop U
  rwa [plane_develop]

theorem HorizontalRemoval.exterior_le (hh : HorizontalRemoval N)
    (ha : 0 < a) (hL : 0 ≤ L) :
    N.alg (develop (closure (capWindow a L))ᶜ) ≤ exterior N (Rails.flat ha hL) := by
  rw [exterior, Rails.flat_upper_plane, Rails.flat_lower_plane]
  refine hh 0 _ _ isClosed_closure.isOpen_compl ?_
  intro z hz hne
  let V := (closure (capWindow a L))ᶜ ∩ {w : ℂ | w.im ≠ 0}
  have hv : IsOpen V :=
    isClosed_closure.isOpen_compl.inter (isOpen_ne_fun Complex.continuous_im continuous_const)
  refine local_plane hv (hh a V _ hv ?_) (show z ∈ V from ⟨hz,hne⟩)
  rintro y ⟨hy,h₀⟩ h₁
  rcases lt_or_gt_of_ne (show y.im ≠ 0 from h₀) with hl | hl
  · exact local_plane (open_below _) (le_join_left _ _) hl
  rcases lt_or_gt_of_ne h₁ with hu | hu
  · have ht : y ∈ tailWindow a L := by
      by_contra hn
      exact hy (mem_closure_capWindow hL ⟨hl,hu⟩ hn)
    exact local_plane (open_tailWindow _ _)
      ((le_join_right _ _).trans (le_join_right _ _)) ht
  · exact local_plane (open_above _) ((le_join_left _ _).trans (le_join_right _ _)) hu

theorem FlatDual.capped (hd : FlatDual (planeNet N) a L) (hl : Local N.alg)
    (hh : HorizontalRemoval N) (ha : 0 < a) (hL : 0 ≤ L) :
    (N.alg (Rails.flat ha hL).capped).commutant = exterior N (Rails.flat ha hL) := by
  refine le_antisymm ?_ ?_
  · rw [Rails.flat_develop]
    rw [FlatDual, planeNet_open N (open_capWindow _ _),
      planeNet_open N isClosed_closure.isOpen_compl] at hd
    exact hd.trans (hh.exterior_le ha hL)
  · let i := Rails.flat ha hL
    have ht : Apart (N.alg i.capped) (N.alg (tails a L)) :=
      Apart.symm (hl _ _ i.open_capped (open_tails _ _)
        (fun _ hp _ hq => Rails.capped_tails hp hq))
    exact (apart_exterior hl (N.mono (show i.capped ⊆ i.channel from inter_subset_left)) ht).symm

end UniqueCFT.Entropy.Pulse
end
