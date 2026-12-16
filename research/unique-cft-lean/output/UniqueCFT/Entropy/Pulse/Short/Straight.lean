module

public import UniqueCFT.Entropy.Pulse.Short.Detector
public import UniqueCFT.Entropy.Planar.Face
public import UniqueCFT.Entropy.Contact.Covariance
public import UniqueCFT.Entropy.Strip.Width
public import UniqueCFT.Geometry.Pulse.LineBox
public import UniqueCFT.Geometry.Pulse.FlatChannel
import Mathlib.Tactic.Linarith

/-! Translating a pair of straight time-zero strips into the flat rails.
The shortened width will later leave room for a fixed boost at both ends. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra
open Filter Set
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {R : ℝ}

/-- Mutual information of equal-depth time-zero rectangles. -/
def rectangle (Ω : H) (N : Net H) (D L a : ℝ) :=
  mutualInfo Ω (planeNet N (Sweep.band (-D) 0 L)) (planeNet N (Sweep.band a (a+D) L))

private theorem shifted_box (M L D y : ℝ) :
    (fun z : ℂ => z + (M : ℂ)) ⁻¹' lineBox M y L D = Sweep.band y (y+D) L := by
  ext z
  simp only [Set.mem_preimage, lineBox, Set.mem_ofPred_eq, Sweep.mem_band, Complex.add_im,
    Complex.ofReal_im, add_zero, Complex.add_re, Complex.ofReal_re]
  constructor <;> rintro ⟨h₁,h₂,h₃,h₄⟩ <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem translate_rectangle (hΩ : ‖Ω‖ = 1) (h : Sweep.PlanarRigid Ω (planeNet N))
    (M D L a : ℝ) :
    rectangle Ω N D L a = mutualInfo Ω
      (N.alg (develop (lineBox M (-D) L D))) (N.alg (develop (lineBox M a L D))) := by
  obtain ⟨U, hu, he⟩ := h.translate M
  have ht (y : ℝ) : planeNet N (Sweep.band y (y+D) L) =
      conjugate U (N.alg (develop (lineBox M y L D))) := by
    rw [← shifted_box M L D y,
      he _ (isOpen_lineBox _ _ _ _) (isBounded_lineBox _ _ _ _),
      planeNet_open _ (isOpen_lineBox _ _ _ _)]
  have hx := ht (-D)
  rw [neg_add_cancel] at hx
  rw [rectangle, hx, ht a]
  simpa only [hu] using mutualInfo_conjugate U hΩ
    (N.alg (develop (lineBox M (-D) L D))) (N.alg (develop (lineBox M a L D)))

variable [TopologicalSpace.SeparableSpace H] {L M D E : ℝ}

theorem flat_detector (r : RailSchedule N Ω R) (v : Vacuum Ω)
    (hl : Sweep.PlanarLocal (planeNet N)) (ht : Sweep.PlanarRigid Ω (planeNet N))
    {i j : Rails.GuardedPair (2*R) L}
    (hg : i.val.g = (fun _ => 0)) (hk : i.val.k = (fun _ => 2*R)) (hj : j ≤ i)
    (hE : 0 ≤ E)
    (h : ∀ F : VonNeumannAlgebra H, Factor F → F ≤ N.alg (develop (lineBox M (-D) (L-2*M) D)) →
      mutualInfo Ω F (N.alg j.val.lower) ≤ E) :
    rectangle Ω N D (L-2*M) (2*R) ≤ ((r.windows L).family v).cost j i + E := by
  have hu : i.val.upper = develop (below 0) := by
    rw [Rails.upper, hg]
    exact Rails.flat_upper_plane i.val.pos i.val.length
  have hd : i.val.lower = develop (above (2*R)) := by
    rw [Rails.lower, hk]
    exact Rails.flat_lower_plane i.val.pos i.val.length
  have hx : lineBox M (-D) (L-2*M) D ⊆ below 0 := by
    rintro z ⟨_,_,_,hz⟩
    rwa [neg_add_cancel] at hz
  have hy : lineBox M (2*R) (L-2*M) D ⊆ above (2*R) := fun _ hz => hz.2.2.1
  rw [translate_rectangle v.unit ht M]
  refine detector ((r.windows L).family v) v hj ?_ ?_
    (approximable_develop hl (isOpen_lineBox _ _ _ _) (isBounded_lineBox _ _ _ _)) hE h
  · change _ ≤ N.alg i.val.upper
    rw [hu]
    exact N.mono (develop_mono hx)
  · change _ ≤ N.alg i.val.lower
    rw [hd]
    exact N.mono (develop_mono hy)

end UniqueCFT.Entropy.Pulse.Short
end
