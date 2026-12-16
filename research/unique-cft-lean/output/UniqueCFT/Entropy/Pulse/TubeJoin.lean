module

public import UniqueCFT.Entropy.Pulse.CircleSlice
public import UniqueCFT.Geometry.Pulse.TubeSection

/-! In the initial rest frame a swept tube is the join of the full
disk and its outward arm. The sole exceptional points on the Cauchy
section lie on the initial rim. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Set
open Sweep (CircleCover)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {R L : ℝ} {b c : ℝ → ℝ} {right : Bool} {f : Slice}

theorem join_of_tubeGraph (hp : Propagates N) (hs : CircleCover (planeNet N) R)
    (hf : TubeGraph f R L right b c) (hR : 0 < R) (hL : 0 ≤ L)
    (hb : Continuous b) (hc : Continuous c) (hb₀ : b 0 = 0) (hc₀ : c 0 = 0)
    (ha : Advances R L b) :
    N.alg (sweptTube R L right b c) =
      join (N.alg (disk R)) (N.alg (arm R L right b c)) := by
  apply le_antisymm _ (join_le.mpr
    ⟨N.mono (hf.disk_subset hR hL ha), N.mono (hf.arm_subset hR hL hc hb hc₀ hb₀)⟩)
  let B := {p : Point | 0 < tubeMargin R L right b p.2}
  have ho : IsOpen B :=
    isOpen_lt continuous_const ((continuous_tubeMargin _ _ _ _).comp continuous_snd)
  refine propagate_circle hp hs f (open_sweptTube R L right hb hc) ho
    (fun _ hx _ hy hn => hf.causal hR hL hb hb₀ hx hy hn) ?_
  intro q hq hn
  rcases hf.split hR hL hb hc hq.1 hq.2 hn with hx|hx
  · exact ⟨_,isOpen_disk _,hx,le_join_left _ _⟩
  · exact ⟨_,isOpen_arm _ _ _ _ _,hx,le_join_right _ _⟩

end UniqueCFT.Entropy.Pulse
end
