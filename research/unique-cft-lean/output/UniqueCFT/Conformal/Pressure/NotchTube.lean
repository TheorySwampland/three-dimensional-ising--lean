module

public import UniqueCFT.Conformal.Pressure.NotchTransfer
public import UniqueCFT.Conformal.Pressure.NotchRadius
public import UniqueCFT.Entropy.Pulse.CappedSeam
public import UniqueCFT.Entropy.Pulse.CappedTube

/-! Physical tube duality. The same annular split repairs both seams
and the same straight-radius condition covers all finite balanced words.
The tilt and regularization of each notch have already been discharged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Capped.PlatformData

open UniqueCFT.Geometry Geometry.Pulse Geometry.Wedge PulseWord PulseWord.Algebra Set
open UniqueCFT.Modular.Table (translation translate_eq)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Wedge.System H} {Ω : H} {D : CutData S} {R h τ k L : ℝ}
    (p : PlatformData D Ω)

include p

theorem cap_seams (hsp : TypeI.AnnularSplit (planeNet S.net))
    (hc : Sweep.CircleCover (planeNet S.net) R) : CapSeams S.net (2*R) L := by
  obtain ⟨hJ⟩ := p.reflection
  exact seams D p.propagate p.horizontal hsp hc hJ
    (translation D.translation (2*R,0,2*R)) (fun _ _ => translate_eq D.covariant _ _)

variable [TopologicalSpace.SeparableSpace H]

theorem tube_of_split (d : RailSchedule S.net Ω R) (v : Vacuum Ω)
    (hr : (spatialGain Ω).Represents Ω) (hsp : TypeI.AnnularSplit (planeNet S.net))
    (hc : Sweep.CircleCover (planeNet S.net) R)
    (s : Speed R h τ k) (V : RailMotion S.net Ω R)
    (hf : ∀ w : Path, GoodTube (planeNet S.net) R (duration h w)) :
    TubeDuality S.net s :=
  p.tube d v hr s (s.propagates_of_tube V p.propagate hc)
    (fun _ => p.cap_seams hsp hc) (fun w _ => hf w)

/-- The mesh can depend monotonically on the radius. All words and
all labels of the countable mesh family use one exceptional set. -/
theorem countable_exception {ι : Type*} [Countable ι]
    (f : ι → ℝ → ℝ) (hf : ∀ i, MonotoneOn (f i) (Ioi 0)) :
    {R | 0 < R ∧ ∃ i, 0 ≤ f i R ∧ ∃ w : Path,
      ¬ GoodTube (planeNet S.net) R (duration (f i R) w)}.Countable := by
  refine (countable_iUnion fun i => countable_bad_mesh p.outer p.planar.isotone
    (f i) (hf i)).mono ?_
  rintro R ⟨hr,i,hi,hw⟩
  exact mem_iUnion.mpr ⟨i,hr,hi,hw⟩

end UniqueCFT.Entropy.Pulse.Capped.PlatformData
end
