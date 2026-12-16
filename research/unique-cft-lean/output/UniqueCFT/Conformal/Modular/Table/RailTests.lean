module

public import UniqueCFT.Conformal.Modular.Table.Translation
public import UniqueCFT.Entropy.Pulse.RailCompact
public import UniqueCFT.Entropy.Pulse.TiltMotion
public import UniqueCFT.Entropy.Pulse.Reflection
public import UniqueCFT.Geometry.Wedge.Profile

/-!
# Compact tests for the exterior rails from one horizontal plane

The tilted plane is a boost followed by a null translation. The first
rail uses the geometric antiunitary reflection after the unitary
motion. The second rail uses an ordinary spacetime translation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge PulseWord.Algebra Sweep Set TopologicalSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {Ω : H} {a L : ℝ}

theorem RailTests.of_system [SeparableSpace H] (D : CutData S)
    (h : PlanarLocal (planeNet S.net)) (hJ : Reflection S.net Ω) :
    RailTests S.net a L := by
  refine RailTests.of_planar h ?_ ?_
  · intro r hr c B ho hb
    obtain ⟨u,hu⟩ := tilt_unitary S hr c
    have hA := approximable_frame h u hu ho hb
    have he := hJ.J.approximable hA
    rw [hJ.image _ ((tilt hr c).isOpenMap _ (isOpen_develop ho)), image_image] at he
    change Approximable (S.net.alg ((fun x => reflect (tilt hr c x)) '' develop B))
    exact he
  · intro r hr c B ho hb
    obtain ⟨u,hu⟩ := tilt_unitary S hr c
    have hA := approximable_frame h u hu ho hb
    have he : Approximable (conjugate (UniqueCFT.Modular.Table.translation D.translation (a,0,0))
        (S.net.alg (tilt hr c '' develop B))) := Planar.represent_approximable _ hA
    rw [UniqueCFT.Modular.Table.translate_eq D.covariant, image_image] at he
    have hf : (fun x => tilt hr c x + (a,0,0)) = (tilt hr c).trans (secondRail a).symm := by
      funext x
      let p := tilt hr c x
      change (p.1+a,p.2.1+0,p.2.2+0) = (p.1 - -a,p.2.1,p.2.2)
      simp
    rw [hf] at he
    exact he

end UniqueCFT.Entropy.Pulse
end
