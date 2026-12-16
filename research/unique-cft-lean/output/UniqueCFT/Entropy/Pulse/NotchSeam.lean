module

public import UniqueCFT.Entropy.Pulse.FlatDual
public import UniqueCFT.Geometry.Pulse.NotchRegion

/-! Removing the three straight sides of a rectangular opening and
recovering the commutant of the core. Horizontal removal is used on
the unbounded exterior. The rotated tests are all bounded. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge PulseWord.Algebra Set Sweep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {A B C : Set ℂ} {t : ℝ}

theorem HorizontalRemoval.join (hh : HorizontalRemoval N) (ha : IsOpen A)
    (hb : IsOpen B) (hc : IsOpen C)
    (he : ∀ z ∈ A, z.im ≠ t → z ∈ B ∪ C) :
    planeNet N A ≤ PulseWord.Algebra.join (planeNet N B) (planeNet N C) := by
  rw [planeNet_open _ ha,planeNet_open _ hb,planeNet_open _ hc]
  apply hh t A _ ha
  intro z hz ht
  rcases he z hz ht with hu | hu
  · exact ⟨_,isOpen_develop hb,
      (show z ∈ plane ⁻¹' develop B by rwa [plane_develop]),le_join_left _ _⟩
  · exact ⟨_,isOpen_develop hc,
      (show z ∈ plane ⁻¹' develop C by rwa [plane_develop]),le_join_right _ _⟩

theorem HorizontalRemoval.vertical (hh : HorizontalRemoval N) (hr : PlanarRigid Ω (planeNet N))
    (ha : IsOpen A) (hA : Bornology.IsBounded A) (t : ℝ) :
    planeNet N A ≤ planeNet N (A ∩ {z | z.re ≠ t}) := by
  let a : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  let B := A ∩ {z | z.re ≠ t}
  have hb : IsOpen B := ha.inter (isOpen_ne_fun Complex.continuous_re continuous_const)
  obtain ⟨u,_,hu⟩ := hr.rotate a
  have he : planeNet N (rotation a ⁻¹' A) ≤ planeNet N (rotation a ⁻¹' B) := by
    have ho := ha.preimage (rotation a).continuous
    have ho' := hb.preimage (rotation a).continuous
    rw [planeNet_open _ ho,planeNet_open _ ho']
    refine hh (-t) _ _ ho ?_
    intro z hz hn
    have ht : rotation a z ∈ B := by
      refine ⟨hz,?_⟩
      change (rotation a z).re ≠ t
      rw [rotation_apply,show (a:ℂ) = Complex.I from rfl,Complex.I_mul_re]
      exact fun he => hn (by rw [← he,neg_neg])
    exact ⟨_,isOpen_develop ho',
      (show z ∈ plane ⁻¹' develop (rotation a ⁻¹' B) by rwa [plane_develop]),le_rfl⟩
  rw [hu A ha hA,hu B hb (hA.subset inter_subset_left)] at he
  simpa only [conjugate_inv] using conjugate_mono u⁻¹ he

namespace Capped

variable {a L β : ℝ} {i j : Rails a L} {w : NotchInterval i j β} {s : NotchScale w}
    (o : NotchBox s)

theorem planar_split (hh : HorizontalRemoval N) (hr : PlanarRigid Ω (planeNet N)) :
    planeNet N o.window ≤ join (planeNet N o.core) (planeNet N o.opening) := by
  let A := o.window ∩ {z : ℂ | z.re ≠ o.start}
  have ho : IsOpen A := o.window_open.inter
    (isOpen_ne_fun Complex.continuous_re continuous_const)
  have hb : Bornology.IsBounded A := o.window_bounded.subset inter_subset_left
  refine (hh.vertical hr o.window_open o.window_bounded o.start).trans
    ((hh.vertical hr ho hb o.stop).trans ?_)
  exact hh.join (ho.inter (isOpen_ne_fun Complex.continuous_re continuous_const))
    o.core_open o.opening_open (fun _ hz => o.inner hz.1.1 hz.1.2 hz.2)

theorem planar_rejoin (hl : Local N.alg) (hh : HorizontalRemoval N)
    (hd : (planeNet N o.core).commutant ≤ planeNet N (closure o.core)ᶜ) :
    Apart (planeNet N (closure o.window)ᶜ) (planeNet N o.opening) ∧
    join (planeNet N (closure o.window)ᶜ) (planeNet N o.opening) =
      (planeNet N o.core).commutant := by
  have hu := disjoint_compl_left.mono_right (o.inside.trans subset_closure)
  have hv := disjoint_compl_left.mono_right
    (show o.core ⊆ closure o.window from sdiff_subset.trans subset_closure)
  refine ⟨planeNet_local _ hl hu, le_antisymm (join_le.mpr ⟨planeNet_local _ hl hv,
    planeNet_local _ hl o.disjoint.symm⟩) ?_⟩
  exact hd.trans (hh.join isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl
    o.opening_open (fun _ hz => o.exterior hz))

end Capped
end UniqueCFT.Entropy.Pulse
end
