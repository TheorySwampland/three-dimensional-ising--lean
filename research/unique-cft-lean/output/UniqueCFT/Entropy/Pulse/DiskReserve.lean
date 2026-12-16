module

public import UniqueCFT.Entropy.Pulse.Reserve
public import UniqueCFT.Geometry.Pulse.Plane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! # The fixed central disk is an admissible spatial test -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Set Filter Topology

variable {R : ℝ}

theorem width_zero (hR : 0 < R) : width R 0 = R := by
  simp [width, Real.sqrt_sq hR.le]

theorem disk_nonempty (hR : 0 < R) : (disk R).Nonempty := by
  refine ⟨plane 0, plane_mem_disk.mpr ?_⟩
  simpa only [Complex.zero_re, Complex.zero_im, abs_zero, width_zero hR] using And.intro hR hR

theorem disk_rim (hR : 0 < R) : rim R true 0 ∈ closure (disk R) := by
  let f (t : ℝ) := plane ((R-t : ℝ) : ℂ)
  have hf : Continuous f := by unfold f; fun_prop
  have he : f 0 = rim R true 0 := by simp [f, plane, rim, width_zero hR]
  rw [← he]
  apply mem_closure_of_tendsto ((hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with t ht ht'
  change 0 < t at ht
  change t < R at ht'
  simp only [f, plane_mem_disk, Complex.ofReal_im, Complex.ofReal_re, abs_zero,
    width_zero hR, abs_of_pos (sub_pos.mpr ht')]
  exact ⟨hR, sub_lt_self _ ht⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H}

theorem disk_exterior (hl : Local N.alg)
    (hc : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω) (hR : 0 < R) :
    Cyclic (N.alg (disk R)).commutant Ω := by
  have ha : (arm R 1 true 0 0).Nonempty := by
    refine ⟨plane ((R + 1/2 : ℝ) : ℂ), plane_mem_arm.mpr ?_⟩
    simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero, width_zero hR, orient_true]
    exact ⟨hR, by linarith, by linarith⟩
  exact (hc _ (isOpen_arm _ _ _ _ _) ha).mono (hl _ _ (isOpen_disk _) (isOpen_arm _ _ _ _ _)
    (fun _ hx _ hy => reverse_spacelike (spacelike_disk hy hx)))

theorem CompactTests.disk_test
    (h : CompactTests N (disk R)) (hl : Local N.alg)
    (hc : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω)
    (hR : 0 < R) : (spatialGain Ω).test (N.alg (disk R)) :=
  h.test_of_rim hl hc (isOpen_disk _) (disk_exterior hl hc hR) (disk_rim hR)
    (fun _ hy => (mem_disk_iff.mp hy).2.2 true 0 ⟨neg_nonpos.mpr hR.le,hR.le⟩)

theorem LocallyApproximable.disk_test [TopologicalSpace.SeparableSpace H]
    (h : LocallyApproximable N (disk R)) (hl : Local N.alg)
    (hc : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω)
    (hR : 0 < R) : (spatialGain Ω).test (N.alg (disk R)) :=
  (h.tests (isOpen_disk _)).some.disk_test hl hc hR

end UniqueCFT.Entropy.Pulse
end
