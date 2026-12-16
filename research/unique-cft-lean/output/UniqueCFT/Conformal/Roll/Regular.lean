module

public import UniqueCFT.Conformal.Modular.Table.Jump
public import UniqueCFT.Entropy.Contact.Scale
public import UniqueCFT.Entropy.Pulse.Hull
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp

/-! A monotone disk family has a regular positive radius. Dilation
of the plane transports this right regularity to the unit disk.
No continuity of the chosen implementing unitaries is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Geometry.Wedge PulseWord.Algebra UniqueCFT.Modular.Table Metric Set Filter MeasureTheory
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}

theorem regular_unit_disk (hm : Monotone M)
    (hs : ∀ r : ℝ, 0 < r → PlanarMap Ω M M (fun z => r • z)) :
    RightRegular (fun t => M (ball 0 t)) 1 := by
  let P := fun t => M (ball 0 t)
  have hP : Monotone P := fun _ _ he => hm (ball_subset_ball he)
  have hh : ∀ᵐ r : ℝ, RightRegular P r := ae_iff.mpr ((countable_jump hP).measure_zero volume)
  have : NeZero (volume.restrict (Ioi (0:ℝ))) :=
    ⟨mt Measure.restrict_eq_zero.mp (isOpen_Ioi.measure_pos (μ := volume)
      (nonempty_Ioi : (Ioi (0:ℝ)).Nonempty)).ne'⟩
  obtain ⟨r,hr,he⟩ := ((ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))).and
    (ae_restrict_of_ae hh)).exists
  change 0 < r at hr
  obtain ⟨u,_,hu⟩ := hs r hr
  have hu' (a : ℝ) : P a = conjugate u (P (r*a)) := by
    have hi := hu (ball 0 (r*a)) isOpen_ball isBounded_ball
    have hx := preimage_scale_disk hr a
    rw [diskAt_zero,diskAt_zero] at hx
    rwa [hx] at hi
  constructor
  · rintro _ ⟨t,ht,rfl⟩
    exact hP (le_of_lt ht)
  intro X hX
  change X ≤ P 1
  rw [hu',mul_one]
  suffices hv : conjugate u⁻¹ X ≤ P r by
    simpa only [← conjugate_mul,mul_inv_cancel,conjugate_one] using conjugate_mono u hv
  apply he.2
  rintro _ ⟨t,ht,rfl⟩
  have ha : 1 < t/r := (lt_div_iff₀ hr).mpr (by rwa [one_mul])
  have h₁ : X ≤ P (t/r) := hX (mem_image_of_mem P ha)
  rw [hu',mul_div_cancel₀ _ hr.ne'] at h₁
  exact (conjugate_mono u⁻¹ h₁).trans_eq (conjugate_inv u _)

omit [TopologicalSpace.SeparableSpace H] in
theorem disk_exterior_hull (hr : RightRegular (fun t => M (ball 0 t)) 1)
    {Q : ℕ → VonNeumannAlgebra H}
    (hu : ∀ r : ℝ, 1 < r → ∀ᶠ n in atTop, Q n ≤ M (ball 0 r)) :
    (M (ball 0 1)).commutant ≤ limitHull (fun n => (Q n).commutant) := by
  have h : (limitHull (fun n => (Q n).commutant)).commutant ≤ M (ball 0 1) := by
    apply hr.2
    rintro _ ⟨r,hr,rfl⟩
    have hs : (M (ball 0 r)).commutant ≤ limitHull (fun n => (Q n).commutant) :=
      limitHull.eventual ((hu r hr).mono fun _ hn => anti hn)
    exact (anti hs).trans_eq (VonNeumannAlgebra.commutant_commutant _)
  exact (anti h).trans_eq (VonNeumannAlgebra.commutant_commutant _)

end UniqueCFT.Entropy.Sweep
end
