module

public import UniqueCFT.Entropy.Pulse.Short.Line
import Mathlib.Tactic.Linarith

/-! Lower bounding a capped rail increment by the information lost by
a single interior probe. Only the final finite-detector readings require
a common upper bound. No absolute wedge information is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra
open Filter Set
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {R : ℝ}

variable {ι : Type*} [Preorder ι] {X Y : VonNeumannAlgebra H} {E : ℝ}

/-- Test the second rail against any bounded interior region of the
first. At the initial configuration, the second test can also be
restricted to a bounded region. -/
theorem detector (d : RailFamily Ω ι) (v : Vacuum Ω) {i j : ι} (hj : j ≤ i)
    (hx : X ≤ d.upper i) (hy : Y ≤ d.lower i) (ha : Approximable X)
    (hE : 0 ≤ E)
    (hu : ∀ F : VonNeumannAlgebra H, Factor F → F ≤ X → mutualInfo Ω F (d.lower j) ≤ E) :
    mutualInfo Ω X Y ≤ d.cost j i + E := by
  have hd := d.apart i
  have hcost (F : VonNeumannAlgebra H) (hf : Factor F) (hs : F ≤ X) :
      mutualInfo Ω F Y ≤ d.cost j i + E := by
    have hi := hs.trans hx
    have hu' := hf.mutual_mono v.unit hy (hd.mono hi le_rfl)
    have ht : change Ω F (d.lower j) (d.lower i) ≤
        railCharge Ω d.cap (d.upper j) (d.upper i) (d.lower j) (d.lower i) :=
      (change_le hf (hi.trans (le_join_left _ _)) Ω _ _).trans le_add_self
    rw [change, ENNReal.ofReal_le_iff_le_toReal (d.finite hj)] at ht
    exact hu'.trans ((sub_le_iff_le_add.mp ht).trans (add_le_add le_rfl (hu F hf hs)))
  by_cases hi : FiniteInfo Ω X Y
  · obtain ⟨T, hm⟩ := ha
    apply le_of_tendsto' (hi.tendsto_inner_left v.unit (hd.mono hx hy) (hm.inner Ω))
    exact fun n => hcost _ (hm.factor n) (hm.subset n)
  · rw [mutualInfo, Kosaki.entropyIntegral, MeasureTheory.integral_undef hi]
    exact add_nonneg ENNReal.toReal_nonneg hE

end UniqueCFT.Entropy.Pulse.Short
end
