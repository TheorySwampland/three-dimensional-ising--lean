module

public import StressTensor.IsingIII.DoubleCone.Patch.Basic
public import StressTensor.IsingIII.DoubleCone.Euclidean.Main
import UniqueCFT.Conformal.Tube.Ordered

/-! Openness of the two common time-ordering regions. Continuity is
needed only at positive-time points, away from each chart's pole. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open QFTInfra.Foundation
open StressTensor.IsingIII.OPE.Buffered.Magnetic (Ordered)

open Filter
open scoped Topology

#check @UniqueCFT.Tube.ordered_open
#check @h_smooth
#check @hInv_smooth

private theorem isOpen_ordered_chart (n : ℕ) {F : Point 2 → Point 2}
    (hc : ∀ z : Point 2, 0 < z 0 → ContinuousAt F z) :
    IsOpen {X : Config 2 n | Ordered X ∧ Ordered (F ∘ X)} := by
  have ho : IsOpen {X : Config 2 n | Ordered X} := by
    convert! UniqueCFT.Tube.ordered_open n using 1
    ext X
    exact ⟨fun hX i => ⟨hX.1 i, fun _ hij => hX.2 hij⟩,
      fun hX => ⟨fun i => (hX i).1, fun i j => (hX i).2 j⟩⟩
  refine isOpen_iff_mem_nhds.mpr fun X hX => ?_
  have hF : ContinuousAt (fun Y : Config 2 n => F ∘ Y) X :=
    continuousAt_pi.mpr fun i => (hc (X i) (hX.1.1 i)).comp
      (f := fun Y : Config 2 n => Y i) (continuous_apply i).continuousAt
  have hl : ∀ᶠ Y in 𝓝 X, Ordered Y := ho.mem_nhds hX.1
  have hr : ∀ᶠ Y in 𝓝 (F ∘ X), Ordered Y := ho.mem_nhds hX.2
  exact hl.and (hF.eventually hr)

theorem isOpen_patch (n : ℕ) : IsOpen (patch n) :=
  isOpen_ordered_chart n (F := h) fun _ hz => (h_smooth (time_ne_ex hz)).continuousAt

theorem isOpen_inversePatch (n : ℕ) : IsOpen (inversePatch n) :=
  isOpen_ordered_chart n (F := hInv) fun _ hz => (hInv_smooth (time_ne_neg_ex hz)).continuousAt

#check @isOpen_ordered_chart
#print axioms isOpen_ordered_chart
#check @isOpen_patch
#print axioms isOpen_patch
#check @isOpen_inversePatch
#print axioms isOpen_inversePatch

end StressTensor.IsingIII.DoubleCone
end
