module

public import NonzeroQFT.FreeTupleMoment
public import NonzeroQFT.SelectionGibbs

/-! Translation invariance of joint spin moments in the critical free state. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped Topology

/-- Every tuple spin moment of the critical free state is invariant under a common
lattice translation, including when the tuple contains repeated sites. -/
theorem CriticalState.tupleMoment_translate (ν : CriticalState) {n : ℕ}
    (z : Fin n → Site) (d : Site) :
    (∫ σ, ∏ i, spinValue σ (z i + d) ∂ν.val.toMeasure) =
      ∫ σ, ∏ i, spinValue σ (z i) ∂ν.val.toMeasure := by
  classical
  have hle (w : Fin n → Site) (t : Site) :
      (∫ σ, ∏ i, spinValue σ (w i) ∂ν.val.toMeasure) ≤
        ∫ σ, ∏ i, spinValue σ (w i + t) ∂ν.val.toMeasure := by
    have hlim := (ν.property.tendsto_boxTupleMoment (fun i => w i + t)).comp
      (tendsto_add_atTop_nat (latticeRadius t))
    apply le_of_tendsto_of_tendsto (ν.property.tendsto_boxTupleMoment w) hlim
    filter_upwards [eventually_subset_box (Finset.univ.image w)] with r hr
    exact boxTupleMoment_shift_le criticalBeta_nonneg t (fun _ hx => add_mem_box_of_mem hx t) w
      (fun i => hr (Finset.mem_image_of_mem w (Finset.mem_univ i)))
  exact le_antisymm (by simpa only [add_neg_cancel_right] using hle (fun i => z i + d) (-d))
    (hle z d)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
