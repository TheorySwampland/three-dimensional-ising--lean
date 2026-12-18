module

public import StressTensor.Local.RigidSchedule

/-! A comparison of finite physical readings across rigid frames. Two
ordinary laws per frame control the model and its actual masked input.
Only the single-frequency calculation depends on the velocity. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.RigidReading

open Filter MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Observation
open Schedule (Law Test Space Observable pure)
open RigidSchedule (reference first last first_law last_law)
open scoped Topology RealInnerProductSpace

variable {s : ℕ → ℕ} {L K : ℕ} {U : Tensor}
    {p d w S : Observable s L} {p' d' w' S' : Observable s K}

theorem cross_product (hU : U.transpose * U = 1)
    (hd : Law s L d) (hw : Test s L w) (hd' : Law s K d') (hw' : Test s K w')
    (hed : CrossDensity (reference s L K hU) (first s L K hU) (last s L K hU) d d')
    (hew : CrossFourth (reference s L K hU) (first s L K hU) (last s L K hU) w w') :
    CrossDensity (reference s L K hU) (first s L K hU) (last s L K hU)
      (fun n y => d n y * w n y) (fun n y => d' n y * w' n y) := by
  obtain ⟨_,hb⟩ := hd.second
  obtain ⟨_,hb'⟩ := hd'.second
  obtain ⟨_,ht⟩ := hw'.high
  exact CrossDensity.product (first_law s L K hU) (last_law s L K hU)
    (hb.mono fun n hn => ⟨(hd.continuous n).measurable,(hw.continuous n).measurable,hn⟩)
    ((hb'.and ht).mono fun n hn =>
      ⟨(hd'.continuous n).measurable,(hw'.continuous n).measurable,hn⟩) hed hew

theorem reading_difference (hU : U.transpose * U = 1)
    (hp : Law s L p) (hd : Law s L d) (hw : Test s L w)
    (hp' : Law s K p') (hd' : Law s K d') (hw' : Test s K w')
    (hS : ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, L2Bound (pure s L n) (S n) A)
    (hS' : ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, L2Bound (pure s K n) (S' n) A)
    (hep : CrossDensity (reference s L K hU) (first s L K hU) (last s L K hU) p p')
    (hed : CrossDensity (reference s L K hU) (first s L K hU) (last s L K hU) d d')
    (hew : CrossFourth (reference s L K hU) (first s L K hU) (last s L K hU) w w')
    (hmode : ∀ m (v : Space s L m) (a : ℝ), Tendsto (fun n =>
      (∫ y, (S n (Schedule.last s L m n y) * p n (Schedule.last s L m n y)) *
        Real.cos (⟪Schedule.first s L m n y,v⟫ + a) ∂Schedule.reference s L m n) -
      (∫ y, (S' n (last s L K hU m n y) * p' n (last s L K hU m n y)) *
        Real.cos (⟪first s L K hU m n y,v⟫ + a) ∂reference s L K hU m n))
      atTop (𝓝 0)) :
    Tendsto (fun n => (∫ y, S n y * (d n y * w n y) ∂pure s L n) -
      (∫ y, S' n y * (d' n y * w' n y) ∂pure s K n)) atTop (𝓝 0) := by
  obtain ⟨_,hA,hb⟩ := hS
  obtain ⟨_,hA',hb'⟩ := hS'
  obtain ⟨_,hC,hc⟩ := hp.control hd hw hA hb
  obtain ⟨_,hC',hc'⟩ := hp'.control hd' hw' hA' hb'
  refine parallel_limit (Schedule.first_law s L) (Schedule.last_law s L)
    (first_law s L K hU) (last_law s L K hU) hC hC' hc ?_ hp.cauchy (hd.multiplied hw)
    hep (cross_product hU hd hw hd' hw' hed hew) hmode
  exact hc'.mono fun n hn => ⟨hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1⟩

end StressTensor.Local.RigidReading
end
