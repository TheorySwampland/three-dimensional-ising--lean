module

public import StressTensor.Color.Append
public import StressTensor.Cone.Insertion

/-! A nonzero vacuum word may be placed at a sufficiently small radius
without destroying a nonzero pairing with an exterior state. -/

@[expose] public section
noncomputable section
namespace StressTensor.Color

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial StressTensor.Cone
open scoped Topology

variable {μ : FieldLaw} {Δ : ℝ} {x : Space μ} {n m : ℕ}
    {c : Fin n → Fin 4} {d : Fin m → Fin 4} {f : Fin n → RealTest} {g : Fin m → RealTest}

/-- The chosen new probes are an actual radial rescaling of the given
vacuum probes, with every old probe unchanged. -/
theorem extend_of_limit
    (hf : ∀ i, Probe (f i)) (hi : ∀ i, tsupport ⇑(f i) ⊆ inside 1)
    (hd : ∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j)))
    (hn : (∫ ω, x.val ω * word c f ω ∂μ.toMeasure) ≠ 0)
    (hg : ∀ i, Probe (g i))
    (he : ∀ i j, i ≠ j → Disjoint (tsupport ⇑(g i)) (tsupport ⇑(g j)))
    (hw : (∫ ω, word d g ω ∂μ.toMeasure) ≠ 0)
    (hl : Tendsto (fun t : ℝ => ∫ ω, word d g (sample Δ t ω) *
      (x.val ω * word c f ω) ∂μ.toMeasure) atTop
      (𝓝 ((∫ ω, word d g ω ∂μ.toMeasure) * ∫ ω, x.val ω * word c f ω ∂μ.toMeasure))) :
    ∀ᶠ t : ℝ in atTop, let F := Fin.append f (fun i => dilate Δ t (g i))
      (∀ i, Probe (F i)) ∧ (∀ i, tsupport ⇑(F i) ⊆ inside 1) ∧
      (∀ i j, i ≠ j → Disjoint (tsupport ⇑(F i)) (tsupport ⇑(F j))) ∧
      (∫ ω, x.val ω * word (Fin.append c d) F ω ∂μ.toMeasure) ≠ 0 := by
  filter_upwards [append_windows Δ hf hg hi hd he, hl.eventually_ne (mul_ne_zero hw hn)]
    with t ht ht'
  refine ⟨ht.1, ht.2.1, ht.2.2, ?_⟩
  refine Eq.trans_ne ?_ ht'
  apply integral_congr_ae
  filter_upwards with ω
  rw [word_append, word_dilate, ← mul_assoc, mul_comm _ (word d g (sample Δ t ω))]

end StressTensor.Color
end
