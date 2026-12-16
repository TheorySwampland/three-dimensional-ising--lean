module

public import UniqueCFT.Lattice.Report.Lift.Expansion
public import UniqueCFT.Lattice.Report.Lift.CoarseTest

/-! Joint convergence survives one true block update at a fixed slot
and any convergent sequence of gains. The finite cylinder expansion
handles all output sites simultaneously. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Response.Block Expansion
open scoped Classical Topology BoundedContinuousFunction

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ → ℕ} {W : ∀ j, Allowed P (s j)} {μ : FieldLaw} {K : Kernel P.menu.A}
    {n : ℕ} {Δ α : ℝ} {i : P.menu.I} {u : ℕ → ℝ} {Y : ∀ j, Allowed P (s j*n)}

theorem Mixed.after (h : Mixed s W μ K) (w : Width ν p μ s)
    (hs : IsScaleCovariant μ Δ) (hn : 0 < n)
    (hy : ∀ᶠ j in atTop, (W j).Follows (Y j) hn (u j) ∧ (Y j).slot = i)
    (hu : Tendsto u atTop (𝓝 α)) :
    Mixed (fun j => s j*n) Y μ (Lift.after P i K n hn Δ α) := by
  intro S x F
  obtain ⟨a⟩ := (K 0).nonempty
  let Z := (↥S → Table n P.menu.A)
  let J := area n S
  let q := fun j (z : Z) σ => F (lattice ν p (s j*n) σ) *
    Instrument.likelihood (W j).copies J (letters a S z) σ
  let l := fun (z : Z) X => F X * record K J (letters a S z) (fine n hn Δ X)
  let c := fun t (z : Z) => Expansion.weight S x ((P.menu.rule i).block n t P.menu.mark) z
  have hl (z : Z) : Integrable (l z) μ.toMeasure := by
    have hp := (fine_preserving hs hn).integrable_comp_of_integrable
      (h.record_integrable J (letters a S z))
    exact hp.bdd_mul F.continuous.aestronglyMeasurable (.of_forall F.norm_coe_le_norm)
  have hq (j : ℕ) (z : Z) : Integrable (q j z) ν.val.toMeasure :=
    weighted_spin (W j) ((w.next hs hn).pos j) J (letters a S z) F
  have ht : Tendsto (fun j => ∑ z : Z, (∫ σ, q j z σ ∂ν.val.toMeasure)*c (u j) z)
      atTop (𝓝 (∑ z : Z, (∫ X, l z X ∂μ.toMeasure)*c α z)) := by
    refine tendsto_finsetSum _ fun z _ => ?_
    exact (h.coarse_test w hs hn J (letters a S z) F).mul
      (((continuous_weight i S x z).tendsto α).comp hu)
  have he : (∫ X, F X * record (Lift.after P i K n hn Δ α) S x X ∂μ.toMeasure) =
      ∑ z : Z, (∫ X, l z X ∂μ.toMeasure)*c α z := by
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum _ (fun z _ => (hl z).mul_const _)]
    refine integral_congr_ae (.of_forall fun X => ?_)
    simp only [field_record P i K hn Δ α a S x,Finset.mul_sum,l,J,c,Z,mul_assoc]
  rw [he]
  apply ht.congr'
  filter_upwards [hy] with j hj
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun z _ => (hq j z).mul_const _)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [lattice_record hj.1 hj.2 a S x,Finset.mul_sum,q,J,c,Z,mul_assoc,lattice]

end UniqueCFT.Report.Lift
end
