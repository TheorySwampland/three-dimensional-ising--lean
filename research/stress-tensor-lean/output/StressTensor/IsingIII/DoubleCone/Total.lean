module

public import StressTensor.IsingIII.DoubleCone.Gram
public import StressTensor.IsingIII.DoubleCone.Patch.Main
import StressTensor.IsingIII.OPE.Buffered.Magnetic.Analytic
import StressTensor.IsingIII.OPE.Buffered.Magnetic.Span
import StressTensor.IsingIII.OPE.Buffered.Magnetic.Smear

/-! Totality of the common chart in the unmodified magnetic GNS space. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D
open Filter MeasureTheory
open scoped Topology
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum
open StressTensor.IsingIII.OPE.Buffered.Magnetic (Ordered vector gram vector_empty
  isOpen_ordered convex_ordered analytic_gram_kernel mem_of_analytic_inner dist_of_gram
  tendsto_vector integrable_weight_smul word_eq_integral ordered_of_weight)
open scoped InnerProductSpace ComplexConjugate

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n m : ℕ} {X : Config 2 n} {Y : Config 2 m}

variable (hσ : IsMagneticCFTLimit ν z μ R Δ)

private theorem analytic_point_gram (n : ℕ) :
    AnalyticOnNhd ℝ (fun q : Config 2 n × Config 2 n =>
      ⟪vector hσ q.1, vector hσ q.2⟫_ℂ) ({X | Ordered X} ×ˢ {X | Ordered X}) := by
  obtain ⟨J, hJ, _⟩ := hσ.2.2.1.2
  intro q hq
  apply (analytic_gram_kernel hσ hJ n q hq).congr
  filter_upwards [(isOpen_ordered.prod isOpen_ordered).mem_nhds hq] with p hp
  exact (gram hσ hJ hp.1 hp.2).symm

private theorem continuous_of_gram {E H : Type*} [TopologicalSpace E] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : E → H) (x : E)
    (hc : ContinuousAt (fun p : E × E => ⟪v p.1, v p.2⟫_ℂ) (x, x)) :
    ContinuousAt v x := by
  have h₁ : Tendsto (fun y => ⟪v y, v y⟫_ℂ) (𝓝 x) (𝓝 ⟪v x, v x⟫_ℂ) :=
    hc.comp (f := fun y => (y, y)) (continuous_id.prodMk continuous_id).continuousAt
  have h₂ : Tendsto (fun y => ⟪v y, v x⟫_ℂ) (𝓝 x) (𝓝 ⟪v x, v x⟫_ℂ) :=
    hc.comp (f := fun y => (y, x)) (continuous_id.prodMk continuous_const).continuousAt
  exact tendsto_iff_dist_tendsto_zero.mpr
    (dist_of_gram (F := v) (G := fun _ => v x) h₁ tendsto_const_nhds h₂)

theorem point_continuous (X : Config 2 n) (hx : Ordered X) : ContinuousAt (vector hσ) X :=
  continuous_of_gram _ X (analytic_point_gram hσ n (X, X) ⟨hx, hx⟩).continuousAt

private theorem integrate_point (u : OrderedTest n) :
    (Wick.actualPair hσ.2.1.reconstruction).word u = ∫ x, wardProduct u.f x • vector hσ x := by
  obtain ⟨J, hJ, _⟩ := hσ.2.2.1.2
  refine word_eq_integral hσ hJ (fun {_} => vector hσ) (fun {_} => point_continuous hσ)
    (fun {_ _} _ _ hx hy => gram hσ hJ hx hy) ?_ u
  intro k x hx
  obtain ⟨v, hv⟩ := hx.exists_narrowing
  exact ⟨v, hv, tendsto_vector hσ hx hv⟩

/-- In each degree, one nonempty open set of ordered positive-time points
suffices to generate the original Hilbert space. -/
theorem total_of_patch {ι : Type*} (w : ι → GNS.space R) (U : ∀ n, Set (Config 2 n))
    (ho : ∀ n, IsOpen (U n)) (hn : ∀ n, (U n).Nonempty)
    (hu : ∀ n, U n ⊆ {X | Ordered X})
    (hw : ∀ n, ∀ X ∈ U n, ∃ i c, vector hσ X = (c : ℂ) • w i) :
    Wick.Total w := by
  rw [Wick.Total, Submodule.dense_iff_topologicalClosure_eq_top]
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro y hy
  rw [Submodule.mem_bot]
  let M := LinearMap.ker (innerSL ℂ y).toLinearMap
  have hM : IsClosed (M : Set (GNS.space R)) := (innerSL ℂ y).isClosed_ker
  have hv (k : ℕ) : ∀ x : Config 2 k, Ordered x → ⟪y, vector hσ x⟫_ℂ = 0 := by
    refine mem_of_analytic_inner isOpen_ordered convex_ordered (ho k) (hn k) (hu k)
      (vector hσ) (analytic_point_gram hσ k) M hM ?_
    intro X hX
    obtain ⟨i, c, he⟩ := hw k X hX
    rw [he]
    exact M.smul_mem c ((Submodule.mem_orthogonal' _ _).mp hy _
      ((Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨i, rfl⟩)))
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  let P := Wick.actualPair hσ.2.1.reconstruction
  apply P.total_words.induction (P := fun x => ⟪y, x⟫_ℂ = 0) hM _
    (inner_zero_right _)
    (fun _ _ hu hv => by rw [inner_add_right, hu, hv, zero_add])
    (fun c _ hu => by rw [inner_smul_right, hu, mul_zero]) y
  rintro ⟨k, u⟩
  change ⟪y, (Wick.actualPair hσ.2.1.reconstruction).word u⟫_ℂ = 0
  have hi := integrable_weight_smul (V := vector hσ) (point_continuous hσ) u
  rw [integrate_point hσ, ← integral_inner hi]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  by_cases h : wardProduct u.f x = 0
  · simp [h]
  rw [inner_smul_right_eq_smul, hv _ x (ordered_of_weight u (subset_tsupport _ h)), smul_zero]
  rfl

theorem original_total : Wick.Total (original hσ) :=
  total_of_patch hσ _ patch isOpen_patch patch_nonempty (fun _ _ hx => hx.1)
    fun n X hX => ⟨⟨n, X, hX⟩, 1, by rw [one_smul]; rfl⟩

theorem moved_total : Wick.Total (moved hσ) := by
  refine total_of_patch hσ _ inversePatch isOpen_inversePatch inversePatch_nonempty
    (fun _ _ hx => hx.1) ?_
  intro n Y hY
  obtain ⟨X, hX, rfl⟩ := (patch_bijOn n).surjOn hY
  refine ⟨⟨n, X, hX⟩, (pointWeight Δ X : ℂ)⁻¹, ?_⟩
  exact (inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (pointWeight_pos Δ hX.1).ne')
    (vector hσ (h ∘ X))).symm

#check @point_continuous
#print axioms point_continuous
#check @total_of_patch
#print axioms total_of_patch
#check @original_total
#print axioms original_total
#check @moved_total
#print axioms moved_total

end StressTensor.IsingIII.DoubleCone
end
