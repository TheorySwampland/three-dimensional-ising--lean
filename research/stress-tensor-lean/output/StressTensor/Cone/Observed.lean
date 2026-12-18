module

public import StressTensor.Cone.Lattice
public import StressTensor.Route.Polynomial.Sandwich
public import UniqueCFT.Lattice.Transfer.Realization
public import UniqueCFT.Lattice.Strip.Window.PositiveLimit
import UniqueCFT.Analysis.Signed.Map

/-! Bounded functions of the squared channels transported to the actual
magnetic realization. Convergence in probability suffices. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter MeasureTheory UniqueCFT UniqueCFT.Coupling UniqueCFT.Transfer
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Route
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {r : Realization ν p a μ} {F G : TemperedField → ℝ}

def Observed (r : Realization ν p a μ) (F : TemperedField → ℝ) : Prop :=
  ∃ W : ℕ → SpinConfiguration → ℝ, (∀ n, ReadsSquares coordinate (W n)) ∧
    TendstoInMeasure (law μ) (fun n => W n ∘ r.spin n) atTop (F ∘ Prod.fst)

theorem square_measurable {F : SpinConfiguration → ℝ}
    (h : ReadsSquares coordinate F) (ν : CriticalState) :
    AEStronglyMeasurable F ν.val.toMeasure := by
  obtain ⟨S,hs⟩ := h.finite
  exact (hs.integrable ν.val).aestronglyMeasurable

theorem Observed.congr (h : Observed r F) (he : F =ᵐ[μ.toMeasure] G) : Observed r G := by
  obtain ⟨W,hW,ht⟩ := h
  exact ⟨W,hW,ht.congr_right ((limit_law μ).quasiMeasurePreserving.ae_eq_comp he)⟩

theorem Observed.const (r : Realization ν p a μ) (c : ℝ) : Observed r (fun _ => c) := by
  refine ⟨fun _ _ => c,fun _ => .const c,?_⟩
  exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
    (.of_forall fun _ => tendsto_const_nhds)

theorem Observed.mul (hF : Observed r F) (hG : Observed r G) :
    Observed r (fun ω => F ω * G ω) := by
  obtain ⟨X,hX,hx⟩ := hF
  obtain ⟨Y,hY,hy⟩ := hG
  have hm n := (square_measurable ((hX n).mul (hY n)) ν).comp_quasiMeasurePreserving
    (r.measure n).quasiMeasurePreserving
  exact ⟨_,fun n => (hX n).mul (hY n),StripWindow.Likelihood.binary_in_measure
    (· * ·) hx hy hm (.of_forall fun _ _ _ h₁ h₂ => h₁.mul h₂)⟩

theorem Observed.map (hF : Observed r F) {g : ℝ → ℝ} (hg : Continuous g) :
    Observed r (fun ω => g (F ω)) := by
  obtain ⟨X,hX,hx⟩ := hF
  have hm n := (square_measurable ((hX n).map g) ν).comp_quasiMeasurePreserving
    (r.measure n).quasiMeasurePreserving
  exact ⟨_,fun n => (hX n).map g,StripWindow.Likelihood.binary_in_measure
    (fun x _ => g x) hx hx hm (.of_forall fun _ _ _ h₁ _ => (hg.tendsto _).comp h₁)⟩

theorem Observed.bounded (h : Observed r F) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ x ∂μ.toMeasure, F x ∈ Set.Icc 0 M) :
    ∃ W : ℕ → SpinConfiguration → ℝ, (∀ n, ReadsSquares coordinate (W n)) ∧
      (∀ n σ, W n σ ∈ Set.Icc 0 M) ∧
      TendstoInMeasure (law μ) (fun n => W n ∘ r.spin n) atTop (F ∘ Prod.fst) := by
  let g := fun x : ℝ => max 0 (min x M)
  have hg : Continuous g := continuous_const.max (continuous_id.min continuous_const)
  obtain ⟨X,hX,hx⟩ := h
  have hm n := (square_measurable ((hX n).map g) ν).comp_quasiMeasurePreserving
    (r.measure n).quasiMeasurePreserving
  have hw := StripWindow.Likelihood.binary_in_measure (fun x _ => g x) hx hx hm
    (.of_forall fun _ _ _ h₁ _ => (hg.tendsto _).comp h₁)
  refine ⟨fun n σ => g (X n σ),fun n => (hX n).map g,
    fun n σ => ⟨le_max_left _ _,max_le hM (min_le_right _ _)⟩,hw.congr_right ?_⟩
  exact (limit_law μ).quasiMeasurePreserving.ae_eq_comp
    (show (fun x => g (F x)) =ᵐ[μ.toMeasure] F from
      hb.mono fun _ h => by simp [g,min_eq_left h.2,max_eq_right h.1])

/-- Bounded continuous readings of the full field converge in probability
on the chosen realization. -/
theorem field_sample (r : Realization ν p a μ) (f : BoundedContinuousFunction TemperedField ℝ) :
    TendstoInMeasure (law μ) (fun n => f ∘ r.field n) atTop (f ∘ Prod.fst) := by
  have hm : MemLp (⇑f) 2 μ.toMeasure := MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (.of_forall fun x => f.norm_coe_le_norm x)
  have ht := tendstoInMeasure_of_tendsto_Lp (r.sample_limit f hm.coeFn_toLp)
  refine (ht.congr_left fun n =>
    Entropy.Transfer.boundedSample_ae (r.measurable_field n) f).congr_right ?_
  exact (Lp.coeFn_compMeasurePreserving _ (limit_law μ)).trans
    ((limit_law μ).quasiMeasurePreserving.ae_eq_comp hm.coeFn_toLp)

end StressTensor.Cone
end
