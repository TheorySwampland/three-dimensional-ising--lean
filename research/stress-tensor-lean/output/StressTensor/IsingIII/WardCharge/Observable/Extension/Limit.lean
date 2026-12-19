module

public import StressTensor.IsingIII.WardCharge.Observable.Extension.Slice
public import StressTensor.IsingIII.WardCharge.Observable.Density.Main
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Weak derivatives are closed under local first-moment approximation.
All derivatives are compared on the same open interval of allowed shifts. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Coupling (localField)
open UniqueCFT.Radial (inside outside)
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

namespace Extension

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ r : ℝ} {U : Set (Point 2)}
    {F G Z : TemperedField → ℝ} {x : Point 2}
    {v : Point 2} {S W : Slice μ U r}

theorem inside_open (r : ℝ) : IsOpen (inside r) := by
  apply isOpen_lt _ continuous_const
  unfold radius
  fun_prop

theorem outside_open (r : ℝ) : IsOpen (outside r) := by
  apply isOpen_lt continuous_const
  unfold radius
  fun_prop

def Response (S W : Slice μ U r) (v : Point 2) (F : TemperedField → ℝ) : Prop :=
  ∀ x : Point 2, radius x < r / 2 →
    HasDerivAt (fun t : ℝ => S.mean F (x + t • v)) (W.mean F x) 0

private theorem response_add (hF : Measurable[localField U] F) (hG : Measurable[localField U] G)
    (hf : Integrable F μ.toMeasure) (hg : Integrable G μ.toMeasure)
    (h₁ : Response S W v F) (h₂ : Response S W v G) : Response S W v (F+G) := by
  intro x hx
  rw [W.mean_add hF hG hf hg hx]
  refine ((h₁ x hx).fun_add (h₂ x hx)).congr_of_eventuallyEq ?_
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    have hp : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa only [zero_smul, add_zero] using hp.tendsto 0
  filter_upwards [ht.eventually ((inside_open _).mem_nhds hx)] with t ht'
  exact S.mean_add hF hG hf hg ht'

private theorem response_line (h : Response S W v F) {t : ℝ}
    (ht : radius (x + t • v) < r / 2) :
    HasDerivAt (fun s : ℝ => S.mean F (x + s • v)) (W.mean F (x + t • v)) t := by
  have hd : HasDerivAt (fun s : ℝ => S.mean F (x + t • v + s • v))
      (W.mean F (x + t • v)) (t-t) := by
    rw [sub_self]
    exact h (x + t • v) ht
  have hshift := HasDerivAt.comp_sub_const t t hd
  refine hshift.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [add_assoc, ← add_smul, add_sub_cancel]

private theorem response_limit {u : ℕ → TemperedField → ℝ}
    (hF : Measurable[localField U] F) (hf : Integrable F μ.toMeasure)
    (hu : ∀ n, Measurable[localField U] (u n)) (hi : ∀ n, Integrable (u n) μ.toMeasure)
    (hd : ∀ n, Response S W v (u n))
    (ht : Tendsto (fun n => ∫ φ, |u n φ - F φ| ∂μ.toMeasure) atTop (𝓝 0)) :
    Response S W v F := by
  intro x hx
  let path := fun t : ℝ => x + t • v
  have hp : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have h₀ : path 0 = x := by simp [path]
  have he := (W.uniform hF hf hu hi ht).comp path
  have hz : (0 : ℝ) ∈ path ⁻¹' inside (r / 2) := by
    rw [Set.mem_preimage, h₀]
    exact hx
  have h := hasDerivAt_of_tendstoUniformlyOn ((inside_open _).preimage hp) he
    (f := fun n => S.mean (u n) ∘ path) (g := S.mean F ∘ path)
    (Eventually.of_forall fun n t h => response_line (x := x) (t := t) (hd n) h)
    (fun t h => ((S.uniform hF hf hu hi ht).comp path).tendsto_at h) hz
  rw [Function.comp_apply, h₀] at h
  exact h

theorem response_of_products (h : IsMagneticCFTLimit ν z μ R Δ) (hU : IsOpen U)
    (S W : Slice μ U r) (v : Point 2)
    (hp : ∀ (n : ℕ) (f : Fin n → RealTest), IsCompactFamily f →
      (∀ i, tsupport ⇑(f i) ⊆ U) → Response S W v (fun φ => ∏ i, φ (f i)))
    (hF : Measurable[localField U] F) (hf : Integrable F μ.toMeasure) :
    Response S W v F := by
  refine local_induction h hU (Response S W v) hp ?_ (fun _ _ => response_add)
    ?_ (fun _ _ => response_limit) F hF hf
  · intro x _
    simp only [Slice.mean, map_zero, Pi.zero_apply, integral_zero]
    exact hasDerivAt_const 0 _
  · intro a H _ _ hh x hx
    simp only [Slice.mean_smul]
    exact (hh x hx).const_mul a

end Extension
end StressTensor.IsingIII.WardCharge.Observable
end
