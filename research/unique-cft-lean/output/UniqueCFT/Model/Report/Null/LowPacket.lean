module

public import UniqueCFT.Model.Report.Null.GaugeOrder
public import UniqueCFT.Model.Report.Null.Section
public import UniqueCFT.Model.Report.Null.Predict
public import UniqueCFT.Lattice.Report.Null.Order.Packet
public import UniqueCFT.Lattice.Report.Null.Resampling.Uniform
public import UniqueCFT.Conformal.Radial.Spectrum

/-! For the actual fixed reading, finitely many modes control any
requested real resampling decay. Only genuine nonzero levels are
needed, and the posterior sections are simultaneous right inverses. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Truncation
open _root_.UniqueCFT.Radial (level finite_level finite_levels representative_self representative_other)
open _root_.UniqueCFT.Report.Radial (Weight Space)
open scoped Classical TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {R Δ : ℝ} {K : Kernel P.menu.A}
    {n : ℕ} {hn : 0 < n} {i : P.menu.I}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P i μ n hn Δ K) (hL : Local K R) (hr : R < 1/2)
    (a : P.menu.A)

theorem section_diagonal (e : ℝ) (y : level hcf.1 e) :
    radialRead hμ hcf hL hr a e (radialSection hμ hcf hL h.realized e y) = y := by
  rw [radialSection,LinearMap.comp_apply,predict_coordinate hμ hcf h]
  exact representative_self hμ hcf _

theorem section_orthogonal (e f : ℝ) (hef : e ≠ f) (y : level hcf.1 f) :
    radialRead hμ hcf hL hr a e (radialSection hμ hcf hL h.realized f y) = 0 := by
  rw [radialSection,LinearMap.comp_apply,predict_coordinate hμ hcf h]
  exact representative_other hμ hcf hef _

include h in
theorem packet_control (w : Weight) (d s : ℕ) :
    ∃ F : Finset ℝ, (∀ e ∈ F, e ∈ Set.Icc (0:ℝ) ↑(d+s)) ∧
      ∀ f ∈ lowSpace (H := fun e => ↥(level hcf.1 e)) (radialRead hμ hcf hL hr a) F,
        ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, (1+(j:ℝ))^d *
          gauge s (Resampling.base w a (encoded P μ K w a) j f) ≤ C := by
  let hf := finite_levels hμ hcf ↑(d+s)
  refine ⟨hf.toFinset,fun e he => ?_,fun f hu => ?_⟩
  · have hx := hf.mem_toFinset.mp he
    exact ⟨hx.1,hx.2.1⟩
  apply gauge_order hμ hcf hL hr (h.realized.lawful hL w a)
    (h.realized.encoded_spec w a).mem d s
  intro e he
  by_contra hz
  have hmem : e ∈ hf.toFinset := hf.mem_toFinset.mpr
    ⟨he.1,he.2,(radialRead hμ hcf hL hr a e f).val,
      fun h0 => hz (Subtype.ext h0),Module.End.mem_eigenspace_iff.mp
        (radialRead hμ hcf hL hr a e f).property⟩
  simp only [lowSpace,Submodule.mem_iInf,LinearMap.mem_ker] at hu
  exact hz (hu e hmem)

end UniqueCFT.Report.Null
end
