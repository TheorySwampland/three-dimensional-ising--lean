module

public import UniqueCFT.Conformal.Modular.Locality.Dense

/-! A single bounded half-plane record suffices to approximate any
fixed vector after a prescribed strictly positive heat time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Filter Set Coupling Submodule
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

attribute [local instance] plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (e : Circle) (β : ℝ) {h : ℝ}

theorem mem_halfHeated_of_span {x : space R}
    (hx : x ∈ Submodule.span ℂ (halfHeated hμ hR e β h)) :
    x ∈ halfHeated hμ hR e β h := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    refine ⟨0, by rw [map_zero]; exact Submodule.zero_mem _, ⟨0, ?_⟩, (map_zero _).symm⟩
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 μ.toMeasure] with ω hω
    change ‖(0 : Lp ℂ 2 μ.toMeasure) ω‖ ≤ 0
    rw [hω, Pi.zero_apply, norm_zero]
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, ⟨a, ha⟩, rfl⟩ := hx
    obtain ⟨v, hv, ⟨b, hb⟩, rfl⟩ := hy
    refine ⟨u+v, ?_, ⟨a+b,?_⟩, (map_add _ _ _).symm⟩
    · rw [map_add]
      exact Submodule.add_mem _ hu hv
    · rw [map_add, Submodule.coe_add]
      filter_upwards [ha,hb,Lp.coeFn_add (identification hμ hR u).val
        (identification hμ hR v).val] with ω ha' hb' hh
      rw [hh, Pi.add_apply]
      exact (norm_add_le _ _).trans (add_le_add ha' hb')
  | smul c x _ hx =>
    obtain ⟨u, hu, ⟨a, ha⟩, rfl⟩ := hx
    refine ⟨c • u, ?_, ⟨‖c‖ * a, ?_⟩, ?_⟩
    · rw [map_smul]
      exact Submodule.smul_mem _ c hu
    · rw [map_smul, Submodule.coe_smul_of_tower]
      filter_upwards [ha, Lp.coeFn_smul c (identification hμ hR u).val] with ω ha' hh
      rw [hh, Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left ha' (norm_nonneg _)
    · exact (map_smul ((axis R Diamond.time time_future).act (Diamond.Domain.vertical h)) c u).symm

theorem dense_halfHeated_set (hh : 0 < h) :
    Dense (halfHeated hμ hR e β h) :=
  (dense_halfHeated hμ hR e β hh).mono fun _ => mem_halfHeated_of_span hμ hR e β

end UniqueCFT.GNS.Spectrum.Wick
end
