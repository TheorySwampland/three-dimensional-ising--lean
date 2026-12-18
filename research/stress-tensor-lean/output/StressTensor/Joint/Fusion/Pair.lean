module

public import StressTensor.Joint.Fusion.Geometry

/-! A fixed exterior test represents every background slot. The two
magnetic observations can then be projected together without changing
the mixed moment. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open Filter MeasureTheory QFTInfra.Foundation Submodule
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Radial (Ambient localSpace bounded_product)
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw} {D : ShellData μ} {K : MixedKernel} {k m : ℕ}
    {x : Config 2 k} {y : Config 2 m} {p e : Point 2} {ρ r : ℝ} {G : Ambient μ}
    {A : Fin k → Tensor}

/-- Almost-everywhere identification using just the two magnetic bounds. -/
theorem ShellData.pair_identify (D : ShellData μ) (p e : Point 2)
    (hb : ∀ x : Point 2, Capped (μ := μ) (D.magnetic x (r / 16))) :
    D.pairVector p e r =ᵐ[μ.toMeasure] D.pairProduct p e r := by
  obtain ⟨C,hC⟩ := hb (p + r • e)
  obtain ⟨B,hB⟩ := hb (p - r • e)
  have hm : MemLp (D.pairProduct p e r) 2 μ.toMeasure := by
    refine MemLp.of_bound ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)) (C * B) ?_
    filter_upwards [hC,hB] with φ hc hb
    rw [Real.norm_eq_abs, ShellData.pairProduct, abs_mul]
    exact mul_le_mul hc hb (abs_nonneg _) ((abs_nonneg _).trans hc)
  rw [ShellData.pairVector, dite_eq_left hm]
  exact hm.coeFn_toLp

theorem Room.test (h : Room x y p ρ) (hc : Coherent D) (A : Fin k → Tensor) :
    ∃ G ∈ localSpace μ (exterior p ρ),
      G =ᵐ[μ.toMeasure] (fun φ => ∏ i, D.slot x y A ρ i φ) := by
  obtain ⟨G,hG,hU⟩ := bounded_product (μ := μ) Finset.univ (D.slot x y A ρ)
    (fun i => (hc.slot x y A i).bound ρ h.pos)
  exact ⟨G,hU _ (fun i _ => (hc.slot x y A i).far h.pos (h.outer i)),hG⟩

theorem Room.head (h : Room x y p ρ) (hs : IsSeparated (Fin.cons p x) y)
    (hK : Represents D K) (hG : G =ᵐ[μ.toMeasure] fun φ => ∏ i, D.slot x y A ρ i φ)
    (H : Tensor) :
    Primary.head K x y A p H = ⟪D.stress p ρ H, G⟫ := by
  rw [Primary.head, hK _ _ _ _ hs _ ρ h.pos h.apart, ShellData.moment, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hG] with φ hφ
  simp only [Real.inner_apply, hφ, Fintype.prod_sum_type, ShellData.slot, Sum.elim_inl,
    Sum.elim_inr, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

theorem Room.magnetic (h : Room x y p ρ) (hc : Coherent D) (hK : Represents D K)
    (hu : G ∈ localSpace μ (exterior p ρ))
    (hG : G =ᵐ[μ.toMeasure] fun φ => ∏ i, D.slot x y A ρ i φ)
    (he : radius e = 1) (hr : 0 < r) (hr' : r < ρ / 2) :
    K k (m+2) x (Fin.cons (p+r • e) (Fin.cons (p-r • e) y)) A =
      ⟪D.pairForecast p e r ρ, G⟫ := by
  rw [hK.variable hc _ _ A _ (h.pair he hr hr'), ShellData.pairForecast,
    inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr
      (show G ∈ KernelScale.space μ (exterior p ρ) from hu), L2.inner_def]
  refine integral_congr_ae ?_
  have hD := D.pair_identify (r := r) p e (fun q => (hc q).2.bound _ (by positivity))
  filter_upwards [hG,hD] with φ hφ hd
  simp only [Real.inner_apply, hφ, hd, ShellData.pairProduct, Fintype.prod_sum_type,
    ShellData.slot, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

end StressTensor.Joint
end
