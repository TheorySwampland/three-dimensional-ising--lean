module

public import StressTensor.IsingIII.RadialSpin.Pairing

/-! Each slot may use its own positive radius. At a distinguished stress
slot the entire background gives one exterior L² vector, independent of
the polarization at that slot. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin

open MeasureTheory QFTInfra.Foundation UniqueCFT.Radial
open UniqueCFT.Coupling (shiftLp)
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    (W : Tensor →ₗ[ℝ] Space (Probe.law η p))

/-- Mixed moments with independently chosen disjoint shells, including
the cases when either species of point is absent. -/
def ShellIntegral (K : MixedKernel) : Prop :=
  ∀ (k m : ℕ) (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor)
    (r : Fin k ⊕ Fin m → ℝ), Joint.DisjointRadii (Sum.elim x y) r →
    K k m x y A = ∫ φ, ∏ i, (data h p ha W).slot x y A (r i) i φ ∂(Probe.law η p).toMeasure

/-- The radius of the marked stress point is the first stress radius.
All other points keep their original radii on deleting the marked slot. -/
def MarkedPairing (K : MixedKernel) : Prop :=
  ∀ (k m : ℕ) (q : Point 2) (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor)
    (r : Fin (k+1) ⊕ Fin m → ℝ), Joint.DisjointRadii (Sum.elim (Fin.cons q x) y) r →
    let ρ := r (.inl 0)
    ∃ G ∈ localSpace (Probe.law η p) (Joint.exterior q ρ),
      (G =ᵐ[(Probe.law η p).toMeasure] fun φ =>
        ∏ i, (data h p ha W).slot x y A (r (Sum.map Fin.succ id i)) i φ) ∧
      ∀ H : Tensor, K (k+1) m (Fin.cons q x) y (Fin.cons H A) = (ρ^3)⁻¹ *
        ⟪W H, shell (Probe.scale h p) ρ
          (shiftLp ((Probe.full h p).isSubsequentialScalingLimit ha) (-q) G)⟫

variable {h p ha W} {K : MixedKernel}

theorem integral_of_represents (hc : Joint.Coherent (data h p ha W))
    (hK : Joint.Represents (data h p ha W) K) : ShellIntegral h p ha W K :=
  fun _ _ => hK.variable hc

theorem ShellIntegral.marked (hi : ShellIntegral h p ha W K)
    (hc : Joint.Coherent (data h p ha W)) : MarkedPairing h p ha W K := by
  intro k m q x y A r hr
  let ρ := r (.inl 0)
  let b : Fin k ⊕ Fin m → Fin (k+1) ⊕ Fin m := Sum.map Fin.succ id
  let F := fun i => (data h p ha W).slot x y A (r (b i)) i
  have hdist (i : Fin k ⊕ Fin m) : ρ + r (b i) < dist q (Sum.elim x y i) := by
    have hn : (Sum.inl 0 : Fin (k+1) ⊕ Fin m) ≠ b i := by
      cases i with
      | inl j => exact fun he => j.succ_ne_zero (Sum.inl.inj he.symm)
      | inr j => exact Sum.inl_ne_inr
    have he : Sum.elim (Fin.cons q x) y (b i) = Sum.elim x y i := by
      cases i <;> simp [b]
    simpa only [he, Sum.elim_inl, Fin.cons_zero] using hr.2 _ _ hn
  obtain ⟨G, hG, hlocal⟩ := bounded_product (μ := Probe.law η p) Finset.univ F
    (fun i => (hc.slot x y A i).bound _ (hr.1 (b i)))
  have hu : G ∈ localSpace (Probe.law η p) (Joint.exterior q ρ) :=
    hlocal _ (fun i _ => (hc.slot x y A i).far (hr.1 (b i)) (hdist i))
  refine ⟨G, hu, hG, fun H => ?_⟩
  rw [← stress_inner h p ha W q ρ H hu, hi _ _ _ _ _ r hr, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hG] with φ hφ
  simp only [Real.inner_apply, hφ, Fintype.prod_sum_type, F, Joint.ShellData.slot,
    Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    b, Sum.map_inl, Sum.map_inr, id_eq, ρ, mul_assoc]

end StressTensor.IsingIII.RadialSpin
end
