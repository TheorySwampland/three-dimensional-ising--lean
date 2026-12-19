module

public import StressTensor.IsingIII.WardCharge.Conformal.Action
public import StressTensor.IsingIII.WardCharge.Conformal.Magnetic

/-! The purely magnetic case of the local conformal Ward identity,
for arbitrary constant values of the cutoff near the insertions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}
    {m : ℕ} {χ : RealTest} {g : Generator} {y : Config 2 m}

private theorem magnetic_drift (g : Generator) (hc : HasCompactSupport (χ : Point 2 → ℝ))
    (y : Config 2 m) :
    motion (field g χ hc) y = (drift g χ ((Fin.elim0 : Config 2 0), y)).2 := by
  funext i j
  exact mul_comm _ _

private theorem magnetic_weight (g : Generator) (hc : HasCompactSupport (χ : Point 2 → ℝ))
    (hy : ConstantNear χ y) (Δ : ℝ) :
    Δ / 3 * (∑ i, divergence (field g χ hc) (y i)) =
      weight Δ g χ (Fin.elim0 : Config 2 0) y := by
  have hd (i : Fin m) : divergence (field g χ hc) (y i) = 3 * (χ (y i) * dilation g (y i)) := by
    obtain ⟨b,hb⟩ := hy i
    rw [divergence_local g hc hb, hb.eq_of_nhds, mul_assoc]
  simp only [weight, hd, ← Finset.mul_sum, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
    zero_add]
  ring

theorem magnetic_localWard (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    LocalWard Δ T.kernel 0 := by
  intro m x y hs A g χ hc hx hy
  have he : x = Fin.elim0 := funext fun i => Fin.elim0 i
  have ha : A = Fin.elim0 := funext fun i => Fin.elim0 i
  subst x A
  have hi := (separated_iff.mp hs).2.1
  have hw := separated_window hs hx hy g
  have hD := (magnetic_smooth hT.magnetic hi).differentiableAt (by simp)
  have heq : value (k := 0) (m := m) T.kernel Fin.elim0 =
      magneticKernel T.kernel m ∘ Prod.snd := by
    funext z
    have hz : z.1 = Fin.elim0 := funext fun i => Fin.elim0 i
    simp only [value, hz, Function.comp_apply, magneticKernel]
  rw [charge_action hT g hc hi hw, action, magnetic_drift g hc, magnetic_weight g hc hy,
    localAction, potential, heq, fderiv_comp _ hD differentiableAt_snd, fderiv_snd]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

end StressTensor.IsingIII.WardCharge.Conformal
end
