module

public import StressTensor.Route.Pair.Origin
public import StressTensor.Route.Growth
import IsingI.Harnack.Cut
import NonzeroQFT.AtlasUpperCubeGeometry

/-! At any fixed mesh, the inner product of two exterior predictions
equals the spin pairing provided the two interior boxes do not touch
the opposite exterior layer. The layers themselves may touch. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Mixing UniqueCFT.Transfer UniqueCFT.Coupling
open UniqueCFT.Entropy UniqueCFT.Entropy.Kosaki
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (mem_translate)
open IsingI.Harnack (radius_triangle radius_symm coord_bound)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {o q : ℕ → Site} {s t ρ : ℝ} {j h k N : ℕ}
    {S T : Finset Site} {F G : SpinConfiguration → ℝ}

theorem inner_forecast (w : Realization ν p a μ)
    (hf : SpinLocal S F) (hg : SpinLocal T G)
    (hs : S ⊆ Kernel.inner a o s j) (ht : T ⊆ Kernel.inner a q t j)
    (hd : (⌊s / a j⌋₊ + 1) + (⌊t / a j⌋₊ + 1) ≤ latticeRadius (o j - q j)) :
    ⟪Kernel.forecast w o s j (Kernel.lift w j (Mirror.reading ν hf)),
      Kernel.forecast w q t j (Kernel.lift w j (Mirror.reading ν hg))⟫ =
      ∫ σ, F σ * G σ ∂ν.val.toMeasure := by
  have h₁ := recordPrediction_local ν.val S (Kernel.surface a o s j) F
  have h₂ := recordPrediction_local ν.val T (Kernel.surface a q t j) G
  have he := spin_projection_predicts (w.measure j) (Kernel.surface a o s j) hf
    (Kernel.lift_ae w j (Mirror.reading_ae ν hf))
  have he' := spin_projection_predicts (w.measure j) (Kernel.surface a q t j) hg
    (Kernel.lift_ae w j (Mirror.reading_ae ν hg))
  have hsep := separates_shell ν (o := o j) (s := ⌊s / a j⌋₊ + 1)
    (A := S) (B := Kernel.surface a q t j)
    (fun _ hi => Nat.lt_succ_of_le (Kernel.mem_inner.mp (hs hi))) (fun i hi => by
      have hv := radius_triangle (o j) i (q j)
      rw [radius_symm (o j) i, mem_shell.mp hi] at hv
      omega)
  have hsep' := separates_shell ν (o := q j) (s := ⌊t / a j⌋₊ + 1)
    (A := T) (B := S)
    (fun _ hi => Nat.lt_succ_of_le (Kernel.mem_inner.mp (ht hi))) (fun i hi => by
      have hv := radius_triangle (o j) i (q j)
      rw [radius_symm (o j) i] at hv
      have hb := Kernel.mem_inner.mp (hs hi)
      omega)
  rw [inner_of_sample (w.measure j) (Reads.measurable h₁) (Reads.measurable h₂) he he',
    recordPrediction_separated ν hsep hf h₂]
  have e := recordPrediction_separated ν hsep' hg hf
  simpa only [mul_comm _ (F _)] using e

theorem inner_shift (w : Realization ν p a μ)
    (hf : SpinLocal (box h) F) (hg : SpinLocal (box k) G)
    (ho : o j = axis N) (hh : h ≤ ⌊ρ / a j⌋₊) (hk : k ≤ ⌊ρ / a j⌋₊)
    (hn : 2 * (⌊ρ / a j⌋₊ + 1) ≤ N) :
    ⟪Kernel.lift w j (Mirror.forecast ν hf (ρ / a j)),
      Kernel.forecast w o ρ j (Kernel.lift w j (Mirror.reading ν (hg.shift (o j))))⟫ =
      ∫ σ, F σ * shiftReading (axis N) G σ ∂ν.val.toMeasure := by
  rw [← origin_forecast w j ρ hf hf, ← ho]
  refine inner_forecast w hf (hg.shift (o j)) ?_ ?_ ?_
  · intro i hi
    rw [Kernel.mem_inner, sub_zero]
    exact (mem_box_iff_latticeRadius_le.mp hi).trans hh
  · intro i hi
    exact Kernel.mem_inner.mpr ((mem_box_iff_latticeRadius_le.mp (mem_translate.mp hi)).trans hk)
  rw [radius_symm, sub_zero, ho]
  have h : N ≤ latticeRadius (axis (N : ℤ)) := by
    simpa [axis] using coord_bound (axis (N : ℤ)) 2
  omega

theorem inner_J (w : Realization ν p a μ) (ho : o j = axis N)
    (hr : 1 ≤ ⌊ρ / a j⌋₊) (hh : h ≤ ⌊ρ / a j⌋₊) (hk : k ≤ ⌊ρ / a j⌋₊)
    (hn : 2 * (⌊ρ / a j⌋₊ + 1) ≤ N) :
    ⟪Kernel.lift w j (Mirror.forecast ν (J_box h) (ρ / a j)),
      Kernel.forecast w o ρ j (Kernel.lift w j (Mirror.reading ν ((J_box k).shift (o j))))⟫ =
      axialPair ν 0 N h k := by
  rw [inner_shift w (J_box h) (J_box k) ho (max_le hr hh) (max_le hr hk) hn,
    shift_J, axialPair, show axis 0 = 0 by simp [axis]]

theorem inner_Jface (w : Realization ν p a μ) (ho : o j = axis N)
    (hr : 1 ≤ ⌊ρ / a j⌋₊) (hh : h ≤ ⌊ρ / a j⌋₊) (hk : k ≤ ⌊ρ / a j⌋₊)
    (hn : 2 * (⌊ρ / a j⌋₊ + 1) ≤ N) :
    ⟪Kernel.lift w j (Mirror.forecast ν (Jface_box h) (ρ / a j)),
      Kernel.forecast w o ρ j (Kernel.lift w j (Mirror.reading ν ((Jface_box k).shift (o j))))⟫ =
      facePair ν 0 N h k := by
  rw [inner_shift w (Jface_box h) (Jface_box k) ho (max_le hr hh) (max_le hr hk) hn,
    shift_Jface, facePair, show axis 0 = 0 by simp [axis]]

end StressTensor.Route
end
