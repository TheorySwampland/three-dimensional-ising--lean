module

public import StressTensor.IsingIII.WardCharge.Conformal.Window
import Mathlib.Data.Matrix.Basis
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! A magnetic pair against moving spectators, with a polarization that
may depend continuously on the spectator stress positions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology
open MagneticPair

variable {K : MixedKernel} {Δ c : ℝ} {k m : ℕ} {x : Config 2 k} {y : Config 2 m}
    {q e f : Point 2}

/-- A finite matrix basis suffices to pass from fixed-polarization
continuity to simultaneous motion of every polarization. -/
theorem moving_tensor_continuousAt {X : Type*} [TopologicalSpace X] {a : X}
    {F : X → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => Tensor) ℝ}
    {A : X → Fin k → Tensor} (hF : ∀ B, ContinuousAt (fun u => F u B) a)
    (hA : Continuous A) : ContinuousAt (fun u => F u (A u)) a := by
  let B (r : Fin k → Fin 3 × Fin 3) (i : Fin k) := (Matrix.single (r i).1 (r i).2 1 : Tensor)
  have hexp (u : X) : F u (A u) = ∑ r : Fin k → Fin 3 × Fin 3,
      (∏ i, A u i (r i).1 (r i).2) * F u (B r) := by
    let H (i : Fin k) (b : Fin 3 × Fin 3) : Tensor :=
      A u i b.1 b.2 • Matrix.single b.1 b.2 1
    have he : (fun i => ∑ b, H i b) = A u := by
      funext i
      rw [Fintype.sum_prod_type]
      simp only [H, Matrix.smul_single, smul_eq_mul, mul_one]
      exact (Matrix.matrix_eq_sum_single _).symm
    have h := (F u).map_sum (α := fun _ => Fin 3 × Fin 3) H
    rw [he] at h
    exact h.trans (Finset.sum_congr rfl fun r _ =>
      (F u).map_smul_univ (fun i => A u i (r i).1 (r i).2) (B r))
  simp only [hexp, ContinuousAt]
  refine tendsto_finsetSum _ fun r _ => Tendsto.mul ?_ (hF (B r))
  exact tendsto_finsetProd _ fun i _ =>
    (((continuous_apply i).comp hA).matrix_elem (r i).1 (r i).2).tendsto a

/-- The cubic pair law is joint in positive radius, positions and the
polarizations prescribed as functions of the moving stress positions. -/
theorem tendsto_normalizedPair (hU : UniformFusion Δ K c) (hK : IsSmoothOffDiagonal K)
    (hs : IsSeparated (Fin.cons q x) y)
    {A : Config 2 k → Fin k → Tensor} (hA : Continuous A) (he : radius e = 1) (hf : radius f = 1) :
    Tendsto (fun w : ℝ × (Config 2 k × Config 2 m) =>
      (normalizedPair Δ K w.2.1 w.2.2 (A w.2.1) q e w.1 -
        normalizedPair Δ K w.2.1 w.2.2 (A w.2.1) q f w.1) / w.1 ^ 3)
      ((𝓝[>] 0) ×ˢ 𝓝 (x,y))
      (𝓝 (c * K (k+1) m (Fin.cons q x) y (Fin.cons (Primary.shear e f) (A x)))) := by
  let X := Config 2 k × Config 2 m
  let W : X → Config 2 k × Config 2 m × (Fin k → Tensor) := fun w => (w.1,w.2,A w.1)
  have hW : Continuous W :=
    continuous_fst.prodMk (continuous_snd.prodMk (hA.comp continuous_fst))
  obtain ⟨U, ⟨hn,hc⟩, hsep⟩ := (compact_basis_nhds (x,y)).mem_iff.mp (nearby_head hs)
  have hs' : ∀ b ∈ W '' U, IsSeparated (Fin.cons q b.1) b.2.1 := by
    rintro _ ⟨w, hw, rfl⟩
    exact hsep hw
  have hu := ((hU q _ (hc.image hW) hs' e f he hf).comp W).mono (Set.subset_preimage_image W U)
  let L (w : X) := c * K (k+1) m (Fin.cons q w.1) w.2 (Fin.cons (Primary.shear e f) (A w.1))
  have hL : ContinuousAt L (x,y) := by
    have hΦ : Continuous (fun w : X => ((Fin.cons q w.1 : Config 2 (k+1)),w.2)) :=
      (continuous_const.finCons (A := fun _ : Fin (k+1) => Point 2) continuous_fst).prodMk
        continuous_snd
    refine continuousAt_const.mul (moving_tensor_continuousAt
      (F := fun w : X => K (k+1) m (Fin.cons q w.1) w.2) ?_ ?_)
    · intro B
      exact ((hK _ _ B).continuousOn.continuousAt ((separated_open _ _).mem_nhds hs)).tendsto.comp
        (hΦ.tendsto (x,y))
    · exact continuous_const.finCons (A := fun _ : Fin (k+1) => Tensor)
        (hA.comp continuous_fst)
  exact tendsto_comp_of_locally_uniform_limit (F := fun w : ℝ × X => fun a : X =>
    (normalizedPair Δ K a.1 a.2 (A a.1) q e w.1 -
      normalizedPair Δ K a.1 a.2 (A a.1) q f w.1) / w.1 ^ 3)
    hL tendsto_snd fun s hs => ⟨U, hn, tendsto_fst.eventually (hu s hs)⟩

end StressTensor.IsingIII.WardCharge.Conformal
end
