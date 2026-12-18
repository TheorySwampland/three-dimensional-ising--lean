module

public import StressTensor.Kernel.Main
public import StressTensor.Kernel.Witness

/-! The scalar magnetic-cylinder criterion for strong prediction of the
actual lattice insertion. There is no variance hypothesis on the raw
input, and no coupling choice enters the scalar hypothesis. -/

@[expose] public section
noncomputable section
namespace StressTensor.Kernel

open Filter MeasureTheory Metric QFTInfra.Foundation Submodule
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Mixing UniqueCFT.Transfer UniqueCFT.Coupling
open KernelScale (space)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {o : ℕ → Site} {z : Point 2} {b t M Δ : ℝ}
    {u : ℕ → Lp ℝ 2 (law μ)} {y : Lp ℝ 2 μ.toMeasure}
    {S : ℕ → Finset Site} {F : ℕ → SpinConfiguration → ℝ}

theorem ExteriorTests.strong
    (he : ExteriorTests ν p a F μ {w | t < dist w z} y)
    (r : Realization ν p a μ) (hs : IsScaleCovariant μ Δ)
    (ho : Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 z))
    (hb : 0 < b) (ht : b < t)
    (hf : ∀ n, SpinLocal (S n) (F n))
    (hF : ∀ n, u n =ᵐ[law μ] fun ω => F n (r.spin n ω))
    (hl : ∀ᶠ n in atTop, S n ⊆ inner a o b n)
    (hu : ∀ᶠ n in atTop, ‖forecast r o b n (u n)‖ ≤ M)
    (hy : y ∈ space μ {w | t < dist w z}) :
    Tendsto (fun n => forecast r o t n (u n)) atTop (𝓝 (bulkMap μ y)) := by
  let w n := forecast r o b n (u n)
  have hbd : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖w n‖) := ⟨M, hu⟩
  obtain ⟨C, hC⟩ := hbd.bddAbove_range
  have hb' (n) : ‖w n‖ ≤ C := hC (Set.mem_range_self _)
  have hm : ∀ᶠ n in atTop, u n ∈ spinSpace (r.measure n) (inner a o b n) :=
    hl.mono fun n h => mem_spin r ((hf n).mono h) (hF n)
  have := field_separable μ
  refine tendsto_of_subseq_tendsto fun k hk => ?_
  obtain ⟨l, x, hmono, _, hw⟩ := extract (bulkMap μ) (u := w ∘ k) (M := C) (fun n => hb' (k n))
  let i := k ∘ l
  have hi : Tendsto i atTop atTop := hk.comp hmono.tendsto_atTop
  have hwp : Weak (bulkMap μ)
      (fun n => forecast (r.comp hi) (o ∘ i) b n ((u ∘ i) n)) x := hw
  have hbnd (n) : ‖forecast (r.comp hi) (o ∘ i) b n ((u ∘ i) n)‖ ≤ C := hb' (i n)
  have iden := exterior_identification (r.comp hi) (o := o ∘ i) (u := u ∘ i)
    (ho.comp hi) hb ht (S := S ∘ i) (F := F ∘ i) (fun n => hf (i n)) (fun n => hF (i n))
    (hi.eventually hl) hbnd hwp hy (he.comp hi)
  have hp := (cubic (r.comp hi) hs).layers (o := o ∘ i) (u := u ∘ i)
    (ho.comp hi) hb ht hwp (Eventually.of_forall hbnd) (hi.eventually hm)
  rw [iden] at hp
  exact ⟨l, hp⟩

end StressTensor.Kernel
end
