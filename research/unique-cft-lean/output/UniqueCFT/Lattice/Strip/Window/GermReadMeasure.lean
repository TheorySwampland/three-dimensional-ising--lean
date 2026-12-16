module

public import UniqueCFT.Lattice.Strip.Window.Multiplier

/-! Exterior multipliers require convergence in measure only. This
preserves the original coupling even when different observations have
different almost-surely convergent subsequences. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D

set_option synthInstance.maxSize 512

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

theorem lift_mul_of_measure {A B : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    {T : ∀ n, A n → B n → ℝ} (D : ∀ n, Entropy.Transfer.Draw μ (T n))
    (f m : ∀ n, A n → B n → ℝ) {x y : Lp ℝ 2 μ} {g : α → ℝ}
    (hm : ∀ n a b, |m n a b| ≤ 1)
    (hf : Tendsto (fun n => (D n).lift (f n)) atTop (𝓝 x))
    (ht : TendstoInMeasure μ (fun n ω => m n ((D n).left ω) ((D n).right ω)) atTop g)
    (hy : y =ᵐ[μ] fun ω => g ω * x ω) :
    Tendsto (fun n => (D n).lift (fun a b => m n a b * f n a b)) atTop (𝓝 y) := by
  refine l2_mul_of_measure zero_le_one
    (m := fun n ω => m n ((D n).left ω) ((D n).right ω))
    (fun n => ((D n).measurable (m n)).aestronglyMeasurable)
    (.of_forall fun n => .of_forall fun _ => hm n _ _) hf ?_ ht hy
  intro n
  filter_upwards [(D n).lift_ae (fun a b => m n a b * f n a b),
    (D n).lift_ae (f n)] with ω h₁ h₂
  rw [h₁, h₂]

namespace Realization

variable {ν : CriticalState} {P : ℕ → Pair}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Realization P ν μ E) {y : E →L[ℝ] E}

theorem approximates_multiply_measure (m : ∀ n, (L.buffer n).Off → ℝ)
    (hb : ∀ n w, |m n w| ≤ 1) {g : α → ℝ}
    (hm : TendstoInMeasure μ
      (fun n ω => m n ((L.buffer n).observeOff (observations L.copies n ω))) atTop g)
    (hy : ∀ a, L.embed (y a) =ᵐ[μ] fun ω => g ω * L.embed a ω) :
    L.Approximates (fun n => (L.buffer n).multiply (m n) (hb n)) y := by
  refine ⟨Set.univ, dense_univ, ?_⟩
  intro a _ η hη
  obtain ⟨f, hf⟩ := L.recover a
  let F (n) (x z : L.Record n) :=
    m n ((L.buffer n).exterior (((L.coupled.chart n).e.symm (x, z)).1))
  have ht : TendstoInMeasure μ
      (fun n ω => F n ((L.coupled.draw n).left ω) ((L.coupled.draw n).right ω)) atTop g := by
    refine hm.congr_left fun n => .of_forall fun ω => ?_
    exact congrArg (m n) ((L.buffer n).exterior_read ν _ _).symm
  have hu := lift_mul_of_measure L.coupled.draw f F (fun n _ _ => hb n _) hf ht (hy a)
  filter_upwards [Metric.tendsto_nhds.mp hf η hη, Metric.tendsto_nhds.mp hu η hη]
    with n hn hn'
  refine ⟨f n, hn, ?_⟩
  have he : Update.scalar (L.coupled.chart n) ((L.buffer n).multiply (m n) (hb n)).matrix (f n) =
      fun x z => F n x z * f n x z := by
    funext x z
    exact Update.scalar_diagonal (L.coupled.chart n) (m n ∘ (L.buffer n).exterior) (f n) x z
  rwa [he]

end Realization
end UniqueCFT.StripWindow
end
