module

public import UniqueCFT.Lattice.PlaneInnerAction

/-! Interior multiplication is diagonal in the spin basis. Hence it
preserves all measured sites and both adjoints converge strongly on
the two-copy trial Hilbert space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Realization

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki Kosaki.Fiber QFTModel.Ising3D

set_option synthInstance.maxSize 1024

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {ν : CriticalState} {P : ℕ → Pair}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (M : Realization P ν μ E)

/-- The two tested spin records are evaluated on independent whole-plane samples. -/
def insideSample (n : ℕ) (ω : α) : Windows P n :=
  (readPattern (P n).first (observations M.copies n ω).1,
    readPattern (P n).second (observations M.copies n ω).2)

theorem innerAction_multiply {y : E →L[ℝ] E} (m : ∀ n, Windows P n → ℝ)
    (hb : ∀ n w, |m n w| ≤ 1) {g : α → ℝ}
    (ht : TendstoInMeasure μ (fun n ω => m n (M.insideSample n ω)) atTop g)
    (hy : ∀ a, M.embed (y a) =ᵐ[μ] fun ω => g ω * M.embed a ω) :
    M.InnerAction (fun n => Matrix.diagonal (m n)) y := by
  refine M.innerAction_of_scalar (fun n => Generator.multiply (m n) (hb n))
    ⟨Set.univ,dense_univ,fun a _ η hη => ?_⟩
  obtain ⟨f,hf⟩ := M.recover a
  let F n (x z : M.Record n) := m n (((M.coupled.chart n).e.symm (x,z)).2)
  let G n (x z : M.Record n) := F n x z * f n x z
  have hw (n) : (M.coupled.draw n).lift (G n) =ᵐ[μ] fun ω =>
      m n (M.insideSample n ω) * (M.coupled.draw n).lift (f n) ω := by
    filter_upwards [(M.coupled.draw n).lift_ae (G n), (M.coupled.draw n).lift_ae (f n)]
      with ω h₁ h₂
    rw [h₁,h₂]
    rfl
  have hm (n) : AEStronglyMeasurable (fun ω => m n (M.insideSample n ω)) μ :=
    ((M.coupled.draw n).measurable (F n)).aestronglyMeasurable
  have hg := l2_mul_of_measure zero_le_one hm
    (Eventually.of_forall fun n => ae_of_all _ fun _ => hb n _) hf hw ht (hy a)
  filter_upwards [Metric.tendsto_nhds.mp hf η hη, Metric.tendsto_nhds.mp hg η hη] with n h₁ h₂
  refine ⟨f n,h₁,?_⟩
  rw [Update.read_interior]
  have he : Update.scalar (Update.transposeChart (M.coupled.chart n))
      (Generator.multiply (m n) (hb n)).matrix (f n) = G n :=
    funext fun x => funext fun z => Update.scalar_diagonal _ _ _ x z
  rwa [he]

end UniqueCFT.StripWindow.Realization
end
