module

public import UniqueCFT.Lattice.PlaneRecordAction
public import UniqueCFT.Lattice.Strip.Window.Multiplier

/-! Bounded multiplication on untouched spins of both samples and on
their measured windows. Convergence in measure on the original sample
space suffices for strong approximation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki Kosaki.Fiber QFTModel.Ising3D

set_option synthInstance.maxSize 1024

namespace Buffer

variable {p : Pair} {S L : Type*} (b : Buffer p)

/-- The observed label in the two windows accompanies the untouched spins. -/
def observeLabel (k : (Pattern p.first × Pattern p.second) ≃ S × L)
    (x : (PlaneSite → Bool) × (PlaneSite → Bool)) : b.Off × L :=
  (b.observeOff x, (k (readPattern p.first x.1, readPattern p.second x.2)).2)

theorem observeLabel_read (ν : CriticalState) (k : (Pattern p.first × Pattern p.second) ≃ S × L)
    (x : (PlaneSite → Bool) × (PlaneSite → Bool)) :
    b.observeLabel k x =
      let u := (Update.labelChart k (b.chart ν)).e.symm
        (readPattern b.volume x.1, readPattern b.volume x.2)
      (b.exterior u.1.1, u.1.2) := by
  rw [Update.labelChart_symm]
  dsimp only
  rw [exterior_read, windows_read]
  rfl

end Buffer

namespace Realization

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {ν : CriticalState} {P : ℕ → Pair}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S L : ℕ → Type*} [∀ n, Fintype (L n)] [∀ n, DecidableEq (L n)]
    (M : Realization P ν μ E) (k : ∀ n, Windows P n ≃ S n × L n)

theorem labelAction_multiply {y : E →L[ℝ] E} (m : ∀ n, (M.buffer n).Off × L n → ℝ)
    (hb : ∀ n w, |m n w| ≤ 1) {g : α → ℝ}
    (ht : TendstoInMeasure μ (fun n ω =>
      m n ((M.buffer n).observeLabel (k n) (observations M.copies n ω))) atTop g)
    (hy : ∀ a, M.embed (y a) =ᵐ[μ] fun ω => g ω * M.embed a ω) :
    M.LabelAction k y := by
  let u (n) (w : M.Alphabet n × L n) := m n ((M.buffer n).exterior w.1, w.2)
  let F n (a b : M.Record n) :=
    u n (((Update.labelChart (k n) (M.coupled.chart n)).e.symm (a,b)).1)
  have he (n) (ω : α) :
      m n ((M.buffer n).observeLabel (k n) (observations M.copies n ω)) =
        F n ((M.coupled.draw n).left ω) ((M.coupled.draw n).right ω) := by
    rw [Buffer.observeLabel_read _ ν]
    rfl
  simp_rw [he] at ht
  refine M.labelAction_of_scalar (fun n l => Generator.multiply (fun w => u n (w,l))
    (fun _ => hb n _)) ?_
  intro a
  obtain ⟨f,hf⟩ := M.recover a
  refine ⟨f, hf, ?_⟩
  let G n (x z : M.Record n) := F n x z * f n x z
  have hw (n) : (M.coupled.draw n).lift (G n) =ᵐ[μ] fun ω =>
      F n ((M.coupled.draw n).left ω) ((M.coupled.draw n).right ω) *
        (M.coupled.draw n).lift (f n) ω := by
    filter_upwards [(M.coupled.draw n).lift_ae (G n), (M.coupled.draw n).lift_ae (f n)]
      with ω h₁ h₂
    rw [h₁,h₂]
  have hg := l2_mul_of_measure zero_le_one
    (fun n => ((M.coupled.draw n).measurable (F n)).aestronglyMeasurable)
    (Eventually.of_forall fun n => ae_of_all _ fun _ => hb n _) hf hw ht (hy a)
  refine hg.congr fun n => ?_
  congr 1
  refine Eq.symm ((Update.read_exterior_multiply (k n) (M.coupled.chart n) (u n)
    (Update.encode _ (f n))).trans ?_)
  rw [Update.read_encode]
  exact funext fun x => funext fun z => Update.scalar_diagonal _ _ _ x z

end Realization
end UniqueCFT.StripWindow
end
