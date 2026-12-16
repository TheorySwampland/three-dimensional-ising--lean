module

public import UniqueCFT.Lattice.Report.Collar.Cauchy
public import UniqueCFT.Lattice.Transfer.Signed
import Mathlib.Tactic.Linarith

/-! Both directions use one intermediate wall. A Gaussian report may
read only its own side of the wall. Neither its random draw nor the
posterior needs to be coupled across scales. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

open ProbabilityTheory UniqueCFT.Transfer
open Entropy.Transfer (Averaging)
open Observation

open Entropy.Transfer (Separates Draw)

variable {ν : CriticalState} {A B S T H : Finset Site} {C ε : ℝ}

structure Wall (ν : CriticalState) (A B S T H : Finset Site) (C : ℝ) : Prop where
  positive : 0 < C
  inner : A ⊆ S
  outer : B ⊆ T
  cut : Separates ν.val S H T
  left : CrossRatioBound (pair ν.val H T) C
  right : CrossRatioBound (pair ν.val H S) C
  original : CrossRatioBound (pair ν.val S T) C
  middle : CrossRatioBound (pair ν.val A T) C
  smaller : CrossRatioBound (pair ν.val A B) C

theorem Wall.energy (w : Wall ν A B S T H C) :
    microscopicEnergy ν S T - microscopicEnergy ν A B ≤
      C * (loss ν.val (S \ A) A T + loss ν.val (T \ B) B A) := by
  have hi := microscopicEnergy_sub_le ν w.inner T (kernel_le_of_odds ν w.original)
  have ho := microscopicEnergy_sub_le ν w.outer A (C := C) (fun z => by
    rcases z with ⟨x,y⟩
    rw [kernel_comm]
    exact kernel_le_of_odds ν w.middle _)
  rw [microscopicEnergy_comm ν T A, microscopicEnergy_comm ν B A] at ho
  linarith only [hi, ho]

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {s : SpinConfiguration → E} {t : SpinConfiguration → F}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]

theorem Wall.test (w : Wall ν A B S T H C) (D : Draw μ (pair ν.val S T))
    (hs : UniqueCFT.Transfer.Reads S s) (ht : UniqueCFT.Transfer.Reads T t)
    (hl : ReportGap ν (S ∪ H) A H s ε) (hr : ReportGap ν (T ∪ H) H B t ε) :
    ∃ g : E → F → ℝ, Regular g ∧
      dist (vector (ν := ν) D) (C • feature (ν := ν) D s t g) ^ 2 ≤
        C * (loss ν.val (S \ A) A T + loss ν.val (T \ B) B A) + 2*C*(C*ε+C*ε) := by
  have hi := channel_of_reportGap hl w.inner Finset.subset_union_left Finset.subset_union_right
    hs w.cut w.positive w.left
  have ho := channel_of_reportGap hr.symm w.outer Finset.subset_union_left
    Finset.subset_union_right ht (reverse_separation (ν := ν) w.cut) w.positive w.right
  let f (a : Pattern A) (b : Pattern B) := Report.kernel ν A B (a,b) / C
  have hf (a : Pattern A) (b : Pattern B) : |f a b| ≤ 1 := by
    unfold f
    rw [abs_div, abs_of_pos w.positive,
      div_le_iff₀ w.positive, one_mul]
    exact kernel_le_of_odds ν w.smaller _
  have hh := hi.dist_sq D ho w.positive hf (fun _ _ => mul_div_cancel₀ _ w.positive.ne')
  exact ⟨_, ⟨smoothPair_bound hf, smoothPair_shift hf⟩, hh.trans (add_le_add_left w.energy _)⟩

end UniqueCFT.Report.Collar
end
