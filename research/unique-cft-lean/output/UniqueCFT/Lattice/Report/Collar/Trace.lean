module

public import UniqueCFT.Lattice.Report.Collar.Vector
public import UniqueCFT.Lattice.Transfer.Reading
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The same moving test is evaluated on an independent pair and on one
critical copy. Both representations are exact at every lattice scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

open ProbabilityTheory UniqueCFT.Transfer
open Entropy.Transfer (Averaging)
open Observation

open Entropy.Transfer (Draw density integral_test row_pair col_pair)
open Filter
open scoped RealInnerProductSpace Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : CriticalState} {Z : Copies μ ν} {S T : ℕ → Finset Site}
    {E F : Type*} {s : ℕ → SpinConfiguration → E} {t : ℕ → SpinConfiguration → F}

def remoteVector (Z : Copies μ ν) (S T : ℕ → Finset Site) (n : ℕ) : Lp ℝ 2 μ :=
  vector (ν := ν) (Z.draw ν S T n)

def testVector (Z : Copies μ ν) (S T : ℕ → Finset Site)
    (s : ℕ → SpinConfiguration → E) (t : ℕ → SpinConfiguration → F)
    (n : ℕ) (g : E → F → ℝ) : Lp ℝ 2 μ :=
  feature (ν := ν) (Z.draw ν S T n) (s n) (t n) g

def readingAt (A : Finset Site) (s : SpinConfiguration → E) (σ : SpinConfiguration) : E :=
  UniqueCFT.Transfer.record s (readPattern A σ)

/-- The choice of the second sample distinguishes joint and independent
pairing. All evaluations are finite even on the first few scales. -/
def evaluate (Z : Copies μ ν) (S T : ℕ → Finset Site)
    (s : ℕ → SpinConfiguration → E) (t : ℕ → SpinConfiguration → F)
    (j : SpinConfiguration × SpinConfiguration → SpinConfiguration)
    (n : ℕ) (g : E → F → ℝ) (ω : Ω) : ℝ :=
  g (readingAt (S n) (s n) (Z.sample n ω).1) (readingAt (T n) (t n) (j (Z.sample n ω)))

theorem testVector_ae (Z : Copies μ ν) (S T : ℕ → Finset Site)
    (s : ℕ → SpinConfiguration → E) (t : ℕ → SpinConfiguration → F)
    (n : ℕ) (g : E → F → ℝ) :
    testVector Z S T s t n g =ᵐ[μ] evaluate Z S T s t Prod.snd n g :=
  (Z.draw ν S T n).lift_ae (fun a b => signalPair (S n) (T n) (s n) (t n) g (a,b))

omit [IsProbabilityMeasure μ] in
theorem joint_measurable (Z : Copies μ ν) (S T : ℕ → Finset Site)
    (s : ℕ → SpinConfiguration → E) (t : ℕ → SpinConfiguration → F)
    (n : ℕ) (g : E → F → ℝ) :
    Measurable (evaluate Z S T s t Prod.fst n g) :=
  (Entropy.Transfer.measurable_test (S n) (T n)
    (fun a b => signalPair (S n) (T n) (s n) (t n) g (a,b))).comp
    (firstSample_law Z n).measurable

theorem inner_testVector (Z : Copies μ ν) (S T : ℕ → Finset Site)
    (s : ℕ → SpinConfiguration → E) (t : ℕ → SpinConfiguration → F)
    (n : ℕ) (g : E → F → ℝ) :
    ⟪remoteVector Z S T n, testVector Z S T s t n g⟫ =
      ∫ ω, evaluate Z S T s t Prod.fst n g ω ∂μ := by
  let q (a : Pattern (S n)) (b : Pattern (T n)) := signalPair (S n) (T n) (s n) (t n) g (a,b)
  let h (σ : SpinConfiguration) := q (readPattern (S n) σ) (readPattern (T n) σ)
  have hm : Measurable h := Entropy.Transfer.measurable_test _ _ q
  refine (vector_inner (ν := ν) (Z.draw ν S T n) q).trans ?_
  change (∫ σ, h σ ∂ν.val.toMeasure) = ∫ ω, h (firstSample Z n ω) ∂μ
  rw [← integral_map (firstSample_law Z n).measurable.aemeasurable
    hm.aestronglyMeasurable, (firstSample_law Z n).map_eq]

theorem remote_bound {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ n in atTop, CrossRatioBound (pair ν.val (S n) (T n)) C) (Z : Copies μ ν) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, |remoteVector Z S T n ω| ≤ C := by
  have ha : ∀ᵐ ω ∂μ, ∀ n, CrossRatioBound (pair ν.val (S n) (T n)) C →
      |remoteVector Z S T n ω| ≤ C := by
    rw [ae_all_iff]
    intro n
    by_cases hn : CrossRatioBound (pair ν.val (S n) (T n)) C
    · exact ((Z.draw ν S T n).density_bounds (Entropy.Transfer.pair_nonneg ν.val)
        (Entropy.Transfer.sum_pair ν.val _ _) hc hn).mono fun _ hω _ => hω.2
    exact ae_of_all _ fun _ he => (hn he).elim
  exact ha.mono fun _ hω => h.mono fun n hn => hω n hn

end UniqueCFT.Report.Collar
end
