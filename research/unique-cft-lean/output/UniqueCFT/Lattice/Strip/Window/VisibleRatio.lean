module

public import UniqueCFT.Lattice.Strip.Window.VisibleBound
public import UniqueCFT.Lattice.Strip.Window.Omitted
import Mathlib.Tactic.Positivity

/-! Factorization of the uncut limit through the limiting record.
First pass four unconditioned kernels through the fixed cut, then use
a closed subspace of L² to remove the cut at arbitrarily small cost. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
namespace Likelihood

variable {ι Ω : Type*} [DecidableEq ι] {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ν : ProbabilityMeasure (ι → Bool)} {σ : ℕ → Ω → (ι → Bool)}
    {S E L R F : ℕ → Finset ι} {C : ℝ}

def VisibleKernel (ν : ProbabilityMeasure (ι → Bool)) (μ : Measure Ω) (m : MeasurableSpace Ω)
    (σ : ℕ → Ω → (ι → Bool)) (A B : ℕ → Finset ι) : Prop :=
  @Visible Ω mΩ μ m (fun n ω => kernel ν (A n) (B n) (σ n ω))

def VisibleRatio (ν : ProbabilityMeasure (ι → Bool)) (μ : Measure Ω) (m : MeasurableSpace Ω)
    (σ : ℕ → Ω → (ι → Bool)) (S E F : ℕ → Finset ι) : Prop :=
  @Visible Ω mΩ μ m (fun n ω => ratio ν (S n) (E n) (F n) (σ n ω))

theorem visible_four (hp : Positive ν) (hm : ∀ n, Measurable (σ n))
    (h₁ : VisibleKernel ν μ m σ (fun n => S n ∪ L n) (fun n => R n ∪ F n))
    (h₂ : VisibleKernel ν μ m σ L R)
    (h₃ : VisibleKernel ν μ m σ (fun n => S n ∪ L n) R)
    (h₄ : VisibleKernel ν μ m σ L (fun n => R n ∪ F n)) :
    VisibleRatio ν μ m σ S (fun n => L n ∪ R n) F := by
  have hk (A B : ℕ → Finset ι) (n : ℕ) :
      Measurable (fun ω => kernel ν (A n) (B n) (σ n ω)) :=
    (measurable_kernel ν _ _).comp (hm n)
  let A := fun n => S n ∪ L n
  let B := fun n => R n ∪ F n
  have m₁ n := (hk A B n).mul (hk L R n)
  have m₂ n := (hk A R n).mul (hk L B n)
  have hu := Visible.mul h₁ h₂ (fun n => (m₁ n).aestronglyMeasurable)
  have hv := Visible.mul h₃ h₄ (fun n => (m₂ n).aestronglyMeasurable)
  refine (hu.div hv (fun n => ((m₁ n).div (m₂ n)).aestronglyMeasurable)).congr ?_
  exact .of_forall fun n => .of_forall fun ω =>
    (four hp (S n) (L n) (R n) (F n) (σ n ω)).symm

/-- Small omitted variation and observable fixed-cut likelihoods suffice
for an observable uncut likelihood on the full scale sequence. -/
theorem visible_ratio (hm : m ≤ mΩ) (hp : Positive ν)
    (hσ : ∀ n, MeasurePreserving (σ n) μ ν.toMeasure) (hc : 0 < C) (hb : Bounded ν S F C)
    (h : ∀ δ : ℝ, 0 < δ → ∃ A B : ℕ → Finset ι,
      VisibleRatio ν μ m σ S A F ∧ ∀ᶠ n in atTop,
      E n = A n ∪ B n ∧ Disjoint (S n) (B n) ∧
      ∀ (K : Finset ι) (z : Pattern K), variation (PinnedLaw ν z) (B n) (S n) ≤ δ) :
    VisibleRatio ν μ m σ S E F := by
  let r (A : ℕ → Finset ι) (n : ℕ) := ratio ν (S n) (A n) (F n) ∘ σ n
  have hr (A : ℕ → Finset ι) (n) : MemLp (r A n) 2 μ :=
    (mem_ratio ν _ _ _).comp_measurePreserving (hσ n)
  have hu (A) : ∀ᶠ n in atTop, ∀ ω, |r A n ω| ≤ C := by
    filter_upwards [hb] with n hn
    intro ω
    rw [show r A n ω = ratio ν (S n) (A n) (F n) (σ n ω) from rfl,
      abs_of_pos (ratio_pos hp _ _ _ _)]
    exact (hn _ _).2
  refine (visible_bound hm (hr E) hc (hu E) ?_).elim ?_
  · intro δ hδ
    obtain ⟨A, B, hf, he⟩ := h (δ / (2 * C)) (by positivity)
    refine ⟨r A, hr A, hf, hu A, ?_⟩
    filter_upwards [he, hb] with n hn hbn
    obtain ⟨heq, hd, hv⟩ := hn
    let g (x) := |ratio ν (S n) (E n) (F n) x - ratio ν (S n) (A n) (F n) x|
    have hg : Measurable g := ((measurable_ratio ν _ _ _).sub (measurable_ratio ν _ _ _)).abs
    change (∫ ω, g (σ n ω) ∂μ) ≤ δ
    rw [← integral_map (hσ n).measurable.aemeasurable hg.aestronglyMeasurable, (hσ n).map_eq]
    unfold g
    rw [heq]
    exact (remove_band hp hd (fun x => (hbn _ x).2) (fun x => (hbn _ x).2)
      (hv _) (hv _)).trans_eq (mul_div_cancel₀ _ (by positivity))
  · rintro v ⟨hv, _, ht⟩
    have hl := limit_bounds ht (hb.mono fun n hn ω => hn (E n) (σ n ω))
    exact Visible.of_ae hv ht
      (hl.mono fun _ hω => pos_of_mul_pos_right (zero_lt_one.trans_le hω.1) hc.le)

end Likelihood

end UniqueCFT.StripWindow
end
