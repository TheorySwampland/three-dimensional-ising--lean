module

public import UniqueCFT.Lattice.Strip.Window.Extraction
public import UniqueCFT.Lattice.Strip.Window.Four

/-! Passing successively to four kernel limits, then choosing a common
subsequence over countably many resolutions. Limits are transported
through cofinal reindexings without changing the probability space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
/-- Every initial subsequence admits a further sequence with the
specified property. -/
def Extracts (P : (ℕ → ℕ) → Prop) : Prop :=
  ∀ k : ℕ → ℕ, StrictMono k → ∃ l : ℕ → ℕ, StrictMono l ∧ P (k ∘ l)

/-- Stability under eventual agreement with a cofinal reindexing. -/
def Retained (P : (ℕ → ℕ) → Prop) : Prop :=
  ∀ {k l d : ℕ → ℕ}, P k → Tendsto l atTop atTop → k ∘ l =ᶠ[atTop] d → P d

variable {P Q : (ℕ → ℕ) → Prop}

theorem Extracts.and (h : Extracts P) (g : Extracts Q) (hs : Retained P) :
    Extracts (fun k => P k ∧ Q k) := by
  intro k hk
  obtain ⟨l, hl, hp⟩ := h k hk
  obtain ⟨m, hm, hq⟩ := g (k ∘ l) (hk.comp hl)
  exact ⟨l ∘ m, hl.comp hm, hs hp hm.tendsto_atTop EventuallyEq.rfl, hq⟩

theorem Extracts.map (h : Extracts P) (hg : ∀ k, P k → Q k) : Extracts Q := by
  intro k hk
  obtain ⟨l, hl, hp⟩ := h k hk
  exact ⟨l, hl, hg _ hp⟩

theorem Retained.and (h : Retained P) (g : Retained Q) :
    Retained (fun k => P k ∧ Q k) :=
  fun hp hl he => ⟨h hp.1 hl he, g hp.2 hl he⟩

theorem Extracts.all {R : ℕ → (ℕ → ℕ) → Prop}
    (hr : ∀ i, Extracts (R i)) (hs : ∀ i, Retained (R i)) :
    Extracts (fun k => ∀ i, R i k) := by
  intro k hk
  obtain ⟨d, hd, h⟩ := simultaneous (fun i l => R i (k ∘ l))
    (fun i l hl => hr i _ (hk.comp hl))
  refine ⟨d, hd, fun i => ?_⟩
  obtain ⟨u, v, hu, hv, he⟩ := h i
  exact hs i hu hv (he.mono fun _ hn => congrArg k hn)

namespace Likelihood

variable {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {ν : ProbabilityMeasure (ι → Bool)} {μ : Measure Ω} {σ : ℕ → Ω → (ι → Bool)}
    {S L R F : ℕ → Finset ι}

theorem retained_limit (μ : Measure Ω) (f : ℕ → Ω → ℝ) :
    Retained (fun k => PositiveLimit μ (f ∘ k)) := by
  intro k l d hk hl he
  obtain ⟨x, hx, hp⟩ := hk
  exact ⟨x, (hx.comp hl).congr' (he.mono fun _ hn =>
    Eventually.of_forall fun ω => congrArg (fun i => f i ω) hn) EventuallyEq.rfl, hp⟩

def AlongKernel (ν : ProbabilityMeasure (ι → Bool)) (μ : Measure Ω)
    (σ : ℕ → Ω → (ι → Bool)) (A B : ℕ → Finset ι) : Prop :=
  Extracts (fun k => KernelLimit ν μ (σ ∘ k) (A ∘ k) (B ∘ k))

theorem retained_kernel (ν : ProbabilityMeasure (ι → Bool)) (μ : Measure Ω)
    (σ : ℕ → Ω → (ι → Bool)) (A B : ℕ → Finset ι) :
    Retained (fun k => KernelLimit ν μ (σ ∘ k) (A ∘ k) (B ∘ k)) :=
  retained_limit μ (fun n x => kernel ν (A n) (B n) (σ n x))

theorem retained_four (ν : ProbabilityMeasure (ι → Bool)) (μ : Measure Ω)
    (σ : ℕ → Ω → (ι → Bool)) (S L R F : ℕ → Finset ι) :
    Retained (fun k => Four ν μ (σ ∘ k) (S ∘ k) (L ∘ k) (R ∘ k) (F ∘ k)) := by
  intro k l d hk hl he
  exact ⟨retained_kernel ν μ σ (fun n => S n ∪ L n) (fun n => R n ∪ F n) hk.full hl he,
    retained_kernel ν μ σ L R hk.middle hl he,
    retained_kernel ν μ σ (fun n => S n ∪ L n) R hk.left hl he,
    retained_kernel ν μ σ L (fun n => R n ∪ F n) hk.right hl he⟩

theorem along_four
    (ha : AlongKernel ν μ σ (fun n => S n ∪ L n) (fun n => R n ∪ F n))
    (hb : AlongKernel ν μ σ L R) (hc : AlongKernel ν μ σ (fun n => S n ∪ L n) R)
    (hd : AlongKernel ν μ σ L (fun n => R n ∪ F n)) :
    Extracts (fun k => Four ν μ (σ ∘ k) (S ∘ k) (L ∘ k) (R ∘ k) (F ∘ k)) := by
  have h₁ := Extracts.and hc hd (retained_kernel ν μ σ _ _)
  have h₂ := Extracts.and hb h₁ (retained_kernel ν μ σ _ _)
  have h₃ := Extracts.and ha h₂ (retained_kernel ν μ σ _ _)
  exact h₃.map fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

end Likelihood

end UniqueCFT.StripWindow
end
