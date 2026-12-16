module

public import UniqueCFT.Analysis.Rigidity.Velocity.AngularFamily
public import UniqueCFT.Analysis.Rigidity.Velocity.RatioIdentity
import Mathlib.Data.Fintype.Prod

/-! Each pair of chords has an auxiliary coordinate equal to its
clipped length ratio minus the limiting ratio in the chart. Use all
ratio identities and all auxiliary coordinates as simultaneous probes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Filter
open scoped Topology RealInnerProductSpace Classical

abbrev ChordPair (ι : Type*) := (ι × ι) × (ι × ι)
abbrev RatioChart (E ι : Type*) := (ι → E) × (ChordPair ι → ℝ)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {ε η C : ℝ} {p V : ι → E}

def ratios (p : ι → E) (a : ChordPair ι) :=
  scaleRatio ‖chord p a.1‖ ‖chord p a.2‖

def OrderedRates (ε η : ℝ) (p V : ι → E) :=
  ∀ a b, comparable ε η ‖chord p a‖ ‖chord p b‖
    (rate (chord p a) (chord V a)) (rate (chord p b) (chord V b))

namespace RatioChart

variable [Fintype ι]

def position (i : ι) : RatioChart E ι →L[ℝ] E :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)

def diff (a : ι × ι) : RatioChart E ι →L[ℝ] E := position a.2 - position a.1

def delta (a : ChordPair ι) : RatioChart E ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.snd ℝ _ _)

def test (c : ChordPair ι → ℝ) (a : ChordPair ι) : RatioChart E ι → ℝ :=
  identityTest (diff a.1) (diff a.2) (delta a) (c a)

def tests (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ChordPair ι → ℝ) : Finset (RatioChart E ι → ℝ) :=
  Finset.univ.image (fun a => ⇑(delta a)) ∪ Finset.univ.image (test c)

theorem analytic (c : ChordPair ι → ℝ) :
    ∀ f ∈ tests E c, AnalyticAt ℝ f 0 ∧ f 0 = 0 := by
  intro f hf
  rcases Finset.mem_union.mp hf with h|h
  · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(delta (E := E) a).analyticAt _,map_zero (delta (E := E) a)⟩
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
  exact identityTest_analytic _ _ _ _

theorem ordered (p V : RatioChart E ι) (c t : ChordPair ι → ℝ)
    (hε : 0 < ε) (hs : ∀ a, safeRatio C ε η (c a) (t a))
    (hr : ratios p.1 = t) (hc : p.2 = t - c)
    (hf : ∀ f ∈ tests E c, ∃ k ∈ Icc (1:ℝ) C, fderiv ℝ f p V = k*f p) :
    OrderedRates ε η p.1 V.1 := by
  intro a b
  have h₁ := hf _ (Finset.mem_union_left _ (Finset.mem_image_of_mem
    (fun u => ⇑(delta (E := E) u)) (Finset.mem_univ (a,b))))
  rw [(delta (E := E) (a,b)).hasFDerivAt.fderiv] at h₁
  have h₂ := hf _ (Finset.mem_union_right _ (Finset.mem_image_of_mem
    (test (E := E) c) (Finset.mem_univ (a,b))))
  have h₃ : c (a,b) + delta (a,b) p = t (a,b) := by
    change c (a,b) + p.2 (a,b) = t (a,b)
    rw [hc,Pi.sub_apply,add_comm,sub_add_cancel]
  exact identityTest_compare (A := diff (E := E) a) (B := diff (E := E) b)
    hε (hs (a,b)) (congrFun hr (a,b)) h₃ h₁ h₂

end RatioChart

end UniqueCFT.Rigidity.Velocity
end
