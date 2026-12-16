module

public import UniqueCFT.Entropy.Kosaki.GermSup
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Cylinder measurements for three records on a single law. The
records do not need to be independent or even have disjoint supports. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki Set Submodule MeasurableSpace

namespace Density

structure Triple {Ω : Type*} (M N R : MeasurableSpace Ω) where
  l : Set Ω
  r : Set Ω
  h : Set Ω
  ml : MeasurableSet[M] l
  mr : MeasurableSet[N] r
  mh : MeasurableSet[R] h

namespace Triple

variable {Ω : Type*} {M N R : MeasurableSpace Ω}

def event (t : Triple M N R) := t.h ∩ (t.l ∩ t.r)

theorem measurable (t : Triple M N R) : MeasurableSet[M ⊔ N ⊔ R] t.event :=
  ((show R ≤ M ⊔ N ⊔ R from le_sup_right) _ t.mh).inter
    (((show M ≤ M ⊔ N ⊔ R from le_sup_of_le_left le_sup_left) _ t.ml).inter
      ((show N ≤ M ⊔ N ⊔ R from le_sup_of_le_left le_sup_right) _ t.mr))

theorem generates (M N R : MeasurableSpace Ω) :
    generateFrom (Set.range (event (M := M) (N := N) (R := R))) = M ⊔ N ⊔ R := by
  refine le_antisymm (generateFrom_le ?_) (sup_le (sup_le ?_ ?_) ?_)
  · rintro _ ⟨t, rfl⟩
    exact t.measurable
  · intro s hs
    exact measurableSet_generateFrom ⟨⟨s, univ, univ, hs, MeasurableSet.univ,
      MeasurableSet.univ⟩, by simp [event]⟩
  · intro s hs
    exact measurableSet_generateFrom ⟨⟨univ, s, univ, MeasurableSet.univ, hs,
      MeasurableSet.univ⟩, by simp [event]⟩
  · intro s hs
    exact measurableSet_generateFrom ⟨⟨univ, univ, s, MeasurableSet.univ, MeasurableSet.univ,
      hs⟩, by simp [event]⟩

theorem pi (M N R : MeasurableSpace Ω) :
    IsPiSystem (Set.range (event (M := M) (N := N) (R := R))) := by
  rintro _ ⟨t, rfl⟩ _ ⟨s, rfl⟩ _
  refine ⟨⟨t.l ∩ s.l, t.r ∩ s.r, t.h ∩ s.h, t.ml.inter s.ml, t.mr.inter s.mr, t.mh.inter s.mh⟩, ?_⟩
  ext x
  simp only [event, mem_inter_iff]
  tauto

variable [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hm : M ⊔ N ⊔ R ≤ mΩ)

def vector (t : Triple M N R) : Lp ℝ 2 μ :=
  indicatorConstLp 2 (hm _ t.measurable) (measure_ne_top μ _) (1 : ℝ)

theorem total : lpMeas ℝ ℝ (M ⊔ N ⊔ R) 2 μ ≤
    (Submodule.span ℝ (Set.range (vector μ hm))).topologicalClosure := by
  refine lpMeas_le_of_pi hm (generates M N R) (pi M N R)
    ⟨⟨univ,univ,univ,MeasurableSet.univ,MeasurableSet.univ,MeasurableSet.univ⟩,
      by simp [event]⟩ ?_
  rintro _ ⟨t, rfl⟩ _
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self t))

theorem approximate {x : Lp ℝ 2 μ} (hx : x ∈ lpMeas ℝ ℝ (M ⊔ N ⊔ R) 2 μ)
    {ε : ℝ} (hε : 0 < ε) : ∃ (m : ℕ) (t : Fin m → Triple M N R) (c : Fin m → ℝ),
      dist x (∑ i, c i • vector μ hm (t i)) < ε := by
  classical
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (total μ hm hx) ε hε
  obtain ⟨l, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  let e := (Fintype.equivFin l.support).symm
  refine ⟨_, fun i => (e i).val, fun i => l (e i).val, ?_⟩
  rw [Finsupp.sum, ← Finset.sum_attach] at hxy
  rw [e.sum_comp (fun t => l t.val • vector μ hm t.val)]
  exact hxy

end Triple

end Density


end UniqueCFT.StripWindow
end
