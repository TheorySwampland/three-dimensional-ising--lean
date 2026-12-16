module

public import UniqueCFT.Analysis.Rigidity.Newton.CoverGrowth
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Positivity

/-! The union of a finite family of angular resolutions resolves
the whole interval. Only local boundedness of the function on the
larger interval is used in assembling the estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Metric Filter
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {L U M : ℝ} {m : ℕ} {f : (E × ℝ) × ℝ → ℝ}

omit [NormedSpace ℝ E] in
theorem angle_bound (hLU : L < U) (hf : ∀ u ∈ Icc L U, ContinuousAt f ((a,0),u)) :
    ∃ M ≥ (0:ℝ), ∀ᶠ q in 𝓝 (a,(0:ℝ)), ∀ u ∈ Icc L U, |f (q,u)| ≤ M := by
  have hc : ContinuousOn (fun u => |f ((a,0),u)|) (Icc L U) := by
    intro u hu
    exact ((hf u hu).comp (continuousAt_const.prodMk_nhds continuousAt_id)).abs.continuousWithinAt
  obtain ⟨u,_,hu⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hLU.le) hc
  refine ⟨|f ((a,0),u)|+1,by positivity,
    isCompact_Icc.eventually_forall_of_forall_eventually ?_⟩
  intro v hv
  have hv' : |f ((a,0),v)| < |f ((a,0),u)|+1 :=
    (hu hv).trans_lt (lt_add_one _)
  exact ((hf v hv).abs.eventually (gt_mem_nhds hv')).mono fun _ h => h.le

def Pattern.join {ι : Type*} [Fintype ι] {l t : ι → ℝ}
    (p : ∀ i, Pattern f a (l i) (t i) m)
    (hi : ∀ i, L ≤ l i ∧ t i ≤ U)
    (hc : ∀ u ∈ Icc L U, ∃ i, u ∈ Icc (l i) (t i))
    (hM : 0 ≤ M) (hf : ∀ᶠ q in 𝓝 (a,(0:ℝ)), ∀ u ∈ Icc L U, |f (q,u)| ≤ M) :
    Pattern f a L U m where
  B := Finset.univ.biUnion fun i => (p i).B
  branch b hb := by
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hb
    exact (p i).branch b h
  inside b hb := by
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hb
    exact Ioo_subset_Ioo (hi i).1 (hi i).2 ((p i).inside b h)
  estimates := by
    have hh := eventually_all.mpr fun i => (p i).growth hM hf
    obtain ⟨δ,hd,hδ⟩ := ((hh.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
    obtain ⟨C,h,hC⟩ := ((eventually_all.mpr hd).and (eventually_ge_atTop 1)).exists
    refine ⟨C,hC,δ,hδ,?_⟩
    intro y hy r hr u hu
    obtain ⟨i,hi⟩ := hc u hu
    have hs : (p i).B ⊆ Finset.univ.biUnion (fun i => (p i).B) :=
      fun _ hb => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hb⟩
    obtain ⟨⟨b,hb,he⟩,hg⟩ := h i y hy r hr u hi
    exact ⟨⟨b,hs hb,he⟩,fun z hz s hs' w hw K hk ht =>
      hg z hz s hs' w hw K hk fun b hb => ht b (hs hb)⟩

end UniqueCFT.Rigidity.Newton
end
