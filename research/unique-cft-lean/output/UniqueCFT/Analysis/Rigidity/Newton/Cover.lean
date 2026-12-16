module

public import UniqueCFT.Analysis.Rigidity.Newton.CoverJoin
public import UniqueCFT.Analysis.Rigidity.Newton.CoverMono

/-! Local resolutions on arbitrary relative angular neighborhoods
lead to one pattern on the full sector, at frequently many observed
parameter values. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Metric Filter
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem covered {f : (E × ℝ) × ℝ → ℝ} {a : E} {L U : ℝ} {A : Set E} {m : ℕ}
    (ha : a ∈ A) (hLU : L < U)
    (hf : ∀ u ∈ Icc L U, AnalyticAt ℝ f ((a,0),u))
    (hloc : ∀ u ∈ Icc L U, ∃ l w, l ∈ Icc L U ∧ w ∈ Icc L U ∧ l < w ∧
      Icc l w ∈ 𝓝[Icc L U] u ∧
      ∀ᶠ y in 𝓝 a, y ∈ A → ∃ᶠ z in 𝓝 y, z ∈ A ∧ Nonempty (Pattern f z l w m)) :
    ∃ᶠ y in 𝓝 a, y ∈ A ∧ Nonempty (Pattern f y L U m) := by
  obtain ⟨M,hM,hb⟩ := angle_bound hLU (fun u hu => (hf u hu).continuousAt)
  have ht : Tendsto (fun y : E => (y,(0:ℝ))) (𝓝 a) (𝓝 (a,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  choose l w hl hw _ hn hd using fun u : Icc L U => hloc u.val u.property
  obtain ⟨s,hs⟩ := isCompact_Icc.elim_nhdsWithin_subcover'
    (fun u hu => Icc (l ⟨u,hu⟩) (w ⟨u,hu⟩)) (fun u hu => hn ⟨u,hu⟩)
  have hu := frequent_all (P := fun i y => Nonempty (Pattern f y (l i) (w i) m)) s ha
    (fun _ _ _ h => h.elim fun p => p.near.mono fun _ h' => ⟨h'.choose⟩)
    (fun i _ => hd i)
  apply (hu.and_eventually (ht.eventually (eventually_eventually_nhds.mpr hb))).mono
  rintro y ⟨⟨hy,hp⟩,hf'⟩
  let p (i : ↥s) := Classical.choice (hp i.val i.property)
  refine ⟨hy,⟨Pattern.join (l := fun i : ↥s => l i.val) (t := fun i => w i.val) p
    (fun i => ⟨(hl i.val).1,(hw i.val).2⟩) ?_ hM hf'⟩⟩
  intro u hu
  obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (hs hu)
  exact ⟨⟨i,hi⟩,h⟩

end UniqueCFT.Rigidity.Newton
end
