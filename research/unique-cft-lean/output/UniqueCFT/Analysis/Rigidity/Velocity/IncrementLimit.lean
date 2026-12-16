module

public import UniqueCFT.Analysis.Rigidity.Velocity.IncrementSpeed
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A common cluster field for approximate motions. Each point and
each chord need only occur eventually. Compactness is used separately
in each fiber along the same finer ultrafilter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Increment

open Filter Metric
open scoped Topology Classical

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {l : Filter ι} [l.NeBot]
    {F : E → ℝ} {S : Set E} {L m : ℝ} {ε : ι → ℝ}

private theorem cluster {v : ι → E} (U : Ultrafilter ι) {B : ℝ}
    (hv : ∀ᶠ i in U, ‖v i‖ ≤ B) :
    Tendsto v U (𝓝 (limUnder (U : Filter ι) v)) := by
  have hh : ∀ᶠ i in U, v i ∈ closedBall (0:E) B :=
    hv.mono fun _ h => mem_closedBall_zero_iff.mpr h
  obtain ⟨x,_,hx : Tendsto v U (𝓝 _)⟩ :=
    (isCompact_closedBall (0:E) B).ultrafilter_le_nhds (U.map v) (le_principal_iff.mpr hh)
  exact tendsto_nhds_limUnder ⟨x,hx⟩

theorem limit (h₀ : 0 ∈ S) (hε : Tendsto ε l (𝓝 0))
    (U : ι → E → E) (hz : Tendsto (fun i => U i 0) l (𝓝 0))
    (hi : ∀ x ∈ S, ∀ y ∈ S, ∀ᶠ i in l,
      ‖U i y-U i x-L • (y-x)‖ ≤ (L-m)*‖y-x‖ + ε i)
    (hf : ∀ x ∈ S, ∀ᶠ i in l, -ε i ≤ fderiv ℝ F x (U i x)) :
    ∃ V : E → E, V 0 = 0 ∧
      (∀ x ∈ S, ∀ y ∈ S, Increment L m x y (V x) (V y)) ∧
      ∀ x ∈ S, 0 ≤ fderiv ℝ F x (V x) := by
  let f := Ultrafilter.of l
  have hfl : (f : Filter ι) ≤ l := Ultrafilter.of_le _
  let V (x : E) := limUnder (f : Filter ι) (fun i => U i x)
  have ht (x) (hx : x ∈ S) : Tendsto (fun i => U i x) f (𝓝 (V x)) := by
    apply cluster f (B := (L-m)*‖x‖+1+‖L • x‖+1)
    apply Eventually.filter_mono hfl
    filter_upwards [hi _ h₀ _ hx,hε.eventually (gt_mem_nhds zero_lt_one),
      hz.eventually (closedBall_mem_nhds _ zero_lt_one)] with i h h' h''
    rw [sub_zero] at h
    have hb := (norm_le_norm_sub_add (U i x) (U i 0)).trans
      (add_le_add (norm_le_norm_sub_add (U i x-U i 0) (L • x))
        (mem_closedBall_zero_iff.mp h''))
    exact hb.trans (add_le_add (add_le_add (h.trans (add_le_add_right (show ε i < 1 from h').le _)) le_rfl) le_rfl)
  refine ⟨V,tendsto_nhds_unique (ht _ h₀) (hz.mono_left hfl),?_,?_⟩
  · intro x hx y hy
    have hh := le_of_tendsto_of_tendsto
      (((ht _ hy).sub (ht _ hx)).sub_const (L • (y-x))).norm
      ((hε.mono_left hfl).const_add ((L-m)*‖y-x‖)) ((hi x hx y hy).filter_mono hfl)
    rwa [add_zero] at hh
  intro x hx
  have hh := le_of_tendsto_of_tendsto (hε.mono_left hfl).neg
    (((fderiv ℝ F x).continuous.tendsto _).comp (ht _ hx)) ((hf x hx).filter_mono hfl)
  rwa [neg_zero] at hh

end UniqueCFT.Rigidity.Velocity.Increment
end
