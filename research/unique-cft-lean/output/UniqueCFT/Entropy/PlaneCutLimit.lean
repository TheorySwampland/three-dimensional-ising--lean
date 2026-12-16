module

public import UniqueCFT.Entropy.PlaneMixed
import Mathlib.Tactic.Linarith

/-!
# Four unconditioned readings and a common-record limit

The second endpoint may be kept quantum or measured. Given fixed-cut
limits for the four separated readings, a uniform error tending to zero
with the cut width gives existence of the uncut limit and identifies it
with the limit of the fixed-cut values.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open MeasureTheory Filter
open scoped Topology

/-- The treatment of the second endpoint. -/
inductive Endpoint where
  | quantum
  | record

namespace Endpoint

variable {ι I : Type*} [DecidableEq ι] (e : Endpoint) (ν : ProbabilityMeasure (ι → Bool))

/-- Mutual information after reading the common spins W. -/
def conditioned (W A B : Finset ι) : ℝ :=
  match e with
  | .quantum => Partition.info (Pinned.regionProfile ν) W A B
  | .record => Pinned.regionProfile ν W A - Pinned.regionProfile ν (W ∪ B) A

/-- The records are attached to the two separate sides. There is no
common conditioning system in this expression. -/
def paired (A L B R : Finset ι) : ℝ :=
  match e with
  | .quantum => mixedInfo ν A L B R
  | .record => mixedInfo ν A L ∅ (R ∪ B)

theorem conditioned_union (A L B R : Finset ι) :
    e.conditioned ν (L ∪ R) A B =
      e.paired ν A L B R - mixedInfo ν A L ∅ R -
        e.paired ν ∅ L B R + mixedInfo ν ∅ L ∅ R := by
  cases e
  · exact info_joint_record ν A L B R
  · exact gain_joint_record ν A L B R

/-- The four quantities whose convergence suffices at each fixed cut.
The value is their signed combination in the asserted limit. -/
def FourLimits (l : Filter I) (A L B R : I → Finset ι) (q : ℝ) : Prop :=
  ∃ x y z w : ℝ, q = x - y - z + w ∧
    Tendsto (fun i => e.paired ν (A i) (L i) (B i) (R i)) l (𝓝 x) ∧
    Tendsto (fun i => mixedInfo ν (A i) (L i) ∅ (R i)) l (𝓝 y) ∧
    Tendsto (fun i => e.paired ν ∅ (L i) (B i) (R i)) l (𝓝 z) ∧
    Tendsto (fun i => mixedInfo ν ∅ (L i) ∅ (R i)) l (𝓝 w)

theorem FourLimits.tendsto {e : Endpoint} {ν : ProbabilityMeasure (ι → Bool)}
    {l : Filter I} {A L B R : I → Finset ι} {q : ℝ} (h : e.FourLimits ν l A L B R q) :
    Tendsto (fun i => e.conditioned ν (L i ∪ R i) (A i) (B i)) l (𝓝 q) := by
  obtain ⟨x,y,z,w,rfl,hx,hy,hz,hw⟩ := h
  simp_rw [conditioned_union]
  exact ((hx.sub hy).sub hz).add hw

end Endpoint

/-- A changing sequence of approximations suffices for convergence.
This also identifies the common value without assuming in advance that
the approximation limits themselves converge. -/
theorem tendsto_of_uniform_cut_error {I J : Type*} {l : Filter I} {m : Filter J}
    [l.NeBot] [m.NeBot] {f : I → ℝ} {g : J → I → ℝ} {q : J → ℝ}
    (hlim : ∀ᶠ j in m, Tendsto (g j) l (𝓝 (q j)))
    (herr : ∀ ε > 0, ∀ᶠ j in m, ∀ᶠ i in l, |f i - g j i| < ε) :
    ∃ x, Tendsto f l (𝓝 x) ∧ Tendsto q m (𝓝 x) := by
  have approx (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in m, ∀ᶠ i in l, dist (f i) (q j) < ε := by
    filter_upwards [hlim, herr _ (half_pos hε)] with j hj h
    filter_upwards [h, Metric.tendsto_nhds.mp hj _ (half_pos hε)] with i hi hi'
    rw [← Real.dist_eq] at hi
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  have hc : Cauchy (map f l) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨j, hj⟩ := (approx _ (half_pos hε)).exists
    refine ⟨Metric.ball (q j) (ε / 2), hj, ?_⟩
    intro x hx y hy
    rw [Metric.mem_ball] at hx hy
    exact (dist_triangle_right _ _ _).trans_lt (by linarith)
  obtain ⟨x, hx⟩ := cauchy_iff_exists_le_nhds.mp hc
  change Tendsto f l (𝓝 x) at hx
  refine ⟨x, hx, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [approx _ (half_pos hε)] with j hj
  obtain ⟨i, hi, hi'⟩ := (hj.and (Metric.tendsto_nhds.mp hx _ (half_pos hε))).exists
  exact (dist_triangle_left _ _ _).trans_lt (by linarith)

end UniqueCFT.Entropy
end
