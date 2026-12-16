module

public import UniqueCFT.Conformal.Modular.Table.Family
public import UniqueCFT.Conformal.Modular.Table.Separable
public import UniqueCFT.Entropy.Cocycle.Cost

/-! Passing from physical information gain and the unmodified corner
limit to the scaling identity. Every matrix and approximation index in
the proof is constructed from the family. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Family

open Filter Geometry.Wedge MeasureTheory Entropy.PulseWord.Algebra
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {A : Flow (Motion H)} {f : Profile} (F : Family S A f)

/-- The selected ray follows a common summable subsequence. The finite
exhaustions are chosen independently of the time and the input vectors. -/
def ray (v : Vacuum S.modular.vacuum) (hr : Realized S.modular (S.net.cut 0))
    (he : S.Exact f) : Geometry.Wedge.Ray S A f volume := by
  classical
  let : TopologicalSpace.SeparableSpace H := (F.frame 0).separable
  let φ := F.select.choose
  have hs : StrictMono φ := F.select.choose_spec.1
  let e (j : ℕ) := Classical.choice ((F.frame j).matrices v)
  refine {
    background := F.background ∘ φ
    continuous := fun j => F.continuous (φ j)
    growth := fun j => F.growth (φ j)
    interior := orbit S.modular.vacuum F.interior
    exterior := orbit S.modular.vacuum F.exterior
    interior_dense := F.interior_dense
    exterior_dense := F.exterior_dense
    Y := fun j => (F.frame (φ j)).modified
    C := fun j => (F.frame (φ j)).unmodified
    limit := fun t x => (F.limit t x).comp hs.tendsto_atTop
    weight := Entropy.Cocycle.weight
    defect := fun j => (e (φ j)).defect v.unit
    positive := Entropy.Cocycle.weight_pos
    measurable := fun j => (e (φ j)).measurable v.unit
    cost := ?_
    matrix := ?_ }
  · have hsum : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact Entropy.Cocycle.cost_of_gain (η := fun j => (e (φ j)).defect v.unit)
      (I := fun j => (e (φ j)).gain) (N := fun j => (1 / 2 : ℝ) ^ j)
      (fun j => (e (φ j)).cost v.unit)
      (fun j => (e (φ j)).gain_eventually v.unit (by positivity) (F.select.choose_spec.2 j))
      hsum.tsum_ofReal_ne_top
  · intro t x hx z hz y hy
    obtain ⟨K, hK, h⟩ := F.comparison v.unit hr he e t hx hz hy
    exact ⟨K, hK, hs.tendsto_atTop.eventually h⟩

include F in
theorem scale (v : Vacuum S.modular.vacuum) (hr : Realized S.modular (S.net.cut 0))
    (D : CutData S) (ha : StronglyContinuous A) {K : ℝ} (hf : Continuous f)
    (hb : ∀ x, |f x| ≤ K) (s t : ℝ) :
    A s * S.flow f t = S.flow f (Real.exp s * t) * A s := by
  have he := D.exact_bounded hf hb
  have hc := hr.flow (S.path he.allowed)
  exact (F.ray v hr he).scale D ha hc hf hb s t

end UniqueCFT.Modular.Table.Family
end
