module

public import UniqueCFT.Entropy.Pulse.Attachment
public import UniqueCFT.Entropy.Pulse.Match

/-!
# Passing local replacements to both placements

For each prescribed error choose a common sequence of elementary
alterations between nearby shapes. The smallness conditions concern
only the one-sided rail costs. They imply convergence of both exterior
losses and of both signed corrections at each endpoint.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {ι κ : Type*} [Preorder ι] [Preorder κ]
    {r : RailFamily Ω ι} {s : RailFamily Ω κ}
    {a : Placement r} {b : Placement s}

theorem Placement.converges_of_near (v : Vacuum Ω) (flat : ι) {i : ι} {x : ℕ → ι}
    (hi : a.loss i ≠ ⊤) {ε : ℕ → ℝ} (ht : Tendsto ε atTop (𝓝 0))
    (hx : ∀ n, a.Near i (x n) (ε n)) :
    Reading.Converges (fun n => a.reading flat (x n)) (a.reading flat i) := by
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro d hd
    exact (ht.eventually_lt_const hd).mono fun n hn =>
      (a.near_bound v flat hi (hx n)).2.1.trans hn
  · apply Metric.tendsto_nhds.mpr
    intro d hd
    exact (ht.eventually_lt_const hd).mono fun n hn =>
      (a.near_bound v flat hi (hx n)).2.2.trans hn

/-- The geometry may supply different subdivisions at each tolerance. -/
def LocalAlterations (a : Placement r) (b : Placement s) (i j : ι × κ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x y : ι × κ,
    a.Near i.1 x.1 ε ∧ b.Near i.2 x.2 ε ∧ a.Near j.1 y.1 ε ∧ b.Near j.2 y.2 ε ∧
    Relation.EqvGen (Matched a b) x y

namespace LocalAlterations

variable {i j : ι × κ}

theorem of_chain (h : Relation.EqvGen (Matched a b) i j) : LocalAlterations a b i j :=
  fun _ hε => ⟨i,j,a.near_self _ hε,b.near_self _ hε,a.near_self _ hε,b.near_self _ hε,h⟩

theorem approximates (h : LocalAlterations a b i j) (v : Vacuum Ω) (flat : ι × κ)
    (hi : finiteLoss a b i) (hj : finiteLoss a b j) :
    Approximates (spatialGain Ω) (measured a b flat i) (measured a b flat j) := by
  obtain ⟨ε,_,hp,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose x y hx hx' hy hy' hc using fun n => h (ε n) (hp n)
  refine ⟨fun n => measured a b flat (x n), fun n => measured a b flat (y n), ?_,
    Placement.converges_of_near v _ hi.1 ht hx, Placement.converges_of_near v _ hi.2 ht hx',
    Placement.converges_of_near v _ hj.1 ht hy, Placement.converges_of_near v _ hj.2 ht hy'⟩
  exact fun n => Matched.chain (hc n) v flat
    ⟨(a.near_bound v flat.1 hi.1 (hx n)).1, (b.near_bound v flat.2 hi.2 (hx' n)).1⟩

end LocalAlterations
end UniqueCFT.Entropy.PulseWord.Algebra
end
