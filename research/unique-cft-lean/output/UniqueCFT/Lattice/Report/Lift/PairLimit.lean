module

public import UniqueCFT.Lattice.Report.Lift.PairInput
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! A radial observable can be paired with a finite cylinder on
any exhausting sequence of finite tables. Only the radial modulus
and finite consistency are used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D Filter Radial
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ → ℕ} {W : ∀ j, Allowed P (s j)} {μ : FieldLaw} {K : Kernel P.menu.A}
    {v : Weight} {C ε : ℝ} {f g : (Site → P.menu.A) → ℝ}

namespace Mixed

variable (h : Mixed s W μ K) (a : P.menu.A)

include h

theorem average_gap (J : Finset Site) (he : ∀ z, |f z - g z| ≤ ε) :
    |average μ K a J f - average μ K a J g| ≤ ε := by
  unfold average
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ z, priorMass μ K a J z * ε := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [←mul_sub,abs_mul,abs_of_pos (h.prior_pos a J z)]
      exact mul_le_mul_of_nonneg_left (he _) (h.prior_pos a J z).le
    _ = ε := by rw [← Finset.sum_mul,h.prior_total a J,one_mul]

theorem paired_gap (O : Finset Site) (x : Site → P.menu.A) (J : Finset Site)
    (he : ∀ z, |f z - g z| ≤ ε) :
    dist (paired μ K a f O x J) (paired μ K a g O x J) ≤ ε := by
  rw [Real.dist_eq]
  apply h.average_gap a J
  intro z
  rw [← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (indicator_le O x z)).trans (he z)

variable (hf : BoxBound v C f) (O : Finset Site) (x : Site → P.menu.A)

include hf

theorem paired_cauchy (he : 0 < ε) :
    ∃ S : Finset Site, ∀ J J' : Finset Site, S ⊆ J → S ⊆ J' →
      dist (paired μ K a f O x J) (paired μ K a f O x J') < ε := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr v.pos.le) v.decay).const_mul C
  rw [mul_zero] at ht
  obtain ⟨l,hl⟩ := (ht.eventually_lt_const (half_pos he)).exists
  let g := f ∘ cut a l
  have hg (z) : |f z - g z| ≤ C * v.value⁻¹ ^ l :=
    hf.localize l _ _ (fun _ hj => (cut_box a l z hj).symm)
  have hr : Reads (box l ∪ O) (fun z => g z * indicator O x z) := by
    intro y z hzy
    exact congrArg₂ (· * ·) (cut_reads a l f y z (fun j hj => hzy j (Finset.mem_union_left _ hj)))
      (indicator_reads O x y z (fun j hj => hzy j (Finset.mem_union_right _ hj)))
  refine ⟨box l ∪ O,?_⟩
  intro J J' hJ hJ'
  have heq : paired μ K a g O x J = paired μ K a g O x J' := h.average_congr a hr hJ hJ'
  have hu := h.paired_gap a O x J hg
  have hv := h.paired_gap a O x J' hg
  rw [←heq] at hv
  exact (dist_triangle_right _ _ _).trans_lt
    ((add_lt_add (hu.trans_lt hl) (hv.trans_lt hl)).trans_eq (add_halves ε))

theorem pair_limit :
    Tendsto (fun m => paired μ K a f O x (box m)) atTop (𝓝 (pair μ K a f O x)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  obtain ⟨S,hs⟩ := h.paired_cauchy a hf O x he
  obtain ⟨m,hm⟩ := eventually_atTop.mp (eventually_subset_box S)
  exact ⟨m,fun j hj k hk => hs _ _ (hm _ hj) (hm _ hk)⟩

theorem pair_cofinal {U : ℕ → Finset Site} (ho : ∀ E, ∀ᶠ j in atTop, E ⊆ U j) :
    Tendsto (fun m => paired μ K a f O x (U m)) atTop (𝓝 (pair μ K a f O x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨S,hs⟩ := h.paired_cauchy a hf O x (half_pos he)
  filter_upwards [ho S,eventually_subset_box S,Metric.tendsto_nhds.mp
    (h.pair_limit a hf O x) (ε/2) (half_pos he)] with j hj hk ht
  exact (dist_triangle _ (paired μ K a f O x (box j)) _).trans_lt
    ((add_lt_add (hs _ _ hj hk) ht).trans_eq (add_halves ε))

end Mixed

theorem Fixed.pair_limit {i : P.menu.I} {n : ℕ} {hn : 0 < n} {Δ : ℝ}
    (h : Fixed P i μ n hn Δ K) (a : P.menu.A) (hf : BoxBound v C f)
    (O : Finset Site) (x : Site → P.menu.A) :
    Tendsto (fun m => paired μ K a f O x (box m)) atTop (𝓝 (pair μ K a f O x)) := by
  obtain ⟨_,_,_,_,hm⟩ := h.realized
  exact hm.pair_limit a hf O x

end UniqueCFT.Report.Lift
end
