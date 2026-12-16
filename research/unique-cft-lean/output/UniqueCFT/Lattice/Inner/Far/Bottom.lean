module

public import UniqueCFT.Entropy.Inner.Far.Bottom
public import UniqueCFT.Lattice.Inner.Crown.Fee
public import UniqueCFT.Lattice.Inner.Rectangle.Limit
public import UniqueCFT.Entropy.SweepAnnulus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The lower part of the comparison column is bounded directly at
the original lattice spacing by the finite difference of two mutual
informations. The quadratic separated-window estimate suffices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column

open Real Set MeasureTheory Filter UniqueCFT.Geometry QFTModel.Ising3D
open UniqueCFT.Entropy.Partition UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

variable {P Q : Set ℂ} {K : ℝ}

theorem mutual_le_of_budget (ν : CriticalState) (hp : Window P) (hq : Window Q)
    (hb : ∀ n : ℕ, ∀ ω : Circle × ℂ,
      Budget (planeBox n) (profile n)
        (clip (planeBox n) (position ω) P) (clip (planeBox n) (position ω) Q) K) :
    mutualCost (planeEntropy ν) P Q ≤ K := by
  let S := planeEntropy ν
  have he (ω : Circle × ℂ) : S (sites ω P) + S (sites ω Q) - S (sites ω (P ∪ Q)) ≤ K := by
    have hi := frame_limit ν hp window_empty hq ω
    have hs : sites ω ∅ = ∅ := by
      ext i
      simp only [mem_sites window_empty.bounded,notMem_empty,Finset.notMem_empty]
    rw [hs,cmi,Finset.empty_union,Finset.union_empty,planeEntropy_empty,sub_zero] at hi
    rw [sites_union hp.bounded hq.bounded]
    apply le_of_tendsto hi
    filter_upwards with n
    have ht := (hb n ω).bound ∅ (Finset.empty_subset _)
    have hz : clip (planeBox n) (position ω) ∅ = ∅ := by
      ext i
      simp [mem_clip]
    rw [hz]
    simpa only [info,Finset.sdiff_empty] using ht
  have h₁ := integrable_sites S hp
  have h₂ := integrable_sites S hq
  have h₃ := integrable_sites S (hp.union hq)
  have hv := integral_mono ((h₁.add h₂).sub h₃) (integrable_const K) he
  rw [integral_sub' (h₁.add h₂) h₃,integral_add' h₁ h₂,integral_const,probReal_univ,one_smul] at hv
  exact hv

variable {g : Column} {r : ℝ}

namespace Valid

variable (h : g.Valid)
include h

def frame : Crown.Layout where
  X := g.N
  d := g.N/10
  δ := g.N/1000
  s := 0
  c := 1
  R := 10*g.L
  positive := div_pos h.scale (by norm_num)
  thin := by linarith only [h.scale]
  wide := by linarith only [h.scale]
  room := by linarith only [h.scale,h.order_end,h.far_end]
  sine := le_rfl
  small := by norm_num
  cosine := by norm_num
  upper := le_rfl
  unit := by norm_num

theorem separated (hr : g.N ≤ r) : h.frame.Separated (g.P r) (g.V r) := by
  intro z hz
  refine ⟨(h.box_norm (h.scale.le.trans hr) hz.1).trans ?_,fun _ hw => h.P_V_sep hr hz hw⟩
  change 13*g.L ≤ 2*(10*g.L)
  linarith only [h.length_pos]

theorem frame_ratio : (1+h.frame.R/h.frame.δ)^2 ≤ 10001^2 * (reach g.b)^2 := by
  have h₀ := h.scale
  have hu : 1 ≤ reach g.b := one_le_rpow_of_pos_of_le_one_of_nonpos h.edge.1
    h.b_small (by norm_num : -(1/3 : ℝ) ≤ 0)
  have he : h.frame.R/h.frame.δ = 10000 * reach g.b := by
    change 10 * (g.N * reach g.b) / (g.N / 1000) = _
    field_simp
    ring
  rw [he, ← mul_pow]
  exact pow_le_pow_left₀ (by linarith only [hu]) (by linarith only [hu]) _

end Valid

theorem exists_bottom_bound (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Column, g.Valid →
      ∃ G : ℝ → ℝ, IntervalIntegrable G volume g.N (2*g.N) ∧
        (∀ r ∈ Icc g.N (2*g.N), 0 ≤ G r ∧
          mutualCost (planeEntropy ν) (g.D r ∪ g.U r) (g.V r) -
          mutualCost (planeEntropy ν) (g.D r) (g.V r) ≤ G r) ∧
        (∫ r in g.N..2*g.N, G r) ≤ C * g.ρ * (reach g.b)^2 := by
  obtain ⟨C,hC,hf⟩ := Crown.Layout.exists_fee ν
  refine ⟨12*C*10001^2,by positivity,fun g h => ?_⟩
  have hu (r : ℝ) (hr : r ∈ Icc g.N (2*g.N+12*g.ρ)) :
      mutualCost (planeEntropy ν) (g.P r) (g.V r) ≤ C * (10001^2 * (reach g.b)^2) :=
    (mutual_le_of_budget ν (g.window_P r) (h.window_V r)
      (fun n ω => hf h.frame n ω (h.separated hr.1))).trans
      (mul_le_mul_of_nonneg_left h.frame_ratio hC.le)
  obtain ⟨G,hi,hg,he⟩ := h.column_pair.estimate (planeEntropy_submodular ν)
    (planeEntropy_translation ν) (planeEntropy_nonneg ν) hu
  exact ⟨G,hi,hg,he.trans_eq (by ring)⟩

end UniqueCFT.Entropy.Sweep.Inner.Far.Column
end
