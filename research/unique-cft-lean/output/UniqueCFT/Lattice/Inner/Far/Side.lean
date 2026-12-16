module

public import UniqueCFT.Entropy.Inner.Far.Packing
public import UniqueCFT.Lattice.Inner.Far.Contact
public import UniqueCFT.Lattice.Inner.Far.Fees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The exterior contribution from the finite column. All four
measurements use the same frame and the same free box. The limit
requires only the entropy of bounded, unconditioned windows. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column

open Set MeasureTheory Filter QFTModel.Ising3D Inner.Polygon.Rectangle
open scoped Topology

variable {g : Column} {r e : ℝ} {A : Set ℂ}

theorem clip_limit (ν : CriticalState) (ha : Window A) (ω : Circle × ℂ) :
    Tendsto (fun n => profile n ∅ (clip (planeBox n) (position ω) A)) atTop
      (𝓝 (planeEntropy ν (sites ω A))) := by
  refine (tendsto_planeBoxEntropy ν (sites ω A)).congr' ?_
  filter_upwards [clip_eventually ha.bounded ω] with n hn
  rw [← hn, profile, Pinned.profile_unpinned _ (sub _ _ _)]

def sideSample (g : Column) (r : ℝ) (S : Finset Site → ℝ) (ω : Circle × ℂ) :=
  S (sites ω (g.U r ∪ g.B r)) + S (sites ω (g.U r ∪ (g.D r ∪ g.V r))) -
    S (sites ω (g.B r)) - S (sites ω (g.D r ∪ g.V r))

namespace Valid
variable (h : g.Valid)
include h

theorem side_limit (ν : CriticalState) (r : ℝ) (ω : Circle × ℂ) :
    Tendsto (fun n => g.finiteSide r (planeBox n) (position ω) (profile n ∅)) atTop
      (𝓝 (g.sideSample r (planeEntropy ν) ω)) := by
  have hv := (g.window_D r).union (h.window_V r)
  exact (((clip_limit ν ((g.window_U r).union (h.window_B r)) ω).add
    (clip_limit ν ((g.window_U r).union hv) ω)).sub (clip_limit ν (h.window_B r) ω)).sub
      (clip_limit ν hv ω)

theorem side_frame (ν : CriticalState) (hr : r ∈ Icc g.N (2*g.N))
    (hφ : g.φ = g.floorCurve) (ω : Circle × ℂ)
    (hc : ∀ n, g.Fees r (planeBox n) (profile n) (position ω) e) :
    g.sideSample r (planeEntropy ν) ω ≤ 16*e +
      (g.sample r false true (planeEntropy ν) ω + g.sample r false false (planeEntropy ν) ω) +
      (g.sample r true true (planeEntropy ν) ω + g.sample r true false (planeEntropy ν) ω) := by
  have he (i : Bool) := (g.reading_limit r i true ν ω).add (g.reading_limit r i false ν ω)
  apply le_of_tendsto_of_tendsto (h.side_limit ν r ω) (((he false).const_add _).add (he true))
  exact .of_forall fun n => h.finite_side hr hφ (Pinned.law _ _) (hc n)

theorem side_average (ν : CriticalState) (hr : r ∈ Icc g.N (2*g.N))
    (hφ : g.φ = g.floorCurve)
    (hc : ∀ n ω, g.Fees r (planeBox n) (profile n) (position ω) e) :
    sideCost (planeEntropy ν) g r ≤ 16*e +
      2 * excess (planeEntropy ν) (g.N/1000) (2*(g.N/1000)) +
      2 * excess (planeEntropy ν) g.ρ (2*g.ρ) := by
  let S := planeEntropy ν
  have hv := (g.window_D r).union (h.window_V r)
  have h₁ := integrable_sites S ((g.window_U r).union (h.window_B r))
  have h₂ := integrable_sites S ((g.window_U r).union hv)
  have h₃ := integrable_sites S (h.window_B r)
  have h₄ := integrable_sites S hv
  have h₅ : Integrable (fun _ => 16*e) law := integrable_const _
  have hi (i j : Bool) := g.sample_integrable r i j S
  have hj (i : Bool) := (hi i true).add (hi i false)
  have hm := integral_mono (((h₁.add h₂).sub h₃).sub h₄)
    ((h₅.add (hj false)).add (hj true)) (fun ω => h.side_frame ν hr hφ ω (fun n => hc n ω))
  rw [integral_sub' ((h₁.add h₂).sub h₃) h₄,integral_sub' (h₁.add h₂) h₃,
    integral_add' h₁ h₂, integral_add' (h₅.add (hj false)) (hj true),
    integral_add' h₅ (hj false), integral_add' (hi false true) (hi false false),
    integral_add' (hi true true) (hi true false), integral_const,probReal_univ,one_smul] at hm
  have ht : TranslationInvariant S := planeEntropy_translation ν
  simp only [g.sample_mean r _ _ ht,rad,Bool.false_eq_true,↓reduceIte] at hm
  have hb (d : ℝ) (hd : 0 < d) : contact S d (2*d) (2*d) ≤ excess S d (2*d) :=
    contact_le_excess (planeEntropy_submodular ν) ht (planeEntropy_nonneg ν) d
      (mul_pos two_pos hd).le (mul_pos two_pos hd).le
  refine hm.trans ?_
  linarith only [hb (g.N/1000) (div_pos h.scale (by norm_num)),hb g.ρ h.depth_pos]

end Valid

theorem exists_side_bound (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Column, g.Valid → g.φ = g.floorCurve →
      ∀ r ∈ Icc g.N (2*g.N), sideCost (planeEntropy ν) g r ≤
        C * (g.b^(-(1/8):ℝ) + excess (planeEntropy ν) (g.N/1000) (2*(g.N/1000)) +
          excess (planeEntropy ν) g.ρ (2*g.ρ)) := by
  obtain ⟨C,hC,hf⟩ := exists_fees ν
  refine ⟨16*C+2,by positivity,fun g h hφ r hr => (h.side_average ν hr hφ (hf g h r)).trans ?_⟩
  have he (d : ℝ) (hd : 0 < d) : 0 ≤ excess (planeEntropy ν) d (2*d) :=
    excess_nonneg (planeEntropy_submodular ν) (planeEntropy_translation ν)
      (planeEntropy_nonneg ν) _ (mul_pos two_pos hd).le
  linarith only [mul_nonneg hC.le (he (g.N/1000) (div_pos h.scale (by norm_num))),
    mul_nonneg hC.le (he g.ρ h.depth_pos),Real.rpow_pos_of_pos h.edge.1 (-(1/8):ℝ)]

end UniqueCFT.Entropy.Sweep.Inner.Far.Column
end
