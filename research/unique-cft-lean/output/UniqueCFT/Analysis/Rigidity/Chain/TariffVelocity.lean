module

public import UniqueCFT.Analysis.Rigidity.Chain.Tariff
public import UniqueCFT.Analysis.Rigidity.Chain.PairSmall
public import UniqueCFT.Analysis.Rigidity.Velocity.GroveVectorField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The same exponent pays for each free end and fixes the
permitted logarithmic loss along edges. It is selected before
prescribing a lower bound on the logarithmic speed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Set Metric Filter
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → E} {G : E → E →L[ℝ] E →L[ℝ] ℝ} {K : ℝ}

def Directions (β M r : ℝ) (v : E → ℝ) (ω : Form E) (U : E → E) : Prop :=
  ∀ x ∈ closedBall (0:E) r, 0 < v x →
    ‖U x‖ ≤ 1 ∧ (‖x‖ = r → 0 < ⟪x,U x⟫) ∧
    M ≤ slope v x ∧ |ω x (U x)| ≤ cap β v x ∧
    slope v x/2*(v x)^2 ≤ fderiv ℝ (fun z => (v z)^2) x (U x) ∧
    ∀ y ∈ closedBall (0:E) r, 0 < v y →
      -(β/100*min (slope v x) (slope v y))*‖y-x‖^2 ≤ ⟪y-x,U y-U x⟫

variable [FiniteDimensional ℝ E]

theorem velocity (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0)
    (hg : ContinuousAt G 0) (hs : ∀ᶠ x in 𝓝 (0:E), ∀ a b,
      |G x (fderiv ℝ f x a) b-G x (fderiv ℝ f x b) a| ≤ K*‖f x‖*‖a‖*‖b‖) :
    ∃ β ∈ Ioo (0:ℝ) 1, ∀ M > (0:ℝ), ∀ r₀ > (0:ℝ),
      ∃ r ∈ Ioc (0:ℝ) r₀, ∃ U : E → E,
        Directions β M r (fun x => ‖f x‖) (paired G f) U := by
  obtain ⟨β,hβ,η,hη,hsmall⟩ := pair_small hf hz hg hs
  obtain ⟨D,hD,R,hR,hfield⟩ := Velocity.Grove.vector_field hf hz η (β/100) hη
    (div_pos hβ.1 (by norm_num))
  refine ⟨β,hβ,?_⟩
  intro M _ r₀ hr₀
  have ht : ∀ᶠ x in 𝓝 (0:E), ‖f x‖^2 < Real.exp (-M) :=
    (hf.continuousAt.norm.pow 2).eventually (gt_mem_nhds (by
      change ‖f 0‖^2 < Real.exp (-M)
      rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact Real.exp_pos _))
  obtain ⟨s,hp,hh⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp ((hsmall D hD).and ht)
  let r := min R (min r₀ s)
  have hr : 0 < r := lt_min hR (lt_min hr₀ hp)
  obtain ⟨U,hU⟩ := hfield r ⟨hr,min_le_left _ _⟩
  refine ⟨r,⟨hr,(min_le_right _ _).trans (min_le_left _ _)⟩,U,?_⟩
  intro x hx hx'
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hU x hx hx'
  have hx'' : x ∈ closedBall (0:E) s :=
    closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _)) hx
  obtain ⟨hw,hs'⟩ := hh hx''
  refine ⟨h₁,h₂,?_,hw _ h₁ h₃,h₄,h₅⟩
  have hl := Real.log_le_log (sq_pos_of_pos hx') hs'.le
  rw [Real.log_exp] at hl
  exact le_neg.mpr hl

end UniqueCFT.Rigidity.Chain.Tariff
end
