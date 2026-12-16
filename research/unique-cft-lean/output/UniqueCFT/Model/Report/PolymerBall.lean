module

public import UniqueCFT.Model.Report.PolymerInput
public import UniqueCFT.Lattice.Report.Polymer.Reality
public import UniqueCFT.Lattice.Report.Polymer.Extension
public import UniqueCFT.Lattice.Report.Polymer.SignalAnalytic
import Mathlib.Tactic.Linarith

/-! One physical reference suffices for the full complex ball around
the limiting state. The score and the likelihood perturbation budgets
can be chosen before either finite cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.RealSpace

open QFTModel.Ising3D Metric Filter
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n d : ℕ} {w : Radial.Weight} {a : P.menu.A} {D : Radial.Step P n w a}
    {r δ ε C σ : ℝ} [Fact (1 < r)]

theorem choose_sizes (hC : 0 < C) :
    ∃ δ ε : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < ε ∧ ε ≤ 1 ∧ 4*(C*δ) + Gate.factor*ε ≤ gap/8 := by
  let δ := min (1/2) (gap / (64*C))
  let ε := min 1 (gap / (16*Gate.factor))
  have hg := gap_pos
  have hf := Gate.factor_pos
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have he : 0 < ε := lt_min zero_lt_one (by positivity)
  refine ⟨δ,ε,hd,min_le_left _ _,he,min_le_left _ _,?_⟩
  have hh := (le_div_iff₀ (show 0 < 64*C by positivity)).mp
    (show δ ≤ gap/(64*C) from min_le_right _ _)
  have hk := (le_div_iff₀ (show 0 < 16*Gate.factor by positivity)).mp
    (show ε ≤ gap/(16*Gate.factor) from min_le_right _ _)
  linarith only [hh,hk]

theorem embed_ball {x y : RealSpace P.menu.A r} (hy : y ∈ ball x σ) :
    embed y ∈ ball (embed x) σ := by
  rwa [mem_ball_iff_norm,← map_sub,norm_embed,← mem_ball_iff_norm]

structure Setup (F : Frame D d) (hr : w.value < r) (x : RealSpace P.menu.A r)
    (σ δ ε : ℝ) where
  pos : 0 < σ
  change : Space P.menu.A r → (Site → P.menu.A) → ℂ
  extension : Space P.menu.A r → Recipe P.menu.A n
  source : ∀ z ∈ ball (embed x) σ, ∃ t < δ, Controlled r (change z) t
  stability : ∀ z ∈ ball (embed x) σ, ∀ y b, ‖extension z y b - F.reference y b‖ ≤ ε
  score_analytic : ∀ y, AnalyticOnNhd ℂ (fun z => change z y) (ball (embed x) σ)
  letter_analytic : ∀ t b, AnalyticOnNhd ℂ (fun z => extension z t b) (ball (embed x) σ)
  actual_change : ∀ y ∈ ball x σ, change (embed y) = F.delta (embedding a w hr y)
  actual_letter : ∀ y ∈ ball x σ, extension (embed y) = Frame.letter D (embedding a w hr y)

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 650000 in
theorem prepare {hr : w.value < r} {x : RealSpace P.menu.A r}
    (hx : Accessible D hr x) (hd : 0 < δ) (he : 0 < ε) :
    ∃ (d : ℕ) (F : Frame D d) (σ : ℝ), Nonempty (Setup F hr x σ δ ε) := by
  obtain ⟨τ,hτ,g,hg,hg'⟩ := common_extension hr D x
  have hu : ∀ᶠ z in 𝓝 (embed x), ∀ t b, dist (g t b z) (g t b (embed x)) < ε/2 :=
    eventually_all.mpr fun t => eventually_all.mpr fun b =>
      Metric.tendsto_nhds.mp ((hg t b _ (mem_ball_self hτ)).continuousAt) _ (half_pos he)
  obtain ⟨α,hα,ha⟩ := Metric.mem_nhds_iff.mp hu
  let σ := min (δ/2) (min τ α)
  have hs : 0 < σ := by unfold σ; positivity
  have hτ' : σ ≤ τ := (min_le_right _ _).trans (min_le_left _ _)
  have hα' : σ ≤ α := (min_le_right _ _).trans (min_le_right _ _)
  have hd' : σ ≤ δ/2 := min_le_left _ _
  obtain ⟨d,F,u,hu,hux⟩ := hx σ hs
  have hu' : u ∈ ball x σ := hux
  have huv := embed_ball hu'
  refine ⟨d,F,σ,⟨⟨hs,(fun z y => Space.read r y (z-embed u)),fun z t b => g t b z,
    ?_,?_,?_,?_,?_,?_⟩⟩⟩
  · intro z hz
    refine ⟨‖z-embed u‖,?_,Space.self _⟩
    rw [← dist_eq_norm]
    have ht := dist_triangle z (embed x) (embed u)
    rw [dist_comm (embed x) (embed u)] at ht
    linarith only [ht,mem_ball.mp hz,mem_ball.mp huv,hd']
  · intro z hz t b
    have h₁ := ha (ball_subset_ball hα' hz) t b
    have h₂ := ha (ball_subset_ball hα' huv) t b
    have hh : g t b (embed u) = F.reference t b := by
      rw [hg' _ (ball_subset_ball hτ' hu') t b,hu]; rfl
    rw [← hh,← dist_eq_norm]
    exact (dist_triangle _ (g t b (embed x)) _).trans
      ((add_le_add h₁.le ((dist_comm _ _).trans_le h₂.le)).trans_eq (add_halves ε))
  · exact fun y z _ => (Space.read r y).analyticAt _ |>.fun_comp
      (analyticAt_id.sub analyticAt_const)
  · exact fun t b => (hg t b).mono (ball_subset_ball hτ')
  · intro y _
    funext b
    simp only [Frame.delta,map_sub,← hu,radial_read,Complex.ofReal_sub,coe_read]
  · exact fun y hy => funext fun t => funext fun b => hg' y (ball_subset_ball hτ' hy) t b

end UniqueCFT.Report.Polymer.RealSpace
end
