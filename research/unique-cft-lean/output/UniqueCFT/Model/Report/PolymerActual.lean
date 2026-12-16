module

public import UniqueCFT.Model.Report.PolymerBall
public import UniqueCFT.Model.Report.PolymerRatio
public import UniqueCFT.Model.Report.JetExistence
public import UniqueCFT.Lattice.Report.Polymer.Window

/-! Every sufficiently large odd coarsening ratio has a locally
analytic germ at every point of its compact physical domain. The
analytic germ has the actual values on the domain and the computed
linear response on all directions of the stronger space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.RealSpace

open QFTModel.Ising3D Metric Filter
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n d : ℕ} {w : Radial.Weight} {a : P.menu.A} {D : Radial.Step P n w a}
    {r δ ε C σ : ℝ} [Fact (1 < r)]


set_option maxHeartbeats 900000 in
theorem fitted (D : Radial.Step P n w a) (hn : 16 ≤ n)
    {r s t C L : ℝ} [Fact (1 < r)] [Fact (1 < s)]
    (hr : w.value < r) (hs : r < s) (ht : s < t) (hp : 0 < C) (hc : Gate.Price n r C)
    (hclip : ∀ f : (Site → P.menu.A) → ℂ, Controlled radius f (displayBound P) →
      (∀ b, P.menu.floor/2 ≤ (f b).re) → Controlled t (fun b => Complex.log (f b)) L) :
    Furnished D hr hs := by
  intro x hx
  obtain ⟨δ,ε,hd,hd',he,he',hk⟩ := choose_sizes hp
  obtain ⟨d,F,σ,⟨S⟩⟩ := prepare hx hd he
  let N (j : ℕ) (z : Space P.menu.A r) := F.atOrigin (8*j) (S.change z) (S.extension z)
  have h₁ (j : ℕ) (z) (hz : z ∈ ball (embed x) σ) :=
    F.built (8*j) hn (Fact.out : 1 < r) hp.le hc hd' he.le he' (S.source z hz) (S.stability z hz)
  have h₂ (z) (hz : z ∈ ball (embed x) σ) (t b) :
      ‖S.extension z t b - F.reference t b‖ ≤ 1 := (S.stability z hz t b).trans he'
  have h₃ (j : ℕ) (z) (hz : z ∈ ball (embed x) σ) :=
    F.signal (8*j) (h₁ j z hz) hk (h₂ z hz)
  refine fit_ratios D hr hs ht x N S.pos P.menu.pos (displayBound_pos P)
    (mul_pos (by norm_num : (0:ℝ) < 4) (displayBound_pos P)) ?_ ?_ ?_ hclip ?_
  · intro j b z hz
    exact F.output_analytic (f := S.change) (g := S.extension)
      (fun y => S.score_analytic y z hz) (fun t c => S.letter_analytic t c z hz)
      ((h₃ j z hz).1.live _ (Finset.Subset.refl _)) b
  · exact fun j z hz => (h₃ j z hz).2.1
  · intro j b
    unfold N
    rw [S.actual_change x (mem_ball_self S.pos),S.actual_letter x (mem_ball_self S.pos)]
    exact F.output_lower _ _ _ _
  · refine .of_forall ?_
    intro j y hy b
    have hz := embed_ball hy
    have hy₁ := h₁ j (embed y) hz
    have hy₂ := h₂ (embed y) hz
    unfold N
    rw [S.actual_change y hy,S.actual_letter y hy] at hy₁ ⊢
    rw [S.actual_letter y hy] at hy₂
    exact F.approximation (8*j) (embedding a w hr y) b hy₁ hk hy₂

end UniqueCFT.Report.Polymer.RealSpace

namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D

theorem jet_charts {ν : CriticalState} {p : NormalizationTest} (P : Protocol ν p) :
    JetCharts P :=
  jet_charts_of_fitted P (fun D hn => RealSpace.fitted D hn)

end UniqueCFT.Report.Polymer
end
