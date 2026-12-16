module

public import UniqueCFT.Lattice.Report.Polymer.Embedding
public import UniqueCFT.Lattice.Report.Polymer.Projection
public import UniqueCFT.Lattice.Report.Speed.Step
public import UniqueCFT.Analysis.Normal.Extension

/-! A fixed radial gain and every log likelihood have genuine local
holomorphic extensions on the polymer space. The statements hold on
a common complex ball for all fine tables and all output letters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.RealSpace

open QFTModel.Ising3D Filter Set Metric
open scoped Classical Topology

variable {A : Type} [Fintype A] {r : ℝ} [Fact (1 < r)]
    {w : Radial.Weight} (a : A) (hw : w.value < r)

def project (a : A) (w : Radial.Weight) (hw : w.value < r) :
    Space A r →L[ℝ] Radial.Space A :=
  (embedding a w hw).comp re

@[simp] theorem project_embed (z : RealSpace A r) :
    project a w hw (embed z) = embedding a w hw z := by
  rw [project,ContinuousLinearMap.comp_apply,re_embed]

@[simp] theorem project_I (z : RealSpace A r) :
    project a w hw (Complex.I • embed z) = 0 := by
  rw [project,ContinuousLinearMap.comp_apply,re_I_embed,map_zero]

theorem extension (u : RealSpace A r) {g : Radial.Space A → ℝ}
    (hg : AnalyticAt ℝ g (embedding a w hw u)) :
    ∃ δ > (0:ℝ), ∃ F : Space A r → ℂ, AnalyticOnNhd ℂ F (ball (embed u) δ) ∧
      ∀ z ∈ ball u δ, F (embed z) = g (embedding a w hw z) := by
  have hh : AnalyticAt ℝ g (project a w hw (embed u)) := by rwa [project_embed]
  obtain ⟨V,hV,F,ha,he⟩ := NormalFamily.complex_extension (project a w hw) (embed u) hh
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨δ,hδ,F,ha.mono hd,?_⟩
  intro z hz
  have hm : embed z ∈ ball (embed u) δ := by
    rwa [mem_ball_iff_norm,← map_sub,norm_embed,← mem_ball_iff_norm]
  rw [he (embed z) (hd hm) (by rw [← map_sub,project_I]),project_embed]

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {b : P.menu.A} (D : Radial.Step P n w b) (u : RealSpace P.menu.A r)

theorem gain_extension :
    ∃ δ > (0:ℝ), ∃ F : Space P.menu.A r → ℂ, AnalyticOnNhd ℂ F (ball (embed u) δ) ∧
      ∀ z ∈ ball u δ, F (embed z) = D.gain (embedding b w hw z) :=
  extension b hw u (D.analytic _)

theorem letter_extension (t : Response.Block.Table n P.menu.A) (y : P.menu.A) :
    ∃ δ > (0:ℝ), ∃ F : Space P.menu.A r → ℂ, AnalyticOnNhd ℂ F (ball (embed u) δ) ∧
      ∀ z ∈ ball u δ, F (embed z) = D.logLetter t y (embedding b w hw z) :=
  extension b hw u (D.logLetter_analytic t y _)

theorem common_extension :
    ∃ δ > (0:ℝ), ∃ F : Response.Block.Table n P.menu.A → P.menu.A → Space P.menu.A r → ℂ,
      (∀ t y, AnalyticOnNhd ℂ (F t y) (ball (embed u) δ)) ∧
      ∀ z ∈ ball u δ, ∀ t y, F t y (embed z) = D.logLetter t y (embedding b w hw z) := by
  choose d hd F ha he using letter_extension hw D u
  have ht : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t y, δ < d t y :=
    eventually_all.mpr fun t => eventually_all.mpr fun y =>
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hd t y))
  obtain ⟨δ,hδ,hs⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and ht).exists
  exact ⟨δ,hδ,F,fun t y => (ha t y).mono (ball_subset_ball (hs t y).le),
    fun z hz t y => he t y z (ball_subset_ball (hs t y).le hz)⟩

end UniqueCFT.Report.Polymer.RealSpace
end
