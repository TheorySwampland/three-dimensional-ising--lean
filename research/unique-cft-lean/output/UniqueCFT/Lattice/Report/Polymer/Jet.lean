module

public import UniqueCFT.Lattice.Report.Polymer.Cluster
public import UniqueCFT.Analysis.Normal.RealJet

/-! One holomorphic cluster for all real polymer jets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.RealSpace

open QFTModel.Ising3D Set Filter Metric
open scoped Classical Topology

variable {A J : Type} [Fintype A] {r s C : ℝ} [Fact (1 < r)] [Fact (1 < s)]
    {V : Set (Space A r)} {W : Set (RealSpace A r)}
    {Q : J → Space A r → Space A s}

theorem cluster_jet (U : Ultrafilter J) (hs : r < s) (ho : IsOpen V)
    (hd : ∀ j, AnalyticOnNhd ℂ (Q j) V)
    (hb : ∀ j, ∀ z ∈ V, ‖Q j z‖ ≤ C) (he : MapsTo embed W V) :
    ∃ T : RealSpace A r → RealSpace A r, AnalyticOnNhd ℝ T W ∧
      (∀ x ∈ W, Tendsto (fun j => trial hs.le (Q j) x) U (𝓝 (T x))) ∧
      (∀ x ∈ W, ∀ v, Tendsto (fun j => fderiv ℝ (trial hs.le (Q j)) x v) U
        (𝓝 (fderiv ℝ T x v))) ∧
      (∀ x ∈ W, ∀ n, ∀ v : Fin n → RealSpace A r, Tendsto (fun j =>
        iteratedFDeriv ℝ n (trial hs.le (Q j)) x v) U
        (𝓝 (iteratedFDeriv ℝ n T x v))) ∧ ∀ x ∈ W, IsCompactOperator (fderiv ℝ T x) := by
  let F := fun j => Space.restrict hs.le ∘ Q j
  have ha (j : J) : AnalyticOnNhd ℂ (F j) V := (Space.restrict hs.le).comp_analyticOnNhd (hd j)
  have hm (j : J) : MapsTo (F j) V {z | Controlled s (fun x => Space.read r x z) C} :=
    fun z hz => ((Q j z).controlled C).mpr (hb j z hz)
  obtain ⟨T,ht,_,hp,hq,hc⟩ := NormalFamily.real_cluster_jet U ho ha (Space.compact hs C) hm embed re he
  exact ⟨T,ht,hp,hq,hc⟩

theorem cluster_ball_jet (U : Ultrafilter J) (hs : r < s) {x : RealSpace A r} {δ : ℝ}
    (hd : ∀ j, AnalyticOnNhd ℂ (Q j) (ball (embed x) δ))
    (hb : ∀ j, ∀ z ∈ ball (embed x) δ, ‖Q j z‖ ≤ C) :
    ∃ T : RealSpace A r → RealSpace A r, AnalyticOnNhd ℝ T (ball x δ) ∧
      (∀ y ∈ ball x δ, Tendsto (fun j => trial hs.le (Q j) y) U (𝓝 (T y))) ∧
      (∀ y ∈ ball x δ, ∀ v, Tendsto (fun j => fderiv ℝ (trial hs.le (Q j)) y v) U
        (𝓝 (fderiv ℝ T y v))) ∧
      (∀ y ∈ ball x δ, ∀ n, ∀ v : Fin n → RealSpace A r, Tendsto (fun j =>
        iteratedFDeriv ℝ n (trial hs.le (Q j)) y v) U
        (𝓝 (iteratedFDeriv ℝ n T y v))) ∧ ∀ y ∈ ball x δ, IsCompactOperator (fderiv ℝ T y) := by
  refine cluster_jet U hs isOpen_ball hd hb ?_
  intro y hy
  rwa [mem_ball_iff_norm,← map_sub,norm_embed,← mem_ball_iff_norm]

end UniqueCFT.Report.Polymer.RealSpace
end
