module

public import UniqueCFT.Lattice.Strip.Window.GermRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Simultaneous approximation under two sampling laws

A family of finite readings may be evaluated by two different linear
maps. If the second norm is eventually controlled by the first, then
convergence in the first realization transfers on the closed span of
the vectors that admit simultaneous approximations.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Density

open Filter
open scoped Topology

variable {E F H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {X : ℕ → Type*} [∀ n, AddCommGroup (X n)] [∀ n, Module ℝ (X n)]
    (J : E →ₗᵢ[ℝ] H) (L : F →ₗᵢ[ℝ] K)
    (A : ∀ n, X n →ₗ[ℝ] H) (B : ∀ n, X n →ₗ[ℝ] K)

def simultaneous : Submodule ℝ E where
  carrier := {x | ∃ (y : F) (f : ∀ n, X n),
    Tendsto (fun n => A n (f n)) atTop (𝓝 (J x)) ∧
    Tendsto (fun n => B n (f n)) atTop (𝓝 (L y))}
  zero_mem' := ⟨0,0,by simp,by simp⟩
  add_mem' := by
    rintro x y ⟨x',f,hf,hf'⟩ ⟨y',g,hg,hg'⟩
    refine ⟨x'+y',f+g,?_,?_⟩
    · simpa only [Pi.add_apply,map_add] using hf.add hg
    · simpa only [Pi.add_apply,map_add] using hf'.add hg'
  smul_mem' := by
    rintro c x ⟨y,f,hf,hg⟩
    refine ⟨c • y,c • f,?_,?_⟩
    · simpa only [Pi.smul_apply,map_smul] using hf.const_smul c
    · simpa only [Pi.smul_apply,map_smul] using hg.const_smul c

theorem transfer [CompleteSpace F] [CompleteSpace K]
    {C : ℝ} (hC : 0 < C)
    (hb : ∀ᶠ n in atTop, ∀ x y, dist (B n x) (B n y) ≤ C * dist (A n x) (A n y))
    {x : E} (hx : x ∈ (simultaneous J L A B).topologicalClosure)
    {f : ∀ n, X n} (hf : Tendsto (fun n => A n (f n)) atTop (𝓝 (J x))) :
    ∃ y : F, Tendsto (fun n => B n (f n)) atTop (𝓝 (L y)) := by
  have step (ε : ℝ) (hε : 0 < ε) :
      ∃ y : F, ∀ᶠ n in atTop, dist (B n (f n)) (L y) < ε := by
    let δ := (ε / 2) / C
    have hd : 0 < δ := div_pos (half_pos hε) hC
    obtain ⟨z,hz,hxz⟩ := Metric.mem_closure_iff.mp hx δ hd
    obtain ⟨y,g,hg,hg'⟩ := hz
    have he : dist (J x) (J z) < δ := by rwa [J.dist_map]
    refine ⟨y,?_⟩
    filter_upwards [hb,(hf.dist hg).eventually (gt_mem_nhds he),
      Metric.tendsto_nhds.mp hg' (ε / 2) (half_pos hε)] with n hn h₁ h₂
    have hlt : C * dist (A n (f n)) (A n (g n)) < ε / 2 :=
      (lt_div_iff₀' hC).mp h₁
    exact (dist_triangle _ (B n (g n)) _).trans_lt
      ((add_lt_add ((hn _ _).trans_lt hlt) h₂).trans_eq (add_halves ε))
  have hc : CauchySeq (fun n => B n (f n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨y,hy⟩ := step (ε / 2) (half_pos hε)
    obtain ⟨N,hN⟩ := eventually_atTop.mp hy
    refine ⟨N, fun m hm n hn => ?_⟩
    exact (dist_triangle_right _ _ (L y)).trans_lt
      ((add_lt_add (hN m hm) (hN n hn)).trans_eq (add_halves ε))
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  have hv' : v ∈ Set.range L := by
    rw [← L.isometry.isClosedEmbedding.isClosed_range.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨y,hy⟩ := step (ε / 2) (half_pos hε)
    obtain ⟨n,h₁,h₂⟩ := (hy.and (Metric.tendsto_nhds.mp hv _ (half_pos hε))).exists
    exact ⟨L y,⟨y,rfl⟩,(dist_triangle_left _ _ (B n (f n))).trans_lt
      ((add_lt_add h₂ h₁).trans_eq (add_halves ε))⟩
  obtain ⟨y,rfl⟩ := hv'
  exact ⟨y,hv⟩

end UniqueCFT.StripWindow.Density
end
