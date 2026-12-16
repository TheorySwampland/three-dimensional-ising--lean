module

public import UniqueCFT.Analysis.Normal.Jet
import Mathlib.Tactic.Positivity

/-! Pointwise limits of each multilinear coefficient retain the
uniform operator bound. The resulting sequence is a genuine formal
multilinear series on the original Banach space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.NormalFamily

open Set Filter Metric
open scoped Topology

variable {J E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {l : Filter J} [l.NeBot] {M : ℝ}

theorem multilinear_limit {n : ℕ} {g : J → E [×n]→L[ℂ] F}
    (hb : ∀ j, ‖g j‖ ≤ M)
    (ht : ∀ v, ∃ b, Tendsto (fun j => g j v) l (𝓝 b)) :
    ∃ L : E [×n]→L[ℂ] F, ‖L‖ ≤ M ∧ ∀ v, Tendsto (fun j => g j v) l (𝓝 (L v)) := by
  choose A hA using ht
  have ha (v) (i : Fin n) (x y : E) :
      A (Function.update v i (x+y)) = A (Function.update v i x) + A (Function.update v i y) :=
    tendsto_nhds_unique (hA _) (((hA _).add (hA _)).congr fun j =>
      ((g j).map_update_add _ _ _ _).symm)
  have hs (v) (i : Fin n) (t : ℂ) (x : E) :
      A (Function.update v i (t • x)) = t • A (Function.update v i x) :=
    tendsto_nhds_unique (hA _) (((hA _).const_smul t).congr fun j =>
      ((g j).map_update_smul _ _ _ _).symm)
  let L : MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => E) F := MultilinearMap.mk' A ha hs
  have hh (v) : ‖L v‖ ≤ M * ∏ i, ‖v i‖ :=
    le_of_tendsto (hA v).norm (.of_forall fun j => (g j).le_of_opNorm_le (hb j) v)
  have hm : 0 ≤ M := by
    obtain ⟨j,_⟩ := (Eventually.of_forall (f := l) fun _ => True.intro).exists
    exact (norm_nonneg _).trans (hb j)
  exact ⟨L.mkContinuous M hh,ContinuousMultilinearMap.opNorm_le_bound hm hh,hA⟩

variable [CompleteSpace F] {Q : J → E → F} {f : E → F} {x : E} {r : ℝ}

theorem coefficient_limit (hr : 0 < r) (hd : ∀ j, AnalyticOnNhd ℂ (Q j) (ball x r))
    (hb : ∀ j, ∀ z ∈ ball x r, ‖Q j z‖ ≤ M)
    (hf : ∀ z ∈ ball x r, Tendsto (fun j => Q j z) l (𝓝 (f z))) :
    ∃ p : FormalMultilinearSeries ℂ E F,
      (∀ n, ‖p n‖ ≤ (4*Real.exp 1/r)^n * M) ∧
      ∀ n v, Tendsto (fun j => coefficients (Q j) x n v) l (𝓝 (p n v)) := by
  have hu (n : ℕ) (v : Fin n → E) :
      ∃ b, Tendsto (fun j => coefficients (Q j) x n v) l (𝓝 b) := by
    obtain ⟨b,ht⟩ := jet_limit isOpen_ball hd hb hf n x (mem_ball_self hr) v
    exact ⟨_,ht.const_smul (Nat.factorial n : ℂ)⁻¹⟩
  choose p hp ht using fun n => multilinear_limit (g := fun j => coefficients (Q j) x n)
    (fun j => coefficient_bound hr (hd j) (hb j) n) (hu n)
  exact ⟨p,hp,ht⟩

end UniqueCFT.NormalFamily
end
