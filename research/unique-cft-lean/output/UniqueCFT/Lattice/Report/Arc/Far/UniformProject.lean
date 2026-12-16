module

public import UniqueCFT.Lattice.Report.Arc.Far.UniformRemainder
public import UniqueCFT.Lattice.Report.Null.Resampling.Result
import Mathlib.Tactic.Positivity

/-! Upgrade pointwise resampling estimates for a varying insertion
to a uniform estimate in one higher input seminorm. It suffices to
test the output with each of the defining localized probes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open Null Resampling Metric Filter Topology
open scoped Classical TensorProduct

variable {Y A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]

theorem probe_continuous (z : Probe Y) :
    let _ := localTopology Y
    Continuous (fun f : ↥(localized Y) => z.read f.val) := by
  let _ := localTopology Y
  have : IsTopologicalAddGroup ↥(localized Y) := (local_withSeminorms Y).isTopologicalAddGroup
  apply continuous_iff_continuousAt.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h : Continuous (fun g => gauge 0 (g-f)) :=
    ((local_withSeminorms Y).continuous_seminorm 0).comp (continuous_id.sub continuous_const)
  filter_upwards [h.continuousAt.eventually (eventually_lt_nhds (by
    simpa only [sub_self,map_zero] using hε : gauge 0 (f-f) < ε))] with g hg
  rw [Real.dist_eq]
  have hh := gauge_bound 0 (g-f) z
  rw [pow_zero,one_mul,Submodule.coe_sub,map_sub] at hh
  exact hh.trans_lt hg

variable [Fintype Y] {b : Base A} {w : Radial.Weight} {a : Y} {q : A ⊗[ℝ] Radial.Space Y}
    {E : ℝ → Type} [∀ e, AddCommGroup (E e)] [∀ e, Module ℝ (E e)]
    {L : ∀ e, Local A Y →ₗ[A] Mark A (E e)}
    {M : ∀ e, Mark A (E e) →ₗ[A] Local A Y}
    {d p : ℕ} {s : Finset ℝ}

theorem uniform_project
    (hL : let _ := localTopology Y; ∀ e, ScalarRead (L e))
    (h : ∀ V, FiniteOrder d p (fun k =>
      project b w a q k (V - ∑ e ∈ s, M e (L e V)))) (l : A →ₗ[ℝ] ℝ) :
    ∃ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ V (k : ℕ), (1+(k:ℝ))^d *
      gauge p (coefficient l (project b w a q k (V - ∑ e ∈ s, M e (L e V)))) ≤ C * total K V := by
  let _ := localTopology Y
  let G := fun i : ℕ × Probe Y =>
    i.2.read ∘ₗ (localized Y).subtype ∘ₗ coefficient l ∘ₗ
      (project b w a q i.1).restrictScalars ℝ
  let F := fun i => remainderRead L M s (G i)
  let R := fun i : ℕ × Probe Y => (1+(i.1:ℝ))^d * i.2.weight^p
  have hr (i) : 0 ≤ R i := mul_nonneg (by positivity) (pow_nonneg i.2.positive.le _)
  have he (i V) : F i V =
      i.2.read (coefficient l (project b w a q i.1 (V - ∑ e ∈ s, M e (L e V)))).val := by
    unfold F
    rw [remainderRead_apply,←map_sum,←map_sub]
    rfl
  have hc (i c) : Continuous (fun f : ↥(localized Y) => F i (c ⊗ₜ[ℝ] f)) := by
    have hu : Continuous (fun f : ↥(localized Y) => G i (c ⊗ₜ[ℝ] f)) :=
      (probe_continuous i.2).comp (project_continuous b w a q i.1 c l)
    simp only [F,remainderRead_apply]
    exact hu.sub (continuous_finsetSum _ fun e _ => hL e c
      (G i ∘ₗ (M e).restrictScalars ℝ))
  have hb (V) : ∃ C : ℝ, ∀ i, R i * |F i V| ≤ C * 1 := by
    obtain ⟨C,_,hC⟩ := h V l
    refine ⟨C,fun i => ?_⟩
    rw [he,mul_one]
    unfold R
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (gauge_bound p _ i.2) (by positivity)).trans (hC i.1)
  obtain ⟨K,C,hC,hh⟩ := scaled_read F (fun _ => 1) R (fun _ => one_pos) hr hc hb
  refine ⟨K,C,hC,fun V k => ?_⟩
  have hV := total_nonneg K V
  rw [←le_div_iff₀' (by positivity)]
  refine gauge_le _ _ (by positivity) fun z => ?_
  rw [le_div_iff₀' (by positivity)]
  have hu := hh V (k,z)
  rw [he,mul_one] at hu
  rw [←mul_assoc]
  exact hu

end UniqueCFT.Report.Arc.Far
end
