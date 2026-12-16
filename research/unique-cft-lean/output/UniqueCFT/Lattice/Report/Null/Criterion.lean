module

public import UniqueCFT.Lattice.Report.Null.FixedMean
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Positivity

/-! Uniform rapid decay against finite exterior records characterizes
invisibility for pointwise continuous conditional kernels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D MeasureTheory Instrument Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)
open scoped Classical Topology

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure (Site → A)} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {Q : Site → (Site → A) → Law A} {f : (Site → A) → ℝ} {a : A}

theorem Lawful.limit (h : Lawful μ Q a) (hf : Continuous f) (S : Finset Site)
    (x : Site → A) :
    Tendsto (fun m => fixedMean μ (box m \ S) x f) atTop (𝓝 (resample Q a S f x)) := by
  let g := resample Q a S f
  have hg : Continuous g := resample_continuous h.continuous a S hf
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨T,U,hU,hs⟩ := isOpen_pi_iff.mp
    (Metric.isOpen_ball.preimage hg) x (Metric.mem_ball_self (half_pos he) :
      g x ∈ Metric.ball (g x) (ε/2))
  filter_upwards [eventually_subset_box T] with m hm
  have hd : Disjoint (box m \ S) S := Finset.disjoint_left.mpr
    fun _ hi => (Finset.mem_sdiff.mp hi).2
  rw [← h.pairing _ _ hd x f hf,Real.dist_eq]
  refine lt_of_le_of_lt (fixedMean_gap hg ?_) (half_lt_self he)
  intro y hy
  let w := overwrite S y (S.restrict x)
  have hw (i) (hi : i ∈ T) : w i = x i := by
    by_cases h : i ∈ S
    · simp [w,overwrite,h]
    exact (dite_eq_right h).trans (hy i (Finset.mem_sdiff.mpr ⟨hm hi,h⟩))
  have hh : g w ∈ Metric.ball (g x) (ε/2) :=
    hs (fun i hi => (hw i hi).symm ▸ (hU i hi).2)
  have heq : g w = g y :=
    resample_exterior (fun i hi => by simp [w,overwrite,hi])
  rw [Metric.mem_ball,Real.dist_eq,heq] at hh
  exact hh.le

theorem Lawful.invisible_iff (h : Lawful μ Q a) (hf : Continuous f) :
    f ∈ invisible Q a ↔ ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, ∀ O : Finset Site, Disjoint O (box k) → ∀ x,
        (1+(k:ℝ))^d * |fixedMean μ O x f| ≤ C := by
  constructor
  · intro hn d
    obtain ⟨C,hC,hc⟩ := (Null.invisible_iff.mp hn).2 d
    refine ⟨C,hC,fun k O hd x => ?_⟩
    rw [← h.pairing _ _ hd x f hf,mul_comm,←le_div_iff₀ (by positivity)]
    refine fixedMean_bound fun y _ => ?_
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact hc k y
  intro hh
  refine ⟨hf,fun d => ?_⟩
  obtain ⟨C,hC,hc⟩ := hh d
  refine ⟨C,hC,fun k x => ?_⟩
  refine le_of_tendsto ((h.limit hf (box k) x).abs.const_mul _) (.of_forall fun m => ?_)
  exact hc k _ (Finset.disjoint_left.mpr fun _ hi => (Finset.mem_sdiff.mp hi).2) x

end UniqueCFT.Report.Null
end
