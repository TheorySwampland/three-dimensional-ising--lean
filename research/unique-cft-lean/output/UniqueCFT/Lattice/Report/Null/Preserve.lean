module

public import UniqueCFT.Lattice.Report.Null.Transport
import Mathlib.Tactic.Positivity

/-! Transfer of invisibility from exact finite exterior pairings.
This form also applies to limits of physical reports. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D MeasureTheory Instrument Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ ν : Measure (Site → A)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure]
    {Q P : Site → (Site → A) → Law A} {f : (Site → A) → ℝ} {a : A} {n : ℕ}
    {R : ((Site → A) → ℝ) → (Site → A) → ℝ}

theorem Lawful.resample_reverse (hμ : Lawful μ Q a) (hν : Lawful ν P a)
    (hR : Transport μ ν n R) (k : ℕ) (hf : Continuous f) :
    resample P a (box k) (R f) =
      resample P a (box k) (R (resample Q a (box (n*k)) f)) := by
  have hh := resample_continuous hμ.continuous a (box (n*k)) hf
  funext x
  apply tendsto_nhds_unique _ (hν.limit (hR.continuous _ hh) _ _)
  refine (hν.limit (hR.continuous _ hf) _ _).congr fun m => ?_
  refine pair_mean fun u hu => ?_
  obtain ⟨T,G,hT,hG,hp⟩ := hR.pair k _ (Finset.disjoint_left.mpr
    fun _ hi => (Finset.mem_sdiff.mp hi).2) u hu
  rw [hp _ hf,hp _ hh,hμ.mean hT hG hf]

theorem Lawful.reverse_invisible (hμ : Lawful μ Q a) (hν : Lawful ν P a)
    (hR : Transport μ ν n R) (hn : 0 < n) (hf : f ∈ invisible Q a) :
    R f ∈ invisible P a := by
  obtain ⟨hc,hh⟩ := Null.invisible_iff.mp hf
  refine ⟨hR.continuous _ hc,fun d => ?_⟩
  obtain ⟨C,hC,hc'⟩ := hh d
  refine ⟨C,hC,fun k x => ?_⟩
  rw [hμ.resample_reverse hν hR k hc,mul_comm,← le_div_iff₀ (by positivity)]
  refine resample_le (hR.bound _ (resample_continuous hμ.continuous _ _ hc) _ (fun y => ?_))
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ d)
    (abs_nonneg _)).trans (hc' (n*k) y)
  exact add_le_add_right (Nat.cast_le.mpr (Nat.le_mul_of_pos_left k hn)) _

end UniqueCFT.Report.Null
end
