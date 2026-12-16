module

public import UniqueCFT.Conformal.Roll.Regular
public import UniqueCFT.Entropy.Roll.ForwardLimit
public import UniqueCFT.Entropy.Curve.Reading
public import UniqueCFT.Entropy.Contact.Seam
public import UniqueCFT.Entropy.Pulse.Platform
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A shrinking charge at an arbitrary one-sided family of windows.
Only the larger radius is tested at finite total cost. The same fixed
testing wing may touch the initial disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra Set Filter Metric
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {U : ℝ → Set ℂ} {V : Set ℂ} {h : ℝ}

theorem shrinking (v : Vacuum Ω) (hm : PlanarLocal M)
    (hs : ∀ r : ℝ, 0 < r → PlanarMap Ω M M (fun z => r • z))
    (hh : 0 < h) (hu : Monotone U)
    (hb : ∀ r : ℝ, 1 < r → ∀ᶠ m in 𝓝[>] (0 : ℝ), U m ⊆ ball 0 r)
    (ho : IsOpen V) (hv : Bornology.IsBounded V)
    (hd : Disjoint (ball 0 1) V) (ha : Disjoint (U h) V)
    (hf : charge Ω M (ball 0 1) (U h) V ≠ ⊤) :
    Tendsto (fun m => charge Ω M (ball 0 1) (U m) V) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let Q := fun m => join (M (ball 0 1)) (M (U m))
  have hQ : Monotone Q := fun _ _ he => join_mono le_rfl (hm.isotone (hu he))
  let a := fun n : ℕ => h*(1/((n:ℝ)+1))
  have hp (n : ℕ) : 0 < a n := by unfold a; positivity
  have hle (n : ℕ) : a n ≤ h := by
    exact mul_le_of_le_one_right hh.le ((div_le_one (by positivity)).mpr
      (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have ht : Tendsto a atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall hp⟩
    simpa only [mul_zero,a] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul h
  have he : (M (ball 0 1)).commutant ≤ limitHull (fun n => (Q (a n)).commutant) := by
    refine disk_exterior_hull (regular_unit_disk hm.isotone hs) ?_
    intro r hr
    filter_upwards [ht.eventually (hb r hr)] with n hn
    exact join_le.mpr ⟨hm.isotone (ball_subset_ball hr.le),hm.isotone hn⟩
  have hd' := hm.locality hd
  have ha' : Apart (Q h) (M V) := hd'.join_left (hm.locality ha)
  have hz := v.shrinking_charge (fun n => le_join_left _ _)
    (fun n => hQ (hle n)) he ha' (hm.matrix _ ho hv) hf
  refine tendsto_order.mpr ⟨fun _ hn => (not_lt_of_ge zero_le hn).elim,?_⟩
  intro r hr
  obtain ⟨n,hn⟩ := (hz.eventually_lt_const hr).exists
  filter_upwards [Ioc_mem_nhdsGT (hp n)] with m hm
  exact (chargeAt_le_of_interval v.unit le_rfl (hQ hm.2) hd'
    (ha'.mono (hQ (hle n)) le_rfl)).trans_lt hn

end UniqueCFT.Entropy.Sweep.Curve
end
