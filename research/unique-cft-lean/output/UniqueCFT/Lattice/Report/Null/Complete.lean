module

public import UniqueCFT.Lattice.Report.Null.LocalRapid
public import UniqueCFT.Lattice.Report.Null.PowerTail
import Mathlib.Tactic.Positivity

/-! The pointwise limit of a rapidly converging series is again a
rapidly localized reading. Every spatial seminorm has rapid tails. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {Y : Type} {u : ℕ → ↥(localized Y)}

theorem fast_limit (h : (fun n => u (n+1) - u n) ∈ fast Y) :
    ∃ f : ↥(localized Y), (fun n => u n - f) ∈ fast Y := by
  obtain ⟨B,_,hb⟩ := h 2 0
  have he (x : Site → Y) : ∃ t, Tendsto (fun n => (u n).val x) atTop (𝓝 t) := by
    refine power_limit (C := B) fun n => ?_
    have hh := hb n (.point x)
    rwa [pow_zero,one_mul] at hh
  choose f hf using he
  have hl (z : Probe Y) : Tendsto (fun n => z.read (u n).val) atTop (𝓝 (z.read f)) := by
    cases z with
    | point x => exact hf x
    | variation _ x y _ => exact (hf x).sub (hf y)
  have ht (d p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (z : Probe Y),
      (1+(n:ℝ))^d * (z.weight^p * |z.read (u n).val - z.read f|) ≤ C := by
    obtain ⟨C,hC,hc⟩ := h (d+2) p
    refine ⟨C * ∑' j, spare j,mul_nonneg hC (tsum_nonneg spare_pos),fun n z => ?_⟩
    exact power_tail (pow_nonneg z.positive.le p)
      (fun j => by simpa only [Submodule.coe_sub,map_sub] using hc j z) (hl z) n
  have hm : f ∈ localized Y := by
    intro p
    obtain ⟨C,hC,hc⟩ := ht 0 p
    obtain ⟨D,hD,hd⟩ := (u 0).property p
    refine ⟨C+D,add_nonneg hC hD,fun z => ?_⟩
    have hh := hc 0 z
    rw [pow_zero,one_mul,abs_sub_comm] at hh
    have hu : |z.read f| ≤ |z.read f - z.read (u 0).val| + |z.read (u 0).val| :=
      (by simpa only [sub_add_cancel] using abs_add_le (z.read f - z.read (u 0).val) (z.read (u 0).val))
    refine (mul_le_mul_of_nonneg_left hu (pow_nonneg z.positive.le p)).trans ?_
    rw [mul_add]
    exact add_le_add hh (hd z)
  refine ⟨⟨f,hm⟩,fun d p => ?_⟩
  obtain ⟨C,hC,hc⟩ := ht d p
  exact ⟨C,hC,fun n z => by rw [Submodule.coe_sub,map_sub]; exact hc n z⟩

def localRapid (Y : Type) : Rapid ℝ ↥(localized Y) where
  sequences := fast Y
  separated := fast_separated
  delayed := fast_delay
  complete _ h := fast_limit h

end UniqueCFT.Report.Null
end
