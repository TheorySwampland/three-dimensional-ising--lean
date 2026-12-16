module

public import UniqueCFT.Analysis.Rigidity.Ward.GridIdentification
public import UniqueCFT.Analysis.Rigidity.Ward.ShellTrace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! The two offsets determine the logarithm of the physical cutoff.
A convergent error in one slot stays negligible when evaluated by
a fixed linear coordinate of the limiting kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Filter
open scoped Topology

theorem logRadius_offset (b d k i j : ℕ) :
    logRadius (b:ℝ)⁻¹ (gapLevel d k+j) =
      (k/(d+1)+i : ℕ) * Real.log b - (k+i+j : ℕ) * Real.log b := by
  have h : k/(d+1)+i ≤ k+i+j := by
    have := Nat.div_le_self k (d+1)
    omega
  rw [logRadius,← offset_gap d k i j,Nat.cast_sub h,Real.log_inv]
  ring

variable {ι E F W : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Kernel ι F W} {x : Profile.Config ι}

theorem Slots.insert_error (h : Slots K x) (l : W →ₗ[ℝ] ℝ)
    (p Q : E →L[ℝ] F) (J : ℝ → F →L[ℝ] F) (v : ι → E) (s : ι)
    (b d i j : ℕ) {a : ℕ → F}
    (ha : Tendsto (fun k : ℕ => a k -
      (Q (v s) + J ((k/(d+1)+i : ℕ)*Real.log b - (k+i+j : ℕ)*Real.log b) (p (v s))))
      atTop (𝓝 0)) :
    Tendsto (fun k => l (K x (Function.update (p ∘ v) s (a k))) -
      l (K x (insert p (Q + (J (logRadius (b:ℝ)⁻¹ (gapLevel d k+j))).comp p) v s)))
      atTop (𝓝 0) := by
  let L := (l.comp (slotRead h (p ∘ v) s).toLinearMap).toContinuousLinearMap
  have ht := (L.continuous.tendsto _).comp ha
  rw [map_zero] at ht
  refine ht.congr fun k => ?_
  rw [Function.comp_apply,map_sub,logRadius_offset]
  rfl

theorem Discard.inner {u v w z : Offset ℝ} (h : Discard (fun k i j => u k i j - v k i j))
    (hv : ∀ i j, Tendsto (fun k => v k i j - w k i j) atTop (𝓝 0))
    (hw : ∀ i j, Tendsto (fun k => w k i j - z k i j) atTop (𝓝 0)) :
    Discard (fun k i j => u k i j - z k i j) := by
  refine h.approx fun i j => ?_
  have ht := (hv i j).add (hw i j)
  rw [zero_add] at ht
  exact ht.congr fun k => by abel

end UniqueCFT.Rigidity.Ward
end
