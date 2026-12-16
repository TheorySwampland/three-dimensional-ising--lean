module

public import UniqueCFT.Conformal.Curve.CopyChain
public import UniqueCFT.Entropy.Curve.RecordGain
public import UniqueCFT.Entropy.Isolated.Continuity
import Mathlib.Tactic.Linarith

/-! Shrinking exteriors for a composite test. The quantum extension
of the measured part controls the entire information deficit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open PulseWord.Algebra Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B E X : VonNeumannAlgebra H} {S : ℕ → VonNeumannAlgebra H}

theorem mixed_exterior_info_tendsto [TopologicalSpace.SeparableSpace H]
    (v : Vacuum Ω) (ha : Approximable A) (hb : Approximable B) (hab : Apart A B)
    (he : Apart E E) (heb : E ≤ B)
    (hm : Monotone S) (hS : ∀ n, S n ≤ X) (hg : ∀ T, (∀ n, S n ≤ T) → X ≤ T)
    (hi : join A B ≤ S 0) (hf : FiniteInfo Ω (join A B) (S 0).commutant) :
    Tendsto (fun n => mutualInfo Ω (join A E) (S n).commutant) atTop
      (𝓝 (mutualInfo Ω (join A E) X.commutant)) := by
  have hj := v.recovery.join_approximable ha hb hab
  have ht := exterior_info_tendsto v hj hm hS hg hi hf
  have hu := (ht.sub_const (mutualInfo Ω (join A B) X.commutant)).add_const
    (mutualInfo Ω (join A E) X.commutant)
  rw [sub_self,zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
  · intro n
    apply FiniteInfo.mutual_mono _ v.unit (anti (hS n))
    exact hf.mono v.unit (join_mono le_rfl heb) (anti (hm (Nat.zero_le n)))
  intro n
  have hd : Apart (S n).commutant (join A B) := anti (hi.trans (hm (Nat.zero_le n)))
  have hf' := hf.mono v.unit le_rfl (anti (hm (Nat.zero_le n)))
  have h := gain_with_record (matrixChains H) v ha hb hab he heb (anti (hS n)) hd hf'
  rw [hf'.charge_inclusion v.unit v.recovery hj (anti (hS n)) hd] at h
  have h' := (ENNReal.ofReal_le_ofReal_iff
    (sub_nonneg.mpr (hf'.mutual_mono v.unit (anti (hS n))))).mp h
  dsimp only
  linarith only [h']

end UniqueCFT.Entropy.Isolated
end
