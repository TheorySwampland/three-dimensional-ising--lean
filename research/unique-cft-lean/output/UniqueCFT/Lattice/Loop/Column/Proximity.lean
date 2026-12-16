module

public import UniqueCFT.Lattice.Inner.Crown.Disk
public import UniqueCFT.Entropy.Loop.Column.ProximityDisk
import Mathlib.Tactic.Positivity

/-! The geometric estimate applies to actual finite Gibbs boxes
at arbitrary spacing, without any restriction on the incoming record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Column

open Real QFTModel.Ising3D Inner.Polygon UniqueCFT.Entropy.Partition

theorem exists_proximity (ν : CriticalState) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ω : Circle × ℂ) {P Q : Set ℂ} {T : Finset ℂ} {R δ : ℝ},
      0 < δ → δ ≤ R → Proximity P Q T R δ K →
      Budget (planeBox n) (Pinned.profile (planeBoxLaw n) (planeBox n))
        (Rectangle.clip (planeBox n) (position ω) P)
        (Rectangle.clip (planeBox n) (position ω) Q) (C*T.card*(1+log (2+R/δ))) := by
  obtain ⟨e,he,h⟩ := Half.exists_disk_budget ν
  obtain ⟨F,hF⟩ := Proximity.exists_net K
  have hl := Half.levelCost_pos
  have hk : 0 < K := zero_lt_one.trans_le hK
  refine ⟨Half.levelCost * (F.card+1) * (3*e),by positivity,?_⟩
  intro n ω P Q T R δ hd hr hp
  exact hp.budget hF hk hd hr he.le (Pinned.law _ _) (h n ω _ (by positivity))

end UniqueCFT.Entropy.Sweep.Column
end
