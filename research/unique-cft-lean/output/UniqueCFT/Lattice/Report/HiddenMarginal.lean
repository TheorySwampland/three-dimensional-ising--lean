module

public import UniqueCFT.Lattice.Report.HiddenEvidence

/-! The exact conditional law for one more hidden pin. A ratio of
positive masses agrees with sampling the target spin record first
and then drawing its posterior private letters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Hidden

open QFTModel.Ising3D MeasureTheory
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D : ℕ} {V : Allowed P D} (H : Hidden V)
    {J : Finset Site} {i : Site} (b : Site → P.menu.A) (u : H.Mask)

theorem evidence_erase (hi : i ∈ J) :
    H.evidence J b u =
      fun σ => H.evidence (J.erase i) b u σ * H.weight i (b i) (u i) σ :=
  funext fun _ => (Finset.prod_erase_mul J _ hi).symm

def fix (u : H.Mask) (i : Site) (v : H.State i) : H.Mask := Function.update u i (some v)

theorem evidence_fix (hi : i ∈ J) (v : H.State i) :
    H.evidence J b (H.fix u i v) =
      fun σ => H.evidence (J.erase i) b u σ * (H.atom i (b i) v * Collar.pin v.1 σ) := by
  have he : H.evidence (J.erase i) b (H.fix u i v) = H.evidence (J.erase i) b u := by
    funext σ
    exact Finset.prod_congr rfl fun j hj => congrArg (fun w => H.weight j (b j) w σ)
      (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _)
  rw [H.evidence_erase b (H.fix u i v) hi, he, fix, Function.update_self]
  rfl

theorem marginal_ratio (hi : i ∈ J) (hu : u i = none) (v : H.State i) :
    H.marginal i (b i) (H.evidence J b u) v = H.mass J b (H.fix u i v) / H.mass J b u := by
  unfold mass
  rw [H.evidence_fix b u hi v, H.evidence_erase b u hi,hu]
  exact H.marginal_mass i (b i) _ v

def kernel (hi : i ∈ J) (hu : u i = none) : Law (H.State i) where
  mass := H.marginal i (b i) (H.evidence J b u)
  positive v := (div_pos (H.mass_pos J b (H.fix u i v)) (H.mass_pos J b u)).trans_eq
    (H.marginal_ratio b u hi hu v).symm
  total := H.marginal_total i (b i) (H.evidence_local J b u) (H.mass_pos J b u)

theorem kernel_mass (hi : i ∈ J) (hu : u i = none) (v : H.State i) :
    (H.kernel b u hi hu).mass v = H.mass J b (H.fix u i v) / H.mass J b u :=
  H.marginal_ratio b u hi hu v

end UniqueCFT.Report.Hidden
end
