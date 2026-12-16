module

public import UniqueCFT.Conformal.Radial.Semigroup
public import UniqueCFT.Analysis.Semigroup.Smooth

/-! The physical radial evolution is smooth in operator norm at
positive times, uniformly over unit inputs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

include hμ hcf

theorem S_laws : SymmetricSemigroup.Laws (S hcf.1) where
  add hs ht := S_add hμ hcf hs ht
  symmetric t _ := S_symmetric hμ hcf t
  contract t _ := S_contract hcf.1 t

theorem S_contDiffOn_nat (n : ℕ) : ContDiffOn ℝ n (S hcf.1) (Set.Ioi 0) :=
  (S_laws hμ hcf).contDiffOn n

theorem S_contDiffOn : ContDiffOn ℝ 4 (S hcf.1) (Set.Ioi 0) :=
  S_contDiffOn_nat hμ hcf 4

theorem S_contDiffAt {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ 4 (S hcf.1) t :=
  (S_contDiffOn hμ hcf).contDiffAt (Ioi_mem_nhds ht)

end UniqueCFT.Radial
end
