module

public import StressTensor.IsingIII.Generation.Wedge.Basic
public import UniqueCFT.Entropy.Transfer.GermClosure

/-! Bounded planar operators localized by enclosing magnetic wedges.
The vacuum identity for a compression requires only self-adjointness
and the vacuum fixed point of the compressing map. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair

open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Coupling
open RealTime.Schur (region opposite)
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped InnerProductSpace

/-- Localization in every spatial wedge containing the time-zero set. -/
def WedgeLocal (R : WightmanFamily 2) (K : Set ℂ) (A : GNS.space R →L[ℂ] GNS.space R) : Prop :=
  ∀ e b, planeLift '' K ⊆ region e b → A ∈ Edge.localAlg R (region e b)

theorem WedgeLocal.mul {R : WightmanFamily 2} {K L : Set ℂ}
    {A B : GNS.space R →L[ℂ] GNS.space R} (ha : WedgeLocal R K A) (hb : WedgeLocal R L B) :
    WedgeLocal R (K ∪ L) (A * B) :=
  fun e b h => mul_mem (ha e b ((Set.image_mono Set.subset_union_left).trans h))
    (hb e b ((Set.image_mono Set.subset_union_right).trans h))

namespace Fourth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P A B X Y : E →L[ℂ] E} {Ω : E}

theorem vacuum_read (hP : IsSelfAdjoint P) (hv : P Ω = Ω)
    (hc : B * P = P * B) (hb : ∀ x, B (P x) = P (A (P x))) (x : E) :
    ⟪Ω, B x⟫_ℂ = ⟪Ω, A (P x)⟫_ℂ := by
  have hp (v : E) : ⟪Ω, P v⟫_ℂ = ⟪Ω, v⟫_ℂ := by
    rw [← (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP).apply_clm, hv]
  rw [← hp (B x), ← mul_apply_eq_comp P, ← hc, mul_apply_eq_comp, hb, hp]

/-- Exchanging two lifts inside the vacuum reduces to commutation of
the original operator with the lift of the other one. -/
theorem vacuum_exchange (hP : IsSelfAdjoint P) (hv : P Ω = Ω)
    (hc : B * P = P * B) (hb : ∀ x, B (P x) = P (A (P x)))
    (he : Y * P = P * Y) (hy : ∀ x, Y (P x) = P (X (P x))) (ha : Commute A Y) :
    ⟪Ω, B (X Ω)⟫_ℂ = ⟪Ω, X (B Ω)⟫_ℂ := by
  have hb₀ : B Ω = P (A Ω) := by simpa only [hv] using hb Ω
  have hy₀ : Y Ω = P (X Ω) := by simpa only [hv] using hy Ω
  rw [vacuum_read hP hv hc hb, ← hy₀, ← mul_apply_eq_comp, ha.eq,
    mul_apply_eq_comp, vacuum_read hP hv he hy, hb₀]

/-- Matrix elements with an auxiliary cyclic algebra determine the
commutator. The auxiliary operator is inserted on the left of C. -/
theorem commute_of_exchange {M : VonNeumannAlgebra E} {C : E →L[ℂ] E}
    (hm : Entropy.PulseWord.Algebra.Cyclic M Ω)
    (hB : B ∈ M.commutant) (hC : C ∈ M.commutant)
    (he : ∀ D ∈ M, ⟪Ω, B ((D * C) Ω)⟫_ℂ = ⟪Ω, (D * C) (B Ω)⟫_ℂ) :
    Commute B C := by
  apply hm.ext (mul_mem hB hC) (mul_mem hC hB)
  intro D hD
  have hd := he (star D) (star_mem hD)
  have hb := VonNeumannAlgebra.mem_commutant_iff.mp hB _ (star_mem hD)
  rw [← mul_apply_eq_comp, ← mul_assoc, ← hb, mul_assoc, mul_apply_eq_comp,
    mul_apply_eq_comp (star D) C, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right] at hd
  exact hd

end Fourth
end StressTensor.IsingIII.EvenPair
end
