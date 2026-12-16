module

public import UniqueCFT.Conformal.Modular.Translation
public import UniqueCFT.Conformal.Spectrum.Physical
public import UniqueCFT.Conformal.Domain.FutureCone

/-! Borchers scaling for arbitrary physical translations from half-sided
inclusions of the future directions. A noncausal translation is the
difference of two future translations with a common time displacement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open GNS.Spectrum
open Geometry.Wedge (conjugate)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion

variable {R : WightmanFamily 2} {M : VonNeumannAlgebra (GNS.space R)}

theorem translation_of_future {U : Geometry.Wedge.Motion (GNS.space R)} {r : ℝ}
    (h : ∀ e ∈ closedFutureCone 2,
      U * GNS.translationUnitary R e = GNS.translationUnitary R (r • e) * U)
    (x : Point 2) :
    U * GNS.translationUnitary R x = GNS.translationUnitary R (r • x) * U := by
  apply mul_left_cancel (a := GNS.translationUnitary R (r • (speed x • Diamond.time)))
  rw [← mul_assoc, ← h _ (time_scale_future (speed_nonneg x)), mul_assoc,
    ← GNS.translationUnitary_add, h _ (speed_add_future x), smul_add,
    GNS.translationUnitary_add, mul_assoc]

variable (h : StandardAt M (GNS.vacuum R))
    (hi : ∀ {e : Point 2}, e ∈ closedFutureCone 2 → ∀ t : ℝ, 0 ≤ t →
      conjugate (GNS.translationUnitary R (t • e)) M ≤ M)

include hi

theorem modular_translation_unitary (s : ℝ) (x : Point 2) :
    Modular.unitary (standard h.1 h.2) s * GNS.translationUnitary R x =
      GNS.translationUnitary R (Real.exp s • x) * Modular.unitary (standard h.1 h.2) s := by
  apply translation_of_future
  intro e he
  have heq := GNS.translation_scale he h (hi he) (Real.exp_pos s) 1
  rwa [boostAt_eq h, Real.log_exp, one_smul, mul_one] at heq

theorem modular_translation (s : ℝ) (x : Point 2) (ξ : GNS.space R) :
    Modular.unitary (standard h.1 h.2) s (GNS.translation R x ξ) =
      GNS.translation R (Real.exp s • x) (Modular.unitary (standard h.1 h.2) s ξ) :=
  DFunLike.congr_fun (modular_translation_unitary h hi s x) ξ

theorem past_stable_of_half : PastStable (Edge.clock R) M := by
  intro t ht X hX
  let U := GNS.translationUnitary R (t • Diamond.time)
  have hm : M ≤ conjugate U M := by
    have ha := hi time_future (-t) (neg_nonneg.mpr ht)
    rw [neg_smul,GNS.translationUnitary_neg] at ha
    rw [← inv_inv U,← Geometry.Wedge.conjugate_le]
    exact ha
  have hY : U.conjStarAlgEquiv X ∈ (conjugate U M).commutant := by
    rw [Geometry.Wedge.conjugate_commutant,Geometry.Wedge.mem_conjugate,
      StarAlgEquiv.symm_apply_apply]
    exact hX
  have hZ : U.conjStarAlgEquiv X ∈ M.commutant :=
    VonNeumannAlgebra.mem_commutant_iff.mpr fun A hA =>
      VonNeumannAlgebra.mem_commutant_iff.mp hY A (hm hA)
  change (GNS.translation R (t • Diamond.time)).comp
    (X.comp (GNS.translation R ((-t) • Diamond.time))) ∈ _
  rw [neg_smul]
  exact hZ

end UniqueCFT.Magnetic
end
