module

public import UniqueCFT.Field.Spectrum.Packet
public import UniqueCFT.Field.Spectrum.Word

/-! Positive spectrum on the completed vacuum Hilbert space. This uses
only R5 and the existing GNS representation of the same distributions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open scoped InnerProductSpace

variable {d : ℕ} [NeZero d] (R : WightmanFamily d)

/-- Every future translation, including a null translation, has
distributional spectrum in the positive half-line. -/
theorem positiveSpectrum (e : Point d) (he : e ∈ closedFutureCone d) :
    PositiveSpectrum (timeGroup R e) := by
  intro f hf
  apply Family.ext_on_vectors (m := family R)
  intro v
  let y := packet (timeGroup R e) f (vector R v)
  have hz (u : List (Letter d)) : ⟪vector R u,y⟫_ℂ = 0 :=
    (inner_packet _ _ _ _).trans (word_negative R he hf u v)
  have hd : (fun x : space R => ⟪x,y⟫_ℂ) = fun _ => 0 := by
    apply (family R).dense_lift.equalizer (continuous_id.inner continuous_const) continuous_const
    funext p
    change ⟪(family R).lift p,y⟫_ℂ = 0
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => rw [map_add, inner_add_left, hp, hq, add_zero]
    | single u c =>
      rw [Family.lift_single, inner_smul_left]
      exact mul_eq_zero_of_right _ (hz u)
  exact inner_self_eq_zero.mp (congrFun hd y)

end UniqueCFT.GNS.Spectrum
end
