module

public import UniqueCFT.Conformal.Pressure.Upper.Orbit
public import UniqueCFT.Conformal.Modular.Borchers
public import UniqueCFT.Conformal.Modular.Limit.Base

/-! The relative-orbit identities on the two cuts are compared using
the vacuum modular covariance and the Borchers dilation relation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open UniqueCFT.Modular Geometry.Wedge Diamond.Domain
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {Ω ψ : H} {U : Flow (Motion H)} {A : TubeAxis H} {s : ℝ}

/-- A crossing of relative vectors on the two real boundaries. -/
def Crosses (U : Flow (Motion H)) (s : ℝ)
    (m : RelativeOrbit M Ω ψ) (m' : RelativeOrbit M.commutant Ω ψ)
    (n : RelativeOrbit N Ω ψ) (n' : RelativeOrbit N.commutant Ω ψ) : Prop :=
  ∀ t : ℝ, ⟪m.real (-t), n'.real t⟫_ℂ =
    ⟪m'.real (-t), U ((Real.exp t - 1) * s) (n.real t)⟫_ℂ

namespace HST

variable (h : HST M Ω U A)

theorem modular_shift (he : conjugate (U s) M = N) (k : Cyclic N Ω)
    (k' : Cyclic N.commutant Ω) (t : ℝ) :
    unitary (standard h.cyclic h.dual) t * unitary (standard k k') (-t) =
      U ((Real.exp t - 1) * s) := by
  have hb := borchers_scale h.cyclic h.dual h.positive h.fix h.half (Real.exp_pos t) s
  rw [Real.log_exp] at hb
  rw [unitary_covariant h.cyclic h.dual he (h.fix s) k k', ← mul_assoc, ← mul_assoc, hb,
    mul_assoc (U _), ← unitary_add, add_neg_cancel, unitary_zero, mul_one, sub_mul, one_mul,
    sub_eq_add_neg, U.add, U.neg]

theorem crosses (he : conjugate (U s) M = N) (k : Cyclic N Ω) (k' : Cyclic N.commutant Ω)
    {m : RelativeOrbit M Ω ψ} {m' : RelativeOrbit M.commutant Ω ψ}
    {n : RelativeOrbit N Ω ψ} {n' : RelativeOrbit N.commutant Ω ψ}
    (hm : ∀ t : ℝ, motion (standard h.cyclic h.dual) t (m.real (-t)) = m'.real (-t))
    (hn : ∀ t : ℝ, motion (standard k k') t (n.real (-t)) = n'.real (-t)) :
    Crosses U s m m' n n' := by
  intro t
  have hv := hn (-t)
  rw [neg_neg] at hv
  rw [← hm t, ← hv, ← h.modular_shift he k k' t]
  exact ((unitary (standard h.cyclic h.dual) t).inner_map_map _ _).symm

end HST
end UniqueCFT.Entropy.Pressure
end
