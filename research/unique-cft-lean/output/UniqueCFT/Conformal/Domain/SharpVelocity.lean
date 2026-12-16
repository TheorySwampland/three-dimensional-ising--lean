module

public import UniqueCFT.Conformal.Domain.SharpField
public import UniqueCFT.Conformal.Spectrum.Commutator

/-! Time variation differentiates the test before the unbounded
operator. A spare half heat step controls the derivative of the
incoming vector. This proves the Hamiltonian commutator required
by the positive-heat argument. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic

open Set Filter GNS.Spectrum
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {hU : PositiveSpectrum U} {A B : E → E}

/-- Real-time conjugation by the original reconstruction group. -/
def orbit (U : OneParameterUnitaryGroup E) (A : E → E) (x : E) (r : ℝ) :=
  U.U r (A (U.U (-r) x))

private theorem derivative_left {f : ℝ → E} {y z : E}
    (h₁ : HasDerivAt f y 0) (h₂ : HasDerivAt (fun r => U.U r (f r)) z 0) :
    HasDerivAt (fun r => U.U r (f 0)) (z-y) 0 := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hv := ((orbit_joint U).tendsto (0,y)).comp (ht.prodMk_nhds h₁.tendsto_slope_zero)
  simp only [Function.comp_def, U.zero, one_apply_eq_self, zero_add] at hv
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (h₂.tendsto_slope_zero.sub hv).congr (fun r => ?_)
  simp only [zero_add, U.zero, one_apply_eq_self]
  rw [show U.U r (r⁻¹ • (f r - f 0)) = r⁻¹ • U.U r (f r - f 0) from
    ((U.U r).restrictScalars ℝ).map_smul _ _, map_sub, ← smul_sub]
  congr 1
  abel

namespace Seed

variable (F : Seed hU A)

include F in
theorem incoming {s : ℝ} (hs : 0 < s) (x : E) :
    HasDerivAt (fun r => A (U.U (-r) ((groupHeat hU).T s x)))
      (-(Complex.I • A (energy U ((groupHeat hU).T s x)))) 0 := by
  let w := (groupHeat hU).T (s/2) x
  have hp : 0 < s/2 := half_pos hs
  have hw : w ∈ U.generatorDomain := (smooth_heat hU hp x).mem
  have hu : HasDerivAt (fun r => U.U (-r) w) (-(Complex.I • energy U w)) 0 := by
    have hv : HasDerivAt (fun r => U.U r w) (Complex.I • energy U w) (-(0 : ℝ)) := by
      rw [neg_zero]
      exact hasDerivAt_energy U hw
    simpa only [Function.comp_def, neg_smul, one_smul] using
      hv.scomp (0 : ℝ) (HasDerivAt.neg (hasDerivAt_id' (0 : ℝ)))
  have hh := (F.continuous hp).hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt 0 hu
  have he : (groupHeat hU).T s x = (groupHeat hU).T (s/2) w := by
    rw [show (groupHeat hU).T (s/2) w = (groupHeat hU).T (s/2 + s/2) x from
      ((groupHeat hU).add _ _ hp.le hp.le x).symm, add_halves]
  rw [he, (heat_preserves_energy hU hp.le hw).2]
  change HasDerivAt (fun r => F.continuous hp (U.U (-r) w))
    (F.continuous hp (-(Complex.I • energy U w))) 0 at hh
  rw [map_neg, map_smul] at hh
  refine hh.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [← (groupHeat hU).commute _ hp.le]
  rfl

include F in
theorem generator {s : ℝ} (hs : 0 < s) (x : E)
    (hd : HasDerivAt (orbit U A ((groupHeat hU).T s x)) (Complex.I • B ((groupHeat hU).T s x)) 0) :
    A ((groupHeat hU).T s x) ∈ U.generatorDomain ∧
      energy U (A ((groupHeat hU).T s x)) - A (energy U ((groupHeat hU).T s x)) =
        B ((groupHeat hU).T s x) := by
  have he := derivative_left (U := U) (F.incoming hs x) hd
  simp only [neg_zero, U.zero, one_apply_eq_self, sub_neg_eq_add, ← smul_add] at he
  obtain ⟨hm, hv⟩ := energy_derivative_eq U he
  exact ⟨hm, by rw [hv, add_sub_cancel_right]⟩

end Seed
end UniqueCFT.Diamond.Domain.Magnetic
end
