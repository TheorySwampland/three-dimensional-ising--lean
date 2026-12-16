module

public import UniqueCFT.Conformal.Modular.Tomita
public import UniqueCFT.Geometry.Wedge.Strong
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# From a translated modular ratio to equality of algebras

Every shift of size strictly below one comes directly from the two
modular groups. A strong limit gives one inclusion at size one. The
intertwining of polar conjugations then gives the reverse inclusion.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion

open Filter Geometry.Wedge Entropy.PulseWord.Algebra
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M N : VonNeumannAlgebra E} {Ω : E} {U : Flow (Motion E)}
    {S T : StandardSubspace E}

theorem conjugation_transport {u : Motion E} {J K : Conjugation E}
    (h : ∀ x, K.act (u x) = u (J.act x)) :
    K.image (conjugate u M) = conjugate u (J.image M) := by
  have hs (x : E) : u.symm (K.act x) = J.act (u.symm x) := by
    apply u.injective
    rw [← h, u.apply_symm_apply, u.apply_symm_apply]
  apply VonNeumannAlgebra.ext
  intro A
  rw [Conjugation.mem_image, mem_conjugate, mem_conjugate, Conjugation.mem_image]
  have he : u.conjStarAlgEquiv.symm (K.push A) = J.push (u.conjStarAlgEquiv.symm A) := by
    apply ContinuousLinearMap.ext
    intro x
    change u.symm (K.act (A (K.act (u x)))) = J.act (u.symm (A (u (J.act x))))
    rw [h, hs]
  rw [he]

theorem move_of_one_side (h : UniqueCFT.Modular.Cyclic M Ω)
    (h' : UniqueCFT.Modular.Cyclic M.commutant Ω)
    (k : UniqueCFT.Modular.Cyclic N Ω) (k' : UniqueCFT.Modular.Cyclic N.commutant Ω)
    {u : Motion E}
    (hp : ∀ x, polar (standard k k') (u x) = u (polar (standard h h') x))
    (hi : N ≤ conjugate u M) : conjugate u M = N := by
  let J := modularConjugation (standard h h')
  let K := modularConjugation (standard k k')
  have hc : N.commutant ≤ (conjugate u M).commutant := by
    have he := K.image_mono hi
    rw [conjugation_transport (J := J) (K := K) (u := u) hp] at he
    rw [conjugate_commutant, ← conjugation_image k k', ← conjugation_image h h']
    exact he
  apply le_antisymm _ hi
  intro A hA
  rw [← VonNeumannAlgebra.commutant_commutant N]
  exact VonNeumannAlgebra.mem_commutant_iff.mpr fun B hB =>
    (VonNeumannAlgebra.mem_commutant_iff.mp (hc hB) A hA).symm

def Ratio (S T : StandardSubspace E) (U : Flow (Motion E)) : Prop :=
  ∀ t : ℝ, unitary T (-t) * unitary S t = U (1 - Real.exp (-t))

theorem Ratio.at_lt (h : Ratio S T U) {x : ℝ} (hx : x < 1) :
    U x = unitary T (Real.log (1-x)) * unitary S (-Real.log (1-x)) := by
  have he := h (-Real.log (1-x))
  rw [neg_neg, Real.exp_log (sub_pos.mpr hx), sub_sub_cancel] at he
  exact he.symm

theorem Ratio.strong (h : Ratio S T U) : ToIdentity U (𝓝 0) := by
  intro x
  have hl : Tendsto (fun t : ℝ => Real.log (1-t)) (𝓝 0) (𝓝 0) := by
    have hf : ContinuousAt (fun t : ℝ => Real.log (1-t)) 0 :=
      (continuousAt_const.sub continuousAt_id).log (by simp)
    simpa using hf.tendsto
  have ht := ((motion_continuous S x).tendsto _).comp hl.neg
  rw [neg_zero, motion_zero] at ht
  have hh := (motion_joint T).continuousAt.tendsto.comp (hl.prodMk_nhds ht)
  simp only [Function.comp_def, motion_zero] at hh
  apply hh.congr'
  filter_upwards [gt_mem_nhds zero_lt_one] with t ht
  rw [h.at_lt ht]
  rfl

theorem move_of_ratio (h : UniqueCFT.Modular.Cyclic M Ω)
    (h' : UniqueCFT.Modular.Cyclic M.commutant Ω)
    (k : UniqueCFT.Modular.Cyclic N Ω) (k' : UniqueCFT.Modular.Cyclic N.commutant Ω)
    (hin : N ≤ M) (hr : Ratio (standard h h') (standard k k') U)
    (hp : ∀ x, polar (standard k k') (U 1 x) = U 1 (polar (standard h h') x)) :
    conjugate (U 1) M = N := by
  apply move_of_one_side h h' k k' hp
  have ht : ToIdentity U (𝓝[>] 0) := fun x => (hr.strong x).mono_left nhdsWithin_le_nhds
  have hh : conjugate (U 1)⁻¹ N ≤ M := by
    apply ht.closed
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hpos : 0 < t := ht
    rw [← conjugate_mul, ← U.neg, ← U.add,
      show t + -1 = -(1-t) by abel, U.neg, hr.at_lt (sub_lt_self _ hpos), mul_inv_rev,
      conjugate_mul, ← unitary_neg, ← unitary_neg, automorphism k k']
    exact (conjugate_mono _ hin).trans_eq (automorphism h h' _)
  simpa only [inv_inv] using conjugate_le.mp hh

end UniqueCFT.Modular.Inclusion
end
