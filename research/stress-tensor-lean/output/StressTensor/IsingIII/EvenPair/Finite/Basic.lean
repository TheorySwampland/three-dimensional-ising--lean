module

public import StressTensor.IsingIII.EvenPair.Basic

/-! Vanishing mixed matrix elements at short positive time. A family with
vanishing cross terms and nonvanishing diagonal terms is linearly
independent in the parameter space, even without pointwise injectivity. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Finite

open Filter UniqueCFT.Diamond.Domain.Magnetic
open scoped Topology InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def Decays (w : ℝ → ℝ) (f g : ℝ → E) : Prop :=
  Tendsto (fun t => ⟪w t • f t, w t • g t⟫_ℂ) (𝓝[>] (0 : ℝ)) (𝓝 0)

namespace Decays

variable {w : ℝ → ℝ} {f g h : ℝ → E}

theorem symm (hfg : Decays w f g) : Decays w g f := by
  simpa only [Decays, Function.comp_def, map_zero, inner_conj_symm] using
    (Complex.continuous_conj.tendsto _).comp hfg

theorem add_right (hfg : Decays w f g) (hfh : Decays w f h) : Decays w f (g + h) := by
  simpa only [Decays, Pi.add_apply, smul_add, inner_add_right, add_zero] using
    Tendsto.add hfg hfh

theorem add_left (hfh : Decays w f h) (hgh : Decays w g h) : Decays w (f + g) h :=
  (hfh.symm.add_right hgh.symm).symm

theorem smul_right (hfg : Decays w f g) (a : ℂ) : Decays w f (a • g) := by
  simp only [Decays, Pi.smul_apply, smul_comm (M := ℝ) (N := ℂ), inner_smul_right]
  simpa only [mul_zero] using Tendsto.const_mul a hfg

theorem smul_left (hfg : Decays w f g) (a : ℂ) : Decays w (a • f) g :=
  (hfg.symm.smul_right a).symm

theorem real_smul_right (hfg : Decays w f g) (a : ℝ) : Decays w f (a • g) := by
  rw [← Complex.coe_smul]
  exact hfg.smul_right _

theorem cancel_right (hfg : Decays w f g) (hs : Decays w f (g + h)) : Decays w f h := by
  have hv := hs.add_right (hfg.real_smul_right (-1))
  rwa [neg_one_smul, add_comm g, add_assoc, add_neg_cancel, add_zero] at hv

theorem cancel_left (hfh : Decays w f h) (hs : Decays w (f + g) h) : Decays w g h :=
  (hfh.symm.cancel_right hs.symm).symm

theorem sum_right {ι : Type*} {F : ι → ℝ → E} (s : Finset ι)
    (hs : ∀ i ∈ s, Decays w f (F i)) : Decays w f (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Decays]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hs i (Finset.mem_insert_self _ _)).add_right
      (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))

end Decays

variable {K : Type*} [AddCommGroup K] [Module ℝ K]

/-- Test a real relation against one of the waves, leaving just its
diagonal term. This only uses convergence of cross terms to zero. -/
theorem independent {ι : Type*} {S : K →ₗ[ℝ] (ℝ → E)} {b : ι → K} {w : ℝ → ℝ}
    (hdiag : ∀ i, ¬ Decays w (S (b i)) (S (b i)))
    (hcross : ∀ i j, i ≠ j → Decays w (S (b i)) (S (b j))) :
    LinearIndependent ℝ b := by
  classical
  refine linearIndependent_iff'.mpr fun s g hz i hi => ?_
  by_contra hn
  have he : ∑ j ∈ s.erase i, g j • b j = -(g i) • b i := by
    rw [neg_smul, eq_neg_iff_add_eq_zero, Finset.sum_erase_add _ _ hi, hz]
  have hs : Decays w (S (b i)) (S (∑ j ∈ s.erase i, g j • b j)) := by
    rw [map_sum]
    refine Decays.sum_right _ fun j hj => ?_
    rw [map_smul]
    exact (hcross i j (Finset.mem_erase.mp hj).1.symm).real_smul_right _
  rw [he, map_smul] at hs
  exact hdiag i (by simpa only [inv_smul_smul₀ (neg_ne_zero.mpr hn)] using
    hs.real_smul_right (-(g i))⁻¹)

#check @Decays
#print axioms Decays
#check @Decays.symm
#print axioms Decays.symm
#check @Decays.add_right
#print axioms Decays.add_right
#check @Decays.add_left
#print axioms Decays.add_left
#check @Decays.smul_right
#print axioms Decays.smul_right
#check @Decays.smul_left
#print axioms Decays.smul_left
#check @Decays.real_smul_right
#print axioms Decays.real_smul_right
#check @Decays.cancel_right
#print axioms Decays.cancel_right
#check @Decays.cancel_left
#print axioms Decays.cancel_left
#check @Decays.sum_right
#print axioms Decays.sum_right
#check @independent
#print axioms independent

end StressTensor.IsingIII.EvenPair.Finite
end
