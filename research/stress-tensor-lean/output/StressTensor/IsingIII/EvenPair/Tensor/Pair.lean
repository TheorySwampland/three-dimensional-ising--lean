module

public import StressTensor.IsingIII.EvenPair.Tensor.Basic

/-! Multiplication of real local readings in the joint law. A product
representative is chosen before passing between the two measures. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Tensor

open Filter Set MeasureTheory UniqueCFT UniqueCFT.Coupling UniqueCFT.Radial
open UniqueCFT.Entropy.Kosaki
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ENNReal Topology RealInnerProductSpace

variable {μ : FieldLaw} {U V U' V' : Set (Point 2)} {C D : ℝ}

#check @productVector_ae_of
#check @memLp_congr_ae
#check @mem_lpMeas_iff_aestronglyMeasurable
#check @Lp.coeFn_add
#check @Lp.coeFn_smul
#check @lpMeas_le_of_pi
#check @Entropy.Planar.generate_intersections
#check @Entropy.Planar.pi_intersections
#check @Submodule.topologicalClosure_map

/-- The product on independent samples and its diagonal restriction
are obtained from a single measurable function of both local records. -/
theorem common_rep (f : localSpace μ U) (g : localSpace μ V) :
    ∃ F : TemperedField × TemperedField → ℝ,
      Measurable[(localField U).prod (localField V)] F ∧
      productVector f.val g.val =ᵐ[μ.toMeasure.prod μ.toMeasure] F ∧
      (fun ω => f.val ω * g.val ω) =ᵐ[μ.toMeasure] fun ω => F (ω,ω) := by
  obtain ⟨x,hx,he⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp f.property
  obtain ⟨y,hy,hk⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp g.property
  refine ⟨fun ω => x ω.1 * y ω.2, ?_, productVector_ae_of he hk, he.mul hk⟩
  exact (hx.measurable.comp (@measurable_fst _ _ (localField U) (localField V))).mul
    (hy.measurable.comp (@measurable_snd _ _ (localField U) (localField V)))

namespace Comparison

variable (h : Comparison μ U V C)
include h

theorem product_mem (f : localSpace μ U) (g : localSpace μ V) :
    MemLp (fun ω => f.val ω * g.val ω) 2 μ.toMeasure := by
  obtain ⟨F,hm,hp,hd⟩ := common_rep f g
  have hf := (memLp_congr_ae hp).mp (Lp.memLp _)
  exact (memLp_congr_ae hd).mpr (h.norm hm hf).1

/-- Product evaluated on the original configuration. -/
def pair (f : localSpace μ U) (g : localSpace μ V) : localSpace μ (U ∪ V) :=
  ⟨(h.product_mem f g).toLp _, by
    have hf := (mem_lpMeas_iff_aestronglyMeasurable.mp f.property).mono
      (localField_mono (show U ⊆ U ∪ V from subset_union_left))
    have hg := (mem_lpMeas_iff_aestronglyMeasurable.mp g.property).mono
      (localField_mono (show V ⊆ U ∪ V from subset_union_right))
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((hf.mul hg).congr (h.product_mem f g).coeFn_toLp.symm)⟩

theorem pair_ae (f : localSpace μ U) (g : localSpace μ V) :
    (h.pair f g).val =ᵐ[μ.toMeasure] fun ω => f.val ω * g.val ω :=
  (h.product_mem f g).coeFn_toLp

theorem pair_add_left (f f' : localSpace μ U) (g : localSpace μ V) :
    h.pair (f+f') g = h.pair f g + h.pair f' g := by
  apply Subtype.ext
  apply Lp.ext
  refine (h.pair_ae _ _).trans ((EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm))
  filter_upwards [h.pair_ae f g, h.pair_ae f' g, Lp.coeFn_add f.val f'.val] with ω ha hb hc
  simp only [Submodule.coe_add, Pi.add_apply, ha, hb, hc, add_mul]

theorem pair_add_right (f : localSpace μ U) (g g' : localSpace μ V) :
    h.pair f (g+g') = h.pair f g + h.pair f g' := by
  apply Subtype.ext
  apply Lp.ext
  refine (h.pair_ae _ _).trans ((EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm))
  filter_upwards [h.pair_ae f g, h.pair_ae f g', Lp.coeFn_add g.val g'.val] with ω ha hb hc
  simp only [Submodule.coe_add, Pi.add_apply, ha, hb, hc, mul_add]

theorem pair_smul_left (c : ℝ) (f : localSpace μ U) (g : localSpace μ V) :
    h.pair (c • f) g = c • h.pair f g := by
  apply Subtype.ext
  apply Lp.ext
  refine (h.pair_ae _ _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
  filter_upwards [h.pair_ae f g, Lp.coeFn_smul c f.val] with ω ha hb
  simp only [Submodule.coe_smul, Pi.smul_apply, ha, hb, smul_eq_mul, mul_assoc]

theorem pair_smul_right (c : ℝ) (f : localSpace μ U) (g : localSpace μ V) :
    h.pair f (c • g) = c • h.pair f g := by
  apply Subtype.ext
  apply Lp.ext
  refine (h.pair_ae _ _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
  filter_upwards [h.pair_ae f g, Lp.coeFn_smul c g.val] with ω ha hb
  simp only [Submodule.coe_smul, Pi.smul_apply, ha, hb, smul_eq_mul, mul_left_comm]

end Comparison

#check @common_rep
#print axioms common_rep
#check @Comparison.product_mem
#print axioms Comparison.product_mem
#check @Comparison.pair
#print axioms Comparison.pair
#check @Comparison.pair_ae
#print axioms Comparison.pair_ae
#check @Comparison.pair_add_left
#print axioms Comparison.pair_add_left
#check @Comparison.pair_add_right
#print axioms Comparison.pair_add_right
#check @Comparison.pair_smul_left
#print axioms Comparison.pair_smul_left
#check @Comparison.pair_smul_right
#print axioms Comparison.pair_smul_right

end StressTensor.IsingIII.EvenPair.Tensor
end
