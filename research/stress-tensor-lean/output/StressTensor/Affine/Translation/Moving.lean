module

public import StressTensor.Affine.Translation.Linear

/-! At every fixed positive physical grid width the origin, mask and
bounded rescaled velocity may vary arbitrarily with the mesh. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Response (arm arm_pos)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open Contact (coarseSide_pos physicalBox)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {μ : FieldLaw} {W : WightmanFamily 2} {Δ R h K : ℝ} {m : ℕ}

abbrev Active (R h a : ℝ) (o : Site) := Finset (Label (physicalBox R a) (width h a) o)

def activeMask (R h a : ℝ) (o : Site) (A : Active R h a o) :=
  visible (physicalBox R a) (label (physicalBox R a) (width h a) o) A

theorem constant_limit (hc : IsMagneticCFTLimit ν z μ W Δ) (hR : 1 ≤ R)
    (hh : 0 < h) (hh' : h < 1) (f : Fin m → RealTest)
    (o : ℝ → Site) (A : ∀ a, Active R h a (o a)) {v : ℝ → Point 2}
    (hK : 0 ≤ K) (hv : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i, |v a i| ≤ K*(width h a:ℝ)) :
    Tendsto (fun a : ℝ =>
      ∫ σ, ∫ w, score ν (physicalBox R a) (strength ν (width h a)) (fun _ => v a) 0
        (report (physicalBox R a) (strength ν (width h a)) (activeMask R h a (o a) (A a)) σ w) *
        Ward.observed (physicalBox R a) (strength ν (width h a)) (weights z a f) σ w
        ∂Ward.noise (physicalBox R a) ∂ν.val.toMeasure) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨η,κ,C,hη,hκ,hC,hp⟩ := exists_window_power ν m
  obtain ⟨P,hP,hb⟩ := mesh_weights hc hR hh hh' f
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (width_limit hh)
  have hd : Tendsto (fun a => 3*K*(C*(width h a:ℝ)^(-κ)*P^m)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_mul, Function.comp_apply] using
      ((((tendsto_rpow_neg_atTop hκ).comp ht).const_mul C).mul_const (P^m)).const_mul (3*K)
  refine squeeze_zero_norm' ?_ hd
  filter_upwards [hv,hb,mesh_geometry hR hh hh' hη,(width_limit hh).eventually hp]
    with a hav hw hg hu
  obtain ⟨B,hB,hp',hm,hl⟩ := hw
  have hs : 0 < (width h a:ℝ) := by exact_mod_cast coarseSide_pos h a⁻¹
  rw [Real.norm_eq_abs, ← sample_integral]
  refine constant_pair hs hK hav (Ward.sample_l2 ν _ _ _) (fun i => ?_)
  rw [sample_integral]
  have hi := hu _ hg.2.1 hg.2.2.1 (o a) (A a) i B (weights z a f) hB
    (fun j x _ => hm j x) (fun j x _ y _ => hl j x y)
  have ha := arm_pos ν (radius R a)
  exact hi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp' m)
    (by positivity))

theorem moving_limit (hc : IsMagneticCFTLimit ν z μ W Δ) (hR : 1 ≤ R)
    (hh : 0 < h) (hh' : h < 1) (f : Fin m → RealTest)
    (o : ℝ → Site) (A : ∀ a, Active R h a (o a)) (T : Tensor) {x : ℝ → Site}
    (hK : 0 ≤ K) (hx : ∀ᶠ a : ℝ in 𝓝[>] 0, (latticeRadius (x a):ℝ) ≤ K/a) :
    Tendsto (fun a : ℝ =>
      ∫ σ, ∫ w, score ν (physicalBox R a) (strength ν (width h a))
        (fun _ => velocity T (x a) 0) 0
        (report (physicalBox R a) (strength ν (width h a)) (activeMask R h a (o a) (A a)) σ w) *
        Ward.observed (physicalBox R a) (strength ν (width h a)) (weights z a f) σ w
        ∂Ward.noise (physicalBox R a) ∂ν.val.toMeasure) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,hb,hB⟩ := Partition.tensor_bound T
  refine constant_limit hc hR hh hh' f o A
    (show 0 ≤ 3*B*(2*K/h) by positivity) ?_
  filter_upwards [hx,mesh_geometry hR hh hh' zero_lt_one] with a hx' hg
  intro i
  have ha := hg.1
  have hs := hg.2.2.2.2.1
  refine (Partition.velocity_bound hB (x a) 0 i).trans ?_
  rw [IsingI.Harnack.radius_symm 0 (x a), sub_zero, mul_assoc (3*B)]
  refine mul_le_mul_of_nonneg_left (hx'.trans ?_) (by positivity)
  rw [div_le_iff₀ ha, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hh]
  nlinarith only [mul_le_mul_of_nonneg_left hs hK]

end StressTensor.Affine.Translation
end

