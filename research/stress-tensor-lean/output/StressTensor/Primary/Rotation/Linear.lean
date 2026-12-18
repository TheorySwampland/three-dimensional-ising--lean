module

public import StressTensor.Primary.Rotation.Observation
public import StressTensor.Affine.Translation.Raw

/-! Recentring the affine variation at an arbitrary observed cell adds
a constant velocity. The microscopic translation bound controls that
velocity uniformly up to the outermost occupied cell. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Rotation

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Local StressTensor.Affine UniqueCFT.Observation UniqueCFT.Observation.Mixture
open scoped Topology RealInnerProductSpace

open StressTensor.Affine.Translation (Uncentered Small Along rawPair activeMask Active
  maskedScore maskedScore_l2 rawPair_integral magneticSample sampleScore constant_pair)
open StressTensor.Contact (physicalBox coarseSide_pos)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ γ C h : ℝ} {A : Tensor} {m : ℕ}
    {f : Fin m → RealTest} {U V : ℝ → Site → Ward.Variation}

theorem raw_add (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (f : Fin m → RealTest) (C h a : ℝ) (o : Site) (T : Active C h a o)
    (u v : Ward.Variation) :
    rawPair ν z f C h a o T (u+v) =
      rawPair ν z f C h a o T u + rawPair ν z f C h a o T v := by
  have hi (b : Ward.Variation) : Integrable (fun x => maskedScore ν C h a o T b x *
      magneticSample ν z f C h a x) (Affine.law ν (physicalBox C a)) :=
    (maskedScore_l2 _ _ _ _ _ _ _).integrable_mul (Ward.sample_l2 _ _ _ _)
  rw [rawPair_integral,rawPair_integral,rawPair_integral,← integral_add (hi u) (hi v)]
  simp only [maskedScore,Prod.fst_add,Prod.snd_add,score_add,add_mul]

theorem raw_smul (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (f : Fin m → RealTest) (C h a : ℝ) (o : Site) (T : Active C h a o)
    (b : ℝ) (u : Ward.Variation) :
    rawPair ν z f C h a o T (b • u) = b * rawPair ν z f C h a o T u := by
  simp only [rawPair,Prod.smul_fst,Prod.smul_snd,score_smul,mul_assoc,integral_const_mul]

theorem small_add (hu : Small ν z f C h U) (hv : Small ν z f C h V) :
    Small ν z f C h (fun a x => U a x + V a x) := by
  obtain ⟨p,hp,hu⟩ := hu
  obtain ⟨q,hq,hv⟩ := hv
  refine ⟨fun a => p a + q a, by simpa using hp.add hq, ?_⟩
  filter_upwards [hu,hv] with a ha hb o j S
  rw [raw_add]
  exact (abs_add_le _ _).trans (add_le_add (ha o j S) (hb o j S))

theorem small_mul (hu : Small ν z f C h U) (b : RealTest) :
    Small ν z f C h (fun a x => b (latticePoint a x) • U a x) := by
  obtain ⟨p,hp,hu⟩ := hu
  let B := SchwartzMap.seminorm ℝ 0 0 b
  refine ⟨fun a => B*p a, by simpa using hp.const_mul B, ?_⟩
  filter_upwards [hu] with a ha o j S
  have hb (x) : |b x| ≤ B := SchwartzMap.norm_le_seminorm ℝ b x
  rw [raw_smul,abs_mul]
  exact mul_le_mul (hb _) (ha o j S) (abs_nonneg _) (apply_nonneg _ _)

def anchored (A : Tensor) (γ : ℝ) (_a : ℝ) (x : Site) : Ward.Variation :=
  (velocity A x,fun _ => γ)

def drift (A : Tensor) (_a : ℝ) (x : Site) : Ward.Variation :=
  (fun _ => velocity A x 0,0)

theorem drift_small (hc : IsMagneticCFTLimit ν z μ R Δ) (hC : 1 ≤ C)
    (hh : 0 < h) (hu : h < 1) (f : Fin m → RealTest) (A : Tensor) :
    Small ν z f C h (drift A) := by
  obtain ⟨B,hB,hb⟩ := Partition.tensor_bound A
  obtain ⟨p,hp,he⟩ := Translation.physical_score hc hC hh hu f
  let K := 3*B*(2*C/h + 1)
  have hK : 0 ≤ K := by
    have := zero_lt_one.trans_le hC
    unfold K
    positivity
  refine ⟨fun a => 3*K*p a, by simpa using hp.const_mul (3*K), ?_⟩
  filter_upwards [he,Translation.mesh_geometry hC hh hu zero_lt_one] with a ha hg o j T
  let x := center (physicalBox C a) (Translation.width h a) o.val j
  have hs := coarseSide_pos h a⁻¹
  have hs' : 0 < (Translation.width h a:ℝ) := by exact_mod_cast hs
  have hx : latticeRadius x ≤ Translation.radius C a + Translation.width h a :=
    mem_box_iff_latticeRadius_le.mp (Translation.row_location hs hg.2.1 ⟨o,j⟩)
  have hx' : (latticeRadius x:ℝ) ≤ (2*C/h+1)*Translation.width h a := by
    have hh' := (div_le_iff₀ hs').mp hg.2.2.2.1
    have hx'' := Nat.cast_le (α := ℝ) |>.mpr hx
    push_cast at hx''
    linarith only [hh',hx'']
  have hv (d : Fin 3) : |velocity A x 0 d| ≤ K*Translation.width h a := by
    refine (Partition.velocity_bound hb x 0 d).trans ?_
    rw [IsingI.Harnack.radius_symm 0 x,sub_zero,show K = _ from rfl,mul_assoc (3*B)]
    exact mul_le_mul_of_nonneg_left hx' (by positivity)
  simp only [rawPair,drift]
  rw [← Translation.sample_integral]
  exact constant_pair hs' hK hv (Ward.sample_l2 ν _ _ _) (ha _ T)

theorem anchored_small (hc : IsMagneticCFTLimit ν z μ R Δ) (hC : 1 ≤ C)
    (hh : 0 < h) (hu : h < 1) (f : Fin m → RealTest) (A : Tensor) (γ : ℝ)
    (h₀ : Small ν z f C h (fun _ _ => (velocity A 0,fun _ => γ))) :
    Small ν z f C h (anchored A γ) := by
  have he : anchored A γ = fun a x =>
      (velocity A 0,fun _ => γ) + drift A a x := by
    funext a x
    apply Prod.ext
    · exact velocity_shift A 0 x
    exact (add_zero _).symm
  rw [he]
  exact small_add h₀ (drift_small hc hC hh hu f A)

end StressTensor.Primary.Rotation
end
