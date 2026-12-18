module

public import StressTensor.Primary.Rotation.Amplitude
public import StressTensor.Local.Support.Bound
public import StressTensor.Local.Grid.Upper
public import StressTensor.Affine.Amplified.Mask
import StressTensor.Affine.Norm.Main
import UniqueCFT.Observation.Entropy.Parameter
import Mathlib.Tactic.Positivity

/-! Uniform root mean square bounds for an affine velocity with scalar
gain. The derivative uses the entire model even when an arbitrary
subset of its inputs is replaced by noise. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Rotation

open Filter MeasureTheory ProbabilityTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Local StressTensor.Affine UniqueCFT.Observation UniqueCFT.Observation.Mixture
open StressTensor.Affine.Norm (tangentMoment tensor coefficient energy tangentDensity)
open UniqueCFT.Overlap (varianceScale)
open scoped Topology RealInnerProductSpace

open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open UniqueCFT.Overlap (varianceScale_pos)
open UniqueCFT.Transfer (record)

variable {M s : ℕ}

theorem gain_score (ν : CriticalState) (D : Finset Site) (b : Site → ℝ) (γ : ℝ)
    (y : Space D) :
    Affine.score ν D b 0 (fun _ => γ) y =
      γ * Local.score (prior ν D) (signal D b) (signal D b) y := by
  have he : direction D b 0 (fun _ => γ) = γ • signal D b := by
    funext w
    ext i
    simp only [direction,record,signal,rawSignal,rawDirection,change,WithLp.ofLp_toLp,
      Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,Pi.smul_apply,
      PiLp.smul_apply,smul_eq_mul]
    ring
  rw [Affine.score,he,Local.score_smul]

theorem dose (ν : CriticalState) (hs : 0 < s) (i : Site) :
    strength ν s i ^ 2 ≤ 1 / varianceScale ν s :=
  (UniqueCFT.Sharp.amplitude_sq ν (Nat.cast_pos.mpr hs)).le

theorem gain_bound (ν : CriticalState) (M : ℕ) (γ : ℝ) :
    ∃ C > 0, ∀ (s : ℕ), 0 < s → ∀ (D : Finset Site), D ⊆ Grid.Box s M →
      ∀ T : Finset ↥D, L2Bound
        (reportLaw (prior ν D) (fun w => select T (signal D (strength ν s) w) 0))
        (Affine.score ν D (strength ν s) 0 (fun _ => γ)) C := by
  obtain ⟨K,_,hk⟩ := Amplified.density_bound ν one_pos 4
  obtain ⟨B,_,hb⟩ := Amplified.exists_density_moments ν one_pos (β := 8) (by norm_num)
  obtain ⟨H,_,hh⟩ := Amplified.exists_density_moments ν one_pos (β := 4) (by norm_num)
  let r := 2*(M:ℝ)+1
  have hr : 1 ≤ r := le_add_of_nonneg_left (by positivity)
  let L := Real.sqrt (Real.exp (H*r^6)+Real.exp (B*r^6)+2*Real.exp (K*r^6)^2)
  refine ⟨1 + |γ| * L, by unfold L; positivity, ?_⟩
  intro s hs D hd T
  have hcard : (D.card:ℝ) ≤ r^3 * s^3 :=
    (Nat.cast_le.mpr (Finset.card_le_card hd)).trans (Grid.volume_bound hs M)
  have h₁ : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have h₂ (i : Site) (_ : i ∈ D) := dose ν hs i
  obtain ⟨b',hb',he⟩ := Amplified.exists_mask T (strength ν s) h₂
  rw [he]
  have hx := gain_weight _ _ (prior_nonneg ν D) (prior_total ν D)
    (hk s r h₁ hr D _ hcard h₂) (hb s r h₁ hr D _ hcard h₂).2
    (signal D b') (hh s r h₁ hr D _ hcard hb').1
  exact ((hx.const_mul γ).mono (le_add_of_nonneg_left zero_le_one)).congr
    (.of_forall fun y => (gain_score ν D _ γ y).symm)

theorem affine_gain_bound (ν : CriticalState) (hM : 0 < M) (A : Tensor) (γ : ℝ) :
    ∃ C > 0, ∀ᶠ s : ℕ in atTop, ∀ (D : Finset Site), D ⊆ Grid.Box s M →
      ∀ T : Finset ↥D, L2Bound
        (reportLaw (prior ν D) (fun w => select T (signal D (strength ν s) w) 0))
        (Affine.score ν D (strength ν s) (velocity A 0) (fun _ => γ)) C := by
  obtain ⟨G,hG,hg⟩ := gain_bound ν M γ
  obtain ⟨C,hC,h⟩ := Norm.global_bound ν one_pos
  obtain ⟨B,hb,hB⟩ := Partition.tensor_bound A
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  refine ⟨C*(M:ℝ)^3*(6*B*M)+G, by positivity, ?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with s hs hp D hD T
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hp
  have hd (i : Site) (hi : i ∈ D) : (latticeRadius (i-0):ℝ) ≤ (M:ℝ)*s := by
    rw [sub_zero,mul_comm]
    exact (Nat.cast_le.mpr (mem_box_iff_latticeRadius_le.mp (hD hi))).trans
      (Nat.floor_le (by positivity))
  obtain ⟨hu,hu'⟩ := Partition.velocity_local hb hB hs'.le hm 0
  have hv := hs _ hm 0 D hd _ (dose ν hp) T _ (by positivity : 0 ≤ 6*B*M) _
    hu (fun i j _ _ => hu' i j)
  refine (hv.add (hg s hp D hD T)).congr (.of_forall fun y => ?_)
  dsimp only
  rw [← Affine.score_add, add_zero, zero_add]

theorem both (ν : CriticalState) (hM : 0 < M) (A : Tensor) (γ : ℝ) :
    ∃ C > 0, ∀ᶠ s : ℕ in atTop, ∀ (D : Finset Site), D ⊆ Grid.Box s M →
      let S := Affine.score ν D (strength ν s) (velocity A 0) (fun _ => γ)
      L2Bound (stdGaussian (Space D)) S C ∧
      L2Bound (reportLaw (prior ν D) (signal D (strength ν s))) S C := by
  obtain ⟨C,hC,he⟩ := affine_gain_bound ν hM A γ
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with s hs D hD
  have h₀ := hs D hD ∅
  have h₁ := hs D hD Finset.univ
  rw [Support.empty_report] at h₀
  have hf : (fun w => select Finset.univ (signal D (strength ν s) w) 0) =
      signal D (strength ν s) := by
    funext w
    ext i
    simp
  rw [hf] at h₁
  exact ⟨h₀,h₁⟩

end StressTensor.Primary.Rotation
end
