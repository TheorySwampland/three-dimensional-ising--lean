module

public import StressTensor.Affine.Bound
public import StressTensor.Affine.Smooth

/-! Uniform one-cell second moment before removing either noise.
A constant crop radius suffices for the global score estimate. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Observation (L2Bound)
open UniqueCFT.Overlap (varianceScale varianceScale_pos)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le latticeRadius)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open StressTensor.Ward (noise restrictNoise)
open Locality (RawEstimate RawLocal Smooth)

variable {ν : CriticalState} {s : ℕ} {D : Finset Site}
    {A : Tensor} {α d H B M : ℝ}

theorem centered_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Site → ℝ} {u : Site → Point 2} {γ : Site → ℝ} (p : ↥D → ι) (i : ι)
    (h : ∀ T : Finset ↥D, L2Bound
      (Local.reportLaw (prior ν D) (fun ω => select T (signal D b ω) 0))
      (score ν D b u γ) B) :
    L2Bound (spinLaw ν D) (centered ν D b u γ p i) (B+B) := by
  have hm (P : Finset ι) : L2Bound (spinLaw ν D) (masked ν D b u γ p P) B := by
    have hv := (h (visible D p P)).comp (Y_preserving ν D b p P)
    refine (hv.comp (patternPair_preserving ν D)).congr (.of_forall fun z => ?_)
    simp only [Function.comp_apply,patternPair,Y_report,masked,spinScore]
  have hi : L2Bound (spinLaw ν D) (contrast ν D b u γ p i) (B+B) :=
    average_bound (F := masked ν D b u γ p) i (fun P _ => (hm (insert i P)).sub (hm P))
  exact (center_bound hi).congr (.of_forall fun z => (centered_eq _ _ _ _ _ _ _ z).symm)

def noisyCell (ν : CriticalState) (s : ℕ) (M : ℝ) (o : Site) (A : Tensor) :=
  fun z : CouplingSpace (translate o (domain s M)) =>
    noisy ν (translate o (domain s M)) s o A z.1 z.2

theorem noisy_four (ν : CriticalState) (hH : 0 ≤ H) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ᶠ s : ℕ in atTop, 0 < s → ∀ (o : Site) (A : Tensor),
      (∀ i j, |A i j| ≤ H) →
        L2Bound (spinLaw ν (translate o (domain s 4))) (noisyCell ν s 4 o A) J := by
  obtain ⟨C,hC,hg⟩ := Norm.global_bound ν one_pos
  let K := C*4^3*(6*H*4)
  refine ⟨K+K,by unfold K; positivity,?_⟩
  filter_upwards [hg] with s hs hsp o A hA
  have hp : 0 < (s:ℝ) := by exact_mod_cast hsp
  have hv := Partition.velocity_local hH hA hp.le (by norm_num : (1:ℝ) ≤ 4) o
  have hu (i : Site) (hi : i ∈ translate o (domain s 4)) :
      (latticeRadius (i-o):ℝ) ≤ 4 * s := by
    have hw := (Nat.cast_le (α := ℝ)).mpr
      (mem_box_iff_latticeRadius_le.mp (mem_translate.mp hi))
    exact (hw.trans (Nat.floor_le (by positivity : 0 ≤ (s:ℝ)*4))).trans_eq (mul_comm _ _)
  have hm (i : Site) : (strength ν s i)^2 ≤ 1 / varianceScale ν s :=
    (UniqueCFT.Sharp.amplitude_sq ν hp).le
  exact centered_bound (label (translate o (domain s 4)) s o) (origin _ s o)
    (b := strength ν s) (u := velocity A o) (γ := 0) (B := K)
    (fun T => hs 4 (by norm_num) o _ hu _ hm T _ (by positivity) _ hv.1
      (fun i j _ _ => hv.2 i j))

theorem four_subset (s : ℕ) (o : Site) (hM : 4 ≤ M) :
    translate o (domain s 4) ⊆ translate o (domain s M) :=
  fun _ hi => mem_translate.mpr (mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp (mem_translate.mp hi)).trans
      (Nat.floor_mono (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)))))

theorem affine_smooth (hH : 0 ≤ H) (hA : ∀ i j, |A i j| ≤ H) (s : ℕ) (y : Site) :
    Smooth y s H (velocity A y) 0 where
  value j := by
    apply (Partition.velocity_bound hA y y j).trans
    rw [sub_self,ConstructiveQFT.Model.Ising3D.ScalingLimit.latticeRadius_eq_zero.mpr rfl,
      Nat.cast_zero,mul_zero]
    positivity
  lip i j k := Partition.velocity_lipschitz hA y i j k
  gain _ := by simpa only [Pi.zero_apply,abs_zero] using hH

theorem Locality.RawLocal.noisy_mass (he : RawLocal ν α d)
    (hα : α ≤ 1) (hd : 1 ≤ d) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, Odd s → ∀ M : ℝ, 4 ≤ M →
      ∀ (o : Site) (A : Tensor), (∀ i j, |A i j| ≤ H) →
        L2Bound (ν.val.toMeasure.prod (noise (translate o (domain s M))))
          (noisyCell ν s M o A) C := by
  obtain ⟨B,hB,hb⟩ := he H 0 hH le_rfl
  obtain ⟨J,hJ,hj⟩ := noisy_four ν hH.le
  refine ⟨B+J,by positivity,?_⟩
  filter_upwards [hb,hj] with s hs hu ho M hM o A hA
  have h := four_subset s o hM
  have h₁ := (hu ho.pos o A hA).comp (restrictPair_preserving h ν)
  have h₂ := hs.1.noisy hα hd ho.pos h (domain_window s o (by linarith : 0 ≤ M))
    (domain_window s o (by norm_num : (0:ℝ) ≤ 4))
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by norm_num))
    (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)) (affine_smooth hH.le hA s o)
  rw [neg_zero,Real.rpow_zero,mul_one] at h₂
  exact (h₂.add h₁).congr (.of_forall fun z => sub_add_cancel _ _)

end StressTensor.Affine
end
