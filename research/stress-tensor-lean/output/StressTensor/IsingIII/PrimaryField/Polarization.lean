module

public import StressTensor.IsingIII.PrimaryField.Orbit
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Turn.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-! The tensor power of a proper rotation acts on lists of indices.
All identities include rank zero. Finite detection on a radial level
allows the angular neighborhood to depend on the test. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.PrimaryField

open Filter Set QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D hiding box Site
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField
  (Index Kernel IsPrimaryKernel Reads NoHigherSpin)
open RadialSpin.Intrinsic
open scoped Topology

variable {n ℓ : ℕ} {Δ r : ℝ} {Y : Config 2 n} {c : Point 2} {K : Kernel ℓ}

open scoped RealInnerProductSpace
open RadialSpin.Odd
open StressTensor.Primary.Frame (rotation_orthogonal)
open Matrix

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

def mix (Q : Tensor) (W : Index ℓ → E) (v : Index ℓ) : E :=
  ∑ w : Index ℓ, (∏ i, Q (w i) (v i)) • W w

theorem mix_one (W : Index ℓ → E) (v : Index ℓ) : mix 1 W v = W v := by
  rw [mix,Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
  · simp
  intro w _ hw
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  rw [Finset.prod_eq_zero (f := fun j => (1 : Tensor) (w j) (v j))
      (Finset.mem_univ i) (by simp [hi]),zero_smul]

theorem mix_mul (Q L : Tensor) (W : Index ℓ → E) (v : Index ℓ) :
    mix (Q*L) W v = mix L (mix Q W) v := by
  simp only [mix, Matrix.mul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (f := fun w u : Index ℓ =>
    ((∏ i, L (w i) (v i)) * ∏ i, Q (u i) (w i)) • W u)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_smul,Fintype.prod_sum (κ := fun _ : Fin ℓ => Fin 3)]
  apply congrArg (· • W u)
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib,mul_comm]

theorem mix_injective {Q : Tensor} (hQ : Q.transpose * Q = 1) :
    Function.Injective (mix (ℓ := ℓ) (E := E) Q) := by
  intro W V h
  funext v
  have hi : Q * Q.transpose = 1 := mul_eq_one_comm.mp hQ
  rw [← mix_one W v,← mix_one V v,← hi,mix_mul,mix_mul,h]

theorem mix_zero (Q : Tensor) : mix Q (0 : Index ℓ → E) = 0 := by
  funext v
  simp [mix]

theorem rotation_det {i j : Fin 3} (hij : i ≠ j) (t : ℝ) :
    (Primary.Frame.rotation i j t).det = 1 := by
  have he := congrArg Matrix.det (rotation_orthogonal i j (t/2))
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at he
  rw [← show t/2+t/2 = t by ring,rotation_add hij,Matrix.det_mul]
  exact he

theorem rotation_mix (i j : Fin 3) (t : ℝ) (W : Index ℓ → E) :
    mix (Primary.Frame.rotation i j t) W = RadialSpin.Odd.Rank.rotate i j t W := by
  funext v
  simp only [mix, RadialSpin.Odd.Rank.rotate, ← Primary.Frame.rotation_apply, axis, Matrix.mulVec_single_one]
  rfl

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {W : Index ℓ → Space μ} {i j : Fin 3}

theorem turns_all (hij : i ≠ j)
    (hl : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v, turn hμ i j t (W v) =
      mix (Primary.Frame.rotation i j t) W v) (t : ℝ) (v : Index ℓ) :
    turn hμ i j t (W v) = Rank.rotate i j t W v := by
  let P (s : ℝ) := ∀ u, turn hμ i j s (W u) = mix (Primary.Frame.rotation i j s) W u
  have hadd (s t : ℝ) (hs : P s) (ht : P t) : P (s+t) := by
    intro u
    rw [turn_add hμ hij, ht, rotation_add hij, mix_mul]
    unfold P at hs
    simp only [mix,map_sum,map_smul,hs]
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat t).eventually hl)).exists
  have hu (m : ℕ) : P ((m:ℝ) * (t/n)) := by
    induction m with
    | zero => simpa only [Nat.cast_zero,zero_mul,P] using hl.self_of_nhds
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact hadd _ _ ih he
  have h := hu n
  rw [mul_div_cancel₀ t (Nat.cast_ne_zero.mpr hn.ne')] at h
  rw [h v,rotation_mix]

theorem turns_of_tests {ι : Type*} (X : ι → Space μ)
    (ht : ∀ x : Space μ, (∀ a, ⟪X a,x⟫ = 0) → x = 0)
    (hm : ∀ v, Mode hcf.1 d (W v))
    (he : ∀ a (i j : Fin 3), i < j → ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v,
      ⟪X a,W v⟫ = ⟪turn hμ i j t (X a),mix (Primary.Frame.rotation i j t) W v⟫) :
    Rank.Covariant hμ W := by
  let := finite_level hμ hcf.1 d
  obtain ⟨s,hs⟩ := finite_detection (level hcf.1 d) X ht
  intro i j hij
  apply turns_all hμ hij.ne
  filter_upwards [(eventually_all_finset s).mpr fun a _ => he a i j hij] with t h v
  let V := mix (Primary.Frame.rotation i j t) W v
  have hv : V ∈ level hcf.1 d := by
    exact Submodule.sum_mem _ fun u _ =>
      Submodule.smul_mem _ _ ((mem_level_iff hμ hcf).mpr (hm u))
  have hm' : Mode hcf.1 d (turn hμ i j (-t) V) :=
    (((mem_level_iff hμ hcf).mp hv).reflect_mode hμ _).reflect_mode hμ _
  have hu : W v - turn hμ i j (-t) V = 0 := by
    apply hs _ (Submodule.sub_mem _ ((mem_level_iff hμ hcf).mpr (hm v))
      ((mem_level_iff hμ hcf).mpr hm'))
    intro a ha
    rw [inner_sub_right,← (turn hμ i j t).inner_map_map (X a) (turn hμ i j (-t) V),
      ← turn_add hμ hij.ne,add_neg_cancel,turn_zero]
    exact sub_eq_zero.mpr (h a ha v)
  rw [sub_eq_zero.mp hu,← turn_add hμ hij.ne,add_neg_cancel,turn_zero]

end StressTensor.IsingIII.PrimaryField
end

set_option pp.proofs true

#check @StressTensor.IsingIII.PrimaryField.mix
#check @StressTensor.IsingIII.PrimaryField.mix_one
#check @StressTensor.IsingIII.PrimaryField.mix_mul
#check @StressTensor.IsingIII.PrimaryField.mix_injective
#check @StressTensor.IsingIII.PrimaryField.mix_zero
#check @StressTensor.IsingIII.PrimaryField.rotation_det
#check @StressTensor.IsingIII.PrimaryField.rotation_mix
#check @StressTensor.IsingIII.PrimaryField.turns_all
#check @StressTensor.IsingIII.PrimaryField.turns_of_tests

#print axioms StressTensor.IsingIII.PrimaryField.mix
#print axioms StressTensor.IsingIII.PrimaryField.mix_one
#print axioms StressTensor.IsingIII.PrimaryField.mix_mul
#print axioms StressTensor.IsingIII.PrimaryField.mix_injective
#print axioms StressTensor.IsingIII.PrimaryField.mix_zero
#print axioms StressTensor.IsingIII.PrimaryField.rotation_det
#print axioms StressTensor.IsingIII.PrimaryField.rotation_mix
#print axioms StressTensor.IsingIII.PrimaryField.turns_all
#print axioms StressTensor.IsingIII.PrimaryField.turns_of_tests
