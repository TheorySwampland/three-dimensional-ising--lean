module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Motion.Boundary
public import StressTensor.IsingIII.OPE.Buffered.Tube.Motion.Linear
public import StressTensor.IsingIII.OPE.Buffered.Tube.Motion.Product.Main
public import StressTensor.IsingIII.OPE.Buffered.Tube.Motion.Wick.Main
public import StressTensor.IsingIII.OPE.Buffered.Tube.Relative.Cut

/-! A strictly ordered Euclidean scalar-slot variation determines its
real boundary on products of compact tests. No growth bound is needed
on the differentiated function. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube.Motion

open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open Filter MeasureTheory
open scoped Topology

variable {n : ℕ}

open UniqueCFT.Tube

variable {F G : ComplexConfig 2 n → ℂ} {D : Test 2 n → ℂ}

/-- A single real Ward variation is still a compact word. -/
theorem update_compact (Δ : ℝ) (i : Fin n) (k : Fin 10)
    (f : Fin n → RealTest) (hf : ∀ j, HasCompactSupport ⇑(f j))
    (d : RealTest) (hd : ∀ x, d x = (Δ - 3) * Ward.weight k x * f i x -
      fderiv ℝ (f i) x (Ward.velocity k x)) :
    HasCompactSupport ⇑(realTensor (Function.update f i d)) := by
  apply realTensor_compact
  intro j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self]
    exact variation_compact (hf i) hd
  · rw [Function.update_of_ne hj]
    exact hf j

/-- The formal transpose acts at the chosen letter, including its
divergence term. The boundary functional is specified on compact tests only. -/
theorem action_limit (hF : Boundary F D) (Δ : ℝ) (i : Fin n) (k : Fin 10)
    (f : Fin n → RealTest) (hf : ∀ j, HasCompactSupport ⇑(f j))
    (d : RealTest) (hd : ∀ x, d x = (Δ - 3) * Ward.weight k x * f i x -
      fderiv ℝ (f i) x (Ward.velocity k x))
    (η : Config 2 n) (hη : ForwardDirection η) :
    Tendsto (fun ε : ℝ => ∫ x : Config 2 n,
      action F Δ i k (approach x η ε) * ∏ j, (f j (x j) : ℂ)) (𝓝[>] 0)
      (𝓝 (D (realTensor (Function.update f i d)))) := by
  obtain ⟨w,hw,he⟩ := linear_boundary hF
  obtain ⟨V,B,hV,hB,hb⟩ := action_boundary hw Δ i k
  have ht : (Δ : ℂ) • B (realTensor f) - ∑ a, testDeriv i a (V a (realTensor f)) =
      realTensor (Function.update f i d) := by
    apply SchwartzMap.ext
    intro x
    have hv := transpose_product Δ i k f d hd (realTensor f) (realTensor_apply f)
      (fun a => V a (realTensor f)) (fun a => hV a (realTensor f)) x
    rw [realTensor_apply (Function.update f i d)]
    simpa only [Fin.sum_univ_three, sub_apply, smul_apply, smul_eq_mul, add_apply,
      hB, mul_assoc] using hv
  have h := hb.limit (realTensor f) (realTensor_compact hf) η hη
  rw [ht, he _ (update_compact Δ i k f hf d hd)] at h
  simpa only [realTensor_apply] using h

/-- From a single Euclidean slot formula on positive, strictly ordered
times to its magnetic Ward edge in every forward direction. -/
theorem magnetic_limit (hF : Boundary F D) (hG : DifferentiableOn ℂ G (forwardTube 2 n))
    (Δ : ℝ) (i : Fin n) (k : Fin 10)
    (h : ∀ x : Config 2 n, (∀ j, 0 < x j 0) → StrictMono (fun j => x j 0) →
      G (wickRotate x) = phase k * euclidean F Δ i (generator k) x)
    (f : Fin n → RealTest) (hf : ∀ j, HasCompactSupport ⇑(f j))
    (d : RealTest) (hd : ∀ x, d x = (Δ - 3) * Ward.weight k x * f i x -
      fderiv ℝ (f i) x (Ward.velocity k x))
    (η : Config 2 n) (hη : ForwardDirection η) :
    Tendsto (fun ε : ℝ => ∫ x : Config 2 n,
      G (approach x η ε) * ∏ j, (f j (x j) : ℂ)) (𝓝[>] 0)
      (𝓝 (D (realTensor (Function.update f i d)))) := by
  refine (action_limit hF Δ i k f hf d hd η hη).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  apply integral_congr_ae
  filter_upwards with x
  rw [action_eq hF.holo hG Δ i k h (IsingI.approach_mem_forwardTube hη hε x)]

#check @update_compact
#print axioms update_compact
#check @action_limit
#print axioms action_limit
#check @magnetic_limit
#print axioms magnetic_limit

end StressTensor.IsingIII.OPE.Buffered.Tube.Motion
end
