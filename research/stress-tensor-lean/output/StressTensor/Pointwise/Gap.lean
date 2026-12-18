module

public import StressTensor.Pointwise.Split
public import StressTensor.Pointwise.Cross

/-! Identify each relative-time displacement of a mixed configuration
with the reflected pairing of two actual positive words. -/

@[expose] public section
noncomputable section
namespace StressTensor.Pointwise

open Filter Set Metric QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.OsterwalderSchraderAxiom (timeReflection timeReflectionN)
open scoped Topology

variable {K : MixedKernel} {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {k m : ℕ} {S : Set (Fin k)} {T : Set (Fin m)}
    {x : Config 2 k} {y : Config 2 m} {a b : ℝ}

/-- No labels are in the buffer [a,b]. -/
def Gap (S : Set (Fin k)) (x : Config 2 k) (a b : ℝ) : Prop :=
  (∀ i ∉ S, x i 0 < a) ∧ (∀ i ∈ S, b < x i 0)

namespace Split

variable (p : Split S) (q : Split T)

def lowWord (A : Fin k → Tensor) (hx : Gap S x a b) (hy : Gap T y a b)
    (hs : IsSeparated x y) : PositiveWord where
  k := p.l
  m := q.l
  x := p.left a x
  y := q.left a y
  polarization := p.leftTensor A
  stressTime := p.left_positive hx.1
  magneticTime := q.left_positive hy.1
  separated := p.separated_left q a hs

def highWord (A : Fin k → Tensor) (hx : Gap S x a b) (hy : Gap T y a b)
    (hs : IsSeparated x y) : PositiveWord where
  k := p.r
  m := q.r
  x := p.right b x
  y := q.right b y
  polarization := p.rightTensor A
  stressTime := p.right_positive hx.2
  magneticTime := q.right_positive hy.2
  separated := p.separated_right q b hs

theorem ray_eq (hm : HasSeparatedLimit ν z ℓ K) (he : Rigid K)
    (A : Fin k → Tensor) {δ : ℝ}
    (hx : Gap S x a (a + δ)) (hy : Gap T y a (a + δ))
    (hs : IsSeparated x y) (t : ℝ) (ht : 0 < t + δ) :
    ray K (p.lowWord q A hx hy hs) (p.highWord q A hx hy hs) (t + δ) =
      K k m (move S x t) (move T y t) A := by
  let u := p.lowWord q A hx hy hs
  let v := p.highWord q A hx hy hs
  have hsep := Reflection.mirror_separated u (shift v _ ht.le)
  have htrans := (he.translate hsep
    (Fin.append (fun i => transform (Matrix.diagonal Reflection.timeSign) (p.leftTensor A i))
      (p.rightTensor A)) (Pi.single 0 a)).symm
  have hsep' := translate_separated hsep (Pi.single 0 a)
  simp only [u, v, lowWord, highWord, shift, p.join, q.join, p.tensor_join] at htrans hsep'
  have hperm := Conservation.kernel_reindex hm hsep' (A ∘ p.e) p.e.symm q.e.symm
  simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at hperm
  simp only [ray, lowWord, highWord, p.tensor_join]
  exact htrans.trans hperm.symm

end Split

/-- Self-pairing viewed as a formula on all configurations. Its continuity
is used only at the strictly positive separated ones. -/
def mass (K : MixedKernel) (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor) : ℝ :=
  K (k+k) (m+m) (Fin.append (timeReflectionN 2 x) x) (Fin.append (timeReflectionN 2 y) y)
    (Fin.append (fun i => transform (Matrix.diagonal Reflection.timeSign) (A i)) A)

def cost (K : MixedKernel) (p : Split S) (q : Split T) (A : Fin k → Tensor) (a b : ℝ)
    (x : Config 2 k) (y : Config 2 m) :=
  (mass K (p.left a x) (q.left a y) (p.leftTensor A) +
    mass K (p.right b x) (q.right b y) (p.rightTensor A)) / 2

theorem gap_extension (hm : MovingLimit ν z ℓ K) (he : Rigid K) (hc : Primary.Regular K)
    (p : Split S) (q : Split T) (A : Fin k → Tensor) {δ : ℝ}
    (hx : Gap S x a (a + δ)) (hy : Gap T y a (a + δ)) (hs : IsSeparated x y) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 δ) ∧
      (∀ z ∈ ball 0 δ, ‖G z‖ ≤ cost K p q A a (a+δ) x y) ∧
      ∀ t : ℝ, |t| < δ → G t = (K k m (move S x t) (move T y t) A : ℂ) := by
  obtain ⟨G,hG,hB,hreal⟩ := ray_disk hm he hc (p.lowWord q A hx hy hs)
    (p.highWord q A hx hy hs) (δ := δ)
  refine ⟨G, hG, hB, fun t ht => ?_⟩
  rw [hreal t ht, p.ray_eq q hm.separated he A hx hy hs t (by linarith [(abs_lt.mp ht).1])]

end StressTensor.Pointwise
end
