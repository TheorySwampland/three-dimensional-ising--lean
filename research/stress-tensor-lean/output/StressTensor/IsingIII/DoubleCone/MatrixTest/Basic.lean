module

public import StressTensor.IsingIII.DoubleCone.Scalar

/-! Compact real tensor tests and the component form of a smooth frame change. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint
open scoped Topology ContDiff

/-- Each entry is a real Schwartz test supported compactly inside O. -/
abbrev TensorTest (O : Set (Point 2)) :=
  {F : (Fin 3 × Fin 3) → RealTest // ∀ a, Window.Local O (F a)}

/-- Assemble the nine component tests into a matrix at a point. -/
def readTest (F : (Fin 3 × Fin 3) → RealTest) (x : Point 2) : Tensor :=
  Matrix.of fun i j => F (i, j) x

namespace TensorTest

variable {O P : Set (Point 2)} {G J : Point 2 → Point 2} {Q : Point 2 → Tensor}

theorem ext {F H : TensorTest O} (he : ∀ x ∈ O, readTest F.val x = readTest H.val x) :
    F = H := by
  apply Subtype.ext
  funext a
  exact (F.property a).ext (H.property a) fun x hx =>
    congrArg (fun M : Tensor => M a.1 a.2) (he x hx)

theorem outside (F : TensorTest O) {x : Point 2} (hx : x ∉ O) : readTest F.val x = 0 := by
  ext i j
  exact (F.property (i, j)).eq_zero hx

/-- A component of the transformed window before summing over the
two indices of its source. -/
def entry (t : Window.Transport O P G J)
    (hQ : ∀ i j, ContDiffOn ℝ ∞ (fun x => Q x i j) O) (F : TensorTest O)
    (i j k l : Fin 3) : Window.Test P :=
  Window.weighted t ((hQ i k).mul (hQ j l)) ⟨_, F.property (k, l)⟩

private theorem entry_image (t : Window.Transport O P G J)
    (hQ : ∀ i j, ContDiffOn ℝ ∞ (fun x => Q x i j) O) (F : TensorTest O)
    {x : Point 2} (hx : x ∈ O) (i j k l : Fin 3) :
    (entry t hQ F i j k l).val (G x) = Q x i k * Q x j l * F.val (k, l) x :=
  Window.weighted_image t ((hQ i k).mul (hQ j l)) ⟨_, F.property (k, l)⟩ hx

/-- Push the contravariant matrix test forward using a source-dependent frame. -/
def push (t : Window.Transport O P G J)
    (hQ : ∀ i j, ContDiffOn ℝ ∞ (fun x => Q x i j) O) (F : TensorTest O) : TensorTest P :=
  ⟨fun a => ∑ l, ∑ k, (entry t hQ F a.1 a.2 k l).val,
    fun a => Window.Local.univ_sum fun l =>
      Window.Local.univ_sum fun k => (entry t hQ F a.1 a.2 k l).property⟩

theorem push_image (t : Window.Transport O P G J)
    (hQ : ∀ i j, ContDiffOn ℝ ∞ (fun x => Q x i j) O) (F : TensorTest O)
    {x : Point 2} (hx : x ∈ O) :
    readTest (push t hQ F).val (G x) = transform (Q x) (readTest F.val x) := by
  ext i j
  simp only [readTest, Matrix.of_apply, push, sum_apply, entry_image t hQ F hx,
    transform, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring

variable {R : Point 2 → Tensor}

theorem push_inv (t : Window.Transport O P G J) (u : Window.Transport P O J G)
    (hQ : ∀ i j, ContDiffOn ℝ ∞ (fun x => Q x i j) O)
    (hR : ∀ i j, ContDiffOn ℝ ∞ (fun y => R y i j) P)
    (he : ∀ x ∈ O, R (G x) * Q x = 1) (F : TensorTest O) :
    push u hR (push t hQ F) = F := by
  apply TensorTest.ext
  intro x hx
  have ht := push_image u hR (push t hQ F) (t.maps hx)
  rw [t.left hx, push_image t hQ F hx, transform_comp, he x hx, transform_id] at ht
  exact ht

def equiv (t : Window.Transport O P G J) (u : Window.Transport P O J G)
    (hQ : ∀ i j, ContDiffOn ℝ ∞ (fun x => Q x i j) O)
    (hR : ∀ i j, ContDiffOn ℝ ∞ (fun y => R y i j) P)
    (he : ∀ x ∈ O, R (G x) * Q x = 1) (hf : ∀ y ∈ P, Q (J y) * R y = 1) :
    TensorTest O ≃ TensorTest P :=
  ⟨push t hQ, push u hR, push_inv t u hQ hR he, push_inv u t hR hQ hf⟩

theorem push_symm (t : Window.Transport O P G J)
    (hQ : ∀ i j, ContDiffOn ℝ ∞ (fun x => Q x i j) O) (F : TensorTest O)
    (hs : ∀ x ∈ O, (readTest F.val x).IsSymm) (y : Point 2) :
    (readTest (push t hQ F).val y).IsSymm := by
  by_cases hy : y ∈ P
  · have ht := push_image t hQ F (t.invMaps hy)
    rw [t.right hy] at ht
    rw [ht]
    exact transform_symm _ (hs _ (t.invMaps hy))
  rw [outside _ hy]
  exact Matrix.isSymm_zero

end TensorTest

#check @TensorTest.push_inv
#check @TensorTest.equiv
#check @TensorTest.push_symm
#print axioms TensorTest.push_inv
#print axioms TensorTest.equiv
#print axioms TensorTest.push_symm
#check @TensorTest
#check @readTest
#check @TensorTest.ext
#check @TensorTest.outside
#check @TensorTest.push
#check @TensorTest.push_image
#print axioms TensorTest.ext
#print axioms TensorTest.outside
#print axioms TensorTest.push
#print axioms TensorTest.push_image

end StressTensor.IsingIII.DoubleCone
end
