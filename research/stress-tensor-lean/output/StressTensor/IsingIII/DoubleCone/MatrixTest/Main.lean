module

public import StressTensor.IsingIII.DoubleCone.MatrixTest.Basic
public import StressTensor.IsingIII.DoubleCone.InverseFrame

/-! The normalized Lorentzian differentials induce a bijection of real
matrix windows on the double cone and the right wedge. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint
open scoped Topology ContDiff

#check @LInv_g
#check @L_gInv
#check @TensorTest.equiv
#check @TensorTest.push_image
#check @TensorTest.push_symm

theorem forward_frame (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => L x i j) cone :=
  fun _ hx => (contDiffAt_L_entry (d_pos hx) i j).contDiffWithinAt

theorem backward_frame (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun y => LInv y i j) wedge :=
  fun _ hy => (contDiffAt_LInv_entry (dInv_pos hy) i j).contDiffWithinAt

/-- Contravariant stress tests on the double cone and wedge correspond
by the normalized differential on both indices. -/
def tensorEquiv : TensorTest cone ≃ TensorTest wedge :=
  TensorTest.equiv (Q := L) (R := LInv) forward backward forward_frame backward_frame
    (fun _ hx => LInv_g hx) (fun _ hy => L_gInv hy)

theorem tensorEquiv_apply (F : TensorTest cone) {x : Point 2} (hx : x ∈ cone) :
    readTest (tensorEquiv F).val (g x) = transform (L x) (readTest F.val x) :=
  TensorTest.push_image (Q := L) forward forward_frame F hx

theorem tensorEquiv_symm_apply (F : TensorTest wedge) {y : Point 2} (hy : y ∈ wedge) :
    readTest (tensorEquiv.symm F).val (gInv y) = transform (LInv y) (readTest F.val y) :=
  TensorTest.push_image (Q := LInv) backward backward_frame F hy

/-- Symmetry is preserved and reflected at each pair of corresponding points. -/
theorem tensorEquiv_symm_at (F : TensorTest cone) {x : Point 2} (hx : x ∈ cone) :
    (readTest (tensorEquiv F).val (g x)).IsSymm ↔ (readTest F.val x).IsSymm := by
  rw [tensorEquiv_apply F hx]
  refine ⟨fun hh => ?_, transform_symm _⟩
  have h := transform_symm (LInv (g x)) hh
  rwa [transform_comp, LInv_g hx, transform_id] at h

theorem tensorEquiv_symmetric (F : TensorTest cone)
    (hs : ∀ x ∈ cone, (readTest F.val x).IsSymm) (y : Point 2) :
    (readTest (tensorEquiv F).val y).IsSymm :=
  TensorTest.push_symm (Q := L) forward forward_frame F hs y

theorem tensorEquiv_symm_symmetric (F : TensorTest wedge)
    (hs : ∀ y ∈ wedge, (readTest F.val y).IsSymm) (x : Point 2) :
    (readTest (tensorEquiv.symm F).val x).IsSymm :=
  TensorTest.push_symm (Q := LInv) backward backward_frame F hs x

theorem tensorEquiv_symmetric_iff (F : TensorTest cone) :
    (∀ y, (readTest (tensorEquiv F).val y).IsSymm) ↔
      ∀ x, (readTest F.val x).IsSymm := by
  constructor
  · intro hs x
    simpa only [Equiv.symm_apply_apply] using
      tensorEquiv_symm_symmetric (tensorEquiv F) (fun y _ => hs y) x
  · exact fun hs => tensorEquiv_symmetric F (fun x _ => hs x)

#check @tensorEquiv
#check @tensorEquiv_apply
#check @tensorEquiv_symm_apply
#check @tensorEquiv_symmetric
#check @tensorEquiv_symm_at
#print axioms tensorEquiv_symm_at
#check @tensorEquiv_symm_symmetric
#check @tensorEquiv_symmetric_iff
#print axioms tensorEquiv
#print axioms tensorEquiv_apply
#print axioms tensorEquiv_symm_apply
#print axioms tensorEquiv_symmetric
#print axioms tensorEquiv_symm_symmetric
#print axioms tensorEquiv_symmetric_iff

end StressTensor.IsingIII.DoubleCone
end
