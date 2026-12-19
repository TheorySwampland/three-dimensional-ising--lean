module

public import StressTensor.IsingIII.DoubleCone.Transfer.Graph

/-! Global changes of spacetime coordinates with constant test density
and constant frame. The formula for each test holds also outside its support. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Geometry.Wedge (conjugate)
open FieldIdentity
open RealTime (Source)
open RealTime.Schur (SymmetricGraph)
open scoped InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ} {p : NormalizationTest}
    {hσ : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a}
    {V : GNS.space R ≃ₗᵢ[ℂ] GNS.space R}

variable {O P Q : Set (Point 2)} {D : Source hσ p ha} {M : RealTime.Unit.Model μ R p}

open QFTInfra.Foundation.Minkowski (IsProperOrthochronous metricAdjoint)
open RealTime (Index Smooth coordinate)
open RealTime.Oscillation (complexify)
open scoped SchwartzMap ContDiff

namespace Affine

structure Chart (O P : Set (Point 2)) where
  map : Point 2 ≃ₜ Point 2
  source : O.Nonempty
  forward : Window.Transport O P map map.symm
  backward : Window.Transport P O map.symm map

namespace Chart

def image (ho : IsOpen O) (hn : O.Nonempty) (e : Point 2 ≃ₜ Point 2)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm) : Chart O (e '' O) := by
  have hp := e.isOpenMap _ ho
  have hm : Set.MapsTo e O (e '' O) := fun x hx => ⟨x,hx,rfl⟩
  have hj : Set.MapsTo e.symm (e '' O) O := by
    rintro _ ⟨x,hx,rfl⟩
    rwa [e.symm_apply_apply]
  have hl : Set.LeftInvOn e.symm e O := fun x _ => e.symm_apply_apply x
  have hr : Set.LeftInvOn e e.symm (e '' O) := fun y _ => e.apply_symm_apply y
  exact ⟨e,hn,⟨ho,hp,hm,hj,hl,hr,e.continuous.continuousOn,hi.contDiffOn⟩,
    ⟨hp,ho,hj,hm,hr,hl,e.symm.continuous.continuousOn,he.contDiffOn⟩⟩

def linear (ho : IsOpen O) (hn : O.Nonempty) (e : Point 2 ≃L[ℝ] Point 2) :
    Chart O (e '' O) :=
  image ho hn e.toHomeomorph e.contDiff e.symm.contDiff

def shift (ho : IsOpen O) (hn : O.Nonempty) (b : Point 2) :
    Chart O ((fun x => x + b) '' O) :=
  image ho hn (Homeomorph.addRight b)
    (show ContDiff ℝ ∞ (fun x : Point 2 => x + b) by fun_prop)
    (show ContDiff ℝ ∞ (fun y : Point 2 => y - b) by fun_prop)

variable (c : Chart O P)

include c in
theorem target : P.Nonempty := by
  obtain ⟨x,hx⟩ := c.source
  exact ⟨_, c.forward.maps hx⟩

def scalar (r : ℝ) (hr : 0 < r) : Window.Test O ≃ Window.Test P :=
  Window.equiv (a := fun _ => r) (b := fun _ => r⁻¹) c.forward c.backward
    contDiffOn_const contDiffOn_const (fun _ _ => inv_mul_cancel₀ hr.ne')
    (fun _ _ => mul_inv_cancel₀ hr.ne')

theorem scalar_image (r : ℝ) (hr : 0 < r) (f : Window.Test O) {x : Point 2} (hx : x ∈ O) :
    (c.scalar r hr f).val (c.map x) = r * f.val x :=
  Window.weighted_image c.forward (a := fun _ => r) contDiffOn_const f hx

theorem scalar_apply (r : ℝ) (hr : 0 < r) (f : Window.Test O) (y : Point 2) :
    (c.scalar r hr f).val y = r * f.val (c.map.symm y) := by
  by_cases hy : y ∈ P
  · have he := c.scalar_image r hr f (c.forward.invMaps hy)
    rwa [c.map.apply_symm_apply] at he
  have hx : c.map.symm y ∉ O := by
    intro h
    have ht := c.forward.maps h
    rw [c.map.apply_symm_apply] at ht
    exact hy ht
  rw [(c.scalar r hr f).property.eq_zero hy, f.property.eq_zero hx, mul_zero]

theorem test_apply (f : Window.Test O) (y : Point 2) :
    (c.scalar 1 one_pos f).val y = f.val (c.map.symm y) := by
  rw [c.scalar_apply, one_mul]

variable (L J : Tensor) (hl : J * L = 1) (hr : L * J = 1)

def tensor (hl : J * L = 1) (hr : L * J = 1) : TensorTest O ≃ TensorTest P :=
  TensorTest.equiv (Q := fun _ => L) (R := fun _ => J) c.forward c.backward
    (fun _ _ => contDiffOn_const) (fun _ _ => contDiffOn_const) (fun _ _ => hl) (fun _ _ => hr)

theorem tensor_image (A : TensorTest O) {x : Point 2} (hx : x ∈ O) :
    readTest (c.tensor L J hl hr A).val (c.map x) = transform L (readTest A.val x) :=
  TensorTest.push_image (Q := fun _ => L) c.forward (fun _ _ => contDiffOn_const) A hx

theorem tensor_sum (A : TensorTest O) (w : Index) :
    (c.tensor L J hl hr A).val w = ∑ v : Index, (L w.1 v.1 * L w.2 v.2) •
      (c.scalar 1 one_pos ⟨_,A.property v⟩).val := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  change (∑ j, ∑ i, (TensorTest.entry (Q := fun _ => L) c.forward
    (fun _ _ => contDiffOn_const) A w.1 w.2 i j).val) = _
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  let f : Window.Test O := ⟨_,A.property (i,j)⟩
  let u := Window.weighted (a := fun _ => L w.1 i * L w.2 j) c.forward contDiffOn_const f
  change u.val = (L w.1 i * L w.2 j) • (c.scalar 1 one_pos f).val
  apply u.property.ext ((c.scalar 1 one_pos f).property.smul _)
  intro y hy
  have hu : u.val y = L w.1 i * L w.2 j * f.val (c.map.symm y) := by
    have he := Window.weighted_image (a := fun _ => L w.1 i * L w.2 j)
      c.forward contDiffOn_const f (c.forward.invMaps hy)
    rwa [c.map.apply_symm_apply] at he
  change u.val y = (L w.1 i * L w.2 j) * (c.scalar 1 one_pos f).val y
  rw [hu, c.test_apply]

end Chart

#check @Chart.image
#print axioms Chart.image
#check @Chart.linear
#print axioms Chart.linear
#check @Chart.shift
#print axioms Chart.shift
#check @Chart.target
#print axioms Chart.target
#check @Chart.scalar
#print axioms Chart.scalar
#check @Chart.scalar_apply
#print axioms Chart.scalar_apply
#check @Chart.test_apply
#print axioms Chart.test_apply
#check @Chart.tensor
#print axioms Chart.tensor
#check @Chart.tensor_image
#print axioms Chart.tensor_image
#check @Chart.tensor_sum
#print axioms Chart.tensor_sum

end Affine
end StressTensor.IsingIII.DoubleCone
end
