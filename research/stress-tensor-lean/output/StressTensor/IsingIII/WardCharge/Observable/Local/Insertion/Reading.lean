module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Insertion.Isolate
public import StressTensor.IsingIII.WardCharge.Observable.Local.Insertion.Change

/-! Two uses of the same window-independent vector. A vacuum pairing
reads an individual real generator. At a general cut, the corresponding
complex combination reads the full Euclidean generator. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Insertion

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open OPE.Buffered.Tube
open Current (Time Space)
open scoped Topology SchwartzMap InnerProductSpace

variable {n m : ℕ} {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Y : JointField 2 H Λ} {W : JointDistribution 2 Λ}

open UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open Complex (I)
open StressTensor.IsingIII.RealTime.Tube (wickPoint)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (IsContinuation SeparatedKernel stressComponent wickFactor)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward (coefficient)
open ConformalCharge (Generator)
open scoped ContDiff

variable {K : SeparatedKernel Λ} {η : Space} {x : Config 2 n} {z : Position n}
    {i : Fin n} {a d r t : ℝ}

variable {τ : JointField.TensorLabel 2 Λ} {h : Time}
    (hY : Y.IsRegular) (hw : Y.Represents W) (hs : JointSpectralSupport W)
    (ht : Y.ConservedTensor τ) (hl : Y.IsLocal)
    (hK : IsContinuation W K) (hr : Reads W K) (hu : Current.Admissible {0} h η)

include hs ht hl hK hr hu

/-- Extract a single real generator without rotating the external labels. -/
theorem vacuum_flux (l : Fin n → Λ) (i : Fin n)
    (hp : ∀ j, 0 < x j 0) (hx : StrictMono (fun j => x j 0)) (k : Fin 10) :
    ⟪Y.vacuum.val, vector hY hw τ l i h η k (wickRotate x)⟫_ℂ =
      Motion.phase k * Flux.response K τ n l x i (Motion.generator k) := by
  obtain ⟨u,θ,hv,he⟩ := exists_scalar hw hs ht hK hr l i hx hp (Motion.generator k) 0
  have he' : Block.future 0 x = x := by funext j; simp [Block.future]
  rw [he',anchor_zero] at he
  have hz : wickRotate x ∈ forwardTube 2 n :=
    IsingI.wickRotate_mem_forwardTube (fun j => ⟨hp j,fun _ hj => hx hj⟩)
  rw [vector_eq hY hw hs ht hl l i k hz hu hv,vacuum_inner,← he,Finset.mul_sum]
  simp only [← mul_assoc,Polynomial.phase_coefficient,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

/-- The motion of one slot on the right of a cut is independent of the
cut height, after applying the coefficients based at that cut. -/
theorem cut_flux (n m : ℕ) (l : Fin (n+m) → Λ) (x : Config 2 (n+m))
    (hx : StrictMono (fun i => x i 0)) (a : ℝ)
    (hL : ∀ i : Fin n, x (Fin.castAdd m i) 0 < a)
    (hR : ∀ j : Fin m, a < x (Fin.natAdd n j) 0)
    (i : Fin m) (g : Generator) :
    let L := vectors hY hw n (fun j => Y.adjoint (l (Fin.castAdd m j.rev)))
      (wickRotate fun j : Fin n =>
        let y := x (Fin.castAdd m j.rev)
        ![a - y 0, y 1, y 2])
    let w := wickRotate (Block.future a (x ∘ Fin.natAdd n))
    (∑ k, coefficient g a k * ⟪L,
      vector hY hw τ (l ∘ Fin.natAdd n) i h η k w⟫_ℂ) =
      Flux.response K τ (n+m) l x (Fin.natAdd n i) g := by
  have hw' : wickRotate (Block.future a (x ∘ Fin.natAdd n)) ∈ forwardTube 2 m :=
    Block.After.mem (A := ⟨m,l ∘ Fin.natAdd n,x ∘ Fin.natAdd n⟩)
      ⟨fun _ _ hij => hx (Nat.add_lt_add_left hij n),hR⟩
  obtain ⟨u,θ,hv,he⟩ := exists_scalar hw hs ht hK hr l (Fin.natAdd n i) hx
    (Block.origin_lt x) g a
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun k _ => congrArg (coefficient g a k * ·) ?_
  rw [vector_eq hY hw hs ht hl (l ∘ Fin.natAdd n) i k hw' hu hv]
  exact vector_cut hY hw hs τ n m l x hx a hL hR i u θ k

end StressTensor.IsingIII.WardCharge.Observable.Local.Insertion
end
