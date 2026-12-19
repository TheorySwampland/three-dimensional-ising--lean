module

public import StressTensor.IsingIII.OPE.Buffered.Observation.Basic
public import StressTensor.IsingIII.OPE.Buffered.Observation.Layout
public import StressTensor.IsingIII.OPE.Buffered.Tube.Transfer

/-! A fixed pair of ordered exterior words on a neighborhood of the
observations. The two cut planes move with the center. Both vectors
stay bounded as the center and the exterior coordinates vary. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Observation

open Filter QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction
open scoped Topology

variable {Λ : Type*} {n k m : ℕ}

def pastBlock (e : (Fin k ⊕ Fin m) ≃ Fin n) (l : Fin n → Λ) (x : Config 2 n) :
    Tube.Block Λ :=
  ⟨k, fun i => l (e (.inl i)), fun i => x (e (.inl i))⟩

def futureBlock (e : (Fin k ⊕ Fin m) ≃ Fin n) (l : Fin n → Λ) (x : Config 2 n) :
    Tube.Block Λ :=
  ⟨m, fun i => l (e (.inr i)), fun i => x (e (.inr i))⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Y : JointField 2 H Λ} {W : JointDistribution 2 Λ}

private theorem vector_continuousAt (hJ : Y.IsRegular) (hW : Y.Represents W)
    (a : Fin k → Λ) (f : Point 2 × Config 2 n → Config 2 k) (hf : Continuous f)
    {q : Point 2 × Config 2 n} (hq : wickRotate (f q) ∈ forwardTube 2 k) :
    ContinuousAt (fun y => Tube.point (Tube.distribution hJ hW a) (wickRotate (f y))) q :=
  (Tube.wick_continuousAt (Tube.distribution hJ hW a) hq).comp hf.continuousAt

/-- The same positive gap and bound work for both sides throughout
one joint neighborhood, including when one or both lists are empty. -/
theorem bounded_layout (hJ : Y.IsRegular) (hW : Y.Represents W) (l : Fin n → Λ)
    {p : Point 2} {x : Config 2 n}
    (h : Function.Injective fun i : Fin (n+1) => (Fin.cons p x : Config 2 (n+1)) i 0) :
    ∃ (k m : ℕ) (e : (Fin k ⊕ Fin m) ≃ Fin n) (d B : ℝ), 0 < d ∧ 0 < B ∧
      ∀ᶠ q in 𝓝 (p,x), (pastBlock e l q.2).Before (q.1 0 - d) ∧
        (futureBlock e l q.2).After (q.1 0 + d) ∧
        ‖Tube.Block.left hJ hW (q.1 0 - d) (pastBlock e l q.2)‖ ≤ B ∧
        ‖Tube.Block.right hJ hW (q.1 0 + d) (futureBlock e l q.2)‖ ≤ B := by
  obtain ⟨k, m, e, d, hd, he⟩ := layout h
  have ho : ∀ᶠ q in 𝓝 (p,x), (pastBlock e l q.2).Before (q.1 0 - d) ∧
      (futureBlock e l q.2).After (q.1 0 + d) :=
    he.mono fun _ hq => ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩
  let L := fun q : Point 2 × Config 2 n =>
    Tube.Block.left hJ hW (q.1 0 - d) (pastBlock e l q.2)
  let R := fun q : Point 2 × Config 2 n =>
    Tube.Block.right hJ hW (q.1 0 + d) (futureBlock e l q.2)
  have hL : ContinuousAt L (p,x) := by
    let f := fun q : Point 2 × Config 2 n =>
      Tube.Block.past (q.1 0 - d) (fun j : Fin k => q.2 (e (.inl j)))
    have hf : Continuous f := by
      unfold f Tube.Block.past
      fun_prop
    exact vector_continuousAt hJ hW (fun j : Fin k => Y.adjoint (l (e (.inl j.rev))))
      f hf (q := (p,x)) ho.self_of_nhds.1.mem
  have hR : ContinuousAt R (p,x) := by
    let f := fun q : Point 2 × Config 2 n =>
      Tube.Block.future (q.1 0 + d) (fun j : Fin m => q.2 (e (.inr j)))
    have hf : Continuous f := by
      unfold f Tube.Block.future
      fun_prop
    exact vector_continuousAt hJ hW (fun j : Fin m => l (e (.inr j)))
      f hf (q := (p,x)) ho.self_of_nhds.2.mem
  let B := max ‖L (p,x)‖ ‖R (p,x)‖ + 1
  have hl : ‖L (p,x)‖ < B := (le_max_left _ _).trans_lt (lt_add_one _)
  have hr : ‖R (p,x)‖ < B := (le_max_right _ _).trans_lt (lt_add_one _)
  refine ⟨k, m, e, d, B, hd, (norm_nonneg _).trans_lt hl, ?_⟩
  filter_upwards [ho, hL.norm.tendsto.eventually_le_const hl, hR.norm.tendsto.eventually_le_const hr]
    with q hq hlq hrq using ⟨hq.1, hq.2, hlq, hrq⟩

#check @pastBlock
#print axioms pastBlock
#check @futureBlock
#print axioms futureBlock
#check @bounded_layout
#print axioms bounded_layout

end StressTensor.IsingIII.OPE.Buffered.Observation
