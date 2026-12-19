module

public import StressTensor.IsingIII.RealTime.Word.Interior
public import StressTensor.IsingIII.RealTime.Word.Multilinear
public import StressTensor.IsingIII.RealTime.Tube.Increment

/-! Joint holomorphy in all gaps and hence in the original forward
tube of absolute configurations. The unused terminal gap may vanish. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Word

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open scoped InnerProductSpace Topology SchwartzMap

variable {R : WightmanFamily 2} {n : ℕ}

open QFTInfra.Foundation.Tube (forwardTube)

variable (P : Fin n → PointMatrix R) (f : Fin n → 𝓢(Point 2, ℂ))

theorem holomorphic_moving {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {s : Set D} {w : D → Fin n → Tube.PointC}
    (hw : DifferentiableOn ℂ w s) (hm : ∀ i ∈ s, ∀ j, w i j ∈ Tube.region) (k : ℕ) :
    DifferentiableOn ℂ (fun i => Tube.power R k (vector P f (w i))) s := by
  induction n generalizing k with
  | zero => exact differentiableOn_const (Tube.power R k (GNS.vacuum R))
  | succ n ih =>
    have ht : DifferentiableOn ℂ (fun i => Fin.tail (w i)) s :=
      differentiableOn_pi.mpr fun j => differentiableOn_pi.mp hw j.succ
    have hv : DifferentiableOn ℂ
        (fun i => vector (Fin.tail P) (Fin.tail f) (Fin.tail (w i))) s :=
      ih (Fin.tail P) (Fin.tail f) ht (fun i hi j => hm i hi j.succ) 0
    exact (P 0).differentiable_field_moving (f 0) (differentiableOn_pi.mp hw 0)
      (fun i hi => hm i hi 0) hv k

theorem holomorphic_graph (k : ℕ) :
    DifferentiableOn ℂ (fun z => Tube.power R k (vector P f z)) {z | ∀ j, z j ∈ Tube.region} :=
  holomorphic_moving P f differentiableOn_id (fun _ hz => hz) k

theorem holomorphic : DifferentiableOn ℂ (vector P f) {z | ∀ j, z j ∈ Tube.region} :=
  holomorphic_graph P f 0

theorem holomorphic_scalar : DifferentiableOn ℂ (scalar P f) {z | ∀ j, z j ∈ Tube.region} :=
  (innerSL ℂ (GNS.vacuum R)).differentiable.comp_differentiableOn (holomorphic P f)

variable {q p : Tube.PointC} {v : ComplexConfig 2 n}

theorem after_closed (hq : q ∈ Tube.closed) (hv : v ∈ forwardTube 2 n) (i : Fin n) :
    Tube.after q v i ∈ Tube.closed := by
  unfold Tube.after
  split
  · exact Tube.region_closed (Tube.sub_region hv (show i < ⟨i.val+1, _⟩ from Nat.lt_succ_self _))
  · exact hq

theorem after_independent (hq : q ∈ Tube.closed) (hp : p ∈ Tube.closed)
    (hv : v ∈ forwardTube 2 n) :
    vector P f (Tube.after q v) = vector P f (Tube.after p v) := by
  refine vector_congr P f (after_closed hq hv) (after_closed hp hv) fun i hi => ?_
  simp only [Tube.after, hi, ↓reduceDIte]

/-- Holomorphy in absolute coordinates, even with no heat after the last letter. -/
theorem holomorphic_after (hq : q ∈ Tube.closed) (k : ℕ) :
    DifferentiableOn ℂ (fun v => Tube.power R k (vector P f (Tube.after q v)))
      (forwardTube 2 n) := by
  have hp := Tube.heat_region (show (0 : ℝ) < 1 by norm_num)
  refine (holomorphic_moving P f (Tube.differentiable_after _).differentiableOn
    (fun _ hv => Tube.after_region hp hv) k).congr fun v hv => ?_
  exact congrArg (Tube.power R k) (after_independent P f hq (Tube.region_closed hp) hv)

theorem holomorphic_after_scalar (hq : q ∈ Tube.closed) :
    DifferentiableOn ℂ (fun v => scalar P f (Tube.after q v)) (forwardTube 2 n) :=
  (innerSL ℂ (GNS.vacuum R)).differentiable.comp_differentiableOn (holomorphic_after P f hq 0)

/-- Joint edge limit for absolute forward-tube coordinates. -/
theorem boundary_after (hq : q ∈ Tube.closed) (a : Config 2 n) (k : ℕ) :
    Tendsto (fun v => Tube.power R k (vector P f (Tube.after q v)))
      (𝓝[forwardTube 2 n] (fun j => Tube.realPoint (a j)))
      (𝓝 (Tube.power R k (vector P f (Tube.after q (fun j => Tube.realPoint (a j)))))) :=
  joint P (Tube.after_real_closed hq a) tendsto_const_nhds
    (Tube.tendsto_after q (tendsto_id.mono_left nhdsWithin_le_nhds))
    (eventually_mem_nhdsWithin.mono fun _ hv => after_closed hq hv) k

end StressTensor.IsingIII.RealTime.Word
end
