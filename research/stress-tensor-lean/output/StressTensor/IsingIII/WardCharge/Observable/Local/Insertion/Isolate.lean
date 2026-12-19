module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Insertion.Wick
public import StressTensor.IsingIII.WardCharge.Observable.Local.Side.Compact
public import StressTensor.IsingIII.WardCharge.Observable.Local.Contract.Cutoff
public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Divergence
public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Translate
public import StressTensor.IsingIII.MagneticFlow.Kernel.Main

/-! A single relative window around the marked point reads the
geometric flux in a strictly ordered configuration. The window is
constructed after the exterior points are fixed. -/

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

variable {τ : JointField.TensorLabel 2 Λ}

omit [CompleteSpace H] in
/-- The Euclidean current is regular on the entire separated set,
including arbitrary equal-time clusters. -/
theorem regular (hw : Y.Represents W) (hK : IsContinuation W K)
    (ht : Y.ConservedTensor τ) (n : ℕ) (l : Fin n → Λ) (x : Config 2 n)
    (g : Generator) (hx : Function.Injective x) :
    Flux.regular (Set.range x) (Flux.physical K τ l x g) :=
  Flux.physical_regular hK τ l hx g
    (fun _ hu => MagneticFlow.Kernel.symmetric hw hK ht l x hx hu)
    (fun _ hu => MagneticFlow.Kernel.traceless hw hK ht l x hx hu)
    (fun _ hu => MagneticFlow.Kernel.divergence hw hK ht l x hx hu)

private theorem radius (i : Fin n) (hx : StrictMono (fun j => x j 0))
    (hz : z ∈ forwardTube 2 n) :
    ∃ r : ℝ, 0 < r ∧ Slice.Admissible i z r ∧ ∀ j, j ≠ i → r ≤ |(x j - x i) 0| := by
  obtain ⟨R,hR,hM⟩ := Slice.exists_radius i hz
  have hb : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < R :=
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR))
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ j, j ≠ i → r ≤ |(x j - x i) 0| := by
    refine eventually_all.mpr fun j => ?_
    by_cases h : j = i
    · exact Eventually.of_forall fun _ hj => (hj h).elim
    have hpos : 0 < |(x j - x i) 0| :=
      abs_pos.mpr (sub_ne_zero.mpr (hx.injective.ne h))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hpos)] with r hr _ using hr.le
  obtain ⟨r,⟨hr,hr'⟩,hp⟩ := (hb.and hp).exists
  exact ⟨r,hr,fun q hq => hM q ⟨hq.1.trans hr',hq.2⟩,hp⟩

private theorem anchor_analytic (hK : IsContinuation W K)
    (τ : JointField.TensorLabel 2 Λ) (l : Fin n → Λ) (hx : Function.Injective x)
    (g : Generator) (i : Fin n) (u : Point 2) (hu : u ∉ Set.range (fun j => x j - x i))
    (k : Fin 3) :
    AnalyticAt ℝ (fun p => Flux.physical K τ l x g (x i + p) k) u := by
  have h : x i + u ∉ Set.range x := by
    rintro ⟨j,hj⟩
    exact hu ⟨j,by simp only [hj,add_sub_cancel_left]⟩
  have ha : AnalyticAt ℝ (fun p => Flux.physical K τ l x g (x i + p)) u :=
    (Flux.physical_analytic hK τ l hx h g).comp (analyticAt_const.add analyticAt_id)
  exact ((ContinuousLinearMap.proj k : (Fin 3 → ℂ) →L[ℝ] ℂ).analyticAt _).comp ha

omit [CompleteSpace H] in
/-- No window, spectral estimate on an external field, or regularity
of a commutator is supplied by the caller. -/
theorem exists_scalar (hw : Y.Represents W) (hs : JointSpectralSupport W)
    (ht : Y.ConservedTensor τ) (hK : IsContinuation W K) (hr : Reads W K)
    (l : Fin n → Λ) (i : Fin n) (hx : StrictMono (fun j => x j 0)) (hd : ∀ j, d < x j 0)
    (g : Generator) (a : ℝ) :
    ∃ h η, Current.Admissible {0} h η ∧
      (∑ k, coefficient g a k * scalar W τ l i h η k (wickRotate (Block.future d x))
        (anchor a (x i))) = Flux.response K τ n l x i g := by
  have hx' : Function.Injective x := fun _ _ he => hx.injective (congrFun he 0)
  have hrel : Function.Injective (fun j => x j - x i) :=
    fun _ _ he => hx' (sub_left_inj.mp he)
  have hz : wickRotate (Block.future d x) ∈ forwardTube 2 n :=
    Block.After.mem (A := ⟨n,l,x⟩) ⟨hx,hd⟩
  obtain ⟨r,hpos,hm,hgap⟩ := radius i hx hz
  have hJ := regular hw hK ht n l x g hx'
  obtain ⟨η,hη,hη₀,hn⟩ := Contract.exists_shrinking_window
  have hf := face_holomorphic (W := W) τ l (coefficient g a) (anchor a (x i)) hm hη
  obtain ⟨s,hsp,hjump⟩ := Side.crossing_limit i hrel (sub_self _) hpos hgap
    (hJ.translate_config (x i)) (anchor_analytic hK τ l hx' g i) hη hη₀ hf
    (fun _ ht ht₀ => face_wick hs hK hr τ l g a hm hη ht ht₀)
  obtain ⟨h,hc,hsmall⟩ := hn s hsp
  have he := tendsto_nhds_unique (face_limit τ l i (coefficient g a) (anchor a (x i))
    hs hz hc.time hη) (hjump h h.continuous hc.time hsmall hc.mass)
  exact ⟨h,η,hc,he.trans (Flux.slotCharge_translate hJ hx' (x i) i)⟩

end StressTensor.IsingIII.WardCharge.Observable.Local.Insertion
end
