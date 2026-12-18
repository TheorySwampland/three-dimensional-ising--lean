module

public import StressTensor.Native.Fourier.Probe
public import StressTensor.Kernel.Main

/-! Every limit of bounded lattice responses against the sine and cosine
tests has an L² representative. All representatives have the same
exterior projection. Early meshes need not satisfy the uniform bound. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Fourier

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open MeasureTheory UniqueCFT.Coupling UniqueCFT.Transfer
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw} {V : Set (Point 2)}

open UniqueCFT.Entropy.Transfer (boundedSample boundedSample_ae)
open UniqueCFT.Entropy.Kosaki (inner_of_sample)
open Submodule KernelScale

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {u : ℕ → Mirror.Ambient ν} {C : ℝ} {x y : Ambient μ}
    {l : Bool → Cylinder.Test V → ℝ}

def Represents (l : Bool → Cylinder.Test V → ℝ) (x : Ambient μ) : Prop :=
  ∀ b f, ⟪(probe μ b f).val,x⟫ = l b f

theorem Represents.agree (hx : Represents l x) (hy : Represents l y)
    {G : Ambient μ} (hG : G ∈ space μ V) : ⟪G,x⟫ = ⟪G,y⟫ := by
  have h : (space μ V).orthogonalProjectionOnto x =
      (space μ V).orthogonalProjectionOnto y := by
    apply sub_eq_zero.mp
    apply eq_zero_of_probe
    intro b f
    rw [inner_sub_right, inner_orthogonalProjectionOnto_eq_of_mem_left,
      inner_orthogonalProjectionOnto_eq_of_mem_left, hx b f, hy b f, sub_self]
  let g : ↥(space μ V) := ⟨G,hG⟩
  exact (inner_orthogonalProjectionOnto_eq_of_mem_left g x).symm.trans
    ((congrArg (fun z => ⟪g,z⟫) h).trans (inner_orthogonalProjectionOnto_eq_of_mem_left g y))

def MomentLimit (p : NormalizationTest) (a : ℕ → ℝ) (u : ℕ → Mirror.Ambient ν)
    (l : Bool → Cylinder.Test V → ℝ) : Prop :=
  ∀ b f, Tendsto (fun n => ∫ σ, u n σ *
    wave b (normalizedMagnetization ν p (a n) σ f.val) ∂ν.val.toMeasure) atTop (𝓝 (l b f))

theorem MomentLimit.comp (h : MomentLimit p a u l) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    MomentLimit p (a ∘ s) (u ∘ s) l :=
  fun b f => (h b f).comp hs

theorem weak_moment (w : Realization ν p a μ)
    (hb : ∀ᶠ n in atTop, ‖u n‖ ≤ C)
    (hw : Kernel.Weak (bulkMap μ) (fun n => Kernel.lift w n (u n)) x) :
    MomentLimit p a u (fun b (f : Cylinder.Test V) => ⟪(probe μ b f).val,x⟫) := by
  have hbd : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖u n‖) := ⟨C,hb⟩
  obtain ⟨D,hD⟩ := hbd.bddAbove_range
  have hB (n) : ‖Kernel.lift w n (u n)‖ ≤ D :=
    ((Kernel.lift w n).norm_map _).trans_le (hD (Set.mem_range_self _))
  intro b f
  have hv : (probe μ b f).val =ᵐ[μ.toMeasure] ⇑(observable b f.val) := probe_ae μ b f
  have ht := hw.moving hB (w.sample_limit (observable b f.val) hv)
  refine ht.congr fun n => ?_
  rw [real_inner_comm]
  exact inner_of_sample (w.measure n) (Lp.stronglyMeasurable (u n)).measurable
    ((observable b f.val).continuous.measurable.comp
      (normalized_measurable ν p (w.limit.1.1 n)))
    (Kernel.lift_ae w n (EventuallyEq.rfl (f := ⇑(u n))))
    (boundedSample_ae (w.measurable_field n) (observable b f.val))

theorem MomentLimit.represents (h : MomentLimit p a u l) (w : Realization ν p a μ)
    (hb : ∀ᶠ n in atTop, ‖u n‖ ≤ C)
    (hw : Kernel.Weak (bulkMap μ) (fun n => Kernel.lift w n (u n)) x) :
    Represents l x := fun b f => tendsto_nhds_unique (weak_moment w hb hw b f) (h b f)

theorem extract (w : Realization ν p a μ)
    (hb : ∀ᶠ n in atTop, ‖u n‖ ≤ C) :
    ∃ s : ℕ → ℕ, ∃ x : Ambient μ, StrictMono s ∧ ‖x‖ ≤ C ∧
      Kernel.Weak (bulkMap μ) (fun n => Kernel.lift w (s n) (u (s n))) x := by
  have := field_separable μ
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  let t (n : ℕ) := N + n
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_left h _
  have hB (n) : ‖Kernel.lift w (t n) (u (t n))‖ ≤ C :=
    ((Kernel.lift w _).norm_map _).trans_le (hN _ (Nat.le_add_right _ _))
  obtain ⟨s,x,hs,hx,hw⟩ := Kernel.extract (bulkMap μ)
    (u := fun n => Kernel.lift w (t n) (u (t n))) hB
  have hm := ht.comp hs
  exact ⟨t ∘ s,x,hm,hx,hw⟩

theorem MomentLimit.extract (h : MomentLimit p a u l) (w : Realization ν p a μ)
    (hb : ∀ᶠ n in atTop, ‖u n‖ ≤ C) :
    ∃ s : ℕ → ℕ, ∃ x : Ambient μ, StrictMono s ∧ ‖x‖ ≤ C ∧ Represents l x ∧
      Kernel.Weak (bulkMap μ) (fun n => Kernel.lift w (s n) (u (s n))) x := by
  obtain ⟨s,x,hs,hx,hw⟩ := Fourier.extract w hb
  have he := hs.tendsto_atTop
  exact ⟨s,x,hs,hx,(h.comp he).represents (w.comp he) (he.eventually hb) hw,hw⟩

theorem MomentLimit.exterior (h : MomentLimit p a u l) (w : Realization ν p a μ)
    (hb : ∀ᶠ n in atTop, ‖u n‖ ≤ C) (hx : Represents l x)
    {G : Ambient μ} (hG : G ∈ space μ V) :
    Tendsto (fun n => ⟪bulkMap μ G, Kernel.lift w n (u n)⟫) atTop (𝓝 ⟪G,x⟫) := by
  apply tendsto_of_subseq_tendsto
  intro t ht
  obtain ⟨s,y,_,_,hy,hw⟩ := (h.comp ht).extract (w.comp ht) (ht.eventually hb)
  rw [hx.agree hy hG]
  exact ⟨s,hw G⟩

end StressTensor.Native.Fourier
end
